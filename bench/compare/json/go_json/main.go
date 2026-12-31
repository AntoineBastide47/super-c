package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"sync"
	"time"

	"github.com/bytedance/sonic"
	"github.com/bytedance/sonic/ast"
)

type MetricPoint struct {
	ID     uint64  `json:"id"`
	TS     uint64  `json:"ts"`
	HostID uint32  `json:"host_id"`
	Val    float64 `json:"val"`
	Delta  float64 `json:"delta"`
	OK     bool    `json:"ok"`
}

type NestedMeta struct {
	Tier   uint64 `json:"tier"`
	Region string `json:"region"`
	Active bool   `json:"active"`
}

type NestedRecord struct {
	ID     uint64     `json:"id"`
	Name   string     `json:"name"`
	Tags   []string   `json:"tags"`
	Scores []uint64   `json:"scores"`
	Meta   NestedMeta `json:"meta"`
}

func metricHash(m MetricPoint) uint64 {
	v4 := uint64(int64(m.Val * 4.0))
	d8 := uint64(int64(m.Delta * 8.0))
	var okb uint64
	if m.OK {
		okb = 1
	}
	return m.ID ^ m.TS ^ uint64(m.HostID) ^ v4 ^ d8 ^ okb
}

func checksumMetrics(items []MetricPoint) uint64 {
	var sum uint64
	for _, m := range items {
		sum += metricHash(m)
	}
	return sum
}

func checksumNested(items []NestedRecord) uint64 {
	var sum uint64
	for _, r := range items {
		var ssum uint64
		for _, s := range r.Scores {
			ssum += s
		}
		var act uint64
		if r.Meta.Active {
			act = 1
		}
		sum += r.ID ^ uint64(len(r.Name)) ^ uint64(len(r.Tags)) ^ ssum ^ r.Meta.Tier ^ uint64(len(r.Meta.Region)) ^ act
	}
	return sum
}

func checksumOndemandMetrics(src []byte) uint64 {
	root, err := sonic.Get(src)
	if err != nil {
		panic(err)
	}
	it, err := root.Values()
	if err != nil {
		panic(err)
	}
	var sum uint64
	var elem ast.Node
	for it.Next(&elem) {
		id, _ := elem.Get("id").Int64()
		ts, _ := elem.Get("ts").Int64()
		hid, _ := elem.Get("host_id").Int64()
		val, _ := elem.Get("val").Float64()
		delta, _ := elem.Get("delta").Float64()
		ok, _ := elem.Get("ok").Bool()
		sum += metricHash(MetricPoint{
			ID:     uint64(id),
			TS:     uint64(ts),
			HostID: uint32(hid),
			Val:    val,
			Delta:  delta,
			OK:     ok,
		})
	}
	return sum
}

func checksumDomMetrics(src []byte) uint64 {
	var arr []map[string]any
	if err := sonic.Unmarshal(src, &arr); err != nil {
		panic(err)
	}
	var sum uint64
	for _, obj := range arr {
		m := MetricPoint{
			ID:     uint64(obj["id"].(float64)),
			TS:     uint64(obj["ts"].(float64)),
			HostID: uint32(obj["host_id"].(float64)),
			Val:    obj["val"].(float64),
			Delta:  obj["delta"].(float64),
			OK:     obj["ok"].(bool),
		}
		sum += metricHash(m)
	}
	return sum
}

func runNdjsonMT(src []byte) uint64 {
	hw := runtime.GOMAXPROCS(0)
	if hw < 1 {
		hw = 4
	}
	n := len(src)
	bounds := make([]int, 0, hw+1)
	bounds = append(bounds, 0)
	for t := 1; t < hw; t++ {
		approx := (n * t) / hw
		rel := bytes.IndexByte(src[approx:], '\n')
		if rel >= 0 {
			pos := approx + rel + 1
			if pos < n && pos > bounds[len(bounds)-1] {
				bounds = append(bounds, pos)
			}
		}
	}
	bounds = append(bounds, n)
	nchunks := len(bounds) - 1
	parts := make([][]MetricPoint, nchunks)
	var wg sync.WaitGroup
	wg.Add(nchunks)
	for c := 0; c < nchunks; c++ {
		go func(idx int) {
			defer wg.Done()
			chunk := src[bounds[idx]:bounds[idx+1]]
			dst := make([]MetricPoint, 0, len(chunk)/64)
			for _, line := range bytes.Split(chunk, []byte{'\n'}) {
				if len(line) == 0 {
					continue
				}
				var m MetricPoint
				if err := sonic.Unmarshal(line, &m); err != nil {
					panic(err)
				}
				dst = append(dst, m)
			}
			parts[idx] = dst
		}(c)
	}
	wg.Wait()
	total := 0
	for _, p := range parts {
		total += len(p)
	}
	merged := make([]MetricPoint, 0, total)
	for _, p := range parts {
		merged = append(merged, p...)
	}
	return checksumMetrics(merged)
}

func envInt(name string, def int) int {
	if s := os.Getenv(name); s != "" {
		if v, err := strconv.Atoi(s); err == nil && v > 0 {
			return v
		}
	}
	return def
}

func report(workload, lane string, nbytes int, times []float64, csum uint64) {
	sort.Float64s(times)
	med := times[len(times)/2]
	min := times[0]
	fmt.Printf("%s %s %.4f %.4f %.2f %.2f %d\n",
		workload, lane, med/1e6, min/1e6, float64(nbytes)/(med/1e3), float64(nbytes)/(min/1e3), csum)
}

var memSink uint64

func runMemLane(spec, dir string) {
	switch spec {
	case "metrics:go-sonic-ondemand":
		src, err := os.ReadFile(filepath.Join(dir, "metrics.json"))
		if err != nil {
			panic(err)
		}
		memSink = checksumOndemandMetrics(src)
	case "metrics:go-sonic-typed":
		src, err := os.ReadFile(filepath.Join(dir, "metrics.json"))
		if err != nil {
			panic(err)
		}
		var items []MetricPoint
		if err := sonic.Unmarshal(src, &items); err != nil {
			panic(err)
		}
		memSink = checksumMetrics(items)
	case "metrics:go-sonic-dom":
		src, err := os.ReadFile(filepath.Join(dir, "metrics.json"))
		if err != nil {
			panic(err)
		}
		memSink = checksumDomMetrics(src)
	case "nested:go-sonic-typed":
		src, err := os.ReadFile(filepath.Join(dir, "nested.json"))
		if err != nil {
			panic(err)
		}
		var recs []NestedRecord
		if err := sonic.Unmarshal(src, &recs); err != nil {
			panic(err)
		}
		memSink = checksumNested(recs)
	case "ndjson:go-sonic-ndjson":
		src, err := os.ReadFile(filepath.Join(dir, "ndjson.jsonl"))
		if err != nil {
			panic(err)
		}
		items := make([]MetricPoint, 0, 80000)
		for _, line := range bytes.Split(src, []byte{'\n'}) {
			if len(line) == 0 {
				continue
			}
			var m MetricPoint
			if err := sonic.Unmarshal(line, &m); err != nil {
				panic(err)
			}
			items = append(items, m)
		}
		memSink = checksumMetrics(items)
	case "ndjson:go-sonic-ndjson-mt":
		src, err := os.ReadFile(filepath.Join(dir, "ndjson.jsonl"))
		if err != nil {
			panic(err)
		}
		memSink = runNdjsonMT(src)
	case "serialize:go-sonic-serialize":
		src, err := os.ReadFile(filepath.Join(dir, "metrics.json"))
		if err != nil {
			panic(err)
		}
		var items []MetricPoint
		if err := sonic.Unmarshal(src, &items); err != nil {
			panic(err)
		}
		out, err := sonic.Marshal(items)
		if err != nil {
			panic(err)
		}
		memSink = uint64(len(out))
	default:
		os.Exit(2)
	}
}

func main() {
	dir := os.Getenv("SC_JSON_DIR")
	if dir == "" {
		dir = "."
	}
	if spec := os.Getenv("SC_MEM_LANE"); spec != "" {
		runMemLane(spec, dir)
		return
	}
	warmup := envInt("WARMUP", 3)
	iters := envInt("ITERS", 25)

	metricsSrc, err := os.ReadFile(filepath.Join(dir, "metrics.json"))
	if err != nil {
		panic(err)
	}
	nestedSrc, err := os.ReadFile(filepath.Join(dir, "nested.json"))
	if err != nil {
		panic(err)
	}
	ndjsonSrc, err := os.ReadFile(filepath.Join(dir, "ndjson.jsonl"))
	if err != nil {
		panic(err)
	}

	// metrics on-demand (ast iterator)
	{
		times := make([]float64, 0, iters)
		var csum uint64
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			sum := checksumOndemandMetrics(metricsSrc)
			dt := float64(time.Since(t0).Nanoseconds())
			csum = sum
			if r >= warmup {
				times = append(times, dt)
			}
		}
		report("metrics", "go-sonic-ondemand", len(metricsSrc), times, csum)
	}

	// metrics DOM (mutable map[string]any)
	{
		times := make([]float64, 0, iters)
		var csum uint64
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			sum := checksumDomMetrics(metricsSrc)
			dt := float64(time.Since(t0).Nanoseconds())
			csum = sum
			if r >= warmup {
				times = append(times, dt)
			}
		}
		report("metrics", "go-sonic-dom", len(metricsSrc), times, csum)
	}

	// metrics typed
	{
		times := make([]float64, 0, iters)
		var csum uint64
		var lastItems []MetricPoint
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			var items []MetricPoint
			if err := sonic.Unmarshal(metricsSrc, &items); err != nil {
				panic(err)
			}
			sum := checksumMetrics(items)
			dt := float64(time.Since(t0).Nanoseconds())
			csum = sum
			lastItems = items
			if r >= warmup {
				times = append(times, dt)
			}
		}
		report("metrics", "go-sonic-typed", len(metricsSrc), times, csum)

		// serialize
		times = times[:0]
		var lastOut []byte
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			out, err := sonic.Marshal(lastItems)
			if err != nil {
				panic(err)
			}
			dt := float64(time.Since(t0).Nanoseconds())
			lastOut = out
			if r >= warmup {
				times = append(times, dt)
			}
		}
		var check []MetricPoint
		if err := sonic.Unmarshal(lastOut, &check); err != nil {
			panic(err)
		}
		report("serialize", "go-sonic-serialize", len(lastOut), times, checksumMetrics(check))
	}

	// nested typed
	{
		times := make([]float64, 0, iters)
		var csum uint64
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			var recs []NestedRecord
			if err := sonic.Unmarshal(nestedSrc, &recs); err != nil {
				panic(err)
			}
			sum := checksumNested(recs)
			dt := float64(time.Since(t0).Nanoseconds())
			csum = sum
			if r >= warmup {
				times = append(times, dt)
			}
		}
		report("nested", "go-sonic-typed", len(nestedSrc), times, csum)
	}

	// ndjson 1T
	{
		times := make([]float64, 0, iters)
		var csum uint64
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			items := make([]MetricPoint, 0, 80000)
			for _, line := range bytes.Split(ndjsonSrc, []byte{'\n'}) {
				if len(line) == 0 {
					continue
				}
				var m MetricPoint
				if err := sonic.Unmarshal(line, &m); err != nil {
					panic(err)
				}
				items = append(items, m)
			}
			sum := checksumMetrics(items)
			dt := float64(time.Since(t0).Nanoseconds())
			csum = sum
			if r >= warmup {
				times = append(times, dt)
			}
		}
		report("ndjson", "go-sonic-ndjson", len(ndjsonSrc), times, csum)
	}

	// ndjson MT
	{
		times := make([]float64, 0, iters)
		var csum uint64
		for r := 0; r < warmup+iters; r++ {
			t0 := time.Now()
			sum := runNdjsonMT(ndjsonSrc)
			dt := float64(time.Since(t0).Nanoseconds())
			csum = sum
			if r >= warmup {
				times = append(times, dt)
			}
		}
		report("ndjson", "go-sonic-ndjson-mt", len(ndjsonSrc), times, csum)
	}
}
