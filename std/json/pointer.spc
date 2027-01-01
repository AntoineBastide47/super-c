// RFC 6901 JSON Pointer, RFC 7396 JSON Merge Patch, and RFC 6902 JSON Patch for `std::json`.
import std::json::tape as tape;
import std::json::value as jval;

/// Unescape one RFC 6901 JSON Pointer reference token (`~1` -> `/`, `~0` -> `~`).
/// Returns `None` if the token contains a `~` not followed by `0` or `1`.
pub fn unescape_pointer_token(tok: str) Option<String> {
    let p = tok.ptr();
    let n = tok.len();
    let mut out = String::with_capacity(n);
    let mut i: usize = 0;
    while i < n {
        let b = unsafe *(p + i);
        if b == b'~' {
            if i + 1 >= n {
                return None;
            }
            let next = unsafe *(p + i + 1);
            if next == b'0' {
                out.push_byte(b'~');
            } else if next == b'1' {
                out.push_byte(b'/');
            } else {
                return None;
            }
            i += 2;
        } else {
            out.push_byte(b);
            i += 1;
        }
    }
    return Some(out);
}

/// Escape a single key into an RFC 6901 JSON Pointer reference token (`~` -> `~0`, `/` -> `~1`).
pub fn escape_pointer_token(tok: str) String {
    let p = tok.ptr();
    let n = tok.len();
    let mut out = String::with_capacity(n);
    let mut i: usize = 0;
    while i < n {
        let b = unsafe *(p + i);
        if b == b'~' {
            out.push_str("~0");
        } else if b == b'/' {
            out.push_str("~1");
        } else {
            out.push_byte(b);
        }
        i += 1;
    }
    return out;
}

// Parse an RFC 6901 array index (`"0"` or `[1-9][0-9]*`). Leading zeros like `"01"` are rejected.
const fn parse_pointer_index(tok: str) Option<usize> {
    let p = tok.ptr();
    let n = tok.len();
    if n == 0 {
        return None;
    }
    let first = unsafe *p;
    if first == b'0' {
        if n == 1 {
            return Some(0usize);
        }
        return None;
    }
    if first < b'1' || first > b'9' {
        return None;
    }
    let mut acc: usize = (first - b'0') as usize;
    let mut i: usize = 1;
    while i < n {
        let b = unsafe *(p + i);
        if b < b'0' || b > b'9' {
            return None;
        }
        let d = (b - b'0') as usize;
        if acc > (usize::MAX - d) / 10 {
            return None;
        }
        acc = acc * 10 + d;
        i += 1;
    }
    return Some(acc);
}

// Check if `tok` contains a `~` byte requiring RFC 6901 unescaping.
const fn token_has_tilde(tok: str) bool {
    let p = tok.ptr();
    let n = tok.len();
    let mut i: usize = 0;
    while i < n {
        if unsafe *(p + i) == b'~' {
            return true;
        }
        i += 1;
    }
    return false;
}

// Split an RFC 6901 pointer into decoded tokens. Empty pointer `""` returns an empty vector.
// Returns `None` if a non-empty pointer does not start with `'/'` or has an invalid `~` escape.
pub fn parse_json_pointer(ptr: str) Option<Vector<String>> {
    let n = ptr.len();
    if n == 0 {
        return Some(Vector::<String>::new());
    }
    let p = ptr.ptr();
    if unsafe *p != b'/' {
        return None;
    }
    let mut tokens = Vector::<String>::new();
    let mut i: usize = 1;
    loop {
        let start = i;
        while i < n && unsafe *(p + i) != b'/' {
            i += 1;
        }
        let raw = unsafe str::from_raw(p + start, i - start);
        switch unescape_pointer_token(raw) {
            Some(decoded) => tokens.push(decoded),
            None => {
                return None;
            },
        }
        if i >= n {
            break;
        }
        i += 1;
    }
    return Some(tokens);
}

/// Evaluate an RFC 6901 JSON Pointer `ptr` against an owned [`jval::Value`].
pub fn value_at_pointer<'a>(root: &'a jval::Value, ptr: str) Option<&'a jval::Value> {
    let n = ptr.len();
    if n == 0 {
        return Some(root);
    }
    let p = ptr.ptr();
    if unsafe *p != b'/' {
        return None;
    }
    let mut cur: &'a jval::Value = root;
    let mut i: usize = 1;
    loop {
        let start = i;
        while i < n && unsafe *(p + i) != b'/' {
            i += 1;
        }
        let raw = unsafe str::from_raw(p + start, i - start);
        let mut owned = String::new();
        let tok: str = if token_has_tilde(raw) {
            switch unescape_pointer_token(raw) {
                Some(s) => {
                    owned = s;
                    owned.as_str()
                },
                None => {
                    return None;
                },
            }
        } else {
            raw
        };
        cur = (switch cur {
            jval::Value::Object(m) => {
                switch (**m).get_by(&tok) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            jval::Value::Array(a) => {
                let idx = switch parse_pointer_index(tok) {
                    Some(k) => k,
                    None => {
                        return None;
                    },
                };
                switch (**a).get(idx) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            _ => {
                return None;
            },
        });
        if i >= n {
            break;
        }
        i += 1;
    }
    return Some(cur);
}

/// Evaluate an RFC 6901 JSON Pointer `ptr` mutably against an owned [`jval::Value`].
pub fn value_at_pointer_mut<'a>(root: &'a mut jval::Value, ptr: str) Option<&'a mut jval::Value> {
    let n = ptr.len();
    if n == 0 {
        return Some(root);
    }
    let p = ptr.ptr();
    if unsafe *p != b'/' {
        return None;
    }
    let mut cur: &'a mut jval::Value = root;
    let mut i: usize = 1;
    loop {
        let start = i;
        while i < n && unsafe *(p + i) != b'/' {
            i += 1;
        }
        let raw = unsafe str::from_raw(p + start, i - start);
        let mut owned = String::new();
        let tok: str = if token_has_tilde(raw) {
            switch unescape_pointer_token(raw) {
                Some(s) => {
                    owned = s;
                    owned.as_str()
                },
                None => {
                    return None;
                },
            }
        } else {
            raw
        };
        cur = (switch cur {
            jval::Value::Object(m) => {
                switch (**m).get_mut_by(&tok) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            jval::Value::Array(a) => {
                let idx = switch parse_pointer_index(tok) {
                    Some(k) => k,
                    None => {
                        return None;
                    },
                };
                if idx < (**a).len() {
                    &mut (**a)[idx]
                } else {
                    return None;
                }
            },
            _ => {
                return None;
            },
        });
        if i >= n {
            break;
        }
        i += 1;
    }
    return Some(cur);
}

/// Evaluate an RFC 6901 JSON Pointer `ptr` against an [`jval::ArenaValue`].
pub fn arena_at_pointer<'a>(root: jval::ArenaValue<'a>, ptr: str) Option<jval::ArenaValue<'a>> {
    let n = ptr.len();
    if n == 0 {
        return Some(root);
    }
    let p = ptr.ptr();
    if unsafe *p != b'/' {
        return None;
    }
    let mut cur = root;
    let mut i: usize = 1;
    loop {
        let start = i;
        while i < n && unsafe *(p + i) != b'/' {
            i += 1;
        }
        let raw = unsafe str::from_raw(p + start, i - start);
        let mut owned = String::new();
        let tok: str = if token_has_tilde(raw) {
            switch unescape_pointer_token(raw) {
                Some(s) => {
                    owned = s;
                    owned.as_str()
                },
                None => {
                    return None;
                },
            }
        } else {
            raw
        };
        cur = (switch cur {
            jval::ArenaValue::Object(obj) => {
                switch obj.get(tok) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            jval::ArenaValue::Array(arr) => {
                let idx = switch parse_pointer_index(tok) {
                    Some(k) => k,
                    None => {
                        return None;
                    },
                };
                switch arr.at(idx) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            _ => {
                return None;
            },
        });
        if i >= n {
            break;
        }
        i += 1;
    }
    return Some(cur);
}

/// Evaluate an RFC 6901 JSON Pointer `ptr` against a [`tape::TapeRef`].
pub fn tape_at_pointer<'a>(root: tape::TapeRef<'a>, ptr: str) Option<tape::TapeRef<'a>> {
    let n = ptr.len();
    if n == 0 {
        return Some(root);
    }
    let p = ptr.ptr();
    if unsafe *p != b'/' {
        return None;
    }
    let mut cur = root;
    let mut i: usize = 1;
    loop {
        let start = i;
        while i < n && unsafe *(p + i) != b'/' {
            i += 1;
        }
        let raw = unsafe str::from_raw(p + start, i - start);
        let mut owned = String::new();
        let tok: str = if token_has_tilde(raw) {
            switch unescape_pointer_token(raw) {
                Some(s) => {
                    owned = s;
                    owned.as_str()
                },
                None => {
                    return None;
                },
            }
        } else {
            raw
        };
        cur = (switch cur.kind() {
            tape::JsonKind::Object => {
                switch cur.get(tok) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            tape::JsonKind::Array => {
                let idx = switch parse_pointer_index(tok) {
                    Some(k) => k,
                    None => {
                        return None;
                    },
                };
                switch cur.at(idx) {
                    Some(v) => v,
                    None => {
                        return None;
                    },
                }
            },
            _ => {
                return None;
            },
        });
        if i >= n {
            break;
        }
        i += 1;
    }
    return Some(cur);
}

// =========================================================================
// RFC 7396 JSON Merge Patch
// =========================================================================

/// Apply an RFC 7396 JSON Merge Patch `patch` in-place to `target`.
pub fn merge_patch_value(target: &mut jval::Value, patch: &jval::Value) {
    if let jval::Value::Object(pmap) = patch {
        let is_target_obj = switch target {
            jval::Value::Object(_) => true,
            _ => false,
        };
        if !is_target_obj {
            *target = jval::Value::object();
        }
        if let jval::Value::Object(tmap) = target {
            let mut it = (**pmap).iter();
            while let Some((k, pv)) = it.next() {
                if pv.is_null() {
                    let ks = k.as_str();
                    let _ = (**tmap).remove_by(&ks);
                } else {
                    let ks = k.as_str();
                    if let Some(existing) = (**tmap).get_mut_by(&ks) {
                        merge_patch_value(existing, pv);
                    } else {
                        let mut fresh = jval::Value::Null;
                        merge_patch_value(&mut fresh, pv);
                        (**tmap).insert(k.clone(), fresh);
                    }
                }
            }
        }
    } else {
        *target = patch.clone();
    }
}

/// Apply an RFC 7396 JSON Merge Patch `patch` to `target` inside the same [`jval::ValueArena`].
pub fn merge_patch_arena<'a>(arena: &'a jval::ValueArena, target: jval::ArenaValue<'a>, patch: jval::ArenaValue<'a>) jval::ArenaValue<
    'a
> {
    if let jval::ArenaValue::Object(pobj) = patch {
        let mut tobj = switch target {
            jval::ArenaValue::Object(o) => o,
            _ => arena.new_object(),
        };
        let mut it = pobj.iter();
        while let Some((k, pv)) = it.next() {
            if pv.is_null() {
                let _ = arena.object_remove(tobj, k);
            } else {
                let existing = switch tobj.get(k) {
                    Some(v) => v,
                    None => jval::ArenaValue::Null,
                };
                let merged = merge_patch_arena(arena, existing, pv);
                tobj = arena.object_insert(tobj, k, merged);
            }
        }
        return jval::ArenaValue::Object(tobj);
    }
    return patch;
}

/// Parse `patch_json` into `doc`'s arena and apply it as an RFC 7396 JSON Merge Patch to `doc`'s root.
pub fn merge_patch_doc(doc: &jval::ArenaDoc, patch_json: str) Result<Unit, tape::JsonError> {
    let patch_val = switch doc.arena().parse(patch_json) {
        Ok(v) => v,
        Err(e) => {
            return Err(e);
        },
    };
    let merged = merge_patch_arena(doc.arena(), doc.root(), patch_val);
    doc.set_root(merged);
    return Ok(Unit {});
}

// =========================================================================
// RFC 6902 JSON Patch + Diff
// =========================================================================

/// Failure reason for RFC 6902 JSON Patch evaluation.
@derive(Eq, Format)
pub enum PatchErrorKind {
    InvalidJson,
    NotAnArray,
    OpNotObject,
    MissingOp,
    UnknownOp,
    MissingPath,
    MissingValue,
    MissingFrom,
    InvalidPointer,
    PathNotFound,
    IndexOutOfBounds,
    TargetNotContainer,
    TestFailed,
    MoveIntoSelf,
}

/// Structured error returned by [`apply_patch_value`] and [`apply_patch_str`].
@derive(Eq, Format)
pub struct PatchError {
    pub kind: PatchErrorKind,
    pub op_index: usize,
}

extend PatchError {
    pub const fn new(kind: PatchErrorKind, op_index: usize) PatchError {
        return PatchError { kind: kind, op_index: op_index };
    }
}

// Navigate to the parent container of `tokens[0..len-1]`, returning `(parent, last_token)`.
fn resolve_parent_mut<'a, 'b>(root: &'a mut jval::Value, tokens: &'b Vector<String>, op_index: usize) Result<
    (&'a mut jval::Value, str<'b>),
    PatchError
> {
    let n = tokens.len();
    let mut cur: &'a mut jval::Value = root;
    let mut i: usize = 0;
    while i + 1 < n {
        let tok = tokens[i].as_str();
        cur = (switch cur {
            jval::Value::Object(m) => {
                switch (**m).get_mut_by(&tok) {
                    Some(v) => v,
                    None => {
                        return Err(PatchError::new(PathNotFound, op_index));
                    },
                }
            },
            jval::Value::Array(a) => {
                let idx = switch parse_pointer_index(tok) {
                    Some(k) => k,
                    None => {
                        return Err(PatchError::new(InvalidPointer, op_index));
                    },
                };
                if idx < (**a).len() {
                    &mut (**a)[idx]
                } else {
                    return Err(PatchError::new(IndexOutOfBounds, op_index));
                }
            },
            _ => {
                return Err(PatchError::new(TargetNotContainer, op_index));
            },
        });
        i += 1;
    }
    return Ok((cur, tokens[n - 1].as_str()));
}

fn patch_add(root: &mut jval::Value, path: str, val: jval::Value, op_index: usize) Result<Unit, PatchError> {
    let tokens = switch parse_json_pointer(path) {
        Some(t) => t,
        None => {
            return Err(PatchError::new(InvalidPointer, op_index));
        },
    };
    if tokens.len() == 0 {
        *root = val;
        return Ok(Unit {});
    }
    let (parent, last) = switch resolve_parent_mut(root, &tokens, op_index) {
        Ok(pair) => pair,
        Err(e) => {
            return Err(e);
        },
    };
    return switch parent {
        jval::Value::Object(m) => {
            (**m).insert(jval::CompactStr::from_str(last), val);
            Ok(Unit {})
        },
        jval::Value::Array(a) => {
            if last == "-" {
                (**a).push(val);
                Ok(Unit {})
            } else {
                let idx = switch parse_pointer_index(last) {
                    Some(k) => k,
                    None => {
                        return Err(PatchError::new(InvalidPointer, op_index));
                    },
                };
                if idx > (**a).len() {
                    return Err(PatchError::new(IndexOutOfBounds, op_index));
                }
                (**a).insert(idx, val);
                Ok(Unit {})
            }
        },
        _ => Err(PatchError::new(TargetNotContainer, op_index)),
    };
}

fn patch_remove(root: &mut jval::Value, path: str, op_index: usize) Result<jval::Value, PatchError> {
    let tokens = switch parse_json_pointer(path) {
        Some(t) => t,
        None => {
            return Err(PatchError::new(InvalidPointer, op_index));
        },
    };
    if tokens.len() == 0 {
        return Err(PatchError::new(InvalidPointer, op_index));
    }
    let (parent, last) = switch resolve_parent_mut(root, &tokens, op_index) {
        Ok(pair) => pair,
        Err(e) => {
            return Err(e);
        },
    };
    return switch parent {
        jval::Value::Object(m) => {
            switch (**m).remove_by(&last) {
                Some(v) => Ok(v),
                None => Err(PatchError::new(PathNotFound, op_index)),
            }
        },
        jval::Value::Array(a) => {
            let idx = switch parse_pointer_index(last) {
                Some(k) => k,
                None => {
                    return Err(PatchError::new(InvalidPointer, op_index));
                },
            };
            if idx >= (**a).len() {
                return Err(PatchError::new(IndexOutOfBounds, op_index));
            }
            switch (**a).remove(idx) {
                Some(v) => Ok(v),
                None => Err(PatchError::new(IndexOutOfBounds, op_index)),
            }
        },
        _ => Err(PatchError::new(TargetNotContainer, op_index)),
    };
}

fn patch_replace(root: &mut jval::Value, path: str, val: jval::Value, op_index: usize) Result<Unit, PatchError> {
    let tokens = switch parse_json_pointer(path) {
        Some(t) => t,
        None => {
            return Err(PatchError::new(InvalidPointer, op_index));
        },
    };
    if tokens.len() == 0 {
        *root = val;
        return Ok(Unit {});
    }
    let (parent, last) = switch resolve_parent_mut(root, &tokens, op_index) {
        Ok(pair) => pair,
        Err(e) => {
            return Err(e);
        },
    };
    return switch parent {
        jval::Value::Object(m) => {
            if let Some(slot) = (**m).get_mut_by(&last) {
                *slot = val;
                Ok(Unit {})
            } else {
                Err(PatchError::new(PathNotFound, op_index))
            }
        },
        jval::Value::Array(a) => {
            let idx = switch parse_pointer_index(last) {
                Some(k) => k,
                None => {
                    return Err(PatchError::new(InvalidPointer, op_index));
                },
            };
            if idx < (**a).len() {
                (**a)[idx] = val;
                Ok(Unit {})
            } else {
                Err(PatchError::new(IndexOutOfBounds, op_index))
            }
        },
        _ => Err(PatchError::new(TargetNotContainer, op_index)),
    };
}

// Check if `path` is a proper descendant of `from` (forbidden by RFC 6902 §4.4 `move`).
const fn is_proper_prefix_path(from: str, path: str) bool {
    let fl = from.len();
    let pl = path.len();
    if fl == 0 {
        return pl > 0;
    }
    if pl <= fl {
        return false;
    }
    let fp = from.ptr();
    let pp = path.ptr();
    for i in 0..fl {
        if unsafe *(fp + i) != unsafe *(pp + i) {
            return false;
        }
    }
    return unsafe *(pp + fl) == b'/';
}

/// Apply an RFC 6902 JSON Patch document `patch_doc` atomically to `target`.
///
/// If any operation fails, `target` is left completely unmodified.
pub fn apply_patch_value(target: &mut jval::Value, patch_doc: &jval::Value) Result<Unit, PatchError> {
    let ops = switch patch_doc {
        jval::Value::Array(a) => a,
        _ => {
            return Err(PatchError::new(NotAnArray, 0));
        },
    };
    let mut work = target.clone();
    let n = (**ops).len();
    for idx in 0..n {
        let op_val = &(**ops)[idx];
        let op_obj = switch op_val {
            jval::Value::Object(m) => m,
            _ => {
                return Err(PatchError::new(OpNotObject, idx));
            },
        };
        let op_name = switch (**op_obj).get_by(&"op") {
            Some(v) => {
                switch v.as_str() {
                    Some(s) => s,
                    None => {
                        return Err(PatchError::new(MissingOp, idx));
                    },
                }
            },
            None => {
                return Err(PatchError::new(MissingOp, idx));
            },
        };
        let path = switch (**op_obj).get_by(&"path") {
            Some(v) => {
                switch v.as_str() {
                    Some(s) => s,
                    None => {
                        return Err(PatchError::new(MissingPath, idx));
                    },
                }
            },
            None => {
                return Err(PatchError::new(MissingPath, idx));
            },
        };
        if op_name == "add" {
            let val = switch (**op_obj).get_by(&"value") {
                Some(v) => v.clone(),
                None => {
                    return Err(PatchError::new(MissingValue, idx));
                },
            };
            switch patch_add(&mut work, path, val, idx) {
                Ok(_) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        } else if op_name == "remove" {
            switch patch_remove(&mut work, path, idx) {
                Ok(_) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        } else if op_name == "replace" {
            let val = switch (**op_obj).get_by(&"value") {
                Some(v) => v.clone(),
                None => {
                    return Err(PatchError::new(MissingValue, idx));
                },
            };
            switch patch_replace(&mut work, path, val, idx) {
                Ok(_) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        } else if op_name == "move" {
            let from = switch (**op_obj).get_by(&"from") {
                Some(v) => {
                    switch v.as_str() {
                        Some(s) => s,
                        None => {
                            return Err(PatchError::new(MissingFrom, idx));
                        },
                    }
                },
                None => {
                    return Err(PatchError::new(MissingFrom, idx));
                },
            };
            if is_proper_prefix_path(from, path) {
                return Err(PatchError::new(MoveIntoSelf, idx));
            }
            if from == path {
                if value_at_pointer(&work, from).is_none() {
                    return Err(PatchError::new(PathNotFound, idx));
                }
            } else {
                let moved = switch patch_remove(&mut work, from, idx) {
                    Ok(v) => v,
                    Err(e) => {
                        return Err(e);
                    },
                };
                switch patch_add(&mut work, path, moved, idx) {
                    Ok(_) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            }
        } else if op_name == "copy" {
            let from = switch (**op_obj).get_by(&"from") {
                Some(v) => {
                    switch v.as_str() {
                        Some(s) => s,
                        None => {
                            return Err(PatchError::new(MissingFrom, idx));
                        },
                    }
                },
                None => {
                    return Err(PatchError::new(MissingFrom, idx));
                },
            };
            let copied = switch value_at_pointer(&work, from) {
                Some(v) => v.clone(),
                None => {
                    return Err(PatchError::new(PathNotFound, idx));
                },
            };
            switch patch_add(&mut work, path, copied, idx) {
                Ok(_) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        } else if op_name == "test" {
            let expected = switch (**op_obj).get_by(&"value") {
                Some(v) => v,
                None => {
                    return Err(PatchError::new(MissingValue, idx));
                },
            };
            switch value_at_pointer(&work, path) {
                Some(actual) => {
                    if !actual.equals(expected) {
                        return Err(PatchError::new(TestFailed, idx));
                    }
                },
                None => {
                    return Err(PatchError::new(PathNotFound, idx));
                },
            }
        } else {
            return Err(PatchError::new(UnknownOp, idx));
        }
    }
    *target = work;
    return Ok(Unit {});
}

/// Parse `patch_json` as an RFC 6902 JSON Patch document and apply it atomically to `target`.
pub fn apply_patch_str(target: &mut jval::Value, patch_json: str) Result<Unit, PatchError> {
    let patch_doc = switch jval::parse_value(patch_json) {
        Ok(v) => v,
        Err(_) => {
            return Err(PatchError::new(InvalidJson, 0));
        },
    };
    return apply_patch_value(target, &patch_doc);
}

fn push_diff_op(ops: &mut Vector<jval::Value>, op: str, path: str, val: Option<jval::Value>) {
    let mut obj = jval::Value::object();
    let _ = obj.insert("op", jval::Value::from_str(op));
    let _ = obj.insert("path", jval::Value::from_str(path));
    if let Some(v) = val {
        let _ = obj.insert("value", v);
    }
    ops.push(obj);
}

fn join_pointer_key(base: str, key: str) String {
    let esc = escape_pointer_token(key);
    let mut out = String::with_capacity(base.len() + 1 + esc.len());
    out.push_str(base);
    out.push_byte(b'/');
    out.push_str(&esc);
    return out;
}

fn join_pointer_index(base: str, idx: usize) String {
    let mut out = String::with_capacity(base.len() + 12);
    out.push_str(base);
    out.push_byte(b'/');
    out.push_u64(idx as u64);
    return out;
}

fn diff_recursive(from: &jval::Value, to: &jval::Value, path: str, ops: &mut Vector<jval::Value>) {
    if from.equals(to) {
        return;
    }
    switch (from, to) {
        (jval::Value::Object(fm), jval::Value::Object(tm)) => {
            let mut fit = (**fm).iter();
            while let Some((k, fv)) = fit.next() {
                let ks = k.as_str();
                let child_path = join_pointer_key(path, ks);
                if let Some(tv) = (**tm).get_by(&ks) {
                    diff_recursive(fv, tv, &child_path, ops);
                } else {
                    push_diff_op(ops, "remove", &child_path, None);
                }
            }
            let mut tit = (**tm).iter();
            while let Some((k, tv)) = tit.next() {
                let ks = k.as_str();
                if (**fm).get_by(&ks).is_none() {
                    let child_path = join_pointer_key(path, ks);
                    push_diff_op(ops, "add", &child_path, Some(tv.clone()));
                }
            }
        },
        (jval::Value::Array(fa), jval::Value::Array(ta)) => {
            let fl = (**fa).len();
            let tl = (**ta).len();
            let common = if fl < tl {
                fl
            } else {
                tl
            };
            for i in 0..common {
                let child_path = join_pointer_index(path, i);
                diff_recursive(&(**fa)[i], &(**ta)[i], &child_path, ops);
            }
            if tl > fl {
                let mut append_path = String::with_capacity(path.len() + 2);
                append_path.push_str(path);
                append_path.push_str("/-");
                for i in fl..tl {
                    push_diff_op(ops, "add", &append_path, Some((**ta)[i].clone()));
                }
            } else if fl > tl {
                // Remove from highest index downward so indices stay valid.
                let mut i = fl;
                while i > tl {
                    i -= 1;
                    let child_path = join_pointer_index(path, i);
                    push_diff_op(ops, "remove", &child_path, None);
                }
            }
        },
        _ => {
            push_diff_op(ops, "replace", path, Some(to.clone()));
        },
    }
}

/// Compute an RFC 6902 JSON Patch `Value::Array` transforming `from` into `to`.
pub fn diff_values(from: &jval::Value, to: &jval::Value) jval::Value {
    let mut ops = Vector::<jval::Value>::new();
    diff_recursive(from, to, "", &mut ops);
    return jval::Value::Array(Box::new(ops));
}
