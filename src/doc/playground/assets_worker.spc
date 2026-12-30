// Embedded playground Web Worker and WASI runtime script.

/// Return the Web Worker + WASI Preview 1 JS shim emitted as `play-worker.js`.
pub(package) const fn play_worker_js() str<'static> {
    return M"((function () {
  'use strict';

  var ENCODER = new TextEncoder();
  var DECODER = new TextDecoder('utf-8');

  var ESUCCESS = 0;
  var EBADF = 8;
  var EEXIST = 20;
  var EINVAL = 28;
  var EISDIR = 31;
  var ENOENT = 44;
  var ENOSYS = 52;
  var ENOTDIR = 54;
  var ENOTEMPTY = 55;

  var FILETYPE_CHAR = 2;
  var FILETYPE_DIR = 3;
  var FILETYPE_REG = 4;

  var OFLAG_CREAT = 1;
  var OFLAG_DIRECTORY = 2;
  var OFLAG_EXCL = 4;
  var OFLAG_TRUNC = 8;
  var FDFLAG_APPEND = 1;

  // Minimal ABI-exact WASI Preview 1 C headers matching `std/rt/libc.spc` so `super-c.wasm`
  // resolves `std` and `ffi` `extern "C"` blocks with zero external sysroot dependency.
  var WASI_SYSROOT_HEADERS = {
    'sysroot/include/errno.h': [
      '#ifndef _SC_WASI_ERRNO_H',
      '#define _SC_WASI_ERRNO_H',
      '#define E2BIG 1',
      '#define EACCES 2',
      '#define EADDRINUSE 3',
      '#define EADDRNOTAVAIL 4',
      '#define EAFNOSUPPORT 5',
      '#define EAGAIN 6',
      '#define EALREADY 7',
      '#define EBADF 8',
      '#define EBADMSG 9',
      '#define EBUSY 10',
      '#define ECANCELED 11',
      '#define ECHILD 12',
      '#define ECONNABORTED 13',
      '#define ECONNREFUSED 14',
      '#define ECONNRESET 15',
      '#define EDEADLK 16',
      '#define EDESTADDRREQ 17',
      '#define EDOM 18',
      '#define EDQUOT 19',
      '#define EEXIST 20',
      '#define EFAULT 21',
      '#define EFBIG 22',
      '#define EHOSTUNREACH 23',
      '#define EIDRM 24',
      '#define EILSEQ 25',
      '#define EINPROGRESS 26',
      '#define EINTR 27',
      '#define EINVAL 28',
      '#define EIO 29',
      '#define EISCONN 30',
      '#define EISDIR 31',
      '#define ELOOP 32',
      '#define EMFILE 33',
      '#define EMLINK 34',
      '#define EMSGSIZE 35',
      '#define EMULTIHOP 36',
      '#define ENAMETOOLONG 37',
      '#define ENETDOWN 38',
      '#define ENETRESET 39',
      '#define ENETUNREACH 40',
      '#define ENFILE 41',
      '#define ENOBUFS 42',
      '#define ENODEV 43',
      '#define ENOENT 44',
      '#define ENOEXEC 45',
      '#define ENOLCK 46',
      '#define ENOLINK 47',
      '#define ENOMEM 48',
      '#define ENOMSG 49',
      '#define ENOPROTOOPT 50',
      '#define ENOSPC 51',
      '#define ENOSYS 52',
      '#define ENOTCONN 53',
      '#define ENOTDIR 54',
      '#define ENOTEMPTY 55',
      '#define ENOTRECOVERABLE 56',
      '#define ENOTSOCK 57',
      '#define ENOTSUP 58',
      '#define ENOTTY 59',
      '#define ENXIO 60',
      '#define EOVERFLOW 61',
      '#define EOWNERDEAD 62',
      '#define EPERM 63',
      '#define EPIPE 64',
      '#define EPROTO 65',
      '#define EPROTONOSUPPORT 66',
      '#define EPROTOTYPE 67',
      '#define ERANGE 68',
      '#define EROFS 69',
      '#define ESPIPE 70',
      '#define ESRCH 71',
      '#define ESTALE 72',
      '#define ETIMEDOUT 73',
      '#define ETXTBSY 74',
      '#define EXDEV 75',
      '#define ENOTCAPABLE 76',
      '#define EOPNOTSUPP ENOTSUP',
      '#define EWOULDBLOCK EAGAIN',
      'extern _Thread_local int errno;',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/fcntl.h': [
      '#ifndef _SC_WASI_FCNTL_H',
      '#define _SC_WASI_FCNTL_H',
      'typedef unsigned int mode_t;',
      '#define O_APPEND 0x0001',
      '#define O_DSYNC 0x0002',
      '#define O_NONBLOCK 0x0004',
      '#define O_RSYNC 0x0008',
      '#define O_SYNC 0x0010',
      '#define O_CREAT (0x0001 << 12)',
      '#define O_DIRECTORY (0x0002 << 12)',
      '#define O_EXCL (0x0004 << 12)',
      '#define O_TRUNC (0x0008 << 12)',
      '#define O_NOFOLLOW (0x01000000)',
      '#define O_EXEC (0x02000000)',
      '#define O_RDONLY (0x04000000)',
      '#define O_SEARCH (0x08000000)',
      '#define O_WRONLY (0x10000000)',
      '#define O_CLOEXEC 0',
      '#define O_TTY_INIT 0',
      '#define O_NOCTTY 0',
      '#define O_RDWR (O_RDONLY | O_WRONLY)',
      '#define O_ACCMODE (O_EXEC | O_RDWR | O_SEARCH)',
      '#define F_GETFD 1',
      '#define F_SETFD 2',
      '#define F_GETFL 3',
      '#define F_SETFL 4',
      '#define FD_CLOEXEC 1',
      '#define AT_EACCESS 0',
      '#define AT_SYMLINK_NOFOLLOW 1',
      '#define AT_SYMLINK_FOLLOW 2',
      '#define AT_REMOVEDIR 4',
      '#define AT_FDCWD (-2)',
      '#define SEEK_SET 0',
      '#define SEEK_CUR 1',
      '#define SEEK_END 2',
      'int open(const char *, int, ...);',
      'int creat(const char *, mode_t);',
      'int fcntl(int, int, ...);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/time.h': [
      '#ifndef _SC_WASI_TIME_H',
      '#define _SC_WASI_TIME_H',
      'typedef long long time_t;',
      'typedef long long clock_t;',
      'struct __clockid;',
      'typedef const struct __clockid *clockid_t;',
      'struct timespec { time_t tv_sec; long tv_nsec; };',
      'struct tm {',
      '  int tm_sec; int tm_min; int tm_hour; int tm_mday; int tm_mon; int tm_year;',
      '  int tm_wday; int tm_yday; int tm_isdst; int __tm_gmtoff; const char *__tm_zone; int __tm_nsec;',
      '};',
      '#define CLOCK_REALTIME 0',
      '#define CLOCK_MONOTONIC 1',
      '#define CLOCK_PROCESS_CPUTIME_ID 2',
      '#define CLOCK_THREAD_CPUTIME_ID 3',
      'int clock_gettime(clockid_t, struct timespec *);',
      'int nanosleep(const struct timespec *, struct timespec *);',
      'time_t time(time_t *);',
      'struct tm *gmtime_r(const time_t *, struct tm *);',
      'struct tm *localtime_r(const time_t *, struct tm *);',
      'time_t mktime(struct tm *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/sys/stat.h': [
      '#ifndef _SC_WASI_SYS_STAT_H',
      '#define _SC_WASI_SYS_STAT_H',
      '#include <time.h>',
      'typedef unsigned int mode_t;',
      'typedef unsigned long long dev_t;',
      'typedef unsigned long long ino_t;',
      'typedef unsigned long long nlink_t;',
      'typedef unsigned int uid_t;',
      'typedef unsigned int gid_t;',
      'typedef long long off_t;',
      'typedef long blksize_t;',
      'typedef long long blkcnt_t;',
      '#define S_IFMT 0170000',
      '#define S_IFIFO 0010000',
      '#define S_IFCHR 0020000',
      '#define S_IFDIR 0040000',
      '#define S_IFBLK 0060000',
      '#define S_IFREG 0100000',
      '#define S_IFLNK 0120000',
      '#define S_IFSOCK 0140000',
      'struct stat {',
      '  dev_t st_dev; ino_t st_ino; nlink_t st_nlink; mode_t st_mode;',
      '  uid_t st_uid; gid_t st_gid; unsigned int __pad0; dev_t st_rdev;',
      '  off_t st_size; blksize_t st_blksize; blkcnt_t st_blocks;',
      '  struct timespec st_atim; struct timespec st_mtim; struct timespec st_ctim;',
      '  long long __reserved[3];',
      '};',
      'int stat(const char *, struct stat *);',
      'int lstat(const char *, struct stat *);',
      'int fstat(int, struct stat *);',
      'int mkdir(const char *, mode_t);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/dirent.h': [
      '#ifndef _SC_WASI_DIRENT_H',
      '#define _SC_WASI_DIRENT_H',
      'typedef struct __dirstream DIR;',
      'struct dirent { unsigned long long d_ino; unsigned char d_type; char d_name[]; };',
      'DIR *opendir(const char *);',
      'struct dirent *readdir(DIR *);',
      'int closedir(DIR *);',
      'void rewinddir(DIR *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/poll.h': [
      '#ifndef _SC_WASI_POLL_H',
      '#define _SC_WASI_POLL_H',
      'typedef unsigned long nfds_t;',
      'struct pollfd { int fd; short events; short revents; };',
      '#define POLLIN 1',
      '#define POLLOUT 2',
      '#define POLLERR 0x1000',
      '#define POLLHUP 0x2000',
      '#define POLLNVAL 0x4000',
      'int poll(struct pollfd *, nfds_t, int);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/stdio.h': [
      '#ifndef _SC_WASI_STDIO_H',
      '#define _SC_WASI_STDIO_H',
      'typedef struct _IO_FILE FILE;',
      'typedef unsigned long size_t;',
      'typedef long ssize_t;',
      'typedef long long off_t;',
      '#define EOF (-1)',
      '#define SEEK_SET 0',
      '#define SEEK_CUR 1',
      '#define SEEK_END 2',
      '#define BUFSIZ 4096',
      'extern FILE *stdin;',
      'extern FILE *stdout;',
      'extern FILE *stderr;',
      'FILE *fopen(const char *, const char *);',
      'int fclose(FILE *);',
      'int fflush(FILE *);',
      'size_t fread(void *, size_t, size_t, FILE *);',
      'size_t fwrite(const void *, size_t, size_t, FILE *);',
      'int fprintf(FILE *, const char *, ...);',
      'int printf(const char *, ...);',
      'int snprintf(char *, size_t, const char *, ...);',
      'int remove(const char *);',
      'int rename(const char *, const char *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/stdlib.h': [
      '#ifndef _SC_WASI_STDLIB_H',
      '#define _SC_WASI_STDLIB_H',
      'typedef unsigned long size_t;',
      'typedef struct { int quot; int rem; } div_t;',
      'typedef struct { long quot; long rem; } ldiv_t;',
      'typedef struct { long long quot; long long rem; } lldiv_t;',
      '#define EXIT_SUCCESS 0',
      '#define EXIT_FAILURE 1',
      '#define RAND_MAX 0x7fffffff',
      'void *malloc(size_t);',
      'void *calloc(size_t, size_t);',
      'void *realloc(void *, size_t);',
      'void free(void *);',
      'void abort(void);',
      'void exit(int);',
      'void _Exit(int);',
      'char *getenv(const char *);',
      'int setenv(const char *, const char *, int);',
      'int unsetenv(const char *);',
      'char *realpath(const char *, char *);',
      'double strtod(const char *, char **);',
      'long strtol(const char *, char **, int);',
      'long long strtoll(const char *, char **, int);',
      'unsigned long long strtoull(const char *, char **, int);',
      'void qsort(void *, size_t, size_t, int (*)(const void *, const void *));',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/string.h': [
      '#ifndef _SC_WASI_STRING_H',
      '#define _SC_WASI_STRING_H',
      'typedef unsigned long size_t;',
      'void *memcpy(void *, const void *, size_t);',
      'void *memmove(void *, const void *, size_t);',
      'void *memset(void *, int, size_t);',
      'int memcmp(const void *, const void *, size_t);',
      'void *memchr(const void *, int, size_t);',
      'size_t strlen(const char *);',
      'int strcmp(const char *, const char *);',
      'int strncmp(const char *, const char *, size_t);',
      'char *strerror(int);',
      'char *strdup(const char *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/unistd.h': [
      '#ifndef _SC_WASI_UNISTD_H',
      '#define _SC_WASI_UNISTD_H',
      'typedef unsigned long size_t;',
      'typedef long ssize_t;',
      'typedef long long off_t;',
      '#define STDIN_FILENO 0',
      '#define STDOUT_FILENO 1',
      '#define STDERR_FILENO 2',
      '#define F_OK 0',
      '#define R_OK 4',
      '#define W_OK 2',
      '#define X_OK 1',
      '#define SEEK_SET 0',
      '#define SEEK_CUR 1',
      '#define SEEK_END 2',
      'ssize_t read(int, void *, size_t);',
      'ssize_t write(int, const void *, size_t);',
      'ssize_t pread(int, void *, size_t, off_t);',
      'ssize_t pwrite(int, const void *, size_t, off_t);',
      'off_t lseek(int, off_t, int);',
      'int close(int);',
      'int fsync(int);',
      'int unlink(const char *);',
      'int rmdir(const char *);',
      'int isatty(int);',
      'char *getcwd(char *, size_t);',
      'int chdir(const char *);',
      'int access(const char *, int);',
      'ssize_t readlink(const char *, char *, size_t);',
      'int symlink(const char *, const char *);',
      'int link(const char *, const char *);',
      'int ftruncate(int, off_t);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/math.h': [
      '#ifndef _SC_WASI_MATH_H',
      '#define _SC_WASI_MATH_H',
      'double sin(double); double cos(double); double tan(double);',
      'double asin(double); double acos(double); double atan(double); double atan2(double, double);',
      'double sinh(double); double cosh(double); double tanh(double);',
      'double exp(double); double exp2(double); double expm1(double);',
      'double log(double); double log2(double); double log10(double); double log1p(double);',
      'double pow(double, double); double sqrt(double); double cbrt(double); double hypot(double, double);',
      'double fabs(double); double floor(double); double ceil(double); double trunc(double); double round(double);',
      'double fmod(double, double); double remainder(double, double); double copysign(double, double);',
      'double scalbn(double, int); double ldexp(double, int); double frexp(double, int *); double modf(double, double *);',
      'double fmin(double, double); double fmax(double, double); double fma(double, double, double);',
      'float sinf(float); float cosf(float); float tanf(float); float sqrtf(float); float fabsf(float);',
      'float powf(float, float); float expf(float); float logf(float); float floorf(float); float ceilf(float);',
      'float truncf(float); float roundf(float); float fmodf(float, float); float atan2f(float, float);',
      'float scalbnf(float, int); float copysignf(float, float);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/locale.h': [
      '#ifndef _SC_WASI_LOCALE_H',
      '#define _SC_WASI_LOCALE_H',
      'struct lconv {',
      '  char *decimal_point; char *thousands_sep; char *grouping; char *int_curr_symbol;',
      '  char *currency_symbol; char *mon_decimal_point; char *mon_thousands_sep; char *mon_grouping;',
      '  char *positive_sign; char *negative_sign; char int_frac_digits; char frac_digits;',
      '  char p_cs_precedes; char p_sep_by_space; char n_cs_precedes; char n_sep_by_space;',
      '  char p_sign_posn; char n_sign_posn; char int_p_cs_precedes; char int_p_sep_by_space;',
      '  char int_n_cs_precedes; char int_n_sep_by_space; char int_p_sign_posn; char int_n_sign_posn;',
      '};',
      'char *setlocale(int, const char *);',
      'struct lconv *localeconv(void);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/signal.h': [
      '#ifndef _SC_WASI_SIGNAL_H',
      '#define _SC_WASI_SIGNAL_H',
      '#define SIGINT 2',
      '#define SIGTERM 15',
      '#define SIGABRT 6',
      'int raise(int);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/wasi/api.h': [
      '#ifndef _SC_WASI_API_H',
      '#define _SC_WASI_API_H',
      'typedef unsigned short __wasi_errno_t;',
      'typedef unsigned long __wasi_size_t;',
      '__wasi_errno_t __wasi_random_get(unsigned char *buf, __wasi_size_t buf_len);',
      '__wasi_errno_t __wasi_sched_yield(void);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/wasi/libc-environ.h': [
      '#ifndef _SC_WASI_LIBC_ENVIRON_H',
      '#define _SC_WASI_LIBC_ENVIRON_H',
      'extern char **environ;',
      '#endif',
      ''
    ].join('\n')
  };

  function normPath(base, rel) {
    var raw = rel;
    if (!raw || raw.length === 0) return base || '/';
    if (raw[0] !== '/') {
      raw = (base === '/' ? '/' : base + '/') + raw;
    }
    var parts = raw.split('/');
    var out = [];
    for (var i = 0; i < parts.length; i++) {
      var p = parts[i];
      if (!p || p === '.') continue;
      if (p === '..') {
        if (out.length > 0) out.pop();
      } else {
        out.push(p);
      }
    }
    return '/' + out.join('/');
  }

  function dirnameOf(p) {
    if (p === '/') return '/';
    var idx = p.lastIndexOf('/');
    return idx <= 0 ? '/' : p.slice(0, idx);
  }

  function MemFS() {
    this.nextIno = 2n;
    this.nodes = new Map();
    var now = BigInt(Date.now()) * 1000000n;
    this.nodes.set('/', { kind: 'dir', ino: 1n, mtime: now });
  }

  MemFS.prototype.mkdirp = function (path) {
    var p = normPath('/', path);
    if (this.nodes.has(p)) return;
    var parts = p.split('/').filter(Boolean);
    var cur = '';
    var now = BigInt(Date.now()) * 1000000n;
    for (var i = 0; i < parts.length; i++) {
      cur += '/' + parts[i];
      if (!this.nodes.has(cur)) {
        this.nodes.set(cur, { kind: 'dir', ino: this.nextIno++, mtime: now });
      }
    }
  };

  MemFS.prototype.writeText = function (path, text) {
    this.writeBytes(path, ENCODER.encode(text));
  };

  MemFS.prototype.writeBytes = function (path, bytes) {
    var p = normPath('/', path);
    var dir = dirnameOf(p);
    this.mkdirp(dir);
    var copy = new Uint8Array(bytes.length);
    copy.set(bytes);
    var existing = this.nodes.get(p);
    var ino = existing ? existing.ino : this.nextIno++;
    this.nodes.set(p, { kind: 'file', ino: ino, data: copy, mtime: BigInt(Date.now()) * 1000000n });
  };

  MemFS.prototype.readBytes = function (path) {
    var n = this.nodes.get(normPath('/', path));
    return n && n.kind === 'file' ? n.data : null;
  };

  MemFS.prototype.readText = function (path) {
    var b = this.readBytes(path);
    return b ? DECODER.decode(b) : null;
  };

  MemFS.prototype.removeTree = function (prefix) {
    var p = normPath('/', prefix);
    var slash = p === '/' ? '/' : p + '/';
    var del = [];
    this.nodes.forEach(function (_, k) {
      if (k === p || k.indexOf(slash) === 0) del.push(k);
    });
    for (var i = 0; i < del.length; i++) {
      if (del[i] !== '/') this.nodes.delete(del[i]);
    }
  };

  MemFS.prototype.listChildren = function (dirPath) {
    var p = normPath('/', dirPath);
    var prefix = p === '/' ? '/' : p + '/';
    var out = [];
    this.nodes.forEach(function (node, k) {
      if (k === p || k.indexOf(prefix) !== 0) return;
      var rest = k.slice(prefix.length);
      if (rest.indexOf('/') === -1 && rest.length > 0) {
        out.push({ name: rest, node: node });
      }
    });
    out.sort(function (a, b) { return a.name < b.name ? -1 : a.name > b.name ? 1 : 0; });
    return out;
  };

  function WasiExit(code) {
    this.code = code;
  }

  function isSharedBuf(buf) {
    return typeof SharedArrayBuffer !== 'undefined' && buf instanceof SharedArrayBuffer;
  }

  function readUlebJs(bytes, st) {
    var r = 0;
    var sh = 0;
    for (;;) {
      var b = bytes[st.p++];
      r |= (b & 0x7f) << sh;
      if ((b & 0x80) === 0) return r >>> 0;
      sh += 7;
    }
  }

  function parseMemoryImport(bytes) {
    if (!bytes || bytes.length < 8) return null;
    var st = { p: 8 };
    while (st.p < bytes.length) {
      var id = bytes[st.p++];
      var len = readUlebJs(bytes, st);
      var end = st.p + len;
      if (id === 2) {
        var count = readUlebJs(bytes, st);
        for (var i = 0; i < count; i++) {
          var mlen = readUlebJs(bytes, st);
          var mod = DECODER.decode(bytes.subarray(st.p, st.p + mlen));
          st.p += mlen;
          var nlen = readUlebJs(bytes, st);
          var name = DECODER.decode(bytes.subarray(st.p, st.p + nlen));
          st.p += nlen;
          var kind = bytes[st.p++];
          if (kind === 0) {
            readUlebJs(bytes, st);
          } else if (kind === 1) {
            st.p++;
            var tfl = readUlebJs(bytes, st);
            readUlebJs(bytes, st);
            if (tfl & 1) readUlebJs(bytes, st);
          } else if (kind === 2) {
            var mfl = readUlebJs(bytes, st);
            var initial = readUlebJs(bytes, st);
            var maximum = (mfl & 1) ? readUlebJs(bytes, st) : undefined;
            var shared = (mfl & 2) !== 0;
            if (mod === 'env' && name === 'memory') {
              return { initial: initial, maximum: maximum, shared: shared };
            }
          } else if (kind === 3) {
            st.p += 2;
          }
        }
        return null;
      }
      st.p = end;
    }
    return null;
  }

  function moduleHasThreadSpawn(mod) {
    if (!mod || typeof WebAssembly.Module.imports !== 'function') return false;
    var imps = WebAssembly.Module.imports(mod);
    for (var i = 0; i < imps.length; i++) {
      if (imps[i].module === 'wasi' && imps[i].name === 'thread-spawn') return true;
    }
    return false;
  }

  function moduleImportsMemory(mod) {
    if (!mod || typeof WebAssembly.Module.imports !== 'function') return false;
    var imps = WebAssembly.Module.imports(mod);
    for (var i = 0; i < imps.length; i++) {
      if (imps[i].module === 'env' && imps[i].name === 'memory') return true;
    }
    return false;
  }

  function snapshotMemFs(fs) {
    var out = [];
    fs.nodes.forEach(function (node, path) {
      if (node.kind === 'file') {
        out.push([path, 1, node.data, node.ino, node.mtime]);
      } else {
        out.push([path, 0, null, node.ino, node.mtime]);
      }
    });
    return out;
  }

  var POOL_MAX = 32;
  var POOL_HDR = 4;
  var POOL_STRIDE = 4;
  var SLOT_UNINIT = 0;
  var SLOT_IDLE = 1;
  var SLOT_CLAIMING = 2;
  var SLOT_BUSY = 3;
  var SLOT_REBIND = 4;
  var SLOT_DEAD = 5;
  var IO_BUF_BYTES = 1048576;

  var THREAD_WORKER_SRC = [
    '(function(){',
    '  var DEC = new TextDecoder();',
    '  var ENC = new TextEncoder();',
    '  var POOL_MAX = 32, POOL_HDR = 4, POOL_STRIDE = 4;',
    '  var SLOT_IDLE = 1, SLOT_CLAIMING = 2, SLOT_BUSY = 3, SLOT_REBIND = 4, SLOT_DEAD = 5;',
    '  var cachedMod = null, cachedMemory = null, cachedInst = null;',
    '  var poolBuf = null, pool = null, workerUrl = null;',
    '  var currentRunId = 0, currentArgs = [], currentEnvList = [], currentFsSnap = [], currentIoBuf = null;',
    '  var ioHdr = null, ioBytes = null;',
    '  var encArgs = [], encEnv = [];',
    '  var nodes = new Map(), fds = new Map(), nextFd = 4, currentTid = 0;',
    '  function dv() { return new DataView(cachedMemory.buffer); }',
    '  function u8() { return new Uint8Array(cachedMemory.buffer); }',
    '  function rstr(p, l) { return DEC.decode(u8().slice(p, p + l)); }',
    '  function norm(p) {',
    '    var parts = p.split("/"), st = [];',
    '    for (var i = 0; i < parts.length; i++) {',
    '      var s = parts[i]; if (!s || s === ".") continue;',
    '      if (s === "..") { if (st.length) st.pop(); } else st.push(s);',
    '    }',
    '    return "/" + st.join("/");',
    '  }',
    '  function resolve(dirfd, p, l) {',
    '    var e = fds.get(dirfd); if (!e || !e.path) return null;',
    '    var rel = rstr(p, l);',
    '    return norm((e.path === "/" ? "/" : e.path + "/") + rel);',
    '  }',
    '  function wstat(ptr, n) {',
    '    var v = dv();',
    '    v.setBigUint64(ptr + 0, 1n, true); v.setBigUint64(ptr + 8, BigInt(n.ino || 1), true);',
    '    v.setUint8(ptr + 16, n.kind === "dir" ? 3 : 4); v.setBigUint64(ptr + 24, 1n, true);',
    '    v.setBigUint64(ptr + 32, BigInt(n.kind === "file" ? n.data.length : 0), true);',
    '    v.setBigUint64(ptr + 40, BigInt(n.mtime || 0), true);',
    '    v.setBigUint64(ptr + 48, BigInt(n.mtime || 0), true);',
    '    v.setBigUint64(ptr + 56, BigInt(n.mtime || 0), true);',
    '  }',
    '  function writeSharedStdio(fd, bytes) {',
    '    if (!ioHdr || !ioBytes || !bytes || bytes.length === 0) return;',
    '    while (Atomics.compareExchange(ioHdr, 0, 0, 1) !== 0) {}',
    '    try {',
    '      var tail = Atomics.load(ioHdr, 1);',
    '      var need = 5 + bytes.length;',
    '      if (tail + need <= ioBytes.length) {',
    '        ioBytes[tail] = fd & 0xff;',
    '        ioBytes[tail + 1] = bytes.length & 0xff;',
    '        ioBytes[tail + 2] = (bytes.length >>> 8) & 0xff;',
    '        ioBytes[tail + 3] = (bytes.length >>> 16) & 0xff;',
    '        ioBytes[tail + 4] = (bytes.length >>> 24) & 0xff;',
    '        ioBytes.set(bytes, tail + 5);',
    '        Atomics.store(ioHdr, 1, tail + need);',
    '      } else {',
    '        var avail = ioBytes.length - tail - 5;',
    '        if (avail > 0) {',
    '          ioBytes[tail] = fd & 0xff;',
    '          ioBytes[tail + 1] = avail & 0xff;',
    '          ioBytes[tail + 2] = (avail >>> 8) & 0xff;',
    '          ioBytes[tail + 3] = (avail >>> 16) & 0xff;',
    '          ioBytes[tail + 4] = (avail >>> 24) & 0xff;',
    '          ioBytes.set(bytes.subarray(0, avail), tail + 5);',
    '          Atomics.store(ioHdr, 1, tail + 5 + avail);',
    '          Atomics.add(ioHdr, 2, bytes.length - avail);',
    '        } else {',
    '          Atomics.add(ioHdr, 2, bytes.length);',
    '        }',
    '      }',
    '    } finally {',
    '      Atomics.store(ioHdr, 0, 0);',
    '    }',
    '  }',
    '  function nestedThreadSpawn(startArg) {',
    '    if (!pool) return -1;',
    '    var tid = Atomics.add(pool, 0, 1) + 1;',
    '    var arg32 = startArg | 0;',
    '    var created = Math.min(Atomics.load(pool, 1), POOL_MAX);',
    '    for (var s = 0; s < created; s++) {',
    '      var b = POOL_HDR + s * POOL_STRIDE;',
    '      if (Atomics.load(pool, b + 3) === currentRunId && Atomics.compareExchange(pool, b, SLOT_IDLE, SLOT_CLAIMING) === SLOT_IDLE) {',
    '        if (Atomics.load(pool, b + 3) === currentRunId) {',
    '          Atomics.store(pool, b + 1, tid);',
    '          Atomics.store(pool, b + 2, arg32);',
    '          Atomics.store(pool, b, SLOT_BUSY);',
    '          Atomics.notify(pool, b, 1);',
    '          return tid;',
    '        }',
    '        Atomics.store(pool, b, SLOT_IDLE);',
    '        Atomics.notify(pool, b, 1);',
    '      }',
    '    }',
    '    if (workerUrl && typeof Worker !== "undefined") {',
    '      try {',
    '        var nw = new Worker(workerUrl);',
    '        nw.postMessage({',
    '          type: "oneshot", poolBuf: poolBuf, workerUrl: workerUrl, runId: currentRunId,',
    '          mod: cachedMod, memory: cachedMemory, tid: tid, startArg: arg32,',
    '          args: currentArgs, envList: currentEnvList, fsSnap: currentFsSnap, ioBuf: currentIoBuf',
    '        });',
    '        return tid;',
    '      } catch (_) {}',
    '    }',
    '    return -1;',
    '  }',
    '  var wasi = {',
    '    args_sizes_get: function(ap, sp) { var v = dv(); v.setUint32(ap, encArgs.length, true); var tot = 0; for (var i=0;i<encArgs.length;i++) tot += encArgs[i].length; v.setUint32(sp, tot, true); return 0; },',
    '    args_get: function(ap, bp) { var v = dv(), m = u8(), o = bp; for (var i=0;i<encArgs.length;i++) { v.setUint32(ap+i*4, o, true); m.set(encArgs[i], o); o += encArgs[i].length; } return 0; },',
    '    environ_sizes_get: function(cp, sp) { var v = dv(); v.setUint32(cp, encEnv.length, true); var tot = 0; for (var i=0;i<encEnv.length;i++) tot += encEnv[i].length; v.setUint32(sp, tot, true); return 0; },',
    '    environ_get: function(ep, bp) { var v = dv(), m = u8(), o = bp; for (var i=0;i<encEnv.length;i++) { v.setUint32(ep+i*4, o, true); m.set(encEnv[i], o); o += encEnv[i].length; } return 0; },',
    '    clock_time_get: function(cid, _pr, tp) { var ns = BigInt(Math.round((cid === 0 ? Date.now() : performance.now()) * 1000000)); dv().setBigUint64(tp, ns, true); return 0; },',
    '    random_get: function(bp, bl) { var m = u8(), tmp = new Uint8Array(Math.min(bl, 65536)); for (var o=0;o<bl;o+=tmp.length) { var ch = tmp.subarray(0, Math.min(tmp.length, bl-o)); crypto.getRandomValues(ch); m.set(ch, bp+o); } return 0; },',
    '    sched_yield: function() { return 0; },',
    '    proc_exit: function(code) { if (code !== 0) { writeSharedStdio(2, ENC.encode("worker " + currentTid + " proc_exit(" + code + ")\\n")); if (pool) Atomics.store(pool, 3, 1); } throw { __wasiExit: true, code: code }; },',
    '    poll_oneoff: function(_i,_o,_n,np) { dv().setUint32(np, 0, true); return 0; },',
    '    fd_prestat_get: function(fd, bp) { var e = fds.get(fd); if (!e || e.kind !== "preopen") return 8; var v = dv(); v.setUint8(bp, 0); v.setUint32(bp+4, ENC.encode(e.path).length, true); return 0; },',
    '    fd_prestat_dir_name: function(fd, pp, pl) { var e = fds.get(fd); if (!e || e.kind !== "preopen") return 8; u8().set(ENC.encode(e.path).subarray(0, pl), pp); return 0; },',
    '    fd_fdstat_get: function(fd, bp) { var e = fds.get(fd); if (!e) return 8; var v = dv(); v.setUint8(bp, e.kind === "stdio" ? 2 : (e.kind === "file" ? 4 : 3)); v.setUint16(bp+2, 0, true); v.setBigUint64(bp+8, 0xffffffffn, true); v.setBigUint64(bp+16, 0xffffffffn, true); return 0; },',
    '    fd_fdstat_set_flags: function() { return 0; },',
    '    fd_filestat_get: function(fd, bp) { var e = fds.get(fd); if (!e) return 8; if (e.kind === "stdio") { wstat(bp, { kind: "file", data: new Uint8Array(0), ino: fd, mtime: 0 }); return 0; } var n = nodes.get(e.path); if (!n) return 44; wstat(bp, n); return 0; },',
    '    fd_close: function(fd) { fds.delete(fd); return 0; },',
    '    fd_sync: function() { return 0; },',
    '    fd_seek: function(fd, off, wh, np) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var n = nodes.get(e.path); var sz = n ? n.data.length : 0; var d = Number(off); var p = wh === 0 ? d : (wh === 1 ? e.pos + d : sz + d); if (p < 0) return 28; e.pos = p; dv().setBigUint64(np, BigInt(p), true); return 0; },',
    '    fd_read: function(fd, iovs, n, outp) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var nd = nodes.get(e.path); if (!nd) return 8; var v = dv(), m = u8(), tot = 0; for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); var k = Math.min(l, Math.max(0, nd.data.length - e.pos)); if (k > 0) { m.set(nd.data.subarray(e.pos, e.pos+k), p); e.pos += k; tot += k; } } v.setUint32(outp, tot, true); return 0; },',
    '    fd_pread: function(fd, iovs, n, off, outp) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var nd = nodes.get(e.path); if (!nd) return 8; var v = dv(), m = u8(), pos = Number(off), tot = 0; for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); var k = Math.min(l, Math.max(0, nd.data.length - pos)); if (k > 0) { m.set(nd.data.subarray(pos, pos+k), p); pos += k; tot += k; } } v.setUint32(outp, tot, true); return 0; },',
    '    fd_write: function(fd, iovs, n, outp) { var e = fds.get(fd); if (!e) return 8; var v = dv(), m = u8(), tot = 0; for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); if (l > 0) { var chunk = m.slice(p, p+l); if (e.kind === "stdio") { if (e.fd === 1 || e.fd === 2) writeSharedStdio(e.fd, chunk); } else if (e.kind === "file") { var nd = nodes.get(e.path); if (nd) { var end = e.pos + l; if (end > nd.data.length) { var nb = new Uint8Array(end); nb.set(nd.data); nd.data = nb; } nd.data.set(chunk, e.pos); e.pos = end; } } } tot += l; } v.setUint32(outp, tot, true); return 0; },',
    '    fd_pwrite: function(fd, iovs, n, off, outp) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var v = dv(), m = u8(), pos = Number(off), tot = 0, nd = nodes.get(e.path); for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); if (nd) { var chunk = m.slice(p, p+l); var end = pos + l; if (end > nd.data.length) { var nb = new Uint8Array(end); nb.set(nd.data); nd.data = nb; } nd.data.set(chunk, pos); pos = end; } tot += l; } v.setUint32(outp, tot, true); return 0; },',
    '    fd_readdir: function(fd, bp, bl, ck, outp) { dv().setUint32(outp, 0, true); return 0; },',
    '    fd_renumber: function(a, b) { var e = fds.get(a); if (!e) return 8; fds.set(b, e); fds.delete(a); return 0; },',
    '    path_open: function(dirfd, _df, pp, pl, oflags, _rb, _ri, _ff, outp) { var full = resolve(dirfd, pp, pl); if (!full) return 8; var nd = nodes.get(full); if (!nd) { if (oflags & 1) { nd = { kind: "file", data: new Uint8Array(0), ino: nextFd + 1000, mtime: 0 }; nodes.set(full, nd); } else return 44; } if ((oflags & 2) && nd.kind !== "dir") return 54; if ((oflags & 8) && nd.kind === "file") nd.data = new Uint8Array(0); var fd = nextFd++; fds.set(fd, { kind: nd.kind, path: full, pos: 0, flags: 0 }); dv().setUint32(outp, fd, true); return 0; },',
    '    path_filestat_get: function(dirfd, _fl, pp, pl, bp) { var full = resolve(dirfd, pp, pl); if (!full) return 8; var nd = nodes.get(full); if (!nd) return 44; wstat(bp, nd); return 0; },',
    '    path_filestat_set_times: function() { return 0; },',
    '    path_create_directory: function(dirfd, pp, pl) { var full = resolve(dirfd, pp, pl); if (!full) return 8; if (!nodes.has(full)) nodes.set(full, { kind: "dir", ino: nextFd + 1000, mtime: 0 }); return 0; },',
    '    path_unlink_file: function(dirfd, pp, pl) { var full = resolve(dirfd, pp, pl); if (!full) return 8; nodes.delete(full); return 0; },',
    '    path_remove_directory: function(dirfd, pp, pl) { var full = resolve(dirfd, pp, pl); if (!full) return 8; nodes.delete(full); return 0; },',
    '    path_rename: function(od, op, ol, nd, np, nl) { var s = resolve(od, op, ol), t = resolve(nd, np, nl); if (!s || !t) return 8; var node = nodes.get(s); if (!node) return 44; nodes.set(t, node); nodes.delete(s); return 0; },',
    '    path_readlink: function() { return 28; },',
    '    path_link: function() { return 52; },',
    '    path_symlink: function() { return 52; }',
    '  };',
    '  function applyBind(d) {',
    '    if (d.poolBuf) { poolBuf = d.poolBuf; pool = new Int32Array(poolBuf); }',
    '    if (d.workerUrl) workerUrl = d.workerUrl;',
    '    currentRunId = d.runId || 0;',
    '    currentArgs = d.args || [];',
    '    currentEnvList = d.envList || [];',
    '    currentFsSnap = d.fsSnap || [];',
    '    currentIoBuf = d.ioBuf || null;',
    '    ioHdr = currentIoBuf ? new Int32Array(currentIoBuf, 0, 4) : null;',
    '    ioBytes = currentIoBuf ? new Uint8Array(currentIoBuf, 16) : null;',
    '    encArgs = currentArgs.map(function(s){ return ENC.encode(s + "\\0"); });',
    '    encEnv = currentEnvList.map(function(s){ return ENC.encode(s + "\\0"); });',
    '    nodes = new Map();',
    '    for (var i = 0; i < currentFsSnap.length; i++) {',
    '      var e = currentFsSnap[i];',
    '      nodes.set(e[0], e[1] === 1 ? { kind: "file", data: e[2], ino: e[3], mtime: e[4] } : { kind: "dir", ino: e[3], mtime: e[4] });',
    '    }',
    '    fds = new Map();',
    '    fds.set(0, { kind: "stdio", fd: 0 });',
    '    fds.set(1, { kind: "stdio", fd: 1 });',
    '    fds.set(2, { kind: "stdio", fd: 2 });',
    '    fds.set(3, { kind: "preopen", path: "/", pos: 0, flags: 0 });',
    '    nextFd = 4;',
    '    if (d.mod !== cachedMod || d.memory !== cachedMemory || !cachedInst) {',
    '      cachedMod = d.mod;',
    '      cachedMemory = d.memory;',
    '      cachedInst = new WebAssembly.Instance(cachedMod, { env: { memory: cachedMemory }, wasi_snapshot_preview1: wasi, wasi: { "thread-spawn": nestedThreadSpawn } });',
    '    }',
    '  }',
    '  function runTask(tid, startArg) {',
    '    currentTid = tid;',
    '    try {',
    '      cachedInst.exports.wasi_thread_start(tid, startArg);',
    '      currentTid = 0;',
    '      return true;',
    '    } catch (err) {',
    '      currentTid = 0;',
    '      if (err && err.__wasiExit && err.code === 0) return true;',
    '      if (!(err && err.__wasiExit)) {',
    '        writeSharedStdio(2, ENC.encode("worker " + tid + " trap: " + String(err) + "\\n"));',
    '        if (pool) Atomics.store(pool, 3, 1);',
    '      }',
    '      return false;',
    '    }',
    '  }',
    '  self.onmessage = function(ev) {',
    '    var d = ev.data;',
    '    try {',
    '      applyBind(d);',
    '    } catch (err) {',
    '      writeSharedStdio(2, ENC.encode("worker init error: " + String(err) + "\\n"));',
    '      if (pool) Atomics.store(pool, 3, 1);',
    '      if (d.type === "bind" && pool) Atomics.store(pool, POOL_HDR + d.slot * POOL_STRIDE, SLOT_DEAD);',
    '      else self.close();',
    '      return;',
    '    }',
    '    if (d.type === "oneshot") {',
    '      runTask(d.tid, d.startArg);',
    '      self.close();',
    '      return;',
    '    }',
    '    var base = POOL_HDR + d.slot * POOL_STRIDE;',
    '    Atomics.store(pool, base + 3, currentRunId);',
    '    Atomics.store(pool, base, SLOT_BUSY);',
    '    if (!runTask(d.tid, d.startArg)) {',
    '      Atomics.store(pool, base, SLOT_DEAD);',
    '      return;',
    '    }',
    '    Atomics.store(pool, base, SLOT_IDLE);',
    '    for (;;) {',
    '      var st = Atomics.load(pool, base);',
    '      if (st === SLOT_BUSY) {',
    '        var ntid = Atomics.load(pool, base + 1);',
    '        var narg = Atomics.load(pool, base + 2);',
    '        if (!runTask(ntid, narg)) {',
    '          Atomics.store(pool, base, SLOT_DEAD);',
    '          return;',
    '        }',
    '        Atomics.store(pool, base, SLOT_IDLE);',
    '        continue;',
    '      }',
    '      if (st === SLOT_REBIND || st === SLOT_DEAD) return;',
    '      if (st === SLOT_CLAIMING) { Atomics.wait(pool, base, SLOT_CLAIMING); continue; }',
    '      Atomics.wait(pool, base, SLOT_IDLE);',
    '    }',
    '  };',
    '})();'
  ].join('\n');

  var threadWorkerBlobUrl = null;
  function getThreadWorkerUrl() {
    if (!threadWorkerBlobUrl && typeof Blob !== 'undefined' && typeof URL !== 'undefined' && typeof URL.createObjectURL === 'function') {
      threadWorkerBlobUrl = URL.createObjectURL(new Blob([THREAD_WORKER_SRC], { type: 'application/javascript' }));
    }
    return threadWorkerBlobUrl;
  }

  var threadPool = {
    poolBuf: null,
    pool: null,
    workers: [],
    nextRunId: 0
  };

  function ensureThreadPool() {
    if (!threadPool.poolBuf && typeof SharedArrayBuffer !== 'undefined') {
      threadPool.poolBuf = new SharedArrayBuffer((POOL_HDR + POOL_MAX * POOL_STRIDE) * 4);
      threadPool.pool = new Int32Array(threadPool.poolBuf);
      threadPool.workers = new Array(POOL_MAX);
    }
    return threadPool;
  }

  function resetThreadPool() {
    for (var i = 0; i < threadPool.workers.length; i++) {
      if (threadPool.workers[i]) {
        try { threadPool.workers[i].terminate(); } catch (_) {}
        threadPool.workers[i] = null;
      }
    }
    threadPool.workers = [];
    threadPool.poolBuf = null;
    threadPool.pool = null;
  }

  function createWasiInstance(module, fs, args, envList, stdinText) {
    var memory = null;
    var stdoutChunks = [];
    var stderrChunks = [];
    var ioBuf = null;
    var ioHdr = null;
    var ioBytes = null;
    var activePool = null;
    var stdinBytes = stdinText ? ENCODER.encode(stdinText) : new Uint8Array(0);
    var stdinPos = 0;

    function drainWorkerIo() {
      if (!ioHdr || !ioBytes) return;
      while (Atomics.compareExchange(ioHdr, 0, 0, 1) !== 0) {}
      try {
        var tail = Atomics.load(ioHdr, 1);
        var pos = 0;
        while (pos + 5 <= tail) {
          var wfd = ioBytes[pos];
          var wlen = (ioBytes[pos + 1] | (ioBytes[pos + 2] << 8) | (ioBytes[pos + 3] << 16) | (ioBytes[pos + 4] << 24)) >>> 0;
          pos += 5;
          if (pos + wlen > tail) break;
          if (wlen > 0) {
            var copy = ioBytes.slice(pos, pos + wlen);
            if (wfd === 1) stdoutChunks.push(copy);
            else if (wfd === 2) stderrChunks.push(copy);
          }
          pos += wlen;
        }
        Atomics.store(ioHdr, 1, 0);
      } finally {
        Atomics.store(ioHdr, 0, 0);
      }
    }
    var fds = new Map();
    fds.set(0, { kind: 'stdio', fd: 0 });
    fds.set(1, { kind: 'stdio', fd: 1 });
    fds.set(2, { kind: 'stdio', fd: 2 });
    fds.set(3, { kind: 'preopen', path: '/', pos: 0, flags: 0 });
    var nextFd = 4;

    function dv() { return new DataView(memory.buffer); }
    function u8() { return new Uint8Array(memory.buffer); }

    function readStr(ptr, len) {
      var slice = u8().subarray(ptr, ptr + len);
      return DECODER.decode(isSharedBuf(memory.buffer) ? slice.slice() : slice);
    }

    function writeFilestat(bufPtr, node) {
      var v = dv();
      v.setBigUint64(bufPtr + 0, 1n, true);
      v.setBigUint64(bufPtr + 8, node.ino, true);
      v.setUint8(bufPtr + 16, node.kind === 'dir' ? FILETYPE_DIR : FILETYPE_REG);
      v.setBigUint64(bufPtr + 24, 1n, true);
      v.setBigUint64(bufPtr + 32, BigInt(node.kind === 'file' ? node.data.length : 0), true);
      v.setBigUint64(bufPtr + 40, node.mtime, true);
      v.setBigUint64(bufPtr + 48, node.mtime, true);
      v.setBigUint64(bufPtr + 56, node.mtime, true);
    }

    function resolveFromDir(dirfd, pathPtr, pathLen) {
      var entry = fds.get(dirfd);
      if (!entry || (entry.kind !== 'preopen' && entry.kind !== 'dir')) return null;
      var rel = readStr(pathPtr, pathLen);
      return normPath(entry.path, rel);
    }

    var encArgs = args.map(function (a) { return ENCODER.encode(a + '\0'); });
    var encEnv = envList.map(function (e) { return ENCODER.encode(e + '\0'); });

    function writeIo(fd, iovsPtr, iovsLen, offset, useOffset, nwrittenPtr) {
      var entry = fds.get(fd);
      if (!entry) return EBADF;
      var v = dv();
      var mem = u8();
      var total = 0;
      if (entry.kind === 'stdio') {
        drainWorkerIo();
        for (var i = 0; i < iovsLen; i++) {
          var ptr = v.getUint32(iovsPtr + i * 8, true);
          var len = v.getUint32(iovsPtr + i * 8 + 4, true);
          if (len > 0) {
            var slice = mem.slice(ptr, ptr + len);
            if (fd === 1) stdoutChunks.push(slice);
            else if (fd === 2) stderrChunks.push(slice);
            total += len;
          }
        }
        v.setUint32(nwrittenPtr, total, true);
        return ESUCCESS;
      }
      if (entry.kind !== 'file') return EISDIR;
      var node = fs.nodes.get(entry.path);
      if (!node || node.kind !== 'file') return EBADF;
      var pos = useOffset ? Number(offset) : ((entry.flags & FDFLAG_APPEND) ? node.data.length : entry.pos);
      for (var j = 0; j < iovsLen; j++) {
        var bptr = v.getUint32(iovsPtr + j * 8, true);
        var blen = v.getUint32(iovsPtr + j * 8 + 4, true);
        if (blen === 0) continue;
        var end = pos + blen;
        if (end > node.data.length) {
          var grown = new Uint8Array(end);
          grown.set(node.data);
          node.data = grown;
        }
        node.data.set(mem.subarray(bptr, bptr + blen), pos);
        pos += blen;
        total += blen;
      }
      node.mtime = BigInt(Date.now()) * 1000000n;
      if (!useOffset) entry.pos = pos;
      v.setUint32(nwrittenPtr, total, true);
      return ESUCCESS;
    }

    function readIo(fd, iovsPtr, iovsLen, offset, useOffset, nreadPtr) {
      var entry = fds.get(fd);
      if (!entry) return EBADF;
      var v = dv();
      if (entry.kind === 'stdio') {
        var mem0 = u8();
        var tot0 = 0;
        if (fd === 0) {
          for (var s0 = 0; s0 < iovsLen; s0++) {
            var p0 = v.getUint32(iovsPtr + s0 * 8, true);
            var l0 = v.getUint32(iovsPtr + s0 * 8 + 4, true);
            if (l0 === 0 || stdinPos >= stdinBytes.length) continue;
            var n0 = Math.min(l0, stdinBytes.length - stdinPos);
            mem0.set(stdinBytes.subarray(stdinPos, stdinPos + n0), p0);
            stdinPos += n0;
            tot0 += n0;
          }
        }
        v.setUint32(nreadPtr, tot0, true);
        return ESUCCESS;
      }
      if (entry.kind !== 'file') return EISDIR;
      var node = fs.nodes.get(entry.path);
      if (!node || node.kind !== 'file') return EBADF;
      var mem = u8();
      var pos = useOffset ? Number(offset) : entry.pos;
      var total = 0;
      for (var i = 0; i < iovsLen; i++) {
        var ptr = v.getUint32(iovsPtr + i * 8, true);
        var len = v.getUint32(iovsPtr + i * 8 + 4, true);
        if (len === 0 || pos >= node.data.length) continue;
        var n = Math.min(len, node.data.length - pos);
        mem.set(node.data.subarray(pos, pos + n), ptr);
        pos += n;
        total += n;
      }
      if (!useOffset) entry.pos = pos;
      v.setUint32(nreadPtr, total, true);
      return ESUCCESS;
    }

    var wasi = {
      args_sizes_get: function (argcPtr, bufSizePtr) {
        var v = dv();
        v.setUint32(argcPtr, encArgs.length, true);
        var sum = 0;
        for (var i = 0; i < encArgs.length; i++) sum += encArgs[i].length;
        v.setUint32(bufSizePtr, sum, true);
        return ESUCCESS;
      },
      args_get: function (argvPtr, argvBufPtr) {
        var v = dv();
        var mem = u8();
        var off = argvBufPtr;
        for (var i = 0; i < encArgs.length; i++) {
          v.setUint32(argvPtr + i * 4, off, true);
          mem.set(encArgs[i], off);
          off += encArgs[i].length;
        }
        return ESUCCESS;
      },
      environ_sizes_get: function (cntPtr, bufSizePtr) {
        var v = dv();
        v.setUint32(cntPtr, encEnv.length, true);
        var sum = 0;
        for (var i = 0; i < encEnv.length; i++) sum += encEnv[i].length;
        v.setUint32(bufSizePtr, sum, true);
        return ESUCCESS;
      },
      environ_get: function (envPtr, envBufPtr) {
        var v = dv();
        var mem = u8();
        var off = envBufPtr;
        for (var i = 0; i < encEnv.length; i++) {
          v.setUint32(envPtr + i * 4, off, true);
          mem.set(encEnv[i], off);
          off += encEnv[i].length;
        }
        return ESUCCESS;
      },
      clock_time_get: function (clockId, _precision, timePtr) {
        var ns;
        if (typeof performance !== 'undefined' && typeof performance.now === 'function') {
          if (clockId === 0) {
            var origin = typeof performance.timeOrigin === 'number' ? performance.timeOrigin : Date.now() - performance.now();
            ns = BigInt(Math.round((origin + performance.now()) * 1000000));
          } else {
            ns = BigInt(Math.round(performance.now() * 1000000));
          }
        } else {
          ns = BigInt(Date.now()) * 1000000n;
        }
        dv().setBigUint64(timePtr, ns, true);
        return ESUCCESS;
      },
      random_get: function (bufPtr, bufLen) {
        var dst = u8().subarray(bufPtr, bufPtr + bufLen);
        if (typeof crypto !== 'undefined' && crypto.getRandomValues) {
          if (isSharedBuf(memory.buffer)) {
            var tmp = new Uint8Array(Math.min(bufLen, 65536));
            for (var soff = 0; soff < bufLen; soff += tmp.length) {
              var chunk = tmp.subarray(0, Math.min(tmp.length, bufLen - soff));
              crypto.getRandomValues(chunk);
              dst.set(chunk, soff);
            }
          } else {
            for (var off = 0; off < bufLen; off += 65536) {
              crypto.getRandomValues(dst.subarray(off, Math.min(off + 65536, bufLen)));
            }
          }
        } else {
          for (var i = 0; i < bufLen; i++) dst[i] = (Math.random() * 256) | 0;
        }
        return ESUCCESS;
      },
      sched_yield: function () { return ESUCCESS; },
      proc_exit: function (code) { throw new WasiExit(code); },
      poll_oneoff: function (inPtr, outPtr, nsubs, neventsPtr) {
        var v = dv();
        var outCount = 0;
        for (var i = 0; i < nsubs; i++) {
          var sub = inPtr + i * 48;
          var udata = v.getBigUint64(sub + 0, true);
          var tag = v.getUint8(sub + 8);
          var ev = outPtr + outCount * 32;
          if (tag === 0) {
            v.setBigUint64(ev + 0, udata, true);
            v.setUint16(ev + 8, 0, true);
            v.setUint8(ev + 10, 0);
            outCount += 1;
          } else if (tag === 1) {
            var pfd = v.getUint32(sub + 16, true);
            if (pfd === 0 && stdinPos < stdinBytes.length) {
              v.setBigUint64(ev + 0, udata, true);
              v.setUint16(ev + 8, 0, true);
              v.setUint8(ev + 10, 1);
              v.setBigUint64(ev + 16, BigInt(stdinBytes.length - stdinPos), true);
              v.setUint16(ev + 24, 0, true);
              outCount += 1;
            }
          }
        }
        v.setUint32(neventsPtr, outCount, true);
        return ESUCCESS;
      },
      fd_prestat_get: function (fd, bufPtr) {
        var entry = fds.get(fd);
        if (!entry || entry.kind !== 'preopen') return EBADF;
        var v = dv();
        v.setUint8(bufPtr, 0);
        v.setUint32(bufPtr + 4, ENCODER.encode(entry.path).length, true);
        return ESUCCESS;
      },
      fd_prestat_dir_name: function (fd, pathPtr, pathLen) {
        var entry = fds.get(fd);
        if (!entry || entry.kind !== 'preopen') return EBADF;
        var b = ENCODER.encode(entry.path);
        u8().set(b.subarray(0, pathLen), pathPtr);
        return ESUCCESS;
      },
      fd_fdstat_get: function (fd, bufPtr) {
        var entry = fds.get(fd);
        if (!entry) return EBADF;
        var v = dv();
        var ftype = entry.kind === 'stdio' ? FILETYPE_CHAR : (entry.kind === 'file' ? FILETYPE_REG : FILETYPE_DIR);
        v.setUint8(bufPtr + 0, ftype);
        v.setUint16(bufPtr + 2, entry.flags || 0, true);
        v.setBigUint64(bufPtr + 8, 0x1fffffffn, true);
        v.setBigUint64(bufPtr + 16, 0x1fffffffn, true);
        return ESUCCESS;
      },
      fd_fdstat_set_flags: function (fd, flags) {
        var entry = fds.get(fd);
        if (!entry) return EBADF;
        entry.flags = flags;
        return ESUCCESS;
      },
      fd_filestat_get: function (fd, bufPtr) {
        var entry = fds.get(fd);
        if (!entry) return EBADF;
        if (entry.kind === 'stdio') {
          writeFilestat(bufPtr, { kind: 'file', ino: BigInt(fd + 1), data: new Uint8Array(0), mtime: 0n });
          dv().setUint8(bufPtr + 16, FILETYPE_CHAR);
          return ESUCCESS;
        }
        var node = fs.nodes.get(entry.path);
        if (!node) return ENOENT;
        writeFilestat(bufPtr, node);
        return ESUCCESS;
      },
      fd_close: function (fd) {
        if (!fds.has(fd)) return EBADF;
        if (fd > 3) fds.delete(fd);
        return ESUCCESS;
      },
      fd_sync: function (fd) { return fds.has(fd) ? ESUCCESS : EBADF; },
      fd_renumber: function (fromFd, toFd) {
        var entry = fds.get(fromFd);
        if (!entry) return EBADF;
        fds.set(toFd, entry);
        fds.delete(fromFd);
        return ESUCCESS;
      },
      fd_read: function (fd, iovsPtr, iovsLen, nreadPtr) {
        return readIo(fd, iovsPtr, iovsLen, 0n, false, nreadPtr);
      },
      fd_pread: function (fd, iovsPtr, iovsLen, offset, nreadPtr) {
        return readIo(fd, iovsPtr, iovsLen, offset, true, nreadPtr);
      },
      fd_write: function (fd, iovsPtr, iovsLen, nwrittenPtr) {
        return writeIo(fd, iovsPtr, iovsLen, 0n, false, nwrittenPtr);
      },
      fd_pwrite: function (fd, iovsPtr, iovsLen, offset, nwrittenPtr) {
        return writeIo(fd, iovsPtr, iovsLen, offset, true, nwrittenPtr);
      },
      fd_seek: function (fd, offset, whence, newOffPtr) {
        var entry = fds.get(fd);
        if (!entry || entry.kind !== 'file') return EBADF;
        var node = fs.nodes.get(entry.path);
        if (!node) return EBADF;
        var base = whence === 0 ? 0 : whence === 1 ? entry.pos : node.data.length;
        var next = base + Number(offset);
        if (next < 0) return EINVAL;
        entry.pos = next;
        dv().setBigUint64(newOffPtr, BigInt(next), true);
        return ESUCCESS;
      },
      fd_readdir: function (fd, bufPtr, bufLen, cookie, bufusedPtr) {
        var entry = fds.get(fd);
        if (!entry || (entry.kind !== 'dir' && entry.kind !== 'preopen')) return EBADF;
        var children = fs.listChildren(entry.path);
        var v = dv();
        var mem = u8();
        var idx = Number(cookie);
        var off = 0;
        for (var i = idx; i < children.length; i++) {
          var ch = children[i];
          var nb = ENCODER.encode(ch.name);
          var recLen = 24 + nb.length;
          if (off + 24 > bufLen) {
            off = bufLen;
            break;
          }
          v.setBigUint64(bufPtr + off + 0, BigInt(i + 1), true);
          v.setBigUint64(bufPtr + off + 8, ch.node.ino, true);
          v.setUint32(bufPtr + off + 16, nb.length, true);
          v.setUint8(bufPtr + off + 20, ch.node.kind === 'dir' ? FILETYPE_DIR : FILETYPE_REG);
          var copyLen = Math.min(nb.length, bufLen - (off + 24));
          mem.set(nb.subarray(0, copyLen), bufPtr + off + 24);
          off += 24 + copyLen;
          if (copyLen < nb.length) break;
        }
        v.setUint32(bufusedPtr, off, true);
        return ESUCCESS;
      },
      path_open: function (dirfd, _dirflags, pathPtr, pathLen, oflags, _rBase, _rInh, fdflags, fdOutPtr) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) {
          if (!(oflags & OFLAG_CREAT)) return ENOENT;
          var parent = fs.nodes.get(dirnameOf(full));
          if (!parent || parent.kind !== 'dir') return ENOENT;
          node = { kind: 'file', ino: fs.nextIno++, data: new Uint8Array(0), mtime: BigInt(Date.now()) * 1000000n };
          fs.nodes.set(full, node);
        } else {
          if ((oflags & OFLAG_CREAT) && (oflags & OFLAG_EXCL)) return EEXIST;
          if ((oflags & OFLAG_DIRECTORY) && node.kind !== 'dir') return ENOTDIR;
          if ((oflags & OFLAG_TRUNC) && node.kind === 'file') {
            node.data = new Uint8Array(0);
            node.mtime = BigInt(Date.now()) * 1000000n;
          }
        }
        var fd = nextFd++;
        fds.set(fd, { kind: node.kind === 'dir' ? 'dir' : 'file', path: full, pos: 0, flags: fdflags });
        dv().setUint32(fdOutPtr, fd, true);
        return ESUCCESS;
      },
      path_filestat_get: function (dirfd, _flags, pathPtr, pathLen, bufPtr) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        writeFilestat(bufPtr, node);
        return ESUCCESS;
      },
      path_filestat_set_times: function (dirfd, _flags, pathPtr, pathLen, _atim, mtim, _fstFlags) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        if (mtim) node.mtime = mtim;
        return ESUCCESS;
      },
      path_create_directory: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        if (fs.nodes.has(full)) return EEXIST;
        var parent = fs.nodes.get(dirnameOf(full));
        if (!parent || parent.kind !== 'dir') return ENOENT;
        fs.nodes.set(full, { kind: 'dir', ino: fs.nextIno++, mtime: BigInt(Date.now()) * 1000000n });
        return ESUCCESS;
      },
      path_remove_directory: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        if (node.kind !== 'dir') return ENOTDIR;
        if (fs.listChildren(full).length > 0) return ENOTEMPTY;
        fs.nodes.delete(full);
        return ESUCCESS;
      },
      path_unlink_file: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        if (node.kind === 'dir') return EISDIR;
        fs.nodes.delete(full);
        return ESUCCESS;
      },
      path_rename: function (oldDirfd, oldPtr, oldLen, newDirfd, newPtr, newLen) {
        var src = resolveFromDir(oldDirfd, oldPtr, oldLen);
        var dst = resolveFromDir(newDirfd, newPtr, newLen);
        if (src === null || dst === null) return EBADF;
        var node = fs.nodes.get(src);
        if (!node) return ENOENT;
        fs.nodes.set(dst, node);
        fs.nodes.delete(src);
        return ESUCCESS;
      },
      path_readlink: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        return fs.nodes.has(full) ? EINVAL : ENOENT;
      },
      path_link: function () { return ENOSYS; },
      path_symlink: function () { return ENOSYS; }
    };

    var importObj = { wasi_snapshot_preview1: wasi };
    var overflowWorkers = [];
    if (moduleImportsMemory(module)) {
      var spec = module.__scMemSpec || { initial: 256, maximum: 32768, shared: typeof SharedArrayBuffer !== 'undefined' };
      memory = new WebAssembly.Memory(spec);
      importObj.env = { memory: memory };
    }
    if (moduleHasThreadSpawn(module)) {
      var fsSnap = null;
      var runId = 0;
      if (memory && isSharedBuf(memory.buffer) && typeof SharedArrayBuffer !== 'undefined') {
        activePool = ensureThreadPool();
        runId = ++activePool.nextRunId;
        Atomics.store(activePool.pool, 2, runId);
        Atomics.store(activePool.pool, 3, 0);
        ioBuf = new SharedArrayBuffer(IO_BUF_BYTES);
        ioHdr = new Int32Array(ioBuf, 0, 4);
        ioBytes = new Uint8Array(ioBuf, 16);
      }
      importObj.wasi = {
        'thread-spawn': function (startArg) {
          var url = getThreadWorkerUrl();
          if (!url || !memory || !isSharedBuf(memory.buffer) || !activePool || typeof Worker === 'undefined') return -1;
          var p = activePool.pool;
          var tid = Atomics.add(p, 0, 1) + 1;
          var arg32 = startArg | 0;
          var created = Math.min(Atomics.load(p, 1), POOL_MAX);
          // Fast path: reuse an idle worker already bound to this runId.
          for (var s = 0; s < created; s++) {
            var base = POOL_HDR + s * POOL_STRIDE;
            if (Atomics.load(p, base + 3) === runId && Atomics.compareExchange(p, base, SLOT_IDLE, SLOT_CLAIMING) === SLOT_IDLE) {
              if (Atomics.load(p, base + 3) === runId) {
                Atomics.store(p, base + 1, tid);
                Atomics.store(p, base + 2, arg32);
                Atomics.store(p, base, SLOT_BUSY);
                Atomics.notify(p, base, 1);
                return tid;
              }
              Atomics.store(p, base, SLOT_IDLE);
              Atomics.notify(p, base, 1);
            }
          }
          if (!fsSnap) fsSnap = snapshotMemFs(fs);
          // Rebind path: wake an idle worker from a previous run and rebind via postMessage.
          for (var r = 0; r < created; r++) {
            var rbase = POOL_HDR + r * POOL_STRIDE;
            if (activePool.workers[r] && Atomics.compareExchange(p, rbase, SLOT_IDLE, SLOT_REBIND) === SLOT_IDLE) {
              try {
                activePool.workers[r].postMessage({
                  type: 'bind',
                  slot: r,
                  poolBuf: activePool.poolBuf,
                  workerUrl: url,
                  runId: runId,
                  mod: module,
                  memory: memory,
                  tid: tid,
                  startArg: arg32,
                  args: args,
                  envList: envList,
                  fsSnap: fsSnap,
                  ioBuf: ioBuf
                });
                Atomics.notify(p, rbase, 1);
                return tid;
              } catch (_) {
                Atomics.store(p, rbase, SLOT_DEAD);
              }
            }
          }
          // Growth path: spawn a new persistent pooled worker into an uninitialized or dead slot.
          for (var g = 0; g < POOL_MAX; g++) {
            var gbase = POOL_HDR + g * POOL_STRIDE;
            var curSt = Atomics.load(p, gbase);
            if ((curSt === SLOT_UNINIT || curSt === SLOT_DEAD) && Atomics.compareExchange(p, gbase, curSt, SLOT_REBIND) === curSt) {
              if (activePool.workers[g]) {
                try { activePool.workers[g].terminate(); } catch (_) {}
                activePool.workers[g] = null;
              }
              for (;;) {
                var oldC = Atomics.load(p, 1);
                if (oldC > g) break;
                if (Atomics.compareExchange(p, 1, oldC, g + 1) === oldC) break;
              }
              try {
                var w = new Worker(url);
                activePool.workers[g] = w;
                w.postMessage({
                  type: 'bind',
                  slot: g,
                  poolBuf: activePool.poolBuf,
                  workerUrl: url,
                  runId: runId,
                  mod: module,
                  memory: memory,
                  tid: tid,
                  startArg: arg32,
                  args: args,
                  envList: envList,
                  fsSnap: fsSnap,
                  ioBuf: ioBuf
                });
                return tid;
              } catch (_) {
                Atomics.store(p, gbase, SLOT_UNINIT);
                return -1;
              }
            }
          }
          // Overflow fallback: spawn a one-shot worker when all pool slots are busy.
          try {
            var ow = new Worker(url);
            overflowWorkers.push(ow);
            ow.postMessage({
              type: 'oneshot',
              poolBuf: activePool.poolBuf,
              workerUrl: url,
              runId: runId,
              mod: module,
              memory: memory,
              tid: tid,
              startArg: arg32,
              args: args,
              envList: envList,
              fsSnap: fsSnap,
              ioBuf: ioBuf
            });
            return tid;
          } catch (_) {
            return -1;
          }
        }
      };
    }
    var inst = new WebAssembly.Instance(module, importObj);
    if (!memory) memory = inst.exports.memory;

    function hasWorkerError() {
      return !!(activePool && activePool.pool && Atomics.load(activePool.pool, 3) !== 0);
    }

    function terminateWorkers() {
      for (var wi = 0; wi < overflowWorkers.length; wi++) {
        try { overflowWorkers[wi].terminate(); } catch (_) {}
      }
      overflowWorkers.length = 0;
      resetThreadPool();
    }

    function joinChunks(chunks) {
      var len = 0;
      for (var i = 0; i < chunks.length; i++) len += chunks[i].length;
      var buf = new Uint8Array(len);
      var off = 0;
      for (var j = 0; j < chunks.length; j++) {
        buf.set(chunks[j], off);
        off += chunks[j].length;
      }
      return DECODER.decode(buf);
    }

    function takeStdout() {
      drainWorkerIo();
      var s = joinChunks(stdoutChunks);
      stdoutChunks.length = 0;
      return s;
    }

    function takeStderr() {
      drainWorkerIo();
      var s = joinChunks(stderrChunks);
      stderrChunks.length = 0;
      return s;
    }

    return {
      inst: inst,
      takeStdout: takeStdout,
      takeStderr: takeStderr,
      drainWorkerIo: drainWorkerIo,
      hasWorkerError: hasWorkerError,
      terminateWorkers: terminateWorkers
    };
  }

  function runWasmSync(module, fs, args, envList, stdinText) {
    var w = createWasiInstance(module, fs, args, envList, stdinText);
    var exitCode = 0;
    var trapMsg = '';
    var trapped = false;
    try {
      w.inst.exports._start();
    } catch (err) {
      if (err instanceof WasiExit) {
        exitCode = err.code;
      } else {
        trapMsg = '\nRuntime trap: ' + String(err) + '\n';
        exitCode = 1;
        trapped = true;
      }
    } finally {
      if (w.drainWorkerIo) w.drainWorkerIo();
      if (trapped || (w.hasWorkerError && w.hasWorkerError())) {
        if (w.terminateWorkers) w.terminateWorkers();
        if (exitCode === 0) exitCode = 1;
      }
    }
    return {
      exitCode: exitCode,
      stdout: w.takeStdout(),
      stderr: w.takeStderr() + trapMsg
    };
  }

  function frameLsp(obj) {
    var s = JSON.stringify(obj);
    var b = ENCODER.encode(s);
    return 'Content-Length: ' + b.length + '\r\n\r\n' + s;
  }

  function parseLspFrames(text) {
    var bytes = ENCODER.encode(text || '');
    var out = [];
    var pos = 0;
    while (pos < bytes.length) {
      var sep = -1;
      for (var i = pos; i + 3 < bytes.length; i++) {
        if (bytes[i] === 13 && bytes[i + 1] === 10 && bytes[i + 2] === 13 && bytes[i + 3] === 10) {
          sep = i;
          break;
        }
      }
      if (sep < 0) break;
      var hdr = DECODER.decode(bytes.subarray(pos, sep));
      var m = /content-length:\s*(\d+)/i.exec(hdr);
      if (!m) break;
      var len = parseInt(m[1], 10);
      var start = sep + 4;
      if (start + len > bytes.length) break;
      try {
        out.push(JSON.parse(DECODER.decode(bytes.subarray(start, start + len))));
      } catch (_) {}
      pos = start + len;
    }
    return out;
  }

  function createLspClient(compilerModule, fs, baseEnv) {
    var uri = 'file:///work/main.spc';
    var nextId = 1;
    var opened = false;
    var docVersion = 0;
    var docText = '';
    var lastDiags = [];
    var persistent = null;

    function initPersistent() {
      if (persistent !== null) return persistent;
      var w = createWasiInstance(compilerModule, fs, ['super-c', 'lsp', '--target=wasm', '--step'], baseEnv, '');
      var exp = w.inst.exports;
      if (typeof exp.sc_lsp_step !== 'function' || typeof exp.sc_lsp_alloc !== 'function' || typeof exp.sc_lsp_free !== 'function') {
        persistent = false;
        return false;
      }
      var initRc = 0;
      try {
        exp._start();
      } catch (err) {
        if (err instanceof WasiExit) initRc = err.code;
        else { persistent = false; return false; }
      }
      if (initRc !== 0) {
        persistent = false;
        return false;
      }
      w.takeStdout();
      w.takeStderr();
      persistent = { w: w, exp: exp };
      stepSend({
        jsonrpc: '2.0',
        id: nextId++,
        method: 'initialize',
        params: { rootUri: 'file:///work', capabilities: {} }
      });
      stepSend({ jsonrpc: '2.0', method: 'initialized', params: {} });
      return persistent;
    }

    function stepSend(obj) {
      var p = persistent;
      var payload = ENCODER.encode(JSON.stringify(obj));
      var ptr = p.exp.sc_lsp_alloc(payload.length);
      if (!ptr) return [];
      new Uint8Array(p.exp.memory.buffer, ptr, payload.length).set(payload);
      p.w.takeStdout();
      p.exp.sc_lsp_step(ptr, payload.length);
      p.exp.sc_lsp_free(ptr);
      var frames = parseLspFrames(p.w.takeStdout());
      for (var i = 0; i < frames.length; i++) {
        if (frames[i].method === 'textDocument/publishDiagnostics' && frames[i].params && frames[i].params.uri === uri) {
          lastDiags = frames[i].params.diagnostics || [];
        }
      }
      return frames;
    }

    function findReply(frames, id) {
      for (var i = 0; i < frames.length; i++) {
        if (frames[i].id === id) return frames[i];
      }
      return null;
    }

    function runBatch(code, extraReqs) {
      fs.writeText('/work/main.spc', code);
      var seq = [
        { jsonrpc: '2.0', id: 1, method: 'initialize', params: { rootUri: 'file:///work', capabilities: {} } },
        { jsonrpc: '2.0', method: 'initialized', params: {} },
        { jsonrpc: '2.0', method: 'textDocument/didOpen', params: { textDocument: { uri: uri, languageId: 'super-c', version: 1, text: code } } }
      ];
      for (var i = 0; i < extraReqs.length; i++) seq.push(extraReqs[i]);
      seq.push({ jsonrpc: '2.0', id: 999999, method: 'shutdown', params: null });
      seq.push({ jsonrpc: '2.0', method: 'exit', params: null });
      var stdin = seq.map(frameLsp).join('');
      var res = runWasmSync(compilerModule, fs, ['super-c', 'lsp', '--target=wasm'], baseEnv, stdin);
      var frames = parseLspFrames(res.stdout);
      for (var f = 0; f < frames.length; f++) {
        if (frames[f].method === 'textDocument/publishDiagnostics' && frames[f].params && frames[f].params.uri === uri) {
          lastDiags = frames[f].params.diagnostics || [];
        }
      }
      return frames;
    }

    function ensureDoc(code, version) {
      if (typeof code !== 'string') return;
      if (opened && code === docText) return;
      fs.writeText('/work/main.spc', code);
      docVersion = version || (docVersion + 1);
      docText = code;
      if (!opened) {
        opened = true;
        stepSend({
          jsonrpc: '2.0',
          method: 'textDocument/didOpen',
          params: { textDocument: { uri: uri, languageId: 'super-c', version: docVersion, text: code } }
        });
      } else {
        stepSend({
          jsonrpc: '2.0',
          method: 'textDocument/didChange',
          params: { textDocument: { uri: uri, version: docVersion }, contentChanges: [{ text: code }] }
        });
      }
    }

    function sync(code, version, wantTokens, wantHints) {
      var t0 = Date.now();
      var lines = (code || '').split('\n').length;
      if (typeof code === 'string' && !opened) fs.writeText('/work/main.spc', code);
      var p = initPersistent();
      var semTokens = null;
      var hints = null;
      if (p) {
        ensureDoc(code, version);
        if (wantTokens) {
          var tid = nextId++;
          var tf = stepSend({ jsonrpc: '2.0', id: tid, method: 'textDocument/semanticTokens/full', params: { textDocument: { uri: uri } } });
          var tr = findReply(tf, tid);
          semTokens = tr && tr.result && tr.result.data ? tr.result.data : [];
        }
        if (wantHints) {
          var hid = nextId++;
          var hf = stepSend({
            jsonrpc: '2.0',
            id: hid,
            method: 'textDocument/inlayHint',
            params: { textDocument: { uri: uri }, range: { start: { line: 0, character: 0 }, end: { line: lines, character: 0 } } }
          });
          var hr = findReply(hf, hid);
          hints = hr && Array.isArray(hr.result) ? hr.result : [];
        }
        return { diagnostics: lastDiags, semanticTokens: semTokens, inlayHints: hints, persistent: true, ms: Date.now() - t0 };
      }
      var reqs = [];
      if (wantTokens) reqs.push({ jsonrpc: '2.0', id: 2, method: 'textDocument/semanticTokens/full', params: { textDocument: { uri: uri } } });
      if (wantHints) reqs.push({ jsonrpc: '2.0', id: 3, method: 'textDocument/inlayHint', params: { textDocument: { uri: uri }, range: { start: { line: 0, character: 0 }, end: { line: lines, character: 0 } } } });
      var bf = runBatch(code, reqs);
      var btr = findReply(bf, 2);
      var bhr = findReply(bf, 3);
      return {
        diagnostics: lastDiags,
        semanticTokens: btr && btr.result && btr.result.data ? btr.result.data : [],
        inlayHints: bhr && Array.isArray(bhr.result) ? bhr.result : [],
        persistent: false,
        ms: Date.now() - t0
      };
    }

    function query(method, code, version, params) {
      var t0 = Date.now();
      if (typeof code === 'string' && !opened) fs.writeText('/work/main.spc', code);
      var p = initPersistent();
      if (p) {
        ensureDoc(code, version);
        var qid = nextId++;
        var qf = stepSend({ jsonrpc: '2.0', id: qid, method: method, params: params });
        var qr = findReply(qf, qid);
        return { result: qr ? qr.result : null, ms: Date.now() - t0 };
      }
      var bf = runBatch(code, [{ jsonrpc: '2.0', id: 2, method: method, params: params }]);
      var br = findReply(bf, 2);
      return { result: br ? br.result : null, ms: Date.now() - t0 };
    }

    return {
      sync: sync,
      hover: function (code, version, line, character) {
        var r = query('textDocument/hover', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        return { hover: r.result, ms: r.ms };
      },
      complete: function (code, version, line, character) {
        var r = query('textDocument/completion', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        var items = Array.isArray(r.result) ? r.result : (r.result && Array.isArray(r.result.items) ? r.result.items : []);
        return { items: items, ms: r.ms };
      },
      signatureHelp: function (code, version, line, character) {
        var r = query('textDocument/signatureHelp', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        return { sig: r.result, ms: r.ms };
      },
      definition: function (code, version, line, character) {
        var r = query('textDocument/definition', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        return { location: r.result, ms: r.ms };
      },
      format: function (code, version) {
        var r = query('textDocument/formatting', code, version, { textDocument: { uri: uri }, options: { tabSize: 4, insertSpaces: true } });
        return { edits: r.result, ms: r.ms };
      }
    };
  }

  function decodeBase64(b64) {
    if (typeof atob === 'function') {
      var bin = atob(b64);
      var out = new Uint8Array(bin.length);
      for (var i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
      return out;
    }
    if (typeof Buffer !== 'undefined') {
      var buf = Buffer.from(b64, 'base64');
      return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
    }
    return new Uint8Array(0);
  }

  function computeCacheNamespace(wasmBuf, stdObj) {
    var bytes = new Uint8Array(wasmBuf);
    var h = 2166136261 >>> 0;
    var step = Math.max(1, Math.floor(bytes.length / 4096));
    for (var i = 0; i < bytes.length; i += step) {
      h = Math.imul(h ^ bytes[i], 16777619) >>> 0;
    }
    var keys = Object.keys(stdObj || {}).sort();
    var sh = 2166136261 >>> 0;
    for (var ki = 0; ki < keys.length; ki++) {
      var k = keys[ki];
      var s = stdObj[k] || '';
      sh = Math.imul(sh ^ s.length, 16777619) >>> 0;
      var sstep = Math.max(1, Math.floor(s.length / 32));
      for (var si = 0; si < s.length; si += sstep) {
        sh = Math.imul(sh ^ s.charCodeAt(si), 16777619) >>> 0;
      }
    }
    return 'v2_' + bytes.length + '_' + keys.length + '_' + h.toString(16) + '_' + sh.toString(16);
  }

  function openCacheDb() {
    if (typeof indexedDB === 'undefined') return Promise.resolve(null);
    return new Promise(function (resolve) {
      try {
        var req = indexedDB.open('super-c-play-cache-v1', 1);
        req.onupgradeneeded = function () {
          var db = req.result;
          if (!db.objectStoreNames.contains('files')) {
            db.createObjectStore('files', { keyPath: 'k' });
          }
        };
        req.onsuccess = function () { resolve(req.result); };
        req.onerror = function () { resolve(null); };
      } catch (_) {
        resolve(null);
      }
    });
  }

  function idbLoadNamespace(db, ns) {
    if (!db || !ns) return Promise.resolve({});
    return new Promise(function (resolve) {
      try {
        var tx = db.transaction('files', 'readonly');
        var store = tx.objectStore('files');
        var req = store.getAll();
        req.onsuccess = function () {
          var prefix = ns + '|';
          var out = {};
          var rows = req.result || [];
          for (var i = 0; i < rows.length; i++) {
            var r = rows[i];
            if (r && typeof r.k === 'string' && r.k.indexOf(prefix) === 0 && r.v) {
              out[r.k.slice(prefix.length)] = r.v instanceof Uint8Array ? r.v : new Uint8Array(r.v);
            }
          }
          resolve(out);
        };
        req.onerror = function () { resolve({}); };
      } catch (_) {
        resolve({});
      }
    });
  }

  function idbSaveEntries(db, ns, entries) {
    if (!db || !ns || !entries || !entries.length) return;
    try {
      var tx = db.transaction('files', 'readwrite');
      var store = tx.objectStore('files');
      var prefix = ns + '|';
      for (var i = 0; i < entries.length; i++) {
        store.put({ k: prefix + entries[i][0], v: entries[i][1] });
      }
    } catch (_) {}
  }

  function createSession(compilerModule, stdBundle, seedCache) {
    var fs = new MemFS();
    fs.mkdirp('/work');
    fs.mkdirp('/tmp');
    fs.mkdirp('/tmp/cache');
    fs.writeText('/work/build.toml', 'bin = "main"\nroot = "main.spc"\n');
    var hkeys = Object.keys(WASI_SYSROOT_HEADERS);
    for (var hi = 0; hi < hkeys.length; hi++) {
      fs.writeText('/' + hkeys[hi], WASI_SYSROOT_HEADERS[hkeys[hi]]);
    }
    var stdKeys = Object.keys(stdBundle || {});
    for (var si = 0; si < stdKeys.length; si++) {
      fs.writeText('/sc/' + stdKeys[si], stdBundle[stdKeys[si]]);
    }
    var seededCount = 0;
    if (seedCache) {
      var ckeys = Object.keys(seedCache);
      for (var ci = 0; ci < ckeys.length; ci++) {
        var ck = ckeys[ci];
        var cv = seedCache[ck];
        var vpath = ck.indexOf('/tmp/cache/') === 0 ? ck : ('/tmp/cache/' + ck.replace(/^\/+/, ''));
        var bytes = cv instanceof Uint8Array ? cv : (typeof cv === 'string' ? decodeBase64(cv) : null);
        if (bytes && bytes.length > 0) {
          fs.writeBytes(vpath, bytes);
          seededCount += 1;
        }
      }
    }
    var threadedCompiler = moduleHasThreadSpawn(compilerModule) && typeof SharedArrayBuffer !== 'undefined' && typeof Worker !== 'undefined';
    var hwCores = (typeof navigator !== 'undefined' && navigator.hardwareConcurrency) ? navigator.hardwareConcurrency : 4;
    var compilerJobs = threadedCompiler ? Math.max(1, Math.min(hwCores, 8)) : 1;
    var jobsFlag = '--jobs=' + compilerJobs;
    var baseEnv = [
      'SC_STD_DIR=/sc/std',
      'WASI_SYSROOT=/sysroot',
      'SC_CACHE_DIR=/tmp/cache',
      'TMPDIR=/tmp',
      'HOME=/work'
    ];
    if (threadedCompiler) baseEnv.push('SC_NCPU=' + compilerJobs);
    var lsp = createLspClient(compilerModule, fs, baseEnv);
    var lastWarmKey = null;
    var lastWarmWasm = null;

    function hashCodeText(str) {
      var h = 2166136261;
      for (var i = 0; i < str.length; i++) {
        h ^= str.charCodeAt(i);
        h = Math.imul(h, 16777619) >>> 0;
      }
      return h.toString(16);
    }

    function sanitizeUserFlags(rawFlags, mode) {
      var list = Array.isArray(rawFlags) ? rawFlags : [];
      var out = [];
      for (var i = 0; i < list.length; i++) {
        var f = String(list[i] || '').trim();
        if (!f || f.charAt(0) !== '-') continue;
        if (f === '-o' || f === '--json' || f === '--emit-c' || f === '--out-dir' || f.indexOf('--out-dir=') === 0) continue;
        if (f === '--jobs' || f.indexOf('--jobs=') === 0) continue;
        if (f === '--target' || f.indexOf('--target=') === 0) continue;
        if (f === '--arch' || f.indexOf('--arch=') === 0) continue;
        if (mode === 'run' || mode === 'emit-c') {
          if (f === '--std' || f === '--lir' || f === '--opt-lir' || f === '--asm' || f.indexOf('--fn=') === 0) continue;
          if (f.indexOf('-march=') === 0 || f.indexOf('--target-cpu=') === 0) continue;
        } else if (mode === 'hotspot') {
          if (f === '--lir' || f === '--opt-lir' || f === '--asm' || f.indexOf('--fn=') === 0) continue;
        }
        out.push(f);
      }
      return out;
    }

    function cachedWasmPath(code, flagKey) {
      return '/tmp/cache/.play_wasm/' + hashCodeText((flagKey || '') + '\0' + (code || '')) + '.wasm';
    }

    function buildWasm(code, extraFlags) {
      var flags = sanitizeUserFlags(extraFlags, 'run');
      var flagKey = flags.join(' ');
      var cacheKey = flagKey + '\0' + (code || '');
      var cpath = cachedWasmPath(code, flagKey);
      var prevBytes = fs.readBytes(cpath);
      if (prevBytes && prevBytes.length > 8) {
        lastWarmKey = cacheKey;
        lastWarmWasm = new Uint8Array(prevBytes);
        return { rb: { exitCode: 0, stdout: '', stderr: '' }, compileMs: 0, outBytes: lastWarmWasm, cached: true };
      }
      fs.mkdirp('/tmp/cache/.play_build');
      fs.nodes.delete('/work/out.wasm');
      fs.writeText('/work/main.spc', code);
      var argv = ['super-c', 'build', '--target=wasm', jobsFlag, '--out-dir=/tmp/cache/.play_build'].concat(flags, ['/work/main.spc', '-o', '/work/out.wasm']);
      var t0 = Date.now();
      var rb = runWasmSync(compilerModule, fs, argv, baseEnv);
      var cMs = Date.now() - t0;
      var outBytes = rb.exitCode === 0 ? fs.readBytes('/work/out.wasm') : null;
      if (rb.exitCode === 0 && outBytes) {
        lastWarmKey = cacheKey;
        lastWarmWasm = new Uint8Array(outBytes);
        fs.mkdirp('/tmp/cache/.play_wasm');
        fs.writeBytes(cpath, lastWarmWasm);
      }
      return { rb: rb, compileMs: cMs, outBytes: outBytes, cached: false };
    }

    function warmup(code, extraFlags) {
      var b = buildWasm(code || '', extraFlags || ['-O2']);
      return { ok: b.rb.exitCode === 0 && !!b.outBytes, compileMs: b.compileMs, cached: !!b.cached };
    }

    function hashBytes(u8) {
      var n = u8 ? u8.length : 0;
      var h = (2166136261 ^ n) >>> 0;
      var step = n > 4096 ? Math.floor(n / 1024) : 1;
      for (var i = 0; i < n; i += step) {
        h ^= u8[i];
        h = Math.imul(h, 16777619) >>> 0;
      }
      if (n > 0) {
        h ^= u8[n - 1];
        h = Math.imul(h, 16777619) >>> 0;
      }
      return n + ':' + h.toString(16);
    }

    function collectNewCache(seen) {
      var added = [];
      fs.nodes.forEach(function (node, k) {
        if (node.kind === 'file' && k.indexOf('/tmp/cache/') === 0 && !k.endsWith('/.sweep') && !k.endsWith('/.lock') && !k.endsWith('.tmp')) {
          var fp = hashBytes(node.data);
          if (seen && typeof seen.get === 'function') {
            if (seen.get(k) === fp) return;
            seen.set(k, fp);
          } else if (seen && typeof seen.has === 'function') {
            if (seen.has(k)) return;
            seen.add(k);
          }
          added.push([k, new Uint8Array(node.data)]);
        }
      });
      return added;
    }

    function exec(mode, code, opts) {
      var optObj = opts && typeof opts === 'object' ? opts : {};
      var tgt = String(optObj.target || 'linux');
      var arch = String(optObj.arch || 'x86_64');
      var rawFlags = Array.isArray(optObj.flags) ? optObj.flags : ['-O2'];
      if ((mode || 'run') === 'run') {
        var runFlags = sanitizeUserFlags(rawFlags, 'run');
        var runFlagKey = runFlags.join(' ');
        var runCacheKey = runFlagKey + '\0' + (code || '');
        var cachedWasm = (runCacheKey === lastWarmKey && lastWarmWasm) ? lastWarmWasm : fs.readBytes(cachedWasmPath(code, runFlagKey));
        if (cachedWasm && cachedWasm.length > 8) {
          lastWarmKey = runCacheKey;
          lastWarmWasm = new Uint8Array(cachedWasm);
          var tw0 = Date.now();
          var cachedMod = new WebAssembly.Module(lastWarmWasm);
          var cachedFs = new MemFS();
          cachedFs.mkdirp('/work');
          cachedFs.mkdirp('/tmp');
          var rrw = runWasmSync(cachedMod, cachedFs, ['main'], ['HOME=/work', 'TMPDIR=/tmp']);
          return {
            mode: 'run',
            cached: true,
            exitCode: rrw.exitCode,
            stdout: rrw.stdout,
            stderr: rrw.stderr,
            compileMs: 0,
            runMs: Date.now() - tw0
          };
        }
      }
      fs.removeTree('/work/emitc');
      fs.nodes.delete('/work/out.wasm');
      fs.writeText('/work/main.spc', code);
      var t0 = Date.now();
      if (mode === 'fmt') {
        var rf = runWasmSync(compilerModule, fs, ['super-c', 'fmt', '/work/main.spc'], baseEnv);
        return {
          mode: 'fmt',
          exitCode: rf.exitCode,
          stdout: rf.stdout,
          stderr: rf.stderr,
          formatted: fs.readText('/work/main.spc'),
          compileMs: Date.now() - t0
        };
      }
      function stripWorkPrefix(s) {
        return String(s || '').replace(/\/work\//g, '');
      }
      if (mode === 'check') {
        var rc = runWasmSync(compilerModule, fs, ['super-c', 'lint', '--target=wasm', jobsFlag, '/work/main.spc'], baseEnv);
        return {
          mode: 'check',
          exitCode: rc.exitCode,
          stdout: stripWorkPrefix(rc.stdout),
          stderr: stripWorkPrefix(rc.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'lint') {
        var rl = runWasmSync(compilerModule, fs, ['super-c', 'lint', '--const', '--proofs', '--target=wasm', jobsFlag, '/work/main.spc'], baseEnv);
        return {
          mode: 'lint',
          exitCode: rl.exitCode,
          stdout: stripWorkPrefix(rl.stdout),
          stderr: stripWorkPrefix(rl.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'test') {
        var tCachePath = '/tmp/cache/.play_test/' + hashCodeText(code || '') + '.wasm';
        var tBytes = fs.readBytes(tCachePath);
        var tCached = !!(tBytes && tBytes.length > 8);
        var tCompileMs = 0;
        var tCompErr = '';
        if (!tCached) {
          fs.mkdirp('/tmp/cache/.play_build_test');
          fs.nodes.delete('/work/test.wasm');
          var rt = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'test', '--target=wasm', '--no-run', jobsFlag, '--out-dir=/tmp/cache/.play_build_test', '-O2', '-o', '/work/test.wasm', '/work/main.spc'],
            baseEnv
          );
          tCompileMs = Date.now() - t0;
          if (rt.exitCode !== 0) {
            return {
              mode: 'test',
              exitCode: rt.exitCode,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr),
              compileMs: tCompileMs
            };
          }
          tBytes = fs.readBytes('/work/test.wasm');
          if (!tBytes || tBytes.length <= 8) {
            return {
              mode: 'test',
              exitCode: 1,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr) + '\nplayground: compiler did not emit /work/test.wasm',
              compileMs: tCompileMs
            };
          }
          tCompErr = stripWorkPrefix(rt.stderr);
          fs.mkdirp('/tmp/cache/.play_test');
          fs.writeBytes(tCachePath, new Uint8Array(tBytes));
        }
        var tt1 = Date.now();
        var testMod = new WebAssembly.Module(tBytes);
        var testFs = new MemFS();
        testFs.mkdirp('/work');
        testFs.mkdirp('/tmp');
        var trr = runWasmSync(testMod, testFs, ['__tests'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'test',
          cached: tCached,
          exitCode: trr.exitCode,
          stdout: trr.stdout,
          stderr: (tCompErr ? tCompErr + '\n' : '') + trr.stderr,
          compileMs: tCompileMs,
          runMs: Date.now() - tt1
        };
      }
      if (mode === 'bench') {
        var bCachePath = '/tmp/cache/.play_bench/' + hashCodeText(code || '') + '.wasm';
        var bBytes = fs.readBytes(bCachePath);
        var bCached = !!(bBytes && bBytes.length > 8);
        var bCompileMs = 0;
        var bCompErr = '';
        if (!bCached) {
          fs.mkdirp('/tmp/cache/.play_build_bench');
          fs.nodes.delete('/work/bench.wasm');
          var rbn = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'bench', '--target=wasm', '--no-run', '--profile=release', jobsFlag, '--out-dir=/tmp/cache/.play_build_bench', '-o', '/work/bench.wasm', '/work/main.spc'],
            baseEnv
          );
          bCompileMs = Date.now() - t0;
          if (rbn.exitCode !== 0) {
            return {
              mode: 'bench',
              exitCode: rbn.exitCode,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr),
              compileMs: bCompileMs
            };
          }
          bBytes = fs.readBytes('/work/bench.wasm');
          if (!bBytes || bBytes.length <= 8) {
            return {
              mode: 'bench',
              exitCode: 1,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr) + '\nplayground: compiler did not emit /work/bench.wasm',
              compileMs: bCompileMs
            };
          }
          bCompErr = stripWorkPrefix(rbn.stderr);
          fs.mkdirp('/tmp/cache/.play_bench');
          fs.writeBytes(bCachePath, new Uint8Array(bBytes));
        }
        var bt1 = Date.now();
        var benchMod = new WebAssembly.Module(bBytes);
        var benchFs = new MemFS();
        benchFs.mkdirp('/work');
        benchFs.mkdirp('/tmp');
        var brr = runWasmSync(benchMod, benchFs, ['bench'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'bench',
          cached: bCached,
          exitCode: brr.exitCode,
          stdout: brr.stdout,
          stderr: (bCompErr ? bCompErr + '\n' : '') + brr.stderr,
          compileMs: bCompileMs,
          runMs: Date.now() - bt1
        };
      }
      if (mode === 'hotspot') {
        var rh = runWasmSync(compilerModule, fs, ['super-c', 'hotspot', '--static', '--target=wasm', jobsFlag, '/work/main.spc'], baseEnv);
        return {
          mode: 'hotspot',
          exitCode: rh.exitCode,
          stdout: stripWorkPrefix(rh.stdout),
          stderr: stripWorkPrefix(rh.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'inspect') {
        var insFlags = sanitizeUserFlags(rawFlags, 'inspect');
        var insCacheKey = tgt + '\0' + arch + '\0' + insFlags.join(' ') + '\0' + (code || '');
        var insCachePath = '/tmp/cache/.play_inspect/' + hashCodeText(insCacheKey) + '.json';
        var prevIns = fs.readText(insCachePath);
        if (prevIns) {
          try {
            var cachedIns = JSON.parse(prevIns);
            if (cachedIns) {
              return {
                mode: 'inspect',
                cached: true,
                exitCode: 0,
                inspect: cachedIns,
                inspectFlags: insFlags,
                stdout: '',
                stderr: '',
                compileMs: 0
              };
            }
          } catch (_) {}
        }
        var insArgv = ['super-c', 'inspect', '--json', jobsFlag, '--target=' + tgt, '--arch=' + arch].concat(insFlags, ['/work/main.spc']);
        var ri = runWasmSync(compilerModule, fs, insArgv, baseEnv);
        var parsedIns = null;
        if (ri.exitCode === 0 && ri.stdout) {
          try {
            parsedIns = JSON.parse(ri.stdout);
          } catch (_) {
            parsedIns = null;
          }
        }
        if (parsedIns) {
          fs.mkdirp('/tmp/cache/.play_inspect');
          fs.writeText(insCachePath, ri.stdout);
        }
        return {
          mode: 'inspect',
          cached: false,
          exitCode: parsedIns ? 0 : (ri.exitCode || 1),
          inspect: parsedIns,
          inspectFlags: insFlags,
          stdout: stripWorkPrefix(ri.stdout),
          stderr: stripWorkPrefix(ri.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'emit-c') {
        var ecFlags = sanitizeUserFlags(rawFlags, 'emit-c');
        var ecArgv = ['super-c', 'build', '--target=wasm', '--emit-c', jobsFlag, '--out-dir=/work/emitc'].concat(ecFlags, ['/work/main.spc']);
        var re = runWasmSync(compilerModule, fs, ecArgv, baseEnv);
        var compileMs = Date.now() - t0;
        var emittedCFiles = [];
        if (re.exitCode === 0) {
          var files = [];
          fs.nodes.forEach(function (node, k) {
            if (node.kind !== 'file' || k.indexOf('/work/emitc/') !== 0) return;
            var base = k.slice(k.lastIndexOf('/') + 1);
            if (k.endsWith('.c') || k.endsWith('.h') || base === '__cflags' || base === '__ldflags' || base === '__units') {
              files.push(k);
            }
          });
          files.sort();
          var stripPrefix = '/work/emitc/debug/raw/';
          var hasRawPrefix = files.length > 0 && files.every(function (k) { return k.indexOf(stripPrefix) === 0; });
          if (!hasRawPrefix) stripPrefix = '/work/emitc/';
          for (var i = 0; i < files.length; i++) {
            emittedCFiles.push({ path: files[i].slice(stripPrefix.length), text: fs.readText(files[i]) });
          }
        }
        return {
          mode: 'emit-c',
          exitCode: re.exitCode,
          stdout: stripWorkPrefix(re.stdout),
          stderr: stripWorkPrefix(re.stderr),
          emittedCFiles: emittedCFiles,
          compileMs: compileMs
        };
      }
      // Default: compile to wasm and execute.
      var b = buildWasm(code, rawFlags);
      if (b.rb.exitCode !== 0) {
        return {
          mode: 'run',
          exitCode: b.rb.exitCode,
          stdout: stripWorkPrefix(b.rb.stdout),
          stderr: stripWorkPrefix(b.rb.stderr),
          compileMs: b.compileMs
        };
      }
      if (!b.outBytes) {
        return {
          mode: 'run',
          exitCode: 1,
          stdout: stripWorkPrefix(b.rb.stdout),
          stderr: stripWorkPrefix(b.rb.stderr) + '\nplayground: compiler did not emit /work/out.wasm',
          compileMs: b.compileMs
        };
      }
      var t1 = Date.now();
      var userMod = new WebAssembly.Module(b.outBytes);
      userMod.__scMemSpec = parseMemoryImport(b.outBytes);
      var userFs = new MemFS();
      userFs.mkdirp('/work');
      userFs.mkdirp('/tmp');
      var rr = runWasmSync(userMod, userFs, ['main'], ['HOME=/work', 'TMPDIR=/tmp', 'SC_NCPU=' + compilerJobs]);
      var compErr = stripWorkPrefix(b.rb.stderr);
      return {
        mode: 'run',
        exitCode: rr.exitCode,
        stdout: rr.stdout,
        stderr: (compErr ? compErr + '\n' : '') + rr.stderr,
        compileMs: b.compileMs,
        runMs: Date.now() - t1
      };
    }

    return {
      fs: fs,
      exec: exec,
      warmup: warmup,
      collectNewCache: collectNewCache,
      lsp: lsp,
      stdFiles: stdKeys.length,
      seededCacheFiles: seededCount
    };
  }

  // Browser Web Worker / SharedWorker entrypoint.
  var isShared = typeof SharedWorkerGlobalScope !== 'undefined' && typeof self !== 'undefined' && (self instanceof SharedWorkerGlobalScope);
  var isDedicated = !isShared && typeof self !== 'undefined' && typeof self.postMessage === 'function' && typeof module === 'undefined';
  if (isShared || isDedicated) {
    var session = null;
    var cacheDb = null;
    var cacheNs = '';
    var persistedKeys = new Map();
    var initPromise = null;
    var prewarmDone = false;
    var DEFAULT_HELLO = [
      '// Super-C running natively inside your browser via WebAssembly.',
      'pub fn main() i32 {',
      '    let name = "Super-C";',
      '    println("Hello from {} in WebAssembly!", name);',
      '    let mut sum: i64 = 0;',
      '    for i in 1..=10 {',
      '        sum += i;',
      '    }',
      '    println("Sum 1..=10 = {}", sum);',
      '    return 0;',
      '}',
      ''
    ].join('\n');

    var flushTimer = null;
    function flushCacheToIdb() {
      if (!session || !cacheDb || !cacheNs) return;
      var added = session.collectNewCache(persistedKeys);
      if (added.length) idbSaveEntries(cacheDb, cacheNs, added);
    }
    function scheduleFlushCacheToIdb() {
      if (flushTimer !== null) return;
      flushTimer = setTimeout(function () {
        flushTimer = null;
        flushCacheToIdb();
      }, 50);
    }

    function joinBase(baseUrl, rel) {
      if (!baseUrl) return rel;
      return baseUrl.replace(/\/+$/, '') + '/' + rel.replace(/^\/+/, '');
    }

    function ensureLoaded(baseUrl, bundledHint, statusPort) {
      if (session) return Promise.resolve(session);
      if (initPromise) return initPromise;
      var p = fetch(joinBase(baseUrl, 'play/manifest.json'), { cache: 'no-cache' }).then(function (r) {
        if (!r.ok) {
          if (bundledHint) return null;
          throw new Error('missing');
        }
        return r.json();
      }).catch(function (err) {
        if (bundledHint) return null;
        throw err;
      }).then(function (man) {
        if (man) {
          if (!man.bundled) throw new Error('not-bundled');
          return loadFromUrls(
            joinBase(baseUrl, man.wasm || 'play/super-c.wasm'),
            joinBase(baseUrl, man.std || 'play/std-bundle.json'),
            man.cache ? joinBase(baseUrl, man.cache) : null,
            statusPort
          );
        }
        return loadFromUrls(
          joinBase(baseUrl, 'play/super-c.wasm'),
          joinBase(baseUrl, 'play/std-bundle.json'),
          joinBase(baseUrl, 'play/cache-bundle.json'),
          statusPort
        );
      });
      initPromise = p.catch(function (err) {
        initPromise = null;
        throw err;
      });
      return initPromise;
    }

    function handlePortMessage(port, msg) {
      if (msg.type === 'prewarm') {
        if (prewarmDone) {
          port.postMessage({ type: 'prewarmed' });
          return;
        }
        var base = msg.baseUrl || '';
        ensureLoaded(base, true, null).then(function (sess) {
          // Signal readiness immediately so visible snippet lsp-sync requests run without waiting
          // behind full compile/inspect prewarming.
          port.postMessage({ type: 'prewarmed' });
          if (!prewarmDone) {
            prewarmDone = true;
            var src = msg.code || DEFAULT_HELLO;
            setTimeout(function () {
              if (!session) return;
              try {
                session.warmup(src, ['-O2']);
                scheduleFlushCacheToIdb();
              } catch (_) {}
            }, 120);
          }
        }).catch(function () {
          port.postMessage({ type: 'prewarmed' });
        });
        return;
      }
      if (msg.type === 'init') {
        ensureLoaded(msg.baseUrl || '', !!msg.bundled, port).then(function (sess) {
          port.postMessage({ type: 'ready', stdFiles: sess.stdFiles, cacheFiles: sess.seededCacheFiles });
        }).catch(function (err) {
          var em = err && err.message ? String(err.message) : String(err || '');
          if (em === 'not-bundled' || em === 'missing') {
            port.postMessage({ type: 'not-bundled' });
          } else {
            port.postMessage({ type: 'error', error: 'Failed to load playground Wasm: ' + em });
          }
        });
        return;
      }
      if (msg.type === 'load-local') {
        try {
          var mod = new WebAssembly.Module(msg.wasmBytes);
          session = createSession(mod, msg.stdBundle || {}, null);
          port.postMessage({ type: 'ready', stdFiles: session.stdFiles });
        } catch (err) {
          port.postMessage({ type: 'error', id: msg.id, error: String(err) });
        }
        return;
      }
      if (msg.type === 'warmup') {
        if (!session) return;
        try {
          var wr = session.warmup(msg.code || '', ['-O2']);
          port.postMessage({ type: 'warmed', ok: wr.ok, compileMs: wr.compileMs, cached: wr.cached });
          scheduleFlushCacheToIdb();
          var wOpts = msg.opts && typeof msg.opts === 'object' ? msg.opts : null;
          var wCode = msg.code || '';
          var wInsFlags = wOpts && Array.isArray(wOpts.flags) ? wOpts.flags : ['--profile=release'];
          if (wOpts && wOpts.target && wOpts.arch) {
            setTimeout(function () {
              if (!session) return;
              try {
                session.exec('inspect', wCode, { target: wOpts.target, arch: wOpts.arch, flags: wInsFlags });
                scheduleFlushCacheToIdb();
              } catch (_) {}
            }, 0);
          }
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-sync') {
        if (!session) return;
        try {
          var sr = session.lsp.sync(msg.code || '', msg.version || 1, !!msg.wantTokens, !!msg.wantHints);
          sr.type = 'lsp-sync';
          sr.id = msg.id;
          sr.version = msg.version;
          port.postMessage(sr);
          scheduleFlushCacheToIdb();
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-hover') {
        if (!session) return;
        try {
          var hr = session.lsp.hover(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          hr.type = 'lsp-hover';
          hr.id = msg.id;
          port.postMessage(hr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-complete') {
        if (!session) return;
        try {
          var cr = session.lsp.complete(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          cr.type = 'lsp-complete';
          cr.id = msg.id;
          port.postMessage(cr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-sig') {
        if (!session) return;
        try {
          var gr = session.lsp.signatureHelp(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          gr.type = 'lsp-sig';
          gr.id = msg.id;
          port.postMessage(gr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-def') {
        if (!session) return;
        try {
          var dr = session.lsp.definition(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          dr.type = 'lsp-def';
          dr.id = msg.id;
          port.postMessage(dr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-fmt') {
        if (!session) return;
        try {
          var fr = session.lsp.format(msg.code || '', msg.version || 1);
          fr.type = 'lsp-fmt';
          fr.id = msg.id;
          port.postMessage(fr);
        } catch (_) {
          port.postMessage({ type: 'lsp-fmt', id: msg.id, edits: null, ms: 0 });
        }
        return;
      }
      if (msg.type === 'exec') {
        if (!session) {
          port.postMessage({ type: 'error', error: 'Compiler is not loaded.' });
          return;
        }
        try {
          var res = session.exec(msg.mode || 'run', msg.code || '', msg.opts || {});
          res.type = 'result';
          res.id = msg.id;
          if (msg.inspectKey) res.inspectKey = msg.inspectKey;
          if (msg.hotspotKey) res.hotspotKey = msg.hotspotKey;
          port.postMessage(res);
          scheduleFlushCacheToIdb();
        } catch (err) {
          port.postMessage({ type: 'error', id: msg.id, error: String(err) });
        }
      }
    }

    if (isShared) {
      self.onconnect = function (ev) {
        var port = ev.ports[0];
        port.onmessage = function (e) { handlePortMessage(port, e.data || {}); };
        port.start();
      };
    } else {
      self.onmessage = function (e) { handlePortMessage(self, e.data || {}); };
    }

    function loadFromUrls(wasmUrl, stdUrl, cacheUrl, statusPort) {
      if (statusPort) statusPort.postMessage({ type: 'status', text: 'Downloading super-c.wasm & std...' });
      return Promise.all([
        fetch(wasmUrl).then(function (r) {
          if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + wasmUrl);
          return r.arrayBuffer();
        }),
        fetch(stdUrl).then(function (r) {
          if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + stdUrl);
          return r.json();
        }),
        openCacheDb()
      ]).then(function (triple) {
        var wasmBuf = triple[0];
        var stdObj = triple[1];
        cacheDb = triple[2];
        cacheNs = computeCacheNamespace(wasmBuf, stdObj);
        if (statusPort) statusPort.postMessage({ type: 'status', text: 'Compiling WebAssembly module...' });
        return Promise.all([
          WebAssembly.compile(wasmBuf),
          idbLoadNamespace(cacheDb, cacheNs)
        ]).then(function (resPair) {
          var mod = resPair[0];
          mod.__scMemSpec = parseMemoryImport(new Uint8Array(wasmBuf));
          var idbCache = resPair[1] || {};
          var markerKey = '__sc_bundle_url__';
          var seededUrl = '';
          if (idbCache[markerKey]) {
            try { seededUrl = DECODER.decode(idbCache[markerKey]); } catch (_) { seededUrl = ''; }
            delete idbCache[markerKey];
          }
          var needBundle = !!(cacheUrl && seededUrl !== cacheUrl);
          var bundlePromise = needBundle
            ? fetch(cacheUrl).then(function (r) { return r.ok ? r.json() : null; }).catch(function () { return null; })
            : Promise.resolve(null);
          return bundlePromise.then(function (bundledCache) {
            var merged = {};
            persistedKeys = new Map();
            var toPersist = [];
            function recordSig(key, bytes) {
              var inLen = bytes ? bytes.length : 0;
              var ih = (2166136261 ^ inLen) >>> 0;
              var istep = inLen > 4096 ? Math.floor(inLen / 1024) : 1;
              for (var iq = 0; iq < inLen; iq += istep) {
                ih ^= bytes[iq];
                ih = Math.imul(ih, 16777619) >>> 0;
              }
              if (inLen > 0) {
                ih ^= bytes[inLen - 1];
                ih = Math.imul(ih, 16777619) >>> 0;
              }
              persistedKeys.set(key, inLen + ':' + ih.toString(16));
            }
            if (bundledCache) {
              var bkeys = Object.keys(bundledCache);
              for (var bi = 0; bi < bkeys.length; bi++) {
                var bk = bkeys[bi];
                var bv = bundledCache[bk];
                var bbytes = bv instanceof Uint8Array ? bv : (typeof bv === 'string' ? decodeBase64(bv) : null);
                if (bbytes && bbytes.length > 0) {
                  var bp = bk.indexOf('/tmp/cache/') === 0 ? bk : ('/tmp/cache/' + bk.replace(/^\/+/, ''));
                  merged[bp] = bbytes;
                  if (!idbCache[bp]) {
                    toPersist.push([bp, bbytes]);
                    recordSig(bp, bbytes);
                  }
                }
              }
              if (cacheDb && cacheUrl) {
                toPersist.push([markerKey, ENCODER.encode(cacheUrl)]);
              }
            }
            var ikeys = Object.keys(idbCache);
            for (var ii = 0; ii < ikeys.length; ii++) {
              merged[ikeys[ii]] = idbCache[ikeys[ii]];
              recordSig(ikeys[ii], idbCache[ikeys[ii]]);
            }
            session = createSession(mod, stdObj, merged);
            if (toPersist.length && cacheDb && cacheNs) {
              idbSaveEntries(cacheDb, cacheNs, toPersist);
            }
            return session;
          });
        });
      });
    }
  }

  // Node.js CommonJS export for automated end-to-end verification.
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = {
      MemFS: MemFS,
      decodeBase64: decodeBase64,
      runWasmSync: runWasmSync,
      createLspClient: createLspClient,
      createSession: createSession,
      WASI_SYSROOT_HEADERS: WASI_SYSROOT_HEADERS
    };
  }
})();
)";
}
