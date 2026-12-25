// Dynamic library loading, symbol lookup, and unloading (`dlopen`/`dlsym`/`dlclose` on POSIX,
// `LoadLibraryW`/`GetProcAddress`/`FreeLibrary` on Windows; `Unsupported` on WASI).
// All operations are `unsafe` because loading runs library initializers and symbols are untyped.

@platform(macos | ios | linux | android)
import dlfcn;
import std::platform::error;
import std::platform::path;

@platform(windows)
extern "C" "windows.h" {
    fn LoadLibraryW(path: *const u16) *mut void;
    @layout(8, 8)
    type FARPROC;
    fn GetProcAddress(module: *mut void, name: *const char) FARPROC;
    fn FreeLibrary(module: *mut void) i32;
}

// Bit-cast overlay converting Win32 `FARPROC` function pointers returned by `GetProcAddress` to `*mut void`.
@platform(windows)
union ProcBits {
    pub h: FARPROC,
    pub p: *mut void,
}

/// Handle to a dynamically loaded shared library.
///
/// Ownership: Unloads the library on drop, invalidating all symbol addresses obtained from it.
@no_const
pub struct Library {
    handle: *mut void,
}

/// Loads the shared library at `path` with immediate symbol binding (`RTLD_NOW | RTLD_LOCAL`).
///
/// Errors: Returns [`IoError`] if the loader rejects `path`.
///
/// Safety: Loading executes the library's static initializers in this process.
@platform(macos | ios | linux | android)
pub unsafe fn open(path: str) Result<Library, IoError> {
    let np = path::native(path, IoOp::LoadLibrary)?;
    let h = dlfcn::dlopen(np.ptr(), dlfcn::RTLD_NOW | dlfcn::RTLD_LOCAL);
    if h == null {
        return Err(IoError::new(IoErrorKind::Other, IoOp::LoadLibrary));
    }
    return Ok(Library::adopt(h));
}
/// Loads the DLL at `path` via `LoadLibraryW`.
///
/// Errors: Returns [`IoError`] if the loader fails to load `path`.
///
/// Safety: Loading executes `DllMain` and static initializers in this process.
@platform(windows)
pub unsafe fn open(path: str) Result<Library, IoError> {
    let np = path::native(path, IoOp::LoadLibrary)?;
    let h = LoadLibraryW(np.ptr());
    if h == null {
        return Err(error::last_error(IoOp::LoadLibrary));
    }
    return Ok(Library::adopt(h));
}
/// Always returns `Unsupported` because WASI cannot dynamically load libraries.
///
/// Safety: Matches the cross-platform `open` contract.
@platform(wasm)
pub unsafe fn open(_path: str) Result<Library, IoError> {
    return Err(error::unsupported(IoOp::LoadLibrary));
}

extend Library {
    @platform(!wasm)
    fn adopt(handle: *mut void) Library {
        return Library { handle: handle };
    }

    /// Looks up exported symbol `name` and returns its raw address.
    ///
    /// Errors: Returns [`IoError`] if `name` is not found or contains an interior NUL.
    ///
    /// Safety: Caller must cast the address to the exact ABI type exported by the library and
    /// use it only while `self` remains loaded.
    @platform(macos | ios | linux | android)
    pub unsafe fn symbol(self: &Library, name: str) Result<*mut void, IoError> {
        let n = path::native(name, IoOp::Symbol)?;
        let p = dlfcn::dlsym(self.handle, n.ptr());
        if p == null {
            return Err(IoError::new(IoErrorKind::NotFound, IoOp::Symbol));
        }
        return Ok(p);
    }
    /// Looks up exported symbol `name` via `GetProcAddress` and returns its raw address.
    ///
    /// Errors: Returns [`IoError`] if `name` is not found or contains an interior NUL.
    ///
    /// Safety: Caller must cast the address to the exact ABI type exported by the library and
    /// use it only while `self` remains loaded.
    @platform(windows)
    pub unsafe fn symbol(self: &Library, name: str) Result<*mut void, IoError> {
        let mut n = String::from_str(name);
        if name.find_byte(0) >= 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Symbol));
        }
        let p = ProcBits { h: GetProcAddress(self.handle, n.cstr()) }.p;
        if p == null {
            return Err(error::last_error(IoOp::Symbol));
        }
        return Ok(p);
    }
    /// Always returns `Unsupported` on WASI.
    ///
    /// Safety: Matches the cross-platform `symbol` contract.
    @platform(wasm)
    pub unsafe fn symbol(self: &Library, _name: str) Result<*mut void, IoError> {
        return Err(error::unsupported(IoOp::Symbol));
    }
}

extend Library {
    /// Unloads the library and reports any unload error ignored by `Drop`.
    ///
    /// Errors: Returns [`IoError`] if `dlclose` fails.
    ///
    /// Safety: No symbol address obtained from this library may be used afterwards.
    @platform(macos | ios | linux | android)
    pub unsafe fn close(self: Library) Result<Unit, IoError> {
        let h = self.handle;
        forget(self);
        if dlfcn::dlclose(h) != 0 {
            return Err(IoError::new(IoErrorKind::Other, IoOp::Close));
        }
        return Ok(Unit {});
    }
    /// Unloads the DLL via `FreeLibrary` and reports any unload error ignored by `Drop`.
    ///
    /// Errors: Returns [`IoError`] if `FreeLibrary` fails.
    ///
    /// Safety: No symbol address obtained from this library may be used afterwards.
    @platform(windows)
    pub unsafe fn close(self: Library) Result<Unit, IoError> {
        let h = self.handle;
        forget(self);
        if FreeLibrary(h) == 0 {
            return Err(error::last_error(IoOp::Close));
        }
        return Ok(Unit {});
    }
    /// Always returns `Unsupported` on WASI.
    ///
    /// Safety: Matches the cross-platform `close` contract.
    @platform(wasm)
    pub unsafe fn close(self: Library) Result<Unit, IoError> {
        forget(self);
        return Err(error::unsupported(IoOp::Close));
    }
}

extend Library as Free {
    @platform(macos | ios | linux | android)
    pub fn free(self: &mut Library) {
        let _ = unsafe dlfcn::dlclose(self.handle);
    }
    @platform(windows)
    pub fn free(self: &mut Library) {
        let _ = unsafe FreeLibrary(self.handle);
    }
    @platform(wasm)
    pub fn free(self: &mut Library) {}
}
