# Conditional Compilation Without #ifdef

If you have ever maintained a cross-platform C codebase, you have stared into an abyss of nested `#if defined(_WIN32) && !defined(__MINGW32__) && (defined(_M_X64) || defined(__x86_64__))` blocks, wondering which `#endif` matched the `#if` from three screens ago.

Super-C has **no preprocessor and no `#ifdef`**. Instead, platform, architecture, and build-mode selection are clean, syntax-checked attributes and typed prelude constants.

## Built-In Build Constants

Eight reserved constants are always in scope from the prelude (`__std::build`):

| Constant | Type | Values |
|---|---|---|
| `PLATFORM` | `Platform` | `Windows`, `MacOS`, `Linux`, `Wasm`, `IOS`, `Android` |
| `ARCH` | `Arch` | `X86_64`, `AArch64`, `Wasm32` |
| `POINTER_WIDTH` | `u32` | `64` (or `32` on `wasm32`) |
| `ENDIAN` | `Endian` | `Little` (or `Big`) |
| `PROFILE` | `str<'static>` | `"debug"`, `"release"`, or custom `[profile.*]` name |
| `TEST` | `bool` | `true` under `super-c test`, `false` otherwise |
| `LOCKDEP` | `bool` | `true` when lock-order checking is enabled |
| `OVERFLOW_CHECKS` | `bool` | `true` unless disabled in the profile |

Because `PLATFORM`, `ARCH`, `POINTER_WIDTH`, `ENDIAN`, `TEST`, `LOCKDEP`, and `OVERFLOW_CHECKS` are decided **before name resolution**, an untaken `if` or `switch` branch is parsed for valid syntax and then cleanly removed, meaning it can even reference functions that only exist on another OS!

```superc
pub fn main() i32 {
    let os_name = switch PLATFORM {
        MacOS => "macOS",
        Linux => "Linux",
        Windows => "Windows",
        Wasm => "WebAssembly",
        IOS => "iOS",
        Android => "Android",
    };

    let arch_name = switch ARCH {
        AArch64 => "ARM64",
        X86_64 => "x86-64",
        Wasm32 => "wasm32",
    };

    println("Running on {} ({}, {}-bit, profile={})", os_name, arch_name, POINTER_WIDTH, PROFILE);
    return 0;
}
```

And notice: if you misspell a variant like `Platform::Macos` even inside an untaken branch for another OS, the compiler **still catches the typo immediately**. No more discovering six months later that your Windows branch hasn't parsed since February.

## Item-Level Gates: `@platform`, `@arch`, and `@when`

When an entire function, struct, import, or `extend` method only belongs on certain targets, tag it directly:

```superc
@platform(macos | linux)
fn path_separator() char {
    return '/';
}

@platform(windows)
fn path_separator() char {
    return '\\';
}

@platform(wasm | ios | android)
fn path_separator() char {
    return '/';
}

@arch(aarch64)
fn default_page_bytes() usize {
    return 16384;
}

@arch(!aarch64)
fn default_page_bytes() usize {
    return 4096;
}

pub fn main() i32 {
    println("separator='{}', page={} bytes", path_separator(), default_page_bytes());
    return 0;
}
```

Look at the combinators inside `@platform(...)` and `@arch(...)`:

- **`|`** means union: `@platform(macos | linux)`
- **`!`** means complement: `@arch(!wasm32)`
- **Stacking attributes** means intersection: putting both `@platform(linux)` and `@arch(x86_64)` on an item compiles it only on Linux x86-64.

Need to gate an item on build-mode booleans instead of OS/CPU? Use `@when(...)` over `TEST`, `LOCKDEP`, and `OVERFLOW_CHECKS`:

```superc
@when(TEST)
fn mode_label() str<'static> {
    return "test harness";
}

@when(!TEST)
fn mode_label() str<'static> {
    return "application";
}

pub fn main() i32 {
    println("mode = {}", mode_label());
    return 0;
}
```

## Checking Profile Names Safely

`PROFILE` works in `if` and `switch` just like any string constant, *with a twist*: the compiler checks that every string literal compared against `PROFILE` is a real built-in profile or a `[profile.*]` from your `build.toml`. Typo `"relese"` and the compiler catches it instead of silently taking the `else` branch forever!

## Summary

- Use `@platform(...)`, `@arch(...)`, and `@when(...)` to gate items, imports, and `extend`/`extern` members cleanly.
- Use `if PLATFORM == ...` / `switch ARCH { ... }` inside functions; untaken branches are parsed (catching syntax and variant typos) and then pruned before resolution.
- `PROFILE` is checked against known profiles so dead typos never slip past review.
