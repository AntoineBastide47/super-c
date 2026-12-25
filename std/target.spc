// Build-target metadata enums (`Platform`, `Arch`, `Endian`) backing compile-time target constants.
// Variant order matches the bit layout of `@platform` and `@arch`; compiler builds from its target
// table synthesize this module directly and use this file only as the bootstrap fallback definition.

/// Target operating system accepted by [`@platform`].
pub enum Platform {
    Windows, /// Microsoft Windows
    MacOS, /// Apple macOS
    Linux, /// Linux
    Wasm, /// WebAssembly / WASI
    IOS, /// Apple iOS
    Android, /// Android
}

/// Target CPU instruction set accepted by `@arch`.
pub enum Arch {
    X86_64, /// 64-bit x86-64
    AArch64, /// 64-bit ARM (AArch64)
    Wasm32, /// 32-bit WebAssembly
}

/// Target byte order.
pub enum Endian {
    Little, /// least-significant byte first
    Big, /// most-significant byte first
}
