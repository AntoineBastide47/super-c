// Re-exports all standard `std::math` types, aliases, and functions under one wildcard import.
// Use `import std::math::all as *;` for unqualified access, or import submodules individually.
// Specialized utilities in `std::math::extra` are excluded and share no names with this module.
// Parts of `std::math` derive from MIT-licensed third-party code; see `std/math/LICENSE`.
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::math::quat as *;
import std::math::dual_quat as *;
import std::math::geometric as *;
import std::math::fused as *;
import std::math::intersect as *;
import std::math::query as *;
import std::math::compare as *;
import std::math::common as *;
import std::math::spline as *;
import std::math::easing as *;
import std::math::elementary as *;
import std::math::integer as *;
import std::math::packing as *;
import std::math::transform as *;
import std::math::euler as *;
import std::math::color as *;
import std::math::format as *;
import std::math::noise as *;
import std::math::random as *;
import std::math::projection as *;
