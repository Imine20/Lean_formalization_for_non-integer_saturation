# Merging freshly built dependency products

After the current dependency build has genuinely succeeded and all dependency
compiler/writer jobs have stopped, run from the repository:

```sh
python3 -B scripts/merge_dependency_products.py \
  --build-receipt verification_results/dependencies_build001/RESULT.json \
  --ack-no-active-dependency-writers \
  --output verification_results/dependencies_merge001
```

The new PUBLIC import root is
`verification_results/dependencies_merge001/public`. Use that one root, together
with the official pinned runtime, as the dependency input to the fresh PROJECT
build. No historical accepted PROJECT object is copied or used by this script.
Every ordinary file under each newly built package's `.lake/build/lib/lean` is
copied; `.olean` private/server/other sidecar parts are not filtered out. Same-path
identical byte copies retain all package provenance. Different-byte collisions,
case collisions, links, special files, path escapes, and any of the 772 PROJECT
module artifact paths are rejected. All 185 explicit Mathlib imports must have
actual `.olean` files in the merged result.

The copy hashes each source stream, hashes the destination to confirm equality,
and checks source file identity/size/timestamps during and after copying. It
requires an explicit quiescent-writer acknowledgment and records that assumption;
it does not pretend that a filesystem-stat check independently detects every
possible hostile concurrent modification. Whole-input content guards remain a
separate required build/audit step.

Non-Lean `lib` and `ir` products are preserved under `native_artifacts/PACKAGE/`.
Any actual dynamic library is listed in the result as requiring runtime-route
review. The current fresh project driver uses only the selected runtime's native
library paths; this merger does not secretly change that driver or set additional
`LD_LIBRARY_PATH` entries. Stop for that explicit review if dynamic libraries are
reported. The nine pinned package configuration files currently declare no
`extern_lib`, `dynlib`, or custom `moreLinkArgs`; that source observation is not a
substitute for the actual product inventory.

This result is a byte-copy qualification. It does not establish independent
kernel, Std3, imported-body, manuscript, or whole-article acceptance.
