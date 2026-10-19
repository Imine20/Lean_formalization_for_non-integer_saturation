# Current fresh dependency merger: version 2

Use `scripts/merge_dependency_products_v2.py` with the explicit reviewed dependency
producer Source path and SHA. The immutable first merger assumed only v4; v2
also accepts a genuine v5 build without claiming that copied checkouts were
fetched again. All 185 actual natural-zero target waits and complete input
before/after guards remain required, with no Source-hash or path-only substitute.

After the actual v5 dependency build has completed, with no active package writer:

```sh
python3 -B scripts/merge_dependency_products_v2.py \
  --build-receipt verification_results/dependencies_build001/RESULT.json \
  --bootstrap-source scripts/prepare_dependencies_v5.py \
  --bootstrap-source-sha256 5ea76fac80ce33f75af2ab4d139e82a2b99b1085371d838ffb5b9faed414ab80 \
  --ack-no-active-dependency-writers \
  --output verification_results/dependencies_merge001
```

Use the new `public/` subdirectory as the single dependency import root. The
complete copy, conflict rejection, all sidecar parts, native-artifact retention,
quiescent-source/stat assumptions, and explicit dynamic-library review are as
specified in `MERGE_FRESH_DEPENDENCIES.md`. Neither version performs proof
acceptance or changes the project compiler's native-library search paths.
