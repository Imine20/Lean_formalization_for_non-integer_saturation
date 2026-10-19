# Current dependency bootstrap: version 5

The current public entry point is `scripts/prepare_dependencies_v5.py`; previous
bootstrap versions are preserved development history. The ordinary fresh-clone
workflow remains fetch -> install pinned JS -> probe -> build. Use the v5 commands in
`CURRENT_DEPENDENCY_REPRODUCTION.md`. The boundary remains 185 explicit Mathlib `:olean` targets; no standards,
cache prohibitions, proof acceptance checks, or compiler pins are weakened.

If the nine pinned Git source checkouts have been copied to a different physical
repository root, do not relabel the old fetch receipt as a fetch at the new root.
Copy source plus genuine `.git` directories; exclude every package's generated
`.lake` directory and all root `.lake` entries except `packages/`. This prevents
old compiled Lake configurations with embedded absolute `__dir__` paths from
being reused. No PROJECT or dependency proof object is transferred by this source
qualification path. From the actual new repository root run:

```sh
python3 -B scripts/prepare_dependencies_v5.py --stage qualify \
  --output verification_results/dependencies_qualify001
python3 -B scripts/prepare_widget_assets.py \
  --output verification_results/widget_assets001
python3 -B scripts/prepare_dependencies_v5.py --stage probe \
  --lake "$LEAN4_ROOT/bin/lake" \
  --fetch-receipt verification_results/dependencies_qualify001/RESULT.json \
  --widget-assets-receipt verification_results/widget_assets001/RESULT.json \
  --output verification_results/dependencies_probe001
python3 -B scripts/prepare_dependencies_v5.py --stage build \
  --lake "$LEAN4_ROOT/bin/lake" \
  --fetch-receipt verification_results/dependencies_qualify001/RESULT.json \
  --widget-assets-receipt verification_results/widget_assets001/RESULT.json \
  --probe-receipt verification_results/dependencies_probe001/RESULT.json \
  --output verification_results/dependencies_build001
```

`qualify` makes only read-only Git identity/source checks. It verifies all nine
actual HEAD commits and public remotes, tracked/untracked Lean changes, the three
original mathlib configuration hashes, all eight upstream dependency pins, and
both exact patched source variants. It neither fetches nor reapplies a patch.
Its positive field is `existing_checkout_qualification_pass`; `fetch_apply_pass`
is null. Probe/build accept this genuine qualification as an alternative to a
real fresh-fetch receipt, and still require the same actual repository root.
The UI installer is run anew at the new root, producing truthful fresh paths.
