# Theorem 1.1 without a gate assumption

[`FractionalDimension.CapacityNoGate.capacity_no_gate`](src/IntrinsicCapacity/CapacityNoGate.lean)
proves the two no-gate bounds in `C_final.tex`, SHA-256
`8e788e4d2932debc8ad383b875ec91e0fdcdba863cd463a3fa4621dc930c9036`.
It covers Theorem 1.1(1) and the $h=2$ case of Theorem 1.1(2). The $h\ge3$
case needs the quantitative lattice-map and buffered logical hierarchy
arguments in the manuscript.

The input is a family of binary stabilizer codes with actual finite generating
presentations and at least one logical qubit per block. The geometric
assumptions are a uniform componentwise Assouad cover at some finite real
exponent and an upper ball bound $|B(v,r)|\le C_b r^\beta$ for $r\ge1$.
The cover exponent is independent of $\beta$. The Lean theorem works for
$\beta>1$, with the paper's $\beta\ge2$ as a specialization.
Extended graph distance assigns infinite distance across components.
The volume hypothesis uses integer radii, which suffice in a unit-edge graph.
The output uses the attained ordinary distance and one positive constant
for each inequality, uniform across the family. It gives the endpoint
exponents with constants from the separator proof in this repository.

| Step | Lean module |
| --- | --- |
| Extended-distance balls and uniform packing | [CapacityMetric](src/IntrinsicCapacity/CapacityMetric.lean) |
| Padded cut from bounded overlap | [CapacityWeakCut](src/IntrinsicCapacity/CapacityWeakCut.lean) |
| Hereditary separators, correctable balls, and the $h=2$ distance bound | [CapacityWeakSeparator](src/IntrinsicCapacity/CapacityWeakSeparator.lean) |
| Two cuts and the rate–distance bound | [CapacityWeakRate](src/IntrinsicCapacity/CapacityWeakRate.lean) |
| Actual distance, the two conclusions, and a disconnected two-qubit example | [CapacityNoGate](src/IntrinsicCapacity/CapacityNoGate.lean) and [CapacityNoGateExample](src/IntrinsicCapacity/CapacityNoGateExample.lean) |

## Replay

Build the root library and its pinned dependencies following the
[repository reproduction instructions](../NATIVE435_REPRODUCTION.md).
With those imports available in the root Lake environment, run from the
repository root on Linux or WSL.

```sh
lake env bash capacity-no-gate/verify.sh capacity-no-gate/.lake/replay
```

Choose a new output directory for each run. This compiles the six modules
with Lean 4.35.0 and `--trust=0`. The last module calls the endpoint for an
actual disconnected check graph and prints recursive axiom dependencies for
that call and the general theorem. The historical 772-module
`SOURCE_MANIFEST.json` records the original proof collection. This directory
adds a separate proof and replay entry.
