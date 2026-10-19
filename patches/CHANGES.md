# Disclosed Mathlib changes

The fresh checkout of Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` was compared with the bundled patched files. There are exactly two changes:

1. `Mathlib/Data/NNRat/Defs.lean`: rename the instance declaration `Rat.instZeroLEOneClass` to `Rat.instZeroLEOneClassAuxiliary20261016`. Its type and proof body (`zero_le_one := rfl`) are unchanged.
2. `Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean`: add the import `Mathlib.Analysis.Fourier.AddCircle`. No declaration or proof body in this file is changed.

These are part of the fixed dependency input. The release does not represent the dependency as unmodified upstream Mathlib. Their importers must use coherently rebuilt patched dependency objects. Full replacement files, exact hashes, upstream revision, and the upstream license are provided alongside this description.
