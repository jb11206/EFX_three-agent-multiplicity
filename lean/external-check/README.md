# Optional independent kernel check

The Lean sources prove that for three agents and every finite inventory of at least four goods, the minimum number of complete labelled EFX allocations is three. Item values are nonnegative and additive. In the EFX condition, every physical good may be deleted from a rival bundle, including goods valued at zero.

First build the source package using the pinned Lean and Mathlib versions as described in the [main README](../README.md). To check the resulting proof terms with another implementation of Lean's type theory, install or locate Nanoda (`nanoda_bin`, version 0.4.17) and run this from the repository root, substituting the actual Mathlib checkout and dated build directory printed by the build script:

```sh
LEAN_PREFIX="$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)"
python3 lean/external-check/check.py \
  --lean "$LEAN_PREFIX/bin/lean" \
  --mathlib /path/to/mathlib4 \
  --build /path/to/dated-build-record/build
```

If `nanoda_bin` is not on your PATH, add `--nanoda` with the path to its executable. The Lean distribution selected for the build must include `leanexport`.

The script exports `MinimumMultiplicity.exact_three` and `MinimumMultiplicity.literal_answer` with their transitive definitions and proof dependencies, and streams them to Nanoda. No proof archive is needed or written. Nanoda checks the exported declarations independently. It rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, with the standard natural-number and string kernel extensions enabled.

A successful run prints both named theorems, the literal specification and `Checked … declarations with no errors`. The pretty-printer hides the proof bodies in the displayed output; Nanoda still checks them. You can add `--negative-control` to remove `Classical.choice` from the whitelist and check that Nanoda rejects the export for that reason.

This is a supplementary type check of the built proof, not a substitute for rebuilding the Lean sources or examining the theorem's mathematical statement.
