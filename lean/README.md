# Lean verification: three agents and any number of goods

For every finite set of at least four indivisible goods, the minimum number of **complete labelled EFX allocations** for three agents is exactly three. Item values are nonnegative real numbers and add across goods. Every physical good in a rival bundle may be deleted, including goods valued at zero.

The main result is [`MinimumMultiplicity.exact_three`](src/MinimumMultiplicity.lean). The accompanying `MinimumMultiplicity.literal_answer` proves the result against [a direct statement in terms of owner functions and deletion sums](src/MinimumMultiplicity/LiteralEFX.lean). In the direct statement, `LiteralEFX.FairOwner` is the EFX condition, `successes` is the finite set of successful owner maps and `Counts` is the set of possible cardinalities as valuations vary.

## Reproduce the proof locally

Prerequisites: Python 3.10 or newer, Git, and [elan](https://github.com/leanprover/elan) for Lean. Preparation requires internet access unless the exact Lean and Mathlib versions are already installed.

From the repository root, run in Bash (Linux, macOS or WSL on Windows):

```sh
bash lean/build.sh
```

The script installs the pinned Lean 4.36.0 toolchain, prepares Mathlib at the manifest's pinned commit, fetches its cache and invokes the verifier. The default Mathlib checkout and a fresh dated build-record directory are created alongside the repository. Set `MATHLIB_DIR=/path/to/mathlib4` to reuse an existing clean checkout at the pinned commit. The initial dependency installation may require several gigabytes of storage. The script prints the build-record directory, containing logs and the verifier's output.

After checking the source hashes, the verifier compiles every project module with `lean -j1 --trust=0`, validates the actual import locations and then checks the axiom list for both final theorems. It requires no precompiled objects from this project, numerical certificates or solver. The final two axiom lists are both `[propext, Classical.choice, Quot.sound]`. The Lean source and the manifest are sufficient in addition to the pinned toolchain and Mathlib dependencies.

The [GitHub Actions verification runs](https://github.com/jb11206/EFX_three-agent-multiplicity/actions/workflows/verify.yml) use the same command from a fresh checkout. Each successful run records the checked commit, toolchain and axiom output.
