# Lean verification: three agents and any number of goods

For every finite set of at least four indivisible goods, the minimum number of **complete labelled EFX allocations** for three agents is exactly three. Item values are nonnegative real numbers and add across goods. Every physical good in a rival bundle may be deleted, including goods valued at zero.

The main result is [`MinimumMultiplicity.exact_three`](src/MinimumMultiplicity.lean). The accompanying `MinimumMultiplicity.literal_answer` proves the result against [a direct statement in terms of owner functions and deletion sums](src/MinimumMultiplicity/LiteralEFX.lean). In the direct statement, `LiteralEFX.FairOwner` is the EFX condition, `successes` is the finite set of successful owner maps and `Counts` is the set of possible cardinalities as valuations vary.

## Reproduce the proof locally

Prerequisites: Python 3.10 or newer, Git, and [elan](https://github.com/leanprover/elan) for Lean. Preparation requires internet access unless the exact Lean and Mathlib versions are already installed.

From this directory, use a new checkout of the pinned Mathlib. These example shell commands assume a POSIX shell:

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
elan toolchain install leanprover/lean4:v4.36.0
(cd ../mathlib4 && lake exe cache get)
LEAN_BIN="$(cd ../mathlib4 && elan which lean)"
python3 verify.py --lean "$LEAN_BIN" --mathlib ../mathlib4 --out ../efx-build
```

Use a new output path. After checking the source hashes, the verifier compiles every project module with `lean -j1 --trust=0`, validates the actual import locations and then checks the axiom list for both final theorems. It requires no precompiled objects from this project, numerical certificates or solver. The final two axiom lists are both `[propext, Classical.choice, Quot.sound]`. The Lean source and the manifest are sufficient in addition to the pinned toolchain and Mathlib dependencies.
