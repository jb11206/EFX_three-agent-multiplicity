# Six, seven, eight and nine goods

The [finite-case notes](finite-cases.md) specialise the general lower bound to these four sizes. The [result metadata](results.json) gives the statements in machine-readable form. The following witnesses illustrate sharpness separately: each is a matrix of strictly positive integers, and the accompanying count enumerates every complete labelled allocation.

| Goods | Owner maps tested in the witness | EFX maps in the witness | Minimum over all profiles |
|---:|---:|---:|---:|
| 6 | 729 | 3 | 3 |
| 7 | 2,187 | 3 | 3 |
| 8 | 6,561 | 3 | 3 |
| 9 | 19,683 | 3 | 3 |

The explicit matrices and successful owner maps are in [sharp-witnesses.json](sharp-witnesses.json). An owner map is a list with one entry for each good, in the order $g_0,g_1,g_2,z$, followed by the extra goods. Owner indices 0, 1 and 2 denote A, B and C.

From the repository root, reproduce the table with:

```sh
python3 examples/count_witnesses.py
```

This enumeration certifies only the counts for the four displayed valuation matrices. The [sharpness argument](../proof/sharpness.md) covers all sizes, and the [analytical proof](../proof/arbitrary-inventory.md) supplies the universal lower bound.

The four [Lean specialisations](FiniteCases.lean) follow directly from the literal arbitrary-inventory theorem. The finite witness checker is independent of Lean; it is not a universal lower-bound proof.
