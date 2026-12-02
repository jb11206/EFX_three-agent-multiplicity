# Witnesses at six to nine goods

The [sharp family](../proof/sharpness.md) gives a positive integer witness for each size. The sample data below counts complete allocations to labelled owners; the checker tests each actual deletion in every rival bundle.

| Goods | Complete assignments tested | EFX assignments at the witness |
|---:|---:|---:|
| 6 | 729 | 3 |
| 7 | 2,187 | 3 |
| 8 | 6,561 | 3 |
| 9 | 19,683 | 3 |

[The valuation matrices and EFX owner maps](sharp-witnesses.json) are available as JSON. The goods are ordered as $g_0,g_1,g_2,z$, followed by the extra goods; owner indices 0, 1 and 2 denote A, B and C.

Run `python3 examples/count_witnesses.py` from the repository root to regenerate those data. The finite check confirms the counts for these four profiles, not the lower bound across all profiles.
