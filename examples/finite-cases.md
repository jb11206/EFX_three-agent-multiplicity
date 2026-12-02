# The four finite specialisations

For \(m=6,7,8,9\), the number three has the same two meanings:
every profile has at least three complete labelled EFX allocations, and
an explicit profile has no more than three.

The all-inventory proof supplies the lower bound without enumerating all
valuation profiles. Its reductions can also be read separately at these
sizes:

| Goods | Possible unordered bundle sizes in an EFX allocation without a singleton, after positive refinement |
|---:|:---|
| 6 | \(2,2,2\) |
| 7 | \(3,2,2\) |
| 8 | \(4,2,2\); \(3,3,2\) |
| 9 | \(5,2,2\); \(4,3,2\); \(3,3,3\) |

The reductions require no assumption that the two given allocations have
the same shape. For each finite case, begin with the [general lower-bound
argument](../proof/arbitrary-inventory.md): discard the singleton case
using the singleton lemma and then compare the two actual partitions,
including physical intersections across owners.

For the upper bound, the [sharp family](../proof/sharpness.md) uses two,
three, four or five extra goods, respectively. Deleting each actual good
in the witness can also be checked by running
`python3 examples/count_witnesses.py` from the repository root. The
[result metadata](results.json) and the [explicit witness data](sharp-witnesses.json)
are available as JSON.
