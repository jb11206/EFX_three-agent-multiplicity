# Where the supporting lemmas are proved

The [foundational arguments](foundations.md) cover the at-least-two bound and the maximal-price reduction, and identify the formal singleton subcases. The [double-attainment appendix](double-attainment.md) gives the full physical-cut argument for the distinct-partition reduction. The following table connects the analytical arguments to their formal counterparts.
The [Lean sources](../lean/README.md) give a complete proof, including
the auxiliary lemmas used in the text. The links below are to mathematical
definitions and proof declarations, not to numerical assumptions.

| Step | Proof source | Main declaration(s) |
|:---|:---|:---|
| At least two labelled allocations | [CertifiedTwo](../lean/src/MinimumMultiplicity/AllocationTheory/CertifiedTwo.lean) | at_least_two_all_rungs |
| One singleton suffices for a third | [OneBareJoint](../lean/src/MinimumMultiplicity/Singletons/OneBareJoint.lean) | weak_three_of_one_bare |
| Genuine maximal price, one accepting outsider | [FreshSeat](../lean/src/MinimumMultiplicity/AllocationTheory/FreshSeat.lean) | strict_potential_cap |
| Exact and strict support for a fixed seat | [StableSeatAll](../lean/src/MinimumMultiplicity/AllocationTheory/StableSeatAll.lean) | row_rival_at_exact_floor, stable_receipt, strict_receipt |
| Every row has a matched maximum | [NoUnmatched](../lean/src/MinimumMultiplicity/Stationary/NoUnmatched.lean) | three_of_unmatched, floor_represented_of_few |
| Transposition of two bundles | [TranspositionComplete](../lean/src/MinimumMultiplicity/AllocationTheory/TranspositionComplete.lean) | third_from_matched_nonbare |
| Same-partition gate, including the 3-cycle | [PhysicalPartition](../lean/src/MinimumMultiplicity/PartitionGeometry/PhysicalPartition.lean) | quote_partition_exits |
| Distinct partitions with two unique marked receipts, including no common packet | [DoubleShadow](../lean/src/MinimumMultiplicity/InventoryTheorem/DoubleShadow.lean) | double_path_maximal_shadow, two_unique_attainments_impossible, no_common_exact_pair_impossible |
| A common bundle that changes owner | [RotationComplete](../lean/src/MinimumMultiplicity/AllocationTheory/RotationComplete.lean) | rotating_full_matched_no_stock |
| One missing exterior intersection | [StationaryNoncrossing](../lean/src/MinimumMultiplicity/PartitionGeometry/StationaryNoncrossing.lean) | stationary_noncross_exit |
| All four exterior intersections nonempty | [StationaryGauge](../lean/src/MinimumMultiplicity/Stationary/StationaryGauge.lean) | stationary_cross_exit |
| Reassemble the physical cases and restore all weak prices | [Exact](../lean/src/MinimumMultiplicity/InventoryTheorem/Exact.lean) | exhaustive_impossible, unrestricted_lower, unrestricted_minimum |

In the actual source the inventory often has the form $\operatorname{Fin}(k+3)$
with $k$ a natural-number parameter, not a fixed inventory size. The final
[public theorem](../lean/src/MinimumMultiplicity.lean) transfers to an
arbitrary finite labelled set. The [literal specification](../lean/src/MinimumMultiplicity/LiteralEFX.lean)
is written independently in terms of sums and the owner function.
