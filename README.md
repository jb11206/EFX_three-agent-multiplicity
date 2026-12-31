**DOI:** [10.13140/rg.2.2.33717.51685](https://doi.org/10.13140/rg.2.2.33717.51685)

# Exact Multiplicity of EFX Allocations for Three Agents with Additive Valuations

This repository accompanies the preprint of the same title. For three agents with nonnegative additive valuations, every finite set of at least four indivisible goods admits at least three complete labelled EFX allocations. For each inventory size in that range, a strictly positive integer profile has exactly three.

For EFX, each actual good is removed in turn from the other agent's bundle, including goods that the observer values at zero. The count distinguishes labelled owner maps, not just unordered partitions.

| Material | Where to start |
|:---|:---|
| Shorter research paper | [PDF](manuscript/exact-multiplicity-three-agents.pdf): result, proof structure and sharp construction, with Lean for some supporting arguments |
| Complete hand proof | [PDF](manuscript/exact-multiplicity-three-agents-complete-hand-proof.pdf): all mathematical arguments in one document |
| Manuscript sources | [Source and build instructions](manuscript/README.md) |
| Analytical reading route | [Proof guide](proof/arbitrary-inventory.md), [foundations](proof/foundations.md) and [sharp family](proof/sharpness.md) |
| Complete Lean proof | [Theorem](lean/src/MinimumMultiplicity.lean), [literal formulation](lean/src/MinimumMultiplicity/LiteralEFX.lean) and [local verification](lean/README.md) · [optional independent kernel check](lean/external-check/README.md) |
| Six, seven, eight and nine goods | [Finite cases and exact sample counts](examples/README.md) |
| Other three-agent results | [Supplementary mathematical notes](results/README.md) |

The universal lower bound proves the additive three-agent case of the multiplicity lower bound proposed in Neoh and Teh, [*Understanding EFX Allocations: Counting and Variants*](https://arxiv.org/abs/2504.03951), Conjecture 6.1. Three-agent existence is due to Chaudhury, Garg and Mehlhorn, [*EFX Exists for Three Agents*](https://arxiv.org/abs/2002.05119).

The [verification guide](lean/README.md) gives a single-command source rebuild. Public [Lean verification runs](https://github.com/jb11206/EFX_three-agent-multiplicity/actions/workflows/verify.yml) report their results for the exact checked commit.
