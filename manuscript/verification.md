# Formal verification

The principal checked declaration is
`MinimumMultiplicity.exact_three`. It quantifies over
an arbitrary finite type of goods with decidable equality, assumes
at least four goods, and returns the least member of the set of
realised EFX counts on that type. Nonnegativity is part of the
definition of that set. No geometric condition, positivity
assumption, or case-dispatch hypothesis remains.

An independent definition of an owner map is used in a second
declaration, `MinimumMultiplicity.literal_answer`.
The definition quantifies over all \(i\ne j\) and each \(g\) with
\(x(g)=j\), and compares the sum for owner \(i\) with the sum for owner
\(j\) over goods unequal to \(g\). Both the count and all deletion tests
are on the original labelled goods. Neither permutations of agents
nor goods of zero value are identified or discarded.

The final theorem was checked using Lean 4.36.0 with the ordinary
kernel at trust level zero. Its axiom audit reports only
propositional extensionality, classical choice, and soundness of
quotients. The four finite evaluations at six to nine goods are
illustrations of the sharp family, not the method of verification
of the universal theorem. The [companion repository](https://github.com/jb11206/EFX_three-agent-multiplicity)
includes the complete source, a pinned verifier, and a concordance
connecting the mathematical lemmas to their formal proofs. The PDF
is readable on its own; checking the supporting lemmas supplied only
in Lean requires the accompanying source.
