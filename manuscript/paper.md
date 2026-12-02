---
title: "Exact Multiplicity of EFX Allocations for Three Agents with Additive Valuations"
author: "J. Bratby"
date: "2 December 2026"
lang: en-GB
documentclass: article
fontsize: 11pt
papersize: letter
geometry: [top=29mm, bottom=27mm, left=28mm, right=28mm]
colorlinks: true
linkcolor: black
urlcolor: MidnightBlue
abstract: |
  We determine the minimum number of complete envy-free-up-to-any-good (EFX) allocations for three agents with nonnegative additive valuations. On every labelled set of \(m\ge4\) goods, at least three distinct labelled EFX allocations exist, and a strictly positive integer profile attains exactly three. Each deletion test applies to every actual good in a rival bundle, including a good the comparing agent values at zero. The lower-bound proof rules out a profile with exactly two allocations, decomposing their physical intersections into same-partition, disjoint-bundle, rotating-bundle and stationary-bundle cases. In the stationary case both outside cuts may genuinely cross, and exact and strict prices at the fixed owner's bundle are treated separately. The unrestricted lower bound and sharpness are verified in Lean against an independent specification of labelled owner maps and literal deletion.
---

# Introduction

Envy-freeness up to any good (EFX) asks that for each ordered pair of agents, deleting any one good from the second agent's bundle removes the first agent's envy of it. Chaudhury, Garg and Mehlhorn established existence for three agents with additive valuations [1]. This work concerns a different question: how many *different complete allocations* are guaranteed to be EFX? Neoh and Teh study this counting question and propose a lower bound of \(n\) allocations for \(n\) agents [2, Conjecture 6.1]. For three agents the cases of four and five goods already follow from their small-inventory bounds and sharp examples [2, Proposition 3.6, Theorem 3.8 and Appendix D.1]. The result here establishes the same minimum without any upper bound on the inventory.

A labelled allocation distinguishes two assignments that differ on the owner of any good, even if the three physical bundles are the same. This distinction matters: permuting a single partition can give several allocations, whereas in other cases a new partition is necessary. Throughout, valuations are nonnegative and additive, and EFX quantifies over each good, whether or not it contributes value to the comparison.

# Model and result

Let \(G\) be a finite set of \(m\) labelled goods, and let \(I=\{0,1,2\}\). A complete allocation is a function \(x:G\to I\), with bundles \(X_i=x^{-1}(\{i\})\). For each \(i\), a profile specifies \(v_i:G\to\mathbb R_{\ge0}\); extend \(v_i\) to subsets by summation. The set \(\mathcal E(v)\) consists of the owner functions for which
\[
v_i(X_i)\ \ge\ v_i(X_j\setminus\{g\})
\qquad(i\ne j,\quad g\in X_j).
\]

**Theorem 1.** *For every finite \(G\) with \(|G|\ge4\), the minimum of \(|\mathcal E(v)|\) over these profiles is 3. Equality is attained by a strictly positive integral profile in which every row has distinct prices for distinct subsets.*

For comparison, the minima for \(m=0,1,2,3\) are \(1,3,6,6\), respectively. Assigning each good to a different agent gives that many EFX allocations for any profile. At strictly positive prices, an allocation putting two goods together leaves some empty agent unable to afford a one-good deletion when \(m\le3\). Thus no further allocations are required in the minimum.

# Lower bound

The proof is a contradiction to the hypothesis that exactly two labelled allocations exhaust \(\mathcal E(v)\). A two-allocation bound supplies these two allocations. Finite generic refinement keeps all originally failed owner maps excluded; the two-allocation bound guarantees that the same two allocations survive. A separate singleton argument allows all bundles to be assumed nonempty and nonsingleton.

The price comparisons used to find a third allocation are not hypothetical thresholds selected to fit the argument. For each agent a two-seat threshold is maximised over admissible physical partitions. The matched-maxima argument represents every threshold on an actual incumbent. The reallocation rules use those genuine values to distinguish strict payment from exact payment at a retained bundle.

The case analysis below proves the lower bound using the supporting lemmas. The appendices derive the maximal-price reduction, double-attainment argument and remaining geometric cases. The PDF states the result and gives the proof structure, the sharp construction and the detailed arguments in the appendices. Some supporting lemmas are cited by their Lean declarations rather than proved in full in the text. Their proofs are in the companion source described in the formal verification section.

