# Pro-C groups

[![Lean verification](https://github.com/n-yamaguchi-0729/ProCGroups/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/n-yamaguchi-0729/ProCGroups/actions/workflows/lean.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-235E77)](lean-toolchain)
[![Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-4B6A54)](LICENSE)

[Mathematical guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/pro-c-groups/) · [Entry points](Nyll/All.lean) · [Full NYLL collection](https://github.com/n-yamaguchi-0729/NYLL) · [Source browser](https://n-yamaguchi-0729.github.io/NYLL/browse/)

This Lean library studies profinite groups through their finite quotients,
continuous representations and free constructions. The results below connect
the structure of pro-p groups to low-degree cohomology and describe how
free pro-C products behave under passage to closed subgroups.

## Continuous cohomology and dimension

### [Shapiro’s lemma for closed subgroups](Nyll/GaloisCohomology/ClosedShapiro/ShapiroEquivalence.lean#L66)

Restricting cochains to H and evaluating at the identity gives a natural additive isomorphism $H^n_{\mathrm{cont}}(G,\mathrm{Coind}_H^G A) \cong H^n_{\mathrm{cont}}(H,A)$ in every degree. The groups here are computed from continuous cochains.

G is profinite, H is any closed subgroup and A is a topological ℤ-module with a continuous H-action. The degree n is nonnegative. The proof also covers coefficients without the discrete topology.

### [Cohomological dimension of a closed subgroup](Nyll/GaloisCohomology/Dimension/ClosedEquality.lean#L42)

If the p-part of the supernatural index of H in G is finite, then H and G have the same p-cohomological dimension whenever the dimension of G is finite. The subgroup may have infinite index.

Let p be prime and H a closed subgroup of a profinite group G. Assume cdₚ(G) is finite and the exponent of p in the supernatural index [G : H] is finite.

### [Cohomological dimension in a profinite extension](Nyll/GaloisCohomology/Dimension/Extension/Subadditivity.lean#L81)

The kernel and quotient bound the cohomological dimension of an extension by the inequality cdₚ(G) ≤ cdₚ(K) + cdₚ(G/K). The inequality allows infinite dimensions.

G is a profinite group, K is a closed normal subgroup and p is a prime. The quotient carries its profinite topology.

### [Four criteria for a free pro-p group](Nyll/GaloisCohomology/Dimension/Projectivity/FreeCriterion.lean#L54)

For a pro-p group G, the following are equivalent. Its p-cohomological dimension is at most one. Its second continuous cohomology with trivial coefficients in 𝔽ₚ vanishes. It is free pro-p. It is projective among profinite groups.

Fix a prime p. The profinite group G has a neighborhood basis of open normal subgroups whose quotients are finite p-groups. There is no finite generation assumption.

## Strong completeness and free constructions

### [Strong completeness under bounded Fitting height](Nyll/ProCGroups/StrongCompleteness/BoundedFittingHeight.lean#L55)

Every subgroup of finite abstract index in G is open. Thus the topology of G is determined by its abstract finite-index subgroups under the stated uniform bound.

G is a topologically finitely generated profinite group. One integer n must bound the lengths of normal series with nilpotent factors in all continuous finite quotients of G. In particular, all those quotients are soluble.

### [The completed tensor product as a separated completion](Nyll/ProCGroups/CompletedGroupAlgebra/ProfiniteModules/AbstractTensor/SeparatedCompletion.lean#L65)

The canonical map on algebraic tensors extends to a topological additive isomorphism from the separated completion of the algebraic tensor product to the completed tensor product. The topology here is induced by the finite quotient maps.

Over a ring Λ, A is a right module whose additive group is profinite and whose multiplication by each fixed scalar is continuous. B is a left module equipped with a compact Hausdorff topology. The assertion concerns the separated completion and does not require the original map of tensors to be injective.

### [The cartesian kernel of a free pro-C product](Nyll/ProCGroups/FreeProducts/Cartesian/Freeness.lean#L44)

The kernel of the canonical projection from the free pro-C product of A and B to A × B is free pro-C on the pointed profinite space of mixed commutators a⁻¹b⁻¹ab. The distinguished point is the identity.

C is a variety of finite groups closed under extensions. Both A and B are pro-C groups, and their continuous maps to the ambient group satisfy the universal property of the free pro-C product.

### [Closed embeddings of free pro-C products](Nyll/ProCGroups/FreeProducts/Embeddings/ClosedEmbedding.lean#L80)

Continuous injections of two factors into corresponding larger factors induce a closed topological embedding of their free pro-C products. This applies in particular to a pair of closed subgroups.

Take an extension-closed variety C of finite groups, four pro-C groups A, B, X and Y, and continuous injective homomorphisms A → X and B → Y. Use the free pro-C products for the two pairs.

## Further reading

[Free pro-C groups](Nyll/ProCGroups/FreeProC/Basic.lean) · [Weighted Golod–Shafarevich criterion](Nyll/ProCGroups/GolodShafarevich/WeightedFiniteCriterion.lean) · [Completed Crowell sequence](Nyll/ProCGroups/CrowellExactSequence/Profinite/MainTheorem.lean) · [Pontryagin biduality](Nyll/ProCGroups/Abelian/ProfiniteBidual.lean)

## Use this library

The [toolchain](lean-toolchain) selects **Lean 4.37.0**. The
[manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) at `b19a33db3379` and [Stacks](https://github.com/n-yamaguchi-0729/Stacks/tree/eb0a4de82637b391b4d9847df34c25de628507db) at `eb0a4de82637`.
Use one `Nyll` dependency per project. To combine distributions, use
[NYLL](https://github.com/n-yamaguchi-0729/NYLL) instead.

Add this block to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "Nyll"
git = "https://github.com/n-yamaguchi-0729/ProCGroups.git"
rev = "main"
```

Run `lake update Nyll` in the consuming project and commit its generated
`lake-manifest.json` to keep the resolved revisions. For the entire
distribution use `import Nyll`. For a narrower import, choose the line
you need from these examples.

```lean
import Nyll.ProCGroups.All
import Nyll.GaloisCohomology.ProP.All
import Nyll.GaloisCohomology.Dimension.All
import Nyll.GaloisCohomology.ClosedShapiro.All
import Nyll.GaloisCohomology.FiniteQuotientCohomology.All
```

## Build and verification

Run these commands from the root of a checkout with the committed manifest.

```sh
lake exe cache get
lake --wfail build +Nyll
```

The first command fetches Mathlib’s cache. The second builds the `Nyll`
entry point and its imports with warnings treated as failures. This edition
contains **2,415 Lean source files** and depends on **484 Stacks modules**
through direct and transitive imports. These are source counts.

For verification, check the Lean build, the declaration audit, NanoDa and
Lean kernel replay in the [workflow](https://github.com/n-yamaguchi-0729/ProCGroups/actions/workflows/lean.yml).
Inspect the run for the exact commit and the outcome of each stage.
The Lean declarations specify the statements and assumptions.
Their mathematical interpretation requires separate review.

## Authorship and license

[Naganori Yamaguchi](https://github.com/n-yamaguchi-0729) sets the mathematical goals and scope, directs development and maintains NYLL. OpenAI Codex wrote the original NYLL code under his direction.

<!-- nyll-publication:credits:begin -->
Original NYLL code and documentation are copyright © 2026 Naganori Yamaguchi and released under the [Apache License 2.0](LICENSE), except where a file specifies otherwise. See [NOTICE](NOTICE) for third-party credits. Upstream authors retain their rights. An absent copyright notice does not transfer ownership to NYLL.

The source history includes work from [Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem), earlier FLT contributors and Mathlib. The source maps in this distribution preserve the upstream notices and earlier attributions.
<!-- nyll-publication:credits:end -->
