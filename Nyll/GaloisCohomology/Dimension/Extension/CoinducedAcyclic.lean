/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.CoinducedRestriction
public import Nyll.GaloisCohomology.Dimension.Extension.CoinducedFixedVectors

/-!
# Acyclicity of coinduced coefficients for group extensions

Restriction to a closed subgroup and passage to fixed vectors of
a closed normal subgroup both give acyclic coefficients for the
respective groups. This is the contraction needed to shift
dimensions in Ribes–Zalesskii, Proposition 7.4.2(a).
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology

open TopRep CoinducedContraction

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (K : Subgroup G) (hK : IsClosed (K : Set G)) (A : TopRep.{u} ℤ G)

include hK in
/-- Restricting a coinduced representation to a closed subgroup gives zero
continuous cohomology in every positive degree. -/
theorem res_coinduced_eq_zero [T2Space G] [TotallyDisconnectedSpace G]
    (n : ℕ) (x : continuousCohomology.{0, u, u} (n + 1) (res K.subtype A.coind₁)) : x = 0 := by
  let : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  apply continuousCohomology_eq_zero_of_cochain_primitives K (res K.subtype A.coind₁) n _ x
  apply exists_homogeneousCochain_primitive_of_tuple_primitives
  intro f hf hc
  exact ⟨restricted K hK A n f, restricted_equivariant K hK A n f hf,
    restricted_faces K hK A n f hc⟩

include hK in
/-- The fixed vectors of a coinduced representation are acyclic for the
quotient group in every positive degree. -/
theorem quotientInvariants_coinduced_eq_zero [K.Normal]
    (n : ℕ) (x : continuousCohomology.{0, u, u} (n + 1) (quotientInvariants A.coind₁ K)) :
    x = 0 := by
  let : IsClosed (K : Set G) := hK
  let : T2Space (G ⧸ K) := inferInstance
  let : LocallyCompactSpace (G ⧸ K) := WeaklyLocallyCompactSpace.locallyCompactSpace
  apply continuousCohomology_eq_zero_of_cochain_primitives (G ⧸ K)
    (quotientInvariants A.coind₁ K) n _ x
  apply exists_homogeneousCochain_primitive_of_tuple_primitives
  intro f hf hc
  exact ⟨quotient K A n f, quotient_equivariant K A n f hf, quotient_faces K A n f hc⟩

end ContinuousCohomology
