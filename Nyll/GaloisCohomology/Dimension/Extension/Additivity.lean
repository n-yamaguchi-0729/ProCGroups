/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.LowerBound
public import Nyll.GaloisCohomology.Dimension.TopDegree.Retracts

/-!
# Additivity of cohomological p-dimension in extensions

A pro-p kernel with finite top cohomology gives the lower bound via
the prime-field coefficient. For a central kernel that cohomology can
be infinite. A Sylow retraction detects a nonzero class, and the trivial
ambient action replaces the finiteness hypothesis.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime] (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G))

include hK

/-- Ribes–Zalesskii, Proposition 7.4.2(b)(i). The dimension is additive
for a pro-p kernel with finite top cohomology and a quotient of finite
p-dimension. -/
theorem pDimension_eq_add_of_finite_top (hpro : HasPGroupOpenNormalBasis p K)
    {n : ℕ} (hd : dimension K = n)
    (hf : Finite (continuousCohomology n (trivialIntegralZModPLifted p K)))
    (hm : pDimension (G ⧸ K) p ≠ ⊤) :
    pDimension G p = pDimension K p + pDimension (G ⧸ K) p := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  have hn := (dimension_eq_pDimension_of_proP hpro).symm.trans hd
  obtain ⟨m, he⟩ := ENat.ne_top_iff_exists.mp hm
  refine le_antisymm (pDimension_le_add_quotient K hK Fact.out) ?_
  rw [hn, ← he, ← Nat.cast_add]
  exact pDimension_add_le_of_top_kernel K hK hn he.symm
    (nontrivial_top_trivial_of_proP hpro hd) (Or.inl hf)

omit [K.Normal] in
/-- A nonzero class on a Sylow factor of a central subgroup lifts back to
the whole subgroup by its continuous retraction. -/
theorem nontrivial_top_trivial_of_le_center (hc : K ≤ Subgroup.center G)
    {n : ℕ} (hn : pDimension K p = ↑n) :
    Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p K)) := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨P, hP⟩ := exists_profiniteSylow K p
  have : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨r, hr⟩ := exists_sylow_retraction_of_le_center K hK hc hP
  let s : P →ₜ* K := ⟨P.subtype, continuous_subtypeVal⟩
  have hrs : r.comp s = ContinuousMonoidHom.id P := by
    apply ContinuousMonoidHom.ext
    exact hr
  exact nontrivial_top_trivial_of_retract r s hrs hP.proP
    ((pDimension_eq_dimension_sylow hP).symm.trans hn)

/-- Ribes–Zalesskii, Proposition 7.4.2(b)(ii). A central kernel gives
additivity without a finiteness assumption on its cohomology. -/
theorem pDimension_eq_add_of_le_center (hc : K ≤ Subgroup.center G)
    (hm : pDimension (G ⧸ K) p ≠ ⊤) :
    pDimension G p = pDimension K p + pDimension (G ⧸ K) p := by
  refine le_antisymm (pDimension_le_add_quotient K hK Fact.out) ?_
  by_cases hk : pDimension K p = ⊤
  · have he := pDimension_closedSubgroup_le K hK p
    rw [hk] at he
    exact le_top.trans he
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hk
  obtain ⟨m, he⟩ := ENat.ne_top_iff_exists.mp hm
  rw [← hn, ← he, ← Nat.cast_add]
  exact pDimension_add_le_of_top_kernel K hK hn.symm he.symm
    (nontrivial_top_trivial_of_le_center K hK hc hn.symm) (Or.inr hc)

end ContinuousCohomology
