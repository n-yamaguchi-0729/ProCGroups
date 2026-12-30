/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.InverseLimits.Presentations
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.QuotientBasisLimits
public import Mathlib.Tactic.TFAE

/-!
# Characterizations of pro-C groups

Ribes–Zalesskii, Theorem 2.1.3. We compare the definition by a surjective
system with the open-normal-quotient criterion, a separated basis, and
a quotient inverse limit taken over some basis. The ambient group is
topological with no compactness or separation hypotheses.
-/

@[expose] public section

namespace ProCGroups.ProC

open InverseSystems

universe u

/-- A presentation by quotients belonging to C, over some open normal
basis, with the given quotient maps as coordinates. -/
def HasProCQuotientPresentation (C : FiniteGroupClass.{u}) (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∃ J : Set (OrderDual (OpenNormalSubgroupInClass C G)), IsQuotientBasis J ∧
    ∃ e : G ≃ₜ* ((openNormalSubgroupInClassSystem C G).restrict J).inverseLimit,
      ∀ (i : J) (g : G), ((openNormalSubgroupInClassSystem C G).restrict J).projection i
        (e g) = openNormalSubgroupInClassProj i.val g

variable {C : FiniteGroupClass.{u}} {G : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A quotient presentation is a surjective inverse system of discrete members. -/
theorem HasProCQuotientPresentation.presentation (h : HasProCQuotientPresentation C G) :
    HasProCPresentation C G := by
  obtain ⟨J, hJ, e, _⟩ := h
  refine ⟨J, inferInstance, hJ.nonempty, hJ.directed,
    (openNormalSubgroupInClassSystem C G).restrict J, inferInstance, inferInstance,
    ?_, fun i ↦ (OrderDual.ofDual i.val).property, ?_, ⟨e⟩⟩
  · intro i
    exact inferInstanceAs
      (DiscreteTopology (G ⧸ ((OrderDual.ofDual i.val).val : Subgroup G)))
  · intro i j hij
    exact OpenNormalSubgroupInClass.map_surjective
      (U := OrderDual.ofDual i.val) (V := OrderDual.ofDual j.val) hij

/-- A compact group with a separated open normal basis in C is
the inverse limit of the corresponding quotients. -/
theorem quotientPresentation_of_exactBasis (hC : C.Formation)
    (h : HasExactOpenNormalQuotientBasisInClass C G) : HasProCQuotientPresentation C G := by
  have := h.1
  have := t2Space_of_exactOpenNormalQuotientBasisInClass h
  have hG := hasOpenNormalBasisInClass_of_hasExactOpenNormalQuotientBasisInClass h
  have hJ : IsQuotientBasis (Set.univ : Set (OrderDual (OpenNormalSubgroupInClass C G))) := by
    intro W ho hw
    obtain ⟨U, hu, hc⟩ := hG W ho hw
    exact ⟨⟨OrderDual.toDual ⟨U, hc⟩, Set.mem_univ _⟩, hu⟩
  exact ⟨_, hJ, hJ.equivInverseLimit hC, hJ.projection_equivInverseLimit hC⟩

/-- **Ribes–Zalesskii, Theorem 2.1.3(a–d).** The four equivalent criteria. -/
theorem proC_characterizations (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hC : C.Formation) :
    List.TFAE [HasProCPresentation C G,
      CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
        ∀ U : OpenNormalSubgroup G, C (G ⧸ (U : Subgroup G)),
      HasExactOpenNormalQuotientBasisInClass C G,
      HasProCQuotientPresentation C G] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨hc, ht, hd⟩ := h.profinite
    exact ⟨hc, ht, hd, HasOpenNormalBasisInClass.quotient_mem hC (h.basis hC.quotientClosed)⟩
  tfae_have 2 → 3 := by
    rintro ⟨hc, ht, hd, h⟩
    have hG := HasOpenNormalBasisInClass.of_allOpenNormalQuotients h
    exact ⟨hc, hG.exists_openNormalBasisInClassFamily⟩
  tfae_have 3 → 4 := quotientPresentation_of_exactBasis hC
  tfae_have 4 → 1 := HasProCQuotientPresentation.presentation
  tfae_finish

/-- Comparison with the basis predicate used by bundled pro-C groups. -/
theorem hasProCPresentation_iff_basis [CompactSpace G] [T2Space G] (hC : C.Formation) :
    HasProCPresentation C G ↔ HasOpenNormalBasisInClass C G :=
  ⟨fun h ↦ h.basis hC.quotientClosed, fun h ↦
    (quotientPresentation_of_exactBasis hC
      ⟨inferInstance, h.exists_openNormalBasisInClassFamily⟩).presentation⟩

end ProCGroups.ProC
