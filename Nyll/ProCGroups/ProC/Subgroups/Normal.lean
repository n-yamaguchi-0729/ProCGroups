/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup

/-!
# Normal subgroups of pro-C groups

If the finite-group class is closed under normal subgroups, restriction
to a normal subgroup preserves the open normal basis property. For a
closed normal subgroup this gives a pro-`C` group, without assuming
closure under arbitrary subgroups.
-/

@[expose] public section

namespace ProCGroups.ProC.HasOpenNormalBasisInClass

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G] [TopologicalSpace G]

/-- **Ribes–Zalesskii, Proposition 2.2.1.** Restriction of an open normal
`C`-basis to a normal subgroup needs only normal-subgroup closure of `C`. -/
theorem of_normalSubgroup (hC : C.NormalSubgroupClosed)
    (hG : HasOpenNormalBasisInClass C G) (H : Subgroup G) [H.Normal] :
    HasOpenNormalBasisInClass C H := by
  intro W ho hw
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp ho
  rw [← he] at hw ⊢
  obtain ⟨U, hu, hq⟩ := hG O hO hw
  let V := OpenNormalSubgroup.comap H.subtype continuous_subtypeVal U
  refine ⟨V, fun x hx ↦ hu hx, ?_⟩
  let q := QuotientGroup.mk' (U : Subgroup G)
  let f := q.comp H.subtype
  have hn : f.range.Normal := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.Normal.map (inferInstanceAs H.Normal) _ (QuotientGroup.mk'_surjective _)
  have hker : f.ker = (V : Subgroup H) := by
    ext x
    exact QuotientGroup.eq_one_iff (N := (U : Subgroup G)) x.val
  exact C.mem_of_mulEquiv ((QuotientGroup.quotientKerEquivRange f).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)) (hC f.range hq)

/-- Every finite step obtained by restricting an open normal quotient to
a normal subgroup, and then taking a further quotient, belongs to `C`. -/
theorem normal_section_mem (hC : C.NormalSubgroupClosed) (hq : C.QuotientClosed)
    (hG : HasOpenNormalBasisInClass C G) (H K : Subgroup G) [H.Normal] [K.Normal]
    [IsTopologicalGroup G] (U : OpenNormalSubgroup G)
    (h : H ⊓ (U : Subgroup G) ≤ K) :
    C (H ⧸ K.subgroupOf H) := by
  have ho : IsOpen (↑(K.subgroupOf H) : Set H) :=
    Subgroup.isOpen_mono (H₁ := (U : Subgroup G).subgroupOf H)
      (fun x hx ↦ h ⟨x.property, hx⟩) ((openNormalSubgroup_isOpen U).preimage continuous_subtypeVal)
  let V : OpenNormalSubgroup H :=
    ⟨⟨K.subgroupOf H, ho⟩, inferInstanceAs (K.subgroupOf H).Normal⟩
  exact hasAllOpenNormalQuotientsInClass_of_basis_of_quotientClosed C.isomClosed hq
    (hG.of_normalSubgroup hC H) V

end ProCGroups.ProC.HasOpenNormalBasisInClass
