/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.UniquePrimeSubgroup

/-!
# Maximal abelian normal subgroups of nilpotent groups

The centralizer of a maximal abelian normal subgroup is the subgroup
itself. A larger centralizer would give a nonidentity central element
in the quotient and hence a larger abelian normal subgroup.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup

variable {P : Type*} [Group P]

/-- In a nilpotent group, a maximal abelian normal subgroup is
self-centralizing. -/
theorem centralizer_eq_of_maximal_abelian_normal [Group.IsNilpotent P]
    {A : Subgroup P} (h : Maximal (fun B : Subgroup P ↦ B.Normal ∧ IsMulCommutative B) A) :
    centralizer (A : Set P) = A := by
  obtain ⟨⟨hn, ha⟩, hmax⟩ := h
  let C := centralizer (A : Set P)
  let π := QuotientGroup.mk' A
  have hc : π.ker ≤ C := by
    rw [show π.ker = A from QuotientGroup.ker_mk' A]
    exact A.le_centralizer
  apply le_antisymm _ A.le_centralizer
  by_contra hne
  have hne' : C.map π ≠ ⊥ := fun he ↦ hne (by
    have := C.map_eq_bot_iff.mp he
    rwa [show π.ker = A from QuotientGroup.ker_mk' A] at this)
  have : (C.map π).Normal := Subgroup.normal_centralizer.map π (QuotientGroup.mk'_surjective A)
  obtain ⟨t, ht⟩ := ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne')
  let L := zpowers t.val
  have hnL : L.Normal := normal_of_le_center (zpowers_le.mpr t.property.2)
  let B := L.comap π
  have hB : B.Normal := hnL.comap π
  have hle : A ≤ B := by
    have := ker_le_comap π L
    rwa [show π.ker = A from QuotientGroup.ker_mk' A] at this
  have hbc : B ≤ C := (comap_mono (zpowers_le.mpr t.property.1) :
    B ≤ (C.map π).comap π).trans (comap_map_eq_self hc).le
  have hab : IsMulCommutative B := by
    apply (π.subgroupComap L).isMulCommutative_of_isCyclic_of_ker_le_center
    intro a ha'
    have ha'' : a.val ∈ A :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp ha'))
    exact mem_center_iff.mpr fun b ↦ Subtype.ext
      (mem_centralizer_iff.mp (hbc b.property) a.val ha'').symm
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective A t.val
  have hx' : x ∈ B := show π x ∈ zpowers t.val from hx.symm ▸ mem_zpowers t.val
  exact ht (Subtype.ext (hx.symm.trans
    ((QuotientGroup.eq_one_iff x).mpr (hmax ⟨hB, hab⟩ hle hx'))))

/-- A finite p-group with a unique subgroup of order p has a normal
self-centralizing cyclic subgroup. -/
theorem HasCyclicPrimeTorsion.exists_selfCentralizing_cyclic [Finite P] {p : ℕ}
    [Fact p.Prime] (h : HasCyclicPrimeTorsion p P) (hP : IsPGroup p P) :
    ∃ A : Subgroup P, A.Normal ∧ IsCyclic A ∧ centralizer (A : Set P) = A := by
  let S := {B : Subgroup P | B.Normal ∧ IsMulCommutative B}
  have : Group.IsNilpotent P := hP.isNilpotent
  obtain ⟨A, hA⟩ := (Set.toFinite S).exists_maximal
    ⟨⊥, inferInstance, isCyclic_of_subsingleton.isMulCommutative⟩
  have : IsMulCommutative A := hA.1.2
  exact ⟨A, hA.1.1, (h.of_injective A.subtype A.subtype_injective).isCyclic
    (hP.to_subgroup A), centralizer_eq_of_maximal_abelian_normal hA⟩

end ProCGroups.FiniteGroups
