/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Detection and finiteness of the degree kernel of a discrete quotient -/

public section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace B] [IsTopologicalAddGroup B]
    (d : A →+ ℤ) (ρ : A →+ B) (W : AddSubgroup A) (hw : W ≤ d.ker)
    {t : A} (ht : 0 < d t)

/-- Adjoining one element of positive degree suffices to separate the
degree-zero classes modulo an open subgroup of degree zero. -/
theorem mem_of_mem_sup_zmultiples (a : A) (ha : d a = 0)
    (h : a ∈ W ⊔ AddSubgroup.zmultiples t) (hw : W ≤ d.ker) (ht : 0 < d t) : a ∈ W := by
  obtain ⟨x, hx, _, ⟨n, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [map_add, map_zsmul, AddMonoidHom.mem_ker.mp (hw hx), zero_add, zsmul_eq_mul,
    Int.cast_id] at ha
  change x + n • t ∈ W
  rw [(mul_eq_zero.mp ha).resolve_right ht.ne', zero_smul, add_zero]
  exact hx

include ht hw in
/-- A single open subgroup corresponding to the subgroup obtained by
adjoining the multiples of a positive class yields both finiteness and
detection by the closed image on the degree kernel. -/
theorem finite_degree_kernel_of_corresponds
    (h : Corresponds ρ (W ⊔ AddSubgroup.zmultiples t)) :
    Finite (QuotientAddGroup.lift W d hw).ker ∧
      ∀ a, d a = 0 → ρ a ∈ (W.map ρ).topologicalClosure → a ∈ W := by
  let H := W ⊔ AddSubgroup.zmultiples t
  have hW : W ≤ H := le_sup_left
  let f := QuotientAddGroup.mk' H
  let g := QuotientAddGroup.lift W f (fun _ ha => (QuotientAddGroup.eq_zero_iff _).mpr (hW ha))
  let D := QuotientAddGroup.lift W d hw
  obtain ⟨⟨V, hv, _⟩, hfin⟩ := h
  constructor
  · have : Finite (A ⧸ H) := hfin
    apply Finite.of_injective (g.comp D.ker.subtype)
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, hx⟩ hg
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective W x
    apply Subtype.ext
    exact (QuotientAddGroup.eq_zero_iff a).mpr
      (mem_of_mem_sup_zmultiples d W a hx ((QuotientAddGroup.eq_zero_iff a).mp hg) hw ht)
  · intro a ha hρ
    apply mem_of_mem_sup_zmultiples d W a ha _ hw ht
    have hv' : W.map ρ ≤ V.toAddSubgroup := AddSubgroup.map_le_iff_le_comap.mpr (hv ▸ hW)
    rw [← hv]
    exact closure_minimal hv' V.isClosed hρ

end ProCGroups.Abelian
