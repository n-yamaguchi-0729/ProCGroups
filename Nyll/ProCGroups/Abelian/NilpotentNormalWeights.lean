/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterSpace
public import Mathlib.GroupTheory.Nilpotent

/-! # Normal nilpotent subgroups act trivially on scalar weights -/

public section

universe u v

open scoped commutatorElement

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {D : Subgroup G} [D.Normal] {a : G →* Kˣ}

/-- A scalar conjugation weight of any normal subgroup kills every
normal nilpotent subgroup of the ambient group. Otherwise iterating
commutators with one element would never reach the identity. -/
theorem nilpotent_le_weight_ker (h : Nontrivial (normalCharacterSpace D a))
    (E : Subgroup G) [E.Normal] [Group.IsNilpotent E] : E ≤ a.ker := by
  intro g hg
  by_contra hne
  have hn : (a g : K) - 1 ≠ 0 := sub_ne_zero.mpr fun e ↦ hne (Units.ext e)
  obtain ⟨f, hf⟩ := exists_ne (0 : normalCharacterSpace D a)
  obtain ⟨x, hx⟩ : ∃ x : D, f.val x ≠ 0 :=
    not_forall.mp fun he ↦ hf (Subtype.ext (funext he))
  let c (y : D) := MulAut.conjNormal g y * y⁻¹
  have hc (y : D) (hy : f.val y ≠ 0) : f.val (c y) ≠ 0 := by
    unfold c
    rw [normalCharacterSpace.mul, normalCharacterSpace.conj, normalCharacterSpace.inv]
    have hu := mul_ne_zero hn hy
    rw [sub_mul, one_mul, sub_eq_add_neg] at hu
    exact hu
  have he (n : ℕ) : ∃ y : D, y.val ∈ E.lowerCentralSeries n ∧ f.val y ≠ 0 := by
    induction n with
    | zero =>
      refine ⟨c x, ?_, hc x hx⟩
      exact Subgroup.commutator_le_left E D
        (Subgroup.commutator_mem_commutator hg x.property)
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨c y, ?_, hc y hy'⟩
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator hg hy
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries E).mp inferInstance
  obtain ⟨y, hy, hy'⟩ := he n
  rw [hn, Subgroup.mem_bot] at hy
  exact hy' ((congrArg f.val (show y = 1 from Subtype.ext hy)).trans
    (normalCharacterSpace.one f))

end ProCGroups.Abelian
