/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterSpace
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # Conjugation eigenvalues on compact groups have norm one -/

public section

universe u v

open Function

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type v} [NormedField K] {D : Subgroup G} [D.Normal] [CompactSpace D]
    {a : G →* Kˣ}

/-- Evaluating a nonzero eigencharacter at a maximum of its norm
bounds the norm of every scalar and its inverse by one. -/
theorem norm_normalCharacter_weight (h : Nontrivial (normalCharacterSpace D a))
    (g : G) : ‖(a g : K)‖ = 1 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : normalCharacterSpace D a)
  obtain ⟨y, hy⟩ : ∃ y : D, f.val y ≠ 0 :=
    not_forall.mp fun he ↦ hf (Subtype.ext (funext he))
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (normalCharacterSpace.continuous f).norm.continuousOn
  have hp : 0 < ‖f.val x‖ := (norm_pos_iff.mpr hy).trans_le (hx (Set.mem_univ y))
  have hb (t : G) : ‖(a t : K)‖ ≤ 1 := by
    have he : ‖f.val (MulAut.conjNormal t x)‖ ≤ ‖f.val x‖ :=
      hx (Set.mem_univ (MulAut.conjNormal t x))
    rw [normalCharacterSpace.conj, norm_mul] at he
    exact (mul_le_mul_iff_left₀ hp).mp (he.trans_eq (one_mul _).symm)
  refine le_antisymm (hb g) ?_
  calc
    1 = ‖(a g : K)‖ * ‖(a g⁻¹ : K)‖ := by
      rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, norm_one]
    _ ≤ ‖(a g : K)‖ * 1 := mul_le_mul_of_nonneg_left (hb g⁻¹) (norm_nonneg _)
    _ = _ := mul_one _

end ProCGroups.Abelian
