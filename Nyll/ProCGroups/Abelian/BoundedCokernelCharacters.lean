/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.PowerTorsionImage

/-! # Bounded prime-power characters of a profinite cokernel -/

public section

universe u v w

open Function ProCGroups.ProC.OpenNormalSubgroup

namespace ProCGroups.Abelian

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A] [T2Space A]

/-- In a profinite abelian group with finitely many characters of order
dividing n, all n-power characters vanishing on the image of a fixed
injective endomorphism are killed by a single positive integer. -/
theorem exists_pow_cokernel_annihilator (n : ℕ) [NeZero n] (K : Type v) [Field K]
    [HasEnoughRootsOfUnity K n] [TopologicalSpace (rootsOfUnity n K)]
    [DiscreteTopology (rootsOfUnity n K)] [Finite (A →ₜ* rootsOfUnity n K)]
    (f : A →ₜ* A) (hf : Injective f) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (B : Type w) [Group B] [TopologicalSpace B] [DiscreteTopology B]
      (χ : A →ₜ* B), (∀ y, χ (f y) = 1) → ∀ x, (∃ m : ℕ, χ x ^ (n ^ m) = 1) → χ x ^ N = 1 := by
  obtain ⟨U, hU⟩ :=
    exists_openNormal_le_ker_of_finite_rootsOfUnity_characters.{u, u, v} A n K
  obtain ⟨W, hW⟩ := exists_open_pow_ker_le_map n _ (card_pow_ker_le_of_common_kernel n U hU) f hf
  let N := Nat.card (A ⧸ W.toSubgroup)
  refine ⟨N, Nat.card_pos.ne', ?_⟩
  rintro B _ _ _ χ hfχ x ⟨m, hm⟩
  let V := W ⊓ ker χ
  have hstep (a : A) (ha : a ∈ W) (he : χ a ^ n = 1) : χ a = 1 := by
    have hv : a ^ n ∈ V := ⟨W.toSubgroup.pow_mem ha n, (map_pow χ a n).trans he⟩
    obtain ⟨y, hy⟩ := hW V inf_le_left a hv
    have hc : χ (f y / a) = 1 := (quotientProj_eq_quotientProj_iff.mp hy).2
    rw [map_div, hfχ, one_div, inv_eq_one] at hc
    exact hc
  have hall (a : A) (ha : a ∈ W) (j : ℕ) (hj : χ a ^ (n ^ j) = 1) : χ a = 1 := by
    induction j with
    | zero => simpa only [pow_zero, pow_one] using hj
    | succ j ih =>
      apply ih
      rw [pow_succ, pow_mul] at hj
      rw [← map_pow]
      exact hstep _ (W.toSubgroup.pow_mem ha _) (by rw [map_pow]; exact hj)
  have hmem : x ^ N ∈ W := by
    apply quotientProj_eq_one_iff.mp
    rw [map_pow]
    exact pow_card_eq_one'
  rw [← map_pow]
  exact hall _ hmem m (by rw [map_pow, ← pow_mul, mul_comm, pow_mul, hm, one_pow])

end ProCGroups.Abelian
