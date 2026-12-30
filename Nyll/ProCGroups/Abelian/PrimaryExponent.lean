/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Primary annihilators on a congruence class of degrees -/

public section

namespace ProCGroups.Abelian

variable {ℓ : ℕ} (hℓ : ℓ.Prime)

include hℓ in
/-- On some congruence class containing the given positive degree, the
ℓ-part of the orders of all the multiplicative groups stays bounded. -/
theorem exists_residue_order_bound {q d : ℕ} (hq : 1 < q) (hd : 0 < d) :
    ∃ m N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → (n : ZMod N) = (d : ZMod N) →
      ¬ℓ ^ m ∣ q ^ n - 1 := by
  by_cases h : ℓ ∣ q
  · refine ⟨1, 1, Nat.one_pos, fun n hn _ he => hℓ.not_dvd_one ?_⟩
    rw [pow_one] at he
    have hp : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    exact (Nat.dvd_add_right he).mp (by rw [Nat.sub_add_cancel hp]; exact dvd_pow h hn.ne')
  let m := q ^ d - 1
  have hm : q ^ d - 1 < ℓ ^ m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hℓ.two_le m)
  have : NeZero (ℓ ^ m) := ⟨(pow_pos hℓ.pos m).ne'⟩
  let u := ZMod.unitOfCoprime q ((hℓ.coprime_iff_not_dvd.mpr h).symm.pow_right m)
  refine ⟨m, orderOf u, orderOf_pos u, fun n _ he hdiv => ?_⟩
  have hu : u ^ n = u ^ d := pow_eq_pow_iff_modEq.mpr ((ZMod.natCast_eq_natCast_iff ..).mp he)
  have hv : q ^ n ≡ q ^ d [MOD ℓ ^ m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
    simpa only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime] using congrArg Units.val hu
  have h₁ : 1 ≡ q ^ n [MOD ℓ ^ m] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow n q (by omega))).mpr hdiv
  have h₂ := one_lt_pow₀ hq hd.ne'
  exact (Nat.not_le_of_gt hm)
    (Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) ((Nat.modEq_iff_dvd' h₂.le).mp (h₁.trans hv)))

include hℓ in
/-- Cancel the unbounded prime-to-ℓ factor without assuming a common
exponent for the primary group. -/
theorem primary_nsmul_of_not_dvd {T : Type*} [AddCommGroup T] {x : T} {d m b : ℕ}
    (hp : ∃ e : ℕ, ℓ ^ e • x = 0) (hb : ¬ℓ ^ m ∣ b)
    (h : ℓ ^ d • b • x = 0) : ℓ ^ (d + m) • x = 0 := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hℓ).mp (addOrderOf_dvd_of_nsmul_eq_zero he)
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hr]
  apply pow_dvd_pow
  by_contra! hlt
  rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hr] at h
  have he' := (pow_dvd_pow ℓ hlt.le).trans h
  rw [pow_add] at he'
  exact hb (Nat.dvd_of_mul_dvd_mul_left (pow_pos hℓ.pos d) he')

end ProCGroups.Abelian
