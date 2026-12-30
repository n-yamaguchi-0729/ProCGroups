/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.OperatorCharacterDetection

/-!
# Algebra characters on commuting operators with adjoints

A commutative closed algebra of operators carrying adjoints for a strictly positive
pairing has enough algebra characters to detect such operators. The pairing is
continuous in the second variable and can induce a weaker norm.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

open WeakDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (B : E → E →L[ℂ] ℂ) (hsym : ∀ x y, (B x y).re = (B y x).re)
  (hpos : ∀ x, 0 ≤ (B x x).re)

include hsym in
/-- Scaling a symmetric operator by a real number preserves its symmetry. -/
theorem SymmetricFor.real_smul {T : E →L[ℂ] E} (h : SymmetricFor B T) (r : ℝ) :
    SymmetricFor B ((r : ℂ) • T) := by
  intro x y
  change (B ((r : ℂ) • T x) y).re = (B x ((r : ℂ) • T y)).re
  rw [hsym, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hsym y, h x y]

variable (A : Subalgebra ℂ (E →L[ℂ] E)) [CompleteSpace A]
  (hcomm : ∀ a b : A, a * b = b * a)

include hsym hpos hcomm in
/-- A symmetric element with positive quadratic value at some vector is detected
by a character of the operator algebra. -/
theorem exists_character_of_positive (a : A) (ha : SymmetricFor B a.val)
    (v : E) (hv : 0 < (B v (a.val v)).re) :
    ∃ ξ : characterSpace ℂ A, ξ a ≠ 0 := by
  let _ : NormedCommRing A := { A.normedRing with mul_comm := hcomm }
  let r := (‖B v‖ * ‖v‖ + 1) / (B v (a.val v)).re
  let b : A := (r : ℂ) • a
  have hlarge : ‖B v‖ * ‖v‖ < (B v (b.val v)).re := by
    change ‖B v‖ * ‖v‖ < (B v ((r : ℂ) • a.val v)).re
    rw [map_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
    rw [show r * _ = _ from div_mul_cancel₀ (‖B v‖ * ‖v‖ + 1) hv.ne']
    exact lt_add_one _
  have hn (n : ℕ) : 1 ≤ ‖b ^ (2 ^ n)‖ := by
    change 1 ≤ ‖((b ^ (2 ^ n) : A) : E →L[ℂ] E)‖
    rw [Subalgebra.coe_pow]
    exact norm_pow_of_large_pair B hsym hpos b.val
      (SymmetricFor.real_smul B hsym ha r) v hlarge n
  obtain ⟨ξ, hξ⟩ := exists_character_of_norm_pow b hn
  refine ⟨ξ, fun he ↦ hξ ?_⟩
  change ξ ((r : ℂ) • a) = 0
  rw [map_smul, he, smul_zero]

include hsym hpos hcomm in
/-- If an operator and its adjoint lie in the algebra, one positive squared
length of an image suffices for detection. -/
theorem exists_character_of_adjoint (a b : A)
    (hab : ∀ x y, (B (a.val x) y).re = (B x (b.val y)).re)
    (v : E) (hv : 0 < (B (a.val v) (a.val v)).re) :
    ∃ ξ : characterSpace ℂ A, ξ a ≠ 0 := by
  have hba : SymmetricFor B (b * a).val := by
    intro x y
    change (B (b.val (a.val x)) y).re = (B x (b.val (a.val y))).re
    rw [hsym, ← hab, hsym, hab]
  have hpos' : 0 < (B v ((b * a).val v)).re := by
    change 0 < (B v (b.val (a.val v))).re
    rw [← hab]
    exact hv
  obtain ⟨ξ, hξ⟩ := exists_character_of_positive B hsym hpos A hcomm (b * a) hba v hpos'
  exact ⟨ξ, fun h ↦ hξ ((map_mul ξ b a).trans (h ▸ mul_zero (ξ b)))⟩

end ProCGroups.Duality.CompactCharacters
