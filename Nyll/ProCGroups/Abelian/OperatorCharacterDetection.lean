/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Tactic.Linarith

/-!
# Detecting an operator by a Banach algebra character

For the compact group character argument we use a positive pairing on a Banach
space which need not give the Banach space norm. A self-adjoint operator with
a positive quadratic value has nonzero spectrum. The proof iterates squaring
and uses Gelfand's formula. This will be applied to convolution on continuous
functions with their uniform norm and their integral pairing.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

open WeakDual Filter

/-- Successive squares which do not shrink in norm force a nonzero character value. -/
theorem exists_character_of_norm_pow {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) (h : ∀ n : ℕ, 1 ≤ ‖a ^ (2 ^ n)‖) :
    ∃ ξ : characterSpace ℂ A, ξ a ≠ 0 := by
  have hrad : 1 ≤ spectralRadius ℂ a := by
    apply ge_of_tendsto ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) from Nat.one_lt_two)))
    refine Eventually.of_forall fun n ↦ ?_
    exact ENNReal.one_le_ofReal.mpr
      (Real.one_le_rpow (h n) (one_div_nonneg.mpr (Nat.cast_nonneg _)))
  by_contra hn
  have hz : spectralRadius ℂ a ≤ 0 := by
    rw [spectralRadius_eq_of_unital]
    refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
    obtain ⟨ξ, rfl⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
    have he : ξ a = 0 := by
      by_contra hne
      exact hn ⟨ξ, hne⟩
    rw [he, eNorm_zero]
  exact not_le.mpr zero_lt_one (hrad.trans hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (B : E → E →L[ℂ] ℂ) (hsym : ∀ x y, (B x y).re = (B y x).re)
  (hpos : ∀ x, 0 ≤ (B x x).re)

/-- Symmetry of an operator with respect to the real part of the pairing. -/
def SymmetricFor (T : E →L[ℂ] E) : Prop := ∀ x y, (B (T x) y).re = (B x (T y)).re

/-- Squaring preserves symmetry for the pairing. -/
theorem SymmetricFor.sq {T : E →L[ℂ] E} (h : SymmetricFor B T) :
    SymmetricFor B (T ^ 2) := by
  rw [pow_two]
  exact fun x y ↦ (h (T x) y).trans (h x (T y))

include hsym hpos in
/-- Positivity on the difference of two vectors bounds the mixed pairing. -/
theorem pair_sum_le (x y : E) : 2 * (B x y).re ≤ (B x x).re + (B y y).re := by
  have h := hpos (x - y)
  rw [map_sub, Complex.sub_re, hsym (x - y) x, hsym (x - y) y,
    map_sub, map_sub, Complex.sub_re, Complex.sub_re, hsym y x] at h
  linarith only [h]

include hsym hpos in
/-- If a symmetric operator has a large positive value at a vector, the same
holds for every successive square. -/
theorem norm_pow_of_large_pair (T : E →L[ℂ] E) (hT : SymmetricFor B T) (v : E)
    (hv : ‖B v‖ * ‖v‖ < (B v (T v)).re) (n : ℕ) : 1 ≤ ‖T ^ (2 ^ n)‖ := by
  have h (k : ℕ) : SymmetricFor B (T ^ (2 ^ k)) ∧
      ‖B v‖ * ‖v‖ < (B v ((T ^ (2 ^ k)) v)).re := by
    induction k with
    | zero =>
      rw [pow_zero, pow_one]
      exact ⟨hT, hv⟩
    | succ k ih =>
      rw [pow_succ, pow_mul]
      refine ⟨SymmetricFor.sq B ih.1, ?_⟩
      let D := T ^ (2 ^ k)
      have h1 : (B v v).re ≤ ‖B v‖ * ‖v‖ :=
        (Complex.re_le_norm _).trans ((B v).le_opNorm v)
      have h2 := pair_sum_le B hsym hpos v (D v)
      have h3 : (B (D v) (D v)).re = (B v ((D ^ 2) v)).re := by
        rw [pow_two]
        exact ih.1 v (D v)
      have h4 : ‖B v‖ * ‖v‖ < (B v (D v)).re := ih.2
      change ‖B v‖ * ‖v‖ < (B v ((D ^ 2) v)).re
      linarith only [h1, h2, h3, h4]
  by_contra! hlt
  let D := T ^ (2 ^ n)
  have hd : ‖D v‖ ≤ ‖v‖ := (D.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) hlt.le)
  exact (not_le.mpr (h n).2) ((Complex.re_le_norm _).trans
    (((B v).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))

end ProCGroups.Duality.CompactCharacters
