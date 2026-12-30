/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Bounds

/-!
# Detecting primary torsion in cohomology

The primary component is zero exactly when multiplication by the prime
has zero kernel. This applies to the cohomology group itself even when
the coefficient module has unbounded exponent.
-/

@[expose] public section

namespace ContinuousCohomology

open AddCommGroup

variable {A : Type*} [AddCommGroup A] {p : ℕ}

/-- Testing multiplication by p suffices to detect all p-power torsion. -/
theorem primaryComponent_eq_bot_iff :
    primaryComponent A p = ⊥ ↔ ∀ x : A, p • x = 0 → x = 0 := by
  constructor
  · intro h x hx
    have : x ∈ primaryComponent A p := mem_primaryComponent.mpr ⟨1, by rwa [pow_one]⟩
    exact AddSubgroup.mem_bot.mp (h ▸ this)
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨n, hn⟩ := mem_primaryComponent.mp hx
    apply AddSubgroup.mem_bot.mpr
    clear hx
    induction n with
    | zero => rwa [pow_zero, one_smul] at hn
    | succ n ih =>
      rw [pow_succ', mul_smul] at hn
      exact ih (h _ hn)

/-- Annihilators prime to p may vary with the class. -/
theorem primaryComponent_eq_bot_of_annihilators (hp : p.Prime)
    (h : ∀ x : A, ∃ m : ℕ, ¬p ∣ m ∧ m • x = 0) :
    primaryComponent A p = ⊥ := by
  apply primaryComponent_eq_bot_iff.mpr
  intro x hx
  obtain ⟨m, hm, he⟩ := h x
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hx) with ho | ho
  · have he' : (1 : ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp ho.dvd
    rwa [one_smul] at he'
  · exact (hm (ho ▸ addOrderOf_dvd_of_nsmul_eq_zero he)).elim

/-- If p annihilates a module then it is p-primary. -/
theorem primaryComponent_eq_top_of_annihilator (h : ∀ x : A, p • x = 0) :
    primaryComponent A p = ⊤ :=
  (AddSubgroup.eq_top_iff' _).mpr fun x ↦ mem_primaryComponent.mpr ⟨1, by rw [pow_one, h]⟩

/-- A p-primary module is torsion, without a uniform bound on p-powers. -/
theorem isAddTorsion_of_primary (hp : 0 < p) (h : primaryComponent A p = ⊤) :
    IsAddTorsion A := by
  intro x
  obtain ⟨n, hn⟩ := mem_primaryComponent.mp ((AddSubgroup.eq_top_iff' _).mp h x)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ n, Nat.pow_pos hp, hn⟩

/-- The vanishing of the primary part of a p-primary group is actual vanishing. -/
theorem eq_zero_of_primary_vanishing (ht : primaryComponent A p = ⊤)
    (hb : primaryComponent A p = ⊥) (x : A) : x = 0 := by
  have hx := (AddSubgroup.eq_top_iff' _).mp ht x
  rw [hb] at hx
  exact AddSubgroup.mem_bot.mp hx

end ContinuousCohomology
