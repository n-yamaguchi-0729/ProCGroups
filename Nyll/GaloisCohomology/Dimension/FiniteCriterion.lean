/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimeToAnnihilators
public import Nyll.GaloisCohomology.Topology.ContinuousCoinducedDimensionShift

/-!
# A finite test for cohomological p-dimension

It suffices to test degree n+1 on finite modules annihilated by p. First
pass to arbitrary p-killed modules in the same degree, then shift dimension.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G] {p n : ℕ}

/-- Vanishing in one positive degree for a fixed exponent propagates upward. -/
theorem VanishesOnExponent.of_lt (h : VanishesOnExponent G p (n + 1))
    {i : ℕ} (hi : n < i) : VanishesOnExponent G p i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.succ_add]
  intro A _ hA he
  apply cohomology_eq_zero_of_continuousModuleComplex_isZero G
  apply continuousModule_isZero_of_fixed_positive_degree G A n (p : ℤ) _ hA _ k
  · intro B _ hB h'
    apply continuousModuleComplex_isZero_of_cohomology_eq_zero G
    exact h B hB (fun b ↦ by simpa only [natCast_zsmul] using h' b)
  · intro a
    rw [natCast_zsmul, he]

/-- A single degree of p-killed coefficients detects p-dimension. -/
theorem pDimension_le_iff_succ (hp : p.Prime) (n : ℕ) :
    pDimension G p ≤ n ↔ VanishesOnExponent G p (n + 1) := by
  rw [pDimension_le_iff_vanishesOnExponent hp]
  simp only [Nat.cast_lt]
  exact ⟨fun h ↦ h _ n.lt_succ_self, fun h _ hi ↦ h.of_lt hi⟩

/-- Finite modules of exponent dividing p in degree n+1 suffice to test p-dimension. -/
theorem pDimension_le_iff_finite (hp : p.Prime) (n : ℕ) :
    pDimension G p ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A],
      Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → (∀ a : A, p • a = 0) →
      ∀ x : continuousCohomology (n + 1) A, x = 0 := by
  rw [pDimension_le_iff_succ hp]
  refine ⟨fun h A _ _ ↦ h A, ?_⟩
  intro h A _ hA he
  apply cohomology_eq_zero_of_continuousModuleComplex_isZero G
  apply continuousModule_isZero_of_finite_coefficients G A hA (p : ℤ)
    (Int.natCast_ne_zero.mpr hp.ne_zero) _ n
  · intro B _ _ hB heB
    apply continuousModuleComplex_isZero_of_cohomology_eq_zero G
    exact h B hB (fun b ↦ by simpa only [natCast_zsmul] using heB b)
  · intro a
    rw [natCast_zsmul, he]

end ContinuousCohomology
