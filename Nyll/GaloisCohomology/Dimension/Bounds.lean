/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ENat.Lattice

/-!
# Cohomological dimension of a profinite group

We use the actual continuous cohomology of a discrete representation with
jointly continuous action. Ordinary dimension tests torsion coefficients,
whereas strict dimension tests arbitrary discrete coefficients.
Writing dimension as a supremum includes both zero and infinite dimension.
-/

@[expose] public section

noncomputable section
universe u

namespace ContinuousCohomology

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The cohomological p-dimension, measured on discrete torsion modules. -/
def pDimension (p : ℕ) : ℕ∞ :=
  ⨆ (i : ℕ) (_ : ¬ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → IsAddTorsion A →
    AddCommGroup.primaryComponent (continuousCohomology i A) p = ⊥), (i : ℕ∞)

/-- The strict cohomological p-dimension, allowing nontorsion coefficients. -/
def strictPDimension (p : ℕ) : ℕ∞ :=
  ⨆ (i : ℕ) (_ : ¬ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun t : G × A ↦ A.ρ t.1 t.2) →
    AddCommGroup.primaryComponent (continuousCohomology i A) p = ⊥), (i : ℕ∞)

/-- Cohomological dimension is the supremum over primes. -/
def dimension : ℕ∞ := ⨆ p : Nat.Primes, pDimension G p.val

/-- Strict cohomological dimension is the supremum of the strict dimensions. -/
def strictDimension : ℕ∞ := ⨆ p : Nat.Primes, strictPDimension G p.val

private theorem vanishing_iff (P : ℕ → Prop) (n : ℕ∞) :
    (⨆ (i : ℕ) (_ : ¬ P i), (i : ℕ∞)) ≤ n ↔ ∀ i : ℕ, n < i → P i := by
  simp only [iSup_le_iff]
  exact ⟨fun h i hi ↦ by_contra fun h' ↦ hi.not_ge (h i h'),
    fun h i hi ↦ le_of_not_gt fun h' ↦ hi (h i h')⟩

/-- Ribes–Zalesskii, Proposition 7.1.1 for torsion modules. -/
theorem pDimension_le_iff (p : ℕ) (n : ℕ∞) :
    pDimension G p ≤ n ↔ ∀ i : ℕ, n < i → ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → IsAddTorsion A →
      AddCommGroup.primaryComponent (continuousCohomology i A) p = ⊥ :=
  vanishing_iff _ n

/-- Ribes–Zalesskii, Proposition 7.1.1 for arbitrary discrete modules. -/
theorem strictPDimension_le_iff (p : ℕ) (n : ℕ∞) :
    strictPDimension G p ≤ n ↔ ∀ i : ℕ, n < i → ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun t : G × A ↦ A.ρ t.1 t.2) →
      AddCommGroup.primaryComponent (continuousCohomology i A) p = ⊥ :=
  vanishing_iff _ n

/-- Increasing the class of test modules can only increase dimension. -/
theorem pDimension_le_strictPDimension (p : ℕ) :
    pDimension G p ≤ strictPDimension G p :=
  (pDimension_le_iff G p _).mpr fun i hi A _ hA _ ↦
    (strictPDimension_le_iff G p _).mp le_rfl i hi A hA

/-- The comparison of the two dimensions after taking the supremum over primes. -/
theorem dimension_le_strictDimension : dimension G ≤ strictDimension G :=
  iSup_mono fun p ↦ pDimension_le_strictPDimension G p.val

end ContinuousCohomology
