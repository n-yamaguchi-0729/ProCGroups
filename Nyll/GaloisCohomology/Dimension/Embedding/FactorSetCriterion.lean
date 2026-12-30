/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.SplittingObstruction
public import Nyll.GaloisCohomology.Dimension.FiniteCriterion

/-!
# A factor set test for cohomological p-dimension at most one

Finite discrete p-killed coefficients suffice. Their actions may be
nontrivial, and it suffices to test normalized factor sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : TopRep.{u} ℤ G}

variable {p : ℕ}

/-- Every second continuous cohomology class has a continuous factor
set representative. -/
theorem exists_factorSet_of_class [LocallyCompactSpace G]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (x : continuousCohomology 2 A) :
    ∃ c : FactorSet A, c.cohomologyClass hA = x := by
  obtain ⟨z, rfl⟩ := π_surjective A 2 x
  exact ⟨FactorSet.ofCocycle z, congrArg (π A 2) (FactorSet.toCocycle_ofCocycle z hA)⟩

/-- The second continuous cohomology group vanishes if and only if all
normalized continuous factor sets split. -/
theorem continuousH2_vanishes_iff_factorSet_splits [LocallyCompactSpace G]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    (∀ x : continuousCohomology 2 A, x = 0) ↔
      ∀ c : FactorSet A, c.Normalized → c.Splits := by
  refine ⟨fun hz c _ ↦ c.splits_of_class_eq_zero hA (hz _), ?_⟩
  intro hs x
  obtain ⟨c, rfl⟩ := exists_factorSet_of_class hA x
  exact c.class_eq_zero_of_splits hA
    (c.splits_of_normalize hA (hs (c.normalize hA) (c.normalized_normalize hA)))

variable [CompactSpace G]

/-- Under the dimension bound every factor set of a finite discrete
module killed by p splits, whether or not normalized. -/
theorem factorSet_splits_of_pDimension_le_one (hp : p.Prime) (hd : pDimension G p ≤ 1)
    [Finite A] [DiscreteTopology A] (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
    (he : ∀ x : A, p • x = 0) (c : FactorSet A) : c.Splits := by
  have h := (pDimension_le_iff_finite hp 1).mp (by simpa only [Nat.cast_one] using hd)
  exact c.splits_of_class_eq_zero hA (h A hA he _)

/-- Criterion for cohomological p-dimension at most one in terms of the
splitting equation for finite elementary abelian coefficients. -/
theorem pDimension_le_one_iff_factorSet_splits (hp : p.Prime) :
    pDimension G p ≤ 1 ↔
      ∀ (B : TopRep.{u} ℤ G) [Finite B] [DiscreteTopology B],
        Continuous (fun t : G × B ↦ B.ρ t.1 t.2) → (∀ b : B, p • b = 0) →
        ∀ c : FactorSet B, c.Normalized → c.Splits := by
  have h := pDimension_le_iff_finite (G := G) hp 1
  rw [Nat.cast_one] at h
  rw [h]
  exact ⟨fun h B _ _ hb hk ↦ (continuousH2_vanishes_iff_factorSet_splits hb).mp (h B hb hk),
    fun h B _ _ hb hk ↦ (continuousH2_vanishes_iff_factorSet_splits hb).mpr (h B hb hk)⟩

end ContinuousCohomology
