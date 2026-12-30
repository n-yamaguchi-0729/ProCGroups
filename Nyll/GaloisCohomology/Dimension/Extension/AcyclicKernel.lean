/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.QuotientSequence

/-!
# Detecting vanishing on the quotient by an acyclic kernel

When all positive degrees vanish on K, they continue to vanish after
the coinduced dimension shift. Compare first cohomology by lifting
fixed vectors, then shift on both G and G/K.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable (K : Subgroup G) (hK : IsClosed (K : Set G))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- Dimension shifting for the original group in terms of continuous classes. -/
theorem coinducedQuotient_vanishing_iff (B : TopRep.{u} ℤ G) [DiscreteTopology B]
    (hB : Continuous (fun t : G × B ↦ B.ρ t.1 t.2)) (i : ℕ) :
    (∀ x : continuousCohomology (i + 2) B, x = 0) ↔
      ∀ y : continuousCohomology (i + 1) (coinducedQuotient ℤ G B), y = 0 :=
  vanishing_succ_iff_of_acyclic (coinducedCoefficientShortComplex G B)
    (coinducedContinuousModule_shortExact G B hB) (i + 1)
    (continuousCohomology_coinduced_eq_zero G B i)
    (continuousCohomology_coinduced_eq_zero G B (i + 1))

variable [K.Normal]

include hK hA

/-- Vanishing in degree one descends and ascends through K-invariants. -/
theorem vanishing_one_iff_quotientInvariants
    (h : ∀ x : continuousCohomology 1 (res K.subtype A), x = 0) :
    (∀ x : continuousCohomology 1 A, x = 0) ↔
      ∀ y : continuousCohomology 1 (quotientInvariants A K), y = 0 := by
  let S := coinducedCoefficientShortComplex G A
  exact (vanishing_one_iff_invariants_surjective S
    (coinducedContinuousModule_shortExact G A hA)
    (continuousCohomology_coinduced_eq_zero G A 0)).trans
    ((surjective_invariants_quotientInvariants_iff K S.g).symm.trans
      (vanishing_one_iff_invariants_surjective (quotientInvariantsSequence K S)
        (coinduced_quotientInvariants_shortExact K hK A hA h)
        (quotientInvariants_coinduced_eq_zero K hK A 0)).symm)

/-- Vanishing on G is equivalent to vanishing on G/K with K-invariant
coefficients whenever the original coefficients are acyclic on K. -/
theorem vanishing_iff_of_acyclic_kernel
    (h : ∀ i : ℕ, ∀ x : continuousCohomology (i + 1) (res K.subtype A), x = 0) (n : ℕ) :
    (∀ x : continuousCohomology (n + 1) A, x = 0) ↔
      ∀ y : continuousCohomology (n + 1) (quotientInvariants A K), y = 0 := by
  induction n generalizing A with
  | zero => exact vanishing_one_iff_quotientInvariants K hK A hA (h 0)
  | succ n ih =>
    have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
    have he := ih (coinducedQuotient ℤ G A) (coinducedQuotient_action_continuous ℤ G A hA)
      (fun i ↦ (res_coinducedQuotient_vanishing_iff K hK A hA i).mp (h (i + 1)))
    let S := quotientInvariantsSequence K (coinducedCoefficientShortComplex G A)
    exact (coinducedQuotient_vanishing_iff A hA n).trans (he.trans
      (vanishing_succ_iff_of_acyclic S
        (coinduced_quotientInvariants_shortExact K hK A hA (h 0)) (n + 1)
        (quotientInvariants_coinduced_eq_zero K hK A n)
        (quotientInvariants_coinduced_eq_zero K hK A (n + 1))).symm)

end ContinuousCohomology
