/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.OneDimensionalKernel
public import Nyll.GaloisCohomology.Dimension.Extension.TopShift

/-!
# Nonvanishing in the sum of the top degrees

Starting at the top positive degree on K, successive coinduced shifts
preserve the required hypothesis on the top classes and lower the degree.
The last shift reduces the calculation to the quotient group.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime] (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G))
  (hq : HasPGroupOpenNormalBasis p (G ⧸ K)) {m : ℕ} (hm : pDimension (G ⧸ K) p = ↑(m + 1))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (he : ∀ a : A, p • a = 0)

include hK hq hm hA he

/-- Nonvanishing in a profinite extension with pro-p quotient of positive
finite dimension, for arbitrary discrete coefficients killed by p satisfying
the indicated conditions on their restriction. -/
theorem not_vanishing_of_top_kernel (i : ℕ)
    (hn : ∀ j : ℕ, ∀ x : continuousCohomology (i + j + 2) (res K.subtype A), x = 0)
    (ht : Nontrivial (continuousCohomology (i + 1) (res K.subtype A)))
    (hf : Finite (continuousCohomology (i + 1) (res K.subtype A)) ∨
      ∃ hc : K ≤ Subgroup.center G, CentralActionTrivial K hc A (i + 1)) :
    ¬ ∀ x : continuousCohomology (i + m + 2) A, x = 0 := by
  induction i generalizing A with
  | zero =>
    rw [Nat.zero_add]
    apply not_vanishing_of_first_kernel K hK hq hm A hA he _ ht hf
    intro j
    have hj := hn j
    rw [Nat.zero_add] at hj
    exact hj
  | succ i ih =>
    rw [Nat.succ_add]
    have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
    obtain ⟨ht', hf'⟩ := shift_top_conditions K hK A hA i ht hf
    intro hv
    apply ih (coinducedQuotient ℤ G A) (coinducedQuotient_action_continuous ℤ G A hA)
      (coinducedQuotient_nsmul_eq_zero A he) _ ht' hf'
      ((coinducedQuotient_vanishing_iff A hA (i + m + 1)).mp hv)
    intro j
    apply (res_coinducedQuotient_vanishing_iff K hK A hA (i + j + 1)).mp
    have hj := hn j
    rw [Nat.succ_add] at hj
    exact hj

end ContinuousCohomology
