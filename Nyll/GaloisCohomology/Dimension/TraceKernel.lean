/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.KernelSequence
public import Nyll.GaloisCohomology.Dimension.TraceSurjectivity
public import Nyll.GaloisCohomology.Dimension.OpenOvergroup
public import Nyll.GaloisCohomology.Dimension.ClosedSubgroup

/-!
# The kernel of the trace and cohomology in the top degree

The trace is surjective on coefficients. Vanishing one degree higher
on its kernel allows a p-torsion class to be lifted through the trace.
Shapiro's lemma then detects it on the open subgroup.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G] (H : Subgroup G) [H.FiniteIndex]
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]

omit [H.FiniteIndex] in
/-- Coinducing the restriction of a discrete module gives a discrete module. -/
theorem coinducedRestriction_discrete : DiscreteTopology (coinducedRestriction H A) := by
  have : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
  exact subgroupCoinduced_discrete H (res H.subtype A)

omit [DiscreteTopology A] in
/-- Joint continuity for the kernel of the coefficient trace. -/
theorem traceKernel_continuous :
    Continuous (fun t : G × coefficientKernel (coinductionTrace H A) ↦
      (coefficientKernel (coinductionTrace H A)).ρ t.1 t.2) :=
  invariantSubmoduleTopRep_action_continuous ℤ G _ _
    (coefficientMapKer_invariant (coinductionTrace H A))
    (subgroupCoinduced_action_continuous H (res H.subtype A))

/-- The kernel of the trace on torsion coefficients is torsion. -/
theorem traceKernel_isAddTorsion (ht : IsAddTorsion A) :
    IsAddTorsion (coefficientKernel (coinductionTrace H A)) := by
  have : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
  intro x
  obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (subgroupCoinduced_isAddTorsion H (res H.subtype A) ht x.val)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext hx⟩

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- Vanishing on the restricted representation and on the next cohomology
of the trace kernel suffices for ambient primary vanishing. -/
theorem primaryComponent_eq_bot_of_traceKernel {p : ℕ} (hp : p.Prime)
    (hH : IsOpen (H : Set G)) (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
    (n : ℕ)
    (hr : primaryComponent (continuousCohomology.{0, u, u} (n + 1) (res H.subtype A)) p = ⊥)
    (hk : primaryComponent (continuousCohomology.{0, u, u} (n + 2)
      (coefficientKernel (coinductionTrace H A))) p = ⊥) :
    primaryComponent (continuousCohomology.{0, u, u} (n + 1) A) p = ⊥ := by
  have := coinducedRestriction_discrete H A
  have hb := subgroupCoinduced_action_continuous H (res H.subtype A)
  let f := coinductionTrace H A
  have hf := coinductionTrace_surjective H hH A hA
  let e := closedShapiroEquiv H (H.isClosed_of_isOpen hH) (res H.subtype A) (n + 1)
  exact primaryComponent_eq_bot_of_shortExact hp (coefficientKernelSequence f)
    (coefficientKernelSequence_shortExact f hf hb) (n + 1)
    (isAddTorsion_succ (coinducedRestriction H A) hb n)
    (primaryComponent_eq_bot_of_equiv e.symm hr) hk

end ContinuousCohomology
