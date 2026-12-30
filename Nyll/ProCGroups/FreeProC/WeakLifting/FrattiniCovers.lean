/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Admissible
public import Nyll.ProCGroups.FreeProC.Lifting.KernelSeries
public import Nyll.ProCGroups.FreeProC.WeakLifting.FrattiniSteps

/-!
# Lifting along arbitrary Frattini covers
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open ClassFieldTower.ProP

open Order

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {E : EpimorphismClass.{u}}

/-- For an admissible class the weak lifting test on finite abelian
minimal normal kernels gives proper lifting along every Frattini
cover in the class. There is no restriction on local weight. -/
theorem HasWeakLiftingProperty.proper_of_frattini (hE : E.Admissible)
    (h : HasWeakLiftingProperty G E.abelianChief)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {α : A →ₜ* B} (hα : Function.Surjective α) (he : E.Mem α)
    (hk : α.toMonoidHom.ker ≤ profiniteFrattini A) : HasProperLifts G α := by
  obtain ⟨K, μ, heq, _, ⟨S⟩⟩ := exists_kernelSeries α
  apply hasProperLifts_of_chiefSeries α hα heq S
  intro i hi hs
  have hki : (S.series i).toSubgroup ≤ α.toMonoidHom.ker := by
    have hle : (S.series i).toSubgroup ≤ (S.series 0).toSubgroup := S.antitone zero_le
    rwa [S.start_eq, ← heq] at hle
  have hc := (S.series i).isClosed
  have hc' := (S.series (succ i)).isClosed
  have : TotallyDisconnectedSpace (A ⧸ (S.series i).toSubgroup) :=
    totallyDisconnectedSpace_quotient_closedNormal _ hc
  have : TotallyDisconnectedSpace (A ⧸ (S.series (succ i)).toSubgroup) :=
    totallyDisconnectedSpace_quotient_closedNormal _ hc'
  exact h.proper_of_frattini_chief (quotientStep_surjective (S.antitone (le_succ i)))
    (hE.chief_quotientStep hα he hc hki hc' hs
      (FiniteGroupClass.allFinite.finite_of_mem (S.step_mem i hi)))
    (ker_quotientStep_le_frattini _ (hki.trans hk))

end ProCGroups.FreeProC.Characterization
