/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.LiftingStep
public import Nyll.ProCGroups.FreeProC.Subdirect.RefinementSeries
public import Nyll.ProCGroups.LocalWeight.ChiefSeries

/-!
# Refining a subdirect product along a chief series
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}
    [CompactSpace G] [CompactSpace H] [T2Space G]
    [IsTopologicalGroup H] {C : FiniteGroupClass.{u}} {K : LocalWeight.ClosedNormalSubgroupData H}
    {μ : Ordinal.{u}}

open LocalWeight Order

/-- Refine the right kernel along a prescribed chief series. A proper
lifting hypothesis is needed only at the strict successor steps. -/
theorem IsClosedSubdirect.refine_chiefSeries (hR : IsClosedSubdirect R)
    (hk : R.goursatSnd = K.toSubgroup) (F : TransfiniteChiefSeries C K μ)
    (hl : ∀ i < μ, IsChiefStep (F.series i).toSubgroup (F.series (succ i)).toSubgroup →
      HasProperLifts G (quotientStep (F.antitone (le_succ i)))) :
    ∃ S : RefinementSeries R, ∀ i ≤ μ, (S.stage i).goursatSnd = (F.series i).toSubgroup := by
  let P (i : Ordinal.{u}) (A B : Subgroup (G × H)) :=
    A.goursatSnd = (F.series i).toSubgroup →
      B.goursatSnd = (F.series (succ i)).toSubgroup
  have hs (i) (hi : i < μ) (A : Subgroup (G × H)) (ha : IsClosedSubdirect A) (_ : A ≤ R) :
      ∃ B, B ≤ A ∧ IsClosedSubdirect B ∧ P i A B := by
    by_cases he : A.goursatSnd = (F.series i).toSubgroup
    · rcases F.step_maximal i hi with heq | hstep
      · exact ⟨A, le_rfl, ha, fun _ ↦ he.trans heq.symm⟩
      · obtain ⟨B, hb, hd, hb'⟩ := ha.refine_snd he (F.antitone (le_succ i))
          (F.series (succ i)).isClosed (hl i hi hstep)
        exact ⟨B, hb, hd, fun _ ↦ hb'⟩
    · exact ⟨A, le_rfl, ha, fun h ↦ (he h).elim⟩
  obtain ⟨S, hp⟩ := hR.exists_refinement_series μ P hs
  refine ⟨S, fun j hj ↦ ?_⟩
  induction j using Ordinal.limitRecOn with
  | zero => rwa [S.start_eq, F.start_eq]
  | add_one j ih =>
    have hlt : j < μ := (lt_succ j).trans_le hj
    exact hp j hlt (ih hlt.le)
  | limit j hlim ih =>
    rw [S.limit_eq j hlim, goursatSnd_iInf, F.limit_eq j hlim]
    exact iInf_congr fun i ↦ ih i.val i.property (i.property.le.trans hj)

/-- If every strict chief transition in the kernel has proper lifts,
the original epimorphism has proper lifts. -/
theorem hasProperLifts_of_chiefSeries {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]
    (α : H →ₜ* B) (hα : Function.Surjective α) (hk : α.toMonoidHom.ker = K.toSubgroup)
    (F : TransfiniteChiefSeries C K μ)
    (hl : ∀ i < μ, IsChiefStep (F.series i).toSubgroup (F.series (succ i)).toSubgroup →
      HasProperLifts G (quotientStep (F.antitone (le_succ i)))) :
    HasProperLifts G α := by
  intro φ hφ
  have hR := isClosedSubdirect_pullback φ α hφ hα
  obtain ⟨S, hs⟩ := hR.refine_chiefSeries ((goursatSnd_pullback _ _).trans hk) F hl
  obtain ⟨ψ, hψ, hp⟩ := (S.subdirect μ).exists_graph ((hs μ le_rfl).trans F.bot_eq)
  refine ⟨ψ, hψ, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  have h : φ g = α (ψ g) := S.le μ ((hp g (ψ g)).mpr rfl)
  exact h.symm

end ProCGroups.FreeProC.Characterization
