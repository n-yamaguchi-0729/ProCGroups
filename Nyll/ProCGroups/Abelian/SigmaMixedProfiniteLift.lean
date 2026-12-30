/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Topologies.FiniteQuotientLift
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # The relative lift of compatible finite mixed quotients -/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

variable (P : ProfiniteGrp.{u})

local notation "Pab" => TopologicalAbelianization P

private theorem finite_projections_separate
    (x y : P) (h : ∀ N : OpenNormalSubgroup P, N.quotientProj x = N.quotientProj y) :
    x = y := by
  apply ProfiniteGrp.toLimit_injective P
  apply Subtype.ext
  funext N
  exact h N

private theorem finite_abelianized_projections_separate
    (x y : Pab) (h : ∀ N : OpenNormalSubgroup P,
      TopologicalAbelianization.map N.quotientProj x =
        TopologicalAbelianization.map N.quotientProj y) :
    x = y := by
  have : TotallyDisconnectedSpace Pab :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator (P : Type u)) (Subgroup.isClosed_closedCommutator _)
  let C := ProfiniteGrp.of Pab
  apply finite_projections_separate C x y
  intro N
  let f := N.quotientProj.comp (TopologicalAbelianization.mkₜ (P : Type u))
  let K : OpenNormalSubgroup P := OpenNormalSubgroup.ker f
  let l := QuotientGroup.liftₜ K.toSubgroup f le_rfl
  let g := TopologicalAbelianization.lift l
  have hg : g.comp (TopologicalAbelianization.map K.quotientProj) = N.quotientProj := by
    apply TopologicalAbelianization.hom_ext
    intro t
    rfl
  exact (DFunLike.congr_fun hg x).symm.trans
    ((congrArg g (h K)).trans (DFunLike.congr_fun hg y))

/-- The unique lifts of the original finite coordinates through their
prescribed abelian stages assemble to a map of the original profinite groups. -/
theorem existsUnique_relativeProfiniteLift_of_finiteLifts
    {B T : Type u} [Group B] [TopologicalSpace B] [Group T] [TopologicalSpace T]
    (s : B →ₜ* T) (q : B →ₜ* P) (a : T →ₜ* Pab)
    (hLift : ∀ N : OpenNormalSubgroup P,
      ∃! r : T →ₜ* (P ⧸ N.toSubgroup), r.comp s = N.quotientProj.comp q ∧
        (TopologicalAbelianization.mkₜ _).comp r =
          (TopologicalAbelianization.map N.quotientProj).comp a) :
    ∃! r : T →ₜ* P, r.comp s = q ∧ (TopologicalAbelianization.mkₜ _).comp r = a := by
  let rN (N : OpenNormalSubgroup P) : T →ₜ* (P ⧸ N.toSubgroup) := (hLift N).exists.choose
  have hN (N : OpenNormalSubgroup P) :
      (rN N).comp s = N.quotientProj.comp q ∧
        (TopologicalAbelianization.mkₜ _).comp (rN N) =
          (TopologicalAbelianization.map N.quotientProj).comp a :=
    (hLift N).exists.choose_spec
  have huniq (N : OpenNormalSubgroup P) (f : T →ₜ* (P ⧸ N.toSubgroup))
      (hf : f.comp s = N.quotientProj.comp q ∧
        (TopologicalAbelianization.mkₜ _).comp f =
          (TopologicalAbelianization.map N.quotientProj).comp a) :
      f = rN N := (hLift N).unique hf (hN N)
  have hcompat {N M : OpenNormalSubgroup P} (hNM : N ≤ M) (t : T) :
      P.diagram.map hNM.hom (rN N t) = rN M t := by
    let c : (P ⧸ N.toSubgroup) →ₜ* (P ⧸ M.toSubgroup) :=
      QuotientGroup.mapContinuousMonoidHom (ContinuousMonoidHom.id P) hNM
    have hc : c.comp N.quotientProj = M.quotientProj := by
      apply ContinuousMonoidHom.ext
      intro z
      rfl
    have hstep : c.comp (rN N) = rN M := by
      apply huniq M
      constructor
      · apply ContinuousMonoidHom.ext
        intro b
        change c (rN N (s b)) = M.quotientProj (q b)
        rw [show rN N (s b) = N.quotientProj (q b) from DFunLike.congr_fun (hN N).1 b]
        exact DFunLike.congr_fun hc (q b)
      · apply ContinuousMonoidHom.ext
        intro z
        calc
          TopologicalAbelianization.mkₜ _ (c (rN N z)) =
              TopologicalAbelianization.map c (TopologicalAbelianization.mkₜ _ (rN N z)) := rfl
          _ = TopologicalAbelianization.map c
                (TopologicalAbelianization.map N.quotientProj (a z)) :=
            congrArg (TopologicalAbelianization.map c) (DFunLike.congr_fun (hN N).2 z)
          _ = TopologicalAbelianization.map M.quotientProj (a z) := by
            have he : (TopologicalAbelianization.map c).comp
                (TopologicalAbelianization.map N.quotientProj) =
                  TopologicalAbelianization.map M.quotientProj :=
              (TopologicalAbelianization.map_comp c N.quotientProj).symm.trans
                (congrArg TopologicalAbelianization.map hc)
            exact DFunLike.congr_fun he (a z)
    have hd (z : P ⧸ N.toSubgroup) : P.diagram.map hNM.hom z = c z := by
      obtain ⟨w, rfl⟩ := N.quotientProj_surjective z
      rfl
    rw [hd]
    exact DFunLike.congr_fun hstep t
  let coordinate (N : OpenNormalSubgroup P) : T →ₜ* (P.diagram.obj N : Type u) :=
    let e : (P ⧸ N.toSubgroup) →ₜ* (P.diagram.obj N : Type u) :=
      ⟨MonoidHom.id (P ⧸ N.toSubgroup), continuous_of_discreteTopology⟩
    e.comp (rN N)
  have hcoord {N M : OpenNormalSubgroup P} (hNM : N ≤ M) (t : T) :
      P.diagram.map hNM.hom (coordinate N t) = coordinate M t := hcompat hNM t
  let r := liftFiniteQuotients P coordinate (@hcoord)
  have hr (N : OpenNormalSubgroup P) : N.quotientProj.comp r = rN N := by
    apply ContinuousMonoidHom.ext
    intro t
    exact liftFiniteQuotients_projection P coordinate (@hcoord) N t
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro b
    apply finite_projections_separate P
    intro N
    change N.quotientProj (r (s b)) = _
    rw [show N.quotientProj (r (s b)) = rN N (s b) from DFunLike.congr_fun (hr N) (s b)]
    exact DFunLike.congr_fun (hN N).1 b
  · apply ContinuousMonoidHom.ext
    intro t
    apply finite_abelianized_projections_separate P
    intro N
    change TopologicalAbelianization.mkₜ _ (N.quotientProj (r t)) = _
    rw [show N.quotientProj (r t) = rN N t from DFunLike.congr_fun (hr N) t]
    exact DFunLike.congr_fun (hN N).2 t
  · intro r' hr'
    apply ContinuousMonoidHom.ext
    intro t
    apply finite_projections_separate P
    intro N
    have ht : N.quotientProj.comp r' = rN N := by
      apply huniq N
      constructor
      · apply ContinuousMonoidHom.ext
        intro b
        exact congrArg N.quotientProj (DFunLike.congr_fun hr'.1 b)
      · apply ContinuousMonoidHom.ext
        intro z
        change TopologicalAbelianization.map N.quotientProj
            (TopologicalAbelianization.mkₜ _ (r' z)) =
          TopologicalAbelianization.map N.quotientProj (a z)
        exact congrArg _ (DFunLike.congr_fun hr'.2 z)
    exact (DFunLike.congr_fun ht t).trans (DFunLike.congr_fun (hr N) t).symm

end ProCGroups.Abelian.MixedAbelianProSigma
