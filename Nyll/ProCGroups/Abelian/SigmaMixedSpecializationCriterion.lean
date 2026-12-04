/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.Abelian.SigmaMixedLiftFromFiniteStages
public import Nyll.ProCGroups.Abelian.SigmaMixedSurjectivity

/-! # Finite quotient descent under mixed specialization -/

@[expose] public section

noncomputable section

open ProCGroups.ProC
open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- The relative finite lift descends along its actual closed tame
restriction once the two stages compare. -/
theorem exists_finite_factor_relativeMixedLift
    {B T G Q : Type u}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Finite Q] [DiscreteTopology Q]
    [IsMulCommutative (Subgroup.closedCommutator Q)]
    (sigma : Set ℕ) (a : B →ₜ* T) (t : B →ₜ* G) (ht : Function.Surjective t)
    (r : T →ₜ* TopologicalAbelianization G)
    (hr : ∀ z, r (a z) = TopologicalAbelianization.mk G (t z))
    (u : T →ₜ* Quotient (G := G) sigma)
    (m : G →ₜ* Quotient (G := G) sigma)
    (hm : ∀ g, m g = QuotientGroup.mk' (kernel sigma G) g)
    (hu : u.comp a = m.comp t)
    (hAb : (TopologicalAbelianization.mkₜ _).comp u =
      (TopologicalAbelianization.map m).comp r)
    (f : T →ₜ* Q) (hf : Function.Surjective f)
    (v : TopologicalAbelianization G →ₜ* TopologicalAbelianization Q)
    (hv : v.comp r = (TopologicalAbelianization.mkₜ Q).comp f)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
    (hker : t.ker ≤ (f.comp a).ker)
    (hStage : ∀ (h : (v.comp r).comp a = (TopologicalAbelianization.mkₜ Q).comp (f.comp a)),
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap a (f.comp a) (v.comp r) h))) :
    ∃ g : Quotient (G := G) sigma →ₜ* Q, g.comp u = f := by
  let qₐ := TopologicalAbelianization.mkₜ Q
  have hrSurj : Function.Surjective (r.comp a) := by
    intro y
    obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G y
    obtain ⟨b, rfl⟩ := ht g
    exact ⟨b, hr b⟩
  have hvSurj : Function.Surjective v := by
    have hh : Function.Surjective (v.comp r) := by
      rw [hv]
      exact (TopologicalAbelianization.surjective_mk Q).comp hf
    exact Function.Surjective.of_comp hh
  have hcomp : (v.comp r).comp a = qₐ.comp (f.comp a) :=
    congrArg (fun c => c.comp a) hv
  have hAbSurj : Function.Surjective (qₐ.comp (f.comp a)) :=
    hcomp ▸ hvSurj.comp hrSurj
  have hStageSurj : Function.Surjective (AbelianProSigmaQuotient.map sigma
      (relativeFirstStageMap a (f.comp a) (qₐ.comp f) rfl)) := by
    have hchange (v' : T →ₜ* TopologicalAbelianization Q) (hEq : v' = qₐ.comp f)
        (h : v'.comp a = qₐ.comp (f.comp a))
        (hc : Function.Bijective (AbelianProSigmaQuotient.map sigma
          (relativeFirstStageMap a (f.comp a) v' h))) :
        Function.Surjective (AbelianProSigmaQuotient.map sigma
          (relativeFirstStageMap a (f.comp a) (qₐ.comp f) rfl)) := by
      subst v'
      exact hc.surjective
    exact hchange (v.comp r) hv hcomp (hStage hcomp)
  have hsurj : Function.Surjective (f.comp a) :=
    surjective_comp_of_abelian_and_firstStage sigma a f hf hQ hAbSurj hStageSurj
  obtain ⟨q, hq, _⟩ := existsUnique_continuous_factor_of_ker_le t ht (f.comp a) hker
  have hvq : TopologicalAbelianization.map q = v := by
    apply TopologicalAbelianization.hom_ext
    intro z
    obtain ⟨b, rfl⟩ := ht z
    change qₐ (q (t b)) = v (TopologicalAbelianization.mk G (t b))
    rw [show q (t b) = f (a b) from DFunLike.congr_fun hq b, ← hr b]
    exact (DFunLike.congr_fun hv (a b)).symm
  let g := finiteLift sigma q hQ
  have hgm : g.comp m = q := by
    apply ContinuousMonoidHom.ext
    intro z
    change g (m z) = q z
    rw [hm, finiteLift_apply_mk]
  have hrest : (g.comp u).comp a = f.comp a := by
    apply ContinuousMonoidHom.ext
    intro b
    change g (u (a b)) = f (a b)
    rw [show u (a b) = m (t b) from DFunLike.congr_fun hu b]
    exact (DFunLike.congr_fun hgm (t b)).trans (DFunLike.congr_fun hq b)
  have hab : qₐ.comp (g.comp u) = v.comp r := by
    change (TopologicalAbelianization.map g).comp
      ((TopologicalAbelianization.mkₜ _).comp u) = v.comp r
    rw [hAb]
    calc
      _ = ((TopologicalAbelianization.map g).comp (TopologicalAbelianization.map m)).comp r := rfl
      _ = (TopologicalAbelianization.map (g.comp m)).comp r := by
        rw [TopologicalAbelianization.map_comp]
      _ = v.comp r := by rw [hgm, hvq]
  obtain ⟨l, _, hl⟩ :=
    existsUnique_finiteMixedLift_of_firstStageComparison a (f.comp a) (v.comp r) hcomp
      sigma hsurj hQ (hStage hcomp)
  exact ⟨g, (hl _ ⟨hrest, hab⟩).trans (hl _ ⟨rfl, hv.symm⟩).symm⟩


/-- A finite quotient whose abelianization descends through specialization
has the indicated first quotient of the specified relative abelian lift. -/
theorem exists_finiteAbelianLift_of_specialization
    {S T G X Y Q : Type u}
    [Group S] [TopologicalSpace S]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (mη : S →ₜ* X) (mₛ : G →ₜ* Y) (α : S →ₜ* T) (sp : X →ₜ* Y)
    (hs : Function.Surjective sp) (u : T →ₜ* Y)
    (hspU : sp.comp mη = u.comp α)
    (r : T →ₜ* TopologicalAbelianization G)
    (hAb : (TopologicalAbelianization.mkₜ Y).comp u =
      (TopologicalAbelianization.map mₛ).comp r)
    (f : X →ₜ* Q)
    (hker : (TopologicalAbelianization.map sp).ker ≤
      (TopologicalAbelianization.map f).ker) :
    ∃ v : TopologicalAbelianization G →ₜ* TopologicalAbelianization Q,
      (v.comp r).comp α = (TopologicalAbelianization.mkₜ Q).comp (f.comp mη) := by
  obtain ⟨v, hv, _⟩ := existsUnique_continuous_factor_of_ker_le
    (TopologicalAbelianization.map sp)
    (TopologicalAbelianization.surjective_map_of_surjective sp hs)
    (TopologicalAbelianization.map f) hker
  refine ⟨v.comp (TopologicalAbelianization.map mₛ), ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  have h₁ := DFunLike.congr_fun hAb (α x)
  have h₂ := DFunLike.congr_fun hspU x
  have h₃ := DFunLike.congr_fun hv (TopologicalAbelianization.mk X (mη x))
  change v (TopologicalAbelianization.map mₛ (r (α x))) =
    TopologicalAbelianization.mk Q (f (mη x))
  change TopologicalAbelianization.mk Y (u (α x)) =
    TopologicalAbelianization.map mₛ (r (α x)) at h₁
  change sp (mη x) = u (α x) at h₂
  rw [← h₁, ← h₂]
  exact h₃

/-- Finite quotients of the generic mixed group descend exactly when
their full abelianizations descend. -/
def FiniteSpecializationFactorCriterion
    {X Y : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] (sp : X →ₜ* Y) : Prop :=
  ∀ (Q : Type u) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Finite Q] [DiscreteTopology Q] (f : X →ₜ* Q), Function.Surjective f →
    ((∃ g : Y →ₜ* Q, g.comp sp = f) ↔
      (TopologicalAbelianization.map sp).ker ≤ (TopologicalAbelianization.map f).ker)

/-- A finite quotient descends when its abelianization descends and the
actual first-stage comparisons and tame restriction are available. -/
theorem exists_finite_factor_mixedSpecialization
    {B S T G Q : Type u}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Finite Q] [DiscreteTopology Q]
    (sigma : Set ℕ)
    (a : B →ₜ* T) (t : B →ₜ* G) (ht : Function.Surjective t) (α : S →ₜ* T)
    (r : T →ₜ* TopologicalAbelianization G)
    (hr : ∀ z, r (a z) = TopologicalAbelianization.mk G (t z))
    (u : T →ₜ* Quotient (G := G) sigma)
    (sp : Quotient (G := S) sigma →ₜ* Quotient (G := G) sigma)
    (hsp : Function.Surjective sp)
    (ψ : Quotient (G := S) sigma →ₜ* Q) (hψ : Function.Surjective ψ)
    (hker : (TopologicalAbelianization.map sp).ker ≤ (TopologicalAbelianization.map ψ).ker)
    (hWild : ∀ z : B →ₜ* Q,
      FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q) →
      t.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom → t.ker ≤ z.ker) :
    let mη : S →ₜ* Quotient (G := S) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma S), QuotientGroup.continuous_mk⟩
    let mₛ : G →ₜ* Quotient (G := G) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    sp.comp mη = u.comp α →
    u.comp a = mₛ.comp t →
    (TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map mₛ).comp r →
    (∀ (v : TopologicalAbelianization G →ₜ* TopologicalAbelianization Q),
      Function.Surjective v → ∀ (f : S →ₜ* Q)
      (h : (v.comp r).comp α = (TopologicalAbelianization.mkₜ Q).comp f),
      Function.Surjective ((v.comp r).comp α) →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap α f (v.comp r) h))) →
    (∀ (v : TopologicalAbelianization G →ₜ* TopologicalAbelianization Q),
      Function.Surjective v → ∀ (f : B →ₜ* Q)
      (h : (v.comp r).comp a = (TopologicalAbelianization.mkₜ Q).comp f),
      Function.Surjective ((v.comp r).comp a) →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap a f (v.comp r) h))) →
    ∃ g : Quotient (G := G) sigma →ₜ* Q, g.comp sp = ψ := by
  intro mη mₛ hη hu hAb hg hc
  let f := ψ.comp mη
  let ab := TopologicalAbelianization.mkₜ Q
  have hf : Function.Surjective f :=
    hψ.comp (QuotientGroup.mk'_surjective (kernel sigma S))
  have hfker : kernel sigma S ≤ f.ker := by
    intro z hz
    change ψ (mη z) = 1
    rw [show mη z = 1 from (QuotientGroup.eq_one_iff _).mpr hz, map_one]
  obtain ⟨hComm, hSigma⟩ := finite_derived_structure_of_kernel_le sigma f hf hfker
  let : IsMulCommutative (Subgroup.closedCommutator Q) := hComm
  obtain ⟨v, hv⟩ := exists_finiteAbelianLift_of_specialization mη mₛ α sp hsp u hη r hAb ψ hker
  have hvη : Function.Surjective ((v.comp r).comp α) := by
    rw [hv]
    exact (TopologicalAbelianization.surjective_mk Q).comp hf
  have hv' : Function.Surjective v := Function.Surjective.of_comp hvη
  obtain ⟨l, ⟨hl, hlab⟩, _⟩ :=
    existsUnique_finiteMixedLift_of_firstStageComparison α f (v.comp r) hv
      sigma hf hSigma (hg v hv' f hv hvη)
  have hl' : Function.Surjective l := by
    have hL : Function.Surjective (l.comp α) := by
      rw [hl]
      exact hf
    exact Function.Surjective.of_comp hL
  have hw : t.ker ≤ (Subgroup.closedCommutator Q).comap (l.comp a).toMonoidHom := by
    intro b hb
    apply TopologicalAbelianization.mk_eq_one_iff.mp
    change ab (l (a b)) = 1
    have h := DFunLike.congr_fun hlab (a b)
    change ab (l (a b)) = v (r (a b)) at h
    rw [h, hr b, show t b = 1 from hb, map_one, map_one]
  have hkill : t.ker ≤ (l.comp a).ker := hWild (l.comp a) hSigma hw
  have hrc : Function.Surjective (r.comp a) := by
    intro d
    obtain ⟨g, hg'⟩ := TopologicalAbelianization.surjective_mk G d
    obtain ⟨b, hb⟩ := ht g
    exact ⟨b, (hr b).trans ((congrArg (TopologicalAbelianization.mk G) hb).trans hg')⟩
  have hvc : Function.Surjective ((v.comp r).comp a) := hv'.comp hrc
  obtain ⟨j, hj⟩ := exists_finite_factor_relativeMixedLift sigma a t ht r hr u mₛ
    (fun _ => rfl) hu hAb l hl' v hlab.symm hSigma hkill
    (fun h => hc v hv' (l.comp a) h hvc)
  refine ⟨j, ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma S) x
  change j (sp (mη z)) = ψ (mη z)
  rw [show sp (mη z) = u (α z) from DFunLike.congr_fun hη z]
  exact (DFunLike.congr_fun hj (α z)).trans (DFunLike.congr_fun hl z)

end ProCGroups.Abelian.MixedAbelianProSigma
