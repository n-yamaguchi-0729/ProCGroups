/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedFiniteLift
public import Nyll.ProCGroups.Topologies.FiniteQuotientLift

/-! # Surjectivity on the finite mixed quotients -/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups.ProC
open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- Surjectivity on the abelian first quotient and on the pro-Sigma
abelianization of its actual first-stage kernel gives the finite surjection. -/
theorem surjective_comp_of_abelian_and_firstStage
    {S T Q : Type u}
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Finite Q] [DiscreteTopology Q]
    [IsMulCommutative (Subgroup.closedCommutator Q)]
    (sigma : Set ℕ) (s : S →ₜ* T) (q : T →ₜ* Q) (hq : Function.Surjective q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
    (hAb : Function.Surjective ((TopologicalAbelianization.mkₜ Q).comp (q.comp s)))
    (hS : Function.Surjective (AbelianProSigmaQuotient.map sigma
      (relativeFirstStageMap s (q.comp s) ((TopologicalAbelianization.mkₜ Q).comp q) rfl))) :
    Function.Surjective (q.comp s) := by
  let a := (TopologicalAbelianization.mkₜ Q).comp q
  let D := a.ker
  let S₀ := finiteFirstStage (q.comp s)
  let Q₀ := Subgroup.closedCommutator Q
  let v := relativeFirstStageMap s (q.comp s) a rfl
  let d : D →ₜ* Q₀ :=
    { toFun z := ⟨q (z : T), TopologicalAbelianization.mk_eq_one_iff.mp z.property⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' z w := Subtype.ext (map_mul q (z : T) (w : T))
      continuous_toFun := (q.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hd : Function.Surjective d := by
    intro z
    obtain ⟨t, ht⟩ := hq (z : Q)
    have h : a t = 1 :=
      (congrArg (TopologicalAbelianization.mkₜ Q) ht).trans
        (TopologicalAbelianization.mk_eq_one_iff.mpr z.property)
    exact ⟨⟨t, h⟩, Subtype.ext ht⟩
  have : CompactSpace D :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  let hQ₀ := HasOpenNormalBasisInClass.of_finite_discrete
    (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ
  let d₀ := AbelianProSigmaQuotient.lift sigma d hQ₀
  have hd' : Function.Surjective (d.comp v) := by
    intro z
    obtain ⟨t, rfl⟩ := hd z
    obtain ⟨x, hx⟩ := hS (AbelianProSigmaQuotient.mk sigma D t)
    obtain ⟨w, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma S₀ x
    exact ⟨w, congrArg d₀ hx⟩
  intro z
  let zAb := TopologicalAbelianization.mkₜ Q z
  obtain ⟨y, hy⟩ := hAb zAb
  have hz : z * (q (s y))⁻¹ ∈ Q₀ := by
    apply TopologicalAbelianization.mk_eq_one_iff.mp
    change TopologicalAbelianization.mkₜ Q (z * (q (s y))⁻¹) = 1
    rw [map_mul, map_inv,
      show TopologicalAbelianization.mkₜ Q (q (s y)) = zAb from hy, mul_inv_cancel]
  obtain ⟨w, hw⟩ := hd' ⟨z * (q (s y))⁻¹, hz⟩
  have hw' : q (s (w : S)) = z * (q (s y))⁻¹ := congrArg Subtype.val hw
  refine ⟨(w : S) * y, ?_⟩
  change q (s ((w : S) * y)) = z
  rw [map_mul, map_mul, hw', inv_mul_cancel_right]

/-- A continuous homomorphism from a compact group maps onto a profinite
group whenever it maps onto each of its original finite quotients. -/
theorem surjective_of_surjective_openNormalQuotients
    {S : Type u} [Group S] [TopologicalSpace S] [CompactSpace S]
    (P : ProfiniteGrp.{u}) (f : S →ₜ* P)
    (h : ∀ N : OpenNormalSubgroup P, Function.Surjective (N.quotientProj.comp f)) :
    Function.Surjective f := by
  let coordinate (N : OpenNormalSubgroup P) : S →ₜ* (P.diagram.obj N : Type u) :=
    let e : (P ⧸ N.toSubgroup) →ₜ* (P.diagram.obj N : Type u) :=
      ⟨MonoidHom.id (P ⧸ N.toSubgroup), continuous_of_discreteTopology⟩
    e.comp (N.quotientProj.comp f)
  have hcoord {N M : OpenNormalSubgroup P} (hNM : N ≤ M) (x : S) :
      P.diagram.map hNM.hom (coordinate N x) = coordinate M x := rfl
  let f' := liftFiniteQuotients P coordinate (@hcoord)
  have hEq : f' = f := by
    apply ContinuousMonoidHom.ext
    intro x
    apply ProfiniteGrp.toLimit_injective P
    apply Subtype.ext
    funext N
    exact liftFiniteQuotients_projection P coordinate (@hcoord) N x
  have hd : DenseRange f' := liftFiniteQuotients_denseRange P coordinate (@hcoord) h
  rw [hEq] at hd
  exact Set.range_eq_univ.mp
    ((isCompact_range f.continuous_toFun).isClosed.closure_eq ▸ hd.closure_range)

/-- The first-stage comparisons over the full abelian lift give
surjectivity on the original profinite mixed quotient. -/
theorem surjective_mixed_comp_of_finiteStages
    {S T G : Type u}
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (sigma : Set ℕ) (s : S →ₜ* T) (r : T →ₜ* TopologicalAbelianization G)
    (u : T →ₜ* Quotient (G := G) sigma) (hu : Function.Surjective u)
    (hr : Function.Surjective (r.comp s)) :
    let m : G →ₜ* Quotient (G := G) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    ((TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map m).comp r) →
    (∀ {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q]
      (v : TopologicalAbelianization G →ₜ* TopologicalAbelianization Q),
      Function.Surjective v → ∀ (q : S →ₜ* Q)
      (h : (v.comp r).comp s = (TopologicalAbelianization.mkₜ Q).comp q),
      Function.Surjective ((v.comp r).comp s) →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap s q (v.comp r) h))) →
    Function.Surjective (u.comp s) := by
  intro m hAb hC
  let Δ := Quotient (G := G) sigma
  let : TotallyDisconnectedSpace Δ :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  let P := ProfiniteGrp.of Δ
  have hm : Function.Surjective m := QuotientGroup.mk'_surjective (kernel sigma G)
  apply surjective_of_surjective_openNormalQuotients P (u.comp s)
  intro N
  let Q := P ⧸ N.toSubgroup
  let v := N.quotientProj.comp m
  let w := N.quotientProj.comp u
  have hv : Function.Surjective v := N.quotientProj_surjective.comp hm
  have hw : Function.Surjective w := N.quotientProj_surjective.comp hu
  have hker : kernel sigma G ≤ v.ker := by
    intro z hz
    change N.quotientProj (m z) = 1
    rw [show m z = 1 from (QuotientGroup.eq_one_iff _).mpr hz, map_one]
  obtain ⟨hComm, hQ⟩ := finite_derived_structure_of_kernel_le sigma v hv hker
  let : IsMulCommutative (Subgroup.closedCommutator Q) := hComm
  let vₐ := TopologicalAbelianization.map v
  have hvₐ : Function.Surjective vₐ := TopologicalAbelianization.surjective_map_of_surjective v hv
  have ha : vₐ.comp r = (TopologicalAbelianization.mkₜ Q).comp w := by
    change (TopologicalAbelianization.map (N.quotientProj.comp m)).comp r = _
    rw [TopologicalAbelianization.map_comp]
    change (TopologicalAbelianization.map N.quotientProj).comp
      ((TopologicalAbelianization.map m).comp r) = _
    rw [← hAb]
    rfl
  have hAbSurj : Function.Surjective ((vₐ.comp r).comp s) := hvₐ.comp hr
  have hcomm : (vₐ.comp r).comp s = (TopologicalAbelianization.mkₜ Q).comp (w.comp s) :=
    congrArg (fun z => z.comp s) ha
  have htransfer (a : T →ₜ* TopologicalAbelianization Q)
      (hEq : a = (TopologicalAbelianization.mkₜ Q).comp w)
      (h : a.comp s = (TopologicalAbelianization.mkₜ Q).comp (w.comp s))
      (hs : Function.Surjective (a.comp s))
      (hc : Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap s (w.comp s) a h))) : Function.Surjective (w.comp s) := by
    subst a
    exact surjective_comp_of_abelian_and_firstStage sigma s w hw hQ hs hc.surjective
  exact htransfer (vₐ.comp r) ha hcomm hAbSurj (hC vₐ hvₐ (w.comp s) hcomm hAbSurj)

end ProCGroups.Abelian.MixedAbelianProSigma
