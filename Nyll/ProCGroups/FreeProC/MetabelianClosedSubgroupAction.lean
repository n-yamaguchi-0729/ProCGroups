/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.MetabelianMatrixAction
public import Nyll.ProCGroups.Completion.PadicPowerRange

/-! # Closed abelian subgroups fixed by centralizers of open subgroups -/

public section

noncomputable section

open ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.ContinuousAut ProCGroups.Completion

namespace ProCGroups

/-- Fixing every closed subgroup is preserved by continuous conjugation. -/
theorem map_closedSubgroup_eq_of_conj
    {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (K : A ≃ₜ* B) (f : A ≃ₜ* A)
    (hf : ∀ S : Subgroup A, IsClosed (S : Set A) → S.map f.toMonoidHom = S)
    (S : Subgroup B) (hS : IsClosed (S : Set B)) :
    S.map (K.symm.trans (f.trans K)).toMonoidHom = S := by
  let R := S.comap K.toMonoidHom
  have hR : IsClosed (R : Set A) := hS.preimage K.continuous
  have h := hf R hR
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hm : K.symm x ∈ R := by
      change K (K.symm x) ∈ S
      rwa [K.apply_symm_apply]
    have hfm : f (K.symm x) ∈ R.map f.toMonoidHom := ⟨_, hm, rfl⟩
    rw [h] at hfm
    exact hfm
  · intro y hy
    have hm : K.symm y ∈ R := by
      change K (K.symm y) ∈ S
      rwa [K.apply_symm_apply]
    rw [← h] at hm
    obtain ⟨x, hx, heq⟩ := hm
    refine ⟨K x, hx, ?_⟩
    change K (f (K.symm (K x))) = y
    rw [K.symm_apply_apply]
    exact K.toMulEquiv.eq_symm_apply.mp heq

/-- A comparison of the underlying groups transports the fact that the
induced action on abelianization fixes all closed subgroups. -/
theorem abelianization_congr_preserves_closedSubgroups_of_conj
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (K : G ≃ₜ* H) (f : G ≃ₜ* G)
    (hf : ∀ S : Subgroup (TopologicalAbelianization G),
      IsClosed (S : Set (TopologicalAbelianization G)) →
        S.map (TopologicalAbelianization.congr f).toMonoidHom = S)
    (S : Subgroup (TopologicalAbelianization H))
    (hS : IsClosed (S : Set (TopologicalAbelianization H))) :
    S.map (TopologicalAbelianization.congr (K.symm.trans (f.trans K))).toMonoidHom = S := by
  let a := TopologicalAbelianization.congr K
  let b := TopologicalAbelianization.congr f
  have h := map_closedSubgroup_eq_of_conj a b hf S hS
  have hMap : a.symm.trans (b.trans a) =
      TopologicalAbelianization.congr (K.symm.trans (f.trans K)) := by
    apply ContinuousMulEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk H y
    have hx : a.symm (TopologicalAbelianization.mk H x) =
        TopologicalAbelianization.mk G (K.symm x) := by
      apply a.injective
      rw [a.apply_symm_apply]
      change _ = TopologicalAbelianization.congr K (TopologicalAbelianization.mk G (K.symm x))
      rw [TopologicalAbelianization.congr_apply_mk, K.apply_symm_apply]
    change a (b (a.symm (TopologicalAbelianization.mk H x))) = _
    rw [hx]
    change TopologicalAbelianization.congr K
      (TopologicalAbelianization.congr f (TopologicalAbelianization.mk G (K.symm x))) = _
    simp only [TopologicalAbelianization.congr_apply_mk, ContinuousMulEquiv.trans_apply]
  exact hMap ▸ h

end ProCGroups

namespace ProCGroups.FreeProC

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [Finite I] {μ : I → P}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)

local notation "A" => TopologicalAbelianization P
local notation "M" => MaxSolvQuot P 2
local notation "q" => metabelianAbelianProjection P
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass

local instance closedSubgroupAbelianTDS : TotallyDisconnectedSpace A :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)

variable (c : TopologicalAbelianization P ≃ₜ* (I → ULift.{u} (Multiplicative ℤ_[p])))
variable (hc : ∀ i : I, c (TopologicalAbelianization.mk P (μ i)) = padicBasisVector p i)

include hμ hc in
/-- Any centralizer of an open outer subgroup fixes every closed subgroup
of the original abelianization. -/
theorem metabelianInducedAbelianEquiv_preserves_closed_subgroups_of_centralizes_open
    (U : OpenSubgroup (Outer M)) (f : ContinuousAut M)
    (hf : ∀ v ∈ U, Commute v (QuotientGroup.mk' (innerSubgroup M) f))
    (S : Subgroup A) (hS : IsClosed (S : Set A)) :
    S.map (metabelianInducedAbelianEquiv (toContinuousMulEquiv f)).toMulEquiv.toMonoidHom = S := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let m := QuotientGroup.mk' (innerSubgroup M)
  let E (g : ContinuousAut M) := metabelianInducedAbelianEquiv (toContinuousMulEquiv g)
  have hStable (g : ContinuousAut M) (hg : ∀ v ∈ U, Commute v (m g)) :
      ∀ a ∈ S, E g a ∈ S := by
    obtain ⟨s, hs⟩ := outerMetabelianAbelianMatrixAction_scalar_of_centralizes_open
      hμ c hc U (m g) hg
    have hs' : Matrix.scalar I s = metabelianAbelianMatrixAction hμ c g := by
      exact hs
    intro a ha
    have hpow := metabelianInducedAbelianEquiv_eq_padicPower_of_scalar hμ c g s hs'.symm a
    rw [hpow]
    have hle : (Subgroup.zpowers a).topologicalClosure ≤ S :=
      (Subgroup.zpowers a).topologicalClosure_minimal (Subgroup.zpowers_le.mpr ha) hS
    apply hle
    rw [← padicPowerHom_range_eq_closure_zpowers p hA a]
    exact ⟨_, rfl⟩
  have hInv : ∀ v ∈ U, Commute v (m f⁻¹) := by
    intro v hv
    rw [map_inv]
    exact (hf v hv).inv_right
  refine le_antisymm (fun a ⟨x, hx, hxa⟩ => hxa ▸ hStable f hf x hx) ?_
  intro a ha
  refine ⟨E f⁻¹ a, hStable f⁻¹ hInv a ha, ?_⟩
  obtain ⟨x, rfl⟩ := metabelianAbelianProjection_surjective P a
  change E f (E f⁻¹ (q x)) = q x
  rw [metabelianInducedAbelianEquiv_projection, metabelianInducedAbelianEquiv_projection]
  exact congrArg q (f.val.apply_symm_apply x)

include hμ hc in
/-- The same preservation result on the intrinsic metabelian abelianization. -/
theorem metabelianAbelianization_preserves_closed_subgroups_of_centralizes_open
    (U : OpenSubgroup (Outer M)) (f : ContinuousAut M)
    (hf : ∀ v ∈ U, Commute v (QuotientGroup.mk' (innerSubgroup M) f))
    (S : Subgroup (TopologicalAbelianization M))
    (hS : IsClosed (S : Set (TopologicalAbelianization M))) :
    S.map (TopologicalAbelianization.congr (toContinuousMulEquiv f)).toMonoidHom = S := by
  let K := metabelianAbelianizationEquiv P
  let e := toContinuousMulEquiv f
  let g := metabelianInducedAbelianEquiv e
  have hg : ∀ R : Subgroup A, IsClosed (R : Set A) → R.map g.toMonoidHom = R :=
    metabelianInducedAbelianEquiv_preserves_closed_subgroups_of_centralizes_open hμ c hc U f hf
  have h := map_closedSubgroup_eq_of_conj K g hg S hS
  have hMap : K.symm.trans (g.trans K) = TopologicalAbelianization.congr e := by
    apply ContinuousMulEquiv.ext
    intro a
    change K (K.symm (TopologicalAbelianization.congr e (K (K.symm a)))) =
      TopologicalAbelianization.congr e a
    rw [K.apply_symm_apply, K.apply_symm_apply]
  exact hMap ▸ h

end ProCGroups.FreeProC
