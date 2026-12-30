/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedQuotientTransitivity
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent

/-! # Descent of a mixed kernel through finite abelian covers -/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups.ProC
open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- A surjection identifies the mixed quotients when it identifies the
abelianizations of the group and of its finite abelian covering subgroups. -/
theorem ker_le_mixedKernel_of_abelian_cover_comparisons
    {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [T2Space H]
    (sigma : Set ℕ) (f : G →ₜ* H) (hf : Function.Surjective f)
    (hAb : Function.Injective (TopologicalAbelianization.map f))
    (hCover : ∀ V : OpenNormalSubgroup H,
      Subgroup.closedCommutator H ≤ (V : Subgroup H) →
      let B := (V : Subgroup H).comap f.toMonoidHom
      ∀ x : B, f x = 1 → TopologicalAbelianization.mk B x = 1) :
    f.ker ≤ kernel sigma G := by
  let D := Quotient (G := G) sigma
  let _ : TotallyDisconnectedSpace D :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  let P := ProfiniteGrp.of D
  let m : G →ₜ* P := mk sigma
  have hm : Function.Surjective m := QuotientGroup.mk'_surjective (kernel sigma G)
  have h₀ := (TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator f hf).mp hAb
  intro x hx
  have hx₁ : f x = 1 := hx
  apply (QuotientGroup.eq_one_iff x).mp
  change m x = (1 : P)
  apply ProfiniteGrp.toLimit_injective P
  apply Subtype.ext
  funext N
  let Q := P ⧸ N.toSubgroup
  let q : G →ₜ* Q := N.quotientProj.comp m
  have hq : Function.Surjective q := N.quotientProj_surjective.comp hm
  have hqker : kernel sigma G ≤ q.ker := by
    intro g hg
    change N.quotientProj (m g) = 1
    rw [show m g = 1 from (QuotientGroup.eq_one_iff g).mpr hg, map_one]
  let _ : IsMulCommutative (Subgroup.closedCommutator Q) :=
    (finite_derived_structure_of_kernel_le sigma q hq hqker).1
  let A := TopologicalAbelianization Q
  let t : G →ₜ* A := (TopologicalAbelianization.mkₜ Q).comp q
  have ht : f.ker ≤ t.ker := by
    intro g hg
    change TopologicalAbelianization.mk Q (q g) = 1
    rw [← TopologicalAbelianization.map_apply_mk]
    rw [TopologicalAbelianization.mk_eq_one_iff.mpr (h₀ hg), map_one]
  obtain ⟨r, hr, _⟩ := existsUnique_continuous_factor_of_ker_le f hf t ht
  let V := OpenNormalSubgroup.ker r
  have hV : Subgroup.closedCommutator H ≤ (V : Subgroup H) := by
    intro g hg
    change r g = 1
    rw [← TopologicalAbelianization.lift_apply_mk]
    rw [TopologicalAbelianization.mk_eq_one_iff.mpr hg, map_one]
  let B := (V : Subgroup H).comap f.toMonoidHom
  let s : B →ₜ* Subgroup.closedCommutator Q :=
    { toMonoidHom := (q.toMonoidHom.comp B.subtype).codRestrict _ (fun g => by
        apply TopologicalAbelianization.mk_eq_one_iff.mp
        have hg : r (f g) = 1 := g.property
        exact (DFunLike.congr_fun hr g.val).symm.trans hg)
      continuous_toFun := (q.continuous.comp continuous_subtypeVal).subtype_mk _ }
  let x' : B := ⟨x, by change r (f x) = 1; rw [hx₁, map_one]⟩
  have hx' := hCover V hV x' hx₁
  have hxQ : s x' = 1 := by
    rw [← TopologicalAbelianization.lift_apply_mk, hx', map_one]
  change q x = N.quotientProj 1
  rw [map_one]
  exact congrArg Subtype.val hxQ

end ProCGroups.Abelian.MixedAbelianProSigma
