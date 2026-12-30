/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel

/-! # Abelianization of the mixed specialization -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- The original quotient map to the mixed group is an isomorphism on
full abelianizations. -/
theorem abelianizationMap_mixedQuotient_bijective
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (sigma : Set ℕ) :
    let m : G →ₜ* Quotient (G := G) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    Function.Bijective (TopologicalAbelianization.map m) := by
  intro m
  let : IsClosed (kernel sigma G : Set G) := kernel_isClosed sigma
  let : T2Space (Quotient (G := G) sigma) := QuotientGroup.instT2Space
  have hm : Function.Surjective m := QuotientGroup.mk'_surjective (kernel sigma G)
  refine ⟨(TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator m hm).2 ?_,
    TopologicalAbelianization.surjective_map_of_surjective m hm⟩
  intro x hx
  exact kernel_le_closedCommutator sigma (G := G) ((QuotientGroup.eq_one_iff _).mp hx)

/-- The abelianization of the actual mixed specialization is induced by
the same relative abelian lift on the original geometric groups. -/
theorem abelianizationMap_specialization_comp
    {S T G X Y : Type u}
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [Group T] [TopologicalSpace T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (mη : S →ₜ* X) (mₛ : G →ₜ* Y) (α : S →ₜ* T) (u : T →ₜ* Y)
    (sp : X →ₜ* Y) (hsp : sp.comp mη = u.comp α)
    (r : T →ₜ* TopologicalAbelianization G)
    (hr : (TopologicalAbelianization.mkₜ Y).comp u =
      (TopologicalAbelianization.map mₛ).comp r) :
    (TopologicalAbelianization.map sp).comp (TopologicalAbelianization.map mη) =
      (TopologicalAbelianization.map mₛ).comp (TopologicalAbelianization.lift (r.comp α)) := by
  apply TopologicalAbelianization.hom_ext
  intro v
  change TopologicalAbelianization.mk Y (sp (mη v)) =
    TopologicalAbelianization.map mₛ (r (α v))
  rw [show sp (mη v) = u (α v) from DFunLike.congr_fun hsp v]
  exact DFunLike.congr_fun hr (α v)

end ProCGroups.Abelian.MixedAbelianProSigma
