/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.FiniteCover

/-!
# Descent of finite-kernel embedding problems

An open normal subgroup avoiding a finite kernel yields a finite
embedding problem with isomorphic kernel. A weak solution of that
single finite problem suffices for the original one.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.EmbeddingProblem

open ProCGroups ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E]
  {B : Type v} [Group B] [TopologicalSpace B]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space B]
  (α : E →ₜ* B) (hα : Function.Surjective α) (U : OpenNormalSubgroup E)

/-- The kernel map to the finite covering quotient is an isomorphism
when U has trivial intersection with the kernel. -/
def finiteCoverKernelEquiv (hu : Disjoint (U : Subgroup E) α.toMonoidHom.ker) :
    α.toMonoidHom.ker ≃* (finiteCover α hα U).toMonoidHom.ker := by
  let q := quotientProj U
  let k := α.toMonoidHom.ker
  let f := q.toMonoidHom.comp k.subtype
  have hk (x : k) : f x ∈ (finiteCover α hα U).toMonoidHom.ker := by
    change finiteCover α hα U (quotientProj U x.val) = 1
    rw [finiteCover_apply, show α x.val = 1 from x.property, map_one]
  refine MulEquiv.ofBijective (f.codRestrict _ hk) ⟨?_, ?_⟩
  · intro x y he
    have hq : q.toMonoidHom.ker = (U : Subgroup E) := ker_quotientProj U
    apply Subtype.ext
    apply joint_injective α q (hq.symm ▸ hu)
    exact Prod.ext ((show α x.val = 1 from x.property).trans
      (show α y.val = 1 from y.property).symm) (congrArg Subtype.val he)
  intro z
  have hz : finiteCover α hα U z.val = quotientProj (baseImage α hα U) 1 :=
    (show finiteCover α hα U z.val = 1 from z.property).trans (map_one _).symm
  obtain ⟨x, hx, hq⟩ := exists_joint_preimage α hα U 1 z.val hz
  exact ⟨⟨x, hx⟩, Subtype.ext hq⟩

include hα in
/-- Weak lifting through an epimorphism with finite kernel can be
tested on finite covering groups with the same abstract kernel. -/
theorem hasWeakLifts_of_finite_covers [T2Space E] [TotallyDisconnectedSpace E]
    [IsTopologicalGroup B] [CompactSpace B] [Finite α.toMonoidHom.ker]
    {G : Type*} [Group G] [TopologicalSpace G]
    (h : ∀ {D : Type u} [Group D] [TopologicalSpace D] [Finite D] [DiscreteTopology D]
        {Q : Type v} [Group Q] [TopologicalSpace Q] [Finite Q] [DiscreteTopology Q]
        (β : D →ₜ* Q), Function.Surjective β → (α.toMonoidHom.ker ≃* β.toMonoidHom.ker) →
        ∀ φ : G →ₜ* Q, Function.Surjective φ → ∃ ψ : G →ₜ* D, β.comp ψ = φ)
    (φ : G →ₜ* B) (hφ : Function.Surjective φ) : ∃ f : G →ₜ* E, α.comp f = φ := by
  obtain ⟨V, hv⟩ := exists_openNormalSubgroup_disjoint_finite_ker α
  let q := quotientProj (baseImage α hα V)
  obtain ⟨ψ, hψ⟩ := h (finiteCover α hα V) (finiteCover_surjective α hα V)
    (finiteCoverKernelEquiv α hα V hv) (q.comp φ)
    ((quotientProj_surjective _).comp hφ)
  obtain ⟨f, hf, _⟩ := exists_lift_of_finiteCover_lift α hα V hv φ ψ hψ
  exact ⟨f, hf⟩

end ContinuousCohomology.EmbeddingProblem
