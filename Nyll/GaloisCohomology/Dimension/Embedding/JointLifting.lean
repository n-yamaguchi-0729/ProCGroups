/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MatchedAbelianCoverSections

/-!
# Lifting a pair of continuous homomorphisms

When two quotient maps have disjoint kernels, a pointwise lift of a
pair is automatically multiplicative. Compactness gives continuity.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.EmbeddingProblem

open ProCGroups ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E]
  {B : Type v} [Group B] [TopologicalSpace B]
  {D : Type w} [Group D] [TopologicalSpace D]
  (α : E →ₜ* B) (q : E →ₜ* D)

/-- Disjointness of the kernels is precisely what gives uniqueness
of a simultaneous lift. -/
theorem joint_injective (h : Disjoint q.toMonoidHom.ker α.toMonoidHom.ker) :
    Function.Injective (α.prod q) := by
  change Function.Injective (α.toMonoidHom.prod q.toMonoidHom)
  rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod]
  exact h.symm.eq_bot

/-- A pointwise compatible pair of homomorphisms lifts to a continuous
homomorphism if the quotient maps jointly embed a compact group. -/
theorem exists_joint_lift [CompactSpace E] [T2Space B] [T2Space D]
    (hd : Disjoint q.toMonoidHom.ker α.toMonoidHom.ker)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →ₜ* B) (ψ : G →ₜ* D)
    (h : ∀ g : G, ∃ x : E, α x = φ g ∧ q x = ψ g) :
    ∃ f : G →ₜ* E, α.comp f = φ ∧ q.comp f = ψ := by
  choose f hf hq using h
  let e := α.prod q
  have hi := joint_injective α q hd
  have he (g : G) : e (f g) = φ.prod ψ g := Prod.ext (hf g) (hq g)
  have hm (g k : G) : f (g * k) = f g * f k := by
    apply hi
    change e (f (g * k)) = e (f g * f k)
    rw [he, map_mul, map_mul, he, he]
  have hc : Continuous f := by
    apply (e.continuous.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    exact (φ.prod ψ).continuous.congr fun x ↦ (he x).symm
  exact ⟨⟨MonoidHom.mk' f hm, hc⟩, ContinuousMonoidHom.ext hf, ContinuousMonoidHom.ext hq⟩

end ContinuousCohomology.EmbeddingProblem
