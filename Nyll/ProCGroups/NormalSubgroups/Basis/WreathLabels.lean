/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.CollapsedProduct
public import Nyll.ProCGroups.NormalSubgroups.Basis.UniformFactorization
public import Nyll.ProCGroups.FiniteGeneration.Basic

/-!
# Finite labels on a collapsed product

The inverses in the labels implement the left regular action used
by the wreath product. Compactness allows all letters to be treated
in the same finite quotient of the translating group.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open ProC Generation FiniteGeneration Set

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {Y K : Type*} [TopologicalSpace Y]
  [CompactSpace Y] {y₀ : Y} [Group K] [TopologicalSpace K] [DiscreteTopology K]

/-- A pointed generating map on the collapsed product factors through
a finite labeling family. Every value is still visible among the entries. -/
theorem exists_generating_labels (hG : HasOpenNormalBasisInClass C G)
    (φ : CollapsedProduct G y₀ → K) (hc : Continuous φ)
    (hb : φ (CollapsedProduct.base G y₀) = 1) (hg : TopologicallyGenerates (range φ)) :
    ∃ (U : OpenNormalSubgroupInClass C G) (t : Y → (G ⧸ (U.val : Subgroup G)) → K),
      Continuous t ∧ t y₀ = 1 ∧ Subgroup.closure (range (Function.uncurry t)) = ⊤ ∧
      ∀ g y, t y (U.quotientProj g)⁻¹ = φ (CollapsedProduct.mk y₀ (g, y)) := by
  obtain ⟨U, f, hf, he⟩ :=
    hG.factor_on_product (hc.comp (CollapsedProduct.isQuotientMap_mk y₀).continuous)
  let t (y : Y) (a : G ⧸ (U.val : Subgroup G)) := f a⁻¹ y
  have ht (g : G) (y : Y) : t y (U.quotientProj g)⁻¹ = φ (CollapsedProduct.mk y₀ (g, y)) := by
    unfold t
    rw [inv_inv]
    exact he g y
  refine ⟨U, t, continuous_pi (fun a ↦ hf a⁻¹), ?_, ?_, ht⟩
  · funext a
    obtain ⟨g, hg'⟩ := U.quotientProj_surjective a⁻¹
    change f a⁻¹ y₀ = 1
    rw [← hg', he, Function.comp_apply, CollapsedProduct.mk_base, hb]
  · apply topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete.mp
    apply topologicallyGenerates_mono hg
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨g, y⟩, rfl⟩ := CollapsedProduct.surjective_mk y₀ a
    exact ⟨(y, (U.quotientProj g)⁻¹), ht g y⟩

end ProCGroups.NormalSubgroups
