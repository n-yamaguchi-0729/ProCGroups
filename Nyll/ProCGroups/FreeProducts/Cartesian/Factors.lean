/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Construction

/-!
# The factors generate an arbitrary binary free product

Transport generation from the finite-diagram construction by
uniqueness. The closure criterion gives induction on products of
letters, retaining the ability to pass to profinite limits.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC Generation

universe u

variable {C : FiniteGroupClass.{u}}
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)

include hF in
omit [IsTopologicalGroup F] in
/-- Exchange the two factors in the universal property. -/
theorem swap : IsFreeProCProduct (C := C) j i := by
  refine ⟨hF.hasOpenNormalBasisInClass, ?_⟩
  intro K _ _ _ _ _ _ hK f g
  obtain ⟨p, hp, hu⟩ := hF.existsUnique_lift hK g f
  exact ⟨p, hp.symm, fun q hq ↦ hu q hq.symm⟩

include hF in
/-- **Ribes–Zalesskii, Corollary 9.1.4.** The two canonical images
topologically generate a free product. -/
theorem generates (hC : C.Variety) :
    TopologicallyGenerates (Set.range i ∪ Set.range j) := by
  have h := isFreeProCProduct C A B (FiniteGroupClass.variety_formation hC C.isomClosed)
    (FiniteGroupClass.Hereditary.of_subgroupClosed_isomClosed hC.subgroupClosed C.isomClosed)
  let e := h.equiv hF
  have hg := topologicallyGenerates_image_of_continuousMonoidHom_surjective
    e.toContinuousMonoidHom e.surjective (inl_inr_topologicallyGenerates C A B)
  have he : (e.toContinuousMonoidHom : FreeProduct C A B → F) ∘
      Sum.elim (inl C A B : A → FreeProduct C A B) (inr C A B : B → FreeProduct C A B) =
      Sum.elim (i : A → F) (j : B → F) := by
    funext s
    cases s with
    | inl a => exact DFunLike.congr_fun (h.equiv_left hF) a
    | inr b => exact DFunLike.congr_fun (h.equiv_right hF) b
  rw [← Set.range_comp, he] at hg
  have hu : Set.range (Sum.elim (i : A → F) (j : B → F)) = Set.range i ∪ Set.range j := by
    ext x
    constructor
    · rintro ⟨a | b, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  rwa [hu] at hg

include hF in
/-- To prove a closed property in the product, start at the identity
and append one letter from either factor at a time. -/
theorem induction_of_isClosed (hC : C.Variety) {p : F → Prop}
    (hc : IsClosed {g | p g}) (h1 : p 1)
    (hl : ∀ g, p g → ∀ a, p (g * i a)) (hr : ∀ g, p g → ∀ b, p (g * j b)) (g : F) :
    p g := by
  have hm : g ∈ closure ((Subgroup.closure (Set.range i ∪ Set.range j) : Subgroup F) : Set F) :=
    (hF.generates hC).ge (Subgroup.mem_top g)
  refine closure_minimal (t := {x | p x}) ?_ hc hm
  intro x hx
  induction hx using Subgroup.closure_induction_right with
  | one => exact h1
  | mul_right y _ z hz ih =>
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hl y ih a
    · exact hr y ih b
  | mul_inv_cancel y _ z hz ih =>
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [← map_inv]
      exact hl y ih _
    · rw [← map_inv]
      exact hr y ih _

end ProCGroups.FreeProducts.IsFreeProCProduct
