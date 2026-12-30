/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Map

/-!
# When does completion preserve a monomorphism?

If the pullback topology along a continuous homomorphism is correct
on a dense subgroup, the kernel cannot contain any nonidentity point.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC Topology

universe u

/-- An injectivity criterion for continuous maps on profinite groups.
The testing map need only be dense and inducing. -/
theorem injective_iff_isInducing_comp {A P Q : Type*} [Group A] [TopologicalSpace A]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] [Monoid Q] [TopologicalSpace Q] [T2Space Q]
    (d : A →* P) (hd : DenseRange d) (hi : IsInducing d) (F : P →ₜ* Q) :
    Function.Injective F ↔ IsInducing (F ∘ d) := by
  constructor
  · exact fun h ↦ (F.continuous.isClosedEmbedding h).isInducing.comp hi
  intro h
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (Ne.symm hne)
  have ho := openNormalSubgroup_isOpen U
  obtain ⟨W, hw, he⟩ := h.isOpen_iff.mp (ho.preimage hi.continuous)
  have h1 : 1 ∈ W := by
    have : (1 : A) ∈ (F ∘ d) ⁻¹' W := by
      rw [he, Set.mem_preimage, map_one]
      exact U.toSubgroup.one_mem
    simpa only [Set.mem_preimage, Function.comp_apply, map_one] using this
  have hsub : d '' (d ⁻¹' (F ⁻¹' W)) ⊆ (U.toSubgroup : Set P) := by
    rw [← Set.preimage_comp, he]
    exact Set.image_preimage_subset _ _
  have hmem := hd.subset_closure_image_preimage_of_isOpen (hw.preimage F.continuous)
    (show x ∈ F ⁻¹' W by rwa [Set.mem_preimage, hx])
  exact hu (closure_minimal hsub (U.toSubgroup.isClosed_of_isOpen ho) hmem) rfl

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

/-- An extension from the abstract source is injective exactly when
the original homomorphism induces the full pro-\(C\) topology. -/
theorem injective_extend_iff [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : HasOpenNormalBasisInClass C H) (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) _ f) :
    Function.Injective (extend hC hH f hf) ↔ @IsInducing G H (proCTopology hC G) _ f := by
  let := proCTopology hC G
  rw [injective_iff_isInducing_comp (canonicalHom hC G) (denseRange_canonicalHom hC G)
    (IsInducing.induced _), show extend hC hH f hf ∘ canonicalHom hC G = f from
      funext (extend_apply hC hH f hf)]

/-- **Ribes–Zalesskii, Lemma 3.2.6.** For any formation and any
homomorphism admitting a completion, its completion is injective
precisely when it induces the full pro-\(C\) topology on the source. -/
theorem injective_completionMap_iff (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f) :
    Function.Injective (completionMap hC f hf) ↔
      @IsInducing G H (proCTopology hC G) (proCTopology hC H) f := by
  let := proCTopology hC G
  let := proCTopology hC H
  have hi : IsInducing (canonicalHom hC H) := IsInducing.induced _
  rw [injective_iff_isInducing_comp (canonicalHom hC G) (denseRange_canonicalHom hC G)
    (IsInducing.induced _), show completionMap hC f hf ∘ canonicalHom hC G =
      canonicalHom hC H ∘ f from funext (completionMap_apply hC f hf)]
  exact ⟨IsInducing.of_comp hf hi.continuous, hi.comp⟩

end ProCGroups.Completion
