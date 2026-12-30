/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.Families

/-!
# Compactness and maximal independent families

Independence of maps from a compact group to Hausdorff groups can be
tested on finite subfamilies. Thus an independent subfamily extends to
a maximal one, even when the set of available maps is infinite.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {ι G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, T1Space (S i)]
  {f : ∀ i, G →ₜ* S i} {t : Set ι}

/-- The finite subfamily criterion for independence. -/
theorem independentQuotients_iff_finite :
    IndependentQuotients f t ↔
      ∀ u : Finset ι, ↑u ⊆ t → IndependentQuotients f u := by
  classical
  refine ⟨fun h _ hu ↦ h.mono hu, fun h y ↦ ?_⟩
  let F : t → Set G := fun i ↦ (f i.val) ⁻¹' {y i.val}
  have hc : ∀ i, IsClosed (F i) :=
    fun i ↦ isClosed_singleton.preimage (f i.val).continuous
  have hn (u : Finset t) : (Set.univ ∩ ⋂ i ∈ u, F i).Nonempty := by
    have hu : ↑(u.image Subtype.val) ⊆ t := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    obtain ⟨x, hx⟩ := h _ hu y
    exact ⟨x, Set.mem_univ _, Set.mem_iInter₂.mpr fun i hi ↦
      hx i.val (Finset.mem_image_of_mem _ hi)⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.inter_iInter_nonempty F hc hn
  exact ⟨x, fun i hi ↦ Set.mem_iInter.mp hx ⟨i, hi⟩⟩

/-- The union of a directed collection of independent families remains independent. -/
theorem independentQuotients_biUnion {c : Set (Set ι)} (hn : c.Nonempty)
    (hd : DirectedOn (· ⊆ ·) c) (hc : ∀ t ∈ c, IndependentQuotients f t) :
    IndependentQuotients f (⋃ t ∈ c, t) := by
  apply independentQuotients_iff_finite.mpr
  intro u hu
  obtain ⟨t, ht, hut⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := id) hn hd hu
  exact (hc t ht).mono hut

/-- Extend a prescribed independent subfamily to a maximal one. -/
theorem IndependentQuotients.exists_maximal (ht : IndependentQuotients f t) :
    ∃ u, t ⊆ u ∧ Maximal (IndependentQuotients f) u := by
  refine zorn_subset_nonempty {u | IndependentQuotients f u} ?_ t ht
  intro c hc hd hn
  exact ⟨_, independentQuotients_biUnion hn hd.directedOn fun _ h ↦ hc h,
    fun u hu _ hx ↦ Set.mem_iUnion₂.mpr ⟨u, hu, hx⟩⟩

end ProCGroups.NormalSubgroups
