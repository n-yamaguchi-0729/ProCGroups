/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGeneration.Basic
public import Nyll.ProCGroups.Generation.QuotientCriteria

/-!
# Generating tuples with closed constraints

A finite tuple in a compact totally disconnected group may be required
to belong to a prescribed closed set. The existence of a generating tuple
subject to this condition can be tested one finite quotient at a time.
-/

@[expose] public section

open Set

namespace ProCGroups.FiniteGeneration

open Generation ProC ProC.OpenNormalSubgroup

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Finite ι]

/-- The finite-quotient criterion for a generating tuple satisfying a
closed condition. This includes both a bound on the number of generators
and prescribed images under a continuous homomorphism. -/
theorem exists_generating_tuple_in_closed_iff {C : Set (ι → G)} (hC : IsClosed C) :
    (∃ x ∈ C, TopologicallyGenerates (range x)) ↔
      ∀ U : OpenNormalSubgroup G, ∃ x ∈ C,
        TopologicallyGenerates (range (quotientProj U ∘ x)) := by
  constructor
  · rintro ⟨x, hx, hgen⟩ U
    exact ⟨x, hx, topologicallyGenerates_range_comp_of_surjective
      (quotientProj U) (quotientProj_surjective U) x hgen⟩
  intro h
  let T (U : OpenNormalSubgroup G) : Set (ι → G) :=
    C ∩ {x | TopologicallyGenerates (range (quotientProj U ∘ x))}
  have hcl (U) : IsClosed (T U) := by
    have hc : Continuous fun x : ι → G ↦ quotientProj U ∘ x :=
      continuous_pi fun i ↦ (quotientProj U).continuous.comp (continuous_apply i)
    exact hC.inter ((isClosed_discrete {y : ι → G ⧸ (U : Subgroup G) |
      TopologicallyGenerates (range y)}).preimage hc)
  have hsub {U V : OpenNormalSubgroup G} (hUV : (U : Subgroup G) ≤ (V : Subgroup G)) :
      T U ⊆ T V := by
    rintro x ⟨hx, hx'⟩
    exact ⟨hx, topologicallyGenerates_range_comp_of_surjective
      (transition hUV) (transition_surjective hUV) (quotientProj U ∘ x) hx'⟩
  have hd : Directed (· ⊇ ·) T := fun U V ↦
    ⟨U ⊓ V, hsub (fun _ hg ↦ hg.1), hsub (fun _ hg ↦ hg.2)⟩
  have : Nonempty (OpenNormalSubgroup G) := ⟨⊤⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd (fun U ↦ by obtain ⟨x, h₁, h₂⟩ := h U; exact ⟨x, h₁, h₂⟩)
      (fun U ↦ (hcl U).isCompact) hcl
  refine ⟨x, (mem_iInter.mp hx ⊤).1, topologicallyGenerates_iff_forall_quotientProj_image.mpr
    fun U ↦ ?_⟩
  rw [← Set.range_comp]
  exact (mem_iInter.mp hx U).2

/-- The bound on the length of a generating tuple can be tested on all
open normal quotients, as in Ribes–Zalesskii, Lemma 2.5.3. -/
theorem exists_generating_tuple_iff_quotients :
    (∃ x : ι → G, TopologicallyGenerates (range x)) ↔
      ∀ U : OpenNormalSubgroup G, ∃ y : ι → G ⧸ (U : Subgroup G),
        Subgroup.closure (range y) = ⊤ := by
  have h := exists_generating_tuple_in_closed_iff (C := (univ : Set (ι → G))) isClosed_univ
  simp only [mem_univ, true_and] at h
  rw [h]
  refine forall_congr' fun U ↦ ?_
  simp only [topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete]
  constructor
  · exact fun ⟨x, hx⟩ ↦ ⟨_, hx⟩
  · rintro ⟨y, hy⟩
    choose x hx using fun i ↦ quotientProj_surjective U (y i)
    exact ⟨x, (show quotientProj U ∘ x = y from funext hx).symm ▸ hy⟩

end ProCGroups.FiniteGeneration
