/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity

/-!
# Open neighborhoods of inverse-limit projection images

If an open set contains the image of a projection, a single later
transition already has image in that open set. The transition maps
need not be surjective.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

universe u v

variable {I : Type u} [Preorder I] (S : InverseSystem.{u, v} (I := I))

/-- An open neighborhood of a projection image contains the full
image from some later stage in a directed compact Hausdorff system. -/
theorem exists_range_map_subset_open [∀ j, CompactSpace (S.X j)]
    [∀ j, T2Space (S.X j)] (hdir : Directed (· ≤ ·) (id : I → I))
    (i : I) {U : Set (S.X i)} (ho : IsOpen U)
    (hu : Set.range (S.projection i) ⊆ U) :
    ∃ j, ∃ hij : i ≤ j, Set.range (S.map hij) ⊆ U := by
  classical
  by_contra hn
  have hbad (j : I) (hij : i ≤ j) : ∃ y, S.map hij y ∉ U := by
    by_contra hk
    apply hn
    refine ⟨j, hij, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact by_contra fun h ↦ hk ⟨y, h⟩
  have hne (k : I) : Nonempty (S.X k) := by
    obtain ⟨j, hij, hkj⟩ := hdir i k
    exact ⟨S.map hkj (hbad j hij).choose⟩
  let K (j : I) : Set (∀ k, S.X k) :=
    {x | x i ∉ U} ∩ ⋂ k, ⋂ h : k ≤ j, {x | S.map h (x j) = x k}
  have hc (j : I) : IsClosed (K j) := by
    apply (ho.isClosed_compl.preimage (continuous_apply i)).inter
    exact isClosed_iInter fun k ↦ isClosed_iInter fun h ↦
      isClosed_eq ((S.continuous_map h).comp (continuous_apply j)) (continuous_apply k)
  have hfin (s : Finset I) : (⋂ j ∈ s, K j).Nonempty := by
    obtain ⟨t, ht⟩ := exists_upperBound_finset hdir (insert i s) (Finset.insert_nonempty _ _)
    have hit := ht i (Finset.mem_insert_self i s)
    obtain ⟨y, hy⟩ := hbad t hit
    let x : ∀ k, S.X k := fun k ↦ if h : k ≤ t then S.map h y else (hne k).some
    refine ⟨x, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦ ?_⟩
    have hjt := ht j (Finset.mem_insert_of_mem hj)
    refine ⟨?_, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun h ↦ ?_⟩
    · change x i ∉ U
      rwa [show x i = S.map hit y from dite_eq_left hit]
    · change S.map h (x j) = x k
      simp only [x, dite_eq_left hjt, dite_eq_left (h.trans hjt), map_comp_apply]
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hc hfin
  have hx' : S.Compatible x := fun k j h ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx j).2 k) h
  exact (Set.mem_iInter.mp hx i).1 (hu ⟨⟨x, hx'⟩, rfl⟩)

end ProCGroups.InverseSystems.InverseSystem
