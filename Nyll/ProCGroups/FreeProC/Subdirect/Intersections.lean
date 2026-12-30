/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.Symmetry

/-!
# Directed intersections of closed subdirect products
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

variable {ι : Type*} [Nonempty ι] {P : ι → Subgroup (G × H)}
    (h : ∀ i, IsClosedSubdirect (P i)) (hd : Directed (· ≥ ·) P)

include h hd

/-- Compactness of the right factor ensures that each first-coordinate
fiber remains nonempty at the limit. -/
theorem IsClosedSubdirect.left_iInf [CompactSpace H] (g : G) :
    ∃ y : H, (g, y) ∈ ⨅ i, P i := by
  let S := fun i ↦ {y : H | (g, y) ∈ P i}
  have hc (i) : IsClosed (S i) := (h i).closed.preimage (continuous_const.prodMk continuous_id)
  have hs : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, fun _ hx ↦ hi hx, fun _ hx ↦ hj hx⟩
  obtain ⟨y, hy⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hs
      (fun i ↦ (h i).left g) (fun i ↦ (hc i).isCompact) hc
  have hy' : ∀ i, y ∈ S i := Set.mem_iInter.mp hy
  exact ⟨y, Subgroup.mem_iInf.mpr hy'⟩

/-- A descending directed intersection of closed subdirect products
of compact groups is a closed subdirect product. -/
theorem IsClosedSubdirect.iInf [CompactSpace G] [CompactSpace H] :
    IsClosedSubdirect (⨅ i, P i) := by
  refine ⟨?_, IsClosedSubdirect.left_iInf h hd, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i ↦ (h i).closed
  · intro y
    have hd' : Directed (· ≥ ·) (fun i ↦ swapRelation (P i)) := by
      intro i j
      obtain ⟨k, hi, hj⟩ := hd i j
      exact ⟨k, swapRelation_mono hi, swapRelation_mono hj⟩
    obtain ⟨g, hg⟩ := IsClosedSubdirect.left_iInf (fun i ↦ (h i).swap) hd' y
    exact ⟨g, Subgroup.mem_iInf.mpr fun i ↦ Subgroup.mem_iInf.mp hg i⟩

end ProCGroups.FreeProC.Characterization
