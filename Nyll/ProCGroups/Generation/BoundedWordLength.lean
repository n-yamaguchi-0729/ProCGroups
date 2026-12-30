/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Generation.WordProductsAndClosure
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Uniform word length in compact groups

One word ball has nonempty interior by Baire. Its translates show that
the interiors of all word balls cover the group, and compactness makes
one ball sufficient.
-/

@[expose] public section

namespace ProCGroups.Generation

open Set
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] {X : Set G}

/-- **Ribes–Zalesskii, Lemma 2.4.6.** A closed symmetric subset
containing the identity generates a compact Hausdorff group abstractly
exactly when a product of bounded positive length fills the group. -/
theorem closure_eq_top_iff_bounded_word_length (hc : IsClosed X)
    (hi : X = Inv.inv '' X) (h1 : (1 : G) ∈ X) :
    Subgroup.closure X = ⊤ ↔ ∃ m : ℕ, 0 < m ∧ wordProducts X m = univ := by
  constructor
  · intro h
    have hu : ⋃ n, wordProducts X n = univ := by
      rw [← subgroupClosure_eq_iUnion_wordProducts hi, h, Subgroup.coe_top]
    obtain ⟨t, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (wordProducts_isClosed hc) hu
    let U := fun m ↦ interior (wordProducts X m)
    have hcov : univ ⊆ ⋃ m, U m := by
      intro x _
      obtain ⟨s, hs⟩ := mem_iUnion.mp (show x * y⁻¹ ∈ ⋃ n, wordProducts X n from
        hu.symm ▸ mem_univ _)
      let a := x * y⁻¹
      refine mem_iUnion.mpr ⟨s + t, mem_interior.mpr ⟨(fun z ↦ a⁻¹ * z) ⁻¹' U t,
        ?_, isOpen_interior.preimage (continuous_const_mul _), ?_⟩⟩
      · intro z hz
        rw [← wordProducts_mul_wordProducts]
        exact ⟨a, hs, a⁻¹ * z, interior_subset hz, mul_inv_cancel_left _ _⟩
      · change (x * y⁻¹)⁻¹ * x ∈ U t
        rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
        exact hy
    have hm : Monotone U := fun _ _ h ↦ interior_mono (wordProducts_mono_len h1 h)
    obtain ⟨m, hm⟩ := isCompact_univ.elim_directed_cover U (fun _ ↦ isOpen_interior)
      hcov hm.directed_le
    exact ⟨m + 1, Nat.succ_pos _, eq_univ_of_univ_subset (hm.trans
      (interior_subset.trans (wordProducts_mono_len h1 (Nat.le_succ _))))⟩
  · rintro ⟨m, _, hm⟩
    exact top_unique fun x _ ↦ wordProducts_subset_closure X m (hm.symm ▸ mem_univ x)

end ProCGroups.Generation
