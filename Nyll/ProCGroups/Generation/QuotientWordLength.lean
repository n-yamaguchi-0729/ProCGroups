/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Generation.BoundedWordLength
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation

/-!
# Uniform length in finite quotients

For a closed set of letters, a prescribed word length is detected in
finite quotients. In particular a uniform bound on all the diameters
detects abstract generation.
-/

@[expose] public section

namespace ProCGroups.Generation

open Set ProC ProC.OpenNormalSubgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Word products of a fixed length commute with homomorphic images. -/
theorem image_wordProducts {H : Type*} [Group H] (f : G →* H) (X : Set G) (n : ℕ) :
    f '' wordProducts X n = wordProducts (f '' X) n := by
  induction n with
  | zero => rw [wordProducts, wordProducts, image_singleton, map_one]
  | succ n ih => rw [wordProducts, wordProducts, image_mul, ih]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {X : Set G}

/-- A word of the specified length exists if one exists modulo
each open normal subgroup. The words need not be compatible. -/
theorem mem_wordProducts_iff_quotients (hc : IsClosed X) {x : G} (n : ℕ) :
    x ∈ wordProducts X n ↔ ∀ U : OpenNormalSubgroup G,
      quotientProj U x ∈ wordProducts (quotientProj U '' X) n := by
  rw [mem_closed_iff_forall_openNormal_quotient (wordProducts_isClosed hc n)]
  apply forall_congr'
  intro U
  rw [← show quotientProj U '' wordProducts X n =
      wordProducts (quotientProj U '' X) n from image_wordProducts (quotientProj U).toMonoidHom X n]
  rfl

/-- A closed symmetric set containing one generates the group
abstractly iff the finite quotient diameters are uniformly bounded. -/
theorem closure_eq_top_iff_bounded_quotient_word_length (hc : IsClosed X)
    (hi : X = Inv.inv '' X) (h1 : (1 : G) ∈ X) :
    Subgroup.closure X = ⊤ ↔ ∃ m : ℕ, 0 < m ∧ ∀ U : OpenNormalSubgroup G,
      wordProducts (quotientProj U '' X) m = univ := by
  rw [closure_eq_top_iff_bounded_word_length hc hi h1]
  constructor
  · rintro ⟨m, hm, he⟩
    refine ⟨m, hm, fun U ↦ ?_⟩
    exact (image_wordProducts (quotientProj U).toMonoidHom X m).symm.trans
      (he.symm ▸ image_univ_of_surjective (quotientProj_surjective U))
  · rintro ⟨m, hm, he⟩
    exact ⟨m, hm, eq_univ_of_forall fun x ↦ (mem_wordProducts_iff_quotients hc m).mpr
      fun U ↦ (he U).symm ▸ mem_univ _⟩

end ProCGroups.Generation
