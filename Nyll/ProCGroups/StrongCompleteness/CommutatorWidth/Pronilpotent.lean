/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Nilpotent
public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Criterion
public import Nyll.ProCGroups.FiniteGroups.NilpotentVariety

/-!
# Strong completeness of finitely generated pronilpotent groups

The fixed-generator expression for a nilpotent group persists in
the inverse limit, even for unbounded nilpotency class.
-/

@[expose] public section

namespace ProCGroups

open FiniteGeneration Generation ProC FiniteGroupClass CommutatorWidth

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Prescribing the right entries to be a topological generating
tuple expresses every element in the closure of the commutator
subgroup as a product of abstract commutators. -/
theorem CommutatorWidth.word_of_pronilpotent
    (hG : HasOpenNormalBasisInClass nilpotent G) {n : ℕ} {x : Fin n → G}
    (hx : TopologicallyGenerates (Set.range x)) {g : G}
    (hg : g ∈ (commutator G).topologicalClosure) :
    ∃ a : Fin n → G, word a x = g := by
  have hc : IsClosed (Set.range (fun a ↦ word a x)) :=
    (isCompact_range ((continuous_word n).comp (continuous_id.prodMk continuous_const))).isClosed
  apply (mem_closed_iff_forall_openNormal_quotient hc).mpr
  intro U
  let q := OpenNormalSubgroup.quotientProj U
  have hs : Function.Surjective q := OpenNormalSubgroup.quotientProj_surjective U
  have : Group.IsNilpotent (G ⧸ (U : Subgroup G)) := (hG.quotient_mem nilpotent_formation U).2
  have hu := topologicallyGenerates_range_comp_of_surjective q hs x hx
  have hq : q g ∈ commutator (G ⧸ (U : Subgroup G)) := by
    let D := commutator (G ⧸ (U : Subgroup G))
    have hd : commutator G ≤ D.comap q.toMonoidHom := Subgroup.map_le_iff_le_comap.mp
      (map_commutator_of_surjective (f := q.toMonoidHom) hs).le
    exact (commutator G).topologicalClosure_minimal hd
      (((Set.toFinite (D : Set (G ⧸ (U : Subgroup G)))).isClosed).preimage q.continuous) hg
  obtain ⟨a, ha⟩ := word_of_nilpotent
    (topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete.mp hu) hq
  choose b hb using fun i ↦ hs (a i)
  refine ⟨word b x, ⟨b, rfl⟩, (map_word q.toMonoidHom b x).trans ?_⟩
  rw [show q.toMonoidHom ∘ b = a from funext hb]
  exact ha

/-- **Ribes–Zalesskii, Theorem 4.2.7, nilpotent case.** Every
subgroup of finite index is open in a topologically finitely
generated pronilpotent group. -/
theorem isStronglyComplete_of_pronilpotent (hG : HasOpenNormalBasisInClass nilpotent G)
    (hg : TopologicallyFinitelyGenerated G) : IsStronglyComplete G := by
  apply isStronglyComplete_of_width nilpotent_variety _ _ hG hg
  · rintro Q _ ⟨hf, hn⟩
    exact ⟨hf, inferInstance⟩
  · intro k
    refine ⟨k, ?_⟩
    rintro Q _ ⟨_, hn⟩ y hy
    exact bounded_of_nilpotent hy

/-- Finitely generated pro-`p` groups are strongly complete. In
particular, all their abstract homomorphisms to profinite groups
are continuous. -/
theorem isStronglyComplete_of_proP {p : ℕ} [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (pGroup p) G)
    (hg : TopologicallyFinitelyGenerated G) : IsStronglyComplete G :=
  isStronglyComplete_of_pronilpotent (hG.mono pGroup_to_nilpotent) hg

end ProCGroups
