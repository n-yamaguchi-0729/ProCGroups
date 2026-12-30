/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Frattini
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.FiniteGeneration.StableRank

/-!
# The Frattini subgroup and topological generation

An arbitrary subset of the Frattini subgroup can be omitted from a
generating set. Conversely a single element with this property lies in
every maximal open subgroup. In particular generation is detected by
the Frattini quotient.
-/

@[expose] public section

open ClassFieldTower.ProP Set

namespace ProCGroups.Frattini

open Generation FiniteGeneration ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A closed subgroup generates the group only if it is the whole group. -/
private theorem eq_top_of_closed_generates {M : Subgroup G} (hM : IsClosed (M : Set G))
    (hg : TopologicallyGenerates (M : Set G)) : M = ⊤ := by
  rw [topologicallyGenerates_iff_dense, Subgroup.closure_eq, dense_iff_closure_eq,
    hM.closure_eq] at hg
  exact SetLike.ext' hg

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Corollary 2.8.5**, in the stronger generating-set
form. Even an infinite subset of the Frattini group can be dropped. -/
theorem generates_of_union_subset {X Y : Set G} (hY : Y ⊆ (profiniteFrattini G : Set G))
    (h : TopologicallyGenerates (X ∪ Y)) : TopologicallyGenerates X := by
  apply topologicallyGenerates_iff_forall_quotientProj_image.mpr
  intro U
  apply topologicallyGenerates_of_union_frattini_finite
  have hU := topologicallyGenerates_iff_forall_quotientProj_image.mp h U
  rw [image_union] at hU
  refine topologicallyGenerates_mono hU (union_subset_union_right _ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact mem_profiniteFrattini_iff.mp (hY hx) U

/-- A closed subgroup generating together with a subset of the Frattini
subgroup is already the full group. -/
theorem eq_top_of_generates_with_frattini {M : Subgroup G} (hM : IsClosed (M : Set G))
    {Y : Set G} (hY : Y ⊆ (profiniteFrattini G : Set G))
    (h : TopologicallyGenerates ((M : Set G) ∪ Y)) : M = ⊤ :=
  eq_top_of_closed_generates hM (generates_of_union_subset hY h)

/-- **Ribes–Zalesskii, Lemma 2.8.1.** Frattini elements are exactly the
nongenerators. -/
theorem mem_iff_nongenerator {x : G} :
    x ∈ profiniteFrattini G ↔
      ∀ X : Set G, TopologicallyGenerates (insert x X) → TopologicallyGenerates X := by
  constructor
  · intro hx X h
    apply generates_of_union_subset (singleton_subset_iff.mpr hx)
    rwa [union_singleton]
  · intro hx
    apply mem_iff_forall_maximal_open.mpr
    intro M hopen hM
    by_contra h
    have he : Subgroup.closure (insert x (M : Set G)) = ⊤ := by
      apply hM.2
      exact lt_of_le_not_ge (fun _ hy ↦ Subgroup.subset_closure (Or.inr hy))
        (fun hle ↦ h (hle (Subgroup.subset_closure (mem_insert x _))))
    apply hM.1
    apply eq_top_of_closed_generates (OpenSubgroup.isClosed (⟨M, hopen⟩ : OpenSubgroup G))
    apply hx
    rw [TopologicallyGenerates, he]
    exact top_unique (Subgroup.le_topologicalClosure _)

/-- Generating the quotient by a closed normal subgroup contained in the
Frattini subgroup is equivalent to generating the original group. -/
theorem generates_iff_quotient {N : Subgroup G} [N.Normal] (hc : IsClosed (N : Set G))
    (hle : N ≤ profiniteFrattini G) {X : Set G} :
    TopologicallyGenerates X ↔ TopologicallyGenerates ((QuotientGroup.mk' N) '' X) := by
  rw [← topologicallyGenerates_union_closedNormal_iff_quotient hc]
  exact ⟨fun h ↦ topologicallyGenerates_mono h subset_union_left,
    generates_of_union_subset hle⟩

/-- The generating-set criterion for the Frattini quotient. -/
theorem generates_iff_frattini_quotient {X : Set G} :
    TopologicallyGenerates X ↔
      TopologicallyGenerates ((QuotientGroup.mk' (profiniteFrattini G)) '' X) :=
  generates_iff_quotient isClosed_profiniteFrattini le_rfl

/-- An upper bound on the number of generators can be checked in the
Frattini quotient. -/
theorem generatedByAtMost_iff_frattini_quotient (n : ℕ) :
    TopologicallyGeneratedByAtMost n G ↔
      TopologicallyGeneratedByAtMost n (G ⧸ profiniteFrattini G) := by
  classical
  let q := QuotientGroup.mk' (profiniteFrattini G)
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s.image q, Finset.card_image_le.trans hs, ?_⟩
    rw [Finset.coe_image]
    exact generates_iff_frattini_quotient.mp h
  · rintro ⟨s, hs, h⟩
    choose r hr using (QuotientGroup.mk'_surjective (profiniteFrattini G))
    refine ⟨s.image r, Finset.card_image_le.trans hs, generates_iff_frattini_quotient.mpr ?_⟩
    rw [Finset.coe_image, Set.image_image, show (fun a ↦ q (r a)) = id from funext hr, image_id]
    exact h

/-- **Ribes–Zalesskii, Lemma 2.8.6.** Passing to the Frattini quotient
preserves the rank of a finitely generated profinite group. -/
theorem topologicalRank_frattini_quotient [T2Space G] (hG : TopologicallyFinitelyGenerated G) :
    topologicalRank (G ⧸ profiniteFrattini G) = topologicalRank G := by
  let Q := G ⧸ profiniteFrattini G
  have : IsClosed ((profiniteFrattini G : Subgroup G) : Set G) := isClosed_profiniteFrattini
  have : TotallyDisconnectedSpace Q :=
    totallyDisconnectedSpace_quotient_closedNormal _ isClosed_profiniteFrattini
  have h (n : ℕ) : topologicalRank G ≤ n ↔ topologicalRank Q ≤ n := by
    rw [topologicalRank_le_nat_iff, topologicalRank_le_nat_iff]
    exact generatedByAtMost_iff_frattini_quotient n
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp
    (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hG)
  have hle : topologicalRank Q ≤ topologicalRank G := ((h n).mp hn.le).trans hn.ge
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp
    (hle.trans_lt (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hG))
  exact le_antisymm hle (((h m).mpr hm.le).trans hm.ge)

end ProCGroups.Frattini
