/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Monotonicity

/-!
# Simple ranks in extensions

The image of a closed normal subgroup under an epimorphism to a power
of S splits off as a subproduct. The subgroup and quotient therefore
map onto powers indexed by complementary subsets of the original indices.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open SimpleProduct
open scoped Cardinal

variable {S : Type*} [Group S] [TopologicalSpace S] [DiscreteTopology S]
  [Finite S] [IsSimpleGroup S] {G : Type*} [Group G] [TopologicalSpace G]
  (K : Subgroup G) [K.Normal] [CompactSpace K]

/-- Split the factors of a simple power quotient between the subgroup and
the quotient. Both resulting maps are epimorphisms. -/
theorem exists_power_quotients_of_extension {I : Type*}
    (f : G →ₜ* (I → S)) (hf : Function.Surjective f) :
    ∃ t : Set I, (∃ g : K →ₜ* (t → S), Function.Surjective g) ∧
      ∃ q : G ⧸ K →ₜ* (↥(tᶜ) → S), Function.Surjective q := by
  let L := K.map f.toMonoidHom
  have : L.Normal := Subgroup.Normal.map (show K.Normal from inferInstance) _ hf
  have hc : IsClosed (L : Set (I → S)) := by
    have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
    exact (hK.image f.continuous).isClosed
  obtain ⟨t, ht⟩ := exists_projectsBijectively hc
  refine ⟨t, ?_, ?_⟩
  · let g := (project (fun _ : I ↦ S) t).comp (f.comp (ContinuousMonoidHom.subtype K))
    refine ⟨g, fun y ↦ ?_⟩
    obtain ⟨⟨z, hz⟩, he⟩ := ht.2 y
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
    exact ⟨⟨x, hx⟩, he⟩
  · let q := (ContinuousMonoidHom.quotientMk L).comp f
    have hq : Function.Surjective q := (QuotientGroup.mk'_surjective L).comp hf
    have hK : K ≤ q.toMonoidHom.ker :=
      fun x hx ↦ (QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩
    obtain ⟨r, hr, _⟩ := exists_surjective_quotient_lift q hq hK
    let e := ht.quotientEquiv hc
    exact ⟨(ContinuousMonoidHom.ofClass e).comp r, e.surjective.comp hr⟩

variable [CompactSpace G]

/-- **Ribes–Zalesskii, Lemma 8.2.5(d).** Simple rank is subadditive in
a short exact sequence of profinite groups. -/
theorem simpleRank_le_add : simpleRank S G ≤ simpleRank S K + simpleRank S (G ⧸ K) := by
  classical
  obtain ⟨t, hK, hq⟩ := exists_power_quotients_of_extension K (simplePowerProjection S G)
    (simplePowerProjection_surjective S G)
  have hc := Cardinal.mk_congr (Equiv.Set.sumCompl t)
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at hc
  exact hc.ge.trans (add_le_add (exists_surjective_power_iff.mp hK)
    (exists_surjective_power_iff.mp hq))

end ProCGroups.NormalSubgroups
