/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Hall
public import Nyll.ProCGroups.Profinite.Conjugacy
public import Nyll.ProCGroups.Profinite.SubgroupSelection

/-!
# Lifting Hall theory from finite quotients

The projection family need only be cofinal among finite continuous
quotients. We do not assume that the finite sets of possible Hall
subgroups map surjectively to one another.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {σ : Set ℕ} {H K : Subgroup G}

/-- Finite images of pro-σ subgroups for homomorphisms of arbitrary universes. -/
theorem isSigmaNumber_of_proSigma {L : Type v} [Group L] [TopologicalSpace L]
    [DiscreteTopology L] (h : HasOpenNormalBasisInClass (sigmaGroup σ) H)
    (f : G →ₜ* L) (hf : Function.Surjective f) :
    IsSigmaNumber σ (Nat.card (H.map f.toMonoidHom)) := by
  let U := OpenNormalSubgroup.ker f
  let e : G ⧸ (U : Subgroup G) ≃* L :=
    QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  have hU := ((hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σ)).mp h U).2
  have ht := hU.of_dvd ((H.map (quotientProj U).toMonoidHom).card_map_dvd e.toMonoidHom)
  rw [Subgroup.map_map] at ht
  exact ht

/-- The profinite Hall theorem for the prime set σ. -/
structure HasProfiniteHallTheory (σ : Set ℕ) (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] : Prop where
  /-- Pro-σ subgroups are contained in Hall subgroups. -/
  exists_over : ∀ H : Subgroup G, HasOpenNormalBasisInClass (sigmaGroup σ) H →
    ∃ K : Subgroup G, H ≤ K ∧ IsProfiniteHall σ K
  /-- All σ-Hall subgroups are conjugate. -/
  conjugate : ∀ H K : Subgroup G, IsProfiniteHall σ H → IsProfiniteHall σ K →
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

/-- Containment applied to the trivial subgroup gives existence. -/
theorem HasProfiniteHallTheory.exists_hall (h : HasProfiniteHallTheory σ G) :
    ∃ H : Subgroup G, IsProfiniteHall σ H := by
  obtain ⟨H, _, hH⟩ := h.exists_over ⊥
    ((hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σ)).mpr (by
      intro U
      rw [Subgroup.map_bot]
      refine ⟨inferInstance, fun p hp _ hd ↦ hp.ne_one (Nat.dvd_one.mp ?_)⟩
      simpa only [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩] using hd))
  exact ⟨H, hH⟩

section Cofinal

variable {I : Type w} {Q : I → Type v} [∀ i, Group (Q i)]
  [∀ i, TopologicalSpace (Q i)] [∀ i, Finite (Q i)] [∀ i, DiscreteTopology (Q i)]
  (p : ∀ i, G →ₜ* Q i) (hs : ∀ i, Function.Surjective (p i))
  (hcof : ∀ U : OpenNormalSubgroup G, ∃ i, ∃ f : Q i →* G ⧸ (U : Subgroup G),
    Function.Surjective f ∧ f.comp (p i).toMonoidHom = (quotientProj U).toMonoidHom)

include hs hcof

/-- Hall membership is detected by a cofinal family of finite quotients. -/
theorem isProfiniteHall_iff_of_cofinal (hc : IsClosed (H : Set G)) :
    IsProfiniteHall σ H ↔ ∀ i, IsFiniteHall σ (H.map (p i).toMonoidHom) := by
  refine ⟨fun h i ↦ h.finite_image (p i) (hs i), fun h ↦ (isProfiniteHall_iff hc).mpr ?_⟩
  intro U
  obtain ⟨i, f, hf, he⟩ := hcof U
  rw [← he, ← Subgroup.map_map]
  exact (h i).map f hf

/-- Hall theory descends from any cofinal family satisfying the finite theorem. -/
theorem hasProfiniteHallTheory_of_cofinal [T2Space G]
    (h : ∀ i, HasFiniteHallTheory σ (Q i)) : HasProfiniteHallTheory σ G where
  exists_over H hH := by
    let P (U : OpenNormalSubgroup G) (K : Subgroup (G ⧸ (U : Subgroup G))) :=
      H.map (quotientProj U).toMonoidHom ≤ K ∧ IsFiniteHall σ K
    have hne (U) : ∃ K, P U K := by
      obtain ⟨i, f, hf, he⟩ := hcof U
      obtain ⟨K, hle, hK⟩ := (h i).exists_over _ (isSigmaNumber_of_proSigma hH (p i) (hs i))
      refine ⟨K.map f, ?_, hK.map f hf⟩
      rw [← he, ← Subgroup.map_map]
      exact Subgroup.map_mono hle
    have hm {U V : OpenNormalSubgroup G} (hu : U ≤ V) {K} (hk : P U K) :
        P V (K.map (transition (U := U) (V := V) hu).toMonoidHom) := by
      refine ⟨?_, hk.2.map _ (transition_surjective hu)⟩
      have ht := Subgroup.map_mono (f := (transition (U := U) (V := V) hu).toMonoidHom) hk.1
      rw [Subgroup.map_map] at ht
      exact ht
    obtain ⟨K, hc, hk⟩ := exists_closed_subgroup_of_finite_images P hne hm
    exact ⟨K, subgroup_le_of_quotient_images hc (fun U ↦ (hk U).1),
      (isProfiniteHall_iff hc).mpr fun U ↦ (hk U).2⟩
  conjugate H K hH hK := by
    have hc (U : OpenNormalSubgroup G) :
        ∃ g ∈ quotientProj U '' (Set.univ : Set G),
          (H.map (quotientProj U).toMonoidHom).map (MulAut.conj g).toMonoidHom =
            K.map (quotientProj U).toMonoidHom := by
      obtain ⟨i, f, hf, he⟩ := hcof U
      obtain ⟨g, hg⟩ := (h i).conjugate _ _ (hH.finite_image (p i) (hs i))
        (hK.finite_image (p i) (hs i))
      obtain ⟨a, ha⟩ := quotientProj_surjective U (f g)
      refine ⟨f g, ⟨a, Set.mem_univ _, ha⟩, ?_⟩
      rw [← he, ← H.map_map, ← K.map_map, ← map_conjugate, hg]
    obtain ⟨g, _, hg⟩ := exists_conjugator_of_quotient_images hH.isClosed hK.isClosed
      isClosed_univ hc
    exact ⟨g, hg⟩

end Cofinal

/-- The full family of open-normal quotients suffices. -/
theorem hasProfiniteHallTheory_of_quotients [T2Space G]
    (h : ∀ U : OpenNormalSubgroup G, HasFiniteHallTheory σ (G ⧸ (U : Subgroup G))) :
    HasProfiniteHallTheory σ G :=
  hasProfiniteHallTheory_of_cofinal quotientProj quotientProj_surjective
    (fun U ↦ ⟨U, MonoidHom.id _, Function.surjective_id, rfl⟩) h

end ProCGroups
