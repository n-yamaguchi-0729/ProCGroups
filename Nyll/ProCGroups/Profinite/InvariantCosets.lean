/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.ProsolvableKernel

/-!
# Fixed points on invariant cosets

In a profinite group a closed coset intersects a centralizer as soon
as its image in every finite quotient intersects the corresponding
centralizer. In the coprime case we apply this with a prosolvability
hypothesis on either side of the action.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {L H : Subgroup G}

/-- Detect intersection of a closed right coset with a centralizer
on finite continuous quotients. -/
theorem exists_coset_centralizer_of_quotients (hl : IsClosed (L : Set G)) (k : G)
    (h : ∀ U : OpenNormalSubgroup G, ∃ x ∈ L.map (quotientProj U).toMonoidHom,
      x * quotientProj U k ∈ centralizer (H.map (quotientProj U).toMonoidHom : Set _)) :
    ∃ x ∈ L, x * k ∈ centralizer (H : Set G) := by
  let P (U : OpenNormalSubgroup G) (x : G ⧸ (U : Subgroup G)) :=
    ∀ a ∈ H, quotientProj U a * (x * quotientProj U k) = x * quotientProj U k * quotientProj U a
  have hne (U) : ∃ x ∈ (L : Set G), P U (quotientProj U x) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h U
    exact ⟨x, hx, fun a ha ↦ mem_centralizer_iff.mp he _ (mem_map_of_mem _ ha)⟩
  have hmono {U V : OpenNormalSubgroup G} (e : U ≤ V) (x : G)
      (hu : P U (quotientProj U x)) : P V (quotientProj V x) := by
    intro a ha
    have he := congrArg (transition (U := U) (V := V) e) (hu a ha)
    simp only [map_mul] at he
    exact he
  obtain ⟨x, hx, he⟩ := exists_mem_of_quotient_conditions hl P hne hmono
  refine ⟨x, hx, mem_centralizer_iff.mpr fun a ha ↦ eq_of_forall_quotientProj_eq ?_⟩
  intro U
  simp only [map_mul]
  exact he U a ha

/-- **Ribes–Zalesskii, Proposition 2.3.16**, assuming prosolvability of
the normal factor or the complement. If the complement stabilizes a
right coset of a closed subgroup of the kernel, it fixes a point there.
The coset representative may even be taken in the ambient group. -/
theorem IsProfiniteHall.exists_fixed_coset {σ : Set ℕ} {K : Subgroup G} [K.Normal]
    (hK : IsProfiniteHall σ K) (hh : IsClosed (H : Set G)) (hc : K.IsComplement' H)
    (hl : IsClosed (L : Set G)) (hle : L ≤ K) (hn : H ≤ normalizer (L : Set G))
    (k : G) (hk : ∀ a ∈ H, a * k * a⁻¹ * k⁻¹ ∈ L)
    (hs : HasOpenNormalBasisInClass solvable K ∨ HasOpenNormalBasisInClass solvable H) :
    ∃ x ∈ L, x * k ∈ centralizer (H : Set G) := by
  apply exists_coset_centralizer_of_quotients hl
  intro U
  let q := (quotientProj U).toMonoidHom
  have hq : H.map q ≤ normalizer (L.map q : Set _) := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_normalizer_iff_map_conj_eq.mpr ((map_conjugate L a q).symm.trans
      (congrArg (Subgroup.map q) (mem_normalizer_iff_map_conj_eq.mp (hn ha))))
  have hf : ∀ a ∈ H.map q, a * q k * a⁻¹ * (q k)⁻¹ ∈ L.map q := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hk a ha, by rw [map_mul, map_mul, map_mul, map_inv, map_inv]⟩
  have hu := (isProfiniteHall_iff hK.isClosed).mp hK U
  have ht := hu.complement (hK.complement_image hh hc U)
  refine FiniteGroups.exists_fixed_coset hq (q k) hf
    ((hu.1.coprime_compl ht.1).coprime_dvd_left (card_dvd_of_le (map_mono hle))) ?_
  rcases hs with hs | hs
  · have : Group.IsSolvable (K.map q) :=
      ((hasOpenNormalBasisInClass_subgroup_iff solvable_formation).mp hs U).2
    exact Or.inl (Group.isSolvable_of_isSolvable_injective
      (inclusion_injective (map_mono hle)))
  · exact Or.inr ((hasOpenNormalBasisInClass_subgroup_iff solvable_formation).mp hs U).2

end ProCGroups
