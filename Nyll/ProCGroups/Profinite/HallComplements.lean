/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallComplements
public import Nyll.ProCGroups.Profinite.HallTransfer
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Existence of profinite complements

The coprimality condition on supernatural order and index amounts to
coprimality in all finite quotients. We can select Hall subgroups for
the complementary prime set in these quotients, then recover an exact
factorization of the profinite group.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {σ : Set ℕ} {N H : Subgroup G}

/-- A single prime set works for all quotients if and only if the order
and index of the image in each finite quotient are coprime. -/
theorem exists_isProfiniteHall_iff_coprime (hc : IsClosed (N : Set G)) :
    (∃ σ, IsProfiniteHall σ N) ↔ ∀ U : OpenNormalSubgroup G,
      (Nat.card (N.map (quotientProj U).toMonoidHom)).Coprime
        (N.map (quotientProj U).toMonoidHom).index := by
  constructor
  · rintro ⟨σ, h⟩ U
    have hU := (isProfiniteHall_iff hc).mp h U
    exact hU.1.coprime_compl hU.2
  · intro h
    let M (U : OpenNormalSubgroup G) := N.map (quotientProj U).toMonoidHom
    let σ := {p : ℕ | ∃ U, p ∣ Nat.card (M U)}
    have he {U V : OpenNormalSubgroup G} (e : U ≤ V) :
        (M U).map (transition (U := U) (V := V) e).toMonoidHom = M V := by
      unfold M
      rw [Subgroup.map_map]
      rfl
    refine ⟨σ, (isProfiniteHall_iff hc).mpr fun U ↦ ⟨fun p _ hn hd ↦ hn ⟨U, hd⟩, ?_⟩⟩
    intro p hp hn hd
    obtain ⟨V, hv⟩ := (not_not.mp hn : p ∈ σ)
    let W := U ⊓ V
    have h₁ : p ∣ Nat.card (M W) := by
      apply dvd_trans hv
      rw [← he (U := W) (V := V) inf_le_right]
      exact (M W).card_map_dvd _
    have h₂ : p ∣ (M W).index := by
      apply dvd_trans (show p ∣ (M U).index from hd)
      rw [← he (U := W) (V := U) inf_le_left]
      exact (M W).index_map_dvd (transition_surjective inf_le_left)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (h W) h₁ h₂)

/-- Having complementary images in all finite quotients suffices for
two closed subgroups to be complementary. -/
theorem isComplement_of_quotients [T2Space G]
    (hN : IsClosed (N : Set G)) (hH : IsClosed (H : Set G))
    (h : ∀ U : OpenNormalSubgroup G, (N.map (quotientProj U).toMonoidHom).IsComplement'
      (H.map (quotientProj U).toMonoidHom)) : N.IsComplement' H := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · apply Subgroup.disjoint_def.mpr
    intro x hx hy
    apply eq_of_forall_quotientProj_eq
    intro U
    rw [map_one]
    exact Subgroup.disjoint_def.mp (h U).disjoint
      (Subgroup.mem_map_of_mem _ hx) (Subgroup.mem_map_of_mem _ hy)
  · refine Set.eq_univ_iff_forall.mpr fun g ↦
      (mem_closed_iff_forall_openNormal_quotient (hN.mul_right_of_isCompact hH.isCompact)).mpr ?_
    intro U
    obtain ⟨⟨a, b⟩, hab⟩ := (h U).2 (quotientProj U g)
    obtain ⟨x, hx, hxa⟩ := a.property
    obtain ⟨y, hy, hyb⟩ := b.property
    refine ⟨x * y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    change (quotientProj U).toMonoidHom (x * y) = _
    rw [map_mul, hxa, hyb]
    exact hab

/-- Closed Hall subgroups for complementary sets of primes form an exact
factorization, without either subgroup having to be normal. -/
theorem IsProfiniteHall.isComplement [T2Space G] (hN : IsProfiniteHall σ N)
    (hH : IsProfiniteHall σᶜ H) : N.IsComplement' H :=
  isComplement_of_quotients hN.isClosed hH.isClosed fun U ↦
    ((isProfiniteHall_iff hN.isClosed).mp hN U).isComplement
      ((isProfiniteHall_iff hH.isClosed).mp hH U)

/-- **Ribes–Zalesskii, Theorem 2.3.15 (existence).** A closed normal
Hall subgroup has a closed complement for the complementary prime set. -/
theorem IsProfiniteHall.exists_complement [T2Space G] [hn : N.Normal]
    (hN : IsProfiniteHall σ N) :
    ∃ H : Subgroup G, IsProfiniteHall σᶜ H ∧ N.IsComplement' H := by
  have hex (U : OpenNormalSubgroup G) :
      ∃ H : Subgroup (G ⧸ (U : Subgroup G)), IsFiniteHall σᶜ H := by
    have := hn.map (quotientProj U).toMonoidHom (quotientProj_surjective U)
    exact ((isProfiniteHall_iff hN.isClosed).mp hN U).exists_complementary_hall
  obtain ⟨H, hc, hm⟩ := exists_closed_subgroup_of_finite_images
    (G := G) (fun _ H ↦ IsFiniteHall σᶜ H) hex
      (fun {U V} e {_} h ↦ h.map _ (transition_surjective (U := U) (V := V) e))
  have hh := (isProfiniteHall_iff hc).mpr hm
  exact ⟨H, hh, hN.isComplement hh⟩

end ProCGroups
