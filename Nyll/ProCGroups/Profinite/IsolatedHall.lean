/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallRestriction
public import Nyll.ProCGroups.Profinite.FrattiniArgument
public import Nyll.ProCGroups.GroupTheory.IsolatedSubgroup

/-!
# Isolated Hall subgroups are finite

If a closed normal subgroup meets the isolated Hall subgroup
nontrivially, apply the Frattini argument to a nontrivial Sylow
subgroup of the intersection. The normal subgroup and the isolated
subgroup must then generate the ambient group.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {H N : Subgroup G} {σ : Set ℕ}

/-- A nontrivial pro-σ group has a nontrivial Sylow subgroup for
some prime in σ. -/
theorem exists_nontrivial_sylow [Nontrivial G]
    (h : HasOpenNormalBasisInClass (sigmaGroup σ) G) :
    ∃ p ∈ σ, p.Prime ∧ ∃ P : Subgroup G, IsProfiniteSylow p P ∧ P ≠ ⊥ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨U, hu⟩ := not_forall.mp (mt eq_of_forall_quotientProj_eq hg)
  have : Nontrivial (G ⧸ (U : Subgroup G)) := ⟨_, _, hu⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show 1 < Nat.card (G ⧸ (U : Subgroup G)) from Finite.one_lt_card).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := exists_profiniteSylow G p
  obtain ⟨S, he⟩ := (isProfiniteSylow_iff hP.isClosed).mp hP U
  refine ⟨p, ?_, hp, P, hP, fun hb ↦ S.ne_bot_of_dvd_card hd ?_⟩
  · by_contra hn
    exact (h.quotient_mem (sigmaGroup_formation σ) U).2 p hp hn hd
  · rwa [hb, Subgroup.map_bot] at he

/-- A proper normal quotient cannot kill a nonidentity element of an
isolated Hall subgroup unless that subgroup surjects onto the quotient. -/
theorem IsIsolatedSubgroup.sup_eq_top_of_not_disjoint [N.Normal]
    (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (hn : IsClosed (N : Set G)) (hd : ¬ Disjoint N H) : N ⊔ H = ⊤ := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hn.isCompact
  let D := H.subgroupOf N
  have hD : IsProfiniteHall σ D := hh.restrict_normal hn
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isClosed.isCompact
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr fun he ↦ hd (by
    apply disjoint_def.mpr
    intro x hx hx'
    exact congrArg Subtype.val (show (⟨x, hx⟩ : N) = 1 from
      mem_bot.mp (he ▸ (show (⟨x, hx⟩ : N) ∈ D from hx'))))
  obtain ⟨p, hp, hpr, P, hP, hPne⟩ := exists_nontrivial_sylow hD.proSigma
  have : Fact p.Prime := ⟨hpr⟩
  have hS : IsProfiniteSylow p (P.map D.subtype) := hD.trans hP (Set.singleton_subset_iff.mpr hp)
  let T := (P.map D.subtype).map N.subtype
  have hT : T ≠ ⊥ := by
    unfold T
    rw [Ne, map_eq_bot_iff_of_injective _ N.subtype_injective,
      map_eq_bot_iff_of_injective _ D.subtype_injective]
    exact hPne
  have hle : T ≤ H := by
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
    exact x.property
  have ha : normalizer (T : Set G) ≤ H := by
    obtain ⟨t, ht⟩ := ne_bot_iff_exists_ne_one.mp hT
    exact fun g hg ↦ h.conjugator (hle t.property)
      (fun he ↦ ht (Subtype.ext he)) (hle ((mem_normalizer_iff.mp hg _).mp t.property))
  exact top_unique (hS.frattini_argument.2.ge.trans (sup_le_sup le_rfl ha))

/-- **Ribes–Zalesskii, Lemma 4.6.4(a).** Every closed isolated Hall
subgroup of a profinite group is finite. -/
theorem IsIsolatedSubgroup.finite_of_hall (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) : Finite H := by
  obtain ⟨x, hx⟩ := not_forall.mp (show ¬∀ x, x ∈ H from
    fun he ↦ h.ne_top (top_unique fun x _ ↦ he x))
  obtain ⟨U, hu⟩ := not_forall.mp (mt
    (mem_closed_iff_forall_openNormal_quotient hh.isClosed).mpr hx)
  let N : Subgroup G := U
  have hd : Disjoint N H := by
    by_contra he
    have ht := h.sup_eq_top_of_not_disjoint hh U.toOpenSubgroup.isClosed he
    obtain ⟨n, hn, a, ha, rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ N ⊔ H from ht.symm ▸ mem_top x)
    apply hu
    refine ⟨a, ha, ?_⟩
    rw [map_mul, show QuotientGroup.mk' (U : Subgroup G) n = 1 from
      (QuotientGroup.eq_one_iff n).mpr hn, one_mul]
  let f := (QuotientGroup.mk' N).comp H.subtype
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    exact bot_unique fun a ha ↦ Subtype.ext
      (disjoint_def.mp hd ((QuotientGroup.eq_one_iff _).mp ha) a.property)
  exact Finite.of_injective f hf

end ProCGroups
