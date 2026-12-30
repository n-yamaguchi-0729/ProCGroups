/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Mathlib.GroupTheory.Sylow

/-!
# Hall subgroups of finite groups

We use the same sets of natural numbers and the same prime-support predicate
as the pro-Σ construction. Membership of nonprimes in the set is irrelevant.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass

variable {σ : Set ℕ} {G : Type*} [Group G] {H K : Subgroup G}

/-- Numbers supported on complementary sets of primes are relatively prime. -/
theorem FiniteGroupClass.IsSigmaNumber.coprime_compl {m n : ℕ}
    (hm : IsSigmaNumber σ m) (hn : IsSigmaNumber σᶜ n) : m.Coprime n := by
  by_contra h
  obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hn p hp (fun hps ↦ hm p hp hps hpm) hpn

/-- The finite Hall condition for the prime set `σ`. -/
def IsFiniteHall (σ : Set ℕ) [Finite G] (H : Subgroup G) : Prop :=
  IsSigmaNumber σ (Nat.card H) ∧ IsSigmaNumber σᶜ H.index

/-- The two finite assertions needed for Hall's theorem in an inverse limit.
Containment includes existence by taking the trivial subgroup. -/
structure HasFiniteHallTheory (σ : Set ℕ) (G : Type*) [Group G] [Finite G] : Prop where
  /-- Every σ-subgroup is contained in a Hall subgroup. -/
  exists_over : ∀ H : Subgroup G, IsSigmaNumber σ (Nat.card H) →
    ∃ K : Subgroup G, H ≤ K ∧ IsFiniteHall σ K
  /-- All Hall subgroups for this set of primes are conjugate. -/
  conjugate : ∀ H K : Subgroup G, IsFiniteHall σ H → IsFiniteHall σ K →
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

variable [Finite G]

/-- Hall subgroups pass to surjective images. -/
theorem IsFiniteHall.map {L : Type*} [Group L] [Finite L] (hH : IsFiniteHall σ H)
    (f : G →* L) (hf : Function.Surjective f) : IsFiniteHall σ (H.map f) :=
  ⟨hH.1.of_dvd (H.card_map_dvd f), hH.2.of_dvd (H.index_map_dvd hf)⟩

/-- A Hall subgroup cannot be enlarged inside a σ-subgroup. -/
theorem IsFiniteHall.eq_of_le (hH : IsFiniteHall σ H)
    (hK : IsSigmaNumber σ (Nat.card K)) (h : H ≤ K) : H = K := by
  apply le_antisymm h
  apply Subgroup.relIndex_eq_one.mp
  exact Nat.eq_one_of_dvd_one
    ((hK.coprime_compl hH.2).gcd_eq_one ▸
      Nat.dvd_gcd (H.relIndex_dvd_card K) (Subgroup.relIndex_dvd_index_of_le h))

/-- The singleton Hall condition recovers exactly the usual Sylow subgroups. -/
theorem isFiniteHall_singleton_iff {p : ℕ} [Fact p.Prime] :
    IsFiniteHall {p} H ↔ ∃ P : Sylow p G, P.toSubgroup = H := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := ((sigmaGroup_singleton_iff_pGroup p H).mp
      ⟨inferInstance, h.1⟩).2.exists_le_sylow
    exact ⟨P, (h.eq_of_le ((sigmaGroup_singleton_iff_pGroup p P).mpr
      ⟨inferInstance, P.isPGroup⟩).2 hP).symm⟩
  · rintro ⟨P, rfl⟩
    refine ⟨((sigmaGroup_singleton_iff_pGroup p P).mpr
      ⟨inferInstance, P.isPGroup⟩).2, ?_⟩
    intro q _ hq
    have : q = p := by simpa using hq
    subst q
    exact P.not_dvd_index

/-- Sylow's theorems supply the singleton case on every finite stage. -/
theorem hasFiniteHallTheory_singleton (p : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    [Finite G] : HasFiniteHallTheory {p} G where
  exists_over H h := by
    obtain ⟨P, hP⟩ := ((sigmaGroup_singleton_iff_pGroup p H).mp
      ⟨inferInstance, h⟩).2.exists_le_sylow
    exact ⟨P, hP, isFiniteHall_singleton_iff.mpr ⟨P, rfl⟩⟩
  conjugate H K hH hK := by
    obtain ⟨P, rfl⟩ := isFiniteHall_singleton_iff.mp hH
    obtain ⟨Q, rfl⟩ := isFiniteHall_singleton_iff.mp hK
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    exact ⟨g, congrArg Sylow.toSubgroup hg⟩

end ProCGroups
