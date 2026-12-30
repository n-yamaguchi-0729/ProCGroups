/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Groups with at most one subgroup of order p

The elementwise condition is inherited by subgroups. In an abelian
p-group it forces every maximal subgroup to be the power subgroup.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup

/-- For prime `p`, any element of order `p` generates the entire set
of p-th roots of unity, including the identity. -/
def HasCyclicPrimeTorsion (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ a b : G, a ^ p = 1 → b ^ p = 1 → b ≠ 1 → a ∈ zpowers b

variable {G P : Type*} [Group G] [Group P] {p : ℕ}

namespace HasCyclicPrimeTorsion

/-- Uniqueness of subgroups of order p is inherited by subgroups. -/
theorem of_injective (h : HasCyclicPrimeTorsion p G) (f : P →* G)
    (hf : Function.Injective f) : HasCyclicPrimeTorsion p P := by
  intro a b ha hb hne
  obtain ⟨n, hn⟩ := h (f a) (f b) (by rw [← map_pow, ha, map_one])
    (by rw [← map_pow, hb, map_one]) (fun he ↦ hne (hf (he.trans (map_one _).symm)))
  exact ⟨n, hf ((map_zpow f b n).trans hn)⟩

variable [hp : Fact p.Prime]

/-- Uniqueness in terms of subgroups, with existence when the prime
divides the group order. -/
theorem existsUnique_subgroup [Finite P] (h : HasCyclicPrimeTorsion p P)
    (hd : p ∣ Nat.card P) : ∃! L : Subgroup P, Nat.card L = p := by
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : Nat.card (zpowers b) = p := (Nat.card_zpowers _).trans hb
  refine ⟨zpowers b, he, fun L hL ↦ eq_of_le_of_card_ge ?_ (he.trans hL.symm).le⟩
  intro a ha
  obtain ⟨hbp, hne⟩ := orderOf_eq_prime_iff.mp hb
  have ha' : (⟨a, ha⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
  rw [hL] at ha'
  exact h a b (congrArg Subtype.val ha') hbp hne

/-- In an abelian finite p-group with a unique subgroup of order p,
any maximal proper subgroup is the subgroup of p-th powers. -/
theorem coatom_eq_powers {A : Type*} [CommGroup A] [Finite A]
    (h : HasCyclicPrimeTorsion p A) (hA : IsPGroup p A) (M : Subgroup A) (hm : IsCoatom M) :
    M = (powMonoidHom (α := A) p).range := by
  have he := hA.isCoatom_iff_index_eq_prime.mp hm
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' p (he ▸ M.index_dvd_card : p ∣ Nat.card A)
  obtain ⟨hbp, hne⟩ := orderOf_eq_prime_iff.mp hb
  apply Eq.symm
  apply eq_of_index_dvd_index
  · rintro _ ⟨a, rfl⟩
    exact he ▸ M.pow_index_mem a
  · rw [index_range, he]
    exact (card_dvd_of_le (show (powMonoidHom (α := A) p).ker ≤ zpowers b from
      fun a ha ↦ h a b ha hbp hne)).trans ((Nat.card_zpowers b).trans hb).dvd

/-- An abelian finite p-group with at most one subgroup of order p
is cyclic. -/
theorem isCyclic [Finite P] [IsMulCommutative P]
    (h : HasCyclicPrimeTorsion p P) (hP : IsPGroup p P) : IsCyclic P := by
  let : CommGroup P := { mul_comm := fun _ _ ↦ mul_comm' _ _ }
  exact isCyclic_of_isCoatom_subsingleton fun M N hm hn ↦
    (h.coatom_eq_powers hP M hm).trans (h.coatom_eq_powers hP N hn).symm

end HasCyclicPrimeTorsion

end ProCGroups.FiniteGroups
