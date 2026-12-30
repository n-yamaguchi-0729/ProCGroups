/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SupersolvableNormal
public import Nyll.ProCGroups.FiniteGroups.NormalHall
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Normal p-complements in a supersolvable group

Take any subgroup contained in all normal subgroups of index less than
`p`. It acts trivially on normal factors of order `p`, since the group of
automorphisms of such a factor has order `p - 1`. Along the cyclic normal
series the only kernels to consider thus have order prime to `p` or are
central p-groups. Both cases preserve existence of a normal p-complement.
-/

@[expose] public section

namespace ProCGroups

open Subgroup FiniteGroupClass

universe u

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]
  {B A : Subgroup G}

/-- Every subgroup invisible to normal quotients of order less than
`p` centralizes all normal subgroups of order `p`. -/
theorem centralizes_prime_order_of_small_quotients [A.Normal] (ha : Nat.card A = p)
    (hb : ∀ N : Subgroup G, N.Normal → N.index < p → B ≤ N) :
    B ≤ centralizer (A : Set G) := by
  have : IsCyclic A := isCyclic_of_prime_card ha
  let f : G →* MulAut A := MulAut.conjNormal
  have hindex : f.ker.index < p := by
    rw [index_ker]
    apply lt_of_le_of_lt (Nat.card_le_card_of_injective f.range.subtype f.range.subtype_injective)
    rw [IsCyclic.card_mulAut, ha, Nat.totient_prime hp.out]
    exact Nat.sub_lt hp.out.pos Nat.zero_lt_one
  intro b h
  have he : f b = 1 := hb _ inferInstance hindex h
  intro a ha'
  have hc : b * a * b⁻¹ = a :=
    congrArg (fun e : MulAut A ↦ (e (⟨a, ha'⟩ : A)).val) he
  exact (mul_inv_eq_iff_eq_mul.mp hc).symm

private theorem exists_normal_complement_of_small_quotients_aux (p : ℕ) [Fact p.Prime]
    (n : ℕ) (G : Type u) [Group G] [Finite G] (hn : Nat.card G = n)
    (hG : IsSupersolvable G) (B : Subgroup G)
    (hB : ∀ N : Subgroup G, N.Normal → N.index < p → B ≤ N) :
    ∃ K : Subgroup B, K.Normal ∧ IsFiniteHall {p}ᶜ K := by
  induction n using Nat.strongRecOn generalizing G with
  | ind n ih =>
    cases subsingleton_or_nontrivial G with
    | inl hs =>
      refine ⟨⊤, inferInstance, ?_, ?_⟩
      · rw [card_top, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
        exact fun _ hq _ hd ↦ hq.ne_one (Nat.dvd_one.mp hd)
      · rw [index_top]
        exact fun _ hq _ hd ↦ hq.ne_one (Nat.dvd_one.mp hd)
    | inr _ =>
      obtain ⟨A, hA, ha⟩ := hG.exists_normal_prime
      let q := QuotientGroup.mk' A
      have hq := QuotientGroup.mk'_surjective A
      have hlt : Nat.card (G ⧸ A) < n := by
        rw [← hn, ← A.index_eq_card, ← A.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) ha.one_lt
      have hB' (N : Subgroup (G ⧸ A)) (hN : N.Normal) (hi : N.index < p) : B.map q ≤ N := by
        apply map_le_iff_le_comap.mpr
        exact hB _ (hN.comap q) ((N.index_comap_of_surjective hq).trans_lt hi)
      obtain ⟨K, hK, hk⟩ := ih _ hlt _ rfl (hG.of_surjective hq) (B.map q) hB'
      let f := q.subgroupMap B
      have hf : Function.Surjective f := q.subgroupMap_surjective B
      have hker : ∀ x : B, x ∈ f.ker → x.val ∈ A := fun x hx ↦
        (QuotientGroup.eq_one_iff x.val).mp (congrArg Subtype.val (show f x = 1 from hx))
      have hd : Nat.card f.ker ∣ Nat.card A := by
        rw [← card_map_of_injective (K := f.ker) B.subtype_injective]
        exact card_dvd_of_le (by rintro _ ⟨x, hx, rfl⟩; exact hker x hx)
      by_cases he : Nat.card A = p
      · have hc := centralizes_prime_order_of_small_quotients he hB
        have hz : f.ker ≤ center B := by
          intro a ha'
          exact mem_center_iff.mpr fun b ↦
            Subtype.ext ((hc b.property a.val (hker a ha')).symm)
        have hs : IsSigmaNumber ({p}ᶜ : Set ℕ)ᶜ (Nat.card f.ker) := by
          rw [compl_compl]
          apply IsSigmaNumber.of_dvd _ hd
          rw [he]
          exact fun r hr hr' hd' ↦ hr' (((Fact.out : p.Prime).dvd_iff_eq hr.ne_one).mp hd').symm
        obtain ⟨L, hl, hh, _⟩ := hk.exists_normal_lift hf hs hz
        exact ⟨L, hl, hh⟩
      · have hs : IsSigmaNumber {p}ᶜ (Nat.card f.ker) := by
          apply IsSigmaNumber.of_dvd _ hd
          exact fun r hr hr' hd' ↦ hr' (fun h ↦ he
            (((ha.dvd_iff_eq hr.ne_one).mp hd').trans h))
        exact ⟨K.comap f, inferInstance, hk.comap hf hs⟩

/-- A subgroup of a finite supersolvable group lying in all normal
subgroups of index strictly less than `p` admits a normal p-complement. -/
theorem IsSupersolvable.exists_normal_complement_of_small_quotients (hG : IsSupersolvable G)
    (hB : ∀ N : Subgroup G, N.Normal → N.index < p → B ≤ N) :
    ∃ K : Subgroup B, K.Normal ∧ IsFiniteHall {p}ᶜ K :=
  exists_normal_complement_of_small_quotients_aux p _ G rfl hG B hB

end ProCGroups
