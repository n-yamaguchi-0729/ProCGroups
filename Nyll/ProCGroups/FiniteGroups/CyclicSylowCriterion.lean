/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.PrimePowerLifts

/-!
# Odd-order p-groups with a unique subgroup of order p

All elements of order p are central. The binomial correction shows that
a self-centralizing cyclic normal subgroup exhausts the group for odd p.
For p = 2 its fourth roots of unity already have the same centralizer.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup

variable {P : Type*} [Group P] {p : ℕ} {A B : Subgroup P}

/-- Inside a p-group, containment follows if membership is preserved
by taking p-th roots in the smaller subgroup. -/
theorem le_of_root_closed (hP : IsPGroup p P)
    (h : ∀ g ∈ B, g ^ p ∈ A → g ∈ A) : B ≤ A := by
  intro g hg
  obtain ⟨n, hn⟩ := hP g
  have hm : g ^ (p ^ n) ∈ A := hn ▸ A.one_mem
  clear hn
  induction n with
  | zero => simpa only [pow_zero, pow_one] using hm
  | succ n ih =>
    apply ih
    exact h _ (B.pow_mem hg _) (by rwa [← pow_mul, ← pow_succ])

namespace HasCyclicPrimeTorsion

variable [Finite P]

/-- A finite p-group with at most one subgroup of order p is cyclic
if p is odd. -/
theorem isCyclic_of_odd [hp : Fact p.Prime] (h : HasCyclicPrimeTorsion p P)
    (hP : IsPGroup p P) (ho : p ≠ 2) : IsCyclic P := by
  obtain ⟨A, hn, ha, hz⟩ := h.exists_selfCentralizing_cyclic hP
  have ht : (⊤ : Subgroup P) ≤ A := by
    apply le_of_root_closed hP
    intro g _ hg
    by_contra he
    obtain ⟨b, hb, c, _, hc, ht⟩ :=
      h.exists_adjusted_lift hP (show g ∉ centralizer (A : Set P) by rwa [hz]) hg
    obtain ⟨n, hn⟩ := hp.out.dvd_choose_self (k := 2) (by decide)
      (lt_of_le_of_ne hp.out.two_le (Ne.symm ho))
    rw [hn, pow_mul, hc, one_pow] at ht
    exact he ((A.mul_mem_cancel_left hb).mp (h.mem_of_pow_eq_one hP hz ht))
  rw [top_unique ht] at ha
  exact isCyclic_of_surjective _ (Subgroup.topEquiv (G := P)).surjective

/-- For a 2-group with a unique involution a cyclic self-centralizing
normal subgroup is the centralizer of its fourth roots of unity. -/
theorem centralizer_fourth_roots (h : HasCyclicPrimeTorsion 2 P)
    (hP : IsPGroup 2 P) [A.Normal] [IsCyclic A] (hz : centralizer (A : Set P) = A) :
    centralizer {x : P | x ∈ A ∧ x ^ 4 = 1} = A := by
  refine le_antisymm (le_of_root_closed hP ?_)
    (hz.ge.trans (centralizer_le (fun _ hx ↦ hx.1)))
  intro g hgc hg
  by_contra he
  have hg' : g ∉ centralizer (A : Set P) := by rwa [hz]
  obtain ⟨b, hb, c, hc, hc', ht⟩ := h.exists_adjusted_lift hP hg' hg
  rw [Nat.choose_self, pow_one] at ht
  have hcg : Commute c⁻¹ g := (show Commute g c from mem_center_iff.mp hc g).symm.inv_left
  obtain ⟨d, hd, hd'⟩ := exists_root_of_commute hP hg'
    (A.inv_mem (h.mem_of_pow_eq_one hP hz hc')) hcg
  have hd'' : d ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hd', inv_pow, hc', inv_one]
  have hdb : Commute d b := mem_centralizer_iff.mp (A.le_centralizer hb) _ hd
  have hdg : Commute d g := mem_centralizer_iff.mp hgc d ⟨hd, hd''⟩
  have h1 : (d * (b * g)) ^ 2 = 1 := by
    rw [(hdb.mul_right hdg).mul_pow, hd', ht, inv_mul_cancel]
  exact he ((A.mul_mem_cancel_left hb).mp
    ((A.mul_mem_cancel_left hd).mp (h.mem_of_pow_eq_one hP hz h1)))

end HasCyclicPrimeTorsion

end ProCGroups.FiniteGroups
