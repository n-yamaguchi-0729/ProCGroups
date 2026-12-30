/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.GroupTheory.IsolatedSubgroup
public import Nyll.ProCGroups.FiniteGroups.HallComplements
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Isolated subgroups of finite groups are Hall

For each prime divisor of the order of the isolated subgroup, a
Sylow subgroup of it has a unique fixed point on the coset space.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup MulAction

variable {G : Type*} [Group G] {H : Subgroup G}

/-- A nontrivial subgroup fixes precisely one coset of its isolated overgroup. -/
theorem fixed_coset_eq (h : IsIsolatedSubgroup H) {P : Subgroup H} (hp : P ≠ ⊥)
    {x : G ⧸ H} (hx : x ∈ fixedPoints P (G ⧸ H)) : x = QuotientGroup.mk 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let o : G ⧸ H := QuotientGroup.mk 1
  have he : (QuotientGroup.mk g : G ⧸ H) = g • o := by
    change _ = QuotientGroup.mk (g * 1)
    rw [mul_one]
  by_cases hg : g ∈ H
  · rw [he]
    exact mem_stabilizer_iff.mp ((stabilizer_quotient H).symm ▸ hg :
      g ∈ stabilizer G o)
  exfalso
  apply hp
  apply bot_unique
  intro a ha
  have ht : a.val ∈ stabilizer G (g • o) := mem_stabilizer_iff.mpr (by
    rw [← he]
    exact hx ⟨a, ha⟩)
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient] at ht
  exact Subtype.ext (disjoint_def.mp (h.disjoint_map hg) a.property ht)

variable [Finite G]

/-- **Ribes–Zalesskii, Theorem 4.6.1(a).** The order and index of
an isolated subgroup in a finite group are coprime. -/
theorem coprime (h : IsIsolatedSubgroup H) : (Nat.card H).Coprime H.index := by
  apply Nat.coprime_of_dvd
  intro p hp hd hi
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p H := default
  have ho : QuotientGroup.mk 1 ∈ fixedPoints P.toSubgroup (G ⧸ H) := by
    intro a
    exact mem_stabilizer_iff.mp ((stabilizer_quotient H).symm ▸ a.val.property :
      a.val.val ∈ stabilizer G (QuotientGroup.mk 1 : G ⧸ H))
  obtain ⟨x, hx, hne⟩ := P.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (G ⧸ H) hi ho
  exact hne (h.fixed_coset_eq (P.ne_bot_of_dvd_card hd) hx).symm

/-- A finite isolated subgroup is Hall for the prime divisors of its order. -/
theorem isFiniteHall (h : IsIsolatedSubgroup H) : IsFiniteHall {p | p ∣ Nat.card H} H := by
  refine ⟨fun _ _ hn hd ↦ hn hd, fun p hp hn hi ↦ ?_⟩
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h.coprime (not_not.mp hn) hi)

end ProCGroups.IsIsolatedSubgroup
