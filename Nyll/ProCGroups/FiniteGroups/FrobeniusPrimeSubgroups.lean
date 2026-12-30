/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FixedPointFreePGroup
public import Nyll.ProCGroups.FiniteGroups.UniquePrimeSubgroup
public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernel
public import Nyll.ProCGroups.FiniteGroups.IsolatedHall
public import Nyll.ProCGroups.GroupTheory.FrobeniusAction
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Prime-order subgroups in a finite Frobenius complement

Conjugation on the kernel is fixed-point-free. Restrict it to a
p-subgroup of the complement and compare each element of order p with
a single central element of order p.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open FiniteGroups _root_.Subgroup

variable {G P : Type*} [Group G] [Group P] [Finite G] {H : Subgroup G}

/-- A p-subgroup of an isolated subgroup of a finite group has at most
one subgroup of order p. -/
theorem hasCyclicPrimeTorsion (h : IsIsolatedSubgroup H)
    (f : P →* H) (hf : Function.Injective f) {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P) : HasCyclicPrimeTorsion p P := by
  intro a b ha hb hne
  have : Finite P := Finite.of_injective f hf
  have : Nontrivial P := ⟨b, 1, hne⟩
  have : Nontrivial (center P) := hP.center_nontrivial
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p
    ((hP.to_subgroup (center P)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨htp, ht'⟩ := orderOf_eq_prime_iff.mp ht
  have ht₀ : t.val ≠ 1 := fun he ↦ ht' (Subtype.ext he)
  have ht₁ : t.val ^ p = 1 := congrArg Subtype.val htp
  have : Nontrivial h.kernel := h.kernel.nontrivial_iff_ne_bot.mpr (by
    have hc := h.kernel_isComplement
    intro he
    rw [he] at hc
    exact h.ne_top (isComplement'_bot_left.mp hc))
  have hc : ¬ p ∣ Nat.card h.kernel := by
    rw [← h.kernel_isComplement.index_eq_card]
    exact h.isFiniteHall.2 p hp.out (fun hm ↦ hm
      (((hP.dvd_orderOf hne).trans (orderOf_dvd_natCard b)).trans
        (card_dvd_of_injective f hf)))
  let ρ : P →* MulAut h.kernel := MulAut.conjNormal.comp (H.subtype.comp f)
  have hρ : ∀ g : P, g ≠ 1 → ∀ k : h.kernel, ρ g k = k → k = 1 := by
    intro g hg k he
    have hne' : (f g).val ≠ 1 := fun he' ↦ hg
      (hf ((show f g = 1 from Subtype.ext he').trans (map_one f).symm))
    apply Subtype.ext
    exact h.fixedPointFree h.disjoint_kernel _ (f g).property hne' _ k.property
      (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he))
  have hm := mem_zpowers_of_coprime_action ρ hP hc hρ ht₁ hb hne
    (show Commute t.val b from (mem_center_iff.mp t.property b).symm)
  exact (zpowers_le.mpr hm) (mem_zpowers_of_coprime_action ρ hP hc hρ ha ht₁ ht₀
    (mem_center_iff.mp t.property a))

/-- **Ribes–Zalesskii, Theorem 4.6.1.** Every abelian subgroup of a
finite Frobenius complement is cyclic. -/
theorem isCyclic_of_commutative (h : IsIsolatedSubgroup H) [IsMulCommutative P]
    (f : P →* H) (hf : Function.Injective f) : IsCyclic P := by
  have : Finite P := Finite.of_injective f hf
  let : CommGroup P := { mul_comm := fun _ _ ↦ mul_comm' _ _ }
  have : IsZGroup P := by
    constructor
    intro p hp S
    have : Fact p.Prime := ⟨hp⟩
    exact (h.hasCyclicPrimeTorsion (f.comp S.toSubgroup.subtype)
      (hf.comp S.toSubgroup.subtype_injective) S.isPGroup).isCyclic S.isPGroup
  infer_instance

end ProCGroups.IsIsolatedSubgroup
