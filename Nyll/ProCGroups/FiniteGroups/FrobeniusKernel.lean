/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Complement
public import Nyll.ProCGroups.FiniteGroups.FrobeniusCharacter

/-!
# Frobenius' normal complement theorem

Irreducible characters separate the nonidentity elements of the
complement. Their extensions have kernels containing the Frobenius
kernel set, so that this set is closed under multiplication. Applying
the averaging identity to the regular character gives its size.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroups Representation

variable {G : Type*} [Group G] {H : Subgroup G}

namespace IsIsolatedSubgroup

/-- The candidate kernel of a finite Frobenius group is closed under multiplication. -/
theorem mul_mem_kernelSet [Finite G] (h : IsIsolatedSubgroup H)
    {x y : G} (hx : x ∈ frobeniusKernelSet H) (hy : y ∈ frobeniusKernelSet H) :
    x * y ∈ frobeniusKernelSet H := by
  let : Fintype G := Fintype.ofFinite G
  intro a ha
  by_contra hn
  let z : H := ⟨_, ha⟩
  have hz : z ≠ 1 := by
    intro he
    exact hn ((MulAut.conj a).injective ((show MulAut.conj a (x * y) = 1 from
      congrArg Subtype.val he).trans (map_one _).symm))
  obtain ⟨χ, hχ, hne⟩ := exists_irreducible_separating hz
  obtain ⟨V, _, _, _, ρ, _, he⟩ := hχ.frobeniusExtension h
  have hc : ∀ x g, χ (g * x * g⁻¹) = χ x := by
    obtain ⟨W, _, _, _, σ, _, rfl⟩ := hχ
    exact σ.char_conj
  have hr := frobeniusExtension.restrict _ h hc
  apply hne
  rw [← congrFun hr z, ← congrFun hr 1, ← he]
  change ρ.character (a * (x * y) * a⁻¹) = ρ.character 1
  rw [char_conj, character, character, map_mul, trivial_on_frobeniusKernelSet h he hx,
    trivial_on_frobeniusKernelSet h he hy, one_mul, map_one ρ]

variable [Finite G]

/-- The normal kernel attached to a finite isolated subgroup. -/
def kernel (h : IsIsolatedSubgroup H) : Subgroup G where
  carrier := frobeniusKernelSet H
  one_mem' := one_mem_frobeniusKernelSet H
  mul_mem' := h.mul_mem_kernelSet
  inv_mem' := inv_mem_frobeniusKernelSet

/-- Conjugation invariance makes this a normal subgroup. -/
instance kernel_normal (h : IsIsolatedSubgroup H) : h.kernel.Normal :=
  ⟨fun _ hx a ↦ conj_mem_frobeniusKernelSet hx a⟩

/-- The Frobenius kernel meets the isolated subgroup trivially. -/
theorem disjoint_kernel (h : IsIsolatedSubgroup H) : Disjoint h.kernel H :=
  Subgroup.disjoint_def.mpr fun hx hy ↦ eq_one_of_mem_frobeniusKernelSet hx hy

private theorem regular_extension_zero [Fintype G] (h : IsIsolatedSubgroup H)
    {x : G} (hx : x ∉ h.kernel) : frobeniusExtension (leftRegular ℂ H).character x = 0 := by
  have hn : x ≠ 1 := fun he ↦ hx (he.symm ▸ h.kernel.one_mem)
  have hex : ∃ a : G, a * x * a⁻¹ ∈ H := by
    by_contra! he
    exact hx fun a ha ↦ (he a ha).elim
  obtain ⟨a, ha⟩ := hex
  let z : H := ⟨_, ha⟩
  have hz : z ≠ 1 := fun he ↦ hn ((MulAut.conj a).injective
    ((show MulAut.conj a x = 1 from congrArg Subtype.val he).trans (map_one _).symm))
  rw [← frobeniusExtension.conj_apply _ x a]
  exact (congrFun (frobeniusExtension.restrict _ h (leftRegular ℂ H).char_conj) z).trans
    (regular_character_eq_zero hz)

/-- The degree of the extended regular character gives the order
formula for the kernel. -/
theorem card_kernel_mul_card (h : IsIsolatedSubgroup H) :
    Nat.card h.kernel * Nat.card H = Nat.card G := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  let : Fintype h.kernel := Fintype.ofFinite h.kernel
  let f := frobeniusExtension (leftRegular ℂ H).character
  have he : characterPairing f 1 = 1 := by
    unfold f
    rw [frobeniusExtension.average, characterPairing.comm,
      characterPairing.regular, Pi.one_apply]
  have hs : (∑ a : h.kernel, (Nat.card H : ℂ)) = ∑ x : G, f x := by
    apply Fintype.sum_of_injective h.kernel.subtype h.kernel.subtype_injective
    · intro x hx
      exact h.regular_extension_zero (fun h' ↦ hx ⟨⟨x, h'⟩, rfl⟩)
    · intro a
      exact ((frobeniusExtension.kernelSet _ a.property).trans
        (regular_character_one H)).symm
  simp only [characterPairing, Pi.one_apply, mul_one, ← hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul] at he
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul]
  have hp := congrArg ((Nat.card G : ℂ) * ·) he
  rwa [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_one] at hp

/-- **Frobenius' theorem**, Ribes–Zalesskii, Theorem 4.6.1(c).
A finite isolated subgroup has a normal complement consisting of
the identity and the elements outside its conjugates. -/
theorem kernel_isComplement (h : IsIsolatedSubgroup H) : h.kernel.IsComplement' H :=
  Subgroup.isComplement'_of_card_mul_and_disjoint h.card_kernel_mul_card h.disjoint_kernel

end IsIsolatedSubgroup

end ProCGroups
