/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ClassInduction

/-!
# Class functions on a Frobenius group

The extension agrees with the original class function on the isolated
subgroup and takes its value at the identity everywhere on the candidate
kernel. Frobenius reciprocity shows that it preserves the pairing.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open scoped ComplexConjugate

universe u

variable {G : Type u} [Group G] [Fintype G] {H : Subgroup G}

/-- Extend a class function from an isolated subgroup, correcting
the degree of its induced function by the trivial character. -/
noncomputable def frobeniusExtension (f : H → ℂ) : G → ℂ :=
  f 1 • 1 + inducedClass (f - f 1 • 1)

namespace frobeniusExtension

variable (f : H → ℂ)

/-- The extension is constant on conjugacy classes. -/
theorem conj_apply (x a : G) :
    frobeniusExtension f (a * x * a⁻¹) = frobeniusExtension f x := by
  simp only [frobeniusExtension, Pi.add_apply, Pi.smul_apply, Pi.one_apply, inducedClass_conj]

/-- The extension takes its degree on the candidate kernel. -/
theorem kernelSet {x : G} (hx : x ∈ frobeniusKernelSet H) :
    frobeniusExtension f x = f 1 := by
  have he : (f - f 1 • 1) (1 : H) = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sub_self]
  rw [frobeniusExtension, Pi.add_apply, inducedClass_kernelSet he hx,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_zero]

/-- Restriction of the extension to the isolated subgroup. -/
theorem restrict (h : IsIsolatedSubgroup H) (hc : ∀ x a, f (a * x * a⁻¹) = f x) :
    frobeniusExtension f ∘ H.subtype = f := by
  have he : (f - f 1 • 1) (1 : H) = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sub_self]
  have hd (x a : H) : (f - f 1 • 1) (a * x * a⁻¹) = (f - f 1 • 1) x := by
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, hc]
  funext x
  change (f 1 • (1 : G → ℂ)) x.val + inducedClass _ x.val = f x
  rw [inducedClass_restrict h he hd, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.one_apply, Pi.one_apply, add_sub_cancel]

/-- Compatibility with conjugation of values under inversion of arguments. -/
theorem inv (h : IsIsolatedSubgroup H) (hc : ∀ x a, f (a * x * a⁻¹) = f x)
    (hi : ∀ x, f x⁻¹ = conj (f x)) (g : G) :
    frobeniusExtension f g⁻¹ = conj (frobeniusExtension f g) := by
  by_cases hg : g ∈ frobeniusKernelSet H
  · rw [kernelSet _ hg, kernelSet _ (inv_mem_frobeniusKernelSet hg), ← hi, inv_one]
  have he : ∃ a : G, a * g * a⁻¹ ∈ H := by
    by_contra! hn
    exact hg fun a ha ↦ (hn a ha).elim
  obtain ⟨a, ha⟩ := he
  let y : H := ⟨_, ha⟩
  rw [← conj_apply f g a, ← conj_apply f g⁻¹ a]
  have hi' : a * g⁻¹ * a⁻¹ = H.subtype y⁻¹ := (map_inv (MulAut.conj a) g)
  rw [hi', show a * g * a⁻¹ = H.subtype y from rfl]
  change (frobeniusExtension f ∘ H.subtype) y⁻¹ = conj ((frobeniusExtension f ∘ H.subtype) y)
  rw [restrict f h hc, hi]

variable [Fintype H]

/-- Pairing the extension with an arbitrary class function. -/
theorem pairing (ψ : G → ℂ) (hc : ∀ x a, ψ (a * x * a⁻¹) = ψ x) :
    characterPairing (frobeniusExtension f) ψ = f 1 * characterPairing 1 ψ +
      (characterPairing f (ψ ∘ H.subtype) - f 1 * characterPairing 1 (ψ ∘ H.subtype)) := by
  rw [frobeniusExtension, characterPairing.add, characterPairing.smul,
    characterPairing.inducedClass _ _ hc, characterPairing.sub, characterPairing.smul]

/-- Taking the average commutes with extension. -/
theorem average :
    characterPairing (frobeniusExtension f) 1 = characterPairing f 1 := by
  have he (K : Type u) [Group K] [Fintype K] : characterPairing (1 : K → ℂ) 1 = 1 := by
    simp only [characterPairing, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [pairing f 1 (fun _ _ ↦ rfl), show ((1 : G → ℂ) ∘ H.subtype) = 1 from rfl,
    he G, he H, add_sub_cancel]

/-- Extension of class functions from an isolated subgroup preserves
the normalized pairing. -/
theorem isometry (h : IsIsolatedSubgroup H)
    (ψ : H → ℂ) (hc : ∀ x a, ψ (a * x * a⁻¹) = ψ x) :
    characterPairing (frobeniusExtension f) (frobeniusExtension ψ) =
      characterPairing f ψ := by
  rw [pairing f _ (conj_apply ψ), characterPairing.comm 1, average, restrict ψ h hc,
    characterPairing.comm 1, add_sub_cancel]

end frobeniusExtension

end ProCGroups.FiniteGroups
