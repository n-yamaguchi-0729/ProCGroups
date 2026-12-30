/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CoprimeCharacter
public import Nyll.ProCGroups.FiniteGroups.PrimeDegreeAvoidance
public import Mathlib.GroupTheory.Solvable

/-!
# Burnside's conjugacy class theorem

A nonidentity element of a finite simple group whose conjugacy class
has prime-power cardinality is central. This uses a nontrivial character
of degree prime to the given prime which is nonzero at that element.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module _root_.Subgroup

universe u

variable {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]

/-- A nontrivial irreducible character of a finite simple group has
a faithful representation. -/
theorem faithful_of_simple {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] (hne : ρ.character ≠ 1) :
    Function.Injective ρ := by
  let : Fintype G := Fintype.ofFinite G
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right fun he ↦ ?_
  have hρ := MonoidHom.ker_eq_top_iff.mp he
  have hc : ρ.character = ρ.character 1 • (1 : G → ℂ) := by
    funext x
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact congrArg (LinearMap.trace ℂ V) (by rw [hρ]; rfl)
  have hi : IsIrreducibleCharacter ρ.character := ⟨V, inferInstance, inferInstance, inferInstance,
    ρ, inferInstance, rfl⟩
  have hz := hi.pairing_eq_zero isIrreducibleCharacter_one hne
  have ht := (isIrreducibleCharacter_one (G := G)).pairing_self
  rw [hc, characterPairing.smul, ht, mul_one] at hz
  exact hi.degree_pos.ne' (by rw [hz, Complex.zero_re])

/-- **Burnside's class theorem.** A nonabelian finite simple group
has no nonidentity conjugacy class of prime-power size. -/
theorem commutative_of_prime_power_class {p n : ℕ} (hp : p.Prime)
    {g : G} (hg : g ≠ 1) (hd : (centralizer {g}).index ∣ p ^ n) :
    IsMulCommutative G := by
  obtain ⟨V, _, _, _, ρ, hρ, hne, hdeg, hv⟩ := exists_irreducible_prime_to hp hg
  have hc := ((hp.coprime_iff_not_dvd.mpr hdeg).pow_left n).symm.coprime_dvd_right hd
  have hm : g ∈ center G := by
    apply mem_center_iff.mpr
    intro x
    apply faithful_of_simple ρ hne
    rw [map_mul, map_mul, scalar_of_coprime_class ρ g hc hv, Algebra.commutes]
  have hz := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_left
    (fun h ↦ hg (show g ∈ (⊥ : Subgroup G) from h ▸ hm))
  exact isMulCommutative_iff.mpr fun x y ↦
    mem_center_iff.mp (show y ∈ center G from hz.symm ▸ mem_top y) x

end ProCGroups.FiniteGroups
