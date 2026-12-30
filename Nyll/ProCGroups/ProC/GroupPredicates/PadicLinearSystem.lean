/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.PadicGeneralLinear
public import Nyll.ProCGroups.InverseSystems.SeparatingQuotientLimits

/-!
# Inverse system of general linear groups over residue rings

Entrywise reduction modulo lower powers of p gives a surjective system
of finite groups. Reduction of p-adic matrices is a compatible family.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix InverseSystems

variable (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ) [Fact p.Prime]

/-- Transition homomorphism on the finite matrix groups. -/
noncomputable def residueMap {i j : ℕ} (h : i ≤ j) :
    GL n (ZMod (p ^ j)) →* GL n (ZMod (p ^ i)) :=
  GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ i)))

/-- Invertible matrices lift from any precision to all higher precisions. -/
theorem residueMap_surjective {i j : ℕ} (h : i ≤ j) :
    Function.Surjective (residueMap n p h) := by
  intro A
  obtain ⟨B, rfl⟩ := padicReduction_surjective n p i A
  exact ⟨padicReduction n p j B, map_padicReduction n p h B⟩

/-- The inverse system of matrix groups indexed by all residue exponents. -/
noncomputable def residueSystem : InverseSystem (I := ℕ) where
  X i := GL n (ZMod (p ^ i))
  topologicalSpace _ := inferInstance
  map := fun h ↦ residueMap n p h
  continuous_map := fun _ ↦ continuous_of_discreteTopology
  map_id := by
    intro i
    funext A
    obtain ⟨B, rfl⟩ := padicReduction_surjective n p i A
    exact map_padicReduction n p le_rfl B
  map_comp := by
    intro i j k h g
    funext A
    obtain ⟨B, rfl⟩ := padicReduction_surjective n p k A
    exact (congrArg (residueMap n p h) (map_padicReduction n p g B)).trans
      ((map_padicReduction n p h B).trans (map_padicReduction n p (h.trans g) B).symm)

/-- Matrix multiplication at a residue stage. -/
instance instGroupResidueSystem (i : ℕ) : Group ((residueSystem n p).X i) :=
  inferInstanceAs (Group (GL n (ZMod (p ^ i))))

/-- The residue stages are finite. -/
instance instFiniteResidueSystem (i : ℕ) : Finite ((residueSystem n p).X i) :=
  inferInstanceAs (Finite (GL n (ZMod (p ^ i))))

/-- The residue stages carry the discrete topology. -/
instance instDiscreteResidueSystem (i : ℕ) : DiscreteTopology ((residueSystem n p).X i) :=
  inferInstanceAs (DiscreteTopology (GL n (ZMod (p ^ i))))

/-- All transitions preserve group operations. -/
instance instGroupSystemResidueSystem : IsGroupSystem (residueSystem n p) where
  map_one := fun h ↦ map_one (residueMap n p h)
  map_mul := fun h ↦ map_mul (residueMap n p h)
  map_inv := fun h ↦ map_inv (residueMap n p h)

/-- Compatibility of simultaneous reduction to all powers of p. -/
theorem compatible_padicReduction :
    (residueSystem n p).CompatibleMaps (fun i ↦ padicReduction n p i) :=
  fun _ _ h ↦ funext (map_padicReduction n p h)

/-- **Ribes–Zalesskii, Exercise 2.1.9(2).** The p-adic general linear group
is the inverse limit of the finite general linear groups. -/
noncomputable def padicInverseLimitEquiv :
    GL n ℤ_[p] ≃ₜ* (residueSystem n p).inverseLimit :=
  (residueSystem n p).equivOfSeparating (fun i ↦ padicReduction n p i)
    (compatible_padicReduction n p) (padicReduction_surjective n p)
    (fun _ ↦ eq_one_of_forall_padicReduction n p)

/-- The comparison recovers the original homomorphism at every precision. -/
theorem projection_padicInverseLimitEquiv (i : ℕ) (A : GL n ℤ_[p]) :
    (residueSystem n p).projection i (padicInverseLimitEquiv n p A) =
      padicReduction n p i A :=
  rfl

end ProCGroups.GeneralLinear
