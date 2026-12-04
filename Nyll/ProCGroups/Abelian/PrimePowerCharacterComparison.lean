/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Abelian.PrimaryDetection
public import Nyll.ProCGroups.Abelian.PrimePowerCharacters
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel

/-!
# Comparing topological abelianizations by finite cyclic characters

On a surjection, equality of the finite prime-power character counts makes
precomposition surjective. These characters detect the kernel on the actual
topological abelianizations.
-/

@[expose] public section

noncomputable section

open ProCGroups.ProC

namespace ProCGroups.Abelian

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- A surjection with matching finite counts of prime-power cyclic characters
is injective on the full topological abelianizations. -/
theorem injective_abelianizationMap_of_primePowerCharacter_counts
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      let C := Multiplicative (ZMod (p ^ n))
      Nat.card (G →ₜ* C) = Nat.card (H →ₜ* C) ∧ Nat.card (G →ₜ* C) ≠ 0) :
    Function.Injective (TopologicalAbelianization.map f) := by
  apply (TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator f hf).mpr
  intro g hg
  apply TopologicalAbelianization.mk_eq_one_iff.mp
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  apply eq_one_of_forall_primaryQuotient
  intro p hp
  by_contra hn
  obtain ⟨n, _, χ, hχ⟩ := exists_primePower_character_proP
    (AbelianProPQuotient.hasOpenNormalBasisInClass p G) hn
  let C := Multiplicative (ZMod (p ^ n))
  let precompose : (H →ₜ* C) → (G →ₜ* C) := fun ψ => ψ.comp f
  have hpre : Function.Injective precompose := by
    intro ψ₁ ψ₂ h
    ext y
    obtain ⟨x, rfl⟩ := hf y
    exact DFunLike.congr_fun h x
  have : Finite (G →ₜ* C) := Nat.finite_of_card_ne_zero (hcard p n).2
  have hsurj : Function.Surjective precompose :=
    (hpre.bijective_of_nat_card_le (hcard p n).1.le).2
  obtain ⟨ψ, hψ⟩ := hsurj (χ.comp (AbelianProPQuotient.mk p G))
  apply hχ
  change (χ.comp (AbelianProPQuotient.mk p G)) g = 1
  rw [← hψ]
  change ψ (f g) = 1
  rw [show f g = 1 from hg, map_one]

end ProCGroups.Abelian
