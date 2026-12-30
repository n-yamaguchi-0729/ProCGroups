/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.PadicPowers

/-!
# Centralizers of actual p-adic powers

Commutation extends from integral to p-adic powers by continuity. For a unit exponent, the
original element is recovered by the inverse exponent, so its centralizer is unchanged.
-/

@[expose] public section

namespace ProCGroups.Completion

open ProCGroups.ProC

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)

/-- An element commuting with g commutes with every actual continuous p-adic power of g. -/
theorem commute_padicPowerHom_right (c g : G) (hcg : Commute c g) (q : ℤ_[p]) :
    Commute c (padicPowerHom p hG g (Multiplicative.ofAdd q)) := by
  have heq : (fun z : ℤ_[p] => c * padicPowerHom p hG g (Multiplicative.ofAdd z)) =
      fun z => padicPowerHom p hG g (Multiplicative.ofAdd z) * c := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      (continuous_const.mul ((padicPowerHom p hG g).continuous.comp continuous_ofAdd))
      (((padicPowerHom p hG g).continuous.comp continuous_ofAdd).mul continuous_const)
    funext n
    change c * padicPowerHom p hG g (Multiplicative.ofAdd (n : ℤ_[p])) =
      padicPowerHom p hG g (Multiplicative.ofAdd (n : ℤ_[p])) * c
    rw [padicPowerHom_int]
    exact (hcg.zpow_right n).eq
  exact congrFun heq q

/-- Raising to an actual p-adic unit power preserves the centralizer. -/
theorem commute_padicPowerHom_unit_iff (c g : G) (q : ℤ_[p]ˣ) :
    Commute c (padicPowerHom p hG g (Multiplicative.ofAdd (q : ℤ_[p]))) ↔
      Commute c g := by
  constructor
  · intro h
    have hc := commute_padicPowerHom_right p hG c
      (padicPowerHom p hG g (Multiplicative.ofAdd (q : ℤ_[p]))) h (↑(q⁻¹) : ℤ_[p])
    have hq : (q : ℤ_[p]) * (↑(q⁻¹) : ℤ_[p]) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [padicPowerHom_mul, hq, padicPowerHom_one] at hc
    exact hc
  · intro h
    exact commute_padicPowerHom_right p hG c g h (q : ℤ_[p])

end ProCGroups.Completion
