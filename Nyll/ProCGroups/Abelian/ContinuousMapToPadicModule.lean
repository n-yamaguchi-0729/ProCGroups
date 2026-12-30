/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPModule

/-! # Continuous homomorphisms from abelian pro-p quotients are p-adically linear -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Completion

namespace ProCGroups.Abelian.AbelianProPQuotient

universe u v

variable (p : ℕ) [Fact p.Prime]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
  [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

/-- The canonical p-adic structure on the abelian pro-p quotient makes its
continuous group maps to a p-adic module linear. -/
def continuousMapToPadicModule
    (f : AbelianProPQuotient p G →ₜ* Multiplicative M) :
    Additive (AbelianProPQuotient p G) →ₗ[ℤ_[p]] M where
  toFun x := (f x.toMul).toAdd
  map_add' x y := f.map_mul x.toMul y.toMul
  map_smul' a x := by
    have heq : (fun z : ℤ_[p] => (f (z • x).toMul).toAdd) = fun z => z • (f x.toMul).toAdd := by
      apply (PadicInt.denseRange_intCast (p := p)).equalizer
      · exact f.continuous.comp
          ((padicPowerHom p (hasOpenNormalBasisInClass p G) x.toMul).continuous.comp
            continuous_ofAdd)
      · exact continuous_id.smul continuous_const
      · funext n
        change (f (((n : ℤ_[p]) • x).toMul)).toAdd = (n : ℤ_[p]) • (f x.toMul).toAdd
        rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact f.map_zpow x.toMul n
    exact congrFun heq a

end ProCGroups.Abelian.AbelianProPQuotient
