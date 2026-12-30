/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Examples.ProfiniteCoordinates

/-!
# The free abelian group of bounded exponent in the profinite category
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass Generation ProC

universe u

variable (n : ℕ)

/-- The residue class of one topologically generates the additive
group of a finite residue ring. -/
theorem topologicallyGenerates_zmod :
    TopologicallyGenerates {Multiplicative.ofAdd (1 : ZMod n)} := by
  have hs : Function.Surjective (integerMap (ZMod n)) := by
    intro x
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.toAdd
    exact ⟨Multiplicative.ofAdd m, Multiplicative.ext hm⟩
  rw [← integerMap_one]
  exact topologicallyGenerates_singleton_of_denseRange_mint
    (integerMap (ZMod n)).toMonoidHom hs.denseRange

/-- An element killed by `n` determines a continuous homomorphism
from the cyclic group of order `n`. -/
theorem exists_hom_zmod {Q : Type u} [Group Q] [TopologicalSpace Q]
    (q : Q) (hq : q ^ n = 1) :
    ∃ f : Multiplicative (ZMod n) →ₜ* Q, f (Multiplicative.ofAdd 1) = q := by
  let a := ZMod.lift n ⟨(zpowersHom Q q).toAdditiveRight, by
    change Additive.ofMul (q ^ (n : ℤ)) = 0
    rw [zpow_natCast]
    exact congrArg Additive.ofMul hq⟩
  refine ⟨⟨a.toMultiplicativeLeft, continuous_of_discreteTopology⟩, ?_⟩
  change Additive.toMul (a 1) = q
  rw [← Int.cast_one (R := ZMod n)]
  unfold a
  rw [ZMod.lift_coe]
  exact zpow_one q

/-- **Ribes–Zalesskii, Example 3.3.8(d).** For exponent dividing
`n`, the free group on any converging basis is the product of copies
of the cyclic group of order `n`. This includes every prime exponent. -/
theorem isFree_product_zmod [NeZero n] (X : Type u) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := abelianExponent n)
      X (X → Multiplicative (ZMod n)) (coordinateGenerator (ZMod n)) := by
  classical
  apply isFree_mulSingle
    (variety_formation (abelianExponent_variety n) (abelianExponent n).isomClosed)
    (b := Multiplicative.ofAdd (1 : ZMod n))
  · apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    refine ⟨inferInstance, mul_comm, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
      (U : Subgroup (X → Multiplicative (ZMod n))) x
    rw [← map_pow, show a ^ n = 1 from ?_, map_one]
    funext i
    apply Multiplicative.ext
    change n • (a i).toAdd = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · exact topologicallyGenerates_zmod n
  · intro Q _ _ _ hQ
    exact ⟨hQ.2.1, fun q ↦ exists_hom_zmod n q (hQ.2.2 q)⟩

end ProCGroups.FreeProC
