/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CompactCharacterSeparation
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDualMaps

/-!
# Total disconnectedness of compact modules

An additive character on a module can be evaluated on all scalar multiples of
a point. This gives a continuous map from the module to the character group of
its coefficient ring, which is discrete when the coefficients are compact.
Evaluation at the unit recovers the original character.

Together with point separation for compact Hausdorff abelian groups this proves
the key implication in Ribes–Zalesskii, Proposition 5.1.2(b) to (c).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Duality

variable (R : Type*) [Ring R] [TopologicalSpace R] {M : Type*}
  [AddCommGroup M] [TopologicalSpace M] [Module R M] [ContinuousSMul R M]

/-- Restrict an additive character to all scalar multiples of one element. -/
def scalarCharacter (χ : ModuleDual M) (x : M) : ModuleDual R :=
  Additive.ofMul (show PontryaginDual (Multiplicative R) from
    { toFun r := χ.eval (r.toAdd • x)
      map_one' := by
        change χ.eval ((0 : R) • x) = 1
        rw [zero_smul, ModuleDual.eval_zero]
      map_mul' r s := by
        change χ.eval ((r.toAdd + s.toAdd) • x) = _
        rw [add_smul, ModuleDual.eval_add]
      continuous_toFun := χ.continuous_eval_right.comp
        (continuous_toAdd.smul (continuous_const (y := x))) })

/-- As the module element varies, the character on the coefficient ring
depends continuously on that element in the compact-open topology. -/
theorem continuous_scalarCharacter (χ : ModuleDual M) : Continuous (scalarCharacter R χ) := by
  apply ModuleDual.continuous_of_uncurry
  exact χ.continuous_eval_right.comp (continuous_snd.smul continuous_fst)

/-- Evaluation at the unit recovers the original character. -/
theorem scalarCharacter_eval_one (χ : ModuleDual M) (x : M) :
    (scalarCharacter R χ x).eval 1 = χ.eval x :=
  congrArg χ.eval (one_smul R x)

variable [CompactSpace R]

include R in
/-- A compact Hausdorff topological module over any compact ring with identity
is totally disconnected. -/
theorem compactModule_totallyDisconnectedSpace [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] : TotallyDisconnectedSpace M := by
  apply (totallyDisconnectedSpace_iff M).mpr
  intro s _ hs x hx y hy
  have : T2Space (Multiplicative M) := inferInstanceAs (T2Space M)
  apply Multiplicative.ofAdd.injective
  apply compact_characters_separate
  intro ψ
  let χ : ModuleDual M := Additive.ofMul ψ
  have he : scalarCharacter R χ x = scalarCharacter R χ y :=
    (hs.image _ (continuous_scalarCharacter R χ).continuousOn).subsingleton
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  change χ.eval x = χ.eval y
  rw [← scalarCharacter_eval_one R χ, he, scalarCharacter_eval_one]

/-- A compact Hausdorff topological ring with identity is totally disconnected,
including the noncommutative case (Ribes–Zalesskii, Proposition 5.1.2(b) to (c)). -/
theorem compactRing_totallyDisconnectedSpace [IsTopologicalRing R] [T2Space R] :
    TotallyDisconnectedSpace R :=
  compactModule_totallyDisconnectedSpace R

end CompletedGroupAlgebra
