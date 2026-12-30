/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDual

/-!
# Continuity and functoriality of character modules

Scalar multiplication on the right character module is jointly continuous for
locally compact modules. The dual map of a continuous linear map is linear over
the opposite ring, and it reverses composition.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Duality

namespace ModuleDual

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- Continuity into the character module follows from continuity of the uncurried pairing. -/
theorem continuous_of_uncurry {X : Type*} [TopologicalSpace X] (f : X → ModuleDual M)
    (hf : Continuous (fun z : X × M ↦ (f z.1).eval z.2)) : Continuous f :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry
    (fun x ↦ ((f x).character : Multiplicative M →ₜ* Circle)) hf

/-- The dual of a profinite module is torsion, as well as discrete. -/
theorem isAddTorsion [IsTopologicalAddGroup M] [CompactSpace M]
    [TotallyDisconnectedSpace M] : IsAddTorsion (ModuleDual M) :=
  dualGroup_torsion_of_profinite (G := Multiplicative M)

/-- The dual of a discrete module over a compact ring is totally disconnected,
as well as compact Hausdorff. -/
theorem totallyDisconnectedSpace (R M : Type*) [Ring R] [TopologicalSpace R] [CompactSpace R]
    [AddCommGroup M] [TopologicalSpace M] [Module R M] [ContinuousSMul R M] [DiscreteTopology M] :
    TotallyDisconnectedSpace (ModuleDual M) :=
  dualGroup_totallyDisconnected_of_discrete_torsion (Multiplicative M)
    (discreteModule_isAddTorsion R M)

variable {R : Type*} [Ring R] [Module R M] [Module R N] [Module R P]

instance [ContinuousConstSMul R M] : ContinuousConstSMul Rᵐᵒᵖ (ModuleDual M) where
  continuous_const_smul r := by
    let f : M →+ M := AddMonoidHom.mk' (fun x ↦ r.unop • x) (smul_add r.unop)
    let g : Multiplicative M →ₜ* Multiplicative M :=
      ⟨AddMonoidHom.toMultiplicative f, show Continuous f from continuous_const_smul r.unop⟩
    exact (PontryaginDual.map g).continuous

instance [TopologicalSpace R] [ContinuousSMul R M] [LocallyCompactSpace M] :
    ContinuousSMul Rᵐᵒᵖ (ModuleDual M) where
  continuous_smul := by
    apply continuous_of_uncurry
    exact continuous_eval_pair.comp (continuous_fst.snd.prodMk
      ((MulOpposite.continuous_unop.comp continuous_fst.fst).smul continuous_snd))

/-- Underlying continuous group homomorphism, for use with Pontryagin duality. -/
def multiplicativeHom (f : M →L[R] N) : Multiplicative M →ₜ* Multiplicative N :=
  ⟨AddMonoidHom.toMultiplicative f.toLinearMap.toAddMonoidHom, f.continuous⟩

variable [ContinuousConstSMul R M] [ContinuousConstSMul R N] [ContinuousConstSMul R P]

/-- Pullback of characters along a continuous linear map. -/
def map (f : M →L[R] N) : ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M where
  toFun χ := Additive.ofMul (PontryaginDual.map (multiplicativeHom f) χ.character)
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' r χ := ext fun x ↦ congrArg χ.eval (map_smul f r.unop x).symm
  cont := (PontryaginDual.map (multiplicativeHom f)).continuous

/-- Evaluation after pullback. -/
theorem map_eval (f : M →L[R] N) (χ : ModuleDual N) (x : M) :
    (map f χ).eval x = χ.eval (f x) := rfl

/-- Dualization preserves the identity. -/
theorem map_id :
    map (ContinuousLinearMap.id R M) = ContinuousLinearMap.id Rᵐᵒᵖ (ModuleDual M) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Dualization reverses composites. -/
theorem map_comp (g : N →L[R] P) (f : M →L[R] N) :
    map (g.comp f) = (map f).comp (map g) :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Pullback is additive as a function of the original map. -/
theorem map_add [IsTopologicalAddGroup N] (f g : M →L[R] N) :
    map (f + g) = map f + map g :=
  ContinuousLinearMap.ext fun χ ↦ ext fun x ↦ χ.eval_add (f x) (g x)

end ModuleDual

end CompletedGroupAlgebra
