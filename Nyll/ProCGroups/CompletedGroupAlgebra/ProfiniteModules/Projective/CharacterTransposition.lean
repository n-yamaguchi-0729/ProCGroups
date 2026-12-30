/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.EvaluationPairing

/-!
# Transposition of character pairings

A homomorphism from a left module into the character group of a right
module is equivalent to a homomorphism in the opposite direction into
the other character group. This allows extension and lifting problems
to be compared without changing the coefficient ring twice.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace OppositeDual

variable {R A P : Type*} [Ring R]
  [AddCommGroup A] [Module Rᵐᵒᵖ A] [TopologicalSpace A] [ContinuousConstSMul Rᵐᵒᵖ A]
  [AddCommGroup P] [Module R P] [TopologicalSpace P] [ContinuousConstSMul R P]
  [LocallyCompactSpace A] [LocallyCompactSpace P]

/-- Transpose a left-linear map into a right-linear map. -/
def transpose (f : P →L[R] OppositeDual A) : A →L[Rᵐᵒᵖ] ModuleDual P :=
  (ModuleDual.map f).comp (rightEvaluation R A)

/-- Transpose a right-linear map into a left-linear map. -/
def cotranspose (g : A →L[Rᵐᵒᵖ] ModuleDual P) : P →L[R] OppositeDual A :=
  (map g).comp (leftEvaluation R P)

omit [LocallyCompactSpace P] in
/-- The transpose switches the two arguments of the pairing. -/
theorem transpose_eval (f : P →L[R] OppositeDual A) (a : A) (p : P) :
    (transpose f a).eval p = (f p).eval a := rfl

omit [LocallyCompactSpace A] in
/-- The reverse transpose also switches the two arguments. -/
theorem cotranspose_eval (g : A →L[Rᵐᵒᵖ] ModuleDual P) (p : P) (a : A) :
    (cotranspose g p).eval a = (g a).eval p := rfl

/-- Transposition is an additive equivalence. -/
def transposeEquiv :
    (P →L[R] OppositeDual A) ≃+ (A →L[Rᵐᵒᵖ] ModuleDual P) where
  toFun := transpose
  invFun := cotranspose
  left_inv _ := ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ rfl
  right_inv _ := ContinuousLinearMap.ext fun _ ↦ ModuleDual.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ ModuleDual.ext fun _ ↦ rfl

variable {B : Type*} [AddCommGroup B] [Module Rᵐᵒᵖ B] [TopologicalSpace B]
  [ContinuousConstSMul Rᵐᵒᵖ B] [LocallyCompactSpace B]

omit [LocallyCompactSpace P] in
/-- Transposition turns postcomposition by a character pullback into
precomposition by the original map. -/
theorem transpose_comp_map (i : A →L[Rᵐᵒᵖ] B) (f : P →L[R] OppositeDual B) :
    transpose ((map i).comp f) = (transpose f).comp i :=
  ContinuousLinearMap.ext fun _ ↦ ModuleDual.ext fun _ ↦ rfl

variable {Q : Type*} [AddCommGroup Q] [Module R Q] [TopologicalSpace Q]
  [ContinuousConstSMul R Q] [LocallyCompactSpace Q]

omit [LocallyCompactSpace A] in
/-- The analogous naturality for the reverse transposition. -/
theorem cotranspose_comp_map (i : P →L[R] Q) (g : A →L[Rᵐᵒᵖ] ModuleDual Q) :
    cotranspose ((ModuleDual.map i).comp g) = (cotranspose g).comp i :=
  ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ rfl

end OppositeDual

end CompletedGroupAlgebra
