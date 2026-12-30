/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.EvaluationPairing
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomComposition

/-!
# The discrete dual of the completed tensor product

For a right module and a left module, consider continuous homomorphisms
from the left module to the character group of the right module. These
are continuous balanced circle pairings. The compact-open topology is
discrete for compact factors (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

/-- The compact-open group of homomorphisms into the left character
module of a right module. -/
def BalancedDual (Λ A B : Type*) [Ring Λ] [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [Module Λᵐᵒᵖ A] [Module Λ B]
    [ContinuousConstSMul Λᵐᵒᵖ A] := CompactOpenHom Λ B (OppositeDual A)
  deriving AddCommGroup, TopologicalSpace

namespace BalancedDual

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]

instance : IsTopologicalAddGroup (BalancedDual Λ A B) :=
  inferInstanceAs (IsTopologicalAddGroup (CompactOpenHom Λ B (OppositeDual A)))

instance [CompactSpace A] [CompactSpace B] : DiscreteTopology (BalancedDual Λ A B) :=
  inferInstanceAs (DiscreteTopology (CompactOpenHom Λ B (OppositeDual A)))

/-- The continuous linear map underlying a balanced pairing. -/
def toMap (f : BalancedDual Λ A B) : B →L[Λ] OppositeDual A := f

/-- A continuous linear map to the character group gives a balanced pairing. -/
def ofMap (f : B →L[Λ] OppositeDual A) : BalancedDual Λ A B := f

/-- Evaluate a pairing in right-module, left-module order. -/
def eval (f : BalancedDual Λ A B) (a : A) (b : B) : Circle := (f.toMap b).eval a

/-- Equality is detected by all pairings. -/
@[ext] theorem ext {f g : BalancedDual Λ A B} (h : ∀ a b, f.eval a b = g.eval a b) : f = g :=
  ContinuousLinearMap.ext fun b ↦ OppositeDual.ext fun a ↦ h a b

/-- The zero pairing takes value one. -/
theorem zero_eval (a : A) (b : B) : (0 : BalancedDual Λ A B).eval a b = 1 := rfl

/-- Addition of pairings is pointwise multiplication of values. -/
theorem add_eval (f g : BalancedDual Λ A B) (a : A) (b : B) :
    (f + g).eval a b = f.eval a b * g.eval a b := rfl

/-- A pairing takes sums in the first argument to products. -/
theorem eval_add_left (f : BalancedDual Λ A B) (a a' : A) (b : B) :
    f.eval (a + a') b = f.eval a b * f.eval a' b :=
  (f.toMap b).toDual.eval_add a a'

/-- A pairing takes sums in the second argument to products. -/
theorem eval_add_right (f : BalancedDual Λ A B) (a : A) (b b' : B) :
    f.eval a (b + b') = f.eval a b * f.eval a b' :=
  congrArg (fun χ : OppositeDual A ↦ χ.eval a) (map_add f.toMap b b')

/-- The scalar can be moved from the right action to the left action. -/
theorem eval_balance (f : BalancedDual Λ A B) (r : Λ) (a : A) (b : B) :
    f.eval (MulOpposite.op r • a) b = f.eval a (r • b) :=
  congrArg (fun χ : OppositeDual A ↦ χ.eval a) (map_smul f.toMap r b).symm

end BalancedDual

end CompletedGroupAlgebra
