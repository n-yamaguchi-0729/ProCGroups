/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.BalancedDual

/-!
# Continuous balanced pairings and the compact-open topology

Construct a character-valued linear map from a continuous pairing and
characterize continuous families by joint evaluation. This is the
currying used in the dual construction of the completed tensor product.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace BalancedDual

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]

variable (Λ) in
/-- A continuous additive pairing balanced for the two actions. -/
structure IsPairing (f : A → B → Circle) : Prop where
  /-- Continuity in both variables together. -/
  continuous : Continuous (Function.uncurry f)
  /-- Additivity in the right module. -/
  add_left : ∀ a a' b, f (a + a') b = f a b * f a' b
  /-- Additivity in the left module. -/
  add_right : ∀ a b b', f a (b + b') = f a b * f a b'
  /-- Moving a scalar across the pairing. -/
  balance : ∀ (r : Λ) a b, f (MulOpposite.op r • a) b = f a (r • b)

/-- Partial evaluation at a fixed point of the second factor. -/
def characterOf {f : A → B → Circle} (h : IsPairing Λ f) (b : B) : OppositeDual A := by
  have hz : f 0 b = 1 := by
    have he := h.add_left 0 0 b
    rw [zero_add] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  exact Additive.ofMul (show PontryaginDual (Multiplicative A) from
    { toFun a := f a.toAdd b
      map_one' := hz
      map_mul' _ _ := h.add_left _ _ _
      continuous_toFun := h.continuous.comp (continuous_toAdd.prodMk continuous_const) })

/-- A continuous pairing as an element of the balanced dual. -/
def ofPairing {f : A → B → Circle} (h : IsPairing Λ f) : BalancedDual Λ A B :=
  ofMap {
    toFun := characterOf h
    map_add' b b' := OppositeDual.ext fun a ↦ h.add_right a b b'
    map_smul' r b := OppositeDual.ext fun a ↦ (h.balance r a b).symm
    cont := ModuleDual.continuous_of_uncurry (fun b ↦ (characterOf h b).toDual)
      (h.continuous.comp (continuous_snd.prodMk continuous_fst)) }

/-- Evaluation recovers the original pairing. -/
theorem ofPairing_eval {f : A → B → Circle} (h : IsPairing Λ f) (a : A) (b : B) :
    (ofPairing h).eval a b = f a b :=
  rfl

/-- Joint continuity suffices for continuity of a family of pairings. -/
theorem continuous_of_uncurry {X : Type*} [TopologicalSpace X] (f : X → BalancedDual Λ A B)
    (h : Continuous (fun p : (X × B) × A ↦ (f p.1.1).eval p.2 p.1.2)) : Continuous f :=
  CompactOpenHom.continuous_of_uncurry (f := fun x ↦ CompactOpenHom.ofMap (f x).toMap)
    (ModuleDual.continuous_of_uncurry (fun p : X × B ↦ ((f p.1).toMap p.2).toDual) h)

variable [LocallyCompactSpace A] [LocallyCompactSpace B]

/-- Joint evaluation is continuous. -/
theorem continuous_eval :
    Continuous (fun p : (BalancedDual Λ A B × B) × A ↦ p.1.1.eval p.2 p.1.2) :=
  ModuleDual.continuous_eval_pair.comp
    (((ContinuousEval.continuous_eval (F := CompactOpenHom Λ B (OppositeDual A))).comp
      continuous_fst).prodMk continuous_snd)

/-- Each element of the balanced dual gives a continuous balanced pairing. -/
theorem isPairing_eval (f : BalancedDual Λ A B) : IsPairing Λ f.eval :=
  ⟨continuous_eval.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst),
    f.eval_add_left, f.eval_add_right, f.eval_balance⟩

end BalancedDual

end CompletedGroupAlgebra
