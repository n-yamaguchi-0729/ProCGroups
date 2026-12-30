/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinducedFunctions

/-!
# The adjunction for coinduction from the identity subgroup

Evaluation at the identity identifies equivariant maps to the coinduced
module with ordinary continuous additive homomorphisms. The inverse sends
each point to the image of its orbit map.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

namespace Coinduced

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- Evaluation at the group identity is an additive continuous map. -/
def evaluate : Coinduced G E →ₜ+ E where
  toFun f := f.toMap 1
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := (continuous_eval_const (F := C(G, E)) 1).comp continuous_toMap

/-- The equivariant map determined by an additive map on the underlying
modules. -/
def lift (f : M →ₜ+ E) : Hom G M (Coinduced G E) := by
  let u : M → Coinduced G E := fun x ↦
    ofMap ⟨fun g ↦ f (g • x), f.continuous.comp (continuous_id.smul continuous_const)⟩
  have hc : Continuous u :=
    continuous_of_uncurry _ (f.continuous.comp (continuous_snd.smul continuous_fst))
  let F : M →ₜ+ Coinduced G E := {
    toFun := u
    map_zero' := ext fun g ↦ (congrArg f (smul_zero g)).trans (map_zero f)
    map_add' x y := ext fun g ↦ (congrArg f (smul_add g x y)).trans (map_add f _ _)
    continuous_toFun := hc }
  exact ⟨F, fun g x ↦ ext fun k ↦ congrArg f (mul_smul k g x).symm⟩

/-- Evaluate an induced homomorphism on an arbitrary group element. -/
theorem lift_apply (f : M →ₜ+ E) (x : M) (g : G) :
    ((lift (G := G) f).val x).toMap g = f (g • x) :=
  rfl

/-- Evaluation recovers the original map. -/
theorem evaluate_lift (f : M →ₜ+ E) (x : M) :
    evaluate ((lift (G := G) f).val x) = f x :=
  congrArg f (one_smul G x)

omit [ContinuousSMul G M] in
/-- Equivariance recovers every coordinate from evaluation at the identity. -/
theorem evaluate_smul (F : Hom G M (Coinduced G E)) (x : M) (g : G) :
    evaluate (F.val (g • x)) = (F.val x).toMap g := by
  rw [F.map_smul]
  exact congrArg (F.val x).toMap (one_mul g)

/-- The coinduction and forgetful functors are adjoint. -/
def homEquiv : Hom G M (Coinduced G E) ≃+ (M →ₜ+ E) where
  toFun F := evaluate.comp F.val
  invFun := lift
  left_inv F := Hom.ext fun x ↦ ext (evaluate_smul F x)
  right_inv f := ContinuousAddMonoidHom.ext (evaluate_lift (G := G) f)
  map_add' _ _ := ContinuousAddMonoidHom.ext fun _ ↦ rfl

/-- The equivariant lift of a monomorphism is a monomorphism. -/
theorem lift_injective {f : M →ₜ+ E} (hf : Function.Injective f) :
    Function.Injective (lift (G := G) f).val := by
  intro x y he
  exact hf
    (((evaluate_lift (G := G) f x).symm.trans (congrArg evaluate he)).trans
      (evaluate_lift (G := G) f y))

end Coinduced

end GroupModule

end CompletedGroupAlgebra
