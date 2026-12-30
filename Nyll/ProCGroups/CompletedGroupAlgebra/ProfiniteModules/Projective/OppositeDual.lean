/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDualExactness
public import Mathlib.Topology.AlexandrovDiscrete

/-!
# Characters of right modules as left modules

The character module of a right module carries the natural left action
of the original ring. We package this action without an extra opposite
ring in the types of the maps.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

/-- Characters of a right module, with left scalar action. -/
def OppositeDual (A : Type*) [AddCommGroup A] [TopologicalSpace A] := ModuleDual A
  deriving AddCommGroup, TopologicalSpace

namespace OppositeDual

variable {R A : Type*} [Ring R] [AddCommGroup A] [TopologicalSpace A]

instance : IsTopologicalAddGroup (OppositeDual A) :=
  inferInstanceAs (IsTopologicalAddGroup (ModuleDual A))

instance : T2Space (OppositeDual A) := inferInstanceAs (T2Space (ModuleDual A))

instance [DiscreteTopology A] : CompactSpace (OppositeDual A) :=
  inferInstanceAs (CompactSpace (ModuleDual A))

instance [CompactSpace A] : DiscreteTopology (OppositeDual A) :=
  inferInstanceAs (DiscreteTopology (ModuleDual A))

instance [Finite A] [DiscreteTopology A] : Finite (ModuleDual A) :=
  inferInstanceAs (Finite (PontryaginDual (Multiplicative A)))

instance [Finite A] [DiscreteTopology A] : Finite (OppositeDual A) :=
  inferInstanceAs (Finite (ModuleDual A))

/-- The underlying character. -/
def toDual (χ : OppositeDual A) : ModuleDual A := χ

/-- Evaluation as a circle-valued character. -/
def eval (χ : OppositeDual A) (a : A) : Circle := χ.toDual.eval a

/-- Character values determine the element of the dual module. -/
@[ext] theorem ext {χ ψ : OppositeDual A} (h : ∀ a, χ.eval a = ψ.eval a) : χ = ψ :=
  ModuleDual.ext h

variable [Module Rᵐᵒᵖ A] [ContinuousConstSMul Rᵐᵒᵖ A]

instance : Module R (OppositeDual A) :=
  Module.compHom (ModuleDual A) (RingEquiv.opOp R).toRingHom

/-- The action on characters is precomposition with right multiplication. -/
theorem smul_eval (r : R) (χ : OppositeDual A) (x : A) :
    (r • χ).eval x = χ.eval (MulOpposite.op r • x) := rfl

instance : ContinuousConstSMul R (OppositeDual A) where
  continuous_const_smul r := continuous_const_smul (T := ModuleDual A) (RingEquiv.opOp R r)

instance [TopologicalSpace R] [ContinuousSMul Rᵐᵒᵖ A] [LocallyCompactSpace A] :
    ContinuousSMul R (OppositeDual A) where
  continuous_smul := by
    change Continuous (fun p : R × ModuleDual A ↦ MulOpposite.op (MulOpposite.op p.1) • p.2)
    exact (MulOpposite.continuous_op.comp
      (MulOpposite.continuous_op.comp continuous_fst)).smul continuous_snd

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Rᵐᵒᵖ B]
  [ContinuousConstSMul Rᵐᵒᵖ B]

/-- Pullback along a right-linear homomorphism as a left-linear map. -/
def map (f : A →L[Rᵐᵒᵖ] B) : OppositeDual B →L[R] OppositeDual A where
  toFun := ModuleDual.map f
  map_add' := map_add (ModuleDual.map f)
  map_smul' r := map_smul (ModuleDual.map f) (RingEquiv.opOp R r)
  cont := (ModuleDual.map f).continuous

/-- A monomorphism of discrete right modules dualizes to a surjection of
left modules. -/
theorem map_surjective_iff [DiscreteTopology A] [DiscreteTopology B] (f : A →L[Rᵐᵒᵖ] B) :
    Function.Surjective (map f) ↔ Function.Injective f :=
  ModuleDual.discrete_map_surjective_iff f

end OppositeDual

end CompletedGroupAlgebra
