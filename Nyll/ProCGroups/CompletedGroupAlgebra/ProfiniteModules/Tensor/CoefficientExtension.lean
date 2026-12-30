/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearLift

/-!
# Extension of additive scalars

Tensoring over the integers with a profinite ring gives a left adjoint
to forgetting the ring action. This also represents pairings for which
only additivity and balancing over the middle ring are imposed, even
when the maps out of the representing object must be linear over
another ring.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CoefficientExtension

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

variable (T : Type*) [AddCommGroup T] [TopologicalSpace T]

/-- The usual right integer action used in changing coefficients. -/
@[instance_reducible] def rightIntModule : Module ℤᵐᵒᵖ R :=
  Module.compHom R (RingEquiv.toOpposite ℤ).symm.toRingHom

attribute [local instance] rightIntModule

local instance : ContinuousConstSMul ℤᵐᵒᵖ R where
  continuous_const_smul z := continuous_const_smul (T := R) z.unop

local instance : SMulCommClass R ℤᵐᵒᵖ R where
  smul_comm r z x := smul_comm r z.unop x

/-- The profinite module obtained by extending the additive scalars to
a profinite ring. -/
def On := CompletedTensor ℤ R T
  deriving AddCommGroup, TopologicalSpace

variable {R T}

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable [Module R M] [ContinuousSMul R M]

omit [IsTopologicalRing R] in
variable (R) in
/-- Extending an additive map on the pure tensors. -/
theorem middleLinear_smul (g : T →ₜ+ M) :
    MiddleLinear ℤ (fun (r : R) t ↦ r • g t) where
  continuous := continuous_fst.smul (g.continuous.comp continuous_snd)
  add_left a b t := add_smul a b (g t)
  add_right r x y := by rw [map_add, smul_add]
  balance z r t := by
    change (z • r) • g t = r • g (z • t)
    rw [map_zsmul, smul_comm r z, smul_assoc]

instance : IsTopologicalAddGroup (On R T) :=
  inferInstanceAs (IsTopologicalAddGroup (CompletedTensor ℤ R T))

instance : T2Space (On R T) := inferInstanceAs (T2Space (CompletedTensor ℤ R T))

instance [CompactSpace R] [CompactSpace T] : CompactSpace (On R T) :=
  inferInstanceAs (CompactSpace (CompletedTensor ℤ R T))

instance [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] [CompactSpace T]
    [T2Space T] : TotallyDisconnectedSpace (On R T) :=
  inferInstanceAs (TotallyDisconnectedSpace (CompletedTensor ℤ R T))

variable [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
variable [CompactSpace T] [T2Space T]

instance : Module R (On R T) := inferInstanceAs (Module R (CompletedTensor ℤ R T))

instance : ContinuousSMul R (On R T) :=
  inferInstanceAs (ContinuousSMul R (CompletedTensor ℤ R T))

variable (R) in
/-- The canonical additive map into the extension of scalars. -/
def unit : T →ₜ+ On R T := CompletedTensor.tmulLeft ℤ (1 : R)

/-- A map out of the extension of scalars is determined on the original
additive group. -/
theorem ext {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [T2Space M]
    {g h : On R T →L[R] M} (he : ∀ t, g (unit R t) = h (unit R t)) : g = h := by
  apply CompletedTensor.linearMap_ext (Λ := ℤ) (A := R) (B := T)
  intro r t
  have ht : (CompletedTensor.tmul ℤ r t : On R T) = r • unit R t := by
    change CompletedTensor.tmul ℤ r t = r • CompletedTensor.tmul ℤ (1 : R) t
    rw [← CompletedTensor.smul_tmul, smul_eq_mul, mul_one]
  rw [ht]
  exact (map_smul g r (unit R t)).trans
    ((congrArg (r • ·) (he t)).trans (map_smul h r (unit R t)).symm)

variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]

variable (R) in
/-- The linear extension of a continuous additive homomorphism. -/
def lift (g : T →ₜ+ M) : On R T →L[R] M :=
  (middleLinear_smul R g).linearLift
    (fun (r s : R) t ↦ mul_smul r s (g t))

variable (R) in
/-- The linear extension restricts to the original map. -/
theorem lift_unit (g : T →ₜ+ M) (t : T) : lift R g (unit R t) = g t :=
  ((middleLinear_smul R g).lift_tmul 1 t).trans (one_smul R (g t))

end CoefficientExtension

end CompletedGroupAlgebra
