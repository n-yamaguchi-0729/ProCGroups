/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.CompactOpen

/-!
# Spaces of linear maps with the compact-open topology

For arbitrary coefficient rings we put the subspace topology from the space
of continuous functions on the continuous linear maps. In particular no
normed field hypothesis is needed (Ribes–Zalesskii, Lemma 5.1.4).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

/-- The continuous linear maps with the compact-open topology. -/
def CompactOpenHom (R M N : Type*) [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [TopologicalSpace M] [TopologicalSpace N] := M →L[R] N

namespace CompactOpenHom

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N] [TopologicalSpace M] [TopologicalSpace N]

instance : FunLike (CompactOpenHom R M N) M N :=
  inferInstanceAs (FunLike (M →L[R] N) M N)

instance : ContinuousLinearMapClass (CompactOpenHom R M N) R M N :=
  inferInstanceAs (ContinuousLinearMapClass (M →L[R] N) R M N)

/-- View a continuous linear map as an element of the compact-open space. -/
def ofMap (f : M →L[R] N) : CompactOpenHom R M N := f

/-- Forget the compact-open topology. -/
def toMap (f : CompactOpenHom R M N) : M →L[R] N := f

/-- The compact-open map acts by its defining continuous linear map. -/
theorem ofMap_apply (f : M →L[R] N) (x : M) : ofMap f x = f x := rfl

/-- Changing the topology on the map space leaves evaluation unchanged. -/
theorem toMap_apply (f : CompactOpenHom R M N) (x : M) : f.toMap x = f x := rfl

/-- Two linear maps are equal if all evaluations agree. -/
@[ext] theorem ext {f g : CompactOpenHom R M N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The continuous function underlying a linear map. -/
def toContinuousMap (f : CompactOpenHom R M N) : C(M, N) := ⟨f, map_continuous f⟩

instance : TopologicalSpace (CompactOpenHom R M N) :=
  TopologicalSpace.induced toContinuousMap inferInstance

/-- The compact-open inclusion into the space of continuous functions. -/
theorem isEmbedding_toContinuousMap :
    Topology.IsEmbedding (toContinuousMap : CompactOpenHom R M N → C(M, N)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x⟩

instance [T2Space N] : T2Space (CompactOpenHom R M N) :=
  isEmbedding_toContinuousMap.t2Space

instance : ContinuousEvalConst (CompactOpenHom R M N) M N where
  continuous_eval_const x := (continuous_eval_const (F := C(M, N)) x).comp
    isEmbedding_toContinuousMap.continuous

/-- Evaluation of a compact-open homomorphism is continuous in its input. -/
theorem continuous (f : CompactOpenHom R M N) : Continuous f := map_continuous f

variable [IsTopologicalAddGroup N]

instance : AddCommGroup (CompactOpenHom R M N) :=
  inferInstanceAs (AddCommGroup (M →L[R] N))

/-- The zero homomorphism has constant zero value. -/
theorem zero_apply (x : M) : (0 : CompactOpenHom R M N) x = 0 := rfl

/-- Addition on the compact-open homomorphisms is pointwise. -/
theorem add_apply (f g : CompactOpenHom R M N) (x : M) : (f + g) x = f x + g x := rfl

/-- The additive inclusion into all continuous functions. -/
def toContinuousMapHom : CompactOpenHom R M N →+ C(M, N) where
  toFun := toContinuousMap
  map_zero' := rfl
  map_add' _ _ := rfl

instance : IsTopologicalAddGroup (CompactOpenHom R M N) :=
  isTopologicalAddGroup_induced toContinuousMapHom

/-- Additive identification with the continuous linear maps. -/
def mapEquiv : CompactOpenHom R M N ≃+ (M →L[R] N) where
  toFun := toMap
  invFun := ofMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end CompactOpenHom

end CompletedGroupAlgebra
