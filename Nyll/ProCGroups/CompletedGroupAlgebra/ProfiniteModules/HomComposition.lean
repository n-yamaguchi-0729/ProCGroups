/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompactOpenHomTopology
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Functoriality of the compact-open Hom space

Precomposition and postcomposition with fixed continuous linear maps are
continuous in the compact-open topology. Joint evaluation is continuous
for a locally compact source.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N] [TopologicalSpace M] [TopologicalSpace N]

instance [LocallyCompactSpace M] : ContinuousEval (CompactOpenHom R M N) M N where
  continuous_eval := (continuous_eval (F := C(M, N))).comp
    ((isEmbedding_toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd)

/-- A jointly continuous family of homomorphisms is continuous for the
compact-open topology. -/
theorem continuous_of_uncurry {X : Type*} [TopologicalSpace X] {f : X → CompactOpenHom R M N}
    (h : Continuous (fun p : X × M ↦ f p.1 p.2)) : Continuous f :=
  isEmbedding_toContinuousMap.continuous_iff.mpr
    (ContinuousMap.continuous_of_continuous_uncurry _ h)

variable {P : Type*} [AddCommGroup P] [TopologicalSpace P] [Module R P]

/-- Precomposition by a fixed continuous linear map. -/
def precomp (P : Type*) [AddCommGroup P] [TopologicalSpace P] [Module R P]
    [IsTopologicalAddGroup P] (f : M →L[R] N) :
    CompactOpenHom R N P →ₜ+ CompactOpenHom R M P where
  toFun g := ofMap (g.toMap.comp f)
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  continuous_toFun := isEmbedding_toContinuousMap.continuous_iff.mpr
    ((ContinuousMap.continuous_precomp (⟨f, f.continuous⟩ : C(M, N))).comp
      isEmbedding_toContinuousMap.continuous)

/-- Evaluation of precomposition. -/
theorem precomp_apply [IsTopologicalAddGroup P] (f : M →L[R] N)
    (g : CompactOpenHom R N P) (x : M) : precomp P f g x = g (f x) := rfl

/-- Postcomposition by a fixed continuous linear map. -/
def postcomp (M : Type*) [AddCommGroup M] [TopologicalSpace M] [Module R M]
    [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] (g : N →L[R] P) :
    CompactOpenHom R M N →ₜ+ CompactOpenHom R M P where
  toFun f := ofMap (g.comp f.toMap)
  map_zero' := ext fun _ ↦ map_zero g
  map_add' _ _ := ext fun _ ↦ map_add g _ _
  continuous_toFun := isEmbedding_toContinuousMap.continuous_iff.mpr
    ((ContinuousMap.continuous_postcomp (⟨g, g.continuous⟩ : C(N, P))).comp
      isEmbedding_toContinuousMap.continuous)

/-- Evaluation of postcomposition. -/
theorem postcomp_apply [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] (g : N →L[R] P)
    (f : CompactOpenHom R M N) (x : M) : postcomp M g f x = g (f x) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
