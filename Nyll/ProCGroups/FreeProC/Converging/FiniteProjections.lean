/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.FiniteSystem
public import Nyll.ProCGroups.FreeProC.Converging.ProjectionKernel

/-!
# Finite projections of a free pro-`C` group

Every open normal subgroup contains the kernels of all sufficiently
large finite-alphabet projections. In particular these projections
jointly separate points.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open InverseSystems

variable (hC : C.Formation)

/-- The canonical projection retaining exactly the letters indexed by `s`. -/
def finiteProjection (s : Finset X) : F →ₜ* freeOnSet hC s :=
  hι.project (freeOnSet_isFree hC s) (Function.Embedding.subtype (· ∈ s))

/-- Finite projections are surjective. -/
theorem finiteProjection_surjective (s : Finset X) :
    Function.Surjective (hι.finiteProjection hC s) :=
  hι.project_surjective _ _

/-- Generators indexed by `s` are sent to the corresponding generators. -/
@[simp]
theorem finiteProjection_apply (s : Finset X) (x : s) :
    hι.finiteProjection hC s (ι x) = setGenerator hC s x :=
  hι.project_apply_image (freeOnSet_isFree hC s) (Function.Embedding.subtype (· ∈ s)) x

/-- The other generators are sent to one. -/
theorem finiteProjection_apply_notMem {s : Finset X} {x : X} (hx : x ∉ s) :
    hι.finiteProjection hC s (ι x) = 1 := by
  apply hι.project_apply_notMem
  rintro ⟨y, rfl⟩
  exact hx y.property

/-- Finite projections form a cone over the finite alphabet system. -/
theorem finiteProjection_compatible :
    (finiteBasisSystem hC X).CompatibleMaps (fun s ↦ ⇑(hι.finiteProjection hC s)) := by
  intro s t hst
  exact funext (DFunLike.congr_fun (hι.project_comp (freeOnSet_isFree hC t)
    (freeOnSet_isFree hC s) (Function.Embedding.subtype (· ∈ t)) (alphabetInclusion hst)))

/-- Every open normal subgroup contains the kernels of all sufficiently
large finite projections. -/
theorem exists_finiteProjection_ker_le (U : OpenNormalSubgroup F) :
    ∃ s : Finset X, ∀ t, s ≤ t → (hι.finiteProjection hC t).toMonoidHom.ker ≤
      U.toOpenSubgroup.toSubgroup := by
  classical
  let hs := hι.convergesToOneAlongOpenSubgroups U.toOpenSubgroup
  refine ⟨hs.toFinset, ?_⟩
  intro t hst
  rw [finiteProjection, hι.ker_project _ hC]
  apply Presentations.closedNormalClosure_le_closed_normal
    (Subgroup.isClosed_of_isOpen _ (openNormalSubgroup_isOpen U))
  rintro _ ⟨x, hx, rfl⟩
  by_contra hn
  exact hx ⟨⟨x, hst (hs.mem_toFinset.mpr hn)⟩, rfl⟩

/-- Triviality under all finite projections implies triviality. -/
theorem eq_one_of_finiteProjections {x : F}
    (hx : ∀ s, hι.finiteProjection hC s x = 1) : x = 1 := by
  apply hι.hasOpenNormalBasisInClass.eq_one_of_mem_all_openNormalSubgroupInClass
  intro U
  obtain ⟨s, hs⟩ := hι.exists_finiteProjection_ker_le hC U.val
  exact hs s le_rfl (hx s)

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
