/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.BasisEquiv
public import Nyll.ProCGroups.FreeProC.Converging.ExtensionByOne

/-!
# Projecting a free group to a subfamily of its converging basis

The projection sends the omitted generators to one. It exists without
any closure condition on subgroups of members of the formation.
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

variable {Y : Type u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {κ : Y → G} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y G κ)

/-- Projection onto the basis indexed by the image of an embedding. -/
def project (e : Y ↪ X) : F →ₜ* G :=
  hι.liftConvergingGeneratingMap hκ.hasOpenNormalBasisInClass (hκ.generatingMap.extendOne e)

/-- The formula on the original basis, with one as default. -/
theorem project_apply (e : Y ↪ X) (x : X) :
    hι.project hκ e (ι x) = Function.extend e κ 1 x :=
  hι.liftConvergingGeneratingMap_apply _ _ x

/-- The retained letters map to the target letters. -/
@[simp]
theorem project_apply_image (e : Y ↪ X) (y : Y) :
    hι.project hκ e (ι (e y)) = κ y :=
  (hι.project_apply hκ e (e y)).trans (e.injective.extend_apply κ 1 y)

/-- Omitted letters map to one. -/
theorem project_apply_notMem (e : Y ↪ X) {x : X} (hx : x ∉ Set.range e) :
    hι.project hκ e (ι x) = 1 :=
  (hι.project_apply hκ e x).trans (Function.extend_apply' _ _ _ hx)

/-- The projection is surjective. -/
theorem project_surjective (e : Y ↪ X) : Function.Surjective (hι.project hκ e) := by
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range _ hκ.generates_range
  rintro _ ⟨y, rfl⟩
  exact ⟨ι (e y), hι.project_apply_image hκ e y⟩

/-- Projecting onto the whole basis is the identity. -/
theorem project_refl : hι.project hι (Function.Embedding.refl X) = ContinuousMonoidHom.id F :=
  hι.hom_ext (fun x ↦ hι.project_apply_image hι _ x)

/-- Projections to nested subfamilies compose. -/
theorem project_comp {Z : Type u} {P : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ν : Z → P} (hν : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Z P ν)
    (e : Y ↪ X) (d : Z ↪ Y) :
    (hκ.project hν d).comp (hι.project hκ e) = hι.project hν (d.trans e) := by
  apply hι.hom_ext
  intro x
  rw [ContinuousMonoidHom.comp_toFun]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y, rfl⟩ := hx
    rw [project_apply_image]
    by_cases hy : y ∈ Set.range d
    · obtain ⟨z, rfl⟩ := hy
      rw [project_apply_image]
      exact (hι.project_apply_image hν (d.trans e) z).symm
    · have hn : e y ∉ Set.range (d.trans e) :=
        fun ⟨z, hz⟩ ↦ hy ⟨z, e.injective hz⟩
      rw [project_apply_notMem _ _ _ hy, project_apply_notMem _ _ _ hn]
  · have hn : x ∉ Set.range (d.trans e) := fun ⟨z, hz⟩ ↦ hx ⟨d z, hz⟩
    rw [project_apply_notMem _ _ _ hx, map_one, project_apply_notMem _ _ _ hn]

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
