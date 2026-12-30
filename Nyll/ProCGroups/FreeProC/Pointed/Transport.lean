/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Comparison
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-!
# Transport of a pointed free group

Change either the model of the group or the model of the pointed
generating space, keeping track of the marked generators.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

include hι

/-- A continuous isomorphism takes a pointed free generating map to a
pointed free generating map. -/
theorem of_equiv (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (e : F ≃ₜ* G) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ G (e ∘ ι) := by
  let p : F →ₜ* G := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  have hg : TopologicallyGenerates (Set.range (e ∘ ι)) := by
    rw [Set.range_comp]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective p e.surjective
      hι.generates_range
  refine ⟨HasOpenNormalBasisInClass.of_surjective hC hι.hasOpenNormalBasisInClass p
    e.surjective, e.continuous.comp hι.continuous_ι, ?_, hg, ?_⟩
  · exact (congrArg e hι.map_base).trans (map_one e)
  intro H _ _ _ _ _ _ hH φ hφ hb hgen
  let f := hι.lift hH φ hφ hb hgen
  let g := f.comp (⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩ : G →ₜ* F)
  have he (x : X) : g ((e ∘ ι) x) = φ x :=
    (congrArg f (e.symm_apply_apply (ι x))).trans (hι.lift_apply hH φ hφ hb hgen x)
  refine ⟨g.toMonoidHom, ⟨g.continuous, he⟩, ?_⟩
  rintro a ⟨ha, he'⟩
  have heq : (⟨a, ha⟩ : G →ₜ* H) = g := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hg
    rintro _ ⟨x, rfl⟩
    exact (he' x).trans (he x).symm
  exact congrArg ContinuousMonoidHom.toMonoidHom heq

/-- Reindex the generators along a homeomorphism of pointed spaces. -/
theorem reindex {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (e : Y ≃ₜ X) (he : e y₀ = x₀) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) Y y₀ F (ι ∘ e) := by
  have hg : TopologicallyGenerates (Set.range (ι ∘ e)) := by
    rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ]
    exact hι.generates_range
  refine ⟨hι.hasOpenNormalBasisInClass, hι.continuous_ι.comp e.continuous,
    (congrArg ι he).trans hι.map_base, hg, ?_⟩
  intro H _ _ _ _ _ _ hH φ hφ hb hgen
  have hb' : φ (e.symm x₀) = 1 := by rw [← he, e.symm_apply_apply, hb]
  have hgen' : TopologicallyGenerates (Set.range (φ ∘ e.symm)) := by
    rw [Set.range_comp, Set.range_eq_univ.mpr e.symm.surjective, Set.image_univ]
    exact hgen
  let f := hι.lift hH _ (hφ.comp e.symm.continuous) hb' hgen'
  have hf (y : Y) : f ((ι ∘ e) y) = φ y :=
    (hι.lift_apply hH _ (hφ.comp e.symm.continuous) hb' hgen' (e y)).trans
      (congrArg φ (e.symm_apply_apply y))
  refine ⟨f.toMonoidHom, ⟨f.continuous, hf⟩, ?_⟩
  rintro a ⟨ha, he'⟩
  have heq : (⟨a, ha⟩ : F →ₜ* H) = f := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hg
    rintro _ ⟨y, rfl⟩
    exact (he' y).trans (hf y).symm
  exact congrArg ContinuousMonoidHom.toMonoidHom heq

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
