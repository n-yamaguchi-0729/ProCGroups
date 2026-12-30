/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Comparison
public import Nyll.ProCGroups.FreeProC.Pointed.UniversalProperty

/-!
# Extending pointed maps without a generation hypothesis
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

open Completion

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass C G) (φ : X → G) (hφ : Continuous φ) (hb : φ x₀ = 1)

include hι hG hφ hb in
/-- A lift on a free pointed group exists as soon as the corresponding
homomorphism on the abstract free group is pro-\(C\) continuous. -/
theorem existsUnique_lift_of_continuous (hC : C.Formation)
    (hc : @Continuous (FreeGroup X) G (proCTopology hC (FreeGroup X)) _ (FreeGroup.lift φ)) :
    ∃! f : F →ₜ* G, ∀ x, f (ι x) = φ x := by
  let h := Space.pointedFree hC x₀
  obtain ⟨f, ⟨hf, hgen⟩, _⟩ := Space.existsUnique_lift_of_continuous hC {x₀} hG φ hφ
    (by rintro _ rfl; exact hb) hc
  let g := (⟨f, hf⟩ : Space.groupOn hC {x₀} →ₜ* G).comp (hι.comparison h)
  have hg (x : X) : g (ι x) = φ x :=
    (congrArg f (hι.comparison_apply h x)).trans (hgen x)
  exact ⟨g, hg, fun _ hk ↦ hι.hom_ext (fun x ↦ (hk x).trans (hg x).symm)⟩

include hι hG hφ hb in
/-- For a variety the universal property on generating maps implies
the unrestricted pointed universal property. -/
theorem existsUnique_lift_of_variety (hV : C.Variety) :
    ∃! f : F →ₜ* G, ∀ x, f (ι x) = φ x := by
  let hC := variety_formation hV C.isomClosed
  exact hι.existsUnique_lift_of_continuous hG φ hφ hb hC
    (continuous_to_proC_of_subgroupClosed hC hG hV.subgroupClosed _)

/-- The unique extension of a continuous pointed map for a variety. -/
def liftHom (hV : C.Variety) : F →ₜ* G :=
  (hι.existsUnique_lift_of_variety hG φ hφ hb hV).exists.choose

/-- This extension agrees with the pointed map. -/
@[simp]
theorem liftHom_apply (hV : C.Variety) (x : X) :
    hι.liftHom hG φ hφ hb hV (ι x) = φ x :=
  (hι.existsUnique_lift_of_variety hG φ hφ hb hV).exists.choose_spec x

variable (hV : C.Variety) {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {κ : Y → G}
    (hκ : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Y y₀ G κ)
    (f : X → Y) (hf : Continuous f) (hf₀ : f x₀ = y₀)

/-- The map induced by a continuous map of pointed generating spaces. -/
def map : F →ₜ* G :=
  hι.liftHom hκ.hasOpenNormalBasisInClass (κ ∘ f) (hκ.continuous_ι.comp hf)
    ((congrArg κ hf₀).trans hκ.map_base) hV

/-- The induced homomorphism takes each generator to the prescribed generator. -/
@[simp]
theorem map_apply (x : X) : hι.map hV hκ f hf hf₀ (ι x) = κ (f x) :=
  hι.liftHom_apply _ _ _ _ _ x

/-- A pointed identity induces the identity. -/
theorem map_id : hι.map hV hι id continuous_id rfl = ContinuousMonoidHom.id F :=
  hι.hom_ext fun x ↦ hι.map_apply hV hι id continuous_id rfl x

/-- The induced homomorphisms respect composition. -/
theorem map_comp {Z : Type u} [TopologicalSpace Z] {z₀ : Z}
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] {ν : Z → P}
    (hν : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z₀ P ν)
    (g : Y → Z) (hg : Continuous g) (hg₀ : g y₀ = z₀) :
    hι.map hV hν (g ∘ f) (hg.comp hf) ((congrArg g hf₀).trans hg₀) =
      (hκ.map hV hν g hg hg₀).comp (hι.map hV hκ f hf hf₀) := by
  apply hι.hom_ext
  intro x
  rw [map_apply]
  exact ((congrArg (hκ.map hV hν g hg hg₀) (hι.map_apply hV hκ f hf hf₀ x)).trans
    (hκ.map_apply hV hν g hg hg₀ (f x))).symm

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
