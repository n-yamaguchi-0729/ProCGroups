/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.ProfiniteGroupLimits
public import Mathlib.Topology.Category.TopCat.Limits.Konig

/-!
# Fibers of cofiltered limits of profinite groups

Ribes–Zalesskii, Lemma 1.1.5 and Proposition 2.2.4. To lift a point of a
limit, it suffices that each coordinate have an individual lift. The
compact Hausdorff fibers form a cofiltered diagram of spaces.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.InverseSystems.ProfiniteGroupLimits

open CategoryTheory Limits

universe u v

variable {J : Type u} [SmallCategory J] {F G : J ⥤ ProfiniteGrp.{max u v}}
  (α : F ⟶ G) (y : ↥(limit G))

/-- Naturality carries a coordinate fiber into the next coordinate fiber. -/
theorem fiber_map {i j : J} (f : i ⟶ j)
    (x : {z : F.obj i // α.app i z = limit.π G i y}) :
    α.app j (F.map f x.val) = limit.π G j y := by
  have he : α.app j (F.map f x.val) = G.map f (α.app i x.val) :=
    ConcreteCategory.congr_hom (α.naturality f) x.val
  exact he.trans ((congrArg (G.map f) x.property).trans (limit.w_apply G f y))

/-- Fibers over the coordinates of one point of the target limit. -/
def fiberDiagram : J ⥤ TopCat.{max u v} where
  obj j := TopCat.of {x : F.obj j // α.app j x = limit.π G j y}
  map f := TopCat.ofHom
    { toFun := fun x ↦ ⟨F.map f x.val, fiber_map α y f x⟩
      continuous_toFun := ((F.map f).hom.continuous_toFun.comp
        continuous_subtypeVal).subtype_mk (fiber_map α y f) }
  map_id i := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (F.map_id i) x.val)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (F.map_comp f g) x.val)

variable [IsCofilteredOrEmpty J]

/-- A natural transformation induces a map with image exactly the
intersection of the inverse images of its component ranges. -/
theorem mem_range_lim_map_iff :
    y ∈ Set.range (lim.map α) ↔ ∀ i, limit.π G i y ∈ Set.range (α.app i) := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨limit.π F i x, (proj_lim_map α i x).symm⟩
  · intro hy
    have hn (j) : Nonempty ((fiberDiagram α y).obj j) := by
      obtain ⟨x, hx⟩ := hy j
      exact ⟨⟨x, hx⟩⟩
    have ht (j) : T2Space ((fiberDiagram α y).obj j) :=
      inferInstanceAs (T2Space {x : F.obj j // α.app j x = limit.π G j y})
    have hc (j) : CompactSpace ((fiberDiagram α y).obj j) := by
      have h : IsClosed {x : F.obj j | α.app j x = limit.π G j y} :=
        isClosed_eq (α.app j).hom.continuous_toFun continuous_const
      exact isCompact_iff_compactSpace.mp h.isCompact
    obtain ⟨x, hx⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system
      (fiberDiagram α y)
    obtain ⟨a, ha⟩ := exists_of_compatible F (fun i ↦ (x i).val)
      (fun _ _ f ↦ congrArg Subtype.val (hx f))
    refine ⟨a, eq_of_proj_eq G fun i ↦ ?_⟩
    rw [proj_lim_map, ha]
    exact (x i).property

/-- A componentwise surjection induces a surjection on the categorical
inverse limits. -/
theorem lim_map_surjective (h : ∀ i, Function.Surjective (α.app i)) :
    Function.Surjective (lim.map α) :=
  fun y ↦ (mem_range_lim_map_iff α y).mpr fun i ↦ h i _

end ProCGroups.InverseSystems.ProfiniteGroupLimits
