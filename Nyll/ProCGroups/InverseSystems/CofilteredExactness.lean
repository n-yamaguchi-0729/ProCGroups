/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.CofilteredFibers
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of cofiltered limits of profinite groups

The proof uses the compact fibers of a natural transformation. In
particular it preserves exactness at the middle term even when neither
end map is assumed injective or surjective.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.ProfiniteGroupLimits

open CategoryTheory Limits

universe u v

variable {J : Type u} [SmallCategory J] [IsCofilteredOrEmpty J]
  {F G H : J ⥤ ProfiniteGrp.{max u v}} (α : F ⟶ G) (β : G ⟶ H)

/-- Exact pairs are sent to exact pairs by the categorical limit functor. -/
theorem lim_map_exact (h : ∀ j, Function.MulExact (α.app j) (β.app j)) :
    Function.MulExact (lim.map α) (lim.map β) := by
  intro y
  rw [mem_range_lim_map_iff]
  constructor
  · intro he j
    apply (h j _).mp
    rw [← proj_lim_map, he]
    exact map_one (limit.π H j).hom
  · intro hy
    apply eq_of_proj_eq H
    intro j
    rw [proj_lim_map, (h j _).mpr (hy j)]
    exact (map_one (limit.π H j).hom).symm

/-- **Ribes–Zalesskii, Proposition 2.2.4.** A pointwise short exact sequence
of profinite group diagrams induces a short exact sequence of limits.
A directed poset, taken oppositely, is a special case. -/
theorem lim_map_shortExact (hi : ∀ j, Function.Injective (α.app j))
    (he : ∀ j, Function.MulExact (α.app j) (β.app j))
    (hs : ∀ j, Function.Surjective (β.app j)) :
    Function.Injective (lim.map α) ∧ Function.MulExact (lim.map α) (lim.map β) ∧
      Function.Surjective (lim.map β) :=
  ⟨lim_map_injective α hi, lim_map_exact α β he, lim_map_surjective β hs⟩

end ProCGroups.InverseSystems.ProfiniteGroupLimits
