/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.Functor
public import Nyll.ProCGroups.DirectSystems.Exactness
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exactness of the direct limit functor

**Ribes–Zalesskii, Proposition 1.2.6.** The functor category of abelian
direct systems is abelian. For a directed index preorder, our concrete
direct limit functor preserves exact sequences. The proof uses eventual
vanishing of representatives and works without a size restriction on
the index set relative to the groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open CategoryTheory Limits AddCommGroup.DirectLimit

universe u v

variable {I : Type u} [Preorder I] [DecidableEq I]

instance : (directLimitFunctor.{u, v} I).Additive where
  map_add := by
    intro A B g h
    apply AddCommGrpCat.hom_ext
    apply AddCommGroup.DirectLimit.hom_ext (f := transition A)
    intro i
    apply AddMonoidHom.ext
    intro x
    change (directLimitFunctor I).map (g + h) (of _ (transition A) i x) =
      (directLimitFunctor I).map g (of _ (transition A) i x) +
        (directLimitFunctor I).map h (of _ (transition A) i x)
    rw [directLimitFunctor_map_of, directLimitFunctor_map_of, directLimitFunctor_map_of,
      NatTrans.app_add]
    exact map_add (of _ (transition B) i) _ _

variable [IsDirectedOrder I] [Nonempty I]

/-- Exactness of the direct limit functor on short complexes of systems. -/
theorem exact_map_directLimitFunctor {S : ShortComplex (I ⥤ AddCommGrpCat.{v})}
    (h : S.Exact) : (S.map (directLimitFunctor I)).Exact := by
  apply (ShortComplex.ab_exact_iff_function_exact _).mpr
  refine map_exact (f := fun i ↦ (S.f.app i).hom) (g := fun i ↦ (S.g.app i).hom)
    (transition_naturality S.f) (transition_naturality S.g) ?_
  intro i
  exact (ShortComplex.ab_exact_iff_function_exact _).mp (h.map ((evaluation _ _).obj i))

instance : (directLimitFunctor.{u, v} I).PreservesHomology :=
  CategoryTheory.Functor.preservesHomology_of_map_exact _ fun _ ↦ exact_map_directLimitFunctor

instance : PreservesFiniteLimits (directLimitFunctor.{u, v} I) :=
  CategoryTheory.Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (directLimitFunctor.{u, v} I) :=
  CategoryTheory.Functor.preservesFiniteColimits_of_preservesHomology _

/-- A short exact sequence of direct systems remains short exact after
taking direct limits. -/
theorem shortExact_map_directLimitFunctor {S : ShortComplex (I ⥤ AddCommGrpCat.{v})}
    (h : S.ShortExact) : (S.map (directLimitFunctor I)).ShortExact := by
  have := h.mono_f
  have := h.epi_g
  exact h.map _

end ProCGroups.DirectSystems
