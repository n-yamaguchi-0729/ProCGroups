/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomInverseLimit
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Restriction and projection on a product index

For a monotone family of submodules in the source and an inverse system in
the target, the transition maps are restriction followed by projection.
This is the inverse system of Ribes–Zalesskii, Lemma 5.1.4(b).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R : Type*} [Ring R] {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, Module R (S.X i)]
  [IsModuleSystem R S] [∀ i, IsTopologicalAddGroup (S.X i)]

variable {J : Type*} [Preorder J] {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module R B]
  (C : J → Submodule R B) (hC : Monotone C)

/-- A continuous inclusion between submodules in the source family. -/
def inclusion {j k : J} (h : j ≤ k) : C j →L[R] C k where
  toLinearMap := Submodule.inclusion (hC h)
  cont := continuous_subtypeVal.subtype_mk _

/-- Restrict the source and project the target of a continuous homomorphism. -/
def restrictTransition {p q : I × J} (h : p ≤ q) :
    CompactOpenHom R (C q.2) (S.X q.1) →ₜ+ CompactOpenHom R (C p.2) (S.X p.1) :=
  (postcomp (C p.2) (transitionLinear R S h.1)).comp
    (precomp (S.X q.1) (inclusion C hC h.2))

/-- The inverse system with entries consisting of maps from one submodule
into one stage. -/
abbrev restrictionSystem : InverseSystem (I := I × J) where
  X p := CompactOpenHom R (C p.2) (S.X p.1)
  topologicalSpace _ := inferInstance
  map h := restrictTransition S C hC h
  continuous_map h := (restrictTransition S C hC h).continuous
  map_id p := funext fun f ↦ ext fun x ↦ S.map_id_apply p.1 (f x)
  map_comp h k := funext fun f ↦ ext fun x ↦
    S.map_comp_apply h.1 k.1 (f (inclusion C hC (h.2.trans k.2) x))

instance : IsAddGroupSystem (restrictionSystem S C hC) where
  map_zero h := map_zero (restrictTransition S C hC h)
  map_add h := map_add (restrictTransition S C hC h)
  map_neg h := map_neg (restrictTransition S C hC h)

/-- Restriction and projection at a specified pair of indices. -/
def restrictAt (p : I × J) : CompactOpenHom R B S.inverseLimit →ₜ+
    CompactOpenHom R (C p.2) (S.X p.1) :=
  (precomp (S.X p.1) (C p.2).subtypeL).comp (postcomp B (projectionLinear R S p.1))

/-- The natural comparison map into the inverse limit indexed by pairs. -/
def restrictHom : CompactOpenHom R B S.inverseLimit →ₜ+
    (restrictionSystem S C hC).inverseLimit where
  toFun f := ⟨fun p ↦ restrictAt S C p f,
    fun p q h ↦ ext fun x ↦ S.projection_compatible (f x.val) p.1 q.1 h.1⟩
  map_zero' := Subtype.ext (funext fun p ↦ map_zero (restrictAt S C p))
  map_add' f g := Subtype.ext (funext fun p ↦ map_add (restrictAt S C p) f g)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p ↦ (restrictAt S C p).continuous

/-- Formula for each component of the comparison. -/
theorem restrictHom_apply (f : CompactOpenHom R B S.inverseLimit) (i : I) (j : J) (x : C j) :
    (restrictHom S C hC f).val (i, j) x = S.projection i (f x.val) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
