/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.Definitions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# The universal property of free profinite modules

One formulation works for both cases of Ribes–Zalesskii, §5.2. A subset
of the generators is prescribed to map to zero. Take the empty set for a
free module and a singleton for a free pointed module. Fixing the target as
a parameter permits maps to modules in any universe.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

/-- Every continuous map vanishing on the specified subset has a unique
continuous linear extension. -/
def HasLiftTo (R : Type*) [Ring R] {X : Type*} [TopologicalSpace X] (Z : Set X)
    {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] (ι : X → M)
    (N : Type*) [AddCommGroup N] [Module R N] [TopologicalSpace N] : Prop :=
  ∀ f : X → N, Continuous f → (∀ x ∈ Z, f x = 0) →
    ∃! F : M →L[R] N, ∀ x, F (ι x) = f x

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable {Z : Set X} {ι : X → M}

/-- The comparison with the unpointed extension property. -/
theorem hasLiftTo_empty_iff :
    HasLiftTo R (∅ : Set X) ι N ↔
      ∀ f : X → N, Continuous f → ∃! F : M →L[R] N, ∀ x, F (ι x) = f x :=
  ⟨fun h f hf ↦ h f hf (fun _ hx ↦ False.elim hx), fun h f hf _ ↦ h f hf⟩

/-- The comparison with the pointed extension property. -/
theorem hasLiftTo_singleton_iff (p : X) :
    HasLiftTo R {p} ι N ↔
      ∀ f : X → N, Continuous f → f p = 0 → ∃! F : M →L[R] N, ∀ x, F (ι x) = f x := by
  constructor
  · intro h f hf hp
    apply h f hf
    rintro x (rfl : x = p)
    exact hp
  · exact fun h f hf hz ↦ h f hf (hz p rfl)

/-- An extension picked by the universal property. -/
def HasLiftTo.lift (h : HasLiftTo R Z ι N) (f : X → N) (hf : Continuous f)
    (hz : ∀ x ∈ Z, f x = 0) : M →L[R] N :=
  (h f hf hz).exists.choose

/-- The chosen extension agrees with the original function on each generator. -/
theorem HasLiftTo.lift_apply (h : HasLiftTo R Z ι N) (f : X → N) (hf : Continuous f)
    (hz : ∀ x ∈ Z, f x = 0) (x : X) : h.lift f hf hz (ι x) = f x :=
  (h f hf hz).exists.choose_spec x

omit [TopologicalSpace X] in
/-- Two linear maps coincide if the generators have dense span and the maps
agree on all generators. -/
theorem ext_of_dense [T2Space N] (hd : Dense (Submodule.span R (Set.range ι) : Set M))
    {f g : M →L[R] N} (h : ∀ x, f (ι x) = g (ι x)) : f = g := by
  have he : Set.EqOn f.toLinearMap g.toLinearMap (Set.range ι) := by
    rintro _ ⟨x, rfl⟩
    exact h x
  have hs : Set.EqOn f g (Submodule.span R (Set.range ι) : Set M) :=
    fun _ hx ↦ LinearMap.eqOn_span he hx
  exact ContinuousLinearMap.ext fun x ↦ hs.closure f.continuous g.continuous (hd x)

/-- Uniqueness on the generators follows directly from the extension property. -/
theorem HasLiftTo.ext (h : HasLiftTo R Z ι N) (hc : Continuous ι)
    (hz : ∀ x ∈ Z, ι x = 0) {f g : M →L[R] N}
    (e : ∀ x, f (ι x) = g (ι x)) : f = g :=
  (h (g ∘ ι) (g.continuous.comp hc)
    (fun x hx ↦ (congrArg g (hz x hx)).trans (map_zero g))).unique e (fun _ ↦ rfl)

end FreeModule

end CompletedGroupAlgebra
