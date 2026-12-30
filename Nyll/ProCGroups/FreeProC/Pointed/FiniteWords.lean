/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Nyll.ProCGroups.Completion.Closure

/-!
# Detecting abstract freeness on finite subsets

A finite set of letters suffices to write any particular word. Hence
finite-rank residuality detects freeness whenever each finite subsystem
can be mapped to its own canonical completion.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass

universe u

variable {X F : Type u} [Group F]

/-- Any word belongs to the image of the free group on a finite
subset of the alphabet. -/
theorem exists_finite_alphabet (w : FreeGroup X) :
    ∃ s : Set X, s.Finite ∧ ∃ v : FreeGroup s, FreeGroup.map Subtype.val v = w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, 1, map_one _⟩
  | of x => exact ⟨{x}, Set.finite_singleton x, FreeGroup.of ⟨x, rfl⟩, FreeGroup.map.of⟩
  | inv_of x ih =>
    obtain ⟨s, hs, v, hv⟩ := ih
    exact ⟨s, hs, v⁻¹, by rw [map_inv, hv]⟩
  | mul a b ha hb =>
    obtain ⟨s, hs, v, hv⟩ := ha
    obtain ⟨t, ht, w, hw⟩ := hb
    let i := Set.inclusion (show s ⊆ s ∪ t from Set.subset_union_left)
    let j := Set.inclusion (show t ⊆ s ∪ t from Set.subset_union_right)
    refine ⟨s ∪ t, hs.union ht, FreeGroup.map i v * FreeGroup.map j w, ?_⟩
    rw [map_mul, FreeGroup.map.comp, FreeGroup.map.comp]
    exact congrArg₂ (· * ·) hv hw

/-- Freeness of an abstract family is detected on its finite subfamilies. -/
theorem injective_lift_iff_finite (ι : X → F) :
    Function.Injective (FreeGroup.lift ι) ↔
      ∀ s : Set X, s.Finite →
        Function.Injective (FreeGroup.lift (fun x : s ↦ ι x.val)) := by
  have he (s : Set X) :
      FreeGroup.lift (fun x : s ↦ ι x.val) =
        (FreeGroup.lift ι).comp (FreeGroup.map Subtype.val) :=
    FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of.trans FreeGroup.lift_apply_of.symm
  constructor
  · intro h s _
    rw [he]
    exact h.comp (FreeGroup.map_injective Subtype.val_injective)
  · intro h
    rw [injective_iff_map_eq_one]
    intro w hw
    obtain ⟨s, hs, v, rfl⟩ := exists_finite_alphabet w
    have hi := h s hs
    rw [he, injective_iff_map_eq_one] at hi
    rw [hi v hw, map_one]

/-- Residuality of finite-rank free groups implies freeness of any
family admitting compatible evaluations on each finite subfamily. -/
theorem injective_lift_of_projections {C : FiniteGroupClass.{u}} (hC : C.Formation)
    (hr : ∀ (I : Type u) [Finite I], hC.quotients.IsResiduallyC (G := FreeGroup I))
    (ι : X → F)
    (hp : ∀ s : Set X, s.Finite →
      ∃ p : F →* proCCompletion C hC (FreeGroup s),
        ∀ x : s, p (ι x.val) = canonicalHom hC (FreeGroup s) (FreeGroup.of x)) :
    Function.Injective (FreeGroup.lift ι) := by
  rw [injective_lift_iff_finite]
  intro s hs
  have : Finite s := hs.to_subtype
  obtain ⟨p, h⟩ := hp s hs
  have he : p.comp (FreeGroup.lift (fun x : s ↦ ι x.val)) = canonicalHom hC (FreeGroup s) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, h]
  have hi := (injective_canonicalHom_iff hC (FreeGroup s)).mpr (hr s)
  rw [← he] at hi
  exact fun _ _ hx ↦ hi (congrArg p hx)

/-- An injective word evaluation equips its generated subgroup with
an abstract free group basis on the specified letters. -/
noncomputable def basisOfInjectiveLift {ι : X → F}
    (hι : Function.Injective (FreeGroup.lift ι)) {K : Subgroup F}
    (hk : Subgroup.closure (Set.range ι) = K) : FreeGroupBasis X K :=
  FreeGroupBasis.ofRepr ((MonoidHom.ofInjective hι).trans
    (MulEquiv.subgroupCongr (FreeGroup.range_lift_eq_closure.trans hk))).symm

/-- The constructed free group basis has precisely the original letters. -/
@[simp]
theorem basisOfInjectiveLift_apply {ι : X → F}
    (hι : Function.Injective (FreeGroup.lift ι)) {K : Subgroup F}
    (hk : Subgroup.closure (Set.range ι) = K) (x : X) :
    (basisOfInjectiveLift hι hk x).val = ι x :=
  FreeGroup.lift_apply_of

end ProCGroups.FreeProC
