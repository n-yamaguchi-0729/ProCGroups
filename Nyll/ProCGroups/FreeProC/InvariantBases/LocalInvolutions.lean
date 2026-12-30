/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Local involutions on compact abelian groups
-/

@[expose] public section

namespace ProCGroups.FreeProC

universe u v

variable {X : Type u} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]

/-- On a clopen neighborhood of two points one can interchange them by an
involution supported on the neighborhood. Restrict reflection in their
sum to the intersection of the neighborhood with its own reflection. -/
theorem exists_clopen_involution {U : Set X} (hu : IsClopen U) {x y : X} (hx : x ∈ U)
    (hy : y ∈ U) : ∃ e : X ≃ₜ X, Function.Involutive e ∧ e x = y ∧ ∀ z ∉ U, e z = z := by
  classical
  let r : X → X := fun z ↦ x + y - z
  have hc : Continuous r := continuous_const.sub continuous_id
  have hr : Function.Involutive r := fun z ↦ sub_sub_cancel (x + y) z
  have he : r x = y := add_sub_cancel_left _ _
  let V := U ∩ r ⁻¹' U
  have hv : IsClopen V := hu.inter (hu.preimage hc)
  have ht : x ∈ V := ⟨hx, show r x ∈ U by rwa [he]⟩
  let f := V.piecewise r id
  have hf : Continuous f := by
    apply continuous_piecewise _ hc.continuousOn continuous_id.continuousOn
    rw [hv.frontier_eq]
    exact fun _ h ↦ False.elim h
  have hin {z : X} (h : z ∈ V) : f z = r z := Set.piecewise_eq_of_mem _ _ _ h
  have hout {z : X} (h : z ∉ V) : f z = z := Set.piecewise_eq_of_notMem _ _ _ h
  have hi : Function.Involutive f := by
    intro z
    by_cases hz : z ∈ V
    · have hz' : r z ∈ V := ⟨hz.2, show r (r z) ∈ U by rw [hr]; exact hz.1⟩
      rw [hin hz, hin hz', hr]
    · rw [hout hz, hout hz]
  let e : X ≃ₜ X := ⟨⟨f, f, hi, hi⟩, hf, hf⟩
  exact ⟨e, hi, (hin ht).trans he, fun _ hz ↦ hout fun h ↦ hz h.1⟩

/-- A continuous map from an infinite compact group to a discrete space
takes each value in its image at least twice. -/
theorem exists_other_in_fiber [CompactSpace X] [Infinite X]
    {A : Type v} [TopologicalSpace A] [DiscreteTopology A] {f : X → A}
    (hf : Continuous f) (x : X) : ∃ y, y ≠ x ∧ f y = f x := by
  by_contra h
  have he : (fun z : X ↦ f (x + z)) ⁻¹' {f x} = {0} := by
    ext z
    constructor
    · intro hz
      have : x + z = x := Classical.byContradiction fun hn ↦ h ⟨_, hn, hz⟩
      exact add_left_cancel (this.trans (add_zero x).symm)
    · rintro rfl
      exact congrArg f (add_zero x)
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton_zero.mpr (by
    rw [← he]
    exact (isOpen_discrete _).preimage (hf.comp (continuous_const.add continuous_id)))
  have : Finite X := finite_of_compact_of_discrete
  exact not_finite X

end ProCGroups.FreeProC
