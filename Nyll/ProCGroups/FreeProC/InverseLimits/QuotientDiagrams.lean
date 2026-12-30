/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.InverseSystems.SeparatingQuotientLimits

/-!
# A quotient diagram from continuous epimorphisms with decreasing kernels
-/

@[expose] public section

noncomputable section

namespace ProCGroups.InverseSystems.EpimorphismFamily

universe u v w

variable {I : Type u} [Preorder I] {G : Type w} [Group G]
    [TopologicalSpace G] [CompactSpace G] {Q : I → Type v}
    [∀ i, Group (Q i)] [∀ i, TopologicalSpace (Q i)] [∀ i, T2Space (Q i)]
    (q : ∀ i, G →ₜ* Q i) (hs : ∀ i, Function.Surjective (q i))
    (hd : Antitone fun i ↦ (q i).toMonoidHom.ker)

/-- Transition homomorphisms are determined by the original quotients. -/
def transition {i j : I} (hij : i ≤ j) : Q j →ₜ* Q i :=
  (Abelian.existsUnique_continuous_factor_of_ker_le (q j) (hs j) (q i) (hd hij)).exists.choose

/-- Transition maps commute with evaluation of a group element. -/
theorem transition_apply {i j : I} (hij : i ≤ j) (g : G) :
    transition q hs hd hij (q j g) = q i g :=
  DFunLike.congr_fun
    (Abelian.existsUnique_continuous_factor_of_ker_le
      (q j) (hs j) (q i) (hd hij)).exists.choose_spec g

/-- A family of epimorphisms with antitone kernels gives an inverse
system, without choosing transition maps as additional data. -/
abbrev system : InverseSystem.{u, v} (I := I) where
  X := Q
  topologicalSpace := inferInstance
  map hij := transition q hs hd hij
  continuous_map hij := (transition q hs hd hij).continuous
  map_id i := by
    funext x
    obtain ⟨g, rfl⟩ := hs i x
    exact transition_apply q hs hd _ g
  map_comp := by
    intro i j k hij hjk
    funext x
    obtain ⟨g, rfl⟩ := hs k x
    rw [Function.comp_apply, transition_apply, transition_apply, transition_apply]

/-- The resulting transitions preserve group operations. -/
theorem isGroupSystem : IsGroupSystem (system q hs hd) where
  map_one hij := map_one (transition q hs hd hij)
  map_mul hij := map_mul (transition q hs hd hij)
  map_inv hij := map_inv (transition q hs hd hij)

/-- The original epimorphisms make up a compatible cone. -/
theorem compatible : (system q hs hd).CompatibleMaps (fun i ↦ q i) :=
  fun _ _ hij ↦ funext (transition_apply q hs hd hij)

/-- The transitions are automatically surjective. -/
theorem surjective_map {i j : I} (hij : i ≤ j) :
    Function.Surjective ((system q hs hd).map hij) := by
  intro x
  obtain ⟨g, rfl⟩ := hs i x
  exact ⟨q j g, transition_apply q hs hd hij g⟩

end ProCGroups.InverseSystems.EpimorphismFamily
