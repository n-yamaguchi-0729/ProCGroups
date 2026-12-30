/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.UniversalProperty
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomInverseSystem

/-!
# Extending maps into inverse limits

The unique extension property is preserved by changes of target through
topological linear equivalences and by inverse limits of target modules.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable {Z : Set X} {ι : X → M}

/-- Transport the extension property to a topologically isomorphic target. -/
theorem HasLiftTo.of_equiv {P : Type*} [AddCommGroup P] [Module R P] [TopologicalSpace P]
    (h : HasLiftTo R Z ι N) (e : N ≃L[R] P) : HasLiftTo R Z ι P := by
  intro f hf hz
  have hzero (x : X) (hx : x ∈ Z) : e.symm (f x) = 0 := by rw [hz x hx, map_zero]
  obtain ⟨F, hF, hu⟩ := h (e.symm ∘ f) (e.symm.continuous.comp hf) hzero
  refine ⟨e.toContinuousLinearMap.comp F, ?_, ?_⟩
  · intro x
    change e (F (ι x)) = f x
    rw [hF]
    exact e.apply_symm_apply (f x)
  · intro G hG
    have he : e.symm.toContinuousLinearMap.comp G = F :=
      hu _ fun x ↦ congrArg e.symm (hG x)
    rw [← he]
    exact ContinuousLinearMap.ext fun x ↦ (e.apply_symm_apply (G x)).symm

variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module R (S.X i)] [IsModuleSystem R S]

/-- If every target stage has unique extensions, so does the inverse limit.
No hypothesis of surjectivity or directedness is needed. -/
theorem hasLiftTo_inverseLimit (h : ∀ i, HasLiftTo R Z ι (S.X i)) :
    HasLiftTo R Z ι S.inverseLimit := by
  intro f hf hz
  have hp (i : I) : ∃! F : M →L[R] S.X i, ∀ x, F (ι x) = S.projection i (f x) :=
    h i (S.projection i ∘ f) ((S.continuous_projection i).comp hf)
      (fun x hx ↦ (congrArg (S.projection i) (hz x hx)).trans rfl)
  choose u hu using fun i ↦ (hp i).exists
  have he {i j : I} (hij : i ≤ j) :
      (CompactOpenHom.transitionLinear R S hij).comp (u j) = u i := by
    refine (hp i).unique ?_ (hu i)
    intro x
    change S.map hij (u j (ι x)) = _
    rw [hu, S.projection_compatible]
  let F : M →L[R] S.inverseLimit := {
    toFun m := ⟨fun i ↦ u i m, fun _ _ hij ↦ DFunLike.congr_fun (he hij) m⟩
    map_add' x y := Subtype.ext (funext fun i ↦ map_add (u i) x y)
    map_smul' r x := Subtype.ext (funext fun i ↦ map_smul (u i) r x)
    cont := by
      apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ (u i).continuous }
  refine ⟨F, fun x ↦ S.ext fun i ↦ hu i x, ?_⟩
  intro G hG
  apply ContinuousLinearMap.ext
  intro m
  apply S.ext
  intro i
  have hi : (CompactOpenHom.projectionLinear R S i).comp G = u i :=
    (hp i).unique (fun x ↦ congrArg (S.projection i) (hG x)) (hu i)
  exact DFunLike.congr_fun hi m

end FreeModule

end CompletedGroupAlgebra
