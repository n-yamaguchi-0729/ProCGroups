/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.UniversalUniqueness
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenSubmoduleLimit

/-!
# Testing universal pairings on finite targets

Lift a pairing to all finite quotient modules and assemble those lifts
using the uniqueness at each stage, as in the reduction in
Ribes–Zalesskii, §5.5.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace MiddleLinear
namespace IsUniversal

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

universe u v

variable {R : Type*} [Ring R] [TopologicalSpace R]
variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable {T : Type u} [AddCommGroup T] [TopologicalSpace T] [Module R T]
variable {p : A → B → T}

variable [CompactSpace R] [IsTopologicalRing R]
variable {M : Type v} [AddCommGroup M] [TopologicalSpace M] [Module R M]
variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
variable [ContinuousSMul R M]

omit [AddCommGroup A] [TopologicalSpace A] [AddCommGroup B] [TopologicalSpace B] in
/-- A pairing lifts uniquely to a profinite module if it lifts uniquely
to each of that module's open quotients. -/
theorem of_quotients {f : A → B → M}
    (h : ∀ i, ∃! g : T →L[R] M ⧸ openSubmoduleFamily R M i,
      ∀ a b, g (p a b) = (openSubmoduleFamily R M i).mkQ (f a b)) :
    ∃! g : T →L[R] M, ∀ a b, g (p a b) = f a b := by
  let N := openSubmoduleFamily R M
  let S := openSubmoduleSystem R M
  let e := openSubmoduleLimitEquiv R M
  let g (i) := (h i).exists.choose
  have hg (i) : ∀ a b, g i (p a b) = (N i).mkQ (f a b) := (h i).exists.choose_spec
  have hc {i j} (hij : i ≤ j) (x : T) : S.map hij (g j x) = g i x := by
    let k : M ⧸ N j →L[R] M ⧸ N i :=
      ⟨Submodule.factor (show N j ≤ N i from hij), S.continuous_map hij⟩
    have he : k.comp (g j) = g i := (h i).unique (fun a b ↦ congrArg k (hg j a b)) (hg i)
    exact DFunLike.congr_fun he x
  let v : T →L[R] S.inverseLimit :=
    { toFun x := ⟨fun i ↦ g i x, fun _ _ hij ↦ hc hij x⟩
      map_add' x y := Subtype.ext (funext fun i ↦ map_add (g i) x y)
      map_smul' r x := Subtype.ext (funext fun i ↦ map_smul (g i) r x)
      cont := (continuous_pi fun i ↦ (g i).continuous).subtype_mk _ }
  refine ⟨e.symm.toContinuousLinearMap.comp v, ?_, ?_⟩
  · intro a b
    exact (congrArg e.symm (show v (p a b) = e (f a b) from
      Subtype.ext (funext fun i ↦ hg i a b))).trans (e.symm_apply_apply _)
  · intro k hk
    apply ContinuousLinearMap.ext
    intro x
    change k x = e.symm (v x)
    apply e.injective
    rw [e.apply_symm_apply]
    refine Subtype.ext (funext fun i ↦ ?_)
    have he : (N i).mkQL.comp k = g i :=
      (h i).unique (fun a b ↦ congrArg (N i).mkQ (hk a b)) (hg i)
    exact DFunLike.congr_fun he x

/-- The universal property is equivalent to its restriction to finite
discrete modules, in the same test universe. -/
theorem iff_finite :
    IsUniversal.{v} R Λ p ↔ MiddleLinear Λ p ∧
      ∀ {D : Type v} [AddCommGroup D] [TopologicalSpace D] [Module R D]
        [Finite D] [DiscreteTopology D] [ContinuousSMul R D]
        {f : A → B → D}, MiddleLinear Λ f →
        ∃! g : T →L[R] D, ∀ a b, g (p a b) = f a b := by
  constructor
  · intro hp
    exact ⟨hp.1, fun hf ↦ hp.2 hf⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro D _ _ _ _ _ _ _ _ f hf
    apply of_quotients
    intro i
    let N := openSubmoduleFamily R D i
    have : Finite (D ⧸ N) := (openSubmoduleSystem_finite_discrete R D i).1
    have : DiscreteTopology (D ⧸ N) := (openSubmoduleSystem_finite_discrete R D i).2
    let k : D →ₜ+ D ⧸ N := ⟨N.mkQ.toAddMonoidHom, N.continuous_mkQ⟩
    exact h (hf.comp k)

end IsUniversal
end MiddleLinear

end CompletedGroupAlgebra
