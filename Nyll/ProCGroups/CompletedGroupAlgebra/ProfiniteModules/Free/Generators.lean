/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.UniversalProperty

/-!
# Generation and uniqueness for free profinite modules

Taking the closed span as a target proves the generation assertion of
Ribes–Zalesskii, Lemma 5.2.1(a). Two solutions of the universal property
are uniquely isomorphic over their chosen generators.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable {Z : Set X} {ι : X → M}

/-- A generator map with the extension property has dense linear span.
It is enough to test the property on the module and on the closed span. -/
theorem dense_span_of_hasLiftTo [ContinuousAdd M] [ContinuousConstSMul R M]
    (hc : Continuous ι) (hz : ∀ x ∈ Z, ι x = 0) (hm : HasLiftTo R Z ι M)
    (hs : HasLiftTo R Z ι (Submodule.span R (Set.range ι)).topologicalClosure) :
    Dense (Submodule.span R (Set.range ι) : Set M) := by
  let P := (Submodule.span R (Set.range ι)).topologicalClosure
  let f : X → P := fun x ↦ ⟨ι x, subset_closure (Submodule.subset_span (Set.mem_range_self x))⟩
  have hf : Continuous f := hc.subtype_mk _
  have hzero (x : X) (hx : x ∈ Z) : f x = 0 := Subtype.ext (hz x hx)
  let F := hs.lift f hf hzero
  have he : P.subtypeL.comp F = ContinuousLinearMap.id R M :=
    hm.ext hc hz fun x ↦ congrArg Subtype.val (hs.lift_apply f hf hzero x)
  intro m
  have hem : (F m).val = m := DFunLike.congr_fun he m
  rw [← hem]
  exact (F m).property

variable {κ : X → N}

/-- Extending in both directions fixes every point of the first module. -/
theorem lift_left_inverse (hi : Continuous ι) (hk : Continuous κ)
    (hiz : ∀ x ∈ Z, ι x = 0) (hkz : ∀ x ∈ Z, κ x = 0)
    (hm : HasLiftTo R Z ι M) (hf : HasLiftTo R Z ι N) (hg : HasLiftTo R Z κ M) :
    Function.LeftInverse (hg.lift ι hi hiz) (hf.lift κ hk hkz) := by
  have he : (hg.lift ι hi hiz).comp (hf.lift κ hk hkz) = ContinuousLinearMap.id R M := by
    apply hm.ext hi hiz
    intro x
    rw [ContinuousLinearMap.comp_apply, HasLiftTo.lift_apply, HasLiftTo.lift_apply]
    rfl
  exact fun m ↦ DFunLike.congr_fun he m

/-- The canonical isomorphism between modules free on the same generators. -/
def uniqueEquiv (hi : Continuous ι) (hk : Continuous κ)
    (hiz : ∀ x ∈ Z, ι x = 0) (hkz : ∀ x ∈ Z, κ x = 0)
    (hm : HasLiftTo R Z ι M) (hn : HasLiftTo R Z κ N)
    (hf : HasLiftTo R Z ι N) (hg : HasLiftTo R Z κ M) : M ≃L[R] N where
  toFun := hf.lift κ hk hkz
  invFun := hg.lift ι hi hiz
  left_inv := lift_left_inverse hi hk hiz hkz hm hf hg
  right_inv := lift_left_inverse hk hi hkz hiz hn hg hf
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (hf.lift κ hk hkz).continuous
  continuous_invFun := (hg.lift ι hi hiz).continuous

/-- The isomorphism carrying one generating map to the other is unique. -/
theorem existsUnique_equiv (hi : Continuous ι) (hk : Continuous κ)
    (hiz : ∀ x ∈ Z, ι x = 0) (hkz : ∀ x ∈ Z, κ x = 0)
    (hm : HasLiftTo R Z ι M) (hn : HasLiftTo R Z κ N)
    (hf : HasLiftTo R Z ι N) (hg : HasLiftTo R Z κ M) :
    ∃! e : M ≃L[R] N, ∀ x, e (ι x) = κ x := by
  refine ⟨uniqueEquiv hi hk hiz hkz hm hn hf hg, hf.lift_apply κ hk hkz, ?_⟩
  intro e he
  apply ContinuousLinearEquiv.coe_injective
  exact (hf κ hk hkz).unique he (hf.lift_apply κ hk hkz)

end FreeModule

end CompletedGroupAlgebra
