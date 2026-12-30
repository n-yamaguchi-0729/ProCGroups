/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits

/-! # Comparison of additive inverse limits in different universes

The stages may be discrete groups of cycles in one system and larger
cohomology groups in the other. This comparison does not require compactness.
-/

@[expose] public section

noncomputable section

universe u v w

namespace ProCGroups.InverseSystems.InverseSystem

attribute [local instance] instAddCommGroupAddInverseLimit

variable {J : Type u} [Preorder J]
    (S : InverseSystem.{u, v} (I := J)) [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
    (T : InverseSystem.{u, w} (I := J)) [∀ i, AddCommGroup (T.X i)] [IsAddGroupSystem T]
    (e : ∀ i, S.X i ≃ₜ+ T.X i)
    (h : ∀ {i j} (a : i ≤ j) (x : S.X j), e i (S.map a x) = T.map a (e j x))

/-- Pass a natural family of additive homeomorphisms to the limits. -/
def addEquivOfStages (h : ∀ {i j} (a : i ≤ j) (x : S.X j), e i (S.map a x) = T.map a (e j x)) :
    S.inverseLimit ≃ₜ+ T.inverseLimit := by
  have hf : T.CompatibleMaps fun i => (e i) ∘ S.projection i := by
    intro i j a
    funext x
    exact (h a (S.projection j x)).symm.trans (congrArg (e i) (S.projection_compatible x i j a))
  have hg : S.CompatibleMaps fun i => (e i).symm ∘ T.projection i := by
    intro i j a
    funext x
    apply (e i).injective
    simp only [Function.comp_apply, h, ContinuousAddEquiv.apply_symm_apply,
      T.projection_compatible]
  exact
    { toFun := T.inverseLimitLift _ hf
      invFun := S.inverseLimitLift _ hg
      left_inv := fun x => S.ext fun i => (e i).symm_apply_apply (S.projection i x)
      right_inv := fun x => T.ext fun i => (e i).apply_symm_apply (T.projection i x)
      map_add' := fun x y => T.ext fun i => map_add (e i) (S.projection i x) (S.projection i y)
      continuous_toFun := T.continuous_inverseLimitLift _
        (fun i => (e i).continuous.comp (S.continuous_projection i)) hf
      continuous_invFun := S.continuous_inverseLimitLift _
        (fun i => (e i).symm.continuous.comp (T.continuous_projection i)) hg }

@[simp]
theorem projection_addEquivOfStages (i : J) (x : S.inverseLimit) :
    T.projection i (S.addEquivOfStages T e h x) = e i (S.projection i x) := rfl

@[simp]
theorem projection_addEquivOfStages_symm (i : J) (x : T.inverseLimit) :
    S.projection i ((S.addEquivOfStages T e h).symm x) = (e i).symm (T.projection i x) := rfl

end ProCGroups.InverseSystems.InverseSystem
