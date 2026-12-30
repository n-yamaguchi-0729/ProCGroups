/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits

/-! # Additive maps of inverse limits with a change of index

A stage of the target uses the corresponding source stage specified by
a monotone map. No cofinality condition on this map is required. -/

@[expose] public section

noncomputable section

universe u v w z

namespace ProCGroups.InverseSystems.InverseSystem

attribute [local instance] instAddCommGroupAddInverseLimit

variable {I : Type u} [Preorder I] {J : Type v} [Preorder J]
    (S : InverseSystem.{u, w} (I := I)) [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
    (T : InverseSystem.{v, z} (I := J)) [∀ j, AddCommGroup (T.X j)] [IsAddGroupSystem T]
    (σ : J → I) (hσ : Monotone σ) (f : ∀ j, S.X (σ j) →ₜ+ T.X j)
    (h : ∀ {i j} (a : i ≤ j) (x : S.X (σ j)), f i (S.map (hσ a) x) = T.map a (f j x))

/-- The continuous additive homomorphism defined by a family of commuting squares. -/
def addMapOfStages
    (h : ∀ {i j} (a : i ≤ j) (x : S.X (σ j)), f i (S.map (hσ a) x) = T.map a (f j x)) :
    S.inverseLimit →ₜ+ T.inverseLimit :=
  T.addGroupLift
    (fun j => (f j).comp ⟨projectionAddHom (S := S) (σ j), S.continuous_projection _⟩)
    (by
      intro i j a
      funext x
      exact (h a (S.projection (σ j) x)).symm.trans
        (congrArg (f i) (S.projection_compatible x (σ i) (σ j) (hσ a))))

@[simp]
theorem projection_addMapOfStages (j : J) (x : S.inverseLimit) :
    T.projection j (S.addMapOfStages T σ hσ f h x) = f j (S.projection (σ j) x) := rfl

theorem addMapOfStages_unique (g : S.inverseLimit →ₜ+ T.inverseLimit)
    (hg : ∀ j x, T.projection j (g x) = f j (S.projection (σ j) x)) :
    g = S.addMapOfStages T σ hσ f h :=
  DFunLike.ext _ _ fun x => T.ext fun j => hg j x

end ProCGroups.InverseSystems.InverseSystem
