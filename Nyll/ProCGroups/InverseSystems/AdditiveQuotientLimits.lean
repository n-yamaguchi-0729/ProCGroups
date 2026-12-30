/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Directed systems of additive quotients of a compact group -/

@[expose] public section

noncomputable section

namespace ProCGroups.InverseSystems.InverseSystem

universe u v w

attribute [local instance] instAddCommGroupAddInverseLimit

variable {I : Type u} [Preorder I]
    (S : InverseSystem.{u, v} (I := I)) [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
    {G : Type w} [AddCommGroup G] [TopologicalSpace G]
    (q : ∀ i, G →ₜ+ S.X i) (hc : S.CompatibleMaps fun i => q i)

/-- The continuous additive map to the inverse limit. -/
def addGroupLift : G →ₜ+ S.inverseLimit where
  toFun := S.inverseLimitLift _ hc
  map_zero' := S.ext fun i => map_zero (q i)
  map_add' x y := S.ext fun i => map_add (q i) x y
  continuous_toFun := S.continuous_inverseLimitLift _ (fun i => (q i).continuous) hc

@[simp]
theorem projection_addGroupLift (i : I) (x : G) :
    S.projection i (S.addGroupLift q hc x) = q i x := rfl

theorem injective_addGroupLift_iff :
    Function.Injective (S.addGroupLift q hc) ↔ ∀ x : G, (∀ i, q i x = 0) → x = 0 := by
  constructor
  · intro h x hx
    exact h (S.ext fun i => (hx i).trans (map_zero (q i)).symm)
  · intro h
    exact (injective_iff_map_eq_zero _).mpr fun x hx =>
      h x fun i => congrArg (S.projection i) hx

variable [CompactSpace G] [Nonempty I] [IsDirectedOrder I] [∀ i, T2Space (S.X i)]
    (hs : ∀ i, Function.Surjective (q i))

include hs in
theorem surjective_addGroupLift : Function.Surjective (S.addGroupLift q hc) :=
  S.surjective_inverseLimitLift _ (fun i => (q i).continuous) hc hs directed_id

/-- A compact group is recovered by any separating family of Hausdorff quotients. -/
def addEquivOfSeparating (hs : ∀ i, Function.Surjective (q i))
    (h : ∀ g : G, (∀ i, q i g = 0) → g = 0) : G ≃ₜ+ S.inverseLimit := by
  let e := Equiv.ofBijective (S.addGroupLift q hc)
    ⟨(S.injective_addGroupLift_iff q hc).mpr h, S.surjective_addGroupLift q hc hs⟩
  have he : Continuous e := (S.addGroupLift q hc).continuous
  exact ContinuousAddEquiv.mk' (e.toHomeomorphOfContinuousClosed he he.isClosedMap)
    (fun x y => map_add (S.addGroupLift q hc) x y)

@[simp]
theorem projection_addEquivOfSeparating (h : ∀ g : G, (∀ i, q i g = 0) → g = 0)
    (i : I) (x : G) :
    S.projection i (S.addEquivOfSeparating q hc hs h x) = q i x := rfl

end ProCGroups.InverseSystems.InverseSystem
