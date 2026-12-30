/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.AdditiveKernelComparison

/-! # Bidirectional comparison from mutually cofinal kernels -/

@[expose] public section

noncomputable section

universe u v w w' z

namespace ProCGroups.InverseSystems.InverseSystem

attribute [local instance] instAddCommGroupAddInverseLimit

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (S : InverseSystem.{u, v} (I := I)) [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
    [∀ i, DiscreteTopology (S.X i)]
    {G : Type z} [AddCommGroup G] (a : G →+ S.inverseLimit)
    (hs : ∀ i, Function.Surjective ((projectionAddHom (S := S) i).comp a))

variable {J : Type w} [Preorder J]
    (T : InverseSystem.{w, w'} (I := J)) [∀ j, AddCommGroup (T.X j)] [IsAddGroupSystem T]
    [∀ j, DiscreteTopology (T.X j)]
    (b : G →+ T.inverseLimit)

variable [Nonempty J] [IsDirectedOrder J]
    (ht : ∀ j, Function.Surjective ((projectionAddHom (S := T) j).comp b))
    (hab : ∀ j, ∃ i, ((projectionAddHom (S := S) i).comp a).ker ≤
      ((projectionAddHom (S := T) j).comp b).ker)
    (hba : ∀ i, ∃ j, ((projectionAddHom (S := T) j).comp b).ker ≤
      ((projectionAddHom (S := S) i).comp a).ker)

include hs ht hab hba in
/-- Identify the limits by the unique map agreeing on the common presentation. -/
def addEquivOfCofinalKernels : S.inverseLimit ≃ₜ+ T.inverseLimit := by
  let p := (S.existsUnique_add_extension_iff a hs T b).mpr hab
  let q := (T.existsUnique_add_extension_iff b ht S a).mpr hba
  let f := p.exists.choose
  let g := q.exists.choose
  have hf : ∀ x, f (a x) = b x := p.exists.choose_spec
  have hg : ∀ x, g (b x) = a x := q.exists.choose_spec
  have : T2Space S.inverseLimit := S.t2Space_inverseLimit
  have : T2Space T.inverseLimit := T.t2Space_inverseLimit
  have hgf : g ∘ f = id :=
    (S.denseRange_of_surjective_coordinates a hs).equalizer
      (g.continuous.comp f.continuous) continuous_id
      (funext fun x => (congrArg g (hf x)).trans (hg x))
  have hfg : f ∘ g = id :=
    (T.denseRange_of_surjective_coordinates b ht).equalizer
      (f.continuous.comp g.continuous) continuous_id
      (funext fun x => (congrArg f (hg x)).trans (hf x))
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => congrFun hgf x
      right_inv := fun x => congrFun hfg x
      map_add' := map_add f
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }

theorem addEquivOfCofinalKernels_apply (x : G) :
    S.addEquivOfCofinalKernels a hs T b ht hab hba (a x) = b x :=
  ((S.existsUnique_add_extension_iff a hs T b).mpr hab).exists.choose_spec x

theorem addEquivOfCofinalKernels_symm_apply (x : G) :
    (S.addEquivOfCofinalKernels a hs T b ht hab hba).symm (b x) = a x :=
  ((T.existsUnique_add_extension_iff b ht S a).mpr hba).exists.choose_spec x

end ProCGroups.InverseSystems.InverseSystem
