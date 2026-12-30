/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits
public import Nyll.ProCGroups.InverseSystems.CofinalityAndDensity

/-! # Comparing additive presentations by the kernels on a common group

The transition maps need not relate the two indexing preorders. Each
target coordinate may use its own source stage. Discreteness and density
suffice, even when the stages are infinite.
-/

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

omit [∀ i, DiscreteTopology (S.X i)] in
include hs in
theorem denseRange_of_surjective_coordinates : DenseRange a := by
  have hc : S.CompatibleMaps fun i x => S.projection i (a x) :=
    fun i j h => funext fun x => S.projection_compatible (a x) i j h
  exact S.denseRange_lift _ hc hs directed_id

include hs in
theorem exists_add_extension_discrete_iff {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] (f : G →+ A) :
    (∃ g : S.inverseLimit →ₜ+ A, ∀ x, g (a x) = f x) ↔
      ∃ i, ((projectionAddHom (S := S) i).comp a).ker ≤ f.ker := by
  constructor
  · rintro ⟨g, hg⟩
    have ho : IsOpen (g ⁻¹' {0}) := (isOpen_discrete _).preimage g.continuous
    obtain ⟨i, U, -, h0, hu⟩ := S.exists_projection_preimage_subset directed_id ho
      (show (0 : S.inverseLimit) ∈ g ⁻¹' {0} from map_zero g)
    refine ⟨i, fun x hx => ?_⟩
    rw [AddMonoidHom.mem_ker, ← hg]
    apply hu
    change S.projection i (a x) ∈ U
    rw [show S.projection i (a x) = 0 from hx]
    exact h0
  rintro ⟨i, hi⟩
  let p := (projectionAddHom (S := S) i).comp a
  let g := p.liftOfSurjective (hs i) ⟨f, hi⟩
  have hg : g.comp p = f := p.liftOfRightInverse_comp _ _ _
  refine ⟨⟨g.comp (projectionAddHom (S := S) i),
    (show Continuous g from continuous_of_discreteTopology).comp (S.continuous_projection i)⟩, ?_⟩
  exact fun x => DFunLike.congr_fun hg x

variable {J : Type w} [Preorder J]
    (T : InverseSystem.{w, w'} (I := J)) [∀ j, AddCommGroup (T.X j)] [IsAddGroupSystem T]
    [∀ j, DiscreteTopology (T.X j)]
    (b : G →+ T.inverseLimit)

include hs in
theorem existsUnique_add_extension_iff :
    (∃! g : S.inverseLimit →ₜ+ T.inverseLimit, ∀ x, g (a x) = b x) ↔
      ∀ j, ∃ i, ((projectionAddHom (S := S) i).comp a).ker ≤
        ((projectionAddHom (S := T) j).comp b).ker := by
  constructor
  · rintro ⟨g, hg, -⟩ j
    apply (S.exists_add_extension_discrete_iff a hs _).mp
    let p : T.inverseLimit →ₜ+ T.X j := ⟨projectionAddHom (S := T) j, T.continuous_projection j⟩
    exact ⟨p.comp g, fun x => congrArg p (hg x)⟩
  intro h
  choose f hf using fun j => (S.exists_add_extension_discrete_iff a hs _).mpr (h j)
  have hd := S.denseRange_of_surjective_coordinates a hs
  have hc : T.CompatibleMaps fun j => f j := by
    intro j k hjk
    apply hd.equalizer ((T.continuous_map hjk).comp (f k).continuous) (f j).continuous
    funext x
    change T.map hjk (f k (a x)) = f j (a x)
    rw [hf, hf]
    exact T.projection_compatible (b x) j k hjk
  refine ⟨T.addGroupLift f hc, fun x => T.ext fun j => hf j x, ?_⟩
  intro g hg
  apply DFunLike.coe_injective
  have : T2Space T.inverseLimit := T.t2Space_inverseLimit
  exact hd.equalizer g.continuous (T.addGroupLift f hc).continuous
    (funext fun x => (hg x).trans (T.ext fun j => (hf j x).symm))

end ProCGroups.InverseSystems.InverseSystem
