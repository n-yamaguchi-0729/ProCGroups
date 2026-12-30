/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.ProjectionNeighborhood
public import Nyll.ProCGroups.Generation.QuotientCriteria
public import Nyll.ProCGroups.InverseSystems.Quotients
public import Nyll.ProCGroups.InverseSystems.FiniteStageFactorization

/-!
# Generation in an inverse limit of marked profinite groups

A compatible family of generating maps induces a generating map on
inverse limits, including when the transition maps are not surjective.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem.Morphism

open Generation ProC

universe u v w

variable {I : Type u} [Preorder I] [Nonempty I] {S : InverseSystem.{u, v} (I := I)}
    {T : InverseSystem.{u, w} (I := I)}
    [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    [∀ i, Group (T.X i)] [IsGroupSystem T] [∀ i, IsTopologicalGroup (T.X i)]
    [∀ i, CompactSpace (T.X i)] [∀ i, T2Space (T.X i)]
    [∀ i, TotallyDisconnectedSpace (T.X i)] (θ : S.Morphism T)
    (hdir : Directed (· ≤ ·) (_root_.id : I → I))

include hdir in
/-- If each component of a morphism of systems has generating image,
the induced map on the limits has generating image. -/
theorem topologicallyGenerates_limMap
    (hg : ∀ i, TopologicallyGenerates (Set.range (θ.map i))) :
    TopologicallyGenerates (Set.range (S.limMap θ)) := by
  apply topologicallyGenerates_iff_forall_quotientProj_image.mpr
  intro U
  let q := OpenNormalSubgroup.quotientProj U
  obtain ⟨i, f, hf, hfac⟩ := T.factors_through_projection_finite_group_hom hdir
    q.toMonoidHom q.continuous
  let V := (f ∘ θ.map i) ⁻¹' (q '' Set.range (S.limMap θ))
  have ho : IsOpen V := (isOpen_discrete _).preimage (hf.comp (θ.continuous_map i))
  have hsub : Set.range (S.projection i) ⊆ V := by
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    exact congrFun hfac (S.limMap θ x)
  obtain ⟨j, hij, hj⟩ := S.exists_range_map_subset_open hdir i ho hsub
  let g := (⟨f, hf⟩ : T.X i →ₜ* _).comp
    ⟨T.transitionHom hij, T.continuous_transitionHom hij⟩
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := OpenNormalSubgroup.quotientProj_surjective U y
    refine ⟨T.projection j x, ?_⟩
    change f (T.map hij (T.projection j x)) = q x
    rw [T.projection_compatible]
    exact (congrFun hfac x).symm
  apply topologicallyGenerates_mono
    (topologicallyGenerates_image_of_continuousMonoidHom_surjective g hs (hg j))
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  change f (T.map hij (θ.map j x)) ∈ q '' Set.range (S.limMap θ)
  rw [θ.comm_apply]
  exact hj ⟨x, rfl⟩

end ProCGroups.InverseSystems.InverseSystem.Morphism
