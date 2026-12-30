/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Examples.CoordinateVectors
public import Nyll.ProCGroups.FreeProC.Converging.FiniteSupportCriterion

/-!
# Lifting finitely supported families from a cartesian power
-/

@[expose] public section

open scoped Topology

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u v

variable {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    {X : Type u} [DecidableEq X]

omit [IsTopologicalGroup A] in
/-- Multiply the chosen coordinate maps over the support. This
lifts a finitely supported family through a cartesian power of the
coefficient group. -/
theorem exists_lift_mulSingle {a : A}
    {Q : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (φ : X → Q) (hf : {x | φ x ≠ 1}.Finite) (h : ∀ q : Q, ∃ f : A →ₜ* Q, f a = q) :
    ∃ F : (X → A) →ₜ* Q, ∀ i, F (Pi.mulSingle i a) = φ i := by
  choose f he using h
  let s := hf.toFinset
  let F : (X → A) →ₜ* Q :=
    { toFun := fun x ↦ ∏ i ∈ s, f (φ i) (x i)
      map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
      map_mul' := by
        intro x y
        simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ fun i _ ↦
        (f (φ i)).continuous.comp (continuous_apply i) }
  refine ⟨F, ?_⟩
  intro i
  change (∏ j ∈ s, f (φ j) ((Pi.mulSingle i a : X → A) j)) = φ i
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same, he]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, map_one]
  · intro hi
    rw [Pi.mulSingle_eq_same, he]
    exact Classical.byContradiction fun hne ↦ hi (hf.mem_toFinset.mpr hne)

section

variable {B : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

/-- For an abelian formation the free group on a converging family
is a product whenever a cyclic coefficient group has the required
one-generator lifting property and the product is pro-`C`. -/
theorem isFree_mulSingle {C : FiniteGroupClass.{u}} (hC : C.Formation)
    (hB : HasOpenNormalBasisInClass C (X → B))
    {b : B} (hb : TopologicallyGenerates {b})
    (hl : ∀ {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q],
      C Q → (∀ x y : Q, x * y = y * x) ∧ ∀ q : Q, ∃ f : B →ₜ* Q, f b = q) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X (X → B)
      (fun i ↦ Pi.mulSingle i b) := by
  apply IsEpimorphicallyFreeProCGroupOnConvergingSet.of_finite_lifts hC hB
    (converges_mulSingle b).to_alongOpenSubgroups (topologicallyGenerates_mulSingle hb)
  intro Q _ _ _ hQ φ hf _
  obtain ⟨ha, he⟩ := hl hQ
  let : CommGroup Q := { mul_comm := ha }
  exact exists_lift_mulSingle φ hf he

end

end ProCGroups.FreeProC
