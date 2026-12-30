/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedPowerSeriesEvaluation
public import Nyll.ProCGroups.FoxDifferential.Completed.ProCIntegerCoefficients.AugmentationIdeal.Kernel

/-! # The completed augmentation ideal of a cyclic quotient kernel -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace FoxDifferential

universe u

variable (C : FiniteGroupClass.{u})
  (hC : FiniteGroupClass.Hereditary C)
  {G H : Type u} [CommGroup G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

private theorem isClosed_span_singleton
    (d : ZCCompletedGroupAlgebra C G) :
    IsClosed (↑(Ideal.span {d} : Ideal (ZCCompletedGroupAlgebra C G)) :
      Set (ZCCompletedGroupAlgebra C G)) := by
  have h :
      (↑(Ideal.span {d} : Ideal (ZCCompletedGroupAlgebra C G)) :
        Set (ZCCompletedGroupAlgebra C G)) =
        Set.range (fun z : ZCCompletedGroupAlgebra C G => d * z) := by
    ext x
    change x ∈ Ideal.span {d} ↔ ∃ z, d * z = x
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩
  rw [h]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

private def differenceSubgroup (I : Ideal (ZCCompletedGroupAlgebra C G)) : Subgroup G where
  carrier := {a | zcGroupLike C G a - 1 ∈ I}
  one_mem' := by
    change zcGroupLike C G 1 - 1 ∈ I
    rw [map_one, sub_self]
    exact I.zero_mem
  mul_mem' := by
    intro a b ha hb
    change zcGroupLike C G a - 1 ∈ I at ha
    change zcGroupLike C G b - 1 ∈ I at hb
    apply (show zcGroupLike C G (a * b) - 1 =
      zcGroupLike C G a * (zcGroupLike C G b - 1) + (zcGroupLike C G a - 1) by
        rw [map_mul, mul_sub, mul_one, sub_add_sub_cancel])
      ▸ I.add_mem (I.mul_mem_left _ hb) ha
  inv_mem' := by
    intro a ha
    change zcGroupLike C G a - 1 ∈ I at ha
    have h : zcGroupLike C G a⁻¹ - 1 =
        -(zcGroupLike C G a⁻¹ * (zcGroupLike C G a - 1)) := by
      rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one, neg_sub]
    change zcGroupLike C G a⁻¹ - 1 ∈ I
    rw [h]
    exact I.neg_mem (I.mul_mem_left _ ha)

/-- The kernel of the completed algebra map whose geometric kernel is
topologically cyclic is the closed principal ideal of the generator
difference. -/
theorem zcCompletedGroupAlgebraMap_ker_eq_span_cyclic
    [FiniteGroupClass.ContainsTrivialQuotients C] (hForm : FiniteGroupClass.Formation C)
    (f : G →ₜ* H) (hf : Function.Surjective f) (ho : IsOpenMap f) (a : G)
    (ha : f.toMonoidHom.ker = (Subgroup.zpowers a).topologicalClosure) :
    RingHom.ker (zcCompletedGroupAlgebraMap C hC f) =
      Ideal.span {zcGroupLike C G a - 1} := by
  let I : Ideal (ZCCompletedGroupAlgebra C G) := Ideal.span {zcGroupLike C G a - 1}
  have haI : zcGroupLike C G a - 1 ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hI : IsClosed (I : Set (ZCCompletedGroupAlgebra C G)) :=
    isClosed_span_singleton C _
  let T : Subgroup G := differenceSubgroup C I
  have haT : a ∈ T := haI
  have hT : IsClosed (T : Set G) :=
    hI.preimage ((continuous_zcGroupLike C G).sub continuous_const)
  have hKer : f.toMonoidHom.ker ≤ T := by
    rw [ha]
    exact (Subgroup.zpowers a).topologicalClosure_minimal (Subgroup.zpowers_le.mpr haT) hT
  have hSpan : zcCompletedGroupAlgebraKernelAugmentationIdealMul C f ≤ I := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact hKer b.property
  refine le_antisymm ?_ ?_
  · intro x hx
    have hk :=
      closure_zcCompletedGAKernelAugmentationIdealMul_eq_ker_map_of_openMap_surj
        C hC hForm f hf ho
    exact closure_minimal (show _ ⊆ (I : Set _) from hSpan) hI
      (show x ∈ closure _ from hk ▸ hx)
  · apply Ideal.span_le.mpr
    intro z hz
    change z ∈ ({zcGroupLike C G a - 1} : Set (ZCCompletedGroupAlgebra C G)) at hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    have hf₁ : f a = 1 := by
      change a ∈ f.toMonoidHom.ker
      rw [ha]
      exact (Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a)
    change zcCompletedGroupAlgebraMap C hC f (zcGroupLike C G a - 1) = 0
    rw [map_sub, map_one, zcCompletedGroupAlgebraMap_groupLike, hf₁, map_one, sub_self]

end FoxDifferential
