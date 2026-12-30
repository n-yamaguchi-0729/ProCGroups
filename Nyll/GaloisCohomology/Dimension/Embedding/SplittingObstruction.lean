/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.CocycleCoordinates

/-!
# The continuous second cohomology class obstructing a splitting

An inhomogeneous factor set splits if and only if its class in the
actual second continuous cohomology group vanishes.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : TopRep.{u} ℤ G}

namespace FactorSet

variable (c : FactorSet A)
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

/-- The class of the inhomogeneous factor set in the second continuous
cohomology group. -/
def cohomologyClass : continuousCohomology 2 A :=
  π A 2 (c.toCocycle hA)

/-- A vanishing class supplies a continuous solution of the splitting
equation by evaluating a homogeneous primitive at (1,g). -/
theorem splits_of_class_eq_zero (hc : c.cohomologyClass hA = 0) : c.Splits := by
  obtain ⟨w, hw⟩ := exists_boundary_of_π_eq_zero A 1 (c.toCocycle hA) hc
  have hd : ((homogeneousCochains A).d 1 2).hom w = c.homogeneous hA :=
    hw.trans (c.iCycles_toCocycle hA)
  let t : C(G, C(G, A)) := w.val
  refine ⟨-(t 1), fun g h ↦ ?_⟩
  have he := congrArg (fun q : (homogeneousCochains A).X 2 ↦ q.val 1 g (g * h)) hd
  rw [congrArg (fun q ↦ q 1 g (g * h)) (homogeneousCochains.d_apply A 1 w),
    homogeneous_apply, act_one, inv_one, one_mul, inv_mul_cancel_left] at he
  have ha : A.ρ g (t 1 h) = t g (g * h) := by
    simpa only [mul_one] using cochainOne_equivariant w g 1 h
  change t g (g * h) - (t 1 (g * h) - t 1 g) = c.value g h at he
  change -t 1 (g * h) = -t 1 g + A.ρ g (-t 1 h) + c.value g h
  rw [map_neg, ha, ← he]
  abel

private def primitive (b : C(G, A)) : (homogeneousCochains A).X 1 := by
  let t : C(G × G, A) := ⟨fun v ↦ -A.ρ v.1 (b (v.1⁻¹ * v.2)),
    (hA.comp (continuous_fst.prodMk (b.continuous.comp
      (continuous_fst.inv.mul continuous_snd)))).neg⟩
  refine ⟨t.curry, fun s ↦ ?_⟩
  ext x y
  change A.ρ s (-A.ρ (s⁻¹ * x) (b ((s⁻¹ * x)⁻¹ * (s⁻¹ * y)))) =
    -A.ρ x (b (x⁻¹ * y))
  rw [map_neg, ← act_mul]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

private theorem primitive_boundary (b : C(G, A))
    (hb : ∀ g h : G, b (g * h) = b g + A.ρ g (b h) + c.value g h) :
    ((homogeneousCochains A).d 1 2).hom (primitive hA b) = c.homogeneous hA := by
  apply Subtype.ext
  ext x y z
  rw [congrArg (fun q ↦ q x y z) (homogeneousCochains.d_apply A 1 (primitive hA b)),
    homogeneous_apply]
  change -A.ρ y (b (y⁻¹ * z)) - (-A.ρ x (b (x⁻¹ * z)) - -A.ρ x (b (x⁻¹ * y))) = _
  have he := hb (x⁻¹ * y) (y⁻¹ * z)
  rw [mul_assoc, mul_inv_cancel_left] at he
  rw [he, map_add, map_add, ← act_mul, mul_inv_cancel_left]
  abel

/-- The coordinates of a continuous splitting produce an actual
boundary in the homogeneous complex. -/
theorem class_eq_zero_of_splits (hs : c.Splits) : c.cohomologyClass hA = 0 := by
  obtain ⟨b, hb⟩ := hs
  let C := homogeneousCochains A
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hz : C.toCycles 1 2 (primitive hA b) = c.toCocycle hA := by
    apply (ModuleCat.mono_iff_injective (F.map (C.iCycles 2))).mp inferInstance
    exact (ConcreteCategory.congr_hom (C.toCycles_i 1 2) (primitive hA b)).trans
      ((c.primitive_boundary hA b hb).trans (c.iCycles_toCocycle hA).symm)
  change C.homologyπ 2 (c.toCocycle hA) = 0
  rw [← hz]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 1 2) (primitive hA b)

/-- The class of a continuous factor set is zero precisely when the
splitting equation has a continuous solution. -/
theorem class_eq_zero_iff_splits : c.cohomologyClass hA = 0 ↔ c.Splits :=
  ⟨c.splits_of_class_eq_zero hA, c.class_eq_zero_of_splits hA⟩

end FactorSet
end ContinuousCohomology
