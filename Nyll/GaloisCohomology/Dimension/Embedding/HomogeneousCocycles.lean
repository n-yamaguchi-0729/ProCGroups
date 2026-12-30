/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.FactorSets

/-!
# Homogenizing continuous factor sets

The inhomogeneous cocycle equation is exactly what makes the resulting
equivariant cochain a cycle of the continuous cochain complex.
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

/-- Homogenize a factor set by translating back to the first vertex. -/
def homogeneous : (homogeneousCochains A).X 2 := by
  let t : C((G × G) × G, A) :=
    ⟨fun v ↦ A.ρ v.1.1 (c.value (v.1.1⁻¹ * v.1.2) (v.1.2⁻¹ * v.2)),
      hA.comp <| (continuous_fst.fst).prodMk <| c.continuous.comp <|
        (continuous_fst.fst.inv.mul continuous_fst.snd).prodMk
          (continuous_fst.snd.inv.mul continuous_snd)⟩
  refine ⟨t.curry.curry, fun s ↦ ?_⟩
  ext x y z
  change A.ρ s (A.ρ (s⁻¹ * x) (c.value ((s⁻¹ * x)⁻¹ * (s⁻¹ * y))
    ((s⁻¹ * y)⁻¹ * (s⁻¹ * z)))) = A.ρ x (c.value (x⁻¹ * y) (y⁻¹ * z))
  rw [← act_mul]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Evaluation of the homogenized factor set. -/
theorem homogeneous_apply (x y z : G) :
    (c.homogeneous hA).val x y z = A.ρ x (c.value (x⁻¹ * y) (y⁻¹ * z)) := rfl

/-- The four-term differential vanishes by the factor set identity. -/
theorem homogeneous_mem_cycles :
    ((homogeneousCochains A).d 2 3).hom (c.homogeneous hA) = 0 := by
  let w := c.homogeneous hA
  apply Subtype.ext
  ext x y z t
  rw [congrArg (fun v ↦ v x y z t) (homogeneousCochains.d_apply A 2 w)]
  change w.val y z t - (w.val x z t - (w.val x y t - w.val x y z)) = 0
  dsimp only [w]
  rw [homogeneous_apply, homogeneous_apply, homogeneous_apply, homogeneous_apply]
  have hc := congrArg (A.ρ x) (c.cocycle (x⁻¹ * y) (y⁻¹ * z) (z⁻¹ * t))
  rw [map_add, map_add, ← act_mul] at hc
  simp only [mul_assoc, mul_inv_cancel_left] at hc
  calc
    _ = (A.ρ y (c.value (y⁻¹ * z) (z⁻¹ * t)) + A.ρ x (c.value (x⁻¹ * y) (y⁻¹ * t))) -
        (A.ρ x (c.value (x⁻¹ * y) (y⁻¹ * z)) + A.ρ x (c.value (x⁻¹ * z) (z⁻¹ * t))) := by abel
    _ = 0 := sub_eq_zero.mpr hc.symm

/-- The actual continuous cycle associated with a factor set. -/
def toCocycle : cocycles A 2 := by
  let X := homogeneousCochains A
  let z := c.homogeneous hA
  let hl := CrossedHom.scalarLine_comp_eq_zero z (X.d 2 3) (c.homogeneous_mem_cycles hA)
  exact X.liftCycles (CrossedHom.scalarLine z) 3 (CochainComplex.next ℕ 2) hl (ULift.up (1 : ℤ))

/-- The inclusion of cycles recovers the homogenized cochain. -/
theorem iCycles_toCocycle :
    (homogeneousCochains A).iCycles 2 (c.toCocycle hA) = c.homogeneous hA := by
  unfold toCocycle
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  exact CrossedHom.scalarLine_one (c.homogeneous hA)

end FactorSet
end ContinuousCohomology
