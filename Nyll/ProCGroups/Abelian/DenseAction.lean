/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Fixed characters for a continuous procyclic action -/

public section

namespace ProCGroups.Abelian

variable {G D A : Type*} [Group G] [Group D] [Group A]
    [TopologicalSpace G] [TopologicalSpace D] [TopologicalSpace A] [T2Space A]

/-- A character fixed by a topological generator of a procyclic action
is fixed by every element. -/
theorem invariant_of_dense_zpowers (ρ : G →* MulAut D)
    (hc : Continuous (fun p : G × D ↦ ρ p.1 p.2))
    (s : G) (hs : Dense (Subgroup.zpowers s : Set G)) (χ : D →ₜ* A)
    (h : ∀ x, χ (ρ s x) = χ x) (g : G) (x : D) : χ (ρ g x) = χ x := by
  let H : Subgroup G :=
    { carrier := {a | ∀ t, χ (ρ a t) = χ t}
      one_mem' := fun t ↦ by rw [map_one, MulAut.one_apply]
      mul_mem' := by
        intro a b ha hb t
        rw [map_mul, MulAut.mul_apply, ha, hb]
      inv_mem' := by
        intro a ha t
        rw [← ha (ρ a⁻¹ t), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
          map_one, MulAut.one_apply] }
  have he : Subgroup.zpowers s ≤ H := (Subgroup.zpowers_le).mpr h
  have hclosed : IsClosed {a : G | χ (ρ a x) = χ x} :=
    isClosed_eq (χ.continuous.comp (hc.comp (continuous_id.prodMk continuous_const)))
      continuous_const
  exact closure_minimal (fun a ha ↦ he ha x) hclosed (hs g)

end ProCGroups.Abelian
