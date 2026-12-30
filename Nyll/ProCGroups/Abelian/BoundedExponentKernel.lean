/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # A common kernel for bounded-exponent finite abelian quotients -/

public section

universe u v w

namespace ProCGroups.Abelian

/-- If there are finitely many characters valued in a cyclic group of order
`n`, a single open normal subgroup kills every map to a finite abelian group
annihilated by `n`. The auxiliary field may have unrelated characteristic. -/
theorem exists_openNormal_le_ker_of_finite_rootsOfUnity_characters
    (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) [NeZero n] (K : Type w) [Field K]
    [HasEnoughRootsOfUnity K n] [TopologicalSpace (rootsOfUnity n K)]
    [DiscreteTopology (rootsOfUnity n K)] [Finite (G →ₜ* rootsOfUnity n K)] :
    ∃ U : OpenNormalSubgroup G, ∀ (A : Type v) [CommGroup A] [Finite A]
      [TopologicalSpace A] [DiscreteTopology A], (∀ a : A, a ^ n = 1) →
      ∀ χ : G →ₜ* A, U.toSubgroup ≤ χ.toMonoidHom.ker := by
  let H := ⨅ χ : G →ₜ* rootsOfUnity n K, χ.toMonoidHom.ker
  have ho : IsOpen (H : Set G) := by
    have he : (H : Set G) = ⋂ χ : G →ₜ* rootsOfUnity n K, χ ⁻¹' {1} := by
      ext g
      simp only [H, SetLike.mem_coe, Subgroup.mem_iInf, MonoidHom.mem_ker,
        Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      rfl
    rw [he]
    exact isOpen_iInter_of_finite fun χ ↦ (isOpen_discrete _).preimage χ.continuous
  have hn : H.Normal := by
    constructor
    intro x hx g
    refine Subgroup.mem_iInf.mpr fun χ ↦ ?_
    have ht : χ x = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hx χ)
    change χ (g * x * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, ht, mul_one, mul_inv_cancel]
  refine ⟨⟨⟨H, ho⟩, hn⟩, ?_⟩
  intro A _ _ _ _ hA χ g hg
  have : HasEnoughRootsOfUnity K (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_dvd K (n := n)
      (Monoid.exponent_dvd_of_forall_pow_eq_one hA)
  apply (CommGroup.forall_apply_eq_apply_iff A (M := K)).mp
  intro φ
  let ψ : A →ₜ* rootsOfUnity n K :=
    { toMonoidHom := φ.codRestrict _ fun a ↦ by
        rw [mem_rootsOfUnity, ← map_pow, hA, map_one]
      continuous_toFun := continuous_of_discreteTopology }
  have he : ψ (χ g) = 1 :=
    MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp (show g ∈ H from hg) (ψ.comp χ))
  rw [map_one]
  exact congrArg Subtype.val he

end ProCGroups.Abelian
