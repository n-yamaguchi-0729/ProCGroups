/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Invariant characters for extensions with procyclic quotient -/

public section

namespace ProCGroups.Abelian

open scoped commutatorElement IsMulCommutative

variable {G B A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [Group B] [TopologicalSpace B] [T2Space B]
    [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- A compact group with procyclic quotient is the product of the kernel
and a closed procyclic subgroup. No splitting of the projection is needed. -/
theorem exists_commutative_supplement (π : G →ₜ* B) (hs : Function.Surjective π)
    (b : B) (hb : Dense (Subgroup.zpowers b : Set B)) :
    ∃ D : Subgroup G, IsMulCommutative D ∧
      ∀ g : G, ∃ (n : π.toMonoidHom.ker) (d : D), g = n.val * d.val := by
  obtain ⟨t, rfl⟩ := hs b
  let D := (Subgroup.zpowers t).topologicalClosure
  have hD : IsClosed (D : Set G) := isClosed_closure
  have h : (Subgroup.zpowers (π t) : Set B) ⊆ π '' D := by
    rintro _ ⟨m, rfl⟩
    exact ⟨t ^ m, Subgroup.le_topologicalClosure _ ⟨m, rfl⟩, map_zpow π t m⟩
  refine ⟨D, inferInstance, fun g ↦ ?_⟩
  obtain ⟨d, hd, he⟩ := closure_minimal h (π.continuous.isClosedMap _ hD) (hb (π g))
  have hn : π (g / d) = 1 := by rw [map_div, he, div_self']
  exact ⟨⟨g / d, hn⟩, ⟨d, hd⟩, (div_mul_cancel g d).symm⟩

omit [CompactSpace G] [T2Space G] in
/-- An invariant character on a normal subgroup vanishes on the closed
commutator of the ambient group if there is a commutative supplement. -/
theorem eq_one_of_commutative_supplement
    (N : Subgroup G) [N.Normal] (hc : IsClosed (N : Set G)) (χ : N →ₜ* A)
    (hχ : ∀ (g : G) (x : N), χ (MulAut.conjNormal g x) = χ x)
    (D : Subgroup G) [IsMulCommutative D]
    (hd : ∀ g : G, ∃ (n : N) (d : D), g = n.val * d.val) (x : N)
    (hx : TopologicalAbelianization.mk G x.val = 1) : χ x = 1 := by
  let H := χ.toMonoidHom.ker.map N.subtype
  have hh : IsClosed (H : Set G) := by
    change IsClosed (Subtype.val '' (χ ⁻¹' {1}))
    exact hc.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_singleton.preimage χ.continuous)
  have split (n m : N) (d e : D) :
      (n.val * d.val) * (m.val * e.val) =
        (n * MulAut.conjNormal d.val m).val * (d * e).val := by
    change _ = n.val * (d.val * m.val * d.val⁻¹) * (d.val * e.val)
    simp only [mul_assoc, inv_mul_cancel_left]
  have h : Subgroup.closedCommutator G ≤ H := by
    apply Subgroup.topologicalClosure_minimal _ _ hh
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, t, rfl⟩
    obtain ⟨n, d, rfl⟩ := hd g
    obtain ⟨m, e, rfl⟩ := hd t
    let u := n * MulAut.conjNormal d.val m
    let v := m * MulAut.conjNormal e.val n
    refine ⟨u / v, ?_, ?_⟩
    · change χ (u / v) = 1
      rw [map_div, div_eq_one]
      unfold u v
      rw [map_mul, map_mul, hχ, hχ, mul_comm]
    · change u.val / v.val = _
      rw [show ∀ a b : G, ⁅a, b⁆ = (a * b) / (b * a) from fun a b ↦ by
        rw [commutatorElement_def, div_eq_mul_inv, mul_inv_rev, ← mul_assoc],
        split n m d e, split m n e d, mul_comm e d, mul_div_mul_right_eq_div]
  obtain ⟨y, hy, he⟩ := h (TopologicalAbelianization.mk_eq_one_iff.mp hx)
  exact (congrArg χ (Subtype.ext he : y = x)).symm.trans hy

end ProCGroups.Abelian
