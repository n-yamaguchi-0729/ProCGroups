/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Orders of continuous weights on a procyclic quotient -/

public section

universe u v

open Function

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : G →* Γ) (hπ : Continuous π)
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (a : G →* Kˣ) (ha : Continuous (fun g ↦ (a g : K)))
    (haπ : ∀ x : π.ker, a x = 1) (t : G) (ht : Dense (Subgroup.zpowers (π t) : Set Γ))

include hπ ha haπ ht

/-- If a continuous weight trivial on the kernel has infinite order,
its value on any lift of a topological generator has infinite order. -/
theorem pow_ne_one_of_dense_quotient (h : ¬IsOfFinOrder a) {n : ℕ} (hn : 0 < n) :
    (a t : K) ^ n ≠ 1 := by
  intro he
  apply h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  let S := (a ^ n).ker
  have hm : t ∈ S := by
    change (a ^ n) t = 1
    exact Units.ext he
  have hc : IsClosed (S : Set G) := by
    have hs : (S : Set G) = {g | (a g : K) ^ n = 1} :=
      Set.ext fun _ ↦ ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩
    rw [hs]
    exact isClosed_eq (ha.pow n) continuous_const
  apply MonoidHom.ext
  intro g
  have hmem : π g ∈ π '' (S : Set G) := by
    refine closure_minimal ?_ ((hc.isCompact.image hπ).isClosed) (ht (π g))
    intro z hz
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨t ^ m, S.zpow_mem hm m, map_zpow π t m⟩
  obtain ⟨y, hy, hy'⟩ := hmem
  let u : π.ker := ⟨g * y⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy', mul_inv_cancel]⟩
  have hu : u.val ∈ S := by
    change a u ^ n = 1
    rw [haπ u, one_pow]
  have hd : u.val * y = g := inv_mul_cancel_right g y
  exact (show g ∈ S from hd ▸ S.mul_mem hu hy)

end ProCGroups.Abelian
