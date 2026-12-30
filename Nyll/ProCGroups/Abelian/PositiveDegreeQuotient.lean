/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.FiniteCharacterRange

/-! # Finite quotients of groups with finite degree-zero part -/

public section

namespace ProCGroups.Abelian

/-- A subgroup containing an element of positive degree has finite index
when the kernel of the integral degree map is finite. -/
theorem finite_quotient_of_positive_degree {A : Type*} [AddCommGroup A]
    (d : A →+ ℤ) [Finite d.ker] (N : AddSubgroup A) (t : A) (ht : 0 < d t) (hN : t ∈ N) :
    Finite (A ⧸ N) := by
  let π := QuotientAddGroup.mk' N
  have hz : π t = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hN
  have : Finite π.range := by
    apply finite_range_of_torsion_values d
    intro x
    let n := (d t).toNat
    have hn : (n : ℤ) = d t := Int.toNat_of_nonneg ht.le
    have he : n • x - d x • t ∈ d.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul,
        Int.cast_id, hn, mul_comm, sub_self]
    let u : d.ker := ⟨_, he⟩
    obtain ⟨m, hm, hmu⟩ := (isOfFinAddOrder_of_finite u).exists_nsmul_eq_zero
    have h : m • (n • x - d x • t) = 0 := congrArg Subtype.val hmu
    have hn' : 0 < n := Int.natCast_pos.mp (by rwa [hn])
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm hn', ?_⟩
    have hh := congrArg π h
    rwa [map_nsmul, map_sub, map_nsmul, map_zsmul, hz, smul_zero, sub_zero,
      ← mul_smul, map_zero] at hh
  apply Finite.of_surjective (fun z : π.range ↦ z.val)
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N y
  exact ⟨⟨π x, x, rfl⟩, rfl⟩

end ProCGroups.Abelian
