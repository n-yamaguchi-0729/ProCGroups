/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DegreeCharacters

/-! # Detecting the entire primary part by one discrete quotient -/

public section

namespace ProCGroups.Abelian

variable {A : Type*} [AddCommGroup A] {ℓ : ℕ}

/-- Divide out the torsion of order prime to the chosen prime after
killing a single class of nonzero degree. This preserves the whole
primary part of the kernel, with no finite generation requirement. -/
theorem exists_primary_detector (d : A →+ ℤ) {t : A} (ht : d t ≠ 0)
    (hq : IsAddTorsion (A ⧸ AddSubgroup.zmultiples t)) (hℓ : ℓ.Prime) :
    ∃ H : AddSubgroup A, (∀ x : A ⧸ H, ∃ n : ℕ, ℓ ^ n • x = 0) ∧
      Function.Injective (((QuotientAddGroup.mk' H).comp d.ker.subtype).comp
        (AddCommGroup.primaryComponent d.ker ℓ).subtype) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples t)
  let H : AddSubgroup A :=
    { carrier := {x | ∃ m : ℕ, ℓ.Coprime m ∧ m • q x = 0}
      zero_mem' := ⟨1, Nat.coprime_one_right _, by rw [map_zero, smul_zero]⟩
      add_mem' := by
        rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
        refine ⟨m * n, hm.mul_right hn, ?_⟩
        rw [map_add, smul_add, mul_smul m n (q y), hy, smul_zero, add_zero,
          mul_comm, mul_smul, hx, smul_zero]
      neg_mem' := by
        rintro x ⟨m, hm, hx⟩
        exact ⟨m, hm, by rw [map_neg, smul_neg, hx, neg_zero]⟩ }
  refine ⟨H, ?_, (injective_iff_map_eq_zero _).mpr ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    obtain ⟨n, hn, he⟩ := (hq (q a)).exists_nsmul_eq_zero
    obtain ⟨e, m, hm, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' ℓ hℓ.ne_one
    refine ⟨e, ?_⟩
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨m, hℓ.coprime_iff_not_dvd.mpr hm, ?_⟩
    rw [map_nsmul, ← mul_smul, mul_comm, ← hd, he]
  · intro x hx
    obtain ⟨m, hm, he⟩ := (QuotientAddGroup.eq_zero_iff (N := H) x.val.val).mp hx
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    have hv : ℓ ^ n • q x.val.val = 0 := by
      change ℓ ^ n • (q.comp d.ker.subtype) x.val = 0
      rw [← map_nsmul, hn, map_zero]
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hv)
      (addOrderOf_dvd_of_nsmul_eq_zero he)
    rw [(hm.pow_left n).gcd_eq_one] at hd
    apply Subtype.ext
    apply injective_mk_zmultiples_on_ker d ht
    rw [show (0 : AddCommGroup.primaryComponent d.ker ℓ).val = 0 from rfl, map_zero]
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

end ProCGroups.Abelian
