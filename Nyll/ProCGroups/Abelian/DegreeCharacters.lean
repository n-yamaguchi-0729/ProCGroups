/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.PrimaryCharacters

/-! # Injectivity detected by normalized primary characters -/

public section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {t a : A} {ℓ : ℕ}

local notation "T" => AddCircle (1 : ℚ)

/-- Quotienting by a nonzero-degree element preserves the entire
degree-zero subgroup. No splitting of the degree map is required. -/
theorem injective_mk_zmultiples_on_ker (d : A →+ ℤ) (ht : d t ≠ 0) :
    Function.Injective ((QuotientAddGroup.mk' (AddSubgroup.zmultiples t)).comp d.ker.subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : x.val ∈ AddSubgroup.zmultiples t := (QuotientAddGroup.eq_zero_iff x.val).mp hx
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have he : d (n • t) = 0 := (congrArg d hn).trans x.property
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id] at he
  have hz := (mul_eq_zero.mp he).resolve_right ht
  exact Subtype.ext (hn.symm.trans (by rw [hz, zero_smul]; rfl))

/-- Prescribed-prime separation of a degree-zero class, with the character
normalized to vanish at an element of nonzero degree. -/
theorem exists_primary_character_of_degree_eq_zero_of_dvd (d : A →+ ℤ)
    (ht : d t ≠ 0) (ha : d a = 0) (hℓ : ℓ.Prime) (hd : ℓ ∣ addOrderOf a) :
    ∃ χ : A →+ T, IsPrimaryCharacter ℓ χ ∧ χ t = 0 ∧ addOrderOf (χ a) = ℓ := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples t)
  let b : d.ker := ⟨a, ha⟩
  have he : addOrderOf (q a) = addOrderOf a :=
    (addOrderOf_injective _ (injective_mk_zmultiples_on_ker d ht) b).trans
      (AddSubgroup.addOrderOf_coe b).symm
  obtain ⟨ψ, hψ, hy⟩ := exists_primary_character_of_dvd_addOrderOf hℓ (q a) (he.symm ▸ hd)
  have hq : q t = 0 :=
    (QuotientAddGroup.eq_zero_iff t).mpr (AddSubgroup.mem_zmultiples t)
  exact ⟨ψ.comp q, fun x ↦ hψ (q x), by rw [AddMonoidHom.comp_apply, hq, map_zero], hy⟩

/-- Separate every nonzero degree-zero element, including an element of an
infinite torsion group, by a normalized primary character. -/
theorem exists_primary_character_of_degree_eq_zero (d : A →+ ℤ)
    (ht : d t ≠ 0) (ha0 : d a = 0) (ha : a ≠ 0) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∃ χ : A →+ T,
      IsPrimaryCharacter ℓ χ ∧ χ t = 0 ∧ χ a ≠ 0 := by
  obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd
    (show addOrderOf a ≠ 1 from mt AddMonoid.addOrderOf_eq_one_iff.mp ha)
  obtain ⟨χ, hχ, hχt, he⟩ :=
    exists_primary_character_of_degree_eq_zero_of_dvd d ht ha0 hℓ hd
  exact ⟨ℓ, hℓ, χ, hχ, hχt, fun h ↦
    hℓ.ne_one (he.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr h))⟩

/-- If the degree-zero group is torsion, every homomorphism killing one
nonzero-degree element has torsion values in any abelian target. -/
theorem isOfFinAddOrder_apply_of_degree_ker (d : A →+ ℤ) (ht : d t ≠ 0)
    (hd : IsAddTorsion d.ker) (χ : A →+ B) (hχ : χ t = 0) (a : A) :
    IsOfFinAddOrder (χ a) := by
  have h : d t • a - d a • t ∈ d.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_id, Int.cast_id, mul_comm, sub_self]
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp (hd ⟨_, h⟩)
  have hz := congrArg (fun x : d.ker ↦ χ x.val) he
  change χ (n • (d t • a - d a • t)) = χ 0 at hz
  rw [map_zsmul, map_sub, map_zsmul, map_zsmul, hχ, smul_zero, sub_zero, map_zero] at hz
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr
    ⟨n * d t, mul_ne_zero hn ht, by rw [mul_smul, hz]⟩

variable (f : A →+ B) (d : A →+ ℤ) (hker : f.ker ≤ d.ker) (ht : d t ≠ 0)

include hker ht

/-- Primary character factorization for a single prime excludes it from
the order of any element in the kernel. It also excludes infinite order. -/
theorem not_dvd_addOrderOf_of_primary_characters (hℓ : ℓ.Prime)
    (h : ∀ χ : A →+ T, IsPrimaryCharacter ℓ χ → χ t = 0 → ∃ ψ : B →+ T, ψ.comp f = χ)
    (a : A) (ha : f a = 0) : ¬ ℓ ∣ addOrderOf a := by
  intro hd
  obtain ⟨χ, hχ, hχt, he⟩ :=
    exists_primary_character_of_degree_eq_zero_of_dvd d ht (a := a) (hker ha) hℓ hd
  obtain ⟨ψ, hψ⟩ := h χ hχ hχt
  have hz : χ a = 0 := by rw [← hψ, AddMonoidHom.comp_apply, ha, map_zero]
  exact hℓ.ne_one (he.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr hz))

/-- Factorization of normalized primary characters implies injectivity
whenever the kernel consists of degree-zero classes. -/
theorem injective_of_primary_characters
    (h : ∀ ℓ : ℕ, ℓ.Prime → ∀ χ : A →+ T, IsPrimaryCharacter ℓ χ → χ t = 0 →
      ∃ ψ : B →+ T, ψ.comp f = χ) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra hne
  obtain ⟨ℓ, hℓ, χ, hχ, hχt, hχa⟩ :=
    exists_primary_character_of_degree_eq_zero d ht (a := a) (hker ha) hne
  obtain ⟨ψ, hψ⟩ := h ℓ hℓ χ hχ hχt
  exact hχa (by rw [← hψ, AddMonoidHom.comp_apply, ha, map_zero])

/-- The same criterion applies directly to continuous factors. The target
topology may in particular be taken to be discrete. -/
theorem injective_of_continuous_primary_characters [TopologicalSpace B]
    (τ : TopologicalSpace T)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ∀ χ : A →+ T, IsPrimaryCharacter ℓ χ → χ t = 0 →
      ∃ ψ : B →ₜ+ T, ψ.toAddMonoidHom.comp f = χ) : Function.Injective f := by
  apply injective_of_primary_characters f d hker ht
  intro ℓ hℓ χ hχ hχt
  obtain ⟨ψ, hψ⟩ := h ℓ hℓ χ hχ hχt
  exact ⟨ψ.toAddMonoidHom, hψ⟩

end ProCGroups.Abelian
