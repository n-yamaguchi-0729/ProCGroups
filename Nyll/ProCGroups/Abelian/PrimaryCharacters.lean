/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.GroupTheory.PrimaryDivisibility

/-! # Separation and extension by primary characters -/

@[expose] public section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ℓ : ℕ}

local notation "T" => AddCircle (1 : ℚ)

/-- Every value has `ℓ`-power order. The exponent may depend on the argument. -/
def IsPrimaryCharacter (ℓ : ℕ) (χ : A →+ T) : Prop :=
  ∀ a : A, ∃ n : ℕ, ℓ ^ n • χ a = 0

/-- Prescribe a value of exact order `ℓ` at `a`. In particular no finite
generation or bounded exponent assumption on the source is needed. -/
theorem exists_primary_character_of_dvd_addOrderOf (hℓ : ℓ.Prime) (a : A)
    (hd : ℓ ∣ addOrderOf a) :
    ∃ χ : A →+ T, IsPrimaryCharacter ℓ χ ∧ addOrderOf (χ a) = ℓ := by
  let P := AddCommGroup.primaryComponent T ℓ
  let b : T := ((1 / ℓ : ℚ) : T)
  have hb : addOrderOf b = ℓ := AddCircle.addOrderOf_period_div hℓ.pos
  have hm : b ∈ P := AddCommGroup.mem_primaryComponent.mpr
    ⟨1, by rw [pow_one, ← addOrderOf_dvd_iff_nsmul_eq_zero, hb]⟩
  let y : P := ⟨b, hm⟩
  have hy : addOrderOf y = ℓ := (AddSubgroup.addOrderOf_coe y).symm.trans hb
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_apply_of_baer
    (primaryComponent_baer T hℓ) a y (hy.symm ▸ hd)
  exact ⟨P.subtype.comp ψ, fun x ↦ (ψ x).property,
    by rw [AddMonoidHom.comp_apply, hψ]; exact hb⟩

/-- A nonzero class modulo any subgroup can be detected by a primary
character vanishing on the subgroup. -/
theorem exists_primary_character_of_notMem {H : AddSubgroup A} {a : A} (ha : a ∉ H) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∃ χ : A →+ T,
      IsPrimaryCharacter ℓ χ ∧ H ≤ χ.ker ∧ χ a ≠ 0 := by
  let q := QuotientAddGroup.mk' H
  have hq : q a ≠ 0 := fun h ↦ ha ((QuotientAddGroup.eq_zero_iff a).mp h)
  obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd
    (show addOrderOf (q a) ≠ 1 from mt AddMonoid.addOrderOf_eq_one_iff.mp hq)
  obtain ⟨ψ, hψ, he⟩ := exists_primary_character_of_dvd_addOrderOf hℓ (q a) hd
  refine ⟨ℓ, hℓ, ψ.comp q, fun x ↦ hψ (q x), ?_, ?_⟩
  · intro x hx
    have hz : q x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    exact AddMonoidHom.mem_ker.mpr (by rw [AddMonoidHom.comp_apply, hz, map_zero])
  · exact fun h ↦ hℓ.ne_one (he.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr h))

/-- A primary character extends through an injection without losing its
primary property, even for an infinite group. -/
theorem IsPrimaryCharacter.exists_extension {χ : A →+ T} (hχ : IsPrimaryCharacter ℓ χ)
    (hℓ : ℓ.Prime) (f : A →+ B) (hf : Function.Injective f) :
    ∃ ψ : B →+ T, IsPrimaryCharacter ℓ ψ ∧ ψ.comp f = χ := by
  let P := AddCommGroup.primaryComponent T ℓ
  let g := χ.codRestrict P hχ
  obtain ⟨φ, hφ⟩ := (primaryComponent_baer T hℓ).extension_property_addMonoidHom f hf g
  refine ⟨P.subtype.comp φ, fun x ↦ (φ x).property, ?_⟩
  ext x
  exact congrArg Subtype.val (DFunLike.congr_fun hφ x)

end ProCGroups.Abelian
