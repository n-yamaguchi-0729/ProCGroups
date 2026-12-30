/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Int.Basic

/-! # Extending homomorphisms to primary components of divisible groups -/

public section

namespace ProCGroups.Abelian

variable (A : Type*) [AddCommGroup A] [IsDivisibleBy A ℤ] {ℓ : ℕ}

/-- In a divisible group the primary component is divisible, even when its
elements have unbounded order. For the factor prime to `ℓ` use Bézout on
the individual cyclic group. A root of `ℓ`-power degree stays primary. -/
theorem primaryComponent_baer (hℓ : ℓ.Prime) :
    Module.Baer ℤ (AddCommGroup.primaryComponent A ℓ) := by
  let P := AddCommGroup.primaryComponent A ℓ
  let : IsDivisibleBy A ℕ := AddGroup.isDivisibleBy_int_iff_isDivisibleBy_nat.mp inferInstance
  have coprime_part (m : ℕ) (hm : ¬ ℓ ∣ m) (x : P) : ∃ y : P, m • y = x := by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    have hx : ℓ ^ k • x = 0 := Subtype.ext hk
    have h : IsCoprime (m : ℤ) ((ℓ ^ k : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (hℓ.coprime_pow_of_not_dvd hm)
    obtain ⟨u, v, huv⟩ := h
    refine ⟨u • x, ?_⟩
    have he := congrArg (fun z : ℤ ↦ z • x) huv
    simp only [add_zsmul, mul_smul, natCast_zsmul, hx, smul_zero, add_zero, one_zsmul] at he
    exact (smul_comm _ _ _).trans he
  have surj {n : ℕ} (hn : n ≠ 0) : Function.Surjective (fun a : P ↦ n • a) := by
    intro x
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.ne_one
    obtain ⟨y, hy⟩ := coprime_part m hm x
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp y.property
    obtain ⟨z, hz⟩ := IsDivisibleBy.surjective_smul A ℕ (pow_ne_zero e hℓ.ne_zero) y.val
    have hz' : ℓ ^ e • z = y.val := hz
    have hmz : z ∈ P := ⟨k + e, by rw [pow_add, mul_smul, hz', hk]⟩
    refine ⟨⟨z, hmz⟩, ?_⟩
    have he : ℓ ^ e • (⟨z, hmz⟩ : P) = y := Subtype.ext hz'
    change (ℓ ^ e * m) • (⟨z, hmz⟩ : P) = x
    rw [Nat.mul_comm, mul_smul, he, hy]
  let : IsDivisibleBy P ℕ := (isDivisibleBy_iff_smul_surjective P ℕ).mpr surj
  exact Module.Baer.of_isDivisibleBy _

/-- Prescribe the value of a homomorphism at one element in a group.
For an infinite-order element the divisibility condition is automatic. -/
theorem exists_addMonoidHom_apply_of_baer {M Q : Type*} [AddCommGroup M] [AddCommGroup Q]
    (h : Module.Baer ℤ Q) (a : M) (b : Q) (hd : addOrderOf b ∣ addOrderOf a) :
    ∃ χ : M →+ Q, χ a = b := by
  let f := LinearMap.toSpanSingleton ℤ Q b
  have hf : f (addOrderOf a : ℤ) = 0 := by
    rw [LinearMap.toSpanSingleton_apply, natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
  let l : (ℤ ∙ a) →ₗ[ℤ] Q :=
    (Submodule.liftQSpanSingleton _ f hf).comp
      (CharacterModule.intSpanEquivQuotAddOrderOf a).toLinearMap
  obtain ⟨χ, hχ⟩ := h.extension_property_addMonoidHom (ℤ ∙ a).subtype.toAddMonoidHom
    (Submodule.injective_subtype _) l.toAddMonoidHom
  refine ⟨χ, ?_⟩
  have he := DFunLike.congr_fun hχ ⟨a, Submodule.mem_span_singleton_self a⟩
  change χ a = l ⟨a, Submodule.mem_span_singleton_self a⟩ at he
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    CharacterModule.intSpanEquivQuotAddOrderOf_apply_self, Submodule.liftQSpanSingleton_apply,
    LinearMap.toSpanSingleton_apply_one]

end ProCGroups.Abelian
