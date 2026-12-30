/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.GroupTheory.FinitePGroupInvariants
public import Nyll.ProCGroups.ProP.FinitePGroupMaximal
public import Mathlib.GroupTheory.Torsion

/-!
# Invariant functionals on finite primary representations

The dual with values in the prime field is nonzero even when the
original group has higher exponent. Applying the p-group fixed point
theorem to the dual produces a trivial quotient of prime order.
-/

@[expose] public section

namespace ContinuousCohomology

open AddCommGroup ClassFieldTower.ProP

variable {V : Type*} [AddCommGroup V] [Module ℤ V] [Finite V] [Nontrivial V]
    {p : ℕ} [Fact p.Prime]

/-- A nonzero finite p-primary group has a nonzero linear functional
with values in the prime field. -/
theorem nontrivial_primeDual (ht : primaryComponent V p = ⊤) :
    Nontrivial (V →ₗ[ℤ] ZMod p) := by
  have hp : IsPGroup p (Multiplicative V) := fun x ↦
    (mem_primaryComponent (G := V) (p := p) (g := x.toAdd)).mp
      ((AddSubgroup.eq_top_iff' _).mp ht x.toAdd)
  have : Nontrivial (Subgroup (Multiplicative V)) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  obtain ⟨M, hM⟩ := IsCoatomic.exists_coatom (Subgroup (Multiplicative V))
  have : M.Normal := isCoatom_normal_of_isPGroup hp hM
  have hc : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p)).trans
      (Nat.card_zmod p)
  let e := mulEquivOfPrimeCardEq (card_quotient_eq_prime_of_isCoatom_isPGroup hp hM) hc
  let χ : V →+ ZMod p :=
    AddMonoidHom.toMultiplicative.symm (e.toMonoidHom.comp (QuotientGroup.mk' M))
  let f : V →ₗ[ℤ] ZMod p :=
    { toFun := χ
      map_add' := χ.map_add
      map_smul' := fun m v ↦ map_intCast_smul χ ℤ ℤ m v }
  obtain ⟨x, hx⟩ := (e.surjective.comp (QuotientGroup.mk'_surjective M)) (Multiplicative.ofAdd 1)
  refine nontrivial_of_ne f 0 ?_
  intro he
  exact one_ne_zero ((show f x.toAdd = 1 from hx).symm.trans (DFunLike.congr_fun he x.toAdd))

omit [Finite V] [Nontrivial V] in
/-- A nonzero integral linear map to the prime field is onto. -/
theorem primeFunctional_surjective {f : V →ₗ[ℤ] ZMod p} (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hf
  change f x ≠ 0 at hx
  intro a
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (a / f x)
  exact ⟨m • x, by rw [map_zsmul, zsmul_eq_mul, hm, div_mul_cancel₀ _ hx]⟩

/-- Every nonzero finite p-primary integral representation with
p-group image has a surjection to the trivial prime field. -/
theorem exists_invariant_primeFunctional {G : Type*} [Group G]
    (ρ : Representation ℤ G V) (hρ : IsPGroup p ρ.asGroupHom.range)
    (ht : primaryComponent V p = ⊤) :
    ∃ f : V →ₗ[ℤ] ZMod p, Function.Surjective f ∧ ∀ (g : G) (v : V), f (ρ g v) = f v := by
  let H := ρ.asGroupHom.range
  let σ : Representation ℤ H V := (Units.coeHom (Module.End ℤ V)).comp H.subtype
  let τ := σ.linHom (Representation.trivial ℤ H (ZMod p))
  have : Nontrivial (V →ₗ[ℤ] ZMod p) := nontrivial_primeDual ht
  have : Finite (V →ₗ[ℤ] ZMod p) :=
    Finite.of_injective (fun f : V →ₗ[ℤ] ZMod p ↦ (f : V → ZMod p)) DFunLike.coe_injective
  have he (f : V →ₗ[ℤ] ZMod p) : p • f = 0 := by
    apply LinearMap.ext
    intro v
    change p • f v = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨f, hf, hfix⟩ := Representation.exists_nonzero_fixed_of_isPGroup_int τ hρ he
  refine ⟨f, primeFunctional_surjective hf, fun g v ↦ ?_⟩
  let h : H := ⟨ρ.asGroupHom g, ⟨g, rfl⟩⟩
  have hh := hfix h⁻¹
  rw [show τ = σ.linHom (Representation.trivial ℤ H (ZMod p)) from rfl,
    Representation.linHom_apply, inv_inv] at hh
  exact DFunLike.congr_fun hh v

end ContinuousCohomology
