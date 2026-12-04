/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MixedAbelianProP
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicPrimaryQuotient
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Integral and rational characters of mixed cover quotients

The existing p-adic residual descent works across universes, so it applies
to the actual p-adic integers even when a geometric fundamental group lives
in a larger universe. The mixed quotient preserves the actual integral
character module and its rational scalar extension. The scalar structure
is supplied as a named value, without adding a competing global instance
for the existing fundamental-group character modules.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable (p : ℕ) [Fact p.Prime]

/-- Scalar multiplication on the additive p-adic integers as a continuous group map. -/
def padicScalar (c : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] where
  toFun x := Multiplicative.ofAdd (c * x.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (mul_zero c)
  map_mul' x y := congrArg Multiplicative.ofAdd (mul_add c x.toAdd y.toAdd)
  continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)

/-- Pointwise p-adic scalar multiplication on continuous characters of any group.
This is a named module value, not a global instance on the existing character carrier. -/
@[instance_reducible] def padicCharacterModule (A : Type u) [Group A] [TopologicalSpace A] :
    Module ℤ_[p] (Additive (A →ₜ* Multiplicative ℤ_[p])) where
  smul c χ := Additive.ofMul ((padicScalar p c).comp χ.toMul)
  one_smul χ := ContinuousMonoidHom.ext fun a =>
    congrArg Multiplicative.ofAdd (one_mul (χ.toMul a).toAdd)
  mul_smul c d χ := ContinuousMonoidHom.ext fun a =>
    congrArg Multiplicative.ofAdd (mul_assoc c d (χ.toMul a).toAdd)
  smul_zero c := ContinuousMonoidHom.ext fun _ =>
    congrArg Multiplicative.ofAdd (mul_zero c)
  smul_add c χ ψ := ContinuousMonoidHom.ext fun a =>
    congrArg Multiplicative.ofAdd (mul_add c (χ.toMul a).toAdd (ψ.toMul a).toAdd)
  add_smul c d χ := ContinuousMonoidHom.ext fun a =>
    congrArg Multiplicative.ofAdd (add_mul c d (χ.toMul a).toAdd)
  zero_smul χ := ContinuousMonoidHom.ext fun a =>
    congrArg Multiplicative.ofAdd (zero_mul (χ.toMul a).toAdd)

/-- Actual pullback of integral characters is linear for their pointwise module structures. -/
def padicCharacterPullback
    {A : Type u} [Group A] [TopologicalSpace A]
    {B : Type v} [Group B] [TopologicalSpace B] (f : A →ₜ* B) :
    letI := padicCharacterModule p A
    letI := padicCharacterModule p B
    Additive (B →ₜ* Multiplicative ℤ_[p]) →ₗ[ℤ_[p]]
      Additive (A →ₜ* Multiplicative ℤ_[p]) := by
  letI := padicCharacterModule p A
  letI := padicCharacterModule p B
  exact
    { toFun := fun χ => Additive.ofMul (χ.toMul.comp f)
      map_add' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl }

namespace AbelianProPQuotient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Integral p-adic characters descend to the actual abelian pro-p quotient
without a same-universe restriction on source and coefficients. -/
def liftPadic (f : G →ₜ* Multiplicative ℤ_[p]) :
    AbelianProPQuotient p G →ₜ* Multiplicative ℤ_[p] :=
  ProC.liftPadicCharacter (TopologicalAbelianization.lift f)

/-- The descended integral character retains every original value. -/
@[simp] theorem liftPadic_apply_mk (f : G →ₜ* Multiplicative ℤ_[p]) (x : G) :
    liftPadic p f (mk p G x) = f x := rfl

/-- Every integral p-adic character kills the actual abelian pro-p kernel. -/
theorem kernel_le_ker_padic (f : G →ₜ* Multiplicative ℤ_[p]) :
    kernel p G ≤ f.toMonoidHom.ker := by
  intro x hx
  change f x = 1
  rw [← liftPadic_apply_mk p f x, (mem_kernel p G).mp hx, map_one]

end AbelianProPQuotient

namespace MixedAbelianProP

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Restricting to the closed commutator proves annihilation of the mixed kernel
for every integral p-adic character of a cover subgroup containing that commutator. -/
theorem coverKernel_le_ker_padic
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (f : H →ₜ* Multiplicative ℤ_[p]) : coverKernel p H ≤ f.toMonoidHom.ker := by
  have : CompactSpace (Subgroup.closedCommutator G) :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  intro x hx
  obtain ⟨d, hd, hdx⟩ := hx
  have hkill := AbelianProPQuotient.kernel_le_ker_padic p
    (f.comp (derivedInclusion hH)) hd
  have hinc : derivedInclusion hH d = x := Subtype.ext hdx
  change f (derivedInclusion hH d) = 1 at hkill
  change f x = 1
  rwa [hinc] at hkill

/-- The continuous integral character on the actual mixed cover quotient. -/
def descendPadic {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (f : H →ₜ* Multiplicative ℤ_[p]) : CoverQuotient p H →ₜ* Multiplicative ℤ_[p] :=
  QuotientGroup.liftₜ (coverKernel p H) f (coverKernel_le_ker_padic p hH f)

/-- Integral descent is computed on actual cover representatives. -/
@[simp] theorem descendPadic_apply_mk
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (f : H →ₜ* Multiplicative ℤ_[p]) (x : H) :
    descendPadic p hH f (coverMk p H x) = f x := rfl

/-- Pullback along the actual mixed quotient is an isomorphism of integral
p-adic character modules, with inverse supplied by proved kernel annihilation. -/
def padicCharacterLinearEquiv
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H) :
    letI := padicCharacterModule p H
    letI := padicCharacterModule p (CoverQuotient p H)
    Additive (CoverQuotient p H →ₜ* Multiplicative ℤ_[p]) ≃ₗ[ℤ_[p]]
      Additive (H →ₜ* Multiplicative ℤ_[p]) := by
  letI := padicCharacterModule p H
  letI := padicCharacterModule p (CoverQuotient p H)
  exact
    { toFun := fun χ => Additive.ofMul (χ.toMul.comp (coverMk p H))
      invFun := fun χ => Additive.ofMul (descendPadic p hH χ.toMul)
      left_inv := by
        intro χ
        apply ContinuousMonoidHom.ext
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
        rfl
      right_inv := fun _ => ContinuousMonoidHom.ext fun _ => rfl
      map_add' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl }

/-- The integral module comparison is the literal quotient pullback. -/
@[simp] theorem padicCharacterLinearEquiv_apply
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (χ : Additive (CoverQuotient p H →ₜ* Multiplicative ℤ_[p])) (x : H) :
    (padicCharacterLinearEquiv p hH χ).toMul x = χ.toMul (coverMk p H x) := rfl

/-- Inverse integral comparison is the same continuous descent on representatives. -/
@[simp] theorem padicCharacterLinearEquiv_symm_apply_mk
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (χ : Additive (H →ₜ* Multiplicative ℤ_[p])) (x : H) :
    ((padicCharacterLinearEquiv p hH).symm χ).toMul (coverMk p H x) = χ.toMul x := rfl

/-- Integral descent respects external maps of the geometric group and their actual cover maps. -/
theorem descendPadic_natural_map
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G']
    {H : Subgroup G} {K : Subgroup G'}
    (hH : Subgroup.closedCommutator G ≤ H) (hK : Subgroup.closedCommutator G' ≤ K)
    (f : G →ₜ* G') (hHK : H ≤ K.comap f.toMonoidHom)
    (χ : K →ₜ* Multiplicative ℤ_[p]) :
    descendPadic p hH (χ.comp (restrictMap f hHK)) =
      (descendPadic p hK χ).comp (coverMap p f hHK) := by
  apply ContinuousMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
  rfl

/-- The integral linear comparison is natural for external arithmetic actions on the
geometric group, provided the action sends the actual cover subgroup into its target. -/
theorem padicCharacterLinearEquiv_natural_map
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G']
    {H : Subgroup G} {K : Subgroup G'}
    (hH : Subgroup.closedCommutator G ≤ H) (hK : Subgroup.closedCommutator G' ≤ K)
    (f : G →ₜ* G') (hHK : H ≤ K.comap f.toMonoidHom)
    (χ : Additive (CoverQuotient p K →ₜ* Multiplicative ℤ_[p])) :
    padicCharacterLinearEquiv p hH (Additive.ofMul (χ.toMul.comp (coverMap p f hHK))) =
      Additive.ofMul ((padicCharacterLinearEquiv p hK χ).toMul.comp (restrictMap f hHK)) := by
  apply ContinuousMonoidHom.ext
  intro x
  rfl

/-- Rational scalar extension of the integral character comparison. -/
def rationalCharacterLinearEquiv
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H) :
    letI := padicCharacterModule p H
    letI := padicCharacterModule p (CoverQuotient p H)
    TensorProduct ℤ_[p] ℚ_[p] (Additive (CoverQuotient p H →ₜ* Multiplicative ℤ_[p])) ≃ₗ[ℚ_[p]]
      TensorProduct ℤ_[p] ℚ_[p] (Additive (H →ₜ* Multiplicative ℤ_[p])) := by
  letI := padicCharacterModule p H
  letI := padicCharacterModule p (CoverQuotient p H)
  exact (padicCharacterLinearEquiv p hH).baseChange ℤ_[p] ℚ_[p] _ _

end MixedAbelianProP

end ProCGroups.Abelian
