/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ActualFreeProPAbelianCoordinates
public import Nyll.ProCGroups.Completion.PadicPowerRange
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisOuterRigidity

/-! # The abelian projection on an actual generator line -/

public section

open ProCGroups.ProC ProCGroups.Abelian ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.FreeProC

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [Finite I] {μ : I → P}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ)

local notation "M" => MaxSolvQuot P 2
local notation "A" => TopologicalAbelianization P
local notation "q" => metabelianAbelianProjection P
local notation "hM" => metabelian_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass

local instance : TotallyDisconnectedSpace M :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (inferInstance : IsClosed (topDerivedTop P 2 : Set P))

local instance : TotallyDisconnectedSpace A :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)

include hμ in
/-- Abelianization distinguishes elements of the closed cyclic subgroup
of a free generator in the actual metabelian quotient. -/
theorem metabelianAbelianProjection_injOn_generatorLine (i : I) :
    Set.InjOn q (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure := by
  let x := toMaxSolvQuot P 2 (μ i)
  let w := padicPowerHom p hM x
  let : Module ℤ_[p] (Additive A) := abelianProPModule p hA
  let coord := actualFreeProPAbelianCoordinate hμ i
  have hx : coord (Additive.ofMul (q x)) = 1 := actualFreeProPAbelianCoordinate_basis hμ i
  have hpow (a : Multiplicative ℤ_[p]) : coord (Additive.ofMul (q (w a))) = a.toAdd := by
    have hm : q (w a) = padicPowerHom p hA (q x) a :=
      map_padicPowerHom p hM hA q x a.toAdd
    rw [hm]
    change coord (a.toAdd • Additive.ofMul (q x)) = a.toAdd
    rw [map_smul, hx, smul_eq_mul, mul_one]
  have hline : w.toMonoidHom.range = (Subgroup.zpowers x).topologicalClosure :=
    padicPowerHom_range_eq_closure_zpowers p hM x
  intro a ha b hb hab
  obtain ⟨s, rfl⟩ := hline.ge ha
  obtain ⟨t, rfl⟩ := hline.ge hb
  have h := congrArg (fun z : A => coord (Additive.ofMul z)) hab
  have hst : s.toAdd = t.toAdd := (hpow s).symm.trans (h.trans (hpow t))
  exact congrArg w (Multiplicative.toAdd.injective hst)

/-- On the generator line the given scalar on the abelianization fixes
the precise exponent of a stabilizing automorphism. -/
theorem metabelian_automorphism_generator_eq_padicPower (i : I) (φ : M ≃ₜ* M) (s : ℤ_[p])
    (hline : φ (toMaxSolvQuot P 2 (μ i)) ∈
      (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure)
    (hab : ∀ g : M, q (φ g) = padicPowerHom p hA (q g) (Multiplicative.ofAdd s)) :
    φ (toMaxSolvQuot P 2 (μ i)) =
      padicPowerHom p hM (toMaxSolvQuot P 2 (μ i)) (Multiplicative.ofAdd s) := by
  let x := toMaxSolvQuot P 2 (μ i)
  have hpow : padicPowerHom p hM x (Multiplicative.ofAdd s) ∈
      (Subgroup.zpowers x).topologicalClosure :=
    (padicPowerHom_range_eq_closure_zpowers p hM x).le ⟨_, rfl⟩
  exact metabelianAbelianProjection_injOn_generatorLine hμ i hline hpow
    ((hab x).trans (map_padicPowerHom p hM hA q x s).symm)

/-- The marked outer class is unchanged on replacing the representative by one
that sends the chosen generator to its line. Its scalar determines that image. -/
theorem actualFreeProPBasis_IA_inner_of_commuting_outer_stabilizer
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r) (i : I)
    (φ ψ : M ≃ₜ* M) (s : ℤ_[p]ˣ) (hs : ¬ IsOfFinOrder s)
    (hφ : ∀ g : M, q (φ g) = padicPowerHom p hA (q g) (Multiplicative.ofAdd (s : ℤ_[p])))
    (hψ : ∀ g : M, q (ψ g) = q g)
    (hline : ∃ a : M, a * φ (toMaxSolvQuot P 2 (μ i)) * a⁻¹ ∈
      (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure)
    (hcomm : Commute (MulAut.toOuter M φ.toMulEquiv) (MulAut.toOuter M ψ.toMulEquiv)) :
    ψ.toMulEquiv ∈ MulAut.innerSubgroup M := by
  obtain ⟨a, ha⟩ := hline
  let c : M ≃ₜ* M := {
    toMulEquiv := MulAut.conj a
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let φ₀ := φ.trans c
  have hφ₀ (g : M) : q (φ₀ g) = padicPowerHom p hA (q g)
      (Multiplicative.ofAdd (s : ℤ_[p])) := by
    change q (a * φ g * a⁻¹) = _
    simpa only [map_mul, map_inv, mul_inv_cancel_comm] using hφ g
  have hclass : MulAut.toOuter M φ₀.toMulEquiv = MulAut.toOuter M φ.toMulEquiv := by
    change MulAut.toOuter M (MulAut.conj a * φ.toMulEquiv) = _
    rw [map_mul]
    have haClass : MulAut.toOuter M (MulAut.conj a) = 1 :=
      (QuotientGroup.eq_one_iff (N := MulAut.innerSubgroup M) _).mpr ⟨a, rfl⟩
    rw [haClass, one_mul]
  exact actualFreeProPBasis_IA_inner_of_commuting_outer_classes hμ hcard hr i φ₀ ψ s hs hφ₀ hψ
    (metabelian_automorphism_generator_eq_padicPower hμ i φ₀ _ ha hφ₀) (hclass.symm ▸ hcomm)

/-- Two outer classes commuting with the marked scalar class agree as soon as
both give the same action on the original abelianization. -/
theorem actualFreeProPBasis_outer_eq_of_commuting_and_same_abelian_action
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r) (i : I)
    (φ ψ₁ ψ₂ : M ≃ₜ* M) (s : ℤ_[p]ˣ) (hs : ¬ IsOfFinOrder s)
    (hφ : ∀ g : M, q (φ g) = padicPowerHom p hA (q g) (Multiplicative.ofAdd (s : ℤ_[p])))
    (hline : ∃ a : M, a * φ (toMaxSolvQuot P 2 (μ i)) * a⁻¹ ∈
      (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure)
    (h₁ : Commute (MulAut.toOuter M φ.toMulEquiv) (MulAut.toOuter M ψ₁.toMulEquiv))
    (h₂ : Commute (MulAut.toOuter M φ.toMulEquiv) (MulAut.toOuter M ψ₂.toMulEquiv))
    (hψ : ∀ g, q (ψ₁ g) = q (ψ₂ g)) :
    MulAut.toOuter M ψ₁.toMulEquiv = MulAut.toOuter M ψ₂.toMulEquiv := by
  let η := ψ₂.symm.trans ψ₁
  have hη (g : M) : q (η g) = q g :=
    (hψ (ψ₂.symm g)).trans (congrArg q (ψ₂.apply_symm_apply g))
  have hclass : MulAut.toOuter M η.toMulEquiv =
      MulAut.toOuter M ψ₁.toMulEquiv * (MulAut.toOuter M ψ₂.toMulEquiv)⁻¹ := by
    change MulAut.toOuter M (ψ₁.toMulEquiv * (ψ₂.toMulEquiv : MulAut M)⁻¹) = _
    rw [map_mul, map_inv]
  have hcomm := h₁.mul_right h₂.inv_right
  rw [← hclass] at hcomm
  have hinner := actualFreeProPBasis_IA_inner_of_commuting_outer_stabilizer
    hμ hcard hr i φ η s hs hφ hη hline hcomm
  have hone : MulAut.toOuter M η.toMulEquiv = 1 :=
    (QuotientGroup.eq_one_iff (N := MulAut.innerSubgroup M) _).mpr hinner
  exact mul_inv_eq_one.mp (hclass.symm.trans hone)

end ProCGroups.FreeProC
