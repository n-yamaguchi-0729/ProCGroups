/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Profinite.RankTwoCompletedFoxCoordinates
public import Nyll.ProCGroups.CrowellExactSequence.Profinite.RankTwoRelationBasis
public import Nyll.ProCGroups.CompletedGroupAlgebra.TwoCoordinateSyzygy

/-! # The rank-one relation module of a rank-two free profinite group -/

@[expose] public section

noncomputable section

open FoxDifferential
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian ProCGroups.Completion
open scoped commutatorElement

namespace CrowellExactSequence

universe u

local notation "C" => FiniteGroupClass.allFinite
local notation "i₀" => (ULift.up (0 : Fin 2))
local notation "i₁" => (ULift.up (1 : Fin 2))

variable {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
  (hr : Cardinal.mk D.basis = 2) (ψ : D.carrier →ₜ* H) (hψ : Function.Surjective ψ)

local notation "basis" => freeProCChosenULiftFamilyOfBasisCard D hr
local notation "A" => ZCCompletedGroupAlgebra C H
local notation "δ" => chosenCompletedFoxDifferential allFinite_fullFormation D hr ψ hψ
local notation "seq" => profiniteSeparatedBlanchfieldLyndonFinLinearSequence allFinite_fullFormation
  D hr ψ hψ
local notation "q" => fun k : ProfiniteKernelSubgroup ψ =>
  Additive.ofMul (TopologicalAbelianization.mk _ k)

private theorem continuous_rankTwoFoxHead : Continuous (seq).head := by
  suffices h : Continuous (fun k : ProfiniteKernelAbelianization ψ =>
      (seq).head (Additive.ofMul k)) from h.comp continuous_toMul
  apply (QuotientGroup.isQuotientMap_mk
    (Subgroup.closedCommutator (ProfiniteKernelSubgroup ψ))).continuous_iff.mpr
  change Continuous fun k : ProfiniteKernelSubgroup ψ => (seq).head (q k)
  simp only [profiniteRankTwoFoxHead_mk]
  exact continuous_pi fun i => (continuous_apply (ULift.up i)).comp
    ((continuous_chosenCompletedFoxDifferential allFinite_fullFormation D hr ψ hψ).comp
      continuous_subtypeVal)

private theorem continuous_rankTwoRelationLine
    (a b : H) (h₀ : a = ψ (basis i₀)) (h₁ : b = ψ (basis i₁))
    (e : H ≃ₜ* (ULift.{u} (Fin 2) → ULift.{u} (Multiplicative ProfiniteInteger)))
    (ha : e a = profiniteBasisVector i₀) (hb : e b = profiniteBasisVector i₁) :
    ∃ E : ProfiniteKernelAbelianizationAdd ψ ≃+ A, Continuous E ∧ Continuous E.symm ∧
      ∀ k, (seq).head k 0 = (1 - zcGroupLike C H b) * E k ∧
        (seq).head k 1 = (zcGroupLike C H a - 1) * E k := by
  have hne : (i₀ : ULift.{u} (Fin 2)) ≠ i₁ := by decide
  have hall (i : ULift.{u} (Fin 2)) : i = i₀ ∨ i = i₁ := by
    obtain ⟨i⟩ := i
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
    rcases hi i with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let : CompactSpace (ProfiniteKernelSubgroup ψ) :=
    isCompact_iff_compactSpace.mp (isClosed_profiniteKernelSubgroup ψ).isCompact
  have he := profiniteSeparatedBlanchfieldLyndonFinLinearSequence_isExact
    allFinite_fullFormation D hr ψ hψ
  obtain ⟨E, hE, hE', hv⟩ := exists_relationBasis_of_exact
    (zcGroupLike C H a - 1) (zcGroupLike C H b - 1)
    (fun t ht => zcGroupLike_sub_one_mul_eq_zero_of_profiniteIntegerCharacter a
      (profiniteIntegerCoordinate e i₀) (profiniteIntegerCoordinate_apply_basis e ha) t ht)
    (fun r s h => by
      obtain ⟨t, hs, hr⟩ := exists_zcGroupLike_profiniteIntegerCoordinates_syzygy
        e hne hall ha hb s r h
      exact ⟨t, hr, hs⟩)
    (seq).head.toAddMonoidHom he.1 (continuous_rankTwoFoxHead D hr ψ hψ)
    (seq).middle.toAddMonoidHom he.2.1 (fun v => by
      change (seq).middle v = _
      rw [profiniteRankTwoFoxMiddle_apply, ← h₀, ← h₁])
  refine ⟨E, hE, hE', fun k => ⟨?_, (hv k).2⟩⟩
  have h := (hv k).1
  change (seq).head k 0 = _ at h
  rw [h, neg_sub]

include hψ in
/-- For a rank-two free profinite presentation with the two named abelian coordinates, the
kernel abelianization has a continuous coordinate normalized by the standard commutator.
Conjugation then acts by multiplication by the exact abelian label. -/
theorem exists_profiniteRankTwoDerivedBasis
    (e : H ≃ₜ* (ULift.{u} (Fin 2) → ULift.{u} (Multiplicative ProfiniteInteger)))
    (he : ∀ i, e (ψ (basis i)) = profiniteBasisVector i) :
    ∃ E : ProfiniteKernelAbelianizationAdd ψ ≃+ A, Continuous E ∧ Continuous E.symm ∧
      (∀ k : ProfiniteKernelSubgroup ψ, (k : D.carrier) = ⁅basis i₀, basis i₁⁆ → E (q k) = 1) ∧
      ∀ (g : D.carrier) (k : ProfiniteKernelSubgroup ψ),
        E (q (MulAut.conjNormal g k)) = zcGroupLike C H (ψ g) * E (q k) := by
  let a := ψ (basis i₀)
  let b := ψ (basis i₁)
  obtain ⟨E, hE, hE', hline⟩ := continuous_rankTwoRelationLine D hr ψ hψ a b rfl rfl e
    (he i₀) (he i₁)
  have hinj : Function.Injective (fun t : A => (zcGroupLike C H a - 1) * t) := by
    intro x y hxy
    apply sub_eq_zero.mp (zcGroupLike_sub_one_mul_eq_zero_of_profiniteIntegerCharacter a
      (profiniteIntegerCoordinate e i₀) (profiniteIntegerCoordinate_apply_basis e (he i₀))
      (x - y) _)
    change (zcGroupLike C H a - 1) * x = (zcGroupLike C H a - 1) * y at hxy
    rw [mul_sub, hxy, sub_self]
  refine ⟨E, hE, hE', ?_, ?_⟩
  · intro k hk
    apply hinj
    change (zcGroupLike C H a - 1) * E (q k) = (zcGroupLike C H a - 1) * 1
    rw [mul_one, ← (hline (q k)).2, profiniteRankTwoFoxHead_mk, hk,
      chosenCompletedFoxDifferential_basis_commutator]
    change (if (i₁ : ULift.{u} (Fin 2)) = i₀ then _ else _) = _
    rw [ite_eq_right (by decide : (i₁ : ULift.{u} (Fin 2)) ≠ i₀)]
  · intro g k
    apply hinj
    change (zcGroupLike C H a - 1) * E (q (MulAut.conjNormal g k)) =
      (zcGroupLike C H a - 1) * (zcGroupLike C H (ψ g) * E (q k))
    rw [← (hline (q (MulAut.conjNormal g k))).2, profiniteRankTwoFoxHead_mk]
    change δ (g * k * g⁻¹) i₁ = _
    have hv : δ (k : D.carrier) i₁ = (zcGroupLike C H a - 1) * E (q k) :=
      (congrFun (profiniteRankTwoFoxHead_mk D hr ψ hψ k) 1).symm.trans (hline (q k)).2
    rw [chosenCompletedFoxDifferential_conj_kernel, Pi.smul_apply, smul_eq_mul, hv]
    ring

end CrowellExactSequence
