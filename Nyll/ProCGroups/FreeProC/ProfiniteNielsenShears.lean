/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Profinite Nielsen shears preserving a basic commutator -/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.Completion ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I] {μ : I → P}

omit [DiscreteTopology I] in
private theorem shear_leftInverse
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (j : I) (a b : P) (hba : b * a = 1) (f g : P →ₜ* P)
    (hf : ∀ k : I, f (μ k) = if k = j then μ k * a else μ k)
    (hg : ∀ k : I, g (μ k) = if k = j then μ k * b else μ k)
    (hga : g a = a) : Function.LeftInverse g f := by
  have h : (g.comp f).toMonoidHom = MonoidHom.id P := by
    apply hμ.hom_ext hμ.hasOpenNormalBasisInClass (g.comp f).continuous continuous_id
    intro k
    change g (f (μ k)) = μ k
    by_cases hk : k = j
    · rw [hf k, ite_eq_left hk, map_mul, hg k, ite_eq_left hk, hga, mul_assoc, hba, mul_one]
    · rw [hf k, ite_eq_right hk, hg k, ite_eq_right hk]
  intro x
  exact DFunLike.congr_fun h x

/-- A right Nielsen shear of any profinite exponent lifts to the actual
free profinite group and fixes the basic commutator in both orientations. -/
theorem exists_freeProfinite_nielsenRightShear
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (i j : I) (hij : i ≠ j) (a : ProfiniteInteger) :
    let w := profinitePowerHom (μ i) (Multiplicative.ofAdd a)
    ∃ e : P ≃ₜ* P,
      (∀ k : I, e (μ k) = if k = j then μ k * w else μ k) ∧
      e ⁅μ i, μ j⁆ = ⁅μ i, μ j⁆ ∧ e ⁅μ j, μ i⁆ = ⁅μ j, μ i⁆ := by
  intro w
  let v (k : I) := if k = j then μ k * w else μ k
  let v' (k : I) := if k = j then μ k * w⁻¹ else μ k
  let f := hμ.liftHom hμ.hasOpenNormalBasisInClass v continuous_of_discreteTopology
  let g := hμ.liftHom hμ.hasOpenNormalBasisInClass v' continuous_of_discreteTopology
  have hf (k : I) : f (μ k) = v k :=
    hμ.liftHom_apply hμ.hasOpenNormalBasisInClass v continuous_of_discreteTopology k
  have hg (k : I) : g (μ k) = v' k :=
    hμ.liftHom_apply hμ.hasOpenNormalBasisInClass v' continuous_of_discreteTopology k
  have hfix (h : P →ₜ* P) (hi : h (μ i) = μ i) : h w = w :=
    (map_profinitePowerHom h (μ i) a).trans
      (congrArg (fun x => profinitePowerHom x (Multiplicative.ofAdd a)) hi)
  have hfw : f w = w := hfix f ((hf i).trans (ite_eq_right hij))
  have hgw : g w = w := hfix g ((hg i).trans (ite_eq_right hij))
  have hfi : f w⁻¹ = w⁻¹ := (map_inv f w).trans (congrArg Inv.inv hfw)
  let e := ContinuousMulEquiv.ofHomInv f g
    (shear_leftInverse hμ j w w⁻¹ (inv_mul_cancel w) f g hf hg hgw)
    (shear_leftInverse hμ j w⁻¹ w (mul_inv_cancel w) g f hg hf hfi)
  have he (k : I) : e (μ k) = v k := hf k
  have hcomm : Commute (μ i) w := commute_profinitePowerHom (μ i) a
  have h₀ : e ⁅μ i, μ j⁆ = ⁅μ i, μ j⁆ := by
    rw [map_commutatorElement e, he i, he j]
    change ⁅(if i = j then μ i * w else μ i), (if j = j then μ j * w else μ j)⁆ = _
    rw [ite_eq_right hij, ite_eq_left rfl, commutatorElement_mul_right_eq_mul_conj,
      hcomm.commutator_eq, mul_one, mul_inv_cancel_right]
  refine ⟨e, he, h₀, ?_⟩
  rw [← commutatorElement_inv (g₁ := μ i) (g₂ := μ j), map_inv, h₀]

/-- The profinite Nielsen shear descends to the actual metabelian quotient
and still fixes the image of the basic commutator. -/
theorem exists_freeProfinite_metabelianNielsenRightShear
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (i j : I) (hij : i ≠ j) (a : ProfiniteInteger) :
    let q := toMaxSolvQuot P 2
    let w := profinitePowerHom (μ i) (Multiplicative.ofAdd a)
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2,
      (∀ k : I, e (q (μ k)) = if k = j then q (μ k) * q w else q (μ k)) ∧
      e (q ⁅μ i, μ j⁆) = q ⁅μ i, μ j⁆ ∧ e (q ⁅μ j, μ i⁆) = q ⁅μ j, μ i⁆ := by
  intro q w
  obtain ⟨e, hgen, hcomm, hcomm'⟩ := exists_freeProfinite_nielsenRightShear hμ i j hij a
  let hchar : (topDerivedTop P 2).TopologicallyCharacteristic := inferInstance
  let E := hchar.quotientContinuousMulEquiv e
  refine ⟨E, ?_, congrArg q hcomm, congrArg q hcomm'⟩
  intro k
  change q (e (μ k)) = _
  rw [hgen]
  by_cases hk : k = j
  · rw [ite_eq_left hk, ite_eq_left hk, map_mul]
  · rw [ite_eq_right hk, ite_eq_right hk]

end ProCGroups.FreeProC
