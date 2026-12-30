/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-! # Unit powers on a free profinite basis -/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Iterated profinite powers multiply the exponents in the completed integer ring. -/
theorem profinitePowerHom_mul (g : G) (a b : ProfiniteInteger) :
    profinitePowerHom (profinitePowerHom g (Multiplicative.ofAdd a)) (Multiplicative.ofAdd b) =
      profinitePowerHom g (Multiplicative.ofAdd (a * b)) := by
  have h : (fun z : ProfiniteInteger =>
      profinitePowerHom (profinitePowerHom g (Multiplicative.ofAdd a)) (Multiplicative.ofAdd z)) =
      (fun z : ProfiniteInteger => profinitePowerHom g (Multiplicative.ofAdd (a * z))) := by
    apply denseRange_intToProCInteger_allFinite.equalizer
      ((profinitePowerHom _).continuous.comp continuous_ofAdd)
      ((profinitePowerHom g).continuous.comp
        (continuous_ofAdd.comp (continuous_const.mul continuous_id)))
    funext n
    change profinitePowerHom (profinitePowerHom g (Multiplicative.ofAdd a))
      (Multiplicative.ofAdd (n : ProfiniteInteger)) = _
    rw [profinitePowerHom_int]
    have hz : (Multiplicative.ofAdd a) ^ n =
        Multiplicative.ofAdd (a * (n : ProfiniteInteger)) := by
      apply Multiplicative.ext
      change n • a = a * (n : ProfiniteInteger)
      rw [zsmul_eq_mul, mul_comm]
    exact (map_zpow (profinitePowerHom g) (Multiplicative.ofAdd a) n).symm.trans
      (congrArg (profinitePowerHom g) hz)
  exact congrFun h b

end ProCGroups.Completion

namespace ProCGroups.FreeProC

open ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] {μ : I → P}

omit [DiscreteTopology I] in
private theorem basisPower_leftInverse
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (v : I → ProfiniteIntegerˣ) (f g : P →ₜ* P)
    (hf : ∀ k, f (μ k) = profinitePowerHom (μ k) (Multiplicative.ofAdd (v k : ProfiniteInteger)))
    (hg : ∀ k, g (μ k) = profinitePowerHom (μ k)
      (Multiplicative.ofAdd ((↑((v k)⁻¹) : ProfiniteInteger)))) :
    Function.LeftInverse g f := by
  have h : (g.comp f).toMonoidHom = MonoidHom.id P := by
    apply hμ.hom_ext hμ.hasOpenNormalBasisInClass (g.comp f).continuous continuous_id
    intro k
    change g (f (μ k)) = μ k
    rw [hf k, map_profinitePowerHom, hg k, profinitePowerHom_mul,
      Units.inv_mul, profinitePowerHom_one]
  intro x
  exact DFunLike.congr_fun h x

/-- Units in the profinite integers act coordinatewise on an actual free basis
by continuous automorphisms. The inverse uses the inverse units. -/
theorem exists_freeProfinite_basisPowerEquiv
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (v : I → ProfiniteIntegerˣ) :
    ∃ e : P ≃ₜ* P, ∀ k,
      e (μ k) = profinitePowerHom (μ k) (Multiplicative.ofAdd (v k : ProfiniteInteger)) := by
  let w (k : I) := profinitePowerHom (μ k) (Multiplicative.ofAdd (v k : ProfiniteInteger))
  let w' (k : I) := profinitePowerHom (μ k)
    (Multiplicative.ofAdd ((↑((v k)⁻¹) : ProfiniteInteger)))
  let f := hμ.liftHom hμ.hasOpenNormalBasisInClass w continuous_of_discreteTopology
  let g := hμ.liftHom hμ.hasOpenNormalBasisInClass w' continuous_of_discreteTopology
  have hf (k : I) : f (μ k) = w k :=
    hμ.liftHom_apply hμ.hasOpenNormalBasisInClass w continuous_of_discreteTopology k
  have hg (k : I) : g (μ k) = w' k :=
    hμ.liftHom_apply hμ.hasOpenNormalBasisInClass w' continuous_of_discreteTopology k
  let e := ContinuousMulEquiv.ofHomInv f g (basisPower_leftInverse hμ v f g hf hg)
    (basisPower_leftInverse hμ (fun k => (v k)⁻¹) g f hg
      (fun k => by simpa only [inv_inv] using hf k))
  exact ⟨e, hf⟩

/-- The diagonal unit-power substitutions descend to automorphisms of the
actual metabelian quotient, retaining their evaluations on generators. -/
theorem exists_freeProfinite_metabelianBasisPowerEquiv
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (v : I → ProfiniteIntegerˣ) :
    let q := toMaxSolvQuot P 2
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2, ∀ k,
      e (q (μ k)) =
        q (profinitePowerHom (μ k) (Multiplicative.ofAdd (v k : ProfiniteInteger))) := by
  intro q
  obtain ⟨e, h⟩ := exists_freeProfinite_basisPowerEquiv hμ v
  let hchar : (topDerivedTop P 2).TopologicallyCharacteristic := inferInstance
  exact ⟨hchar.quotientContinuousMulEquiv e, fun k => congrArg q (h k)⟩

end ProCGroups.FreeProC
