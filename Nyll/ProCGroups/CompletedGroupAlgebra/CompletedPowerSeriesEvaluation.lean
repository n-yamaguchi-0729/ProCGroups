/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedGroupAlgebraNilpotence
public import Nyll.ProCGroups.CrowellExactSequence.FoxBoundary
public import Nyll.ProCGroups.Completion.PadicCoefficients
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.OpenIdeals
public import Mathlib.RingTheory.MvPowerSeries.Evaluation

/-!
# Evaluating power series in the actual completed abelian group algebra

The existing ring and topology receive their canonical commutative and uniform structures.
Compactness supplies completeness and the linear topology. The variables are the actual
group-like differences, whose topological nilpotence was proved at the finite stages. No
power-series comparison is an input.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential

open ProCGroups ProCGroups.Completion
open scoped Topology
open MvPowerSeries.WithPiTopology

universe u v

variable (C : FiniteGroupClass.{u})
variable (H : Type u) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Commutativity extends the existing ring structure, without changing its operations. -/
instance instCommRingZCCompletedGroupAlgebra : CommRing (ZCCompletedGroupAlgebra C H) :=
  { (inferInstance : Ring (ZCCompletedGroupAlgebra C H)) with
    mul_comm := zcCompletedGroupAlgebra_mul_comm C }

/-- The canonical additive uniformity induces the existing inverse-limit topology. -/
instance instUniformSpaceZCCompletedGroupAlgebra : UniformSpace (ZCCompletedGroupAlgebra C H) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- The canonical uniformity is compatible with addition. -/
instance instIsUniformAddGroupZCCompletedGroupAlgebra :
    IsUniformAddGroup (ZCCompletedGroupAlgebra C H) :=
  isUniformAddGroup_of_addCommGroup

/-- The actual compact completed group algebra has a linear topology. -/
instance instIsLinearTopologyZCCompletedGroupAlgebra :
    IsLinearTopology (ZCCompletedGroupAlgebra C H) (ZCCompletedGroupAlgebra C H) :=
  CompletedGroupAlgebra.profiniteRing_isLinearTopology _

/-- The coefficient map is continuous in the finite coefficient projections. -/
theorem continuous_zcCompletedGroupAlgebraCoeffMap :
    Continuous (zcCompletedGroupAlgebraCoeffMap C H) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology : Continuous
    (fun a : ZMod i.1.modulus => (MonoidAlgebra.single
      (1 : H ⧸ ((OrderDual.ofDual i.2).val : Subgroup H)) a :
      ZCCompletedGroupAlgebraStage C H i))).comp
    (continuous_proCIntegerProj (C := C) i.1)

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The p-adic coefficient map into the actual completed pro-p group algebra. -/
def padicCompletedGroupAlgebraCoeff :
    ℤ_[p] →+* ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) H :=
  (zcCompletedGroupAlgebraCoeffMap (FiniteGroupClass.pGroup p) H).comp
    (proPIntegerPadicEquiv p).symm.toRingHom

/-- The actual p-adic coefficient map is continuous. -/
theorem continuous_padicCompletedGroupAlgebraCoeff :
    Continuous (padicCompletedGroupAlgebraCoeff H p) :=
  (continuous_zcCompletedGroupAlgebraCoeffMap (FiniteGroupClass.pGroup p) H).comp
    (continuous_proPIntegerPadicEquiv_symm p)

variable {I : Type v} [Finite I] (x : I → H)

/-- Every finite family of actual group-like differences admits power-series evaluation. -/
theorem hasEval_zcGroupLike_sub_one :
    MvPowerSeries.HasEval (fun i => zcGroupLike (FiniteGroupClass.pGroup p) H (x i) - 1) where
  hpow i := zcGroupLike_sub_one_isTopologicallyNilpotent p (x i)
  tendsto_zero := by
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot

/-- The canonical power-series map into the actual completed abelian pro-p group algebra. -/
def completedGroupAlgebraPowerSeriesEval :
    MvPowerSeries I ℤ_[p] →+* ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) H :=
  MvPowerSeries.eval₂Hom (continuous_padicCompletedGroupAlgebraCoeff H p)
    (hasEval_zcGroupLike_sub_one H p x)

/-- Evaluation sends constants to the actual p-adic coefficient map. -/
@[simp] theorem completedGroupAlgebraPowerSeriesEval_C (a : ℤ_[p]) :
    completedGroupAlgebraPowerSeriesEval H p x (MvPowerSeries.C a) =
      padicCompletedGroupAlgebraCoeff H p a := by
  rw [completedGroupAlgebraPowerSeriesEval, MvPowerSeries.coe_eval₂Hom]
  exact MvPowerSeries.eval₂_C _ _ _

/-- Evaluation sends each variable to its actual group-like difference. -/
@[simp] theorem completedGroupAlgebraPowerSeriesEval_X (i : I) :
    completedGroupAlgebraPowerSeriesEval H p x (MvPowerSeries.X i) =
      zcGroupLike (FiniteGroupClass.pGroup p) H (x i) - 1 := by
  rw [completedGroupAlgebraPowerSeriesEval, MvPowerSeries.coe_eval₂Hom]
  exact MvPowerSeries.eval₂_X _ _ _

/-- The constructed power-series map is continuous for the existing topologies. -/
theorem continuous_completedGroupAlgebraPowerSeriesEval :
    Continuous (completedGroupAlgebraPowerSeriesEval H p x) := by
  rw [completedGroupAlgebraPowerSeriesEval, MvPowerSeries.coe_eval₂Hom]
  exact MvPowerSeries.continuous_eval₂ (continuous_padicCompletedGroupAlgebraCoeff H p)
    (hasEval_zcGroupLike_sub_one H p x)

end FoxDifferential
