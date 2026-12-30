/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.Basic.InClass.Index
public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedPowerSeriesEvaluation
public import Nyll.ProCGroups.FreeProC.PadicAbelianization
public import Nyll.ProCGroups.InverseSystems.CofinalityAndDensity
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Surjectivity of the actual completed-group-algebra evaluation

A closed subring containing all group-like elements is the entire completed algebra: it
surjects onto each finite stage. Compactness then reduces the power-series surjectivity
assertion to topological generation of the group.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential

open ProCGroups ProCGroups.Completion ProCGroups.ProC
open _root_.CompletedGroupAlgebra (CompletedGroupAlgebraQuotientInClass)
open scoped Topology
open MvPowerSeries.WithPiTopology

universe u v

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (H : Type u) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]

local instance {I R : Type*} [TopologicalSpace R] [CompactSpace R] :
    CompactSpace (MvPowerSeries I R) :=
  inferInstanceAs (CompactSpace ((I →₀ ℕ) → R))

local notation "𝓒" => FiniteGroupClass.pGroup p
local notation "A" => ZCCompletedGroupAlgebra 𝓒 H

/-- A closed subring containing the actual group-like elements is the entire algebra. -/
theorem zcCompletedGroupAlgebra_subring_eq_top
    (S : Subring A) (hS : IsClosed (S : Set A))
    (hg : ∀ g : H, zcGroupLike 𝓒 H g ∈ S) : S = ⊤ := by
  classical
  let sys := zcCompletedGroupAlgebraSystem 𝓒 H
  let : Nonempty (ZCCompletedGroupAlgebraIndex 𝓒 H) :=
    ⟨(ProCIntegerIndex.pGroupPower p 0,
      OrderDual.toDual (OpenNormalSubgroupInClass.top (C := 𝓒) (G := H)))⟩
  have hproj : ∀ i : ZCCompletedGroupAlgebraIndex 𝓒 H,
      Function.Surjective (fun z : S => zcCompletedGroupAlgebraProjection 𝓒 H i z.val) := by
    intro i z
    let : Fact (0 < i.1.modulus) := ⟨i.1.positive⟩
    induction z using MonoidAlgebra.induction with
    | zero => exact ⟨0, map_zero (zcCompletedGroupAlgebraProjectionRingHom 𝓒 H i)⟩
    | @single_add q a z hq hz ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨g, hgq⟩ := QuotientGroup.mk'_surjective
        (((OrderDual.ofDual i.2).val : OpenNormalSubgroup H) : Subgroup H) q
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective a
      have hsingle : zcCompletedGroupAlgebraProjection 𝓒 H i
          ((t : A) * zcGroupLike 𝓒 H g) = MonoidAlgebra.single q a := by
        rw [show (t : A) = zcCompletedGroupAlgebraCoeffMap 𝓒 H (t : ZCCoeff 𝓒) from
          (map_intCast (zcCompletedGroupAlgebraCoeffMap 𝓒 H) t).symm,
          zcCompletedGroupAlgebraProjection_coeffMap_mul_groupLike,
          proCIntegerProj_intCast]
        exact congrArg₂ (fun q' : CompletedGroupAlgebraQuotientInClass H 𝓒 i.2 =>
          fun a' : ModNCompletedCoeff i.1.modulus => MonoidAlgebra.single q' a') hgq ht
      refine ⟨⟨(t : A) * zcGroupLike 𝓒 H g + w.val,
        S.add_mem (S.mul_mem (intCast_mem S t) (hg g)) w.property⟩, ?_⟩
      change zcCompletedGroupAlgebraProjection 𝓒 H i
        ((t : A) * zcGroupLike 𝓒 H g + w.val) = MonoidAlgebra.single q a + z
      rw [zcCompletedGroupAlgebraProjection_add, hsingle]
      exact congrArg (fun b : ZCCompletedGroupAlgebraStage 𝓒 H i =>
        MonoidAlgebra.single q a + b) hw
  have hd : DenseRange (fun z : S => (z.val : sys.inverseLimit)) := by
    exact sys.denseRange_lift
      (fun i (z : S) => zcCompletedGroupAlgebraProjection 𝓒 H i z.val)
      (fun i j hij => funext (fun z => z.val.property i j hij)) hproj
      (directed_zcCompletedGroupAlgebraIndex_of_formation 𝓒 H
        (FiniteGroupClass.pGroup_fullFormation p).melnikovFormation.formation)
  apply top_unique
  intro z _
  have hz : z ∈ closure (Set.range (fun w : S => (w.val : A))) := hd z
  exact closure_minimal (by rintro _ ⟨w, rfl⟩; exact w.property) hS hz

variable [CompactSpace H]

/-- A closed subring containing a topologically generating family contains every group-like. -/
theorem zcGroupLike_mem_subring_of_generates
    {I : Type v} (x : I → H) (hx : Generation.TopologicallyGenerates (Set.range x))
    (S : Subring A) (hS : IsClosed (S : Set A))
    (hgen : ∀ i, zcGroupLike 𝓒 H (x i) ∈ S) (g : H) : zcGroupLike 𝓒 H g ∈ S := by
  let T : Submonoid H := S.toSubmonoid.comap (zcGroupLike 𝓒 H)
  have hT : IsClosed (T : Set H) := hS.preimage (continuous_zcGroupLike 𝓒 H)
  have hle : Submonoid.closure (Set.range x) ≤ T := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hgen i
  have hcl : closure (Submonoid.closure (Set.range x) : Set H) ⊆ (T : Set H) :=
    closure_minimal hle hT
  rw [closure_submonoidClosure_eq_closure_subgroupClosure] at hcl
  change ((Subgroup.closure (Set.range x)).topologicalClosure : Set H) ⊆ (T : Set H) at hcl
  rw [hx] at hcl
  exact hcl (Subgroup.mem_top g)

/-- Power-series evaluation is onto when its variables topologically generate the group. -/
theorem completedGroupAlgebraPowerSeriesEval_surjective
    {I : Type v} [Finite I] (x : I → H)
    (hx : Generation.TopologicallyGenerates (Set.range x)) :
    Function.Surjective (completedGroupAlgebraPowerSeriesEval H p x) := by
  let f := completedGroupAlgebraPowerSeriesEval H p x
  have hclosed : IsClosed (f.range : Set A) :=
    (isCompact_range (continuous_completedGroupAlgebraPowerSeriesEval H p x)).isClosed
  have hgen : ∀ i, zcGroupLike 𝓒 H (x i) ∈ f.range := by
    intro i
    refine ⟨MvPowerSeries.X i + 1, ?_⟩
    change f (MvPowerSeries.X i + 1) = _
    rw [map_add, map_one, completedGroupAlgebraPowerSeriesEval_X, sub_add_cancel]
  have htop := zcCompletedGroupAlgebra_subring_eq_top p H f.range hclosed
    (zcGroupLike_mem_subring_of_generates p H x hx f.range hclosed hgen)
  intro z
  have hz : z ∈ f.range := by
    rw [htop]
    exact Subring.mem_top z
  exact hz

/-- The preceding surjection applies to the actual abelianized free pro-p basis. -/
theorem freeProPAbelianPowerSeriesEval_surjective
    (sourceData : FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} 𝓒)
    [Finite sourceData.basis] :
    Function.Surjective (completedGroupAlgebraPowerSeriesEval
      (TopologicalAbelianization sourceData.carrier) p
      (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier
        (sourceData.inclusion i))) := by
  apply completedGroupAlgebraPowerSeriesEval_surjective
  have h := Generation.topologicallyGenerates_image_of_continuousSurjective
    (Abelian.TopologicalAbelianization.mk sourceData.carrier)
    (Abelian.TopologicalAbelianization.mkₜ sourceData.carrier).continuous
    (Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)
    sourceData.isEpimorphicallyFree.generates_range
  rwa [← Set.range_comp'] at h

end FoxDifferential
