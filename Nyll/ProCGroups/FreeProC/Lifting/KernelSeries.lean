/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.ChiefRefinements
public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientWeight

/-!
# Chief series inside kernels of profinite epimorphisms
-/

@[expose] public section

namespace ProCGroups.LocalWeight

universe u

/-- Passing to the coset space cannot increase local weight. -/
theorem quotientLocalWeight_le {A : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (N : Subgroup A) : quotientLocalWeight A N ≤ localWeight A :=
  localWeightAt_image_le_of_continuous_open QuotientGroup.continuous_mk
    QuotientGroup.isOpenMap_coe

end ProCGroups.LocalWeight

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open FiniteGroupClass Order
open scoped Cardinal

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]

/-- A chief series in the kernel of a map, with length bounded
by the larger of the local weight of the source and `ℵ₀`. -/
theorem exists_kernelSeries (α : A →ₜ* B) :
    ∃ (K : ClosedNormalSubgroupData A) (μ : Ordinal.{u}),
      α.toMonoidHom.ker = K.toSubgroup ∧ μ ≤ (max ℵ₀ (localWeight A)).ord ∧
      Nonempty (TransfiniteChiefSeries allFinite K μ) := by
  let K : ClosedNormalSubgroupData A :=
    ⟨⟨α.toMonoidHom.ker, ContinuousMonoidHom.isClosed_ker α⟩, inferInstance⟩
  refine ⟨K, (max ℵ₀ (localWeight K.toSubgroup)).ord, rfl, ?_, ?_⟩
  · exact Cardinal.ord_le_ord.mpr (max_le_max le_rfl (localWeight_subgroup_le _))
  · exact exists_chiefSeries ProCGroups.FiniteGroupClass.allFinite_normalSubgroupClosed
      ProCGroups.FiniteGroupClass.allFinite_quotientClosed
      hasOpenNormalBasisInClass_allFinite K

/-- Small local weight of the image gives small local weight of all
quotients by sufficiently early terms of the kernel series. -/
theorem localWeight_quotient_kernelSeries_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (α : A →ₜ* B) (hα : Function.Surjective α) (hb : localWeight B < κ)
    {K : ClosedNormalSubgroupData A} (hk : α.toMonoidHom.ker = K.toSubgroup)
    {μ : Ordinal.{u}} (S : TransfiniteChiefSeries allFinite K μ)
    (hμ : μ ≤ κ.ord) {i : Ordinal.{u}} (hi : i < μ) :
    quotientLocalWeight A (S.series i).toSubgroup < κ := by
  refine quotientLocalWeight_lt_of_series hκ (hi.trans_le hμ) S.series ?_
    (fun j hj ↦ ⟨S.antitone (le_succ j), allFinite.finite_of_mem (S.step_mem j (hj.trans hi))⟩)
    (fun j _ ↦ S.limit_eq j)
  rwa [S.start_eq, quotientLocalWeight_of_surjective α hα hk]

end ProCGroups.FreeProC.Characterization
