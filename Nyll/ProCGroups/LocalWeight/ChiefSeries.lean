/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ChiefSteps
public import Nyll.ProCGroups.LocalWeight.NormalSeriesRecursion
public import Nyll.ProCGroups.LocalWeight.RepeatedOrdinalIndices

/-!
# Chief series by repeated finite refinements

At each successor we inspect one finite quotient and decrease the image
of the current subgroup by a chief step whenever it is nontrivial. Every
selected quotient is inspected infinitely often. Since its subgroups form
a finite partial order, the image must become trivial. This gives a
continuous series without increasing the initial ordinal in the infinite
weight case.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Order ProC Set
open scoped Cardinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A continuous series in a closed normal subgroup, with all terms normal
in the ambient group. Repetitions are allowed, and every strict step is
maximal among proper ambient-normal subgroups. -/
structure TransfiniteChiefSeries (C : FiniteGroupClass.{u})
    (H : ClosedNormalSubgroupData G) (μ : Ordinal.{u}) where
  /-- The subgroup at each stage. -/
  series : Ordinal.{u} → ClosedNormalSubgroupData G
  /-- The starting subgroup. -/
  start_eq : series 0 = H
  /-- The terminal subgroup is trivial. -/
  bot_eq : (series μ).toSubgroup = ⊥
  /-- The series descends. -/
  antitone : Antitone (fun i ↦ (series i).toSubgroup)
  /-- Every term has a pro-`C` basis. -/
  term_mem : ∀ i, HasOpenNormalBasisInClass C (series i).toSubgroup
  /-- Every successor quotient belongs to `C`. -/
  step_mem : ∀ i < μ, C (ClosedNormalSubgroupData.stepQuotient G (series i) (series (succ i)))
  /-- Successor stages are repetitions or chief steps. -/
  step_maximal : ∀ i < μ, (series (succ i)).toSubgroup = (series i).toSubgroup ∨
    IsChiefStep (series i).toSubgroup (series (succ i)).toSubgroup
  /-- At a limit ordinal take the intersection of earlier terms. -/
  limit_eq : ∀ j, IsSuccLimit j → (series j).toSubgroup = ⨅ i : Iio j, (series i.val).toSubgroup

variable [IsTopologicalGroup G] [CompactSpace G] {C : FiniteGroupClass.{u}}

/-- One chief refinement, with an idle step when the finite image is trivial. -/
private theorem exists_refinement (A : ClosedNormalSubgroupData G) (U : OpenNormalSubgroup G) :
    ∃ B : ClosedNormalSubgroupData G, B.toSubgroup ≤ A.toSubgroup ∧
      A.toSubgroup ⊓ (U : Subgroup G) ≤ B.toSubgroup ∧
      (B.toSubgroup = A.toSubgroup ∨ IsChiefStep A.toSubgroup B.toSubgroup) ∧
      (¬A.toSubgroup ≤ (U : Subgroup G) →
        B.toSubgroup.map (QuotientGroup.mk' (U : Subgroup G)) <
        A.toSubgroup.map (QuotientGroup.mk' (U : Subgroup G))) := by
  by_cases h : A.toSubgroup ≤ (U : Subgroup G)
  · exact ⟨A, le_rfl, inf_le_left, Or.inl rfl, fun hn ↦ (hn h).elim⟩
  obtain ⟨B, hle, hch, hlt⟩ := exists_chief_step A U h
  exact ⟨B, hch.2.1.le, hle, Or.inr hch, fun _ ↦ hlt⟩

/-- Given at most `κ` ambient open normal tests separating the elements
of a closed normal subgroup, one can refine to an ambient chief series
of length `κ.ord` for any infinite cardinal `κ`. -/
theorem exists_chiefSeries_of_separating_family (hC : C.NormalSubgroupClosed)
    (hq : C.QuotientClosed) (hG : HasOpenNormalBasisInClass C G)
    (H : ClosedNormalSubgroupData G) {ι : Type u} [Nonempty ι] (U : ι → OpenNormalSubgroup G)
    (hsep : ∀ x : G, x ∈ H.toSubgroup → (∀ i, x ∈ U i) → x = 1)
    {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (hcard : #ι ≤ κ) :
    Nonempty (TransfiniteChiefSeries C H κ.ord) := by
  obtain ⟨σ, hσ⟩ := exists_repeated_ordinal_enumeration hinf hcard
  let q (a : ι) := QuotientGroup.mk' (U a : Subgroup G)
  let P (i : Ordinal.{u}) (A B : ClosedNormalSubgroupData G) :=
    A.toSubgroup ⊓ (U (σ i) : Subgroup G) ≤ B.toSubgroup ∧
    (B.toSubgroup = A.toSubgroup ∨ IsChiefStep A.toSubgroup B.toSubgroup) ∧
    (¬A.toSubgroup ≤ (U (σ i) : Subgroup G) →
      B.toSubgroup.map (q (σ i)) < A.toSubgroup.map (q (σ i)))
  obtain ⟨F, h₀, ha, hs, hl⟩ := exists_descending_normal_series H κ.ord P
    (fun i _ A ↦ exists_refinement A (U (σ i)))
  refine ⟨{
    series := F
    start_eq := h₀
    bot_eq := ?_
    antitone := ha
    term_mem := fun i ↦ hG.of_normalSubgroup hC _
    step_mem := fun i hi ↦ hG.normal_section_mem hC hq _ _ (U (σ i)) (hs i hi).1
    step_maximal := fun i hi ↦ (hs i hi).2.1
    limit_eq := hl }⟩
  refine bot_unique fun x hx ↦ hsep x ?_ ?_
  · rw [← h₀]
    exact ha zero_le hx
  intro a
  let f (i) := (F i).toSubgroup.map (q a)
  have : Finite (Subgroup (G ⧸ (U a : Subgroup G))) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  have hf : Antitone f := fun _ _ hij ↦ Subgroup.map_mono (ha hij)
  obtain ⟨i, hi, he, hsame⟩ := exists_stationary_index_of_antitone
    (P := fun i ↦ σ i = a) (hσ a) hf
  have hdrop := (hs i hi).2.2
  rw [he] at hdrop
  have hle : (F i).toSubgroup ≤ (U a : Subgroup G) :=
    of_not_not (fun hn ↦ (hdrop hn).ne hsame)
  exact hle (ha hi.le hx)

end ProCGroups.LocalWeight
