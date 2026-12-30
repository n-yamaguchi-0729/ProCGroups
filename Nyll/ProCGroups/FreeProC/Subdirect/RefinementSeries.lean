/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.Intersections
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transfinite refinement of closed subdirect products

Compactness permits choosing the next refinement from the current
subdirect product alone. The limit steps are forced by continuity.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

open Order Set

/-- A continuous descending series of closed subdirect products. -/
structure RefinementSeries (R : Subgroup (G × H)) where
  /-- The relation at each stage. -/
  stage : Ordinal.{u} → Subgroup (G × H)
  /-- The initial relation. -/
  start_eq : stage 0 = R
  /-- Each later stage refines all preceding stages. -/
  antitone : Antitone stage
  /-- Every stage is closed and projects onto both groups. -/
  subdirect : ∀ i, IsClosedSubdirect (stage i)
  /-- At a limit take the intersection. -/
  limit_eq : ∀ j, IsSuccLimit j → stage j = ⨅ i : Iio j, stage i.val

/-- Each stage refines the initial relation. -/
theorem RefinementSeries.le (S : RefinementSeries R) (i) : S.stage i ≤ R :=
  (S.antitone zero_le).trans_eq S.start_eq

/-- Transfinite recursion with a prescribed refinement requirement at each step. -/
theorem IsClosedSubdirect.exists_refinement_series [CompactSpace G] [CompactSpace H]
    (hR : IsClosedSubdirect R) (μ : Ordinal.{u})
    (P : Ordinal.{u} → Subgroup (G × H) → Subgroup (G × H) → Prop)
    (h : ∀ i < μ, ∀ A : Subgroup (G × H), IsClosedSubdirect A → A ≤ R →
      ∃ B, B ≤ A ∧ IsClosedSubdirect B ∧ P i A B) :
    ∃ S : RefinementSeries R, ∀ i < μ, P i (S.stage i) (S.stage (succ i)) := by
  classical
  have hnext (i : Ordinal.{u}) (A : Subgroup (G × H)) :
      ∃ B, B ≤ A ∧ (IsClosedSubdirect A → A ≤ R → IsClosedSubdirect B ∧ (i < μ → P i A B)) := by
    by_cases ha : IsClosedSubdirect A ∧ A ≤ R ∧ i < μ
    · obtain ⟨B, hb, hs, hp⟩ := h i ha.2.2 A ha.1 ha.2.1
      exact ⟨B, hb, fun _ _ ↦ ⟨hs, fun _ ↦ hp⟩⟩
    · exact ⟨A, le_rfl, fun hs hl ↦ ⟨hs, fun hi ↦ (ha ⟨hs, hl, hi⟩).elim⟩⟩
  choose next hn using hnext
  let lim (j : Ordinal.{u}) (_ : IsSuccLimit j) (a : ∀ i < j, Subgroup (G × H)) :=
    ⨅ i : Iio j, a i.val i.property
  let F (j : Ordinal.{u}) : Subgroup (G × H) :=
    Ordinal.limitRecOn (motive := fun _ ↦ Subgroup (G × H)) j R next lim
  have hf : F 0 = R := Ordinal.limitRecOn_zero R next lim
  have hs (j) : F (succ j) = next j (F j) :=
    Ordinal.limitRecOn_add_one (motive := fun _ ↦ Subgroup (G × H)) j R next lim
  have hl (j) (hj : IsSuccLimit j) : F j = ⨅ i : Iio j, F i.val := by
    unfold F
    rw [Ordinal.limitRecOn_limit j R next lim hj]
  have ha : Antitone F := by
    intro i j hij
    induction j using Ordinal.limitRecOn with
    | zero => rw [le_antisymm hij zero_le]
    | add_one j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · change F (succ j) ≤ _
        rw [hs]
        exact (hn _ _).1.trans (ih (lt_succ_iff.mp hlt))
    | limit j hj _ =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · rw [hl j hj]
        exact iInf_le (fun t : Iio j ↦ F t.val) ⟨i, hlt⟩
  have ht (i) : F i ≤ R := (ha zero_le).trans_eq hf
  have hd (j) : IsClosedSubdirect (F j) := by
    induction j using Ordinal.limitRecOn with
    | zero => rwa [hf]
    | add_one j ih =>
      change IsClosedSubdirect (F (succ j))
      rw [hs]
      exact ((hn j (F j)).2 ih (ht j)).1
    | limit j hj ih =>
      have : Nonempty (Iio j) := ⟨⟨0, hj.bot_lt⟩⟩
      rw [hl j hj]
      apply IsClosedSubdirect.iInf (fun i : Iio j ↦ ih i.val i.property)
      intro i k
      exact ⟨max i k, ha (le_max_left i k : i ≤ max i k), ha (le_max_right i k)⟩
  refine ⟨⟨F, hf, ha, hd, hl⟩, fun i hi ↦ ?_⟩
  change P i (F i) (F (succ i))
  rw [hs]
  exact ((hn i (F i)).2 (hd i) (ht i)).2 hi

end ProCGroups.FreeProC.Characterization
