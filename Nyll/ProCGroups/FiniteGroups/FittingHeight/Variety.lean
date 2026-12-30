/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.LowerSeries
public import Nyll.ProCGroups.FiniteGroups.Solvable

/-!
# Finite groups of bounded Fitting height

The class of finite groups of Fitting height at most a fixed bound
is a variety of solvable groups. It is defined using the canonical
series so that maps and normal subgroup tests apply directly.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

open FiniteGroups

universe u

/-- Finite groups of Fitting height at most `n`, equivalently those
with a normal series of length `n` and nilpotent factors. -/
def fittingHeightLE (n : ℕ) : FiniteGroupClass.{u} where
  pred G _ := Finite G ∧ lowerFittingSeries G n = ⊥
  finite_of_mem h := h.1
  mem_of_mulEquiv := by
    rintro G Q _ _ e ⟨hf, he⟩
    refine ⟨Finite.of_equiv G e.toEquiv, ?_⟩
    rw [← map_lowerFittingSeries (f := e.toMonoidHom) e.surjective, he, Subgroup.map_bot]

/-- **Ribes–Zalesskii, §4.2.** Groups of bounded Fitting height
form a variety of finite groups. -/
theorem fittingHeightLE_variety (n : ℕ) : Variety (fittingHeightLE.{u} n) := by
  constructor
  · rintro G _ H ⟨hf, he⟩
    refine ⟨inferInstance, ?_⟩
    apply bot_unique
    intro x hx
    have h := (map_lowerFittingSeries_le H.subtype n).trans he.le
    exact Subgroup.mem_bot.mpr (Subtype.ext
      (Subgroup.mem_bot.mp (h (Subgroup.mem_map_of_mem _ hx))))
  · rintro G _ N _ ⟨hf, he⟩
    exact ⟨inferInstance, (lowerFittingSeries_le_iff n).mp (he.le.trans bot_le)⟩
  · intro ι _ G _ h
    have hf (i) : Finite (G i) := (h i).1
    refine ⟨inferInstance, bot_unique ?_⟩
    intro x hx
    apply Subgroup.mem_bot.mpr
    funext i
    exact Subgroup.mem_bot.mp
      (((map_lowerFittingSeries_le (Pi.evalMonoidHom G i) n).trans (h i).2.le)
        (Subgroup.mem_map_of_mem _ hx))

/-- In particular the class is a formation. -/
theorem fittingHeightLE_formation (n : ℕ) : Formation (fittingHeightLE.{u} n) :=
  variety_formation (fittingHeightLE_variety n) (fittingHeightLE n).isomClosed

/-- A finite group of finite Fitting height is solvable. -/
theorem fittingHeightLE_to_solvable {G : Type u} [Group G] {n : ℕ}
    (h : fittingHeightLE n G) : solvable G := by
  induction n generalizing G with
  | zero =>
    have ht : (⊤ : Subgroup G) = ⊥ := h.2
    have he (x : G) : x = 1 := Subgroup.mem_bot.mp (ht.le (Subgroup.mem_top x))
    have : Subsingleton G := ⟨fun x y ↦ (he x).trans (he y).symm⟩
    exact ⟨h.1, inferInstance⟩
  | succ n ih =>
    have : Finite G := h.1
    let K := lowerFittingSeries G n
    have : Group.IsNilpotent K := nilpotentResidual_eq_bot_iff.mp h.2
    have hq : fittingHeightLE n (G ⧸ K) :=
      ⟨inferInstance, (lowerFittingSeries_le_iff n).mp le_rfl⟩
    exact ⟨h.1, (Group.isSolvable_iff_subgroup_quotient K).mpr ⟨inferInstance, (ih hq).2⟩⟩

end ProCGroups.FiniteGroupClass
