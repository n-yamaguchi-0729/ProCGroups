/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerContinuity
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules

/-!
# Existence and uniqueness of profinite integer actions

Every profinite abelian group carries a unique continuous module structure.
For a discrete abelian group existence of such a structure is equivalent to
torsion (Ribes–Zalesskii, Lemma 4.1.1 and Proposition 5.3.6(b)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion

namespace IntegerAction

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

/-- Continuous profinite integer actions on a Hausdorff abelian group are
unique by density. -/
theorem module_unique [T2Space M] (a b : Module ProfiniteInteger M)
    (ha : letI := a; ContinuousSMul ProfiniteInteger M)
    (hb : letI := b; ContinuousSMul ProfiniteInteger M) : a = b := by
  have he : ∀ c : Module ProfiniteInteger M,
      (letI := c; ContinuousSMul ProfiniteInteger M) →
      ∀ x : M, Continuous (fun r : ProfiniteInteger ↦ c.smul r x) ∧
      ∀ n : ℤ, c.smul (n : ProfiniteInteger) x = n • x := by
    intro c hc x
    let _ := c
    exact ⟨continuous_id.smul continuous_const, fun n ↦ Int.cast_smul_eq_zsmul _ n x⟩
  apply Module.ext
  funext r x
  obtain ⟨hac, hai⟩ := he a ha x
  obtain ⟨hbc, hbi⟩ := he b hb x
  exact congrFun (denseRange_cast.equalizer hac hbc (funext fun n ↦
    (hai n).trans (hbi n).symm)) r

/-- A profinite abelian group has a unique continuous module structure
over the profinite integers. -/
theorem existsUnique_profinite [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] :
    ∃! a : Module ProfiniteInteger M, letI := a; ContinuousSMul ProfiniteInteger M :=
  ⟨profiniteModule, continuous_profiniteModule,
    fun b hb ↦ module_unique b _ hb continuous_profiniteModule⟩

variable [DiscreteTopology M]

/-- The canonical module on a discrete torsion abelian group. -/
@[instance_reducible]
def torsionModule (h : IsAddTorsion M) : Module ProfiniteInteger M :=
  (extends_discrete_torsion h).module

/-- The action on the canonical torsion module is continuous. -/
theorem continuous_torsionModule (h : IsAddTorsion M) :
    letI := torsionModule h
    ContinuousSMul ProfiniteInteger M :=
  (extends_discrete_torsion h).continuous_discrete

/-- A discrete torsion abelian group has a unique continuous module
structure over the profinite integers. -/
theorem existsUnique_discrete_torsion (h : IsAddTorsion M) :
    ∃! a : Module ProfiniteInteger M, letI := a; ContinuousSMul ProfiniteInteger M :=
  ⟨torsionModule h, continuous_torsionModule h,
    fun b hb ↦ module_unique b _ hb (continuous_torsionModule h)⟩

/-- A discrete abelian group has a continuous action of the profinite
integers exactly when it is torsion. -/
theorem exists_discrete_iff_isAddTorsion :
    (∃ a : Module ProfiniteInteger M, letI := a; ContinuousSMul ProfiniteInteger M) ↔
      IsAddTorsion M := by
  constructor
  · rintro ⟨a, ha⟩
    let _ := a
    exact discreteModule_isAddTorsion ProfiniteInteger M
  · exact fun h ↦ (existsUnique_discrete_torsion h).exists

end IntegerAction

end CompletedGroupAlgebra
