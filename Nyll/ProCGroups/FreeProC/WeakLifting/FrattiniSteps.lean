/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.StepKernel
public import Nyll.ProCGroups.FreeProC.WeakLifting.FrattiniFactors
public import Nyll.ProCGroups.FreeProC.WeakLifting.ProperSolutions

/-!
# Solving the chief steps of a Frattini cover
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open ClassFieldTower.ProP

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- Passing to a finer quotient below a Frattini kernel gives a
new Frattini cover of the coarser quotient. -/
theorem ker_quotientStep_le_frattini {M N : Subgroup A} [M.Normal] [N.Normal]
    (hle : M ≤ N) (h : N ≤ profiniteFrattini A) :
    (quotientStep hle).toMonoidHom.ker ≤ profiniteFrattini (A ⧸ M) := by
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M z
  have hx : x ∈ N := (QuotientGroup.eq_one_iff x).mp hz
  exact Frattini.map_le_of_surjective (ContinuousMonoidHom.quotientMk M)
    (QuotientGroup.mk'_surjective M) ⟨x, h hx, rfl⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {E : EpimorphismClass.{u}}

/-- Weak solvability for finite abelian minimal normal kernels
ensures proper solvability for finite minimal normal Frattini kernels. -/
theorem HasWeakLiftingProperty.proper_of_frattini_chief
    (h : HasWeakLiftingProperty G E.abelianChief)
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {α : A →ₜ* B} (hα : Function.Surjective α) (he : E.chief.Mem α)
    (hk : α.toMonoidHom.ker ≤ profiniteFrattini A) : HasProperLifts G α := by
  have hf : Finite α.toMonoidHom.ker := he.1.2
  have ha := Frattini.isMulCommutative_of_chief_le he.2 hk
  exact (h α hα ⟨he, ha⟩).to_proper_of_frattini hα hk

end ProCGroups.FreeProC.Characterization
