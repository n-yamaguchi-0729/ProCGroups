/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Transporting actual finite-step solvable quotients

An actual continuous group equivalence induces an actual continuous equivalence on the
quotients by the closed derived series. Both maps are the existing induced quotient maps,
with inverse laws checked on representatives.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- A continuous group equivalence induces an equivalence of the actual solvable quotients. -/
noncomputable def solvableQuotientContinuousMulEquiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (n : ℕ) : MaxSolvQuot G n ≃ₜ* MaxSolvQuot H n := by
  let f := topMaxSolvQuotMap (ContinuousMonoidHom.toContinuousMonoidHom e) n
  let g := topMaxSolvQuotMap (ContinuousMonoidHom.toContinuousMonoidHom e.symm) n
  refine ProCGroups.ContinuousMulEquiv.ofHomInv f g ?_ ?_
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (topDerivedTop G n) x
    change toMaxSolvQuot G n (e.symm (e a)) = toMaxSolvQuot G n a
    rw [e.symm_apply_apply]
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (topDerivedTop H n) x
    change toMaxSolvQuot H n (e (e.symm a)) = toMaxSolvQuot H n a
    rw [e.apply_symm_apply]

/-- The transported solvable quotient equivalence acts by the original map on representatives. -/
theorem solvableQuotientContinuousMulEquiv_apply_mk
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (n : ℕ) (g : G) :
    solvableQuotientContinuousMulEquiv e n (toMaxSolvQuot G n g) =
      toMaxSolvQuot H n (e g) := rfl

end ProCGroups.FiniteStepSolvableQuotients
