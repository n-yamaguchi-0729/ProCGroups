/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompactModuleSeparation
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.FiniteRingPresentation
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenSubmoduleLimit

/-!
# Finite presentations of compact Hausdorff topological rings and modules

The open quotient systems for a compact Hausdorff ring and its compact
Hausdorff modules give finite discrete presentations without any separate
hypothesis on connected components.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

universe u

variable (R : Type u) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- A topological ring with identity is an inverse limit of finite discrete
rings with surjective transitions if and only if it is compact Hausdorff
(Ribes–Zalesskii, Proposition 5.1.2(a),(b),(f)). -/
theorem nonempty_finiteRingPresentation_iff_compact_t2 :
    Nonempty (FiniteRingPresentation.{u, u, u} R) ↔ CompactSpace R ∧ T2Space R := by
  rw [nonempty_finiteRingPresentation_iff]
  constructor
  · exact fun h ↦ ⟨h.1, h.2.1⟩
  · rintro ⟨hc, ht⟩
    exact ⟨hc, ht, compactRing_totallyDisconnectedSpace R⟩

variable [CompactSpace R] [T2Space R]

/-- The presentation by all open two-sided ideals for a compact Hausdorff ring. -/
def compactRingPresentation : FiniteRingPresentation.{u, u, u} R := by
  have := compactRing_totallyDisconnectedSpace R
  exact openIdealPresentation R

/-- Distinct elements of a compact Hausdorff ring are separated by a finite
quotient by an open two-sided ideal. -/
theorem exists_finite_open_ideal_quotient_separating {x y : R} (h : x ≠ y) :
    ∃ i : OpenIdealIndex R, Finite (R ⧸ openIdealFamily R i) ∧
      Ideal.Quotient.mk (openIdealFamily R i) x ≠ Ideal.Quotient.mk (openIdealFamily R i) y := by
  have := compactRing_totallyDisconnectedSpace R
  by_contra he
  apply h
  apply (openIdealLimitEquiv R).injective
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [openIdealLimitEquiv_apply, openIdealLimitEquiv_apply]
  exact of_not_not fun hn ↦ he ⟨i, (openIdealSystem_finite_discrete R i).1, hn⟩

section

omit [T2Space R]

variable (M : Type*) [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul R M] [CompactSpace M] [T2Space M]

/-- The finite quotient presentation for any compact Hausdorff module over a
compact coefficient ring. -/
def compactModuleLimitEquiv : M ≃L[R] (openSubmoduleSystem R M).inverseLimit := by
  have := compactModule_totallyDisconnectedSpace R (M := M)
  exact openSubmoduleLimitEquiv R M

/-- The projection to a finite quotient is its original quotient homomorphism. -/
theorem compactModuleLimitEquiv_apply (x : M) (i : (ProfiniteModuleOpenSubmodule R M)ᵒᵈ) :
    (compactModuleLimitEquiv R M x).val i = (openSubmoduleFamily R M i).mkQ x := rfl

end

end CompletedGroupAlgebra
