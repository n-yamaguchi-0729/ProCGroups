/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubmoduleQuotientLimit

/-!
# A profinite module as the limit of its finite quotients

The quotient system uses all open submodules, ordered by reverse inclusion.
This realizes the inverse limit in Ribes–Zalesskii, Lemma 5.1.1(b).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- The family of all open submodules with the ordering used for finite quotients. -/
abbrev openSubmoduleFamily : (ProfiniteModuleOpenSubmodule R M)ᵒᵈ → Submodule R M :=
  fun i ↦ (OrderDual.ofDual i).val

/-- The indexing preorder for the open quotients is directed by intersection. -/
theorem openSubmoduleFamily_directed :
    Directed (· ≤ ·) (id : (ProfiniteModuleOpenSubmodule R M)ᵒᵈ → _) := by
  intro i j
  let K : ProfiniteModuleOpenSubmodule R M :=
    ⟨openSubmoduleFamily R M i ⊓ openSubmoduleFamily R M j,
      (OrderDual.ofDual i).property.inter (OrderDual.ofDual j).property⟩
  refine ⟨OrderDual.toDual K, ?_, ?_⟩
  · exact (inf_le_left : K.val ≤ openSubmoduleFamily R M i)
  · exact (inf_le_right : K.val ≤ openSubmoduleFamily R M j)

/-- The inverse system of all quotients by open submodules. -/
abbrev openSubmoduleSystem :=
  submoduleQuotientSystem (openSubmoduleFamily R M) (fun _ _ h ↦ h)

instance : IsAddGroupSystem (openSubmoduleSystem R M) :=
  instIsAddGroupSystemSubmoduleQuotientSystem (openSubmoduleFamily R M) (fun _ _ h ↦ h)

instance : IsModuleSystem R (openSubmoduleSystem R M) :=
  instIsModuleSystemSubmoduleQuotientSystem (openSubmoduleFamily R M) (fun _ _ h ↦ h)

/-- The system of quotients by open submodules is surjective. -/
theorem openSubmoduleSystem_surjective {i j : (ProfiniteModuleOpenSubmodule R M)ᵒᵈ}
    (h : i ≤ j) : Function.Surjective ((openSubmoduleSystem R M).map h) :=
  submoduleQuotientSystem_surjective _ _ h

variable [IsTopologicalAddGroup M] [CompactSpace M]

/-- The stages in the open quotient system are finite discrete modules. -/
theorem openSubmoduleSystem_finite_discrete (i : (ProfiniteModuleOpenSubmodule R M)ᵒᵈ) :
    Finite ((openSubmoduleSystem R M).X i) ∧ DiscreteTopology ((openSubmoduleSystem R M).X i) :=
  submoduleQuotientSystem_finite_discrete (openSubmoduleFamily R M) _
    (fun j ↦ (OrderDual.ofDual j).property) i

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [ContinuousSMul R M] [T2Space M] [TotallyDisconnectedSpace M]

/-- A profinite module is the inverse limit, as a topological module, of its
finite discrete quotient modules (Ribes–Zalesskii, Lemma 5.1.1(b)). -/
def openSubmoduleLimitEquiv : M ≃L[R] (openSubmoduleSystem R M).inverseLimit := by
  have : Nonempty (ProfiniteModuleOpenSubmodule R M)ᵒᵈ :=
    ⟨OrderDual.toDual ⟨⊤, isOpen_univ⟩⟩
  refine submoduleQuotientLimitEquiv (openSubmoduleFamily R M) _
    (openSubmoduleFamily_directed R M) (fun i ↦ (OrderDual.ofDual i).property) ?_
  intro U hU
  obtain ⟨N, ho, hs, _⟩ := profiniteModule_hasFiniteIndexSubmoduleBasis R M U hU
  exact ⟨OrderDual.toDual ⟨N, ho⟩, hs⟩

/-- The limit isomorphism has the quotient maps as its coordinates. -/
theorem openSubmoduleLimitEquiv_apply (x : M) (i : (ProfiniteModuleOpenSubmodule R M)ᵒᵈ) :
    (openSubmoduleLimitEquiv R M x).val i = (openSubmoduleFamily R M i).mkQ x := rfl

end CompletedGroupAlgebra
