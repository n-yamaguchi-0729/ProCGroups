/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomRestrictionLimit
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules

/-!
# Compact-open Hom over the finite submodules of a discrete source

Over a compact coefficient ring, the canonical system of finite submodules
is directed and exhausts every discrete module. It gives the finite-source
form of the comparison of Ribes–Zalesskii, Lemma 5.1.4(b).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable (R B : Type*) [Ring R] [AddCommGroup B] [Module R B]

/-- The family of all finite submodules, ordered by inclusion. -/
abbrev finitePieces : {C : Submodule R B // Finite C} → Submodule R B := Subtype.val

/-- The family of all finite submodules increases with its index. -/
theorem monotone_finitePieces : Monotone (finitePieces R B) := fun _ _ h ↦ h

variable [TopologicalSpace R] [CompactSpace R] [TopologicalSpace B] [DiscreteTopology B]
  [IsTopologicalAddGroup B] [ContinuousSMul R B]

/-- The finite submodules over a compact ring form a directed family. -/
theorem finitePieces_directed :
    Directed (· ≤ ·) (id : {C : Submodule R B // Finite C} → _) := by
  intro C D
  have hc : (C.val : Set B).Finite := C.property
  have hd : (D.val : Set B).Finite := D.property
  obtain ⟨E, he, hs⟩ := exists_finite_submodule_containing R (hc.union hd)
  exact ⟨⟨E, he⟩, fun _ hx ↦ hs (Or.inl hx), fun _ hx ↦ hs (Or.inr hx)⟩

/-- The family of finite submodules covers the discrete module. -/
theorem finitePieces_cover (x : B) : ∃ j, x ∈ finitePieces R B j := by
  obtain ⟨C, hC, hx⟩ := exists_finite_submodule_containing R (Set.finite_singleton x)
  exact ⟨⟨C, hC⟩, hx rfl⟩

variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, Module R (S.X i)]
  [IsModuleSystem R S] [∀ i, IsTopologicalAddGroup (S.X i)]

/-- The canonical comparison with the limit over all stages and all finite
submodules of the discrete source. -/
def finitePiecesLimitEquiv : CompactOpenHom R B S.inverseLimit ≃ₜ+
    (restrictionSystem S (finitePieces R B) (monotone_finitePieces R B)).inverseLimit :=
  restrictionLimitEquiv S (finitePieces R B) (monotone_finitePieces R B)
    (finitePieces_directed R B) (finitePieces_cover R B)

/-- Evaluation of the finite-source comparison at a single pair of indices. -/
theorem finitePiecesLimitEquiv_apply (f : CompactOpenHom R B S.inverseLimit)
    (i : I) (j : {C : Submodule R B // Finite C}) (x : j.val) :
    (finitePiecesLimitEquiv R B S f).val (i, j) x = S.projection i (f x.val) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
