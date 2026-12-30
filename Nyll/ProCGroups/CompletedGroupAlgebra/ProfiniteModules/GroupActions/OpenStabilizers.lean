/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Tactic.TFAE

/-!
# Continuous group actions on discrete modules

For a discrete module, continuity is equivalent to being the union of
the fixed subgroups of open subgroups (Ribes–Zalesskii, Lemma 5.3.1).
For an abstract action of a topological group the same union gives the
subgroup of elements with open stabilizer.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

variable (M) in
/-- The fixed subgroup of a subgroup acting on an abelian group. -/
def fixed (H : Subgroup G) : AddSubgroup M where
  carrier := {x | ∀ g ∈ H, g • x = x}
  zero_mem' := fun g _ ↦ smul_zero g
  add_mem' := fun {x y} hx hy g hg ↦ (smul_add g x y).trans (congrArg₂ (· + ·) (hx g hg) (hy g hg))
  neg_mem' := fun {x} hx g hg ↦ (smul_neg g x).trans (congrArg Neg.neg (hx g hg))

/-- Membership in a fixed subgroup is the stabilizer inclusion. -/
theorem mem_fixed_iff {H : Subgroup G} {x : M} :
    x ∈ fixed M H ↔ H ≤ MulAction.stabilizer G x :=
  ⟨fun h g hg ↦ h g hg, fun h _ hg ↦ h hg⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- An open stabilizer is equivalent to being fixed by an open subgroup. -/
theorem isOpen_stabilizer_iff_mem_iUnion_fixed (x : M) :
    IsOpen (MulAction.stabilizer G x : Set G) ↔
      x ∈ ⋃ U : OpenSubgroup G, (fixed M U.toSubgroup : Set M) := by
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨⟨MulAction.stabilizer G x, h⟩, mem_fixed_iff.mpr le_rfl⟩
  · intro h
    obtain ⟨U, hu⟩ := Set.mem_iUnion.mp h
    exact Subgroup.isOpen_mono (mem_fixed_iff.mp hu) U.isOpen

variable [TopologicalSpace M] [DiscreteTopology M]

/-- A discrete module has a continuous action precisely when it is the union
of the fixed subgroups for open subgroups. -/
theorem continuousSMul_iff_iUnion_fixed :
    ContinuousSMul G M ↔
      (⋃ U : OpenSubgroup G, (fixed M U.toSubgroup : Set M)) = Set.univ := by
  rw [continuousSMul_iff_stabilizer_isOpen, Set.eq_univ_iff_forall]
  exact forall_congr' isOpen_stabilizer_iff_mem_iUnion_fixed

/-- The three equivalent criteria for a discrete group module. -/
theorem discrete_action_criteria :
    List.TFAE [ContinuousSMul G M,
      ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G),
      (⋃ U : OpenSubgroup G, (fixed M U.toSubgroup : Set M)) = Set.univ] := by
  tfae_have 1 ↔ 2 := continuousSMul_iff_stabilizer_isOpen
  tfae_have 1 ↔ 3 := continuousSMul_iff_iUnion_fixed
  tfae_finish

end GroupModule

end CompletedGroupAlgebra
