/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerScalars
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.UniformAction

/-!
# Joint continuity of profinite integer multiplication

In a profinite group all extended scalar orbits preserve each open
additive subgroup. These subgroups give joint continuity. For a discrete
torsion group, pointwise continuity of scalar orbits suffices directly.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion

namespace IntegerAction

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

/-- Extended scalar orbits preserve every closed additive subgroup. -/
theorem Extends.orbit_mem (h : Extends M) {H : AddSubgroup M} (hc : IsClosed (H : Set M))
    {x : M} (hx : x ∈ H) (a : ProfiniteInteger) : h.orbit x a ∈ H := by
  have hi : Set.range (fun n : ℤ ↦ (n : ProfiniteInteger)) ⊆ h.orbit x ⁻¹' (H : Set M) := by
    rintro _ ⟨n, rfl⟩
    change h.orbit x n ∈ H
    rw [h.orbit_int]
    exact H.zsmul_mem hx n
  exact closure_minimal hi (hc.preimage (h.orbit x).continuous) (denseRange_cast a)

/-- On a discrete torsion group the extended scalar action is continuous. -/
theorem Extends.continuous_discrete [DiscreteTopology M] (h : Extends M) :
    letI := h.module
    ContinuousSMul ProfiniteInteger M := by
  let _ := h.module
  exact ⟨continuous_prod_of_discrete_right.mpr fun x ↦ (h.orbit x).continuous⟩

variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]

/-- On a profinite group the extended scalar action is jointly continuous. -/
theorem Extends.continuous_profinite (h : Extends M) :
    letI := h.module
    ContinuousSMul ProfiniteInteger M := by
  let _ := h.module
  refine ⟨continuous_additive_family (fun a : ProfiniteInteger ↦ (a • ·))
    (fun x ↦ (h.orbit x).continuous) smul_sub ?_⟩
  intro U
  refine ⟨U, U.isOpen, U.zero_mem, fun a x hx ↦ ?_⟩
  exact h.orbit_mem (H := U.toAddSubgroup) U.isClosed hx a

/-- The canonical module on a profinite abelian group. -/
@[instance_reducible]
def profiniteModule : Module ProfiniteInteger M :=
  extends_profinite.module

/-- The canonical module on a profinite abelian group is continuous. -/
theorem continuous_profiniteModule :
    letI := profiniteModule (M := M)
    ContinuousSMul ProfiniteInteger M :=
  extends_profinite.continuous_profinite

end IntegerAction

end CompletedGroupAlgebra
