/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.EquivariantHomeomorph
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.CoinducedMap

/-!
# Lifting coinduced vectors by a transversal

Choose a preimage on each right coset representative. Extension by
the subgroup action is continuous because the transversal is
continuous and the coefficient modules are discrete. Thus relative
coinduction preserves surjections, even for subgroups of infinite
index.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra.SubgroupAction

open GroupAction

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G)

local notation "CGA" => CompletedGroupAlgebraCarrier

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Module (CGA R H) A] [ContinuousSMul (CGA R H) A]

namespace Coinduced

variable {R H A}

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [Module (CGA R H) B] [ContinuousSMul (CGA R H) B] [DiscreteTopology B]
variable [T2Space G] (hH : IsClosed (H : Set G))

open ProCGroups.ProC.ClosedCosets

/-- Extend an arbitrary continuous family of vectors indexed by right cosets. -/
def fromTransversal (u : C(G ⧸ H, B)) : Coinduced R H B := by
  let w : C(G, B) := ⟨fun g ↦ completedGroupAlgebraOf R H (retract H hH g) • u (orbit H g),
    ((continuous_completedGroupAlgebraOf R H).comp (continuous_retract H hH)).smul
      (u.continuous.comp (continuous_orbit H))⟩
  refine ⟨GroupModule.Coinduced.ofMap w, ?_⟩
  intro h g
  change completedGroupAlgebraOf R H (retract H hH (h.val * g)) • u (orbit H (h.val * g)) =
    completedGroupAlgebraOf R H h • (completedGroupAlgebraOf R H (retract H hH g) • u (orbit H g))
  rw [retract_mul, orbit_mul, completedGroupAlgebraOf_mul, mul_smul]

include hH in
/-- Coinduction of a surjective map of discrete completed modules is surjective. -/
theorem map_surjective (p : B →L[CGA R H] A) (hp : Function.Surjective p) :
    Function.Surjective (map p) := by
  intro v
  let s : C(G ⧸ H, G) := ⟨fun x ↦ (representative H hH x)⁻¹,
    (continuous_representative H hH).inv⟩
  let b : C(A, B) := ⟨Function.surjInv hp, continuous_of_discreteTopology⟩
  let u := b.comp (v.val.toMap.comp s)
  refine ⟨fromTransversal hH u, ext ?_⟩
  intro g
  rw [value_map]
  change p (completedGroupAlgebraOf R H (retract H hH g) •
    Function.surjInv hp (value v (s (orbit H g)))) = value v g
  rw [map_smul, Function.surjInv_eq hp]
  exact (value_mul v (retract H hH g) (s (orbit H g))).symm.trans
    (congrArg (value v) (mul_inv_cancel_right g _))

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
