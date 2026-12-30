/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.UniversalProperty.CompletedAlgebraLift

/-!
# Continuous extension of scalar orbits

On a discrete or profinite module, each orbit map extends linearly and
continuously to the completed algebra. The extension is unique by density.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [DistribMulAction G M]

variable (R G M) in
/-- Every orbit map admits a continuous linear extension on the completed
group algebra. -/
def HasExtendedOrbits : Prop :=
  ∀ x : M, ∃ f : CompletedGroupAlgebraCarrier R G →L[R] M,
    ∀ g : G, f (completedGroupAlgebraOf R G g) = g • x

/-- The extended scalar orbit, as a continuous linear map. -/
def HasExtendedOrbits.orbit (h : HasExtendedOrbits R G M) (x : M) :
    CompletedGroupAlgebraCarrier R G →L[R] M :=
  (h x).choose

/-- The chosen extension realizes the original group action. -/
theorem HasExtendedOrbits.orbit_of (h : HasExtendedOrbits R G M) (x : M) (g : G) :
    h.orbit x (completedGroupAlgebraOf R G g) = g • x :=
  (h x).choose_spec g

/-- The extension is unique whenever the target is Hausdorff. -/
theorem HasExtendedOrbits.unique [T2Space M] (h : HasExtendedOrbits R G M) (x : M)
    (f : CompletedGroupAlgebraCarrier R G →L[R] M)
    (hf : ∀ g : G, f (completedGroupAlgebraOf R G g) = g • x) : f = h.orbit x :=
  completedGroupAlgebraContinuousLinearMap_ext_of_basis R G fun g ↦
    (hf g).trans (h.orbit_of x g).symm

variable (R G M) [ContinuousSMul G M] [ContinuousSMul R M]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Orbits in a discrete module extend via finite group quotients. -/
theorem hasExtendedOrbits_discrete [DiscreteTopology M] : HasExtendedOrbits R G M :=
  fun x ↦ (completedGroupAlgebra_existsUnique_lift_to_discreteModule R G M
    (fun g : G ↦ g • x) (continuous_id.smul continuous_const)).exists

/-- Orbits in a profinite module extend by the free profinite module
property of the group algebra. -/
theorem hasExtendedOrbits_profinite [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
    [T2Space G] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] : HasExtendedOrbits R G M := by
  let coeff : ProfiniteCommRing := {
    toProfinite := Profinite.of R
    commRing := inferInstanceAs (CommRing R)
    isTopologicalRing := inferInstanceAs (IsTopologicalRing R) }
  let target : ProfiniteModule coeff.toProfiniteRing := {
    toProfinite := Profinite.of M
    addCommGroup := inferInstanceAs (AddCommGroup M)
    module := by
      change Module R M
      infer_instance
    isTopologicalAddGroup := inferInstanceAs (IsTopologicalAddGroup M)
    continuousSMul := by
      change ContinuousSMul R M
      infer_instance }
  have h := completedGroupAlgebraOf_hasFreeLiftTo coeff (ProfiniteGrp.of G) target
  change ∀ f : G → M, Continuous f → ∃! F : CompletedGroupAlgebraCarrier R G →L[R] M,
    ∀ g, F (completedGroupAlgebraOf R G g) = f g at h
  exact fun x ↦ (h (fun g : G ↦ g • x) (continuous_id.smul continuous_const)).exists

end GroupAction

end CompletedGroupAlgebra
