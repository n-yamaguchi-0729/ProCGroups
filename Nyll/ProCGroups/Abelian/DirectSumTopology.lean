/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CountableSumTopology
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # The topological direct sum of abelian groups

Use the finest group topology making the inclusions continuous. We keep
the topology local to avoid imposing it on algebraic direct sums.
-/

@[expose] public section

noncomputable section

open Topology Filter

namespace ProCGroups.Abelian

variable {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, AddCommGroup (G i)]
  [∀ i, TopologicalSpace (G i)]

/-- The coproduct topology in topological abelian groups. -/
def directSumTopology : AddGroupTopology (DirectSum ι G) :=
  AddGroupTopology.coinduced (fun x : Sigma G ↦ DirectSum.of G x.1 x.2)

local instance sumSpace : TopologicalSpace (DirectSum ι G) :=
  (directSumTopology G).toTopologicalSpace

local instance sumGroup : IsTopologicalAddGroup (DirectSum ι G) :=
  (directSumTopology G).toIsTopologicalAddGroup

/-- The canonical summand maps are continuous. -/
theorem continuous_directSum_of (i : ι) : Continuous (DirectSum.of G i) :=
  continuous_sigma_iff.mp
    (AddGroupTopology.coinduced_continuous (fun x : Sigma G ↦ DirectSum.of G x.1 x.2)) i

/-- A homomorphism out of the sum is continuous exactly when each
restriction is continuous. -/
theorem continuous_directSum_iff {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : DirectSum ι G →+ A) :
    Continuous f ↔ ∀ i, Continuous (f.comp (DirectSum.of G i)) := by
  refine ⟨fun h i ↦ h.comp (continuous_directSum_of G i), fun h ↦ ?_⟩
  let t : AddGroupTopology (DirectSum ι G) :=
    ⟨TopologicalSpace.induced f inferInstance, isTopologicalAddGroup_induced f⟩
  apply continuous_iff_le_induced.mpr
  change directSumTopology G ≤ t
  apply sInf_le
  apply continuous_iff_coinduced_le.mp
  apply continuous_induced_rng.mpr
  apply continuous_sigma_iff.mpr
  exact h

variable [∀ i, IsTopologicalAddGroup (G i)]

/-- For subgroups, openness can be checked on each summand. This uses
the discrete topology on the auxiliary quotient by the subgroup. -/
theorem isOpen_directSum_subgroup_iff (H : AddSubgroup (DirectSum ι G)) :
    IsOpen (H : Set (DirectSum ι G)) ↔
      ∀ i, IsOpen (DirectSum.of G i ⁻¹' (H : Set (DirectSum ι G))) := by
  refine ⟨fun h i ↦ h.preimage (continuous_directSum_of G i), fun h ↦ ?_⟩
  let q := QuotientAddGroup.mk' H
  let : TopologicalSpace (DirectSum ι G ⧸ H) := ⊥
  let : DiscreteTopology (DirectSum ι G ⧸ H) := ⟨rfl⟩
  have hq : Continuous q := by
    apply (continuous_directSum_iff G q).mpr
    intro i
    apply continuous_of_continuousAt_zero
    apply (continuousAt_const (y := (0 : DirectSum ι G ⧸ H))).congr
    filter_upwards [(h i).mem_nhds (show DirectSum.of G i 0 ∈ H by simp only [map_zero,
        zero_mem])] with x hx
    exact ((QuotientAddGroup.eq_zero_iff _).mpr hx).symm
  have he : (H : Set (DirectSum ι G)) = q ⁻¹' {0} :=
    Set.ext fun x ↦ (QuotientAddGroup.eq_zero_iff x).symm
  rw [he]
  exact (isOpen_discrete _).preimage hq

omit [∀ i, IsTopologicalAddGroup (G i)] in
/-- Kerz–Schmidt 6.2. The whole direct sum belongs to the connected
component of zero if each summand is connected. -/
theorem connectedSpace_directSum [∀ i, ConnectedSpace (G i)] :
    ConnectedSpace (DirectSum ι G) := by
  have h : connectedComponent (0 : DirectSum ι G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact mem_connectedComponent
    | of i a =>
      have ha : a ∈ connectedComponent (0 : G i) := by
          simp only [PreconnectedSpace.connectedComponent_eq_univ, Set.mem_univ]
      simpa only [map_zero] using (continuous_directSum_of G i).mapsTo_connectedComponent 0 ha
    | add a b ha hb => exact add_mem_connectedComponent_zero ha hb
  rw [connectedSpace_iff_univ, ← h]
  exact isConnected_connectedComponent

/-- Kerz–Schmidt 6.5. A countable direct sum of locally compact totally
disconnected groups has a basis of open subgroups. -/
theorem nonarchimedean_directSum [Countable ι] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, TotallyDisconnectedSpace (G i)] :
    NonarchimedeanAddGroup (DirectSum ι G) := by
  apply nonarchimedean_of_countable_family (DirectSum.of G) (continuous_directSum_of G)
    (fun H ↦ (isOpen_directSum_subgroup_iff G H).mpr)
  intro i x hx
  change x ∈ connectedComponent (0 : G i) at hx
  rw [connectedComponent_eq_singleton, Set.mem_singleton_iff] at hx
  rw [hx]
  exact zero_mem _

/-- Kerz–Schmidt 6.6 for any quotient of the topological direct sum, with
the component formula of 7.2. The subgroup of relations need not be closed. -/
theorem component_directSum_quotient [Countable ι] [∀ i, LocallyCompactSpace (G i)]
    (R : AddSubgroup (DirectSum ι G)) :
    let B := DirectSum ι G ⧸ R
    let q := QuotientAddGroup.mk' R
    NonarchimedeanAddGroup (B ⧸ AddSubgroup.connectedComponentOfZero B) ∧
    AddSubgroup.connectedComponentOfZero B =
      (⨆ i, (AddSubgroup.connectedComponentOfZero (G i)).map
        (q.comp (DirectSum.of G i))).topologicalClosure ∧
    AddSubgroup.connectedComponentOfZero B = ⨅ H : OpenAddSubgroup B, H.toAddSubgroup := by
  intro B q
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk R
  apply component_of_countable_family (fun i ↦ q.comp (DirectSum.of G i))
    (fun i ↦ hq.continuous.comp (continuous_directSum_of G i))
  intro H h
  exact hq.isOpen_preimage.mp ((isOpen_directSum_subgroup_iff G (H.comap q)).mpr h)

end ProCGroups.Abelian
