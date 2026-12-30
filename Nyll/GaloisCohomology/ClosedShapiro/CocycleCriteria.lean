/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCohomologyRepresentatives
public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom

/-!
# Pointwise tests for continuous cocycles

The homogeneous complex uses categorical kernels and cokernels.
A closed cochain defines a genuine cocycle by lifting its integral
scalar line into the kernel. A cochain primitive suffices to prove
vanishing of its class.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep

noncomputable section

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (A : TopRep.{u} ℤ G) (n : ℕ)

/-- Cocycles are determined by the underlying cochain. -/
theorem iCycles_injective :
    Function.Injective ((homogeneousCochains A).iCycles n) := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  exact (ModuleCat.mono_iff_injective (F.map ((homogeneousCochains A).iCycles n))).mp
    inferInstance

/-- The underlying homogeneous cochain of a cocycle is closed. -/
theorem iCycles_closed (z : cocycles A n) :
    (homogeneousCochains A).d n (n + 1) ((homogeneousCochains A).iCycles n z) = 0 :=
  ConcreteCategory.congr_hom ((homogeneousCochains A).iCycles_d n (n + 1)) z

/-- Construct a cocycle from a closed homogeneous cochain. -/
def cocycleOfClosed (c : (homogeneousCochains A).X n)
    (hc : (homogeneousCochains A).d n (n + 1) c = 0) : cocycles A n :=
  (homogeneousCochains A).liftCycles (CrossedHom.scalarLine c) (n + 1)
    (CochainComplex.next ℕ n) (CrossedHom.scalarLine_comp_eq_zero c _ hc) (ULift.up 1)

/-- The cocycle of a closed cochain has that cochain as its representative. -/
theorem iCycles_cocycleOfClosed (c : (homogeneousCochains A).X n)
    (hc : (homogeneousCochains A).d n (n + 1) c = 0) :
    (homogeneousCochains A).iCycles n (cocycleOfClosed A n c hc) = c := by
  unfold cocycleOfClosed
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  exact CrossedHom.scalarLine_one c

/-- A cochain primitive makes the cohomology class vanish. -/
theorem π_eq_zero_of_boundary (z : cocycles A (n + 1)) (b : (homogeneousCochains A).X n)
    (hb : (homogeneousCochains A).d n (n + 1) b = (homogeneousCochains A).iCycles (n + 1) z) :
    π A (n + 1) z = 0 := by
  let C := homogeneousCochains A
  have h : C.toCycles n (n + 1) b = z := by
    apply iCycles_injective
    exact (ConcreteCategory.congr_hom (C.toCycles_i n (n + 1)) b).trans hb
  rw [← h]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ n (n + 1)) b

end ContinuousCohomology
