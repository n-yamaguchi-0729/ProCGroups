/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.FiniteCoefficientCochains
public import Nyll.GaloisCohomology.Topology.ContinuousCohomologyRepresentatives
public import Mathlib.GroupTheory.Torsion

/-!
# Finite coefficient submodules supporting a cohomology class

A representative has finite image on the compact space of tuples. For
torsion coefficients its values lie in a finite invariant submodule. The
inclusion reflects closedness, so the original class lifts to this submodule.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ContRepresentation

variable {A B : TopRep.{u} ℤ G}

/-- If the cochain underlying a cocycle lifts along an injection of coefficients,
the same is true of its class. -/
theorem exists_preimage_of_cochain [LocallyCompactSpace G]
    (f : B ⟶ A) (hf : Function.Injective f) (n : ℕ) (z : cocycles A n)
    (b : (homogeneousCochains B).X n)
    (hb : (cochainsMap (X := B) (Y := A) (ContinuousMonoidHom.id G) f).f n b =
      (homogeneousCochains A).iCycles n z) :
    ∃ y : continuousCohomology n B,
      map (ContinuousMonoidHom.id G) f n y = π A n z := by
  let C := homogeneousCochains A
  let D := homogeneousCochains B
  let ψ := cochainsMap (X := B) (Y := A) (ContinuousMonoidHom.id G) f
  have hc : C.d n (n + 1) (C.iCycles n z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d n (n + 1)) z
  have hd : D.d n (n + 1) b = 0 := by
    apply homogeneousCochains_map_injective G B A f hf (n + 1)
    have he := ConcreteCategory.congr_hom (ψ.comm n (n + 1)) b
    exact he.symm.trans ((congrArg (fun t : C.X n ↦ C.d n (n + 1) t) hb).trans
      (hc.trans (map_zero (ψ.f (n + 1)).hom).symm))
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let T := (continuousModuleComplexFunctor G).obj B
  let c := T.cyclesMk (i := n) b (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) hd
  let e := (D.sc n).mapCyclesIso F
  let w : cocycles B n := e.hom c
  have hw : D.iCycles n w = b := by
    have hw' : moduleCycle B n w = c := Iso.hom_inv_id_apply e c
    exact (moduleCycle_iCycles B n w).symm.trans
      ((congrArg (T.iCycles n) hw').trans (T.i_cyclesMk _ _ _ _))
  have hm : cocyclesMap (ContinuousMonoidHom.id G) f n w = z := by
    apply (ModuleCat.mono_iff_injective (F.map (C.iCycles n))).mp inferInstance
    exact (cochainOfMappedCocycle (ContinuousMonoidHom.id G) f n w).trans
      ((congrArg (fun t : D.X n ↦ ψ.f n t) hw).trans hb)
  exact ⟨π B n w, (ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.id G) f n) w).trans
    (congrArg (π A n) hm)⟩

/-- A class in discrete torsion coefficients is supported by a finite invariant submodule. -/
theorem exists_finite_preimage [CompactSpace G] [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (ht : IsAddTorsion A)
    (n : ℕ) (x : continuousCohomology n A) :
    ∃ (B : TopRep.{u} ℤ G) (j : B ⟶ A), Finite B ∧ DiscreteTopology B ∧
      Continuous (fun t : G × B ↦ B.ρ t.1 t.2) ∧ Function.Injective j ∧
      ∃ y : continuousCohomology n B, map (ContinuousMonoidHom.id G) j n y = x := by
  obtain ⟨z, rfl⟩ := π_surjective A n x
  let c := (homogeneousCochains A).iCycles n z
  let f := resolutionTupleHomeomorph G A (n + 1) c.val
  have hf : (Set.range f).Finite :=
    (isCompact_range f.continuous).finite (isDiscrete_iff_discreteTopology.mpr inferInstance)
  have ht' : Module.IsTorsion ℤ A := by
    intro a
    obtain ⟨m, hm, ha⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (ht a)
    refine ⟨⟨m, mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hm.ne')⟩, ?_⟩
    change (m : ℤ) • a = 0
    rwa [natCast_zsmul]
  obtain ⟨W, hfW, hfin, hW⟩ :=
    exists_finite_invariant_submodule_of_torsion ℤ G A hA ht' (Set.range f) hf
  let B := invariantSubmoduleTopRep ℤ G A W hW
  let j : B ⟶ A := invariantSubmoduleInclusion ℤ G A W hW
  have : DiscreteTopology B := invariantSubmoduleTopRep_discrete ℤ G A W hW
  have hB := invariantSubmoduleTopRep_action_continuous ℤ G A W hW hA
  have hj := invariantSubmoduleInclusion_injective ℤ G A W hW
  obtain ⟨b, hb⟩ := homogeneousCochains_map_preimage_of_tuple_preimages G B A j hB n c
    (fun a ↦ ⟨⟨f a, hfW ⟨a, rfl⟩⟩, rfl⟩)
  exact ⟨B, j, hfin, this, hB, hj, exists_preimage_of_cochain j hj n z b hb⟩

end ContinuousCohomology
