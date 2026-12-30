/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Instances.ZMod
public import Nyll.ProCGroups.FreeProC.FinitelyGenerated
public import Nyll.ProCGroups.ReidemeisterSchreier.Profinite.OpenSubgroups.BasisFiniteRank
public import Nyll.ProCGroups.FiniteGroups.AllFinite

/-! # Counting homomorphisms from open subgroups of a free profinite group -/

public section

open ProCGroups.ProC

namespace ProCGroups.FreeProC

universe u

/-- The cardinality of continuous homomorphisms to a finite discrete group is its
cardinality to the power given by the Schreier rank of the open subgroup. -/
theorem natCard_hom_openSubgroup_freeProfinite
    {X F : Type u} [Finite X] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ι : X → F}
    (hF : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.allFinite) X F ι)
    (U : OpenSubgroup F)
    (T : Type u) [Group T] [Finite T] [TopologicalSpace T] [DiscreteTopology T] :
    Nat.card (U →ₜ* T) = Nat.card T ^
      _root_.ReidemeisterSchreier.Schreier.rankTransform (Nat.card X)
        (U : Subgroup F).index := by
  classical
  let C : FiniteGroupClass.{u} := FiniteGroupClass.allFinite
  let hVar : C.Variety := ⟨FiniteGroupClass.allFinite_subgroupClosed,
    FiniteGroupClass.allFinite_quotientClosed,
    FiniteGroupClass.allFinite_formation.finiteProductClosed⟩
  have hcyc : ∃ (A : Type u) (_ : Group A) (_ : Finite A),
      C A ∧ IsCyclic A ∧ Nontrivial A := by
    refine ⟨ULift.{u} (Multiplicative (ZMod 2)), inferInstance, inferInstance,
      (inferInstance : Finite (ULift.{u} (Multiplicative (ZMod 2)))), ?_, inferInstance⟩
    exact (MulEquiv.ulift (α := Multiplicative (ZMod 2))).isCyclic.mpr inferInstance
  obtain ⟨V, ⟨e⟩, hcard⟩ :=
    _root_.ReidemeisterSchreier.Profinite.exists_basis_openSubgroup_of_extensionClosed_finiteRank
      C hVar FiniteGroupClass.allFinite_isomClosed FiniteGroupClass.allFinite_extensionClosed
      hcyc hF U
  have hVcard := congrArg Cardinal.toNat hcard
  rw [Cardinal.toNat_natCast] at hVcard
  change Nat.card V.basis = _ at hVcard
  obtain ⟨eVFin⟩ := Cardinal.mk_eq_nat_iff.mp hcard
  let : Finite V.basis := Finite.of_injective eVFin eVFin.injective
  let : TopologicalSpace V.basis := ⊥
  let : DiscreteTopology V.basis := ⟨rfl⟩
  let : Fact C.Variety := ⟨hVar⟩
  let : Fact C.IsomClosed := ⟨FiniteGroupClass.allFinite_isomClosed⟩
  let hV := V.isEpimorphicallyFree.isFreeProCGroup_of_finite C
  let hT : HasOpenNormalBasisInClass C T := hasOpenNormalBasisInClass_allFinite
  let ev : V.carrier →ₜ* U := ⟨e.toMulEquiv.toMonoidHom, e.continuous_toFun⟩
  let eu : U →ₜ* V.carrier := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous_toFun⟩
  let eV : (U →ₜ* T) ≃ (V.basis → T) :=
    { toFun := fun f i => f (e (V.inclusion i))
      invFun := fun v => (hV.liftHom hT v continuous_of_discreteTopology).comp eu
      left_inv := by
        intro f
        have hlift : hV.liftHom hT (fun i => f (e (V.inclusion i)))
            continuous_of_discreteTopology = f.comp ev :=
          (hV.liftHom_unique hT _ continuous_of_discreteTopology
            (f := f.comp ev) (fun _ => rfl)).symm
        change (hV.liftHom hT (fun i => f (e (V.inclusion i)))
          continuous_of_discreteTopology).comp eu = f
        rw [hlift]
        ext t
        exact congrArg f (e.apply_symm_apply t)
      right_inv := by
        intro v
        funext i
        change hV.liftHom hT v continuous_of_discreteTopology (e.symm (e (V.inclusion i))) = v i
        rw [e.symm_apply_apply, hV.liftHom_apply] }
  rw [Nat.card_congr eV, Nat.card_fun, hVcard]
  rfl

end ProCGroups.FreeProC
