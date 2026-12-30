/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.FiniteQuotients
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Recovering a compact module from a system of open submodules

An antitone family of open submodules forming a neighborhood basis gives a
surjective inverse system of finite discrete quotients. The isomorphism to the
limit uses density of the canonical maps followed by compactness.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.InverseSystems
open scoped Topology

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [Preorder I] (N : I → Submodule R M) (hN : Antitone N)

/-- The inverse system of quotient modules with their quotient topologies. -/
abbrev submoduleQuotientSystem : InverseSystem (I := I) where
  X i := M ⧸ N i
  topologicalSpace _ := inferInstance
  map h := Submodule.factor (hN h)
  continuous_map {i j} _ := (N j).isQuotientMap_mkQ.continuous_iff.mpr (N i).continuous_mkQ
  map_id i := by
    funext x
    obtain ⟨y, rfl⟩ := (N i).mkQ_surjective x
    rfl
  map_comp hij hjk := funext fun x ↦ Submodule.factor_comp_apply (hN hjk) (hN hij) x

instance : IsAddGroupSystem (submoduleQuotientSystem N hN) where
  map_zero h := map_zero (Submodule.factor (hN h))
  map_add h := map_add (Submodule.factor (hN h))
  map_neg h := map_neg (Submodule.factor (hN h))

instance : IsModuleSystem R (submoduleQuotientSystem N hN) where
  map_smul h := map_smul (Submodule.factor (hN h))

/-- All transition homomorphisms are onto. -/
theorem submoduleQuotientSystem_surjective {i j : I} (h : i ≤ j) :
    Function.Surjective ((submoduleQuotientSystem N hN).map h) :=
  Submodule.factor_surjective (hN h)

/-- Canonical continuous linear map to the limit of the quotient modules. -/
def submoduleQuotientLimitMap : M →L[R] (submoduleQuotientSystem N hN).inverseLimit where
  toFun x := ⟨fun i ↦ (N i).mkQ x, fun _ _ _ ↦ rfl⟩
  map_add' x y := Subtype.ext (funext fun i ↦ map_add (N i).mkQ x y)
  map_smul' r x := Subtype.ext (funext fun i ↦ map_smul (N i).mkQ r x)
  cont := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (N i).continuous_mkQ

variable [Nonempty I] (hd : Directed (· ≤ ·) (id : I → I))

include hd in
/-- For any directed family of submodules the diagonal map has dense image. -/
theorem submoduleQuotientLimitMap_dense : DenseRange (submoduleQuotientLimitMap N hN) :=
  (submoduleQuotientSystem N hN).denseRange_lift (fun i ↦ (N i).mkQ)
    (fun _ _ _ ↦ rfl) (fun i ↦ (N i).mkQ_surjective) hd

variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
  (ho : ∀ i, IsOpen (N i : Set M)) (hb : ∀ U ∈ 𝓝 (0 : M), ∃ i, (N i : Set M) ⊆ U)

omit [Nonempty I] [T2Space M] in
include ho in
/-- Each stage associated to an open submodule of a compact module is finite and discrete. -/
theorem submoduleQuotientSystem_finite_discrete (i : I) :
    Finite ((submoduleQuotientSystem N hN).X i) ∧
      DiscreteTopology ((submoduleQuotientSystem N hN).X i) :=
  ⟨AddSubgroup.quotient_finite_of_isOpen (N i).toAddSubgroup (ho i),
    QuotientAddGroup.discreteTopology (N := (N i).toAddSubgroup) (ho i)⟩

include hd ho hb in
/-- A compatible family in a basis of finite quotients has a unique lift. -/
theorem submoduleQuotientLimitMap_bijective :
    Function.Bijective (submoduleQuotientLimitMap N hN) := by
  constructor
  · intro x y h
    by_contra hne
    have hzero : (0 : M) ∈ ({x - y} : Set M)ᶜ := (sub_ne_zero.mpr hne).symm
    obtain ⟨i, hi⟩ := hb _ (isClosed_singleton.isOpen_compl.mem_nhds hzero)
    have he : (N i).mkQ x = (N i).mkQ y :=
      congrArg ((submoduleQuotientSystem N hN).projection i) h
    exact hi ((Submodule.Quotient.eq (N i)).mp he) rfl
  · have hd' (i : I) : DiscreteTopology ((submoduleQuotientSystem N hN).X i) :=
      (submoduleQuotientSystem_finite_discrete N hN ho i).2
    have hc := (isCompact_range (submoduleQuotientLimitMap N hN).continuous).isClosed
    intro x
    have hx := submoduleQuotientLimitMap_dense N hN hd x
    rw [hc.closure_eq] at hx
    exact hx

/-- The isomorphism to the inverse limit of the quotients by any directed basis
of open submodules. -/
def submoduleQuotientLimitEquiv :
    M ≃L[R] (submoduleQuotientSystem N hN).inverseLimit := by
  have hd' (i : I) : DiscreteTopology ((submoduleQuotientSystem N hN).X i) :=
    (submoduleQuotientSystem_finite_discrete N hN ho i).2
  let e := LinearEquiv.ofBijective (submoduleQuotientLimitMap N hN).toLinearMap
    (submoduleQuotientLimitMap_bijective N hN hd ho hb)
  have hc : Continuous e.toEquiv := (submoduleQuotientLimitMap N hN).continuous
  exact ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩

end CompletedGroupAlgebra
