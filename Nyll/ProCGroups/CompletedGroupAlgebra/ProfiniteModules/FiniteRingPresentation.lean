/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenIdealLimit

/-!
# Finite ring presentations and open ideal bases

These characterizations of profinite rings use arbitrary topological rings with
identity. The implication from an ideal basis to total disconnectedness explicitly
uses the Hausdorff hypothesis.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.InverseSystems
open scoped Topology

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R]

/-- A presentation by a surjective directed inverse system of finite discrete rings
and a topological ring isomorphism to the limit. -/
structure FiniteRingPresentation where
  /-- Index set of stages. -/
  index : Type v
  /-- The order of refinement. -/
  [order : Preorder index]
  /-- There is at least one stage. -/
  nonempty : Nonempty index
  /-- Any two stages have a common refinement. -/
  directed : Directed (· ≤ ·) (id : index → index)
  /-- The underlying inverse system of spaces. -/
  system : InverseSystem.{v, w} (I := index)
  /-- The ring at each stage. -/
  [ring : ∀ i, Ring (system.X i)]
  /-- All transition maps are ring homomorphisms. -/
  [compatible : IsRingSystem system]
  /-- Each ring is finite. -/
  finite : ∀ i, Finite (system.X i)
  /-- Each stage has the discrete topology. -/
  discrete : ∀ i, DiscreteTopology (system.X i)
  /-- All transition homomorphisms are onto. -/
  surjective : ∀ {i j : index} (h : i ≤ j), Function.Surjective (system.map h)
  /-- The algebraic isomorphism to the limit. -/
  equiv : R ≃+* system.inverseLimit
  /-- The diagonal map is continuous. -/
  continuous : Continuous equiv
  /-- The inverse map is continuous. -/
  continuous_symm : Continuous equiv.symm

attribute [instance] FiniteRingPresentation.order

/-- Any ring with a finite ring presentation is compact, Hausdorff and totally
disconnected (Ribes–Zalesskii, Proposition 5.1.2(f) to (c)). -/
theorem FiniteRingPresentation.profinite (P : FiniteRingPresentation.{u, v, w} R) :
    CompactSpace R ∧ T2Space R ∧ TotallyDisconnectedSpace R := by
  let _ := P.ring
  have := P.compatible
  have := P.finite
  have := P.discrete
  let e : R ≃ₜ P.system.inverseLimit := ⟨P.equiv.toEquiv, P.continuous, P.continuous_symm⟩
  exact ⟨e.symm.compactSpace, e.symm.t2Space, e.symm.totallyDisconnectedSpace⟩

variable [IsTopologicalRing R]

/-- The canonical finite ring presentation by open two-sided ideals. -/
def openIdealPresentation [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] :
    FiniteRingPresentation.{u, u, u} R where
  index := OpenIdealIndex R
  order := inferInstance
  nonempty := ⟨OrderDual.toDual ⟨⊤, isOpen_univ⟩⟩
  directed := openIdealIndex_directed R
  system := openIdealSystem R
  ring := inferInstance
  compatible := inferInstance
  finite i := (openIdealSystem_finite_discrete R i).1
  discrete i := (openIdealSystem_finite_discrete R i).2
  surjective _ := openIdealSystem_surjective R _
  equiv := openIdealLimitEquiv R
  continuous := continuous_openIdealLimitEquiv R
  continuous_symm := continuous_openIdealLimitEquiv_symm R

/-- Compact Hausdorff totally disconnected rings are precisely the rings given
by finite ring presentations (Ribes–Zalesskii, Proposition 5.1.2(c),(f)). -/
theorem nonempty_finiteRingPresentation_iff :
    Nonempty (FiniteRingPresentation.{u, u, u} R) ↔
      CompactSpace R ∧ T2Space R ∧ TotallyDisconnectedSpace R := by
  constructor
  · rintro ⟨P⟩
    exact P.profinite R
  · rintro ⟨_, _, _⟩
    exact ⟨openIdealPresentation R⟩

/-- An open ideal basis forces total disconnectedness in the Hausdorff case.
It suffices to use left ideals. -/
theorem totallyDisconnectedSpace_of_openIdealBasis [T2Space R]
    (h : HasOpenIdealBasisAtZero R) : TotallyDisconnectedSpace R := by
  apply (totallyDisconnectedSpace_iff R).mpr
  intro s _ hs x hx y hy
  by_contra hne
  have hzero : (0 : R) ∈ ({x - y} : Set R)ᶜ := (sub_ne_zero.mpr hne).symm
  obtain ⟨I, ho, hI⟩ := h _ (isClosed_singleton.isOpen_compl.mem_nhds hzero)
  have : DiscreteTopology (R ⧸ I) :=
    QuotientAddGroup.discreteTopology (N := I.toAddSubgroup) ho
  have he : I.mkQ x = I.mkQ y := (hs.image I.mkQ I.continuous_mkQ.continuousOn).subsingleton
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact hI ((Submodule.Quotient.eq I).mp he) rfl

/-- For compact Hausdorff rings, total disconnectedness is equivalent to having
a basis of open ideals (Ribes–Zalesskii, Proposition 5.1.2(c),(d)). -/
theorem openIdealBasis_iff_totallyDisconnectedSpace [CompactSpace R] [T2Space R] :
    HasOpenIdealBasisAtZero R ↔ TotallyDisconnectedSpace R :=
  ⟨totallyDisconnectedSpace_of_openIdealBasis R, fun _ ↦ profiniteRing_hasOpenIdealBasisAtZero R⟩

end CompletedGroupAlgebra
