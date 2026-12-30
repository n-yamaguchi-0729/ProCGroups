/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.FiniteProjections

/-!
# Descent along projections of free groups

A continuous homomorphism to any Hausdorff group factors through a
basis projection precisely when it kills the omitted letters. Maps to
discrete groups always descend to a finite alphabet.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

variable {Y : Type u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {κ : Y → G} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y G κ)

universe v

variable (hC : C.Formation) {Q : Type v} [Group Q] [TopologicalSpace Q]

include hC in
/-- Descent along a basis projection is equivalent to vanishing off that basis. -/
theorem existsUnique_factor_project_iff [T2Space Q] (e : Y ↪ X) (f : F →ₜ* Q) :
    (∃! g : G →ₜ* Q, g.comp (hι.project hκ e) = f) ↔
      ∀ x ∉ Set.range e, f (ι x) = 1 := by
  constructor
  · rintro ⟨g, rfl, _⟩ x hx
    rw [ContinuousMonoidHom.comp_toFun, project_apply_notMem _ _ _ hx, map_one]
  intro hf
  let N := Presentations.closedNormalClosure (ι '' (Set.range e)ᶜ)
  have hn : N ≤ f.toMonoidHom.ker := by
    apply Presentations.closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker f)
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  let a := hι.quotientEquiv hκ hC e
  let b : G →ₜ* F ⧸ N := ⟨a.symm.toMulEquiv.toMonoidHom, a.symm.continuous⟩
  let g := (QuotientGroup.liftₜ N f hn).comp b
  have hg (x : F) : g (hι.project hκ e x) = f x := by
    have hb : b (hι.project hκ e x) = QuotientGroup.mk' N x := by
      rw [← hι.quotientEquiv_mk hκ hC e]
      exact a.symm_apply_apply _
    exact (congrArg (QuotientGroup.liftₜ N f hn) hb).trans
      (QuotientGroup.liftₜ_apply_mk N f hn x)
  refine ⟨g, ContinuousMonoidHom.ext hg, ?_⟩
  intro r hr
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hι.project_surjective hκ e y
  exact (DFunLike.congr_fun hr x).trans (hg x).symm

/-- A map to a discrete group descends uniquely to any finite
alphabet containing the support of its values on generators. -/
theorem exists_finite_factor [DiscreteTopology Q] (f : F →ₜ* Q) :
    ∃ s : Finset X, ∀ t : Finset X, s ≤ t →
      ∃! g : freeOnSet hC t →ₜ* Q, g.comp (hι.finiteProjection hC t) = f := by
  classical
  have ho : IsOpen (f.toMonoidHom.ker : Set F) :=
    (isOpen_discrete ({1} : Set Q)).preimage f.continuous
  let hs := hι.convergesToOneAlongOpenSubgroups ⟨f.toMonoidHom.ker, ho⟩
  refine ⟨hs.toFinset, ?_⟩
  intro t hst
  apply (hι.existsUnique_factor_project_iff (freeOnSet_isFree hC t)
    hC (Function.Embedding.subtype (· ∈ t)) f).mpr
  intro x hx
  by_contra hn
  exact hx ⟨⟨x, hst (hs.mem_toFinset.mpr hn)⟩, rfl⟩

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
