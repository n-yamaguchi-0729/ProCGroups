/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Shrink
public import Nyll.ProCGroups.FreeProC.FinitelyGenerated
public import Nyll.ProCGroups.FreeProC.Universe
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Comparing finite-rank free pro-p groups in independent universes -/

public section

open ProCGroups.ProC

namespace ProCGroups.FreeProC

universe u v

private theorem proPBasisAcrossUniverses
    (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) :
    HasOpenNormalBasisInClassAcrossUniverses
      (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}) G := by
  intro W hW hOne
  obtain ⟨U, hU, hfin, hp⟩ := hG W hW hOne
  let Q := G ⧸ (U : Subgroup G)
  let : Finite Q := hfin
  let : Fintype Q := Fintype.ofFinite Q
  let : Small.{u} Q := Small.mk' ((Fintype.equivFin Q).trans Equiv.ulift.symm)
  let : Finite (Shrink.{u} Q) := Finite.of_equiv Q (equivShrink Q)
  let e : Shrink.{u} Q ≃* Q := Shrink.mulEquiv
  exact ⟨U, hU, FiniteGrp.of (Shrink.{u} Q), ⟨inferInstance, hp.of_equiv e.symm⟩, ⟨e⟩⟩

private theorem pGroup_variety (p : ℕ) [Fact p.Prime] :
    FiniteGroupClass.Variety (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}) :=
  { subgroupClosed := FiniteGroupClass.pGroup_subgroupClosed p
    quotientClosed := (FiniteGroupClass.pGroup_formation p).quotientClosed
    finiteProductClosed := (FiniteGroupClass.pGroup_formation p).finiteProductClosed }

/-- Free pro-p groups with isomorphic finite bases remain topologically
isomorphic when their carriers lie in different universes. -/
theorem exists_freeProPEquiv_of_finite_basisEquiv_acrossUniverses
    {p : ℕ} [Fact p.Prime] {I : Type u} {J : Type v} [Finite I] [Finite J]
    {P : Type u} {Q : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    {i : I → P} {j : J → Q}
    (hi : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P i)
    (hj : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) J Q j)
    (e : I ≃ J) :
    ∃ E : P ≃ₜ* Q, ∀ a : I, E (i a) = j (e a) := by
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  let C := (FiniteGroupClass.pGroup p : FiniteGroupClass.{u})
  let D := (FiniteGroupClass.pGroup p : FiniteGroupClass.{v})
  have : Fact (FiniteGroupClass.Variety C) := ⟨pGroup_variety p⟩
  have : Fact (FiniteGroupClass.Variety D) := ⟨pGroup_variety p⟩
  have : Fact (FiniteGroupClass.IsomClosed C) := ⟨(FiniteGroupClass.pGroup_formation p).isomClosed⟩
  have : Fact (FiniteGroupClass.IsomClosed D) := ⟨(FiniteGroupClass.pGroup_formation p).isomClosed⟩
  let hi' := hi.isFreeProCGroup_of_finite C
  let hj' := hj.isFreeProCGroup_of_finite D
  have hQ : HasOpenNormalBasisInClassAcrossUniverses C Q :=
    proPBasisAcrossUniverses p (G := Q) hj.hasOpenNormalBasisInClass
  have hP : HasOpenNormalBasisInClassAcrossUniverses D P :=
    proPBasisAcrossUniverses p (G := P) hi.hasOpenNormalBasisInClass
  obtain ⟨f, hf, -⟩ := hi'.hasFreeLiftTo hQ (j ∘ e) continuous_of_discreteTopology
  obtain ⟨g, hg, -⟩ := hj'.hasFreeLiftTo hP (i ∘ e.symm) continuous_of_discreteTopology
  let f' : P →ₜ* Q := ⟨f, hf.1⟩
  let g' : Q →ₜ* P := ⟨g, hg.1⟩
  have hgf : g'.comp f' = ContinuousMonoidHom.id P := by
    apply hi'.continuousHom_ext
    intro a
    change g (f (i a)) = i a
    exact (congrArg g (hf.2 a)).trans ((hg.2 (e a)).trans
      (congrArg i (e.symm_apply_apply a)))
  have hfg : f'.comp g' = ContinuousMonoidHom.id Q := by
    apply hj'.continuousHom_ext
    intro a
    change f (g (j a)) = j a
    exact (congrArg f (hg.2 a)).trans ((hf.2 (e.symm a)).trans
      (congrArg j (e.apply_symm_apply a)))
  exact ⟨ContinuousMulEquiv.ofHomInv f' g'
    (fun a => DFunLike.congr_fun hgf a) (fun a => DFunLike.congr_fun hfg a), hf.2⟩

end ProCGroups.FreeProC
