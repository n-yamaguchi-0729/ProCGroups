/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Nyll.ProCGroups.Completion.FiniteEpimorphisms
public import Nyll.ProCGroups.Completion.SameFiniteQuotients
public import Nyll.ProCGroups.Topologies.FiniteQuotientLift

/-!
# Recognition of small profinite groups

A compactness argument applied to finite sets of epimorphisms yields an
epimorphism onto the prescribed profinite target. Applying this in both
directions and using Hopficity gives a continuous isomorphism.
-/

@[expose] public section

namespace ProCGroups.Completion

open CategoryTheory FiniteGeneration

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Postcomposition with a transition map of finite quotients takes
epimorphisms to epimorphisms. -/
private theorem diagram_surjective (P : ProfiniteGrp.{u}) {N M : OpenNormalSubgroup P}
    (h : N ⟶ M) : Function.Surjective (P.diagram.map h).hom :=
  QuotientGroup.map_surjective_of_surjective _ _ (.id _) (QuotientGroup.mk'_surjective _)
    (leOfHom h)

/-- The inverse system of epimorphisms onto the finite quotients of a target. -/
private def epiSystem (G : Type u) [Group G] [TopologicalSpace G] (P : ProfiniteGrp.{u}) :
    OpenNormalSubgroup P ⥤ Type u where
  obj N := {f : G →ₜ* (P.diagram.obj N : Type u) // Function.Surjective f}
  map h := TypeCat.ofHom fun f ↦
    ⟨(P.diagram.map h).hom.comp f.val, (diagram_surjective P h).comp f.property⟩
  map_id N := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    change (P.diagram.map (𝟙 N)).hom (f.val x) = f.val x
    rw [P.diagram.map_id]
    rfl
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    change (P.diagram.map (h ≫ k)).hom (f.val x) =
      (P.diagram.map k).hom ((P.diagram.map h).hom (f.val x))
    rw [P.diagram.map_comp]
    rfl

variable [IsTopologicalGroup G] [CompactSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]

/-- A small compact group maps continuously onto a profinite group if
it maps continuously onto all its finite quotients. -/
theorem exists_surjective_of_small (hs : HasFiniteOpenNormalSubgroupsOfIndex G)
    (hq : ∀ N : OpenNormalSubgroup H, ∃ f : G →ₜ* H ⧸ N.toSubgroup, Function.Surjective f) :
    ∃ f : G →ₜ* H, Function.Surjective f := by
  let P := ProfiniteGrp.of H
  let E := epiSystem G P
  have : ∀ N : OpenNormalSubgroup P, Finite (E.obj N) := by
    intro N
    have : Finite (P.diagram.obj N) := inferInstanceAs (Finite (P ⧸ N.toSubgroup))
    have : DiscreteTopology (P.diagram.obj N) := ⟨rfl⟩
    exact finite_epimorphisms (Q := P.diagram.obj N) hs
  have : ∀ N : OpenNormalSubgroup P, Nonempty (E.obj N) := by
    intro N
    obtain ⟨f, hf⟩ := hq N
    have : DiscreteTopology (P.diagram.obj N) := ⟨rfl⟩
    have hc := MonoidHom.continuous_of_isOpen_ker_to_discrete (Q := P.diagram.obj N)
      f.toMonoidHom ((isOpen_discrete {1}).preimage f.continuous)
    exact ⟨⟨⟨f.toMonoidHom, hc⟩, hf⟩⟩
  obtain ⟨e, he⟩ := nonempty_sections_of_finite_cofiltered_system E
  let g (N : OpenNormalSubgroup P) : G →ₜ* (P.diagram.obj N : Type u) := (e N).val
  have hcomp {N M : OpenNormalSubgroup P} (h : N ≤ M) (x : G) :
      (P.diagram.map h.hom).hom (g N x) = g M x := by
    exact DFunLike.congr_fun (congrArg Subtype.val (he h.hom)) x
  let f := liftFiniteQuotients P g hcomp
  have hd : DenseRange f := liftFiniteQuotients_denseRange P g hcomp fun N ↦ (e N).property
  exact ⟨f, Set.range_eq_univ.mp
    ((isCompact_range f.continuous).isClosed.closure_eq.symm.trans hd.closure_range)⟩

variable [TotallyDisconnectedSpace G]

/-- Small profinite groups with the same continuous finite quotients
are isomorphic as topological groups. -/
theorem equiv_of_small_of_sameFiniteQuotients
    (hg : HasFiniteOpenNormalSubgroupsOfIndex G) (hh : HasFiniteOpenNormalSubgroupsOfIndex H)
    (hq : HasSameContinuousFiniteDiscreteQuotients G H) : Nonempty (G ≃ₜ* H) := by
  obtain ⟨f, hf⟩ := exists_surjective_of_small (H := H) hg fun N ↦
    (hq _).mpr ⟨ProC.OpenNormalSubgroup.quotientProj N,
      ProC.OpenNormalSubgroup.quotientProj_surjective N⟩
  obtain ⟨g, hgs⟩ := exists_surjective_of_small (H := G) hh fun N ↦
    (hq _).mp ⟨ProC.OpenNormalSubgroup.quotientProj N,
      ProC.OpenNormalSubgroup.quotientProj_surjective N⟩
  have hinj := continuousHopfian_of_finiteOpenNormalSubgroupsOfIndex
    openNormalSeparatesPoints_of_profinite hg
    (fun _ h ↦ preimagePreservesOpenNormalSubgroupsOfIndex_of_surjective h)
    (g.comp f) (hgs.comp hf)
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
    ⟨fun _ _ h ↦ hinj (congrArg g h), hf⟩⟩

end ProCGroups.Completion
