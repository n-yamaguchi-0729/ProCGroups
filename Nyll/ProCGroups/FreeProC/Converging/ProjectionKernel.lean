/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.Projection
public import Nyll.ProCGroups.Presentations.Profinite
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Kernel of the projection to a subfamily of a converging basis

The omitted letters normally generate the kernel. This follows by
applying the universal property to the quotient by their closed
normal closure, without needing a homomorphic section.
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

open Presentations

variable (hC : C.Formation) (e : Y ↪ X)

include hC in
/-- **Ribes–Zalesskii, Lemma 3.3.11, kernel formula.** The kernel
is the smallest closed normal subgroup containing the omitted letters. -/
theorem ker_project :
    (hι.project hκ e).toMonoidHom.ker = closedNormalClosure (ι '' (Set.range e)ᶜ) := by
  let N := closedNormalClosure (ι '' (Set.range e)ᶜ)
  have hc : IsClosed (N : Set F) := closedNormalClosure_isClosed _
  have := totallyDisconnectedSpace_quotient_closedNormal N hc
  let q := ContinuousMonoidHom.quotientMk N
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hq := HasOpenNormalBasisInClass.of_surjective hC hι.hasOpenNormalBasisInClass q hs
  have ho {x : X} (hx : x ∉ Set.range e) : q (ι x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_closedNormalClosure _ ⟨x, hx, rfl⟩)
  let φ := fun y ↦ q (ι (e y))
  have hφ : FamilyConvergesToOneAlongOpenSubgroups φ :=
    (hι.convergesToOneAlongOpenSubgroups.comp q).comp_embedding e
  have hg : TopologicallyGenerates (Set.range φ) := by
    apply topologicallyGenerates_insert_one_iff.mp
    apply topologicallyGenerates_mono
      (topologicallyGenerates_image_of_continuousMonoidHom_surjective q hs hι.generates_range)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      exact Or.inr ⟨y, rfl⟩
    · exact Or.inl (ho hx)
  let f := hκ.liftHom hq φ hφ hg
  have he : f.comp (hι.project hκ e) = q := by
    apply hι.hom_ext
    intro x
    rw [ContinuousMonoidHom.comp_toFun]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [project_apply_image]
      exact hκ.liftHom_apply hq φ hφ hg y
    · rw [project_apply_notMem _ _ _ hx, map_one, ho hx]
  apply le_antisymm
  · intro a ha
    apply (QuotientGroup.eq_one_iff a).mp
    change q a = 1
    rw [← he]
    exact (congrArg f (MonoidHom.mem_ker.mp ha)).trans (map_one f)
  · apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker _)
    rintro _ ⟨x, hx, rfl⟩
    exact hι.project_apply_notMem hκ e hx

/-- Quotienting by the closed normal closure of all omitted letters
recovers the free group on the remaining letters. -/
noncomputable def quotientEquiv :
    (F ⧸ closedNormalClosure (ι '' (Set.range e)ᶜ)) ≃ₜ* G :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective (hι.project hκ e)
    (hι.project_surjective hκ e) (hι.ker_project hκ hC e)

/-- The quotient equivalence is the projection on representatives. -/
@[simp]
theorem quotientEquiv_mk (x : F) :
    hι.quotientEquiv hκ hC e (QuotientGroup.mk' _ x) = hι.project hκ e x :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk _ _ _ x

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
