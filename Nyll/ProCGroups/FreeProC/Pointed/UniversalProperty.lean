/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Construction

/-!
# Universal property of the free group on a generating space

For arbitrary formations, the natural lifting condition is that the
map on the discrete free group be continuous for its full pro-C
topology. Dense image suffices. For varieties all maps qualify.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Space

open Completion FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {X : Type u} [TopologicalSpace X] (S : Set X)

/-- The letters topologically generate the quotient. -/
theorem generates_generator : TopologicallyGenerates (Set.range (generator hC S)) := by
  let q := projection hC S
  have hq : Function.Surjective q :=
    QuotientGroup.mk'_surjective (evaluationMap hC S).toMonoidHom.ker
  have he : FreeGroup.lift (generator hC S) =
      q.toMonoidHom.comp (canonicalHom hC (FreeGroup X)) :=
    FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
  rw [topologicallyGenerates_iff_dense, ← FreeGroup.range_lift_eq_closure, he]
  exact hq.denseRange.comp (denseRange_canonicalHom hC (FreeGroup X)) q.continuous

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass C G) (φ : X → G) (hφ : Continuous φ)
    (hs : ∀ x ∈ S, φ x = 1)

include hG hφ hs

/-- A continuous map on the generating space extends if the
corresponding map on the abstract free group is pro-\(C\) continuous. -/
theorem existsUnique_lift_of_continuous
    (hc : @Continuous (FreeGroup X) G (proCTopology hC (FreeGroup X)) _ (FreeGroup.lift φ)) :
    ∃! f : groupOn hC S →* G, Continuous f ∧ ∀ x, f (generator hC S x) = φ x := by
  let F := extend hC hG (FreeGroup.lift φ) hc
  have he : (fun x : X ↦ F (canonicalHom hC (FreeGroup X) (FreeGroup.of x))) = φ :=
    funext fun x ↦ (extend_apply hC hG _ hc (FreeGroup.of x)).trans FreeGroup.lift_apply_of
  let t : Evaluation hC S := ⟨ProfiniteGrp.of G, F, he.symm ▸ hφ,
    fun x hx ↦ (congrFun he x).trans (hs x hx)⟩
  let f := descend hC S t
  have hf (x : X) : f (generator hC S x) = φ x := congrFun he x
  refine ⟨f.toMonoidHom, ⟨f.continuous, hf⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  have eq : (⟨g, hg⟩ : groupOn hC S →ₜ* G) = f := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates (generates_generator hC S)
    rintro _ ⟨x, rfl⟩
    exact (hg' x).trans (hf x).symm
  exact congrArg ContinuousMonoidHom.toMonoidHom eq

/-- The universal property for generating maps, valid for all
formations of finite groups. -/
theorem existsUnique_lift_of_generating (hg : TopologicallyGenerates (Set.range φ)) :
    ∃! f : groupOn hC S →* G, Continuous f ∧ ∀ x, f (generator hC S x) = φ x := by
  rw [topologicallyGenerates_iff_dense, ← FreeGroup.range_lift_eq_closure] at hg
  exact existsUnique_lift_of_continuous hC S hG φ hφ hs
    (continuous_to_proC_of_denseRange hC hG hg)

omit hG hφ hs

/-- **Ribes–Zalesskii, Proposition 3.3.2.** The construction on a
pointed space satisfies the pointed universal property for a formation.
The source need not be profinite. -/
theorem pointedFree (x₀ : X) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ (groupOn hC {x₀})
      (generator hC {x₀}) := by
  refine ⟨(groupOn hC {x₀}).property, continuous_generator hC _, generator_eq_one hC _ rfl,
    generates_generator hC _, ?_⟩
  intro G _ _ _ _ _ _ hg ψ hψ hb hgen
  exact existsUnique_lift_of_generating hC _ hg ψ hψ (by rintro _ rfl; exact hb) hgen

/-- For subgroup-closed formations the free group on an unpointed
space has the unrestricted universal property. -/
theorem free (hS : C.SubgroupClosed) (X : Type u) [TopologicalSpace X] :
    IsFreeProCGroup (C := C) (generator hC (∅ : Set X)) := by
  refine ⟨(groupOn hC ∅).property, continuous_generator hC _, generates_generator hC _, ?_⟩
  intro G _ _ _ _ _ _ hg ψ hψ
  exact existsUnique_lift_of_continuous hC _ hg ψ hψ (fun _ hx ↦ False.elim hx)
    (continuous_to_proC_of_subgroupClosed hC hg hS _)

end ProCGroups.FreeProC.Space
