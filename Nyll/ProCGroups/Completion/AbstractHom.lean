/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Completion.Abstract

/-! # Extending abstract group homomorphisms into profinite groups -/

@[expose] public section

noncomputable section

universe u v

open LocalClassFieldTheory

namespace ProCGroups

variable {A : Type u} [Group A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (f : A →* G)

/-- Extend a homomorphism of bare groups to the abstract profinite completion.
No topology on the source is chosen. -/
def abstractCompletionHom : AbstractProfiniteCompletion A →ₜ* G :=
  abstractProfiniteCompletionLift A (ProfiniteGrp.of G)
    { toMonoidHom := f.comp (AbstractProfiniteSource.mulEquiv A).toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }

omit [T2Space G] in
/-- This extension has the original values on the canonical dense image. -/
@[simp]
theorem abstractCompletionHom_apply (a : A) :
    abstractCompletionHom f (abstractProfiniteCompletionMapMonoidHom A a) = f a :=
  abstractProfiniteCompletionLift_class A (ProfiniteGrp.of G)
    { toMonoidHom := f.comp (AbstractProfiniteSource.mulEquiv A).toMonoidHom
      continuous_toFun := continuous_of_discreteTopology } ⟨a⟩

/-- Every point in the closure of the image lifts to the profinite completion. -/
theorem range_abstractCompletionHom :
    Set.range (abstractCompletionHom f) = closure (Set.range f) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hd : DenseRange (abstractProfiniteCompletionMapMonoidHom A) :=
      ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of A)
    have h := image_closure_subset_closure_image (abstractCompletionHom f).continuous
      (s := Set.range (abstractProfiniteCompletionMapMonoidHom A)) ⟨x, hd x, rfl⟩
    apply closure_mono _ h
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (abstractCompletionHom_apply f a).symm⟩
  · apply closure_minimal _ (abstractCompletionHom f).continuous.isClosedMap.isClosed_range
    rintro _ ⟨a, rfl⟩
    exact ⟨_, abstractCompletionHom_apply f a⟩

/-- Dense image before completion gives a surjection after completion. -/
theorem abstractCompletionHom_surjective (h : DenseRange f) :
    Function.Surjective (abstractCompletionHom f) :=
  Set.range_eq_univ.mp ((range_abstractCompletionHom f).trans h.closure_eq)

end ProCGroups
