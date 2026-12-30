/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.FreeSystem
public import Nyll.ProCGroups.FreeProC.Pointed.InverseLimit

/-!
# The free group on a profinite space given by an inverse system

Apply the pointed inverse-limit theorem to the canonical system of
groups. The comparison also works with a homeomorphic model for the
limit of spaces.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.Space

open FiniteGroupClass Generation InverseSystems ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {I : Type u} [Preorder I] (S : InverseSystem.{u, u} (I := I))
    (x₀ : S.inverseLimit)
    (hl : ∀ {i j : I} (h : i ≤ j), C.Variety ∨ Function.Surjective (S.map h))

variable [Nonempty I] [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    [∀ i, TotallyDisconnectedSpace (S.X i)]
    (hdir : Directed (· ≤ ·) (id : I → I))

include hdir in
/-- The constructed inverse limit of pointed free groups is free on
the pointed limit of spaces. -/
theorem pointedFree_limit :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) S.inverseLimit x₀
      (freeSystem hC S x₀ hl).inverseLimit (S.limMap (generatorMorphism hC S x₀ hl)) :=
  IsEpimorphicallyPointedFreeProCGroupOn.of_inverseLimit
    (generatorMorphism hC S x₀ hl) hdir hC x₀ (fun i ↦ pointedFree hC (S.projection i x₀))

variable {X : Type u} [TopologicalSpace X] {b : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X b F ι)
    (e : X ≃ₜ S.inverseLimit)

/-- **Ribes–Zalesskii, Proposition 3.3.9(a).** A concrete comparison
with the inverse limit of the stagewise free groups. It applies to
arbitrary systems for varieties and surjective systems for formations. -/
def inverseLimitEquiv : F ≃ₜ* (freeSystem hC S (e b) hl).inverseLimit :=
  hι.equiv ((pointedFree_limit hC S (e b) hl hdir).reindex e rfl)

/-- On a generator the comparison applies the projections of spaces,
followed by the corresponding marked generators. -/
@[simp]
theorem projection_inverseLimitEquiv (i : I) (x : X) :
    (freeSystem hC S (e b) hl).projection i (inverseLimitEquiv hC S hl hdir hι e (ι x)) =
      generator hC {S.projection i (e b)} (S.projection i (e x)) := by
  rw [inverseLimitEquiv, IsEpimorphicallyPointedFreeProCGroupOn.equiv_apply]
  rfl

end ProCGroups.FreeProC.Space
