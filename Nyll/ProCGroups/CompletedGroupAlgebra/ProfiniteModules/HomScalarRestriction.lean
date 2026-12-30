/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomComposition

/-!
# Restricting scalars along a surjective ring homomorphism

Two modules over a quotient ring have the same continuous homomorphisms
over the original ring and the quotient ring. The identification preserves
the compact-open topology.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {R T M N : Type*} [Ring R] [Ring T] [AddCommGroup M] [AddCommGroup N]
  [TopologicalSpace M] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [Module T M] [Module T N] [Module R M] [Module R N]
  (π : R →+* T) (hm : ∀ r : R, ∀ x : M, r • x = π r • x)
  (hn : ∀ r : R, ∀ y : N, r • y = π r • y)

/-- Restriction of scalars on a compact-open Hom group. -/
def restrictScalars : CompactOpenHom T M N →ₜ+ CompactOpenHom R M N where
  toFun f := ofMap {
    toFun := f
    map_add' := map_add f
    map_smul' := by
      intro r x
      change f (r • x) = r • f x
      rw [hm, map_smul, hn]
    cont := f.continuous }
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  continuous_toFun := isEmbedding_toContinuousMap.continuous_iff.mpr
    isEmbedding_toContinuousMap.continuous

variable (hπ : Function.Surjective π)

/-- A linear homomorphism between the restricted modules is linear over the
quotient ring when the coefficient map is surjective. -/
def descendScalars : CompactOpenHom R M N →ₜ+ CompactOpenHom T M N where
  toFun f := ofMap {
    toFun := f
    map_add' := map_add f
    map_smul' := by
      intro t x
      obtain ⟨r, rfl⟩ := hπ t
      change f (π r • x) = π r • f x
      rw [← hm, map_smul, ← hn]
    cont := f.continuous }
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  continuous_toFun := isEmbedding_toContinuousMap.continuous_iff.mpr
    isEmbedding_toContinuousMap.continuous

/-- Surjective restriction of scalars is a homeomorphism of Hom groups. -/
def restrictScalarsEquiv : CompactOpenHom T M N ≃ₜ+ CompactOpenHom R M N where
  toFun := restrictScalars π hm hn
  invFun := descendScalars π hm hn hπ
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl
  map_add' := map_add (restrictScalars π hm hn)
  continuous_toFun := (restrictScalars π hm hn).continuous
  continuous_invFun := (descendScalars π hm hn hπ).continuous

/-- Restriction of scalars does not change function values. -/
theorem restrictScalarsEquiv_apply (f : CompactOpenHom T M N) (x : M) :
    restrictScalarsEquiv π hm hn hπ f x = f x := rfl

end CompactOpenHom

end CompletedGroupAlgebra
