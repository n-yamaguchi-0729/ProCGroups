/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.SpaceBasis
public import Nyll.ProCGroups.FreeProC.Pointed.Transport

/-!
# Homeomorphisms of a generating space act on the free group
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnSpace C ι)

include hι

/-- Two continuous homomorphisms agreeing on the topological
generators of an unpointed free group agree everywhere. -/
theorem hom_ext {H : Type*} [Group H] [TopologicalSpace H] [T2Space H] {f g : F →ₜ* H}
    (he : ∀ x, f (ι x) = g (ι x)) : f = g := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates (freeOnSpace_iff.mp hι).2.2.1
  rintro _ ⟨x, rfl⟩
  exact he x

/-- Change the indexing space by a homeomorphism. -/
theorem reindex {Y : Type u} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    IsEpimorphicallyFreeProCGroupOnSpace C (ι ∘ e) := by
  unfold IsEpimorphicallyFreeProCGroupOnSpace at hι ⊢
  have he : Sum.elim (ι ∘ e) (fun _ : PUnit.{u + 1} ↦ (1 : F)) =
      Sum.elim ι (fun _ ↦ 1) ∘ (e.sumCongr (Homeomorph.refl PUnit)) := by
    funext x
    cases x <;> rfl
  rw [he]
  exact hι.reindex _ rfl

/-- The continuous automorphism induced by a homeomorphism of the
generating space. -/
noncomputable def inducedAut (e : X ≃ₜ X) : F ≃ₜ* F :=
  hι.equiv (hι.reindex e)

/-- The induced automorphism sends generators to the reindexed generators. -/
@[simp]
theorem inducedAut_apply (e : X ≃ₜ X) (x : X) :
    hι.inducedAut e (ι x) = ι (e x) :=
  hι.equiv_apply (hι.reindex e) x

/-- Any continuous automorphism with the given effect on generators
coincides with the induced automorphism. -/
theorem inducedAut_unique (e : X ≃ₜ X) (a : F ≃ₜ* F)
    (he : ∀ x, a (ι x) = ι (e x)) : a = hι.inducedAut e := by
  let f : F →ₜ* F := ⟨a.toMulEquiv.toMonoidHom, a.continuous⟩
  let g : F →ₜ* F := ⟨(hι.inducedAut e).toMulEquiv.toMonoidHom, (hι.inducedAut e).continuous⟩
  have h : f = g := hι.hom_ext fun x ↦ (he x).trans (hι.inducedAut_apply e x).symm
  exact ContinuousMulEquiv.toContinuousMonoidHom_injective h

/-- Inducing automorphisms respects composition. -/
theorem inducedAut_trans (e f : X ≃ₜ X) :
    hι.inducedAut (e.trans f) = (hι.inducedAut e).trans (hι.inducedAut f) := by
  symm
  apply hι.inducedAut_unique
  intro x
  rw [ContinuousMulEquiv.trans_apply, inducedAut_apply, inducedAut_apply]
  rfl

/-- Inducing the identity gives the identity. -/
@[simp]
theorem inducedAut_refl : hι.inducedAut (Homeomorph.refl X) = ContinuousMulEquiv.refl F :=
  (hι.inducedAut_unique _ _ (fun _ ↦ rfl)).symm

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace
