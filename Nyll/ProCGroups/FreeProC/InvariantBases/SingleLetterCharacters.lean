/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Characters supported at a single letter
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

include hι

/-- For any procyclic target, a single chosen letter can be sent
to a generator and all other letters to one. -/
theorem exists_single_letter_character (ha : HasOpenNormalBasisInClass C A)
    {a : A} (hg : TopologicallyGenerates {a}) (x : X) :
    ∃ χ : F →ₜ* A, χ (ι x) = a ∧ ∀ y, y ≠ x → χ (ι y) = 1 := by
  classical
  let f : X → A := fun y ↦ if y = x then a else 1
  have he : f x = a := ite_eq_left rfl
  have hx {y} (hy : y ≠ x) : f y = 1 := ite_eq_right hy
  have hf : FamilyConvergesToOneAlongOpenSubgroups f := by
    intro U
    apply (Set.finite_singleton x).subset
    intro y hy
    by_contra h
    exact hy ((hx h).symm ▸ U.one_mem)
  have ht : TopologicallyGenerates (Set.range f) :=
    topologicallyGenerates_mono hg (Set.singleton_subset_iff.mpr ⟨x, he⟩)
  obtain ⟨χ, ⟨hc, hd⟩, _⟩ := hι.existsUnique_lift ha f hf ht
  exact ⟨⟨χ, hc⟩, (hd x).trans he, fun y hy ↦ (hd y).trans (hx hy)⟩

omit [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] in
/-- A basis-preserving automorphism fixing a distinguished letter
fixes every character supported there. -/
theorem single_letter_character_fixed {χ : F →ₜ* A} {x : X}
    (hχ : ∀ y, y ≠ x → χ (ι y) = 1) (g : F ≃ₜ* F)
    (hg : Set.MapsTo g (Set.range ι) (Set.range ι)) (hx : g (ι x) = ι x) :
    χ.comp g.toContinuousMonoidHom = χ := by
  apply hι.hom_ext
  intro y
  change χ (g (ι y)) = χ (ι y)
  by_cases he : ι y = ι x
  · rw [he, hx]
  obtain ⟨z, hz⟩ := hg (Set.mem_range_self y)
  have hzx : z ≠ x := fun h ↦ he (g.injective (hz.symm.trans ((congrArg ι h).trans hx.symm)))
  rw [← hz, hχ z hzx, hχ y (fun h ↦ he (congrArg ι h))]

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
