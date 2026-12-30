/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.HomeomorphismAction

/-!
# Relations between translates of a character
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

/-- Disjoint motions of the generating space impose a multiplicative
relation on every continuous abelian character. It suffices to check
the relation on the original topological generators. -/
theorem relation_of_disjoint {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalGroup A] (χ : F →ₜ* A) (e d : X ≃ₜ X)
    (h : ∀ z, d z = z ∨ (e z = z ∧ e (d z) = d z)) (a : F) :
    χ (hι.inducedAut e a) * χ (hι.inducedAut d a) =
      χ a * χ (hι.inducedAut (d.trans e) a) := by
  let ψ (g : X ≃ₜ X) := χ.comp (hι.inducedAut g).toContinuousMonoidHom
  have hr : ψ e * ψ d = χ * ψ (d.trans e) := by
    apply hι.hom_ext
    intro x
    change χ (hι.inducedAut e (ι x)) * χ (hι.inducedAut d (ι x)) =
      χ (ι x) * χ (hι.inducedAut (d.trans e) (ι x))
    rw [inducedAut_apply, inducedAut_apply, inducedAut_apply, Homeomorph.trans_apply]
    rcases h x with hd | ⟨he, hed⟩
    · rw [hd, mul_comm]
    · rw [he, hed]
  exact DFunLike.congr_fun hr a

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace
