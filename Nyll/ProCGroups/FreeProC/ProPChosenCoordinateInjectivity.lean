/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.FoxAugmentation
public import Nyll.ProCGroups.FreeProC.ProPChosenGenerators

/-!
# Faithfulness of the actual chosen abelian coordinates

The existing abelianization isomorphism agrees with the original coordinate map on the
original topological generators. Thus the original coordinate map, and its reindexing by the
actual Fox basis, are injective.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.ProC

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))

/-- The actual abelian coordinate map is faithful, not merely an abstract isomorphic model. -/
theorem freeProPAbelianCoordinates_injective [Finite sourceData.basis] :
    Function.Injective (freeProPAbelianCoordinates p sourceData) := by
  obtain ⟨e, he⟩ := exists_freeProPAbelianizationPadicEquiv p sourceData
  let f := freeProPAbelianCoordinates p sourceData
  let eHom := ContinuousMonoidHom.ofClass e
  let mk := Abelian.TopologicalAbelianization.mkₜ sourceData.carrier
  have hf : f = eHom := by
    apply Abelian.TopologicalAbelianization.hom_ext
    have hcomp : f.comp mk = eHom.comp mk := by
      apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates
        sourceData.isEpimorphicallyFree.generates_range
      rintro _ ⟨i, rfl⟩
      exact (freeProPAbelianCoordinates_basis p sourceData i).trans (he i).symm
    intro g
    exact DFunLike.congr_fun hcomp g
  intro a b hab
  apply e.injective
  change eHom a = eHom b
  rw [← hf]
  exact hab

end ProCGroups.FreeProC

namespace CrowellExactSequence

open ProCGroups ProCGroups.ProC ProCGroups.FreeProC

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

/-- Reindexing by the chosen Fox basis preserves faithfulness of the actual abelian coordinates. -/
theorem freeProPChosenAbelianCoordinates_injective :
    Function.Injective (freeProPChosenAbelianCoordinates p sourceData hbasis) := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  intro a b hab
  apply freeProPAbelianCoordinates_injective p sourceData
  funext j
  obtain ⟨i, rfl⟩ := (freeProPChosenFoxIndexEquiv p sourceData hbasis).surjective j
  apply ULift.ext
  exact congrArg (fun v : ULift.{u} (Fin r) → Multiplicative ℤ_[p] => v i) hab

end CrowellExactSequence
