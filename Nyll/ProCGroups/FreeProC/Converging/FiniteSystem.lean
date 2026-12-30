/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.Projection
public import Nyll.ProCGroups.FreeProC.Pointed.OnePoint
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity

/-!
# The inverse system of free groups on finite subsets of a basis

For any formation, the transition homomorphisms are continuous
epimorphisms which kill exactly the omitted generators when the
free groups separate their letters.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open FiniteGroupClass InverseSystems

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {X : Type u}

/-- The inclusion of one finite alphabet in a larger one. -/
def alphabetInclusion {s t : Finset X} (h : s ≤ t) : s ↪ t :=
  ⟨fun x ↦ ⟨x.val, h x.property⟩,
    fun _ _ he ↦ Subtype.ext (congrArg (fun a : t ↦ a.val) he)⟩

/-- The finite-rank transition that retains the letters in the smaller alphabet. -/
def finiteTransition {s t : Finset X} (h : s ≤ t) :
    freeOnSet hC t →ₜ* freeOnSet hC s :=
  (freeOnSet_isFree hC t).project (freeOnSet_isFree hC s) (alphabetInclusion h)

/-- The transition between finite alphabets is a continuous epimorphism. -/
theorem finiteTransition_surjective {s t : Finset X} (h : s ≤ t) :
    Function.Surjective (finiteTransition hC h) :=
  (freeOnSet_isFree hC t).project_surjective _ _

/-- The inverse system of free pro-`C` groups on finite subsets of `X`. -/
abbrev finiteBasisSystem (X : Type u) : InverseSystem (I := Finset X) where
  X s := freeOnSet hC s
  topologicalSpace _ := inferInstance
  map h := finiteTransition hC h
  continuous_map h := (finiteTransition hC h).continuous
  map_id s := funext (DFunLike.congr_fun (freeOnSet_isFree hC s).project_refl)
  map_comp {s t v} hst htv := funext (DFunLike.congr_fun
    ((freeOnSet_isFree hC v).project_comp (freeOnSet_isFree hC t)
      (freeOnSet_isFree hC s) (alphabetInclusion htv) (alphabetInclusion hst)))

instance (X : Type u) : IsGroupSystem (finiteBasisSystem hC X) where
  map_one h := map_one (finiteTransition hC h)
  map_mul h := map_mul (finiteTransition hC h)
  map_inv h := map_inv (finiteTransition hC h)

end ProCGroups.FreeProC
