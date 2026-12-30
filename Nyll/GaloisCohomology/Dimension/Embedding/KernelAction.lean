/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.ElementaryKernels
public import Nyll.ProCGroups.GroupTheory.AbelianKernelConjugation

/-!
# The action on the kernel of an embedding problem

Conjugation on an abelian kernel descends to the quotient B. Pull it
back to G along the prescribed map, using the additive form of the
finite kernel as a discrete integral coefficient module.
-/

@[expose] public section

noncomputable section

open TopRep ContRepresentation ProCGroups.FiniteStepSolvableQuotients
open scoped IsMulCommutative

namespace ContinuousCohomology.EmbeddingProblem

universe u v

variable {G E : Type u} {B : Type v} [Group G] [Group E] [Group B]
  [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
  (α : E →ₜ* B) (hα : Function.Surjective α) (φ : G →ₜ* B)
  [IsMulCommutative α.toMonoidHom.ker]

/-- The conjugation action pulled back to the source of the lifting problem. -/
def kernelAction : G →* MulAut α.toMonoidHom.ker :=
  (abelianKernelConjugation α.toMonoidHom hα
    (fun a b ↦ congrArg Subtype.val (mul_comm a b))).comp φ.toMonoidHom

/-- Any lift of the prescribed value computes the action by conjugation. -/
theorem kernelAction_apply (g : G) (e : E) (he : α e = φ g)
    (k : α.toMonoidHom.ker) :
    (kernelAction α hα φ g k).val = e * k.val * e⁻¹ := by
  let hcomm : ∀ a b : α.toMonoidHom.ker, Commute (a : E) (b : E) :=
    fun a b ↦ congrArg Subtype.val (mul_comm a b)
  change (abelianKernelConjugation α.toMonoidHom hα hcomm (φ g) k).val = _
  rw [← he]
  exact (congrArg Subtype.val
    (abelianKernelConjugation_apply α.toMonoidHom hα hcomm e k)).trans
      (MulAut.conjNormal_apply e k)

variable [Finite α.toMonoidHom.ker] [T2Space E]

/-- The finite kernel as an integral topological representation. -/
def kernelRepresentation : ContRepresentation ℤ G (Additive α.toMonoidHom.ker) where
  toMonoidHom :=
    { toFun := fun g ↦
        { toLinearMap := (MonoidHom.toAdditive
            (kernelAction α hα φ g).toMonoidHom).toIntLinearMap
          cont := continuous_of_discreteTopology }
      map_one' := by
        apply ContinuousLinearMap.ext
        intro a
        change Additive.ofMul (kernelAction α hα φ 1 a.toMul) = a
        rw [map_one]
        rfl
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro a
        change Additive.ofMul (kernelAction α hα φ (g * h) a.toMul) =
          Additive.ofMul (kernelAction α hα φ g (kernelAction α hα φ h a.toMul))
        rw [map_mul]
        rfl }

/-- The discrete G-module of coefficients carried by the kernel. -/
abbrev kernelModule : TopRep.{u} ℤ G :=
  TopRep.of (kernelRepresentation α hα φ)

/-- The coordinate map from the additive module back into E. -/
def includeKernel (k : kernelModule α hα φ) : E :=
  (show Additive α.toMonoidHom.ker from k).toMul.val

/-- Evaluation in E is injective. -/
theorem includeKernel_injective : Function.Injective (includeKernel α hα φ) :=
  Subtype.val_injective.comp Additive.toMul.injective

/-- Addition in the coefficient module is multiplication in the kernel. -/
theorem includeKernel_add (a b : kernelModule α hα φ) :
    includeKernel α hα φ (a + b) = includeKernel α hα φ a * includeKernel α hα φ b := rfl

/-- The inclusion intertwines the module action with conjugation by a lift. -/
theorem includeKernel_act (g : G) (e : E) (he : α e = φ g)
    (a : kernelModule α hα φ) :
    includeKernel α hα φ ((kernelModule α hα φ).ρ g a) =
      e * includeKernel α hα φ a * e⁻¹ :=
  kernelAction_apply α hα φ g e he _

end ContinuousCohomology.EmbeddingProblem
