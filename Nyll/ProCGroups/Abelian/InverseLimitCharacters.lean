/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.OpenCharacterKernel
public import Nyll.ProCGroups.InverseSystems.FiniteStageFactorization
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Characters on an inverse limit of profinite groups

Dualizing an inverse system of groups gives a direct system of character groups.
For a surjective system of profinite groups its direct limit is the full character
group of the inverse limit, by finite-stage factorization (Ribes–Zalesskii, Lemma 2.9.3(a)).
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open ProCGroups.InverseSystems

variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, Group (S.X i)] [IsGroupSystem S]

/-- A transition homomorphism viewed as a continuous homomorphism. -/
def stageTransition (i j : I) (h : i ≤ j) : S.X j →ₜ* S.X i where
  toFun := S.map h
  map_one' := IsGroupSystem.map_one h
  map_mul' := IsGroupSystem.map_mul h
  continuous_toFun := S.continuous_map h

/-- Pullback of a character to a later stage. -/
def transitionDual (i j : I) (h : i ≤ j) :
    PontryaginDual (S.X i) →* PontryaginDual (S.X j) :=
  (PontryaginDual.map (stageTransition S i j h)).toMonoidHom

instance : DirectedSystem (fun i ↦ PontryaginDual (S.X i)) (transitionDual S · · ·) where
  map_self {i} χ := PontryaginDual.ext fun x ↦ congrArg χ (S.map_id_apply i x)
  map_map {_ _ _} hij hjk χ := PontryaginDual.ext fun x ↦ congrArg χ (S.map_comp_apply hij hjk x)

/-- Pullback of a stage character to the whole inverse limit. -/
def projectionDual (i : I) : PontryaginDual (S.X i) →* PontryaginDual S.inverseLimit :=
  (PontryaginDual.map (⟨projectionHom S i, S.continuous_projection i⟩ :
    S.inverseLimit →ₜ* S.X i)).toMonoidHom

/-- Pulling a character to a later stage does not change its value on a compatible tuple. -/
theorem projectionDual_transition (i j : I) (h : i ≤ j) (χ : PontryaginDual (S.X i)) :
    projectionDual S i χ = projectionDual S j (transitionDual S i j h χ) :=
  PontryaginDual.ext fun x ↦ congrArg χ (S.projection_compatible x i j h).symm

variable [IsDirectedOrder I] [Nonempty I]

/-- Canonical character of an inverse limit induced by a direct-limit class. -/
def characterLimitMap :
    DirectLimit (fun i ↦ PontryaginDual (S.X i)) (transitionDual S) →*
      PontryaginDual S.inverseLimit where
  toFun := DirectLimit.lift (transitionDual S) (fun i ↦ projectionDual S i)
    (projectionDual_transition S)
  map_one' := DirectLimit.lift_one (fun i ↦ projectionDual S i) (projectionDual_transition S)
  map_mul' := DirectLimit.lift_mul (fun i ↦ projectionDual S i) (projectionDual_transition S)

variable [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]

/-- Surjectivity of transitions makes distinct direct-limit characters distinguishable. -/
theorem characterLimitMap_injective
    (h : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij)) :
    Function.Injective (characterLimitMap S) := by
  refine DirectLimit.lift_injective (transitionDual S) (fun i ↦ projectionDual S i)
    (projectionDual_transition S) ?_
  intro i χ ψ he
  refine PontryaginDual.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := S.surjective_π (fun i j ↦ exists_ge_ge i j) h i y
  exact congrArg (fun ξ : PontryaginDual S.inverseLimit ↦ ξ x) he

variable [∀ i, IsTopologicalGroup (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]

/-- A continuous character of an inverse limit of profinite groups factors at one stage. -/
theorem exists_stage_character (χ : PontryaginDual S.inverseLimit) :
    ∃ (i : I) (ψ : PontryaginDual (S.X i)), projectionDual S i ψ = χ := by
  have := finite_character_range χ
  obtain ⟨i, β, hβ, e⟩ := S.factors_through_projection_finite_group_hom
    (fun i j ↦ exists_ge_ge i j) χ.toMonoidHom.rangeRestrict (χ.continuous.subtype_mk _)
  exact ⟨i, ⟨χ.toMonoidHom.range.subtype.comp β, continuous_subtypeVal.comp hβ⟩,
    PontryaginDual.ext fun x ↦ congrArg Subtype.val (congrFun e x).symm⟩

/-- The character group of the inverse limit is the direct limit of the character groups.
This is Ribes–Zalesskii, Lemma 2.9.3(a). -/
def inverseLimitCharacterEquiv
    (h : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij)) :
    DirectLimit (fun i ↦ PontryaginDual (S.X i)) (transitionDual S) ≃*
      PontryaginDual S.inverseLimit :=
  MulEquiv.ofBijective (characterLimitMap S) ⟨characterLimitMap_injective S h, by
    intro χ
    obtain ⟨i, ψ, e⟩ := exists_stage_character S χ
    exact ⟨⟦⟨i, ψ⟩⟧, e⟩⟩

/-- Evaluation of the isomorphism on a representative. -/
theorem inverseLimitCharacterEquiv_apply
    (h : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij)) (i : I)
    (χ : PontryaginDual (S.X i)) (x : S.inverseLimit) :
    inverseLimitCharacterEquiv S h ⟦⟨i, χ⟩⟧ x = χ (S.projection i x) := rfl

end ProCGroups.Duality
