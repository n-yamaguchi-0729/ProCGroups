/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.InverseLimitCharacters
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Characters on a discrete direct limit

The restrictions to the stages give a homeomorphism from the dual of the discrete
direct limit onto the inverse limit of the duals. The argument for Ribes–Zalesskii,
Lemma 2.9.3(b) also works with arbitrary transition maps and discrete groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open ProCGroups.InverseSystems

variable {I : Type*} [Preorder I] {A : I → Type*} [∀ i, Group (A i)]
  [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
  (f : ∀ i j : I, i ≤ j → A i →* A j)

/-- Precomposition with a discrete transition homomorphism. -/
def transitionRestriction {i j : I} (h : i ≤ j) :
    PontryaginDual (A j) →ₜ* PontryaginDual (A i) :=
  PontryaginDual.map (⟨f i j h, continuous_of_discreteTopology⟩ : A i →ₜ* A j)

variable [DirectedSystem A (f · · ·)]

/-- The inverse system of character groups obtained by dualizing a discrete system. -/
abbrev characterInverseSystem : InverseSystem (I := I) where
  X i := PontryaginDual (A i)
  topologicalSpace _ := inferInstance
  map h := transitionRestriction f h
  continuous_map h := (transitionRestriction f h).continuous
  map_id _ := funext fun χ ↦ PontryaginDual.ext fun x ↦
    congrArg χ (DirectedSystem.map_self' f x)
  map_comp hij hjk := funext fun χ ↦ PontryaginDual.ext fun x ↦
    congrArg χ (DirectedSystem.map_map' f hij hjk x)

instance : IsGroupSystem (characterInverseSystem f) where
  map_one h := map_one (transitionRestriction f h)
  map_mul h := map_mul (transitionRestriction f h)
  map_inv h := map_inv (transitionRestriction f h)

variable [IsDirectedOrder I] [Nonempty I] [TopologicalSpace (DirectLimit A f)]

/-- The canonical homomorphism from a discrete stage to the direct limit. -/
def discreteStageHom (i : I) : A i →ₜ* DirectLimit A f where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm
  continuous_toFun := continuous_of_discreteTopology

/-- The compatible family of restrictions of a character to the discrete stages. -/
def directLimitRestriction :
    PontryaginDual (DirectLimit A f) →ₜ* (characterInverseSystem f).inverseLimit where
  toFun χ := ⟨fun i ↦ PontryaginDual.map (discreteStageHom f i) χ, by
    intro i j h
    exact PontryaginDual.ext fun x ↦ congrArg χ
      (Quotient.sound (DirectLimit.r_of_le f ⟨i, x⟩ j h)).symm⟩
  map_one' := Subtype.ext (funext fun i ↦ map_one (PontryaginDual.map (discreteStageHom f i)))
  map_mul' χ ψ := Subtype.ext (funext fun i ↦
    map_mul (PontryaginDual.map (discreteStageHom f i)) χ ψ)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (PontryaginDual.map (discreteStageHom f i)).continuous

/-- All stage restrictions together determine a character of the direct limit. -/
theorem directLimitRestriction_injective :
    Function.Injective (directLimitRestriction f) := by
  intro χ ψ h
  apply PontryaginDual.ext
  refine DirectLimit.induction f ?_
  intro i x
  exact congrArg (fun ξ : (characterInverseSystem f).inverseLimit ↦ ξ.val i x) h

variable [DiscreteTopology (DirectLimit A f)]

/-- Compatible characters induce a character of the discrete direct limit. -/
theorem directLimitRestriction_surjective :
    Function.Surjective (directLimitRestriction f) := by
  intro ξ
  let g (i : I) : A i →* Circle := (ξ.val i).toMonoidHom
  have hg : ∀ (i j : I) (h : i ≤ j) (x : A i), g i x = g j (f i j h x) := by
    intro i j h x
    exact congrArg (fun χ : PontryaginDual (A i) ↦ χ x) (ξ.property i j h).symm
  let χ : PontryaginDual (DirectLimit A f) :=
    { toFun := DirectLimit.lift f (fun i ↦ g i) hg
      map_one' := DirectLimit.lift_one g hg
      map_mul' := DirectLimit.lift_mul g hg
      continuous_toFun := continuous_of_discreteTopology }
  exact ⟨χ, Subtype.ext (funext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl)⟩

/-- The dual of a discrete direct limit is the inverse limit of the duals as a
topological group (Ribes–Zalesskii, Lemma 2.9.3(b)). -/
def directLimitCharacterEquiv :
    PontryaginDual (DirectLimit A f) ≃ₜ* (characterInverseSystem f).inverseLimit :=
  ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 (directLimitRestriction f).toMonoidHom
    (directLimitRestriction f).continuous
    ⟨directLimitRestriction_injective f, directLimitRestriction_surjective f⟩

/-- The stage projection is restriction along the canonical homomorphism. -/
theorem directLimitCharacterEquiv_apply (χ : PontryaginDual (DirectLimit A f)) (i : I)
    (x : A i) : (directLimitCharacterEquiv f χ).val i x = χ ⟦⟨i, x⟩⟧ := rfl

end ProCGroups.Duality
