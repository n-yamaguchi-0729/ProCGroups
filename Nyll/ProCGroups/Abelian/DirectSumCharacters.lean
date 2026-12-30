/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Algebra.DirectSum.Basic

/-!
# The dual of a discrete direct sum

Restriction to the summands gives the product of the duals with its product
topology, as in Ribes–Zalesskii, Lemma 2.9.4(b). Torsion is unnecessary here.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open scoped DirectSum

variable {I : Type*} [DecidableEq I] (A : I → Type*) [∀ i, AddCommGroup (A i)]
  [∀ i, TopologicalSpace (Multiplicative (A i))] [∀ i, DiscreteTopology (Multiplicative (A i))]
  [TopologicalSpace (Multiplicative (⨁ i, A i))]

/-- The canonical inclusion of a discrete summand. -/
def discreteSummand (i : I) : Multiplicative (A i) →ₜ* Multiplicative (⨁ i, A i) :=
  ⟨AddMonoidHom.toMultiplicative (DirectSum.of A i), continuous_of_discreteTopology⟩

/-- Restrict a continuous character of the direct sum to each summand. -/
def directSumRestriction :
    PontryaginDual (Multiplicative (⨁ i, A i)) →ₜ* ∀ i, PontryaginDual (Multiplicative (A i)) where
  toFun χ i := PontryaginDual.map (discreteSummand A i) χ
  map_one' := funext fun i ↦ map_one (PontryaginDual.map (discreteSummand A i))
  map_mul' χ ψ := funext fun i ↦ map_mul (PontryaginDual.map (discreteSummand A i)) χ ψ
  continuous_toFun := continuous_pi fun i ↦ (PontryaginDual.map (discreteSummand A i)).continuous

/-- Characters agreeing on every summand are equal. -/
theorem directSumRestriction_injective : Function.Injective (directSumRestriction A) := by
  intro χ ψ h
  have he : MonoidHom.toAdditiveRight χ.toMonoidHom =
      MonoidHom.toAdditiveRight ψ.toMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    exact congrArg (fun ξ : PontryaginDual (Multiplicative (A i)) ↦
      Additive.ofMul (ξ (Multiplicative.ofAdd x))) (congrFun h i)
  exact PontryaginDual.ext fun x ↦ DFunLike.congr_fun
    (MonoidHom.toAdditiveRight.injective he) x

variable [DiscreteTopology (Multiplicative (⨁ i, A i))]

/-- All families of characters extend to the discrete direct sum. -/
theorem directSumRestriction_surjective : Function.Surjective (directSumRestriction A) := by
  intro χ
  let g (i : I) : A i →+ Additive Circle := MonoidHom.toAdditiveRight (χ i).toMonoidHom
  let φ : PontryaginDual (Multiplicative (⨁ i, A i)) :=
    ⟨AddMonoidHom.toMultiplicativeLeft (DirectSum.toAddMonoid g), continuous_of_discreteTopology⟩
  exact ⟨φ, funext fun i ↦ PontryaginDual.ext fun x ↦
    congrArg Additive.toMul (DirectSum.toAddMonoid_of g i x.toAdd)⟩

/-- The character group of the discrete direct sum is the product of the character
groups, with its product topology (Ribes–Zalesskii, Lemma 2.9.4(b)). -/
def directSumCharacterEquiv :
    PontryaginDual (Multiplicative (⨁ i, A i)) ≃ₜ* ∀ i, PontryaginDual (Multiplicative (A i)) :=
  ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 (directSumRestriction A).toMonoidHom
    (directSumRestriction A).continuous
    ⟨directSumRestriction_injective A, directSumRestriction_surjective A⟩

/-- The product coordinates are evaluations on the individual summands. -/
theorem directSumCharacterEquiv_apply (χ : PontryaginDual (Multiplicative (⨁ i, A i)))
    (i : I) (x : A i) :
    directSumCharacterEquiv A χ i (Multiplicative.ofAdd x) =
      χ (Multiplicative.ofAdd (DirectSum.of A i x)) := rfl

end ProCGroups.Duality
