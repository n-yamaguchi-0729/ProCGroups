/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.RationalSeparation
public import Nyll.ProCGroups.Abelian.ProfiniteBidual

/-!
# Pontryagin biduality for discrete torsion groups

The bidual of a discrete group is discrete. A proper image of evaluation
could therefore be separated by a character. For a torsion group the dual
is profinite, so duality for profinite groups says that this separating
character is itself evaluation, which gives a contradiction.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]

/-- The continuous evaluation homomorphism of a discrete abelian group. -/
def discreteBidualEvaluation (A : Type*) [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] : A →ₜ* PontryaginDual (PontryaginDual A) where
  toFun a :=
    { toFun χ := χ a
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_eval_const (F := A →ₜ* Circle) a }
  map_one' := PontryaginDual.ext fun χ ↦ map_one χ
  map_mul' x y := PontryaginDual.ext fun χ ↦ map_mul χ x y
  continuous_toFun := continuous_of_discreteTopology

/-- Discrete abelian groups embed in their bidual by evaluation. -/
theorem discreteBidualEvaluation_injective : Function.Injective (discreteBidualEvaluation A) := by
  have : NonarchimedeanGroup A := nonarchimedean_of_discrete
  intro x y he
  apply div_eq_one.mp
  by_contra hn
  obtain ⟨χ, _, hχ⟩ := exists_circle_character_not_one
    (H := (⊥ : Subgroup A)) (x := x / y) (isClosed_discrete _) hn
  apply hχ
  rw [map_div, div_eq_one]
  exact congrArg (fun η : PontryaginDual (PontryaginDual A) ↦ η χ) he

/-- Every character of the dual of a discrete torsion group is evaluation
at a point of the group. -/
theorem discreteBidualEvaluation_surjective (ht : IsMulTorsion A) :
    Function.Surjective (discreteBidualEvaluation A) := by
  have := dualGroup_totallyDisconnected_of_discrete_torsion A ht
  have : NonarchimedeanGroup (PontryaginDual (PontryaginDual A)) := nonarchimedean_of_discrete
  intro η
  by_contra hn
  obtain ⟨ψ, hk, hψ⟩ := exists_circle_character_not_one
    (H := (discreteBidualEvaluation A).toMonoidHom.range) (x := η) (isClosed_discrete _) hn
  obtain ⟨χ, hχ⟩ := profiniteBidualEquiv.surjective ψ
  have he : χ = 1 := by
    apply PontryaginDual.ext
    intro a
    have h : ψ (discreteBidualEvaluation A a) = 1 := hk ⟨a, rfl⟩
    rw [← hχ] at h
    exact h
  apply hψ
  rw [← hχ, he, map_one, PontryaginDual.one_apply]

/-- **Ribes–Zalesskii, Theorem 2.9.6(c).** The evaluation map identifies
a discrete torsion abelian group with its Pontryagin bidual as a
topological group. -/
def discreteBidualEquiv (ht : IsMulTorsion A) : A ≃ₜ* PontryaginDual (PontryaginDual A) where
  toMulEquiv := MulEquiv.ofBijective (discreteBidualEvaluation A).toMonoidHom
    ⟨discreteBidualEvaluation_injective, discreteBidualEvaluation_surjective ht⟩
  continuous_toFun := (discreteBidualEvaluation A).continuous
  continuous_invFun := continuous_of_discreteTopology

/-- The bidual isomorphism for a discrete torsion group is evaluation. -/
theorem discreteBidualEquiv_apply (ht : IsMulTorsion A) (a : A) (χ : PontryaginDual A) :
    discreteBidualEquiv ht a χ = χ a := rfl

end ProCGroups.Duality
