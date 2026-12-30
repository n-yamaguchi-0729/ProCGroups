/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.RationalCircle
public import Nyll.ProCGroups.Abelian.OpenCharacterKernel
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Duality

/-!
# Rational characters and Pontryagin duals

A continuous character on a profinite group or discrete torsion group
lifts uniquely through `ℚ/ℤ → Circle`. The two identifications respect
the compact-open topology, including in the discrete torsion case.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Composition with the inclusion of the rational circle. -/
def toCircleCharacter (G : Type*) [Group G] [TopologicalSpace G] :
    (G →ₜ* RationalCircle) →ₜ* PontryaginDual G :=
  ContinuousMonoidHom.compRight G rationalInclusion

/-- The value of the character obtained by change of target. -/
theorem toCircleCharacter_apply (f : G →ₜ* RationalCircle) (x : G) :
    toCircleCharacter G f x = rationalInclusion (f x) := rfl

/-- A rational character is determined by its values in the circle. -/
theorem toCircleCharacter_injective : Function.Injective (toCircleCharacter G) :=
  fun _ _ h ↦ ContinuousMonoidHom.ext fun x ↦ rationalInclusion_injective
    (congrArg (fun χ : PontryaginDual G ↦ χ x) h)

/-- Whenever a homomorphism to the rational circle induces a continuous character
on a nonarchimedean group it is continuous for the discrete target topology. -/
theorem continuous_of_rationalInclusion [NonarchimedeanGroup G] (f : G →* RationalCircle)
    (χ : PontryaginDual G) (he : ∀ x, rationalInclusion (f x) = χ x) :
    Continuous f := by
  apply MonoidHom.continuous_of_isOpen_ker_to_discrete
  apply Subgroup.isOpen_mono _ (isOpen_ker_character χ)
  intro x hx
  apply rationalInclusion_injective
  rw [he, map_one]
  exact hx

/-- A continuous character on a nonarchimedean group with torsion values
factors through the discrete rational circle. -/
theorem exists_rational_character [NonarchimedeanGroup G] (χ : PontryaginDual G)
    (ht : ∀ x, IsOfFinOrder (χ x)) : ∃ f, toCircleCharacter G f = χ := by
  have h (x : G) : ∃ y : RationalCircle, rationalInclusion y = χ x :=
    mem_range_rationalInclusion_iff.mpr (ht x)
  choose F hF using h
  let f : G →* RationalCircle :=
    { toFun := F
      map_one' := rationalInclusion_injective (by rw [hF, map_one, map_one])
      map_mul' := fun x y ↦ rationalInclusion_injective (by
        rw [hF, map_mul, map_mul, hF, hF]) }
  exact ⟨⟨f, continuous_of_rationalInclusion f χ hF⟩, PontryaginDual.ext hF⟩

/-- **Ribes–Zalesskii, Lemma 2.9.2(b) and Theorem 2.9.6(a).** The rational
character group of a profinite group is its Pontryagin dual. -/
def profiniteRationalEquiv [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    (G →ₜ* RationalCircle) ≃ₜ* PontryaginDual G := by
  have : NonarchimedeanGroup G := nonarchimedean_of_profinite
  have hsurj : Function.Surjective (toCircleCharacter G) := by
    intro χ
    apply exists_rational_character
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (dualGroup_torsion_of_profinite χ)
    intro x
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn,
      (pow_apply (F := G →ₜ* Circle) χ n x).symm.trans
        (congrArg (fun η : PontryaginDual G ↦ η x) he)⟩
  exact
    { toMulEquiv := MulEquiv.ofBijective (toCircleCharacter G).toMonoidHom
        ⟨toCircleCharacter_injective, hsurj⟩
      continuous_toFun := (toCircleCharacter G).continuous
      continuous_invFun := continuous_of_discreteTopology }

/-- The isomorphism for a profinite group is the given inclusion on values. -/
theorem profiniteRationalEquiv_apply [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (f : G →ₜ* RationalCircle) (x : G) :
    profiniteRationalEquiv f x = rationalInclusion (f x) := rfl

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]

/-- **Ribes–Zalesskii, Theorem 2.9.6(a).** In the discrete torsion case, continuity
of the inverse is proved by evaluation on individual elements of the source. -/
def discreteRationalEquiv (ht : IsMulTorsion A) :
    (A →ₜ* RationalCircle) ≃ₜ* PontryaginDual A := by
  have : NonarchimedeanGroup A := nonarchimedean_of_discrete
  have hsurj : Function.Surjective (toCircleCharacter A) := by
    intro χ
    apply exists_rational_character
    intro x
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht x)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, he, map_one]⟩
  let e := MulEquiv.ofBijective (toCircleCharacter A).toMonoidHom
    ⟨toCircleCharacter_injective, hsurj⟩
  refine ⟨e, (toCircleCharacter A).continuous, ?_⟩
  have := dualGroup_totallyDisconnected_of_discrete_torsion A ht
  have : NonarchimedeanGroup (PontryaginDual A) := nonarchimedean_of_profinite
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  apply continuous_prod_of_discrete_right.mpr
  intro x
  let f : PontryaginDual A →* RationalCircle :=
    { toFun χ := e.symm χ x
      map_one' := by rw [map_one]; rfl
      map_mul' χ ψ := by rw [map_mul]; rfl }
  let ev : PontryaginDual (PontryaginDual A) :=
    { toFun χ := χ x
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := (continuous_eval_const (F := A →ₜ* Circle) x) }
  exact continuous_of_rationalInclusion f ev fun χ ↦
    congrArg (fun ψ : PontryaginDual A ↦ ψ x) (e.apply_symm_apply χ)

/-- The isomorphism for a torsion group is the given inclusion on values. -/
theorem discreteRationalEquiv_apply (ht : IsMulTorsion A)
    (f : A →ₜ* RationalCircle) (x : A) :
    discreteRationalEquiv ht f x = rationalInclusion (f x) := rfl

end ProCGroups.Duality
