/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.TopDegree.Retracts
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Top cohomology with trivial coefficients of exponent p

A nonzero vector space has a quotient line even in infinite dimension.
When the action is trivial the quotient map is equivariant, so right
exactness in top degree applies without a finiteness assumption.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation AddCommGroup
open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime]

private theorem exists_surjective_primeFunctional {V : Type u} [AddCommGroup V] [Nontrivial V]
    [Module ℤ V] [Module (ZMod p) V] : ∃ f : V →ₗ[ℤ] ZMod p, Function.Surjective f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hv
  have hs : Function.Surjective φ := fun a ↦
    ⟨a • v, by rw [map_smul, hφ, smul_eq_mul, mul_one]⟩
  exact ⟨{ toFun := φ
           map_add' := φ.map_add
           map_smul' := fun m v ↦ map_intCast_smul φ ℤ ℤ m v }, hs⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A nonzero discrete trivial module of exponent p maps onto the
trivial prime-field representation, regardless of its dimension. -/
theorem exists_prime_quotient_of_trivial_action (A : TopRep.{u} ℤ G)
    [Nontrivial A] [DiscreteTopology A] (hA : ∀ g : G, ∀ a : A, A.ρ g a = a)
    (hpA : ∀ a : A, p • a = 0) :
    ∃ f : A ⟶ trivialIntegralZModPLifted p G, Function.Surjective f := by
  let : Module ℤ A := A.hV2
  let : Module (ZMod p) A := AddCommGroup.zmodModule hpA
  obtain ⟨φ, hs⟩ := exists_surjective_primeFunctional (V := A) (p := p)
  let e : ULift.{u} (ZMod p) ≃ₗ[ℤ] ZMod p := ULift.moduleEquiv
  let L := e.symm.toLinearMap.comp φ
  let f : A.ρ →ⁱL (trivialIntegralZModPLifted p G).ρ :=
    { toLinearMap := L
      cont := continuous_of_discreteTopology
      isIntertwining' := fun g ↦ by
        apply ContinuousLinearMap.ext
        intro x
        exact congrArg L (hA g x) }
  exact ⟨ConcreteCategory.ofHom (C := TopRep ℤ G) f, e.symm.surjective.comp hs⟩

variable [CompactSpace G]

/-- The top cohomology of a pro-p group of finite dimension is nonzero
with any nonzero discrete trivial coefficient module annihilated by p.
This is the coefficient step of Ribes–Zalesskii, Proposition 7.4.2(b)(ii). -/
theorem nontrivial_top_of_trivial_action (hG : HasPGroupOpenNormalBasis p G)
    {n : ℕ} (hd : dimension G = n) (A : TopRep.{u} ℤ G) [Nontrivial A] [DiscreteTopology A]
    (hA : ∀ g : G, ∀ a : A, A.ρ g a = a) (hpA : ∀ a : A, p • a = 0) :
    Nontrivial (continuousCohomology n A) := by
  have := nontrivial_top_trivial_of_proP hG hd
  have : DiscreteTopology (trivialIntegralZModPLifted p G) :=
    inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
  have hp : pDimension G p ≤ n := by rw [← dimension_eq_pDimension_of_proP hG, hd]
  obtain ⟨f, hf⟩ := exists_prime_quotient_of_trivial_action A hA hpA
  have hc : Continuous (fun t : G × A ↦ A.ρ t.1 t.2) := by
    simp only [hA]
    exact continuous_snd
  exact (surjective_top_map_of_primary hp f hf hc
    (primaryComponent_eq_top_of_annihilator hpA)).nontrivial

end ContinuousCohomology
