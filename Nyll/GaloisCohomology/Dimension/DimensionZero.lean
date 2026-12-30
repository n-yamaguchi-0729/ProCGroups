/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.OpenRestriction
public import Nyll.GaloisCohomology.Dimension.PrimeSupport
public import Nyll.GaloisCohomology.Topology.ContinuousCharacterDuality

/-!
# Characterizing cohomological dimension zero

A prime dividing the order of a finite quotient yields a nontrivial
character of an open subgroup, by pulling back a cyclic subgroup of
order p. This obstructs dimension zero.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC

variable [CompactSpace G] {p : ℕ} [Fact p.Prime]

/-- A group of p-dimension zero has no quotient of order p. -/
theorem not_surjective_of_prime_card_of_pDimension_eq_zero
    (hG : pDimension G p = 0) {P : Type u} [Group P] [TopologicalSpace P] [DiscreteTopology P]
    (hP : Nat.card P = p) (f : G →ₜ* P) : ¬ Function.Surjective f := by
  have hp := Fact.out (p := p.Prime)
  have : IsCyclic P := isCyclic_of_prime_card hP
  let : CommGroup P := IsCyclic.commGroup
  have : ContinuousSMul ℤ (Additive P) := ⟨continuous_of_discreteTopology⟩
  let T := TopRep.of (ContRepresentation.trivial ℤ G (Additive P))
  have : DiscreteTopology T := inferInstanceAs (DiscreteTopology (Additive P))
  have he (a : T) : p • a = 0 := by
    change (show Additive P from a).toMul ^ p = 1
    rw [← hP]
    exact pow_card_eq_one'
  have hz : ∀ x : continuousCohomology 1 T, x = 0 :=
    vanishesOnExponent_of_pDimension_lt hp (G := G) (i := 1)
      (by rw [hG, Nat.cast_one]; exact zero_lt_one) T continuous_snd he
  let e := trivialH1ContinuousCharacterEquiv T (fun _ _ ↦ rfl) p he
  let χ : Additive (G →ₜ* Multiplicative T) := Additive.ofMul f
  have hχ : χ = 0 := (e.apply_symm_apply χ).symm.trans
    ((congrArg e (hz _)).trans (map_zero e))
  have hf : f = 1 := congrArg Additive.toMul hχ
  intro hs
  have : Subsingleton P := by
    apply subsingleton_of_forall_eq 1
    intro b
    obtain ⟨g, rfl⟩ := hs b
    rw [hf]
    rfl
  exact hp.ne_one (hP.symm.trans Nat.card_unique)

/-- Every prime in the supernatural order gives a strictly positive p-dimension. -/
theorem pDimension_pos_of_mem_primeSupport (hG : p ∈ (supernaturalOrder G).primeSupport) :
    0 < pDimension G p := by
  by_contra! h
  obtain ⟨hp, U, hd⟩ := mem_primeSupport_order_iff.mp hG
  let Q := G ⧸ (U : Subgroup G)
  let q := OpenNormalSubgroup.quotientProj U
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
  let P := Subgroup.zpowers a
  let V : OpenSubgroup Q := ⟨P, isOpen_discrete _⟩
  let H := V.comap q.toMonoidHom q.continuous
  let f : H.toSubgroup →ₜ* P :=
    ⟨q.toMonoidHom.subgroupComap P,
      (q.continuous.comp continuous_subtypeVal).subtype_mk (fun g ↦ g.property)⟩
  have hH := (pDimension_openSubgroup_le H hp).trans h
  exact not_surjective_of_prime_card_of_pDimension_eq_zero (le_antisymm hH zero_le)
    ((Nat.card_zpowers a).trans ha) f
    (q.toMonoidHom.subgroupComap_surjective P
      (OpenNormalSubgroup.quotientProj_surjective U))

/-- Dimension zero is equivalent to absence from the supernatural order. -/
theorem pDimension_eq_zero_iff :
    pDimension G p = 0 ↔ p ∉ (supernaturalOrder G).primeSupport :=
  ⟨fun h h' ↦ (pDimension_pos_of_mem_primeSupport h').ne' h,
    pDimension_eq_zero_of_not_mem_primeSupport⟩

end ContinuousCohomology
