/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index

/-!
# Finite abelian-Σ-by-abelian groups

The definition uses the actual commutator subgroup. The finite-product argument only needs
its embedding into the product of the factor commutators, not equality with that product.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {G H : Type u} [Group G] [Group H]

/-- Restriction of a homomorphism to the actual commutator subgroups. -/
def derivedMap (f : G →* H) : commutator G →* commutator H :=
  (f.comp (commutator G).subtype).codRestrict (commutator H) fun g => by
    have hmap : (commutator G).map f ≤ commutator H := by
      rw [map_commutator_eq, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap (Subgroup.mem_map_of_mem f g.property)

/-- A surjection remains surjective on commutator subgroups. -/
theorem derivedMap_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (derivedMap f) := by
  intro h
  have hh : (h : H) ∈ (commutator G).map f := by
    rw [map_commutator_of_surjective hf]
    exact h.property
  obtain ⟨g, hg, heq⟩ := hh
  exact ⟨⟨g, hg⟩, Subtype.ext heq⟩

/-- An injection remains injective on commutator subgroups. -/
theorem derivedMap_injective (f : G →* H) (hf : Function.Injective f) :
    Function.Injective (derivedMap f) := by
  intro a b hab
  exact Subtype.ext (hf (congrArg Subtype.val hab))

/-- Membership condition: the group is finite and its commutator is abelian with Σ-order. -/
def HasAbelianSigmaDerived (sigma : Set ℕ) (G : Type u) [Group G] : Prop :=
  Finite G ∧ (∀ a b : commutator G, a * b = b * a) ∧
    IsSigmaNumber sigma (Nat.card (commutator G))

/-- The condition descends along an injective homomorphism. -/
theorem HasAbelianSigmaDerived.of_injective {sigma : Set ℕ}
    (hH : HasAbelianSigmaDerived sigma H) (f : G →* H) (hf : Function.Injective f) :
    HasAbelianSigmaDerived sigma G := by
  let : Finite H := hH.1
  let d := derivedMap f
  have hd : Function.Injective d := derivedMap_injective f hf
  refine ⟨Finite.of_injective f hf, ?_, ?_⟩
  · intro a b
    apply hd
    exact (map_mul d a b).trans ((hH.2.1 (d a) (d b)).trans (map_mul d b a).symm)
  · exact hH.2.2.of_dvd (Subgroup.card_dvd_of_injective d hd)

/-- The condition descends along a surjective homomorphism. -/
theorem HasAbelianSigmaDerived.of_surjective {sigma : Set ℕ}
    (hG : HasAbelianSigmaDerived sigma G) (f : G →* H) (hf : Function.Surjective f) :
    HasAbelianSigmaDerived sigma H := by
  let : Finite G := hG.1
  let d := derivedMap f
  have hd : Function.Surjective d := derivedMap_surjective f hf
  refine ⟨Finite.of_surjective f hf, ?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := hd a
    obtain ⟨y, rfl⟩ := hd b
    rw [← map_mul, hG.2.1 x y, map_mul]
  · exact hG.2.2.of_dvd (Subgroup.card_dvd_of_surjective hd)

/-- Finite groups with abelian Σ-commutator, retaining the full abelian quotient. -/
def abelianSigmaByAbelian (sigma : Set ℕ) : FiniteGroupClass.{u} where
  pred := HasAbelianSigmaDerived sigma
  finite_of_mem := fun hG => hG.1
  mem_of_mulEquiv := fun e hG => hG.of_surjective e.toMonoidHom e.surjective

/-- The abelian-Σ-by-abelian class is closed under subgroups. -/
theorem abelianSigmaByAbelian_subgroupClosed (sigma : Set ℕ) :
    SubgroupClosed (abelianSigmaByAbelian sigma) := by
  intro G _ H hG
  exact hG.of_injective H.subtype Subtype.val_injective

/-- The abelian-Σ-by-abelian class is closed under quotient groups. -/
theorem abelianSigmaByAbelian_quotientClosed (sigma : Set ℕ) :
    QuotientClosed (abelianSigmaByAbelian sigma) := by
  intro G _ N _ hG
  exact hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Finite products are handled by their coordinate maps on commutators. -/
theorem abelianSigmaByAbelian_finiteProductClosed (sigma : Set ℕ) :
    FiniteProductClosed (abelianSigmaByAbelian sigma) := by
  intro ι _ G _ hG
  let : ∀ i, Finite (G i) := fun i => (hG i).1
  let d : commutator (∀ i, G i) →* ∀ i, commutator (G i) :=
    MonoidHom.pi fun i => derivedMap (Pi.evalMonoidHom G i)
  have hd : Function.Injective d := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have hSigma : sigmaGroup sigma (∀ i, commutator (G i)) :=
    sigmaGroup_finiteProductClosed sigma fun i => ⟨inferInstance, (hG i).2.2⟩
  refine ⟨inferInstance, ?_, hSigma.2.of_dvd (Subgroup.card_dvd_of_injective d hd)⟩
  intro a b
  apply hd
  rw [map_mul, map_mul]
  funext i
  exact (hG i).2.1 (d a i) (d b i)

/-- Finite abelian-Σ-by-abelian groups form a variety of finite groups. -/
theorem abelianSigmaByAbelian_variety (sigma : Set ℕ) :
    Variety (abelianSigmaByAbelian sigma) :=
  ⟨abelianSigmaByAbelian_subgroupClosed sigma,
    abelianSigmaByAbelian_quotientClosed sigma,
    abelianSigmaByAbelian_finiteProductClosed sigma⟩

/-- The class of finite abelian-Σ-by-abelian groups is closed under quotients and finite
subdirect products. -/
theorem abelianSigmaByAbelian_formation (sigma : Set ℕ) :
    Formation (abelianSigmaByAbelian sigma) :=
  variety_formation (abelianSigmaByAbelian_variety sigma)
    (isomClosed (abelianSigmaByAbelian sigma))

end ProCGroups.FiniteGroupClass
