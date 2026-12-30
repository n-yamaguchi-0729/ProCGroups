/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.Compactness

/-!
# Independence of quotient maps

A family of continuous homomorphisms is independent when every target
tuple can be prescribed simultaneously. The subset formulation avoids
changing the target family when adjoining further coordinates.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {ι G : Type*} [Group G] [TopologicalSpace G]
  {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
  (f : ∀ i, G →ₜ* S i)

/-- The joint homomorphism determined by a family of coordinate maps. -/
def jointHom : G →ₜ* ∀ i, S i where
  toMonoidHom := MonoidHom.pi fun i ↦ (f i).toMonoidHom
  continuous_toFun := continuous_pi fun i ↦ (f i).continuous

/-- The joint homomorphism to a subproduct. -/
def partialJointHom (t : Set ι) : G →ₜ* ∀ i : t, S i.val :=
  jointHom fun i : t ↦ f i.val

/-- The component equations for membership in the common kernel. -/
theorem mem_ker_jointHom (x : G) : x ∈ (jointHom f).toMonoidHom.ker ↔ ∀ i, f i x = 1 :=
  ⟨fun h i ↦ congrFun (show jointHom f x = 1 from h) i, fun h ↦ funext h⟩

/-- Component equations for membership in the common kernel of a subfamily. -/
theorem mem_ker_partialJointHom (t : Set ι) (x : G) :
    x ∈ (partialJointHom f t).toMonoidHom.ker ↔ ∀ i ∈ t, f i x = 1 := by
  rw [partialJointHom, mem_ker_jointHom]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i i.property⟩

/-- Simultaneous prescription of the images at the indices in t. -/
def IndependentQuotients (t : Set ι) : Prop :=
  ∀ y : ∀ i, S i, ∃ g : G, ∀ i ∈ t, f i g = y i

variable {f} {t u : Set ι}

/-- The empty family is independent. -/
theorem independentQuotients_empty : IndependentQuotients f ∅ :=
  fun _ ↦ ⟨1, fun _ h ↦ False.elim h⟩

/-- Subfamilies preserve independence. -/
theorem IndependentQuotients.mono (h : IndependentQuotients f t) (hu : u ⊆ t) :
    IndependentQuotients f u := by
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, fun i hi ↦ hx i (hu hi)⟩

/-- The joint map on an independent family is surjective. -/
theorem IndependentQuotients.surjective (h : IndependentQuotients f t) :
    Function.Surjective (partialJointHom f t) := by
  classical
  intro y
  obtain ⟨x, hx⟩ := h fun i ↦ if hi : i ∈ t then y ⟨i, hi⟩ else 1
  refine ⟨x, funext fun i ↦ ?_⟩
  exact (hx i i.property).trans (dite_eq_left i.property)

/-- Characterization of independence by surjectivity to the subproduct. -/
theorem independentQuotients_iff : IndependentQuotients f t ↔
    Function.Surjective (partialJointHom f t) := by
  refine ⟨IndependentQuotients.surjective, fun h y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h (t.domRestrict y)
  exact ⟨x, fun i hi ↦ congrFun hx ⟨i, hi⟩⟩

/-- Independence on all indices is surjectivity to the product. -/
theorem independentQuotients_univ_iff :
    IndependentQuotients f Set.univ ↔ Function.Surjective (jointHom f) := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, funext fun i ↦ hx i (Set.mem_univ _)⟩
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, fun i _ ↦ congrFun hx i⟩

end ProCGroups.NormalSubgroups
