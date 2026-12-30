/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.IndependentExtension

/-!
# Projections onto subproducts

The kernel of projection to a subset of coordinates is the product on
the complementary subset. We use this fact for products of finite simple
groups with arbitrary index sets.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

variable {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]

/-- A coordinate projection, bundled as a continuous homomorphism. -/
def coord (i : ι) : (∀ j, S j) →ₜ* S i :=
  ⟨Pi.evalMonoidHom S i, continuous_apply i⟩

/-- Each coordinate projection is onto. -/
theorem coord_surjective (i : ι) : Function.Surjective (coord S i) := by
  classical
  exact fun x ↦ ⟨Pi.mulSingle i x, Pi.mulSingle_eq_same i x⟩

/-- Projection to the subproduct indexed by t. -/
def project (t : Set ι) : (∀ i, S i) →ₜ* ∀ i : t, S i.val :=
  partialJointHom (coord S) t

/-- Every subproduct projection is onto. -/
theorem project_surjective (t : Set ι) : Function.Surjective (project S t) :=
  (show IndependentQuotients (coord S) t from fun x ↦ ⟨x, fun _ _ ↦ rfl⟩).surjective

/-- The subgroup of elements supported in a chosen set of coordinates. -/
def supported (t : Set ι) : Subgroup (∀ i, S i) := (project S tᶜ).toMonoidHom.ker

instance (t : Set ι) : (supported S t).Normal := MonoidHom.normal_ker _

variable {S} {t : Set ι} {x : ∀ i, S i}

/-- Membership is exactly triviality outside t. -/
theorem mem_supported : x ∈ supported S t ↔ ∀ i ∉ t, x i = 1 :=
  mem_ker_partialJointHom (coord S) tᶜ x

/-- A supported element is determined by its coordinates in t. -/
theorem eq_of_project_eq_one (h : project S t x = 1) (hx : x ∈ supported S t) : x = 1 := by
  funext i
  by_cases hi : i ∈ t
  · exact congrFun h ⟨i, hi⟩
  · exact mem_supported.mp hx i hi

variable (S) (t : Set ι)

/-- The projection from the corresponding supported subgroup is bijective. -/
theorem bijective_project_supported :
    Function.Bijective ((project S t).comp (ContinuousMonoidHom.subtype (supported S t))) := by
  classical
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · intro x hx
    exact Subtype.ext (eq_of_project_eq_one hx x.property)
  intro y
  let x : ∀ i, S i := fun i ↦ if hi : i ∈ t then y ⟨i, hi⟩ else 1
  have hx : x ∈ supported S t := mem_supported.mpr fun i hi ↦ dite_eq_right hi
  exact ⟨⟨x, hx⟩, funext fun i ↦ dite_eq_left i.property⟩

variable [∀ i, T2Space (S i)]

/-- Coordinate subproducts are closed. -/
instance isClosed_supported (t : Set ι) : IsClosed (supported S t : Set (∀ i, S i)) :=
  ContinuousMonoidHom.isClosed_ker (project S tᶜ)

/-- The supported subgroup is topologically the product on its support. -/
noncomputable def supportedEquiv [∀ i, CompactSpace (S i)] :
    supported S t ≃ₜ* ∀ i : t, S i.val := by
  have : CompactSpace (supported S t) :=
    isCompact_iff_compactSpace.mp (isClosed_supported S t).isCompact
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 _ (ContinuousMonoidHom.continuous_toFun _)
    (bijective_project_supported S t)

end ProCGroups.NormalSubgroups.SimpleProduct
