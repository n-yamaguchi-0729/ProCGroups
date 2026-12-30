/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleProducts
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Preorder.Finite

/-!
# Finite subdirect products of simple groups

Irredundancy forces each simple projection to remain surjective on the
intersection of the other kernels. This gives independent control over
the coordinates and hence an isomorphism with a direct product.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u v w

variable {ι : Type u} [Finite ι] {G : Type v} [Group G]
  {S : ι → Type w} [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]

/-- Surjectivity of an irredundant finite family of simple quotients. -/
theorem surjective_pi_of_independent_simple (f : ∀ i, G →* S i)
    (hf : ∀ i, Function.Surjective (f i))
    (hind : ∀ i, ∃ x, f i x ≠ 1 ∧ ∀ j, j ≠ i → f j x = 1) :
    Function.Surjective (MonoidHom.pi f) := by
  classical
  intro y
  have h (s : Finset ι) : ∃ g, ∀ j ∈ s, f j g = y j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun _ hj ↦ False.elim (Finset.notMem_empty _ hj)⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨x, hx, hx'⟩ := hind i
      let K := ⨅ j, ⨅ _ : j ≠ i, (f j).ker
      have : K.Normal := Subgroup.normal_iInf_normal fun _ ↦
        Subgroup.normal_iInf_normal fun _ ↦ inferInstance
      have hxK : x ∈ K := Subgroup.mem_iInf.mpr fun j ↦
        Subgroup.mem_iInf.mpr fun hji ↦ hx' j hji
      obtain ⟨a, ha⟩ := surjective_restrict_of_simple K (hf i) hxK hx (y i * (f i g)⁻¹)
      refine ⟨(a : G) * g, ?_⟩
      intro j hj
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · change f j a = y j * (f j g)⁻¹ at ha
        rw [ha, inv_mul_cancel_right]
      · have hji : j ≠ i := fun he ↦ hi (he ▸ hjs)
        have ha' : f j a = 1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp a.property j) hji
        rw [ha', one_mul, hg j hjs]
  let := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ := h Finset.univ
  exact ⟨g, funext fun j ↦ hg j (Finset.mem_univ _)⟩

/-- From a finite family of separating simple quotients, one may choose
a subfamily for which the joint homomorphism is bijective. -/
theorem exists_bijective_pi_of_separating_simple (f : ∀ i, G →* S i)
    (hf : ∀ i, Function.Surjective (f i))
    (hsep : ∀ x, (∀ i, f i x = 1) → x = 1) :
    ∃ t : Set ι, Function.Bijective (MonoidHom.pi fun i : t ↦ f i.val) := by
  classical
  let P : Set (Set ι) := {t | ∀ x, (∀ i ∈ t, f i x = 1) → x = 1}
  have hu : Set.univ ∈ P := fun x hx ↦ hsep x fun i ↦ hx i (Set.mem_univ _)
  obtain ⟨t, ht, hmin⟩ := P.toFinite.exists_minimal ⟨Set.univ, hu⟩
  refine ⟨t, (injective_iff_map_eq_one _).mpr ?_,
    surjective_pi_of_independent_simple _ (fun i ↦ hf i.val) ?_⟩
  · exact fun x hx ↦ ht x fun i hi ↦ congrFun hx ⟨i, hi⟩
  intro i
  have hd : t \ {i.val} ∉ P := fun h ↦
    (hmin h Set.sdiff_subset i.property).2 (Set.mem_singleton _)
  change ¬∀ x, (∀ j ∈ t \ {i.val}, f j x = 1) → x = 1 at hd
  push Not at hd
  obtain ⟨x, hx, hne⟩ := hd
  refine ⟨x, ?_, fun j hji ↦ hx _ ⟨j.property, fun he ↦ hji (Subtype.ext he)⟩⟩
  intro hi
  apply hne
  apply ht
  intro j hj
  by_cases he : j = i.val
  · exact he.symm ▸ hi
  · exact hx j ⟨hj, he⟩

end ProCGroups.FiniteGroupClass
