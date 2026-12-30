/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.OpenCharacterKernel
public import Mathlib.Algebra.DirectSum.Basic

/-!
# The dual of a product of profinite groups

Every continuous character is a product of characters on finitely many coordinates.
The finite set comes from a neighborhood of the identity in the kernel.
This proves Ribes–Zalesskii, Lemma 2.9.4(a), with no commutativity assumption
on the factors.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open scoped DirectSum Topology

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- Pull back a character along a coordinate projection. -/
def coordinateCharacter (i : I) :
    PontryaginDual (G i) →ₜ* PontryaginDual (∀ i, G i) :=
  PontryaginDual.map (⟨Pi.evalMonoidHom G i, continuous_apply i⟩ : (∀ i, G i) →ₜ* G i)

variable [DecidableEq I]

/-- Restrict a character to a single factor. -/
def factorCharacter (i : I) :
    PontryaginDual (∀ i, G i) →ₜ* PontryaginDual (G i) :=
  PontryaginDual.map (⟨MonoidHom.mulSingle G i, continuous_mulSingle i⟩ : G i →ₜ* ∀ i, G i)

/-- Combine a finitely supported family of characters by multiplication. -/
def productCharacterMap :
    (⨁ i, Additive (PontryaginDual (G i))) →+ Additive (PontryaginDual (∀ i, G i)) :=
  DirectSum.toAddMonoid fun i ↦ MonoidHom.toAdditive (coordinateCharacter G i).toMonoidHom

/-- Restriction recovers a coordinate of the finitely supported family. -/
theorem factorCharacter_productCharacterMap
    (χ : ⨁ i, Additive (PontryaginDual (G i))) (i : I) :
    MonoidHom.toAdditive (factorCharacter G i).toMonoidHom (productCharacterMap G χ) =
      χ i := by
  induction χ using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
  | of j ψ =>
    rw [productCharacterMap, DirectSum.toAddMonoid_of]
    by_cases h : i = j
    · subst j
      rw [DirectSum.of_eq_same]
      exact congrArg Additive.ofMul (show factorCharacter G i
        (coordinateCharacter G i ψ.toMul) = ψ.toMul from
        PontryaginDual.ext fun x ↦ congrArg ψ.toMul (Pi.mulSingle_eq_same i x))
    · rw [DirectSum.of_eq_of_ne (β := fun k ↦ Additive (PontryaginDual (G k))) j i ψ h]
      exact congrArg Additive.ofMul (show factorCharacter G i
        (coordinateCharacter G j ψ.toMul) = 1 from
        PontryaginDual.ext fun x ↦ (congrArg ψ.toMul
          (Pi.mulSingle_eq_of_ne (Ne.symm h) x)).trans (map_one ψ.toMul))
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, DirectSum.add_apply]

/-- Characters pulled back from distinct factors are independent. -/
theorem productCharacterMap_injective : Function.Injective (productCharacterMap G) := by
  intro χ ψ h
  apply DirectSum.ext
  intro i
  rw [← factorCharacter_productCharacterMap G χ, h, factorCharacter_productCharacterMap]

/-- Characters trivial on the kernel of a finite projection are products of
single-coordinate characters. -/
theorem exists_productCharacterMap_of_finite (s : Finset I) (χ : PontryaginDual (∀ i, G i))
    (h : ∀ x : ∀ i, G i, (∀ i ∈ s, x i = 1) → χ x = 1) :
    ∃ ψ, productCharacterMap G ψ = Additive.ofMul χ := by
  induction s using Finset.induction_on generalizing χ with
  | empty =>
    have he : χ = 1 := PontryaginDual.ext fun x ↦ h x fun i hi ↦
      False.elim (Finset.notMem_empty i hi)
    exact ⟨0, (map_zero (productCharacterMap G)).trans (congrArg Additive.ofMul he.symm)⟩
  | @insert i s hi ih =>
    let θ := factorCharacter G i χ
    let φ := coordinateCharacter G i θ
    have h' : ∀ x : ∀ i, G i, (∀ j ∈ s, x j = 1) → (χ / φ) x = 1 := by
      intro x hx
      let y : ∀ j, G j := Pi.mulSingle i (x i)
      have he : χ (x / y) = 1 := by
        apply h
        intro j hj
        rw [Pi.div_apply, div_eq_one]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (Pi.mulSingle_eq_same _ _).symm
        · exact (hx j hj).trans (Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hj hi) _).symm
      rw [map_div] at he
      exact he
    obtain ⟨ψ, he⟩ := ih (χ / φ) h'
    refine ⟨ψ + DirectSum.of (fun j ↦ Additive (PontryaginDual (G j))) i
      (Additive.ofMul θ), ?_⟩
    rw [map_add, he, productCharacterMap, DirectSum.toAddMonoid_of]
    exact congrArg Additive.ofMul (div_mul_cancel χ φ)

variable [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]

/-- A character of a product of profinite groups depends on finitely many coordinates. -/
theorem productCharacterMap_surjective : Function.Surjective (productCharacterMap G) := by
  intro χ
  have : NonarchimedeanGroup (∀ i, G i) := nonarchimedean_of_profinite
  have h := (isOpen_ker_character χ.toMul).mem_nhds χ.toMul.toMonoidHom.ker.one_mem
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨s, t, ht, hs⟩ := h
  apply exists_productCharacterMap_of_finite G s χ.toMul
  intro x hx
  apply hs
  intro i hi
  rw [hx i hi]
  exact mem_of_mem_nhds (ht i)

/-- The dual of any product of profinite groups is the algebraic direct sum of the
individual duals (Ribes–Zalesskii, Lemma 2.9.4(a)). -/
def productCharacterEquiv :
    (⨁ i, Additive (PontryaginDual (G i))) ≃+ Additive (PontryaginDual (∀ i, G i)) :=
  AddEquiv.ofBijective (productCharacterMap G)
    ⟨productCharacterMap_injective G, productCharacterMap_surjective G⟩

end ProCGroups.Duality
