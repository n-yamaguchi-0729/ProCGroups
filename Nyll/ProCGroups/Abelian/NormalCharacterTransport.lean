/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CommutatorCharacter
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Transporting a nontrivial weight between two geometric kernels -/

@[expose] public section

universe u v

open scoped commutatorElement

namespace ProCGroups.Abelian.normalCharacterSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {D E : Subgroup G} [D.Normal] [E.Normal] {a : G →* Kˣ}
    (hD : ∀ x y : G, ⁅x, y⁆ ∈ D) (hE : ∀ x y : G, ⁅x, y⁆ ∈ E)
    (haD : ∀ x : D, a x = 1) (haE : ∀ x : E, a x = 1) (g : G)

/-- Transport a conjugation eigencharacter to a second normal
subgroup by the normalized commutator formula. -/
noncomputable def changeKernel :
    normalCharacterSpace D a →ₗ[K] normalCharacterSpace E a where
  toFun f := by
    let b : K := ((a g : K) - 1)⁻¹
    have h : (fun x : E ↦ commutatorValue hD g f x) ∈ normalCharacterSpace E a := by
      refine ⟨(commutatorValue_continuous hD g f).comp continuous_subtypeVal, ?_, ?_⟩
      · intro x y
        change commutatorValue hD g f (x.val * y.val) = _
        rw [commutatorValue_mul, haE x, Units.val_one, one_mul]
      · exact fun t x ↦ commutatorValue_conj hD g f t x (haE x)
    exact ⟨fun x : E ↦ b * commutatorValue hD g f x, (normalCharacterSpace E a).smul_mem b h⟩
  map_add' f k := by
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact mul_left_comm _ _ _

/-- The original values on the intersection are retained. -/
theorem changeKernel_apply (hg : a g ≠ 1) (f : normalCharacterSpace D a) (x : E)
    (hx : x.val ∈ D) :
    (changeKernel hD haE g f).val x = f.val ⟨x.val, hx⟩ := by
  have hn : (a g : K) - 1 ≠ 0 := sub_ne_zero.mpr fun e ↦ hg (Units.ext e)
  change ((a g : K) - 1)⁻¹ * commutatorValue hD g f (⟨x.val, hx⟩ : D) = _
  rw [commutatorValue_subgroup, inv_mul_cancel_left₀ hn]

/-- Changing the subgroup twice in opposite directions recovers
the original character exactly. -/
theorem changeKernel_leftInverse (hg : a g ≠ 1) (f : normalCharacterSpace D a) :
    changeKernel hE haD g (changeKernel hD haE g f) = f := by
  have hn : (a g : K) - 1 ≠ 0 := sub_ne_zero.mpr fun e ↦ hg (Units.ext e)
  apply Subtype.ext
  funext x
  change ((a g : K) - 1)⁻¹ * (changeKernel hD haE g f).val ⟨⁅g, x.val⁆, hE g x⟩ = f.val x
  rw [changeKernel_apply hD haE g hg f _ (hD g x)]
  change ((a g : K) - 1)⁻¹ * commutatorValue hD g f x = f.val x
  rw [commutatorValue_subgroup, inv_mul_cancel_left₀ hn]

/-- A nontrivial scalar weight has the same space of continuous
characters on any normal subgroup containing all commutators and
annihilated by the weight. This requires no choice of a section. -/
noncomputable def changeKernelEquiv (hg : a g ≠ 1) :
    normalCharacterSpace D a ≃ₗ[K] normalCharacterSpace E a :=
  LinearEquiv.ofLinearMap (changeKernel hD haE g) (changeKernel hE haD g)
    (LinearMap.ext (changeKernel_leftInverse hE hD haE haD g hg))
    (LinearMap.ext (changeKernel_leftInverse hD hE haD haE g hg))

end ProCGroups.Abelian.normalCharacterSpace
