/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.ConjugateLetters
public import Nyll.ProCGroups.NormalSubgroups.Basis.WreathSubdirect

/-!
# Evaluation on the closed normal closure

The right coordinate of a wreath product map kills the normal closure
as soon as it kills the second summand. Restriction to the normal closure
then makes evaluation at the identity a homomorphism.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open Presentations WreathProducts SemidirectProduct Set

universe u

variable {G F Y : Type*} {K Q : Type u} [Group G] [TopologicalSpace G]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group K] [TopologicalSpace K] [Group Q] [TopologicalSpace Q]
  [T2Space Q]
  (b : Y → F) (ρ : F →ₜ* PermutationalWreathProduct K Q Q)
  (hρ : ∀ y, (ρ (b y)).right = 1)

include hρ in
/-- Killing the second family in the permutation group suffices to kill
the entire closed normal closure in that group. -/
theorem right_eq_one (n : closedNormalClosure (range b)) :
    (ρ n.val).right = 1 := by
  let f := permutationalWreathProductRightContinuousHom.comp ρ
  have h : closedNormalClosure (range b) ≤ f.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker f)
    rintro _ ⟨y, rfl⟩
    exact hρ y
  exact h n.property

/-- Restriction followed by reading the coordinate at the identity. -/
def readLabel (hρ : ∀ y, (ρ (b y)).right = 1) :
    closedNormalClosure (range b) →ₜ* K where
  toFun n := (ρ n.val).left 1
  map_one' := by
    change (ρ 1).left 1 = 1
    rw [map_one]
    rfl
  map_mul' n m := by
    change (ρ (n.val * m.val)).left 1 = _
    rw [map_mul, permutationalWreathProduct_mul_left_apply, right_eq_one b ρ hρ, inv_one, one_smul]
  continuous_toFun := (continuous_permutationalWreathProduct_left_apply _).comp
    (ρ.continuous.comp continuous_subtypeVal)

/-- A conjugate reads the entry at the inverse of the translating element. -/
theorem readLabel_conjugate (hρ : ∀ y, (ρ (b y)).right = 1) (s : G →ₜ* F) (π : G →ₜ* Q)
    (t : Y → Q → K) (hs : ∀ g, ρ (s g) = inr (π g)) (ht : ∀ y, ρ (b y) = inl (t y))
    (g : G) (y : Y) :
    readLabel b ρ hρ (conjugate s b (g, y)) = t y (π g)⁻¹ := by
  change (ρ (s g * b y * (s g)⁻¹)).left 1 = _
  rw [map_mul, map_mul, map_inv, hs, ht, ← map_inv, translate_apply, mul_one]

end ProCGroups.NormalSubgroups
