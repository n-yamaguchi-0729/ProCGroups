/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Duality
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.DirectSum.AddChar

/-!
# Finite abelian groups are self-dual

A decomposition into cyclic groups determines a pairing with the character group.
The pairing separates points, hence gives an equivalence by the cardinality formula.
See Ribes–Zalesskii, Example 2.9.5(1).
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open scoped DirectSum

variable {I : Type*} [DecidableEq I] (n : I → ℕ) [∀ i, NeZero (n i)]

/-- Pair a direct sum of cyclic groups with itself by taking the standard pairing
on each cyclic summand. -/
def cyclicSumPairing :
    (⨁ i, ZMod (n i)) →+ AddChar (⨁ i, ZMod (n i)) Circle :=
  AddMonoidHom.mk' (fun x ↦ AddChar.directSum fun i ↦ AddChar.zmod (n i) (x i)) (by
    intro x y
    apply AddChar.toAddMonoidHomEquiv.injective
    apply DirectSum.addHom_ext
    intro i a
    rw [AddChar.toAddMonoidHomEquiv_apply, AddChar.toAddMonoidHomEquiv_apply,
      AddChar.add_apply]
    simp only [AddChar.directSum_apply, DirectSum.toAddMonoid_of, DirectSum.add_apply,
      AddChar.zmod_add, AddChar.toAddMonoidHomEquiv_apply, mul_apply]
    rfl)

/-- The standard pairing on a direct sum of cyclic groups separates points. -/
theorem cyclicSumPairing_injective : Function.Injective (cyclicSumPairing n) := by
  intro x y h
  have he : (fun i ↦ AddChar.zmod (n i) (x i)) =
      (fun i ↦ AddChar.zmod (n i) (y i)) := AddChar.directSum_injective h
  exact DirectSum.ext fun i ↦ AddChar.zmod_injective (congrFun he i)

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  (e : Additive G ≃+ ⨁ i, ZMod (n i))

/-- A cyclic decomposition of a discrete abelian group determines an embedding into
its character group. -/
def decomposedCharacter : G →* PontryaginDual G :=
  MonoidHom.mk' (fun x ↦ (dualGroupEquivAddCharCircle G).symm
    ((cyclicSumPairing n (e (Additive.ofMul x))).compAddMonoidHom e)) (by
      intro x y
      apply PontryaginDual.ext
      intro z
      change cyclicSumPairing n (e (Additive.ofMul x + Additive.ofMul y))
        (e (Additive.ofMul z)) = _
      rw [map_add, map_add, AddChar.add_apply]
      rfl)

/-- The character pairing associated to a cyclic decomposition is nondegenerate. -/
theorem decomposedCharacter_injective : Function.Injective (decomposedCharacter n e) :=
  (dualGroupEquivAddCharCircle G).symm.injective.comp
    ((AddChar.compAddMonoidHom_injective_left e.toAddMonoidHom e.surjective).comp
      ((cyclicSumPairing_injective n).comp (e.injective.comp Additive.ofMul.injective)))

/-- A finite discrete abelian group is isomorphic to its Pontryagin dual as a
topological group (Ribes–Zalesskii, Example 2.9.5(1)). The choice is noncanonical. -/
theorem nonempty_finiteCharacterEquiv (G : Type*) [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] : Nonempty (G ≃ₜ* PontryaginDual G) := by
  classical
  obtain ⟨ι, _, m, hm, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Additive G)
  have (i : ι) : NeZero (m i) := ⟨(Nat.zero_lt_of_lt (hm i)).ne'⟩
  have := dualGroup_finite_of_finite G
  exact ⟨ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 (decomposedCharacter m f)
    continuous_of_discreteTopology ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨decomposedCharacter_injective m f, (card_dualGroup_eq_card_of_finite_discrete G).symm⟩)⟩

end ProCGroups.Duality
