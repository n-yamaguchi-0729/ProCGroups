/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Actions.CyclicStabilizerRecognition

/-! # Orbit quotients, fixed-point counts and equivariant stabilizer matching -/

@[expose] public section

noncomputable section

namespace MulAction

/-- Transport across a deck-group isomorphism identifies the corresponding
subgroup orbit quotients of the same boundary. -/
def orbitRelQuotientCompMulEquiv
    {G B X : Type*} [Group G] [Group B] [MulAction B X]
    (e : G ≃* B) (H : Subgroup G) :
    let _ : MulAction G X := MulAction.compHom X e.toMonoidHom
    orbitRel.Quotient H X ≃ orbitRel.Quotient (H.map e.toMonoidHom) X := by
  letI : MulAction G X := MulAction.compHom X e.toMonoidHom
  apply Quotient.congrRight
  intro a b
  change (∃ h : H, e h.val • b = a) ↔
    ∃ h : H.map e.toMonoidHom, h.val • b = a
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨⟨e h.val, ⟨h.val, h.property, rfl⟩⟩, hh⟩
  · rintro ⟨⟨g, hg⟩, hh⟩
    obtain ⟨h, hm, rfl⟩ := hg
    exact ⟨⟨h, hm⟩, hh⟩

/-- The same transport maps each stabilizer onto the original stabilizer. -/
theorem map_stabilizer_compMulEquiv
    {G B X : Type*} [Group G] [Group B] [MulAction B X] (e : G ≃* B) (x : X) :
    let _ : MulAction G X := MulAction.compHom X e.toMonoidHom
    (stabilizer G x).map e.toMonoidHom = stabilizer B x := by
  let : MulAction G X := MulAction.compHom X e.toMonoidHom
  ext b
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    change e (e.symm b) • x = x
    rw [e.apply_symm_apply]
    exact hb

end MulAction

namespace MulAction

/-- Fixed-point counts for individual deck transformations determine the
number of orbits of each deck subgroup. -/
theorem card_subgroup_orbits_eq_of_card_fixedBy_eq
    {G X Y : Type*} [Group G] [Finite G] [Finite X] [Finite Y]
    [MulAction G X] [MulAction G Y]
    (hfixed : ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g))
    (H : Subgroup G) :
    Nat.card (orbitRel.Quotient H X) = Nat.card (orbitRel.Quotient H Y) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let : Fintype Y := Fintype.ofFinite Y
  let : Fintype H := Fintype.ofFinite H
  have hX : (∑ h : H, Nat.card (fixedBy X h)) =
      Nat.card (orbitRel.Quotient H X) * Nat.card H := by
    simpa only [Nat.card_eq_fintype_card] using
      sum_card_fixedBy_eq_card_orbits_mul_card_group H X
  have hY : (∑ h : H, Nat.card (fixedBy Y h)) =
      Nat.card (orbitRel.Quotient H Y) * Nat.card H := by
    simpa only [Nat.card_eq_fintype_card] using
      sum_card_fixedBy_eq_card_orbits_mul_card_group H Y
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  rw [← hX, ← hY]
  apply Finset.sum_congr rfl
  intro h _
  exact hfixed h.val

/-- Equality of the ranges of two separated cusp inertia families gives the
unique matching. The matching commutes with the action because the subgroups
themselves are permuted by the same ambient action. -/
theorem existsUnique_equivariantEquiv_of_inertia_range_eq
    {Γ A S T : Type*} [Group Γ] [Group A] [MulAction Γ S] [MulAction Γ T]
    (ρ : Γ →* MulAut A)
    (I : S → Subgroup A) (J : T → Subgroup A)
    (hi : Function.Injective I) (hj : Function.Injective J)
    (hI : ∀ g i, (I i).map (ρ g).toMonoidHom = I (g • i))
    (hJ : ∀ g j, (J j).map (ρ g).toMonoidHom = J (g • j))
    (hRange : Set.range I = Set.range J) :
    ∃! τ : S ≃ T, (∀ i, I i = J (τ i)) ∧ (∀ (g : Γ) i, τ (g • i) = g • τ i) := by
  have hforward (i : S) : ∃ j : T, J j = I i := by
    change I i ∈ Set.range J
    rw [← hRange]
    exact Set.mem_range_self i
  let f (i : S) : T := (hforward i).choose
  have hf (i : S) : J (f i) = I i := (hforward i).choose_spec
  have hfbij : Function.Bijective f := by
    constructor
    · intro i i' h
      exact hi ((hf i).symm.trans ((congrArg J h).trans (hf i')))
    · intro j
      have hmem : J j ∈ Set.range I := by
        rw [hRange]
        exact Set.mem_range_self j
      obtain ⟨i, h⟩ := hmem
      exact ⟨i, hj ((hf i).trans h)⟩
  let τ := Equiv.ofBijective f hfbij
  refine ⟨τ, ⟨fun i => (hf i).symm, ?_⟩, ?_⟩
  · intro g i
    apply hj
    change J (f (g • i)) = J (g • f i)
    rw [hf, ← hJ, hf, hI]
  · intro τ' hτ'
    apply Equiv.ext
    intro i
    exact hj ((hτ'.1 i).symm.trans (hf i).symm)

end MulAction
