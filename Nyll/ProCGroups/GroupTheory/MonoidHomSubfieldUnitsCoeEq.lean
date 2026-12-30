/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic

import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Restricting a bimultiplicative map to subfield units -/

@[expose] public section

/-- A bimultiplicative map whose values lie in a subfield factors through its unit group. -/
theorem MonoidHom.exists_subfield_units_coe_eq
    {G : Type*} [Group G] {L : Type*} [Field L] (K : Subfield L)
    (F : G →* G →* Lˣ) (hF : ∀ α β : G, ((F α β : Lˣ) : L) ∈ K) :
    ∃ F' : G →* G →* (↥K)ˣ, ∀ α β : G, (((F' α β : (↥K)ˣ) : ↥K) : L) = F α β := by
  let i : Kˣ →* Lˣ := Units.map K.subtype.toMonoidHom
  have hi : Function.Injective i := Units.map_injective K.subtype_injective
  let e : Kˣ ≃* i.range := MulEquiv.ofBijective i.rangeRestrict
    ⟨i.rangeRestrict_injective_iff.mpr hi, i.rangeRestrict_surjective⟩
  have hmem (a b : G) : F a b ∈ i.range := by
    let x : K := ⟨(F a b : L), hF a b⟩
    refine ⟨Units.mk0 x (fun hx ↦ (F a b).ne_zero (congrArg (fun y : K ↦ (y : L)) hx)), ?_⟩
    exact Units.ext rfl
  let lift (a : G) : G →* Kˣ :=
    e.symm.toMonoidHom.comp ((F a).codRestrict i.range (hmem a))
  have hlift (a b : G) : i (lift a b) = F a b :=
    congrArg Subtype.val (e.apply_symm_apply ⟨F a b, hmem a b⟩)
  let F' : G →* G →* Kˣ :=
    { toFun := lift
      map_one' := MonoidHom.ext fun b ↦ hi (by
        simp only [hlift, map_one, MonoidHom.one_apply])
      map_mul' := fun a a' ↦ MonoidHom.ext fun b ↦ hi (by
        simp only [MonoidHom.mul_apply, map_mul, hlift]) }
  exact ⟨F', fun a b ↦ congrArg Units.val (hlift a b)⟩
