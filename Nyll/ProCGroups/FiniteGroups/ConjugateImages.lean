/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Conjugate subgroups under homomorphisms

The formulas keep subgroup images in the form used for finite quotient
maps and for subgroup inclusions.
-/

@[expose] public section

namespace ProCGroups

variable {G : Type*} [Group G]

/-- Taking the image of a conjugate subgroup. -/
theorem map_conjugate {L : Type*} [Group L] (H : Subgroup G) (g : G) (f : G →* L) :
    (H.map (MulAut.conj g).toMonoidHom).map f =
      (H.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  exact (map_mul f (g * x) g⁻¹).trans (by rw [map_mul, map_inv]; rfl)

/-- Successive conjugations of a subgroup are conjugation by the product. -/
theorem map_conjugate_mul (H : Subgroup G) (g h : G) :
    (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      H.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

/-- Conjugation by the identity leaves every subgroup unchanged. -/
theorem map_conjugate_one (H : Subgroup G) :
    H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  rw [map_one]
  exact H.map_id

/-- Conjugating both sides transports a subgroup containment. -/
theorem map_conjugate_le_iff {H K : Subgroup G} (g : G) :
    H.map (MulAut.conj g).toMonoidHom ≤ K ↔ H ≤ K.map (MulAut.conj g⁻¹).toMonoidHom := by
  constructor
  · intro h
    have hh := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) h
    rwa [map_conjugate_mul, inv_mul_cancel, map_conjugate_one] at hh
  · intro h
    have hh := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) h
    rwa [map_conjugate_mul, mul_inv_cancel, map_conjugate_one] at hh

end ProCGroups
