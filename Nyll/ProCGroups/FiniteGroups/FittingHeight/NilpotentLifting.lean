/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Frattini

/-!
# Lifting nilpotence through the Frattini subgroup

A normal subgroup with nilpotent image and kernel contained in the
ambient Frattini subgroup is nilpotent. Apply the Frattini argument
first inside the normal subgroup and then in the ambient group.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G}

/-- In a finite group with a nilpotent quotient, the normalizer of
each Sylow subgroup maps onto that quotient. -/
theorem normalizer_sup_ker_of_nilpotent [Finite G] [hn : Group.IsNilpotent Q]
    {f : G →* Q} (hf : Function.Surjective f) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) :
    normalizer P.toSubgroup ⊔ f.ker = ⊤ := by
  have : Finite Q := Finite.of_surjective f hf
  have hm : (P.toSubgroup.map f).Normal := by
    rw [← Sylow.coe_mapSurjective hf]
    have h : ∀ r : ℕ, Fact r.Prime → ∀ R : Sylow r Q, R.toSubgroup.Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := Q)).out 1 4).mp hn
    exact h p hp _
  have he := hm.comap f
  rw [comap_map_eq] at he
  have h := P.normalizer_sup_eq_top' (show P.toSubgroup ≤ P.toSubgroup ⊔ f.ker from le_sup_left)
  change normalizer P.toSubgroup ⊔ (P.toSubgroup ⊔ f.ker) = ⊤ at h
  rwa [← sup_assoc, sup_eq_left.mpr le_normalizer] at h

/-- Nilpotence of a normal subgroup lifts when its kernel lies in
the Frattini subgroup of the ambient group. -/
theorem nilpotent_of_frattini_kernel [Finite G] [K.Normal] [Group.IsNilpotent Q]
    {f : K →* Q} (hf : Function.Surjective f)
    (hk : f.ker.map K.subtype ≤ frattini G) : Group.IsNilpotent K := by
  apply (Group.isNilpotent_of_finite_tfae.out 4 1).mp
  intro p hp P
  have he := congrArg (Subgroup.map K.subtype) (normalizer_sup_ker_of_nilpotent hf P)
  rw [Subgroup.map_sup, Subgroup.map_top, range_subtype] at he
  have hle : K ≤ normalizer (P.toSubgroup.map K.subtype) ⊔ frattini G :=
    he.ge.trans (sup_le_sup (le_normalizer_map _) hk)
  have h := top_unique (P.normalizer_sup_eq_top.ge.trans (sup_le le_sup_left hle))
  exact (normalizer_eq_top_iff.mp (frattini_nongenerating h)).of_map_subtype

end ProCGroups.FiniteGroups
