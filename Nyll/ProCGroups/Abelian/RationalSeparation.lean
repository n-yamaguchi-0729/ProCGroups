/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.RationalCharacters

/-!
# Separating closed subgroups by rational characters

An open overgroup missing a given point gives a discrete quotient. The
character module of this quotient separates the image of the point from
the identity. This single argument handles both profinite and discrete
abelian groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {H : Subgroup G} {x : G}

/-- In a nonarchimedean abelian group a point outside a closed subgroup
is excluded by an open overgroup. -/
theorem exists_open_overgroup_not_mem (hH : IsClosed (H : Set G)) (hx : x ∉ H) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ H ≤ U ∧ x ∉ U := by
  let W := (fun y : G ↦ x * y⁻¹) ⁻¹' (H : Set G)ᶜ
  have ho : IsOpen W :=
    hH.isOpen_compl.preimage (continuous_const.mul continuous_inv)
  have h1 : (1 : G) ∈ W := by
    change x * (1 : G)⁻¹ ∉ H
    rwa [inv_one, mul_one]
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean W (ho.mem_nhds h1)
  refine ⟨H ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen', le_sup_left, ?_⟩
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp h
  apply hV hz
  change x * z⁻¹ ∈ H
  rwa [← hyz, mul_inv_cancel_right]

/-- **Ribes–Zalesskii, Lemma 2.9.7.** There is a continuous `ℚ/ℤ`-valued
character vanishing on a closed subgroup and nontrivial at any prescribed
point outside it. -/
theorem exists_rational_character_not_one (hH : IsClosed (H : Set G)) (hx : x ∉ H) :
    ∃ χ : G →ₜ* RationalCircle, H ≤ χ.toMonoidHom.ker ∧ χ x ≠ 1 := by
  obtain ⟨U, ho, hU, hx'⟩ := exists_open_overgroup_not_mem hH hx
  have := QuotientGroup.discreteTopology ho
  let q := ContinuousMonoidHom.quotientMk U
  have hne : Additive.ofMul (q x) ≠ 0 := fun he ↦ hx' ((QuotientGroup.eq_one_iff x).mp he)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let f : G ⧸ U →ₜ* RationalCircle :=
    ⟨AddMonoidHom.toMultiplicativeRight c, continuous_of_discreteTopology⟩
  refine ⟨f.comp q, ?_, hc⟩
  intro a ha
  have he : q a = 1 := (QuotientGroup.eq_one_iff a).mpr (hU ha)
  change f (q a) = 1
  rw [he, map_one]

/-- The corresponding separation statement with values in the circle. -/
theorem exists_circle_character_not_one (hH : IsClosed (H : Set G)) (hx : x ∉ H) :
    ∃ χ : PontryaginDual G, H ≤ χ.toMonoidHom.ker ∧ χ x ≠ 1 := by
  obtain ⟨χ, hk, hχ⟩ := exists_rational_character_not_one hH hx
  refine ⟨toCircleCharacter G χ, fun a ha ↦ ?_, ?_⟩
  · change rationalInclusion (χ a) = 1
    rw [show χ a = 1 from hk ha, map_one]
  · exact fun he ↦ hχ (rationalInclusion_injective (he.trans (map_one rationalInclusion).symm))

/-- **Ribes–Zalesskii, Corollary 2.9.8.** A closed subgroup is the
intersection of the kernels of all rational characters trivial on it. -/
theorem iInf_rational_character_ker (hH : IsClosed (H : Set G)) :
    (⨅ χ : G →ₜ* RationalCircle, ⨅ (_ : H ≤ χ.toMonoidHom.ker), χ.toMonoidHom.ker) = H := by
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_iInf fun h ↦ h)
  intro a ha
  by_contra hn
  obtain ⟨χ, hk, hχ⟩ := exists_rational_character_not_one hH hn
  exact hχ (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha χ) hk)

end ProCGroups.Duality
