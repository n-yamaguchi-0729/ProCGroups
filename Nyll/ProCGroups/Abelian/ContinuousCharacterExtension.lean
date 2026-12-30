/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.RationalSeparation

/-!
# Continuous extension of circle-valued characters

A continuous character on a subgroup of a nonarchimedean abelian group
is trivial on the intersection with some ambient open subgroup. In the
resulting discrete quotient the extension problem is algebraic and is
solved by the divisibility of the circle. We also treat descent along
a closed homomorphism with kernel in the given character kernel.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- The circle is divisible, via its presentation as an additive circle. -/
theorem circleDivisible : IsDivisibleBy (Additive Circle) ℤ := by
  let f : AddCircle (1 : ℝ) → Additive Circle := fun x ↦ Additive.ofMul x.toCircle
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z.toMul
    rw [AddCircle.homeomorphCircle_apply] at ht
    exact ⟨t, congrArg Additive.ofMul ht⟩
  exact hf.isDivisibleBy f (fun x n ↦ congrArg Additive.ofMul (AddCircle.toCircle_zsmul x n))

/-- A character of an abstract subgroup extends to the ambient abelian group. -/
theorem exists_abstract_character_extension (K : Subgroup H) (χ : K →* Circle) :
    ∃ ψ : H →* Circle, ψ.comp K.subtype = χ := by
  let : IsDivisibleBy (Additive Circle) ℕ :=
    AddGroup.isDivisibleBy_int_iff_isDivisibleBy_nat.mp circleDivisible
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_isDivisibleBy (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive K.subtype) (fun _ _ h ↦ Subtype.ext h) (MonoidHom.toAdditive χ)
  exact ⟨MonoidHom.toAdditive.symm ψ, MonoidHom.toAdditive.injective hψ⟩

/-- A character that kills a kernel descends to the image and extends
to a character on the whole target. -/
theorem exists_abstract_character_lift (f : G →* H) (χ : G →* Circle) (hk : f.ker ≤ χ.ker) :
    ∃ ψ : H →* Circle, ψ.comp f = χ := by
  obtain ⟨s, hs⟩ := f.rangeRestrict_surjective.hasRightInverse
  have hk' : f.rangeRestrict.ker ≤ χ.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let χ' := f.rangeRestrict.liftOfRightInverse s hs ⟨χ, hk'⟩
  obtain ⟨ψ, he⟩ := exists_abstract_character_extension f.range χ'
  refine ⟨ψ, ?_⟩
  have h := congrArg (fun g : f.range →* Circle ↦ g.comp f.rangeRestrict) he
  change (ψ.comp f.range.subtype).comp f.rangeRestrict = χ'.comp f.rangeRestrict at h
  rw [MonoidHom.comp_assoc, MonoidHom.subtype_comp_rangeRestrict] at h
  exact h.trans (MonoidHom.liftOfRightInverse_comp _ s hs ⟨χ, hk'⟩)

variable [TopologicalSpace G] [TopologicalSpace H] [NonarchimedeanGroup H]

/-- An open neighborhood whose inverse image is killed by a character
allows a continuous extension across the target. -/
theorem exists_character_lift_of_neighborhood (f : G →ₜ* H) (χ : PontryaginDual G)
    {W : Set H} (ho : IsOpen W) (h1 : 1 ∈ W) (hw : ∀ x, f x ∈ W → χ x = 1) :
    ∃ ψ : PontryaginDual H, PontryaginDual.map f ψ = χ := by
  obtain ⟨V, hv⟩ := NonarchimedeanGroup.is_nonarchimedean W (ho.mem_nhds h1)
  have := QuotientGroup.discreteTopology V.isOpen'
  let q := ContinuousMonoidHom.quotientMk V.toSubgroup
  have hk : (q.toMonoidHom.comp f.toMonoidHom).ker ≤ χ.toMonoidHom.ker :=
    fun x hx ↦ hw x (hv ((QuotientGroup.eq_one_iff _).mp hx))
  obtain ⟨ψ, hψ⟩ := exists_abstract_character_lift _ _ hk
  let ψ' : H ⧸ V.toSubgroup →ₜ* Circle := ⟨ψ, continuous_of_discreteTopology⟩
  exact ⟨ψ'.comp q, PontryaginDual.ext fun x ↦ DFunLike.congr_fun hψ x⟩

variable [NonarchimedeanGroup G]

/-- A character killing the kernel of a closed homomorphism is a pullback. -/
theorem exists_character_lift_of_isClosedMap (f : G →ₜ* H) (hf : IsClosedMap f)
    (χ : PontryaginDual G) (hk : f.toMonoidHom.ker ≤ χ.toMonoidHom.ker) :
    ∃ ψ : PontryaginDual H, PontryaginDual.map f ψ = χ := by
  have h := hf _ (isOpen_ker_character χ).isClosed_compl
  apply exists_character_lift_of_neighborhood f χ h.isOpen_compl
  · rintro ⟨x, hx, he⟩
    exact hx (hk he)
  · intro x hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩

/-- Restriction to an embedded subgroup of a nonarchimedean abelian group
is surjective on continuous characters, even for a nonclosed embedding. -/
theorem surjective_map_of_isEmbedding (f : G →ₜ* H) (hf : Topology.IsEmbedding f) :
    Function.Surjective (PontryaginDual.map f) := by
  intro χ
  obtain ⟨W, ho, he⟩ := hf.toIsInducing.isOpen_iff.mp (isOpen_ker_character χ)
  have hw (x : G) : f x ∈ W ↔ χ x = 1 :=
    show x ∈ f ⁻¹' W ↔ x ∈ χ.toMonoidHom.ker from he ▸ Iff.rfl
  exact exists_character_lift_of_neighborhood f χ ho
    ((map_one f) ▸ (hw 1).mpr (map_one χ)) (fun x ↦ (hw x).mp)

end ProCGroups.Duality
