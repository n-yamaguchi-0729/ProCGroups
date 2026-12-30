/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.Coordinates

/-!
# A normal subgroup identified by a quotient map

Suppose a continuous homomorphism restricts to a bijection on a closed
normal subgroup K. In the compact Hausdorff case the domain is then a
topological direct product of K and the quotient by K.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {K : Subgroup G} [K.Normal] {f : G →ₜ* H}

/-- Combining a map bijective on K with the quotient by K gives a bijection. -/
theorem bijective_prod_quotientMk
    (hf : Function.Bijective (f.comp (ContinuousMonoidHom.subtype K))) :
    Function.Bijective (f.prod (ContinuousMonoidHom.quotientMk K)) := by
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · intro x hx
    have hK : x ∈ K := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.snd hx)
    have he : (⟨x, hK⟩ : K) = 1 :=
      (injective_iff_map_eq_one _).mp hf.1 _ (congrArg Prod.fst hx)
    exact congrArg Subtype.val he
  · rintro ⟨y, z⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K z
    obtain ⟨k, hk⟩ := hf.2 (y * (f x)⁻¹)
    change f k = _ at hk
    refine ⟨(k : G) * x, Prod.ext ?_ ?_⟩
    · change f ((k : G) * x) = y
      rw [map_mul, hk, inv_mul_cancel_right]
    · have h : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
      change QuotientGroup.mk' K ((k : G) * x) = QuotientGroup.mk' K x
      rw [map_mul, h, one_mul]

/-- The kernel of a map bijective on K maps bijectively to G/K. -/
theorem bijective_quotientMk_ker
    (hf : Function.Bijective (f.comp (ContinuousMonoidHom.subtype K))) :
    Function.Bijective ((ContinuousMonoidHom.quotientMk K).comp
      (ContinuousMonoidHom.subtype f.toMonoidHom.ker)) := by
  have hb := bijective_prod_quotientMk hf
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · intro x hx
    exact Subtype.ext ((injective_iff_map_eq_one _).mp hb.1 x.val (Prod.ext x.property hx))
  · intro y
    obtain ⟨x, hx⟩ := hb.2 (1, y)
    exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩

variable [CompactSpace G] [T2Space H]

/-- Topological isomorphism given by restricting to a closed subgroup. -/
noncomputable def restrictEquiv {K : Subgroup G} (hc : IsClosed (K : Set G))
    (hf : Function.Bijective (f.comp (ContinuousMonoidHom.subtype K))) : K ≃ₜ* H := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 _ (ContinuousMonoidHom.continuous_toFun _) hf

variable [IsTopologicalGroup G] [T2Space G]

/-- A bijective restriction to a closed normal subgroup gives a direct
product decomposition with that subgroup as first factor. -/
noncomputable def equivProdQuotient (hc : IsClosed (K : Set G))
    (hf : Function.Bijective (f.comp (ContinuousMonoidHom.subtype K))) :
    G ≃ₜ* K × (G ⧸ K) := by
  let e := restrictEquiv hc hf
  let r : G →ₜ* K := ⟨e.symm.toMonoidHom.comp f.toMonoidHom, e.symm.continuous.comp f.continuous⟩
  have hr : Function.Bijective (r.comp (ContinuousMonoidHom.subtype K)) := by
    have he : ⇑(r.comp (ContinuousMonoidHom.subtype K)) = id := funext fun k ↦ e.symm_apply_apply k
    rw [he]
    exact Function.bijective_id
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 _ (ContinuousMonoidHom.continuous_toFun _)
    (bijective_prod_quotientMk hr)

/-- The kernel of the same map gives a topological model for G/K. -/
noncomputable def kerEquivQuotient (hc : IsClosed (K : Set G))
    (hf : Function.Bijective (f.comp (ContinuousMonoidHom.subtype K))) :
    f.toMonoidHom.ker ≃ₜ* G ⧸ K :=
  restrictEquiv (ContinuousMonoidHom.isClosed_ker f) (bijective_quotientMk_ker hf)

end ProCGroups.NormalSubgroups
