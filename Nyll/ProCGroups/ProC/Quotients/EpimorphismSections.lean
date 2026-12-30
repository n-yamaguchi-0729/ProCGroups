/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.LeftQuotientProjectionSections
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Normalized sections of profinite epimorphisms

The quotient version of Ribes–Zalesskii, Proposition 2.2.2 applies to an
arbitrary continuous epimorphism. As a consequence the underlying pointed
space of a profinite extension splits as a product over its target.
-/

@[expose] public section

namespace ProCGroups.ProC

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]

/-- Every continuous epimorphism from a profinite group to a Hausdorff
group has a continuous section taking the identity to the identity. -/
theorem exists_continuousSection_of_surjective (f : G →ₜ* H)
    (hf : Function.Surjective f) :
    ∃ s : H → G, Continuous s ∧ Function.RightInverse s f ∧ s 1 = 1 := by
  obtain ⟨s, hs, hr, h₁⟩ := exists_continuousSection_quotientMk_of_isClosed
    f.toMonoidHom.ker (ContinuousMonoidHom.isClosed_ker f)
  let e := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf rfl
  refine ⟨s ∘ e.symm, hs.comp e.symm.continuous, ?_, ?_⟩
  · intro y
    exact (congrArg e (hr (e.symm y))).trans (e.apply_symm_apply y)
  · rw [Function.comp_apply, map_one]
    exact h₁

/-- On pointed spaces, a profinite epimorphism becomes projection to
the second factor of the product of its kernel and its target. -/
theorem exists_homeomorph_ker_prod (f : G →ₜ* H) (hf : Function.Surjective f) :
    ∃ e : G ≃ₜ f.toMonoidHom.ker × H, e 1 = (1, 1) ∧ ∀ g, (e g).2 = f g := by
  obtain ⟨s, hs, hr, h₁⟩ := exists_continuousSection_of_surjective f hf
  have hk (g : G) : g * (s (f g))⁻¹ ∈ f.toMonoidHom.ker := by
    change f (g * (s (f g))⁻¹) = 1
    rw [map_mul, map_inv, hr, mul_inv_cancel]
  let e : G ≃ₜ f.toMonoidHom.ker × H := {
    toFun g := (⟨_, hk g⟩, f g)
    invFun z := z.1.val * s z.2
    left_inv g := inv_mul_cancel_right _ _
    right_inv := by
      rintro ⟨k, h⟩
      have he : f (k.val * s h) = h := by
        rw [map_mul, show f k.val = 1 from k.property, hr, one_mul]
      exact Prod.ext (Subtype.ext (by
        change k.val * s h * (s (f (k.val * s h)))⁻¹ = k.val
        rw [he, mul_inv_cancel_right])) he
    continuous_toFun :=
      (continuous_id.mul (hs.comp f.continuous).inv).subtype_mk hk |>.prodMk f.continuous
    continuous_invFun :=
      (continuous_subtypeVal.comp continuous_fst).mul (hs.comp continuous_snd) }
  refine ⟨e, Prod.ext (Subtype.ext ?_) (map_one f), fun _ ↦ rfl⟩
  change (1 : G) * (s (f 1))⁻¹ = 1
  rw [map_one, h₁, inv_one, one_mul]

end ProCGroups.ProC
