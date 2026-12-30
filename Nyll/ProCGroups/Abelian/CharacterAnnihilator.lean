/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.RationalSeparation

/-!
# Annihilators of subgroups under the evaluation pairing
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  {H K : Subgroup G} {S T : Subgroup (PontryaginDual G)}

/-- The subgroup of all continuous circle characters that are trivial on `H`. -/
def annihilator (H : Subgroup G) : Subgroup (PontryaginDual G) where
  carrier := {χ | ∀ x ∈ H, χ x = 1}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := by
    intro χ ψ hχ hψ x hx
    change χ x * ψ x = 1
    rw [hχ x hx, hψ x hx, one_mul]
  inv_mem' := by
    intro χ hχ x hx
    change (χ x)⁻¹ = 1
    rw [hχ x hx, inv_one]

/-- The common kernel of a subgroup of continuous characters. -/
def preannihilator (S : Subgroup (PontryaginDual G)) : Subgroup G :=
  ⨅ χ : S, χ.val.toMonoidHom.ker

/-- Membership in an annihilator is equivalent to containing the subgroup
in the kernel. -/
theorem mem_annihilator {χ : PontryaginDual G} :
    χ ∈ annihilator H ↔ H ≤ χ.toMonoidHom.ker :=
  ⟨fun h {_} hx ↦ h _ hx, fun h _ hx ↦ h hx⟩

/-- Membership in the common kernel can be checked by evaluation. -/
theorem mem_preannihilator {x : G} :
    x ∈ preannihilator S ↔ ∀ χ ∈ S, χ x = 1 := by
  rw [preannihilator, Subgroup.mem_iInf]
  exact ⟨fun h χ hχ ↦ h ⟨χ, hχ⟩, fun h χ ↦ h χ.val χ.property⟩

/-- The two annihilator operations reverse inclusions and are adjoint. -/
theorem le_annihilator_iff : S ≤ annihilator H ↔ H ≤ preannihilator S :=
  ⟨fun h _ hx ↦ mem_preannihilator.mpr fun _ hχ ↦ mem_annihilator.mp (h hχ) hx,
    fun h _ hχ ↦ mem_annihilator.mpr fun _ hx ↦ mem_preannihilator.mp (h hx) _ hχ⟩

/-- Annihilators are closed for the compact-open topology. -/
theorem isClosed_annihilator (H : Subgroup G) :
    IsClosed (annihilator H : Set (PontryaginDual G)) := by
  have he : (annihilator H : Set (PontryaginDual G)) =
      ⋂ x : H, {χ : PontryaginDual G | χ x.val = 1} := by
    ext χ
    rw [Set.mem_iInter]
    exact ⟨fun h x ↦ h x.val x.property, fun h x hx ↦ h ⟨x, hx⟩⟩
  rw [he]
  exact isClosed_iInter fun x ↦ isClosed_eq
    (continuous_eval_const (F := G →ₜ* Circle) x.val) continuous_const

/-- The common kernel is closed. -/
theorem isClosed_preannihilator (S : Subgroup (PontryaginDual G)) :
    IsClosed (preannihilator S : Set G) := by
  rw [preannihilator, Subgroup.coe_iInf]
  exact isClosed_iInter fun χ ↦ ContinuousMonoidHom.isClosed_ker χ.val

/-- **Ribes–Zalesskii, Proposition 2.9.10(a).** Annihilating a product of
subgroups amounts to annihilating both subgroups. -/
theorem annihilator_sup (H K : Subgroup G) :
    annihilator (H ⊔ K) = annihilator H ⊓ annihilator K := by
  ext χ
  rw [Subgroup.mem_inf, mem_annihilator, mem_annihilator, mem_annihilator, sup_le_iff]

/-- A product of groups of characters has common kernel the intersection. -/
theorem preannihilator_sup (S T : Subgroup (PontryaginDual G)) :
    preannihilator (S ⊔ T) = preannihilator S ⊓ preannihilator T := by
  apply eq_of_forall_le_iff
  intro H
  rw [le_inf_iff, ← le_annihilator_iff, ← le_annihilator_iff, ← le_annihilator_iff, sup_le_iff]

/-- **Ribes–Zalesskii, Corollary 2.9.8 and Proposition 2.9.9.** A closed subgroup
is its own double annihilator under the evaluation pairing. -/
theorem preannihilator_annihilator [NonarchimedeanGroup G] (hH : IsClosed (H : Set G)) :
    preannihilator (annihilator H) = H := by
  refine le_antisymm ?_ (le_annihilator_iff.mp le_rfl)
  intro x hx
  by_contra hn
  obtain ⟨χ, hk, hχ⟩ := exists_circle_character_not_one hH hn
  exact hχ (mem_preannihilator.mp hx χ (mem_annihilator.mpr hk))

/-- In the nonarchimedean case taking annihilators detects containment
in a closed subgroup. -/
theorem annihilator_le_iff [NonarchimedeanGroup G] (hH : IsClosed (H : Set G)) :
    annihilator H ≤ annihilator K ↔ K ≤ H := by
  rw [le_annihilator_iff, preannihilator_annihilator hH]

end ProCGroups.Duality
