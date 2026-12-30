/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.FiniteSeparation

/-!
# Detecting and transporting residuality

For formations one must keep track of surjectivity of separating maps.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G H : Type u} [Group G] [Group H]

/-- Residuality is equivalent to the existence of enough separating
epimorphisms onto members of the class. -/
theorem isResiduallyC_iff_forall_epimorphism :
    hC.quotients.IsResiduallyC (G := G) ↔
      ∀ x : G, x ≠ 1 → ∃ (Q : Type u) (_ : Group Q), C Q ∧
        ∃ f : G →* Q, Function.Surjective f ∧ f x ≠ 1 := by
  constructor
  · intro h x hx
    obtain ⟨N, hn, _, hm⟩ := hC.quotients.exists_openKernel_not_mem_of_isResiduallyC h hx
    exact ⟨_, _, hn.choose_spec, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N,
      fun he ↦ hm ((QuotientGroup.eq_one_iff _).mp he)⟩
  · intro h
    rw [← injective_canonicalHom_iff, injective_iff_map_eq_one]
    intro x hx
    by_contra hn
    obtain ⟨Q, _, hQ, f, hf, he⟩ := h x hn
    have hk := C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm hQ
    exact he ((canonicalHom_eq_one_iff hC).mp hx f.ker ⟨inferInstance, hk⟩)

/-- Transport residuality to an isomorphic group. -/
theorem isResiduallyC_of_mulEquiv (e : G ≃* H)
    (h : hC.quotients.IsResiduallyC (G := H)) : hC.quotients.IsResiduallyC (G := G) := by
  rw [isResiduallyC_iff_forall_epimorphism] at h ⊢
  intro x hx
  obtain ⟨Q, _, hQ, f, hf, he⟩ := h (e x) (fun he ↦ hx (e.injective (he.trans (map_one e).symm)))
  exact ⟨Q, _, hQ, f.comp e.toMonoidHom, hf.comp e.surjective, he⟩

/-- Inclusion of finite group classes preserves residuality. -/
theorem isResiduallyC_mono {D : FiniteGroupClass.{u}} (hD : D.Formation)
    (hCD : ∀ {Q : Type u} [Group Q], C Q → D Q)
    (h : hC.quotients.IsResiduallyC (G := G)) : hD.quotients.IsResiduallyC (G := G) := by
  rw [isResiduallyC_iff_forall_epimorphism] at h ⊢
  intro x hx
  obtain ⟨Q, _, hQ, h⟩ := h x hx
  exact ⟨Q, _, hCD hQ, h⟩

/-- A subgroup of a residually `C` group is residually `C` if `C`
is closed under subgroups. -/
theorem isResiduallyC_of_injective (hS : C.SubgroupClosed) (i : G →* H)
    (hi : Function.Injective i) (h : hC.quotients.IsResiduallyC (G := H)) :
    hC.quotients.IsResiduallyC (G := G) := by
  rw [isResiduallyC_iff_forall_epimorphism] at h ⊢
  intro x hx
  obtain ⟨Q, _, hQ, f, hf, he⟩ := h (i x) (fun he ↦ hx (hi (he.trans (map_one i).symm)))
  let g := f.comp i
  exact ⟨g.range, _, hS _ hQ, g.rangeRestrict, g.rangeRestrict_surjective,
    fun h ↦ he (congrArg Subtype.val h)⟩

end ProCGroups.Completion
