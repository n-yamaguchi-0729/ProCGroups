/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.StableGeneration

/-!
# Discrete torsion modules as directed unions

Every finite subset of a discrete torsion module for a compact group lies
in a finite stable subgroup. These subgroups, with the restricted actions,
form a directed system covering the module (Ribes–Zalesskii, Lemma 5.3.3(b)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Restrict an action to a stable additive subgroup. -/
@[instance_reducible]
def Stable.action {H : AddSubgroup M} (h : Stable G H) : DistribMulAction G H where
  smul g x := ⟨g • x.val, h g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g k x := Subtype.ext (mul_smul g k x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

/-- The action on a stable subgroup is continuous. -/
theorem Stable.continuous_action [TopologicalSpace G] [TopologicalSpace M]
    [ContinuousSMul G M] {H : AddSubgroup M} (h : Stable G H) :
    letI := h.action
    ContinuousSMul G H := by
  let _ := h.action
  exact ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

variable (G) [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul G M]

/-- Every finitely generated submodule of a discrete torsion group module
is finite. -/
theorem finite_span (h : IsAddTorsion M) {S : Set M} (hs : S.Finite) :
    Finite (span G S) := by
  have := (AddGroup.fg_iff_addSubgroup_fg _).mpr (span_fg G hs)
  exact AddCommGroup.finite_of_fg_isAddTorsion _ (h.addSubgroup _)

/-- Every finite set lies in a finite stable subgroup. -/
theorem exists_finite_stable (h : IsAddTorsion M) {S : Set M} (hs : S.Finite) :
    ∃ H : AddSubgroup M, Stable G H ∧ Finite H ∧ S ⊆ H :=
  ⟨span G S, stable_span G S, finite_span G h hs, subset_span G S⟩

/-- Discrete torsion modules are unions of finite group submodules. -/
theorem iUnion_finite_stable (h : IsAddTorsion M) :
    (⋃ H : {H : AddSubgroup M // Stable G H ∧ Finite H}, (H.val : Set M)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨H, hs, hf, hx⟩ := exists_finite_stable G h (Set.finite_singleton x)
  exact Set.mem_iUnion.mpr ⟨⟨H, hs, hf⟩, hx rfl⟩

/-- The finite group submodules form a directed family under inclusion. -/
theorem directed_finite_stable (h : IsAddTorsion M) :
    Directed (· ≤ ·) (fun H : {H : AddSubgroup M // Stable G H ∧ Finite H} ↦ H.val) := by
  rintro ⟨H, _, hH⟩ ⟨K, _, hK⟩
  obtain ⟨L, hs, hf, hl⟩ := exists_finite_stable G h
    ((Set.toFinite (H : Set M)).union (Set.toFinite (K : Set M)))
  exact ⟨⟨L, hs, hf⟩, fun _ hx ↦ hl (Or.inl hx), fun _ hx ↦ hl (Or.inr hx)⟩

end GroupModule

end CompletedGroupAlgebra
