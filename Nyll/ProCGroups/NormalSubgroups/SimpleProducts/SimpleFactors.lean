/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.Subproducts
public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.CoordinateFactors

/-!
# Simple normal subgroups and coordinate isomorphisms

A simple normal subgroup appearing in a product has at least one
nontrivial coordinate. Every such coordinate gives an isomorphism to
the corresponding factor.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

variable {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]

/-- The subgroup supported at i is abstractly the ith factor. -/
noncomputable def axisEquiv (S : ι → Type*) [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
    (i : ι) : supported S {i} ≃* S i := by
  classical
  refine MulEquiv.ofBijective ((Pi.evalMonoidHom S i).comp (supported S {i}).subtype)
    ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j
      exact hx
    · exact mem_supported.mp x.property j h
  intro y
  have hy : Pi.mulSingle i y ∈ supported S {i} :=
    mem_supported.mpr fun _ h ↦ Pi.mulSingle_eq_of_ne h y
  exact ⟨⟨_, hy⟩, Pi.mulSingle_eq_same i y⟩

variable {K : Subgroup (∀ i, S i)}

omit [∀ i, TopologicalSpace (S i)] in
/-- Every nontrivial subgroup has an active coordinate. -/
theorem active_nonempty [Nontrivial K] : (active K).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (1 : K)
  by_contra h
  apply hx
  exact Subtype.ext (funext fun i ↦ eq_one_of_not_active (fun hi ↦ h ⟨i, hi⟩) x.property)

omit [∀ i, TopologicalSpace (S i)] in
/-- On a simple normal subgroup an active coordinate is bijective. -/
theorem bijective_eval_of_simple [K.Normal] [IsSimpleGroup K]
    {i : ι} [IsSimpleGroup (S i)] (hi : i ∈ active K) :
    Function.Bijective ((Pi.evalMonoidHom S i).comp K.subtype) := by
  refine ⟨?_, surjective_eval_of_active hi⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (Subgroup.Normal.eq_bot_or_eq_top _).resolve_right ?_
  intro he
  obtain ⟨x, hx, hne⟩ := hi
  exact hne (show (⟨x, hx⟩ : K) ∈ ((Pi.evalMonoidHom S i).comp K.subtype).ker by
    rw [he]
    exact Subgroup.mem_top _)

/-- A simple normal subgroup projects bijectively to the one-factor
subproduct at any active coordinate. -/
theorem projectsBijectively_singleton [K.Normal] [IsSimpleGroup K]
    {i : ι} [IsSimpleGroup (S i)] (hi : i ∈ active K) : ProjectsBijectively K {i} := by
  have h := bijective_eval_of_simple hi
  refine ⟨fun x y he ↦ h.1 (congrFun he ⟨i, rfl⟩), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2 (y ⟨i, rfl⟩)
  refine ⟨x, ?_⟩
  funext j
  have hj : j = ⟨i, rfl⟩ := Subtype.ext j.property
  subst j
  exact hx

end ProCGroups.NormalSubgroups.SimpleProduct
