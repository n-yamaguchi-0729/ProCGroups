/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDirectLimit

/-!
# Lifting finite modules to stages

A linear map from a finite module to a direct limit of discrete modules
over a compact ring lifts linearly at a single stage. This supplies the
finite lifting step in Ribes–Zalesskii, Lemma 5.1.4(a).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ModuleDirectLimit

variable {R I : Type*} [Ring R] [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  (g : ∀ i j : I, i ≤ j → B i →ₗ[R] B j) [DirectedSystem B (g · · ·)]

variable [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
  [∀ i, IsTopologicalAddGroup (B i)] [TopologicalSpace R] [∀ i, ContinuousSMul R (B i)]

omit [∀ i, IsTopologicalAddGroup (B i)] in
/-- The action of a topological ring on a direct limit of discrete modules,
equipped with the discrete topology, is continuous. -/
theorem continuousSMul_directLimit [TopologicalSpace (DirectLimit B g)]
    [DiscreteTopology (DirectLimit B g)] :
    ContinuousSMul R (DirectLimit B g) := by
  constructor
  apply continuous_prod_of_discrete_right.mpr
  intro x
  obtain ⟨i, y, rfl⟩ := exists_representative g x
  have he : (fun r : R ↦ r • stage g i y) = (fun r : R ↦ stage g i (r • y)) :=
    funext fun r ↦ (map_smul (stage g i) r y).symm
  change Continuous (fun r : R ↦ r • stage g i y)
  rw [he]
  exact (continuous_of_discreteTopology (f := stage g i)).comp (continuous_id.smul continuous_const)

variable [CompactSpace R]

/-- A linear map from any finite module into the direct limit is represented
by a linear map into one of the stages. -/
theorem exists_linear_lift {F : Type*} [AddCommMonoid F] [Module R F] [Finite F]
    (f : F →ₗ[R] DirectLimit B g) :
    ∃ i, ∃ t : F →ₗ[R] B i, ∀ x, stage g i (t x) = f x := by
  obtain ⟨i, s, hs⟩ := exists_common_representatives g f
  obtain ⟨D, hD, hsub⟩ := exists_finite_submodule_containing R (Set.finite_range s)
  have hd (x : F) : s x ∈ D := hsub (Set.mem_range_self x)
  obtain ⟨j, h, he⟩ := exists_transition_respecting g D
  have ha (x y : F) : g i j h (s (x + y)) = g i j h (s x) + g i j h (s y) := by
    rw [← map_add]
    apply he _ (hd _) _ (D.add_mem (hd x) (hd y))
    rw [map_add, hs, hs, hs, map_add]
  have hm (r : R) (x : F) : g i j h (s (r • x)) = r • g i j h (s x) := by
    rw [← map_smul]
    apply he _ (hd _) _ (D.smul_mem r (hd x))
    rw [map_smul, hs, hs, map_smul]
  exact ⟨j, { toFun := fun x ↦ g i j h (s x), map_add' := ha, map_smul' := hm },
    fun x ↦ (stage_transition g h (s x)).trans (hs x)⟩

/-- Each finite submodule of the direct limit lifts isomorphically to a
submodule of every sufficiently late stage. -/
theorem exists_eventual_embedding (C : Submodule R (DirectLimit B g)) [Finite C] :
    ∃ i, ∀ j, i ≤ j → ∃ t : C →ₗ[R] B j, Function.Injective t ∧
      ∀ x, stage g j (t x) = x.val := by
  obtain ⟨i, t, ht⟩ := exists_linear_lift g (F := C) C.subtype
  refine ⟨i, fun j h ↦ ?_⟩
  let e := (g i j h).comp t
  have he (x : C) : stage g j (e x) = x.val := (stage_transition g h (t x)).trans (ht x)
  refine ⟨e, fun x y hxy ↦ Subtype.ext ?_, he⟩
  rw [← he x, ← he y, hxy]

end ModuleDirectLimit

end CompletedGroupAlgebra
