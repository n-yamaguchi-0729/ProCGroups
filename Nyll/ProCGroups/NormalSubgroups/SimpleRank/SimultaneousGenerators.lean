/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.FreeQuotients

/-!
# Simultaneous generators in nonabelian simple quotients

When S is nonabelian simple, distinct S-quotient kernels are independent.
One group element can therefore be chosen to survive in all these
quotients. For a finitely generated group there are only finitely many
such kernels.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open Generation
open scoped Cardinal

variable (S : Type*) [Group S] [TopologicalSpace S] [T2Space S]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A homomorphism to S is determined on a finite generating set.
In particular, only finitely many kernels can occur. -/
theorem finite_simpleKernels_of_generators [Finite S] {X : Type*} [Finite X] {ι : X → G}
    (hg : TopologicallyGenerates (Set.range ι)) : Finite (simpleKernels S G) := by
  let v : simpleKernels S G → X → S := fun K x ↦ simpleProjection K (ι x)
  refine Finite.of_injective v ?_
  intro A B h
  have he : simpleProjection A = simpleProjection B := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hg
    rintro _ ⟨x, rfl⟩
    exact congrFun h x
  apply Subtype.ext
  rw [← ker_simpleProjection A, ← ker_simpleProjection B, he]

variable [CompactSpace G]

/-- A finitely generated profinite group has finite S-rank. -/
theorem simpleRank_lt_aleph0_of_generators [Finite S] {X : Type*} [Finite X] {ι : X → G}
    (hg : TopologicallyGenerates (Set.range ι)) : simpleRank S G < ℵ₀ := by
  have := finite_simpleKernels_of_generators S hg
  exact Cardinal.mk_lt_aleph0 (simpleBasis S G)

/-- In the nonabelian simple case an element can be chosen outside
every S-quotient kernel simultaneously. -/
theorem exists_outside_simpleKernels [IsSimpleGroup S] (hn : IsNoncommutativeGroup S)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    ∃ x : G, ∀ K : simpleKernels S G, x ∉ K.val := by
  have hi : Function.Injective fun K : simpleKernels S G ↦
      (simpleProjection K).toMonoidHom.ker := by
    intro A B he
    change (simpleProjection A).toMonoidHom.ker = (simpleProjection B).toMonoidHom.ker at he
    rw [ker_simpleProjection, ker_simpleProjection] at he
    exact Subtype.ext he
  obtain ⟨a, ha⟩ := exists_ne (1 : S)
  obtain ⟨x, hx⟩ := surjective_jointHom_of_noncommutative simpleProjection_surjective
    (fun _ ↦ hn) hi (fun _ ↦ a)
  refine ⟨x, fun K hK ↦ ?_⟩
  rw [← ker_simpleProjection K] at hK
  exact ha ((congrFun hx K).symm.trans hK)

end ProCGroups.NormalSubgroups
