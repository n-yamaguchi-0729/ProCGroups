/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.QuotientFamilies

/-!
# Simple quotient kernels

The S-residual of a profinite group is the intersection of kernels of
its continuous epimorphisms to S. We index these maps by their kernels
so that the index set belongs to the same universe as the source.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

universe u v

variable (S : Type v) (G : Type u) [Group S] [Group G] [TopologicalSpace S] [TopologicalSpace G]

/-- The family of kernels of continuous epimorphisms onto a fixed group S. -/
def simpleKernels : Set (Subgroup G) :=
  {K | ∃ f : G →ₜ* S, Function.Surjective f ∧ f.toMonoidHom.ker = K}

/-- **Ribes–Zalesskii, §8.2.** The subgroup M_S(G), an intersection
over all continuous quotient maps to S. -/
def simpleResidual : Subgroup G := sInf (simpleKernels S G)

/-- This intersection is a normal subgroup. -/
instance simpleResidual_normal : (simpleResidual S G).Normal := by
  apply sInf_normal_of_forall_normal
  rintro _ ⟨f, _, rfl⟩
  infer_instance

/-- The S-residual is closed for Hausdorff S. -/
instance simpleResidual_isClosed [T1Space S] : IsClosed (simpleResidual S G : Set G) := by
  rw [simpleResidual, Subgroup.coe_sInf]
  refine isClosed_iInter fun K ↦ isClosed_iInter ?_
  rintro ⟨f, _, rfl⟩
  exact ContinuousMonoidHom.isClosed_ker _

variable {S G}

/-- A quotient map for each kernel, chosen once. -/
noncomputable def simpleProjection (K : simpleKernels S G) : G →ₜ* S :=
  Classical.choose K.property

/-- The chosen quotient map is surjective. -/
theorem simpleProjection_surjective (K : simpleKernels S G) :
    Function.Surjective (simpleProjection K) :=
  (Classical.choose_spec K.property).1

/-- The chosen quotient map has the prescribed kernel. -/
theorem ker_simpleProjection (K : simpleKernels S G) :
    (simpleProjection K).toMonoidHom.ker = K.val :=
  (Classical.choose_spec K.property).2

/-- For discrete S, the relevant kernels are open. -/
theorem isOpen_of_mem_simpleKernels [DiscreteTopology S] {K : Subgroup G}
    (h : K ∈ simpleKernels S G) : IsOpen (K : Set G) := by
  obtain ⟨f, _, rfl⟩ := h
  exact (isOpen_discrete {1}).preimage f.continuous

/-- Equivalence with the definition via closed normal subgroups whose
quotient is isomorphic to S. -/
theorem mem_simpleKernels_iff [Finite S] [DiscreteTopology S] [CompactSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} [K.Normal] :
    K ∈ simpleKernels S G ↔ IsClosed (K : Set G) ∧ Nonempty (G ⧸ K ≃* S) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨ContinuousMonoidHom.isClosed_ker _,
      ⟨QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf⟩⟩
  · rintro ⟨hc, ⟨e⟩⟩
    have : Finite (G ⧸ K) := Finite.of_injective e e.injective
    have ho := subgroup_isOpen_iff_isClosed_finite_quotient.mpr ⟨hc, inferInstance⟩
    have := QuotientGroup.discreteTopology ho
    let f : G →ₜ* S := ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),
      (continuous_of_discreteTopology (f := e)).comp QuotientGroup.continuous_mk⟩
    exact ⟨f, e.surjective.comp (QuotientGroup.mk'_surjective K),
      (MonoidHom.ker_comp_of_injective _ e.toMonoidHom e.injective).trans
        (QuotientGroup.ker_mk' K)⟩

/-- An element of the S-residual is killed by every continuous
epimorphism to S, and this characterizes the residual. -/
theorem mem_simpleResidual_iff {x : G} :
    x ∈ simpleResidual S G ↔ ∀ f : G →ₜ* S, Function.Surjective f → f x = 1 := by
  rw [simpleResidual, Subgroup.mem_sInf]
  refine ⟨fun h f hf ↦ h _ ⟨f, hf, rfl⟩, ?_⟩
  rintro h _ ⟨f, hf, rfl⟩
  exact h f hf

/-- The product of the chosen maps has kernel M_S(G). -/
theorem ker_joint_simpleProjection :
    (jointHom (simpleProjection (S := S) (G := G))).toMonoidHom.ker = simpleResidual S G := by
  ext x
  rw [mem_ker_jointHom, simpleResidual, Subgroup.mem_sInf]
  have he (K : simpleKernels S G) : simpleProjection K x = 1 ↔ x ∈ K.val := by
    change x ∈ (simpleProjection K).toMonoidHom.ker ↔ _
    rw [ker_simpleProjection]
  exact ⟨fun h K hk ↦ (he ⟨K, hk⟩).mp (h _), fun h K ↦ (he K).mpr (h K K.property)⟩

end ProCGroups.NormalSubgroups
