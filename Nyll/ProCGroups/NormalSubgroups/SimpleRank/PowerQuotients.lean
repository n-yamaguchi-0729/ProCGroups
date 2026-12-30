/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Basis

/-!
# Epimorphisms to powers of a simple group

The S-rank of G is the largest number of coordinates in a quotient
of G isomorphic to a power of S. The embedding formulation permits
targets with index sets of any size.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open scoped Cardinal

universe u v w

variable {S : Type v} [Group S] [TopologicalSpace S]
  {I : Type w} {G : Type u} [Group G] [TopologicalSpace G]

/-- Every epimorphism to a power of S kills the S-residual. -/
theorem simpleResidual_le_ker_of_power (f : G →ₜ* (I → S)) (hf : Function.Surjective f) :
    simpleResidual S G ≤ f.toMonoidHom.ker := by
  intro x hx
  apply funext
  intro i
  let π := SimpleProduct.coord (fun _ : I ↦ S) i
  have hπ : Function.Surjective π := SimpleProduct.coord_surjective _ _
  exact mem_simpleResidual_iff.mp hx (π.comp f) (hπ.comp hf)

/-- An epimorphism descends to any quotient by a normal subgroup inside
the kernel, retaining continuity and surjectivity. -/
theorem exists_surjective_quotient_lift {H : Type*} [Group H] [TopologicalSpace H]
    (f : G →ₜ* H) (hf : Function.Surjective f) {N : Subgroup G} [N.Normal]
    (hN : N ≤ f.toMonoidHom.ker) :
    ∃ g : G ⧸ N →ₜ* H, Function.Surjective g ∧ ∀ x, g (QuotientGroup.mk' N x) = f x := by
  let g := QuotientGroup.lift N f.toMonoidHom hN
  have hc : Continuous g := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr f.continuous
  exact ⟨⟨g, hc⟩, QuotientGroup.lift_surjective_of_surjective _ _ hf hN, fun _ ↦ rfl⟩

variable [DiscreteTopology S] [Finite S] [IsSimpleGroup S]

/-- A quotient between powers of a finite simple group cannot increase the
number of factors. -/
theorem embedding_of_surjective_powers {J : Type*} (f : (I → S) →ₜ* (J → S))
    (hf : Function.Surjective f) : Nonempty (J ↪ I) := by
  have hc := ContinuousMonoidHom.isClosed_ker f
  obtain ⟨t, _, ⟨a⟩⟩ := (SimpleProduct.closed_normal_decomposition hc).1
  let b := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf rfl
  obtain ⟨e⟩ := SimpleProduct.index_equiv (b.symm.trans a)
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _)⟩

variable [CompactSpace G]

/-- The basis is large enough to index every power of S occurring as a
continuous quotient of G. -/
theorem exists_surjective_power_iff_embedding :
    (∃ f : G →ₜ* (I → S), Function.Surjective f) ↔ Nonempty (I ↪ simpleBasis S G) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, _⟩ :=
      exists_surjective_quotient_lift f hf (simpleResidual_le_ker_of_power f hf)
    let e := (simpleResidualQuotientEquiv S G).symm
    exact embedding_of_surjective_powers (g.comp ⟨e.toMonoidHom, e.continuous⟩)
      (hg.comp e.surjective)
  · rintro ⟨e⟩
    let π : (simpleBasis S G → S) →ₜ* (I → S) :=
      jointHom fun i ↦ SimpleProduct.coord _ (e i)
    have hπ : Function.Surjective π := by
      intro y
      exact ⟨Function.extend e y 1, funext fun i ↦ e.injective.extend_apply _ _ _⟩
    exact ⟨π.comp (simplePowerProjection S G),
      hπ.comp (simplePowerProjection_surjective S G)⟩

/-- The cardinal comparison form of the power quotient criterion. -/
theorem exists_surjective_power_iff {J : Type u} :
    (∃ f : G →ₜ* (J → S), Function.Surjective f) ↔ #J ≤ simpleRank S G :=
  exists_surjective_power_iff_embedding.trans (Cardinal.le_def _ _).symm

end ProCGroups.NormalSubgroups
