/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Construction
public import Nyll.ProCGroups.Completion.FormationTopology

/-!
# Finite quotients of the canonical pro-C completion

The residual quotient construction gives a dense map for every formation.
When the finite quotient itself belongs to the formation, the lift of its
projection kills the residual core without requiring subgroup closure.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) (G : Type u) [Group G]

/-- The canonical homomorphism from an abstract group, before a
topology is chosen on the source. -/
def canonicalHom : G →* proCCompletion C hC G :=
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  (proCCompletionMap C hC G).toMonoidHom

/-- The image of the abstract group is dense for every formation. -/
theorem denseRange_canonicalHom : DenseRange (canonicalHom hC G) := by
  let P := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
  let R := proCResidualCore C P
  have hd := (QuotientGroup.mk'_surjective R).denseRange.comp
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of G)) continuous_quotient_mk'
  exact hd

variable {G} {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]

/-- A surjection to a finite discrete group in `C` extends uniquely
to a continuous surjection on the pro-`C` completion. -/
theorem existsUnique_lift_of_surjective (hQ : C Q) (f : G →* Q) (hf : Function.Surjective f) :
    ∃! F : proCCompletion C hC G →ₜ* Q,
      Function.Surjective F ∧ ∀ x : G, F (canonicalHom hC G x) = f x := by
  have : Finite Q := C.finite hQ
  let P := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
  let R := proCResidualCore C P
  let φ : P →ₜ* Q :=
    (ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.of Q) (GrpCat.ofHom f)).hom
  have hφ (x : G) : φ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) x) = f x :=
    CategoryTheory.ConcreteCategory.congr_hom
      (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := ProfiniteGrp.of Q) (GrpCat.ofHom f)) x
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨_, hφ x⟩
  have hker : R ≤ φ.toMonoidHom.ker := by
    apply proCResidualCore_le_of_proCQuotient _ (ContinuousMonoidHom.isClosed_ker φ)
    have : DiscreteTopology (P ⧸ φ.toMonoidHom.ker) :=
      QuotientGroup.discreteTopology (openNormalSubgroup_isOpen (OpenNormalSubgroup.ker φ))
    exact HasOpenNormalBasisInClass.of_finite_discrete_mem
      (C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective φ.toMonoidHom hs).symm hQ)
  let F : proCCompletion C hC G →ₜ* Q :=
    ⟨QuotientGroup.lift R φ.toMonoidHom hker,
      (QuotientGroup.isQuotientMap_mk R).continuous_iff.mpr φ.continuous⟩
  have he (x : G) : F (canonicalHom hC G x) = f x := hφ x
  refine ⟨F, ⟨?_, he⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨_, he x⟩
  · intro ψ hψ
    apply DFunLike.ext
    exact congrFun ((denseRange_canonicalHom hC G).equalizer ψ.continuous F.continuous
      (funext fun x ↦ (hψ.2 x).trans (he x).symm))

/-- Finite continuous quotients of the pro-`C` completion are exactly
the finite quotients of the abstract source that belong to `C`. -/
theorem exists_surjective_iff :
    (∃ F : proCCompletion C hC G →ₜ* Q, Function.Surjective F) ↔
      C Q ∧ ∃ f : G →* Q, Function.Surjective f := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective F.toMonoidHom hF)
      (HasOpenNormalBasisInClass.quotient_mem hC (proCCompletion C hC G).property
        (OpenNormalSubgroup.ker F)), F.toMonoidHom.comp (canonicalHom hC G), ?_⟩
    exact denseRange_discrete.mp
      (hF.denseRange.comp (denseRange_canonicalHom hC G) F.continuous)
  · rintro ⟨hQ, f, hf⟩
    obtain ⟨F, ⟨hs, _⟩, _⟩ := existsUnique_lift_of_surjective hC hQ f hf
    exact ⟨F, hs⟩

end ProCGroups.Completion
