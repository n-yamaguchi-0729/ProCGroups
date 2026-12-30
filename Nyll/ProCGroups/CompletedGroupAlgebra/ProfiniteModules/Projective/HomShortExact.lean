/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.HomLeftExact
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.Definitions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Short exact sequences on continuous Hom spaces

The two notions below record injectivity, exactness in the middle and
surjectivity for the induced continuous additive homomorphisms. This lets
one apply the lifting and extension properties to any topological module
sequence with the appropriate embedding or quotient topology.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]
variable (M : Type*) [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {i : C →L[R] B} {p : B →L[R] A}

section Covariant

variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [IsTopologicalAddGroup C]

/-- Short exactness after applying continuous Hom from a fixed module. -/
def PostExact (i : C →L[R] B) (p : B →L[R] A) : Prop :=
  Function.Injective (postcomp M i) ∧
    Function.Exact (postcomp M i) (postcomp M p) ∧ Function.Surjective (postcomp M p)

/-- Lifting the last map yields short exactness on Hom from a fixed module. -/
theorem postExact_of_lifting (hi : Topology.IsEmbedding i) (he : Function.Exact i p)
    (hp : Function.Surjective p) (h : HasModuleLifting R M A B) : PostExact M i p := by
  refine ⟨postcomp_injective M hi.injective, postcomp_exact M hi he, fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := h p hp f.toMap
  exact ⟨ofMap g, ext fun x ↦ DFunLike.congr_fun hg x⟩

omit [IsTopologicalAddGroup C] in
/-- Surjectivity at the right of the Hom sequence for the kernel
sequence is enough to recover the lifting property. -/
theorem lifting_of_postExact
    (h : ∀ p : B →L[R] A, Function.Surjective p →
      PostExact M (LinearMap.ker p.toLinearMap).subtypeL p) : HasModuleLifting R M A B := by
  intro p hp f
  obtain ⟨g, hg⟩ := (h p hp).2.2 (ofMap f)
  exact ⟨g.toMap, ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hg x⟩

end Covariant

variable [IsTopologicalAddGroup M]

/-- Short exactness after applying continuous Hom into a fixed module. -/
def PreExact (i : C →L[R] B) (p : B →L[R] A) : Prop :=
  Function.Injective (precomp M p) ∧
    Function.Exact (precomp M p) (precomp M i) ∧ Function.Surjective (precomp M i)

/-- Extending across the first map yields short exactness on Hom into a
fixed module. -/
theorem preExact_of_extension (hi : Function.Injective i) (he : Function.Exact i p)
    (hp : Topology.IsQuotientMap p) (h : HasModuleExtension R M C B) : PreExact M i p := by
  refine ⟨precomp_injective M hp.surjective, precomp_exact M hp he, fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := h i hi f.toMap
  exact ⟨ofMap g, ext fun x ↦ DFunLike.congr_fun hg x⟩

/-- Surjectivity at the right of the Hom sequence for the cokernel
sequence suffices to recover the extension property. -/
theorem extension_of_preExact
    (h : ∀ i : C →L[R] B, Function.Injective i →
      PreExact M i (LinearMap.range i.toLinearMap).mkQL) : HasModuleExtension R M C B := by
  intro i hi f
  obtain ⟨g, hg⟩ := (h i hi).2.2 (ofMap f)
  exact ⟨g.toMap, ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hg x⟩

end CompactOpenHom

end CompletedGroupAlgebra
