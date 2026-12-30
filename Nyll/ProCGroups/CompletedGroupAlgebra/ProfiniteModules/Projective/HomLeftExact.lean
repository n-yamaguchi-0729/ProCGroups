/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomComposition
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Left exactness of continuous Hom

An embedding suffices for the covariant sequence. A quotient map suffices
for the contravariant sequence. Both hypotheses hold for short exact
sequences in either the discrete or the profinite category.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]
variable (M : Type*) [AddCommGroup M] [Module R M] [TopologicalSpace M]

section Covariant

variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [IsTopologicalAddGroup C]

omit [IsTopologicalAddGroup A] in
/-- Postcomposition by an injection is injective. -/
theorem postcomp_injective {i : C →L[R] B} (hi : Function.Injective i) :
    Function.Injective (postcomp M i) :=
  fun _ _ he ↦ ext fun x ↦ hi (DFunLike.congr_fun he x)

/-- Continuous Hom from a fixed module is left exact for an embedding. -/
theorem postcomp_exact {i : C →L[R] B} {p : B →L[R] A}
    (hi : Topology.IsEmbedding i) (he : Function.Exact i p) :
    Function.Exact (postcomp M i) (postcomp M p) := by
  intro f
  constructor
  · intro hf
    have hr : ∀ x, f x ∈ LinearMap.range i.toLinearMap :=
      fun x ↦ (he _).mp (DFunLike.congr_fun hf x)
    let e := LinearEquiv.ofInjective i.toLinearMap hi.injective
    let g := e.symm.toLinearMap.comp (f.toMap.toLinearMap.codRestrict _ hr)
    have hg : ∀ x, i (g x) = f x :=
      fun x ↦ congrArg Subtype.val (e.apply_symm_apply ⟨f x, hr x⟩)
    have hc : Continuous g := hi.continuous_iff.mpr (f.continuous.congr fun x ↦ (hg x).symm)
    exact ⟨ofMap ⟨g, hc⟩, ext hg⟩
  · rintro ⟨g, rfl⟩
    exact ext fun x ↦ he.apply_apply_eq_zero (g x)

end Covariant

variable [IsTopologicalAddGroup M]

/-- Precomposition by a surjection is injective. -/
theorem precomp_injective {p : B →L[R] A} (hp : Function.Surjective p) :
    Function.Injective (precomp M p) := by
  intro f g he
  apply ext
  intro x
  obtain ⟨y, rfl⟩ := hp x
  exact DFunLike.congr_fun he y

/-- Continuous Hom to a fixed module is left exact for a quotient map. -/
theorem precomp_exact {i : C →L[R] B} {p : B →L[R] A}
    (hp : Topology.IsQuotientMap p) (he : Function.Exact i p) :
    Function.Exact (precomp M p) (precomp M i) := by
  intro f
  constructor
  · intro hf
    have hk : LinearMap.ker p.toLinearMap ≤ LinearMap.ker f.toMap.toLinearMap := by
      intro b hb
      obtain ⟨c, rfl⟩ := (he b).mp hb
      exact DFunLike.congr_fun hf c
    let g := p.toLinearMap.liftOfSurjective hp.surjective ⟨f.toMap.toLinearMap, hk⟩
    have hg : ∀ x, g (p x) = f x :=
      fun _ ↦ LinearMap.equivOfSurjective_apply hp.surjective hk
    have hc : Continuous g := hp.continuous_iff.mpr (f.continuous.congr fun x ↦ (hg x).symm)
    exact ⟨ofMap ⟨g, hc⟩, ext hg⟩
  · rintro ⟨g, rfl⟩
    exact ext fun x ↦ (congrArg g (he.apply_apply_eq_zero x)).trans (map_zero g)

end CompactOpenHom

end CompletedGroupAlgebra
