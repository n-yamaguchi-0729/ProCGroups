/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationCriterion
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-! # Transport of mixed specialization kernels -/

@[expose] public section

open ProCGroups.Abelian

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- The finite specialization criterion is invariant under a change of
the geometric source by a continuous group isomorphism. -/
theorem finiteSpecializationFactorCriterion_comp_equiv
    {X X' Y : Type u}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group X'] [TopologicalSpace X'] [IsTopologicalGroup X']
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (sp : X' →ₜ* Y) (e : X ≃ₜ* X') (hc : FiniteSpecializationFactorCriterion sp) :
    FiniteSpecializationFactorCriterion
      (sp.comp (ContinuousMonoidHom.toContinuousMonoidHom e)) := by
  intro Q _ _ _ _ _ f hf
  let E := TopologicalAbelianization.congr e
  let e' := ContinuousMonoidHom.toContinuousMonoidHom e
  let q := f.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  have hab (v : TopologicalAbelianization X) :
      TopologicalAbelianization.map (sp.comp e') v = TopologicalAbelianization.map sp (E v) := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk X v
    rfl
  have hq (x : X) : q (e x) = f x := by
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  have hqab (v : TopologicalAbelianization X) :
      TopologicalAbelianization.map q (E v) = TopologicalAbelianization.map f v := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk X v
    exact congrArg (TopologicalAbelianization.mk Q) (hq x)
  constructor
  · rintro ⟨g, hg⟩
    rw [← hg, TopologicalAbelianization.map_comp g (sp.comp e')]
    intro v hv
    change TopologicalAbelianization.map g (TopologicalAbelianization.map (sp.comp e') v) = 1
    rw [show TopologicalAbelianization.map (sp.comp e') v = 1 from hv, map_one]
  · intro h
    have h' : (TopologicalAbelianization.map sp).ker ≤ (TopologicalAbelianization.map q).ker := by
      intro v hv
      obtain ⟨w, rfl⟩ := E.surjective v
      change TopologicalAbelianization.map q (E w) = 1
      rw [hqab]
      exact h (show TopologicalAbelianization.map (sp.comp e') w = 1 from (hab w).trans hv)
    obtain ⟨g, hg⟩ := (hc Q q (hf.comp e.symm.surjective)).2 h'
    refine ⟨g, ContinuousMonoidHom.ext fun x => ?_⟩
    exact (DFunLike.congr_fun hg (e x)).trans (hq x)

variable {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H']
  [T2Space G] [T2Space H] [T2Space H']
  (sigma : Set ℕ)

local notation "M[" X "]" => Quotient (G := X) sigma
local notation "m[" X "]" => mk (G := X) sigma
local notation "Ab[" X "]" => TopologicalAbelianization X
local notation "a[" X "]" => TopologicalAbelianization.map (m[X])

/-- A comparison respecting the full geometric abelianizations identifies
the abelianized mixed specialization kernels. All four mixed quotients use
the original geometric groups. -/
theorem ker_abelianizationMap_mixedSpecialization_comp_equiv
    (s : M[G] →ₜ* M[H]) (t : M[G'] →ₜ* M[H']) (e : M[G] ≃ₜ* M[G'])
    (E : Ab[G] ≃ₜ* Ab[G']) (f : Ab[G] →ₜ* Ab[H]) (g : Ab[G'] →ₜ* Ab[H'])
    (hs : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (ht : (TopologicalAbelianization.map t).comp (a[G']) = (a[H']).comp g)
    (he : ∀ x, TopologicalAbelianization.congr e (a[G] x) = a[G'] (E x))
    (hk : f.ker = g.ker.comap E.toMulEquiv.toMonoidHom) :
    (TopologicalAbelianization.map s).ker =
      (TopologicalAbelianization.map
        (t.comp (ContinuousMonoidHom.toContinuousMonoidHom e))).ker := by
  ext v
  obtain ⟨x, rfl⟩ := (abelianizationMap_mixedQuotient_bijective (G := G) sigma).2 v
  have h₁ : TopologicalAbelianization.map s (a[G] x) = a[H] (f x) :=
    DFunLike.congr_fun hs x
  have h₂ : TopologicalAbelianization.map (t.comp (ContinuousMonoidHom.toContinuousMonoidHom e))
        (a[G] x) = a[H'] (g (E x)) := by
    rw [TopologicalAbelianization.map_comp]
    change TopologicalAbelianization.map t (TopologicalAbelianization.congr e (a[G] x)) = _
    rw [he]
    exact DFunLike.congr_fun ht (E x)
  change TopologicalAbelianization.map s (a[G] x) = 1 ↔
    TopologicalAbelianization.map (t.comp (ContinuousMonoidHom.toContinuousMonoidHom e))
      (a[G] x) = 1
  rw [h₁, h₂]
  have hH : Function.Injective (a[H]) := (abelianizationMap_mixedQuotient_bijective sigma).1
  have hH' : Function.Injective (a[H']) := (abelianizationMap_mixedQuotient_bijective sigma).1
  rw [map_eq_one_iff (a[H]) hH, map_eq_one_iff (a[H']) hH']
  exact SetLike.ext_iff.mp hk x

end ProCGroups.Abelian.MixedAbelianProSigma
