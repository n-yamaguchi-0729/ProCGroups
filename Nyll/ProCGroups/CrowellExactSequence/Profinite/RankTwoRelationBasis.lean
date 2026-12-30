/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # The two-element relation line of an exact sequence -/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

variable {R K : Type*} [CommRing R] [AddCommGroup K]

private def relationVector (a b : R) (t : R) : Fin 2 → R :=
  fun i => if i = 0 then (-b) * t else a * t

private theorem relationVector_zero (a b t : R) : relationVector a b t 0 = (-b) * t := rfl

private theorem relationVector_one (a b t : R) : relationVector a b t 1 = a * t := by
  exact ite_eq_right (by decide)

private def relationVectorHom (a b : R) : R →+ (Fin 2 → R) where
  toFun := relationVector a b
  map_zero' := by
    exact funext (Fin.forall_fin_two.mpr
      ⟨by rw [relationVector_zero, mul_zero, Pi.zero_apply],
        by rw [relationVector_one, mul_zero, Pi.zero_apply]⟩)
  map_add' s t := by
    apply funext
    exact Fin.forall_fin_two.mpr
      ⟨by rw [relationVector_zero, Pi.add_apply, relationVector_zero, relationVector_zero, mul_add],
        by rw [relationVector_one, Pi.add_apply, relationVector_one, relationVector_one, mul_add]⟩

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem continuous_relationVector (a b : R) : Continuous (relationVector a b) := by
  refine continuous_pi ?_
  exact Fin.forall_fin_two.mpr
    ⟨by
      simp only [relationVector_zero]
      exact continuous_const.mul continuous_id,
    by
      simp only [relationVector_one]
      exact continuous_const.mul continuous_id⟩

variable [TopologicalSpace K] [CompactSpace K] [CompactSpace R] [T2Space R]

/-- The two-term syzygy determines a continuous coordinate on the kernel in any exact sequence
whose middle map uses the two specified differences. -/
theorem exists_relationBasis_of_exact
    (a b : R) (ha : ∀ t, a * t = 0 → t = 0)
    (hrel : ∀ r s : R, a * s = b * r → ∃ t, r = a * t ∧ s = b * t)
    (head : K →+ (Fin 2 → R)) (hh : Function.Injective head)
    (hc : Continuous head)
    (middle : (Fin 2 → R) →+ R) (hex : Function.Exact head middle)
    (hm : ∀ v, middle v = a * v 0 + b * v 1) :
    ∃ e : K ≃+ R, Continuous e ∧ Continuous e.symm ∧
      ∀ k, head k 0 = (-b) * e k ∧ head k 1 = a * e k := by
  let J := middle.ker
  let f : K →+ J := head.codRestrict J fun k => (hex (head k)).2 ⟨k, rfl⟩
  let g : R →+ J := (relationVectorHom a b).codRestrict J fun t => by
    change middle (relationVector a b t) = 0
    rw [hm, relationVector_zero, relationVector_one]
    ring
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => hh (congrArg Subtype.val hxy), ?_⟩
    intro v
    obtain ⟨k, hk⟩ := (hex (v : Fin 2 → R)).1 v.property
    exact ⟨k, Subtype.ext hk⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      have h := congrFun (congrArg (fun v : J => (v : Fin 2 → R)) hxy) 1
      change relationVector a b x 1 = relationVector a b y 1 at h
      rw [relationVector_one, relationVector_one] at h
      apply sub_eq_zero.mp (ha (x - y) _)
      rw [mul_sub, h, sub_self]
    · intro v
      have h : a * (-(v : Fin 2 → R) 0) = b * (v : Fin 2 → R) 1 := by
        have h₀ : middle v = 0 := v.property
        rw [hm] at h₀
        linear_combination -h₀
      obtain ⟨t, hr, hs⟩ := hrel ((v : Fin 2 → R) 1) (-(v : Fin 2 → R) 0) h
      refine ⟨t, Subtype.ext (funext ?_)⟩
      change ∀ i, relationVector a b t i = (v : Fin 2 → R) i
      exact Fin.forall_fin_two.mpr
        ⟨by rw [relationVector_zero, neg_mul, ← hs, neg_neg],
          by rw [relationVector_one, hr]⟩
  let ef := AddEquiv.ofBijective f hf
  let eg := AddEquiv.ofBijective g hg
  have hcf : Continuous ef := hc.subtype_mk _
  have hcg : Continuous eg := (continuous_relationVector a b).subtype_mk _
  have hcfi : Continuous ef.symm := hcf.continuous_symm_of_equiv_compact_to_t2
  have hcgi : Continuous eg.symm := hcg.continuous_symm_of_equiv_compact_to_t2
  let e := ef.trans eg.symm
  refine ⟨e, hcgi.comp hcf, hcfi.comp hcg, ?_⟩
  intro k
  have h₀ : eg (e k) = ef k := eg.apply_symm_apply (ef k)
  have h : relationVector a b (e k) = head k := congrArg Subtype.val h₀
  exact ⟨(congrFun h 0).symm.trans (relationVector_zero a b (e k)),
    (congrFun h 1).symm.trans (relationVector_one a b (e k))⟩

end CrowellExactSequence
