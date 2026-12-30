/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CofinalPreimageDetection
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.Data.Fintype.Order

/-! # Simultaneous detection of geometric abelian classes -/

public section

universe u v w

open scoped IsMulCommutative

namespace ProCGroups.Abelian

open ProCGroups.ProC

variable {D : Type u} {P : Type w} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]

/-- In a profinite extension, every finite set of geometric abelian classes
is separated by all sufficiently small arithmetic stages. The stage need
only factor the original geometric inclusion and lie over the chosen open
subgroup. No section or abelian hypothesis on the geometric kernel is needed. -/
theorem exists_openNormal_injOn_abelianization
    (i : D →ₜ* P) (π : P →ₜ* Γ) (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : π.toMonoidHom.ker = i.toMonoidHom.range)
    (s : Set (TopologicalAbelianization D)) (hs : s.Finite) :
    ∃ U : OpenNormalSubgroup Γ,
      ∀ {B : Type w} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
        (v : D →ₜ* B) (j : B →ₜ* P), (∀ d, j (v d) = i d) →
        (∀ b, π (j b) ∈ U) → Set.InjOn (TopologicalAbelianization.map v) s := by
  classical
  let A := π.toMonoidHom.ker
  have hmem (d : D) : i d ∈ A := by
    rw [show A = i.toMonoidHom.range from hex]
    exact ⟨d, rfl⟩
  let f : D →ₜ* A :=
    ⟨i.toMonoidHom.codRestrict A hmem, i.continuous.subtype_mk hmem⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    have hx' : x ∈ i.toMonoidHom.range := hex ▸ (show x ∈ π.toMonoidHom.ker from hx)
    obtain ⟨d, hd⟩ := hx'
    exact ⟨d, Subtype.ext hd⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous hf
  have : CompactSpace π.toMonoidHom.ker := by
    apply isCompact_iff_compactSpace.mp
    exact (isClosed_eq π.continuous continuous_const).isCompact
  let Q := ArithmeticFirstQuotient A
  have : TotallyDisconnectedSpace Q :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel A) (arithmeticFirstKernel_isClosed A)
  let q : Q →ₜ* Γ := arithmeticFirstProjection π
  have hq : Function.Surjective q := by
    intro γ
    obtain ⟨x, hx⟩ := hπ γ
    exact ⟨arithmeticFirstMk A x, hx⟩
  let E := (TopologicalAbelianization.congr e).trans (arithmeticFirstGeometricEquiv π)
  let H (V : OpenNormalSubgroup Γ) : ClosedSubgroup Γ :=
    ⟨(V : Subgroup Γ), V.toOpenSubgroup.isClosed⟩
  let g (V : OpenNormalSubgroup Γ) (a : TopologicalAbelianization D) :=
    TopologicalAbelianization.mk ((H V).toSubgroup.comap q.toMonoidHom)
      (arithmeticKernelIntoPreimage q (H V) (E a))
  have hsep (t : s × s) : ∃ V : OpenNormalSubgroup Γ,
      g V t.1 = g V t.2 → t.1.val = t.2.val := by
    by_contra! h
    exact (h ⊤).2 (E.injective
      (kernel_eq_of_cofinalPreimageAbelianizations q hq H (fun V ↦ ⟨V, le_rfl⟩)
        (E t.1) (E t.2) (fun V ↦ (h V).1)))
  have : Finite s := hs
  choose V hV using hsep
  have : Nonempty (OpenNormalSubgroup Γ) := ⟨⊤⟩
  obtain ⟨U, hU⟩ := Finite.exists_ge V
  refine ⟨U, ?_⟩
  intro B _ _ _ v j hj hsmall a ha b hb hab
  let t : s × s := (⟨a, ha⟩, ⟨b, hb⟩)
  let r := (arithmeticFirstMk A).comp j
  let C := (H (V t)).toSubgroup.comap q.toMonoidHom
  have hr (x : B) : r x ∈ C := hU t (hsmall x)
  let r' : B →ₜ* C := ⟨r.toMonoidHom.codRestrict C hr, r.continuous.subtype_mk hr⟩
  have key (z : TopologicalAbelianization D) :
      TopologicalAbelianization.map r' (TopologicalAbelianization.map v z) = g (V t) z := by
    obtain ⟨d, rfl⟩ := TopologicalAbelianization.surjective_mk _ z
    apply congrArg (TopologicalAbelianization.mk C)
    apply Subtype.ext
    change arithmeticFirstMk A (j (v d)) = arithmeticFirstMk A (i d)
    rw [hj]
  apply hV t
  exact (key a).symm.trans ((congrArg (TopologicalAbelianization.map r') hab).trans (key b))

omit [CompactSpace P] [TotallyDisconnectedSpace P] in
/-- If the abelianized inclusion detects all classes killed by `n`, conjugation
in the larger group fixes these classes in the original abelianization. -/
theorem exists_conjugate_eq_of_injOn_abelianization
    (i : D →ₜ* P) (hi : Function.Injective i) (hn : i.toMonoidHom.range.Normal)
    (n : ℕ) (hs : Set.InjOn (TopologicalAbelianization.map i) {a | a ^ n = 1})
    (d : D) (hd : TopologicalAbelianization.mk D d ^ n = 1) (g : P) :
    ∃ d' : D, i d' = g * i d * g⁻¹ ∧
      TopologicalAbelianization.mk D d' = TopologicalAbelianization.mk D d := by
  let f := ProCGroups.ContinuousMonoidHom.rangeRestrict i
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, d', rfl⟩
    exact ⟨d', rfl⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous hf
  let r := Subgroup.conjNormalContinuousMulEquiv i.toMonoidHom.range g
  let c := e.trans (r.trans e.symm)
  have he : i (c d) = g * i d * g⁻¹ := by
    change (e (e.symm (r (e d)))).val = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  refine ⟨c d, he, hs ?_ hd ?_⟩
  · change TopologicalAbelianization.mk D (c d) ^ n = 1
    rw [← TopologicalAbelianization.congr_apply_mk c, ← map_pow, hd, map_one]
  · rw [TopologicalAbelianization.map_apply_mk, TopologicalAbelianization.map_apply_mk,
      he, map_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_comm_assoc]

end ProCGroups.Abelian
