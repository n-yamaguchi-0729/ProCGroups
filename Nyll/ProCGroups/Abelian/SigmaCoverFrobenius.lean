/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Mathlib.Tactic.Group

/-!
# Arithmetic transport of first-cover characters

The image of an actual first-layer geometric cover is the intersection of the
geometric image with the actual mixed covering subgroup. This formula proves
transport under the given marked mixed isomorphism. Conjugation is restricted
only by elements of that covering subgroup; no normality in the whole
arithmetic group is asserted. The character comparisons commute with these
actual conjugations, including arithmetic Frobenius lifts.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v w

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

instance firstCoverGeometricSubgroup_compactSpace
    (D : Subgroup P) [D.Normal] [CompactSpace D]
    (H : OpenSubgroup (ArithmeticFirstQuotient D)) :
    CompactSpace (firstCoverGeometricSubgroup D H) := by
  have hclosed : IsClosed (firstCoverGeometricSubgroup D H : Set D) :=
    H.isClosed.preimage
      ((arithmeticFirstMk D).continuous_toFun.comp continuous_subtype_val)
  exact hclosed.isClosedEmbedding_subtypeVal.compactSpace

namespace MixedAbelianProSigma

variable (sigma : Set ℕ) (D : Subgroup P) [D.Normal] [CompactSpace D]

/-- The literal image of a first-layer geometric cover is the intersection with the
actual mixed arithmetic cover, computed using the original quotient projections. -/
theorem firstCoverImage_eq (H : OpenSubgroup (ArithmeticFirstQuotient D)) :
    coverImage sigma D (firstCoverGeometricSubgroup D H) =
      geometricImage sigma D ⊓ H.toSubgroup.comap (firstProjection D sigma).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨(d : P), d.property, rfl⟩, hd⟩
  · rintro ⟨⟨g, hg, hgy⟩, hy⟩
    refine ⟨⟨g, hg⟩, ?_, hgy⟩
    change arithmeticFirstMk D g ∈ H
    change firstProjection D sigma y ∈ H at hy
    rw [← hgy] at hy
    exact hy

variable [T2Space P] [CompactSpace P]

/-- Conjugation by an element of the actual mixed arithmetic cover preserves its
geometric cover image. The ambient geometric image is normal; the covering subgroup need not be. -/
def firstCoverImageConjugation (H : OpenSubgroup (ArithmeticFirstQuotient D))
    (g : ArithmeticQuotient sigma D) (hg : firstProjection D sigma g ∈ H) :
    coverImage sigma D (firstCoverGeometricSubgroup D H) →ₜ*
      coverImage sigma D (firstCoverGeometricSubgroup D H) :=
  MixedAbelianProP.restrictMap
    { toMonoidHom := (MulAut.conj g).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj g } (by
        intro x hx
        rw [firstCoverImage_eq] at hx ⊢
        refine ⟨(inferInstance : (geometricImage sigma D).Normal).conj_mem x hx.1 g, ?_⟩
        change firstProjection D sigma (g * x * g⁻¹) ∈ H
        rw [map_mul, map_mul, map_inv]
        exact H.mul_mem (H.mul_mem hg hx.2) (H.inv_mem hg))

omit [T2Space P] [CompactSpace P] in
/-- The restricted conjugation acts by the original arithmetic conjugation on elements. -/
@[simp] theorem firstCoverImageConjugation_coe
    (H : OpenSubgroup (ArithmeticFirstQuotient D))
    (g : ArithmeticQuotient sigma D) (hg : firstProjection D sigma g ∈ H)
    (x : coverImage sigma D (firstCoverGeometricSubgroup D H)) :
    (firstCoverImageConjugation sigma D H g hg x : ArithmeticQuotient sigma D) =
      g * (x : ArithmeticQuotient sigma D) * g⁻¹ := rfl

omit [CompactSpace P] in
/-- The same conjugation acts on the original geometric cover subgroup. -/
def originalFirstCoverConjugation (H : OpenSubgroup (ArithmeticFirstQuotient D))
    (g : P) (hg : arithmeticFirstMk D g ∈ H) :
    firstCoverGeometricSubgroup D H →ₜ* firstCoverGeometricSubgroup D H :=
  MixedAbelianProP.restrictMap
    (ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D g))
    (by
      intro x hx
      change arithmeticFirstMk D (g * (x : P) * g⁻¹) ∈ H
      rw [map_mul, map_mul, map_inv]
      exact H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg))

omit [CompactSpace P] in
/-- Integral mixed-character comparison commutes with the original arithmetic cover action. -/
theorem padicCharacterImageLinearEquiv_conjugation
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    (H : OpenSubgroup (ArithmeticFirstQuotient D)) (g : P)
    (hg : arithmeticFirstMk D g ∈ H)
    (χ : Additive (coverImage sigma D (firstCoverGeometricSubgroup D H) →ₜ*
      Multiplicative ℤ_[p])) :
    padicCharacterImageLinearEquiv sigma D p hp
        (closedCommutator_le_firstCoverGeometricSubgroup D H)
        (Additive.ofMul (χ.toMul.comp
          (firstCoverImageConjugation sigma D H (arithmeticMk sigma D g) hg))) =
      Additive.ofMul
        ((padicCharacterImageLinearEquiv sigma D p hp
          (closedCommutator_le_firstCoverGeometricSubgroup D H) χ).toMul.comp
            (originalFirstCoverConjugation D H g hg)) := by
  apply ContinuousMonoidHom.ext
  intro x
  apply congrArg χ.toMul
  apply Subtype.ext
  change arithmeticMk sigma D g * arithmeticMk sigma D (x.val : P) *
      (arithmeticMk sigma D g)⁻¹ = arithmeticMk sigma D (g * (x.val : P) * g⁻¹)
  rw [map_mul, map_mul, map_inv]

section LiftIndependence

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

omit [T2Space P] [CompactSpace P] in
/-- Two lifts in the same actual cover of one arithmetic element act identically
on every continuous abelian character of its geometric subgroup. -/
theorem firstCoverImageConjugation_character_eq
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (g h : ArithmeticQuotient sigma π.toMonoidHom.ker)
    (hg : firstProjection π.toMonoidHom.ker sigma g ∈ H)
    (hh : firstProjection π.toMonoidHom.ker sigma h ∈ H)
    (hproj : arithmeticProjection sigma π g = arithmeticProjection sigma π h)
    {A : Type w} [CommGroup A] [TopologicalSpace A]
    (χ : coverImage sigma π.toMonoidHom.ker
      (firstCoverGeometricSubgroup π.toMonoidHom.ker H) →ₜ* A) :
    χ.comp (firstCoverImageConjugation sigma π.toMonoidHom.ker H g hg) =
      χ.comp (firstCoverImageConjugation sigma π.toMonoidHom.ker H h hh) := by
  let K := coverImage sigma π.toMonoidHom.ker
    (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
  have hk : g * h⁻¹ ∈ K := by
    change g * h⁻¹ ∈ coverImage sigma π.toMonoidHom.ker
      (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
    rw [firstCoverImage_eq]
    constructor
    · change g * h⁻¹ ∈ π.toMonoidHom.ker.map
        (arithmeticMk sigma π.toMonoidHom.ker).toMonoidHom
      rw [← arithmeticProjection_ker]
      change arithmeticProjection sigma π (g * h⁻¹) = 1
      rw [map_mul, map_inv, hproj, mul_inv_cancel]
    · change firstProjection π.toMonoidHom.ker sigma (g * h⁻¹) ∈ H
      rw [map_mul, map_inv]
      exact H.mul_mem hg (H.inv_mem hh)
  let k : K := ⟨g * h⁻¹, hk⟩
  have hconj (x : K) :
      firstCoverImageConjugation sigma π.toMonoidHom.ker H g hg x =
        k * firstCoverImageConjugation sigma π.toMonoidHom.ker H h hh x * k⁻¹ := by
    apply Subtype.ext
    change g * (x : ArithmeticQuotient sigma π.toMonoidHom.ker) * g⁻¹ =
      (g * h⁻¹) * (h * (x : ArithmeticQuotient sigma π.toMonoidHom.ker) * h⁻¹) *
        (g * h⁻¹)⁻¹
    group
  apply ContinuousMonoidHom.ext
  intro x
  change χ (firstCoverImageConjugation sigma π.toMonoidHom.ker H g hg x) =
    χ (firstCoverImageConjugation sigma π.toMonoidHom.ker H h hh x)
  rw [hconj, map_mul, map_mul, map_inv,
    mul_comm (χ k) (χ (firstCoverImageConjugation sigma π.toMonoidHom.ker H h hh x)),
    mul_assoc, mul_inv_cancel, mul_one]

end LiftIndependence

section MarkedIsomorphism

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [CompactSpace P']
variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
variable (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
variable (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
  ArithmeticQuotient sigma π'.toMonoidHom.ker)
variable (he : ∀ g, arithmeticProjection sigma π' (e g) = arithmeticProjection sigma π g)

/-- The actual first-cover subgroup transported by the induced first-layer isomorphism. -/
def transportFirstOpenSubgroup (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    OpenSubgroup (ArithmeticFirstQuotient π'.toMonoidHom.ker) :=
  H.comap (firstEquivOfMarked sigma π π' e he).symm.toMulEquiv.toMonoidHom
    (firstEquivOfMarked sigma π π' e he).symm.continuous_toFun

/-- Transported covering membership is exactly the original membership under the mixed map. -/
theorem mem_transportFirstOpenSubgroup
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (g : ArithmeticQuotient sigma π.toMonoidHom.ker) :
    firstProjection π'.toMonoidHom.ker sigma (e g) ∈
        transportFirstOpenSubgroup sigma π π' e he H ↔
      firstProjection π.toMonoidHom.ker sigma g ∈ H := by
  change (firstEquivOfMarked sigma π π' e he).symm
    (firstProjection π'.toMonoidHom.ker sigma (e g)) ∈ H ↔ _
  rw [← firstEquivOfMarked_firstProjection sigma π π' e he g,
    ContinuousMulEquiv.symm_apply_apply]

/-- The given mixed isomorphism transports the actual geometric cover image. -/
theorem firstCoverImage_map_eq
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    (coverImage sigma π.toMonoidHom.ker
      (firstCoverGeometricSubgroup π.toMonoidHom.ker H)).map e.toMulEquiv.toMonoidHom =
      coverImage sigma π'.toMonoidHom.ker
        (firstCoverGeometricSubgroup π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)) := by
  rw [firstCoverImage_eq, firstCoverImage_eq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, (mem_transportFirstOpenSubgroup sigma π π' e he H x).mpr hx.2⟩
    rw [← geometricImage_map_eq_of_marked sigma π π' e he]
    exact ⟨x, hx.1, rfl⟩
  · intro hy
    have hgeom : e.symm y ∈ geometricImage sigma π.toMonoidHom.ker := by
      have h := hy.1
      rw [← geometricImage_map_eq_of_marked sigma π π' e he] at h
      obtain ⟨x, hx, hxy⟩ := h
      rw [← hxy]
      change e.symm (e x) ∈ geometricImage sigma π.toMonoidHom.ker
      rw [e.symm_apply_apply]
      exact hx
    have hcover : firstProjection π.toMonoidHom.ker sigma (e.symm y) ∈ H := by
      apply (mem_transportFirstOpenSubgroup sigma π π' e he H (e.symm y)).mp
      rw [e.apply_symm_apply]
      exact hy.2
    exact ⟨e.symm y, ⟨hgeom, hcover⟩, e.apply_symm_apply y⟩

/-- Restriction of the specified mixed isomorphism to the literal corresponding cover images. -/
def firstCoverImageEquivOfMarked
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    coverImage sigma π.toMonoidHom.ker
        (firstCoverGeometricSubgroup π.toMonoidHom.ker H) ≃ₜ*
      coverImage sigma π'.toMonoidHom.ker
        (firstCoverGeometricSubgroup π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)) := by
  let K := coverImage sigma π.toMonoidHom.ker
    (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
  let L := coverImage sigma π'.toMonoidHom.ker
    (firstCoverGeometricSubgroup π'.toMonoidHom.ker
      (transportFirstOpenSubgroup sigma π π' e he H))
  have hKL : K.map e.toMulEquiv.toMonoidHom = L := firstCoverImage_map_eq sigma π π' e he H
  have hf (x : K) : e x.val ∈ L := hKL ▸ ⟨x.val, x.property, rfl⟩
  have hb (y : L) : e.symm y.val ∈ K := by
    have hy : y.val ∈ K.map e.toMulEquiv.toMonoidHom := hKL.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy
    change e x = y.val at hxy
    rw [← hxy, e.symm_apply_apply]
    exact hx
  exact
    { toMulEquiv :=
        { toFun := fun x => ⟨e x.val, hf x⟩
          invFun := fun y => ⟨e.symm y.val, hb y⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
          map_mul' := fun x y => Subtype.ext (e.map_mul x.val y.val) }
      continuous_toFun := (e.continuous_toFun.comp continuous_subtype_val).subtype_mk hf
      continuous_invFun := (e.symm.continuous_toFun.comp continuous_subtype_val).subtype_mk hb }

/-- Character transport under the specified mixed isomorphism commutes with arithmetic
conjugation by every element of the actual corresponding covering subgroup. -/
theorem padicCharacterCongr_conjugation
    (p : ℕ) [Fact p.Prime]
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (g : ArithmeticQuotient sigma π.toMonoidHom.ker)
    (hg : firstProjection π.toMonoidHom.ker sigma g ∈ H)
    (χ : Additive (coverImage sigma π'.toMonoidHom.ker
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H)) →ₜ* Multiplicative ℤ_[p])) :
    padicCharacterCongr p (firstCoverImageEquivOfMarked sigma π π' e he H)
        (Additive.ofMul (χ.toMul.comp (firstCoverImageConjugation sigma π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H) (e g)
            ((mem_transportFirstOpenSubgroup sigma π π' e he H g).mpr hg)))) =
      Additive.ofMul ((padicCharacterCongr p
        (firstCoverImageEquivOfMarked sigma π π' e he H) χ).toMul.comp
          (firstCoverImageConjugation sigma π.toMonoidHom.ker H g hg)) := by
  apply ContinuousMonoidHom.ext
  intro x
  apply congrArg χ.toMul
  apply Subtype.ext
  change e g * e (x : ArithmeticQuotient sigma π.toMonoidHom.ker) * (e g)⁻¹ =
    e (g * (x : ArithmeticQuotient sigma π.toMonoidHom.ker) * g⁻¹)
  rw [map_mul, map_mul, map_inv]

/-- The integral arithmetic-equivariance equation as equality of actual linear maps. -/
theorem padicCharacterCongr_conjugation_linear
    (p : ℕ) [Fact p.Prime]
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (g : ArithmeticQuotient sigma π.toMonoidHom.ker)
    (hg : firstProjection π.toMonoidHom.ker sigma g ∈ H) :
    let _moduleSource := padicCharacterModule p
      (coverImage sigma π.toMonoidHom.ker (firstCoverGeometricSubgroup π.toMonoidHom.ker H))
    let _moduleTarget := padicCharacterModule p
      (coverImage sigma π'.toMonoidHom.ker
        (firstCoverGeometricSubgroup π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)))
    (padicCharacterCongr p (firstCoverImageEquivOfMarked sigma π π' e he H)).toLinearMap.comp
        (padicCharacterPullback p (firstCoverImageConjugation sigma π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H) (e g)
            ((mem_transportFirstOpenSubgroup sigma π π' e he H g).mpr hg))) =
      (padicCharacterPullback p
        (firstCoverImageConjugation sigma π.toMonoidHom.ker H g hg)).comp
          (padicCharacterCongr p
            (firstCoverImageEquivOfMarked sigma π π' e he H)).toLinearMap := by
  intro _moduleSource _moduleTarget
  apply LinearMap.ext
  intro χ
  exact padicCharacterCongr_conjugation sigma π π' e he p H g hg χ

/-- Rational scalar extension of the actual integral character transport. -/
def rationalFirstCoverImageCharacterEquiv
    (p : ℕ) [Fact p.Prime]
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    letI := padicCharacterModule p
      (coverImage sigma π.toMonoidHom.ker (firstCoverGeometricSubgroup π.toMonoidHom.ker H))
    letI := padicCharacterModule p
      (coverImage sigma π'.toMonoidHom.ker
        (firstCoverGeometricSubgroup π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)))
    TensorProduct ℤ_[p] ℚ_[p]
        (Additive (coverImage sigma π'.toMonoidHom.ker
          (firstCoverGeometricSubgroup π'.toMonoidHom.ker
            (transportFirstOpenSubgroup sigma π π' e he H)) →ₜ*
              Multiplicative ℤ_[p])) ≃ₗ[ℚ_[p]]
      TensorProduct ℤ_[p] ℚ_[p]
        (Additive (coverImage sigma π.toMonoidHom.ker
          (firstCoverGeometricSubgroup π.toMonoidHom.ker H) →ₜ* Multiplicative ℤ_[p])) := by
  letI := padicCharacterModule p
    (coverImage sigma π.toMonoidHom.ker (firstCoverGeometricSubgroup π.toMonoidHom.ker H))
  letI := padicCharacterModule p
    (coverImage sigma π'.toMonoidHom.ker
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H)))
  exact (padicCharacterCongr p (firstCoverImageEquivOfMarked sigma π π' e he H)).baseChange
    ℤ_[p] ℚ_[p] _ _

/-- Arithmetic conjugation commutes with the same character transport after rationalization. -/
theorem rationalCharacterCongr_conjugation_linear
    (p : ℕ) [Fact p.Prime]
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (g : ArithmeticQuotient sigma π.toMonoidHom.ker)
    (hg : firstProjection π.toMonoidHom.ker sigma g ∈ H) :
    let _moduleSource := padicCharacterModule p
      (coverImage sigma π.toMonoidHom.ker (firstCoverGeometricSubgroup π.toMonoidHom.ker H))
    let _moduleTarget := padicCharacterModule p
      (coverImage sigma π'.toMonoidHom.ker
        (firstCoverGeometricSubgroup π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)))
    ((padicCharacterCongr p
      (firstCoverImageEquivOfMarked sigma π π' e he H)).toLinearMap.baseChange ℚ_[p]).comp
        ((padicCharacterPullback p (firstCoverImageConjugation sigma π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H) (e g)
            ((mem_transportFirstOpenSubgroup sigma π π' e he H g).mpr hg))).baseChange ℚ_[p]) =
      ((padicCharacterPullback p
        (firstCoverImageConjugation sigma π.toMonoidHom.ker H g hg)).baseChange ℚ_[p]).comp
          ((padicCharacterCongr p
            (firstCoverImageEquivOfMarked sigma π π' e he H)).toLinearMap.baseChange
              ℚ_[p]) := by
  intro _moduleSource _moduleTarget
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  exact congrArg (fun f => f.baseChange ℚ_[p])
    (padicCharacterCongr_conjugation_linear sigma π π' e he p H g hg)

/-- The specified mixed isomorphism identifies the characters of the original
geometric cover subgroups, using their actual maps to the mixed images. -/
def firstCoverPadicCharacterEquivOfMarked
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) :
    letI := padicCharacterModule p (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
    letI := padicCharacterModule p
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H))
    Additive (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H) →ₜ*
          Multiplicative ℤ_[p]) ≃ₗ[ℤ_[p]]
      Additive (firstCoverGeometricSubgroup π.toMonoidHom.ker H →ₜ*
        Multiplicative ℤ_[p]) := by
  letI := padicCharacterModule p (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
  letI := padicCharacterModule p
    (firstCoverGeometricSubgroup π'.toMonoidHom.ker
      (transportFirstOpenSubgroup sigma π π' e he H))
  letI := padicCharacterModule p
    (coverImage sigma π.toMonoidHom.ker (firstCoverGeometricSubgroup π.toMonoidHom.ker H))
  letI := padicCharacterModule p
    (coverImage sigma π'.toMonoidHom.ker
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H)))
  exact (padicCharacterImageLinearEquiv sigma π'.toMonoidHom.ker p hp
    (closedCommutator_le_firstCoverGeometricSubgroup π'.toMonoidHom.ker
      (transportFirstOpenSubgroup sigma π π' e he H))).symm.trans
        ((padicCharacterCongr p (firstCoverImageEquivOfMarked sigma π π' e he H)).trans
          (padicCharacterImageLinearEquiv sigma π.toMonoidHom.ker p hp
            (closedCommutator_le_firstCoverGeometricSubgroup π.toMonoidHom.ker H)))

/-- Every original arithmetic lift has an actual corresponding target lift.
It has the same arithmetic value, belongs to the transported cover, and its
original conjugation intertwines the original geometric character equivalence.
The lift and its compatibility are constructed from quotient surjectivity. -/
theorem exists_originalCoverLift_padicCharacterEquiv_conjugation
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (g : P) (hg : arithmeticFirstMk π.toMonoidHom.ker g ∈ H) :
    ∃ (g' : P') (hg' : arithmeticFirstMk π'.toMonoidHom.ker g' ∈
        transportFirstOpenSubgroup sigma π π' e he H),
      π' g' = π g ∧
        arithmeticMk sigma π'.toMonoidHom.ker g' =
          e (arithmeticMk sigma π.toMonoidHom.ker g) ∧
        ∀ χ : Additive (firstCoverGeometricSubgroup π'.toMonoidHom.ker
            (transportFirstOpenSubgroup sigma π π' e he H) →ₜ* Multiplicative ℤ_[p]),
          firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H
              (Additive.ofMul (χ.toMul.comp
                (originalFirstCoverConjugation π'.toMonoidHom.ker
                  (transportFirstOpenSubgroup sigma π π' e he H) g' hg'))) =
            Additive.ofMul
              ((firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H χ).toMul.comp
                (originalFirstCoverConjugation π.toMonoidHom.ker H g hg)) := by
  obtain ⟨g', hgg⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma π'.toMonoidHom.ker)
      (e (arithmeticMk sigma π.toMonoidHom.ker g))
  change arithmeticMk sigma π'.toMonoidHom.ker g' =
    e (arithmeticMk sigma π.toMonoidHom.ker g) at hgg
  have hg' : arithmeticFirstMk π'.toMonoidHom.ker g' ∈
      transportFirstOpenSubgroup sigma π π' e he H := by
    change firstProjection π'.toMonoidHom.ker sigma
      (arithmeticMk sigma π'.toMonoidHom.ker g') ∈ _
    rw [hgg]
    exact (mem_transportFirstOpenSubgroup sigma π π' e he H
      (arithmeticMk sigma π.toMonoidHom.ker g)).mpr hg
  have harith : π' g' = π g := by
    change arithmeticProjection sigma π' (arithmeticMk sigma π'.toMonoidHom.ker g') =
      arithmeticProjection sigma π (arithmeticMk sigma π.toMonoidHom.ker g)
    rw [hgg, he]
  refine ⟨g', hg', harith, hgg, ?_⟩
  let E₁ := padicCharacterImageLinearEquiv sigma π.toMonoidHom.ker p hp
    (closedCommutator_le_firstCoverGeometricSubgroup π.toMonoidHom.ker H)
  let E₂ := padicCharacterImageLinearEquiv sigma π'.toMonoidHom.ker p hp
    (closedCommutator_le_firstCoverGeometricSubgroup π'.toMonoidHom.ker
      (transportFirstOpenSubgroup sigma π π' e he H))
  let C := padicCharacterCongr p (firstCoverImageEquivOfMarked sigma π π' e he H)
  intro χ
  obtain ⟨ψ, rfl⟩ := E₂.surjective χ
  have hc₂ := padicCharacterImageLinearEquiv_conjugation sigma π'.toMonoidHom.ker p hp
    (transportFirstOpenSubgroup sigma π π' e he H) g' hg' ψ
  have hc₁ := padicCharacterImageLinearEquiv_conjugation sigma π.toMonoidHom.ker p hp
    H g hg (C ψ)
  have hC :
      C (Additive.ofMul (ψ.toMul.comp
        (firstCoverImageConjugation sigma π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H)
            (arithmeticMk sigma π'.toMonoidHom.ker g') hg'))) =
        Additive.ofMul ((C ψ).toMul.comp
          (firstCoverImageConjugation sigma π.toMonoidHom.ker H
            (arithmeticMk sigma π.toMonoidHom.ker g) hg)) := by
    apply ContinuousMonoidHom.ext
    intro x
    apply congrArg ψ.toMul
    apply Subtype.ext
    change arithmeticMk sigma π'.toMonoidHom.ker g' *
        e (x : ArithmeticQuotient sigma π.toMonoidHom.ker) *
          (arithmeticMk sigma π'.toMonoidHom.ker g')⁻¹ =
      e (arithmeticMk sigma π.toMonoidHom.ker g *
        (x : ArithmeticQuotient sigma π.toMonoidHom.ker) *
          (arithmeticMk sigma π.toMonoidHom.ker g)⁻¹)
    rw [hgg, map_mul, map_mul, map_inv]
  change E₁ (C (E₂.symm (Additive.ofMul ((E₂ ψ).toMul.comp
      (originalFirstCoverConjugation π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H) g' hg'))))) =
    Additive.ofMul ((E₁ (C (E₂.symm (E₂ ψ)))).toMul.comp
      (originalFirstCoverConjugation π.toMonoidHom.ker H g hg))
  rw [← hc₂]
  simp only [E₂, LinearEquiv.symm_apply_apply]
  exact (congrArg E₁ hC).trans hc₁

end MarkedIsomorphism

end MixedAbelianProSigma

end ProCGroups.Abelian
