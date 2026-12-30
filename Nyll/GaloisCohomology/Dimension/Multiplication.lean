/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.KernelAndCokernel

/-!
# Multiplication on discrete coefficient modules

Factoring multiplication by p produces a kernel and a cokernel killed
by p. If the original module has exponent dividing pm, its image has
exponent dividing m.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (A : TopRep.{u} ℤ G) (p : ℕ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Multiplication on the underlying coefficient group. -/
theorem nsmul_id_apply (x : A) : (p • (𝟙 A : A ⟶ A)) x = p • x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [succ_nsmul, succ_nsmul]
    change (p • (𝟙 A : A ⟶ A)) x + x = p • x + x
    rw [ih]

/-- Multiplication on coefficients induces multiplication on continuous cohomology. -/
theorem map_nsmul_id_apply [LocallyCompactSpace G] (i : ℕ) (x : continuousCohomology i A) :
    map (ContinuousMonoidHom.id G) (p • (𝟙 A : A ⟶ A)) i x = p • x := by
  induction p with
  | zero =>
    rw [zero_smul, zero_smul]
    have h := continuousCohomology_map_add_apply (0 : A ⟶ A) 0 i x
    rw [add_zero] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  | succ p ih =>
    rw [succ_nsmul, succ_nsmul, continuousCohomology_map_add_apply, ih, map_id]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The kernel of multiplication by p is killed by p. -/
theorem nsmul_kernel_eq_zero (x : coefficientKernel (p • (𝟙 A : A ⟶ A))) : p • x = 0 := by
  apply Subtype.ext
  exact (nsmul_id_apply A p x.val).symm.trans x.property

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Passing to the image of multiplication by p removes a factor p from an exponent. -/
theorem nsmul_image_eq_zero {m : ℕ} (h : ∀ x : A, (p * m) • x = 0)
    (y : coefficientImage (p • (𝟙 A : A ⟶ A))) : m • y = 0 := by
  obtain ⟨_, x, rfl⟩ := y
  apply Subtype.ext
  change m • (p • (𝟙 A : A ⟶ A)) x = 0
  rw [nsmul_id_apply, ← mul_smul, Nat.mul_comm, h]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The cokernel of the inclusion of the image is killed by p. -/
theorem nsmul_cokernel_eq_zero [DiscreteTopology A]
    (y : (coefficientRangeShortComplex ℤ G _ A
      (coefficientImageInclusion (p • (𝟙 A : A ⟶ A)))).X₃) : p • y = 0 := by
  let f := p • (𝟙 A : A ⟶ A)
  let j := coefficientImageInclusion f
  let : Module ℤ A := A.hV2
  let : Module ℤ (coefficientImage f) := (coefficientImage f).hV2
  let W := LinearMap.range j.hom.toContinuousLinearMap.toLinearMap
  let hW := coefficientMapRange_invariant ℤ G _ A j
  let q := invariantCoefficientQuotientProjection ℤ G A W hW
  obtain ⟨x, rfl⟩ := invariantCoefficientQuotientProjection_surjective ℤ G A W hW y
  apply (map_nsmul q.hom p x).symm.trans
  apply (invariantCoefficientQuotientProjection_eq_zero_iff ℤ G A W hW _).mpr
  exact ⟨coefficientImageProjection f x, nsmul_id_apply A p x⟩

end ContinuousCohomology
