/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.SigmaCoverImages
public import Nyll.ProCGroups.Abelian.SubgroupCommutator
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# The intrinsic first quotient of the arithmetic Sigma quotient

Taking the full first geometric quotient before or after the Sigma mixed
quotient gives canonically equivalent topological groups. The comparison is
proved using the image of the actual closed commutator. Consequently an
isomorphism of Sigma mixed quotients over the original arithmetic group
induces an isomorphism of the original full first quotients. Its compatibility
with the mixed-to-first projections is proved on actual representatives.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable (D : Subgroup P) [CompactSpace D]

/-- The embedded closed geometric commutator is compact. -/
theorem arithmeticFirstKernel_isCompact : IsCompact (arithmeticFirstKernel D : Set P) := by
  change IsCompact (D.subtype '' (Subgroup.closedCommutator D : Set D))
  exact (Subgroup.isClosed_closedCommutator D).isCompact.image
    (show Continuous (D.subtype : D → P) from continuous_subtype_val)

/-- The embedded closed geometric commutator is closed in a Hausdorff arithmetic group. -/
theorem arithmeticFirstKernel_isClosed [T2Space P] :
    IsClosed (arithmeticFirstKernel D : Set P) :=
  (arithmeticFirstKernel_isCompact D).isClosed

instance arithmeticFirstQuotient_t2Space [D.Normal] [T2Space P] :
    T2Space (ArithmeticFirstQuotient D) := by
  have : IsClosed (arithmeticFirstKernel D : Set P) := arithmeticFirstKernel_isClosed D
  infer_instance

/-- Continuous images of compact geometric subgroups preserve their actual closed commutators. -/
theorem arithmeticFirstKernel_map [T2Space P]
    {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (f : P →ₜ* Q) :
    (arithmeticFirstKernel D).map f.toMonoidHom =
      arithmeticFirstKernel (D.map f.toMonoidHom) := by
  have hDcompact : IsCompact (D : Set P) :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D)
  have hDclosed : IsClosed (D : Set P) := hDcompact.isClosed
  have hImageClosed : IsClosed (D.map f.toMonoidHom : Set Q) :=
    (hDcompact.image f.continuous_toFun).isClosed
  unfold arithmeticFirstKernel
  rw [map_closedCommutator_subtype D hDclosed,
    map_closedCommutator_subtype (D.map f.toMonoidHom) hImageClosed]
  apply FiniteStepSolvableQuotients.map_closedCommutator_eq_of_map_eq
    (f := f) rfl rfl
  change IsClosed (((⁅D, D⁆ : Subgroup P).topologicalClosure).map f.toMonoidHom : Set Q)
  rw [← map_closedCommutator_subtype D hDclosed]
  exact ((arithmeticFirstKernel_isCompact D).image f.continuous_toFun).isClosed

/-- An actual isomorphism preserving the geometric subgroup induces the full first quotient map. -/
def arithmeticFirstCongr [D.Normal] [T2Space P]
    {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (E : Subgroup Q) [E.Normal] (e : P ≃ₜ* Q)
    (hDE : D.map e.toMulEquiv.toMonoidHom = E) :
    ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E :=
  QuotientGroup.congrₜ (arithmeticFirstKernel D) (arithmeticFirstKernel E) e (by
    have h := arithmeticFirstKernel_map D (ContinuousMonoidHom.toContinuousMonoidHom e)
    change (arithmeticFirstKernel D).map e.toMulEquiv.toMonoidHom =
      arithmeticFirstKernel (D.map e.toMulEquiv.toMonoidHom) at h
    exact h.trans (congrArg arithmeticFirstKernel hDE))

/-- The first quotient congruence is induced by the given original arithmetic isomorphism. -/
@[simp] theorem arithmeticFirstCongr_apply_mk [D.Normal] [T2Space P]
    {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (E : Subgroup Q) [E.Normal] (e : P ≃ₜ* Q)
    (hDE : D.map e.toMulEquiv.toMonoidHom = E) (g : P) :
    arithmeticFirstCongr D E e hDE (arithmeticFirstMk D g) =
      arithmeticFirstMk E (e g) := rfl

namespace MixedAbelianProSigma

variable (sigma : Set ℕ) [D.Normal] [T2Space P] [CompactSpace P]

/-- Taking the full first quotient of the actual Sigma mixed extension recovers the
original first quotient, with its original quotient map. -/
def firstIntrinsicEquiv :
    ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient (geometricImage sigma D) :=
  QuotientGroup.mapContinuousMulEquivOfSurjective (arithmeticMk sigma D)
    (QuotientGroup.mk'_surjective (arithmeticKernel sigma D))
    (arithmeticFirstKernel_map D (arithmeticMk sigma D)) (by
      change (QuotientGroup.mk' (arithmeticKernel sigma D)).ker ≤ arithmeticFirstKernel D
      rw [QuotientGroup.ker_mk']
      exact arithmeticKernel_le_first D sigma)

/-- The intrinsic comparison preserves the same original arithmetic representative. -/
@[simp] theorem firstIntrinsicEquiv_apply_mk (g : P) :
    firstIntrinsicEquiv D sigma (arithmeticFirstMk D g) =
      arithmeticFirstMk (geometricImage sigma D) (arithmeticMk sigma D g) := rfl

/-- The intrinsic first quotient comparison commutes with the mixed-to-first projection. -/
@[simp] theorem firstIntrinsicEquiv_firstProjection (g : ArithmeticQuotient sigma D) :
    firstIntrinsicEquiv D sigma (firstProjection D sigma g) =
      arithmeticFirstMk (geometricImage sigma D) g := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma D) g
  rfl

section MarkedIsomorphism

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [CompactSpace P']
variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
variable (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
variable (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
  ArithmeticQuotient sigma π'.toMonoidHom.ker)
variable (he : ∀ g, arithmeticProjection sigma π' (e g) = arithmeticProjection sigma π g)

include he

omit [T2Space P] [CompactSpace P] [T2Space P'] [CompactSpace P'] in
/-- A marked mixed isomorphism preserves the literal geometric images because these
are the kernels of the same original arithmetic projections. -/
theorem geometricImage_map_eq_of_marked :
    (geometricImage sigma π.toMonoidHom.ker).map e.toMulEquiv.toMonoidHom =
      geometricImage sigma π'.toMonoidHom.ker := by
  unfold geometricImage
  rw [← arithmeticProjection_ker, ← arithmeticProjection_ker]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change arithmeticProjection sigma π' (e x) = 1
    exact (he x).trans hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change arithmeticProjection sigma π (e.symm y) = 1
    rw [← he (e.symm y), e.apply_symm_apply]
    exact hy

/-- The original full first-quotient isomorphism induced by a marked Sigma mixed isomorphism. -/
def firstEquivOfMarked :
    ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient π'.toMonoidHom.ker :=
  (firstIntrinsicEquiv π.toMonoidHom.ker sigma).trans
    ((arithmeticFirstCongr (geometricImage sigma π.toMonoidHom.ker)
      (geometricImage sigma π'.toMonoidHom.ker) e
      (geometricImage_map_eq_of_marked sigma π π' e he)).trans
        (firstIntrinsicEquiv π'.toMonoidHom.ker sigma).symm)

/-- The induced first isomorphism is the actual map under the specified mixed isomorphism. -/
theorem firstEquivOfMarked_firstProjection
    (g : ArithmeticQuotient sigma π.toMonoidHom.ker) :
    firstEquivOfMarked sigma π π' e he (firstProjection π.toMonoidHom.ker sigma g) =
      firstProjection π'.toMonoidHom.ker sigma (e g) := by
  apply (firstIntrinsicEquiv π'.toMonoidHom.ker sigma).injective
  simp only [firstEquivOfMarked, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply, firstIntrinsicEquiv_firstProjection,
    arithmeticFirstCongr_apply_mk]

/-- The induced first isomorphism preserves the same marked arithmetic projection. -/
theorem firstEquivOfMarked_over_base
    (g : ArithmeticFirstQuotient π.toMonoidHom.ker) :
    arithmeticFirstProjection π' (firstEquivOfMarked sigma π π' e he g) =
      arithmeticFirstProjection π g := by
  obtain ⟨q, rfl⟩ := firstProjection_surjective π.toMonoidHom.ker sigma g
  rw [firstEquivOfMarked_firstProjection]
  have h₁ := congrArg (fun f => f q)
    (arithmeticFirstProjection_comp_firstProjection sigma π)
  have h₂ := congrArg (fun f => f (e q))
    (arithmeticFirstProjection_comp_firstProjection sigma π')
  exact h₂.trans ((he q).trans h₁.symm)

/-- Reversing the original marked mixed isomorphism reverses the same
induced first map. The equality is proved on the original mixed-to-first
projection, without choosing a second first-quotient comparison. -/
theorem firstEquivOfMarked_symm
    (he' : ∀ g, arithmeticProjection sigma π (e.symm g) =
      arithmeticProjection sigma π' g) :
    firstEquivOfMarked sigma π' π e.symm he' =
      (firstEquivOfMarked sigma π π' e he).symm := by
  ext g
  obtain ⟨z, rfl⟩ := firstProjection_surjective π'.toMonoidHom.ker sigma g
  apply (firstEquivOfMarked sigma π π' e he).injective
  rw [firstEquivOfMarked_firstProjection sigma π' π e.symm he',
    firstEquivOfMarked_firstProjection sigma π π' e he,
    e.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

end MarkedIsomorphism

end MixedAbelianProSigma

end ProCGroups.Abelian
