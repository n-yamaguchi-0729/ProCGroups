/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.FirstCoverTransfer
public import Nyll.ProCGroups.Abelian.FiniteTransferSquare
public import Nyll.ProCGroups.Profinite.OpenSubgroups

/-!
# Constant-cover transfer from a marked first-quotient isomorphism

The actual inverse image of an open normal arithmetic subgroup contains
the original geometric kernel. Its image in the first quotient is
characterized by the same original arithmetic marking. A marked first
isomorphism therefore restricts to the corresponding actual image covers.

Transporting through the proved original cover abelianization comparisons
gives an isomorphism of the original cover abelianizations. Original
transfer commutes with this isomorphism, as a consequence of group-transfer
naturality and the actual first-cover comparisons.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.FiniteStepSolvableQuotients

universe u v w

section Restriction

variable {G : Type u} {Q : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- Restrict a continuous equivalence to subgroups whose membership it identifies. -/
def subgroupEquivOfMem
    (e : G ≃ₜ* Q) (N : Subgroup G) (M : Subgroup Q)
    (hmem : ∀ g : G, g ∈ N ↔ e g ∈ M) : N ≃ₜ* M where
  toMulEquiv :=
    { toFun := fun x => ⟨e x.val, (hmem x.val).mp x.property⟩
      invFun := fun y => ⟨e.symm y.val, (hmem (e.symm y.val)).mpr (by
        rw [e.apply_symm_apply]
        exact y.property)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact e.symm_apply_apply x.val
      right_inv := by
        intro y
        apply Subtype.ext
        exact e.apply_symm_apply y.val
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact e.map_mul x.val y.val }
  continuous_toFun := (e.continuous_toFun.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous_toFun.comp continuous_subtypeVal).subtype_mk _

private theorem transfer_congr_original_subgroups
    (e : G ≃ₜ* Q) (N : OpenNormalSubgroup G) (M : OpenNormalSubgroup Q)
    [Finite (G ⧸ N.toSubgroup)] [Finite (Q ⧸ M.toSubgroup)]
    (r : N.toSubgroup ≃ₜ* M.toSubgroup)
    (hr : ∀ x : N.toSubgroup, (r x).val = e x.val)
    (z : TopologicalAbelianization G) :
    TopologicalAbelianization.congr r (openNormalTransferTopologicalAbelianization N z) =
      openNormalTransferTopologicalAbelianization M (TopologicalAbelianization.congr e z) := by
  have hNindex : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hMindex : M.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hker : e.toMulEquiv.toMonoidHom.ker ≤ N.toSubgroup := by
    intro g hg
    have hg' : e g = 1 := hg
    have hgone : g = 1 := e.injective (hg'.trans e.map_one.symm)
    rw [hgone]
    exact N.one_mem
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G z
  change TopologicalAbelianization.lift
      ((TopologicalAbelianization.mkₜ M.toSubgroup).comp
        (ContinuousMonoidHom.ofClass r))
      (openNormalTransferTopologicalAbelianization N (TopologicalAbelianization.mk G g)) =
    openNormalTransferTopologicalAbelianization M (TopologicalAbelianization.mk Q (e g))
  rw [lift_openNormalTransfer_apply_mk]
  change MonoidHom.transfer
      ((TopologicalAbelianization.mk M.toSubgroup).comp r.toMulEquiv.toMonoidHom) g =
    openNormalTransferTopologicalAbelianizationPre M (e g)
  rw [openNormalTransferPre_eq_transfer]
  exact ClassFormation.transfer_character_through_range_equiv
    e.toMulEquiv.toMonoidHom e.surjective N.toSubgroup hker M.toSubgroup
    r.toMulEquiv.toMonoidHom r.surjective (MulEquiv.refl M.toSubgroup) hr
    (TopologicalAbelianization.mk M.toSubgroup) g

end Restriction

section ArithmeticPreimages

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (U : OpenNormalSubgroup Γ)

/-- The original arithmetic preimage defining a finite constant cover. -/
def arithmeticPreimageCover : OpenNormalSubgroup P :=
  OpenNormalSubgroup.comap π.toMonoidHom π.continuous_toFun U

omit [IsTopologicalGroup P] in
/-- Every original arithmetic preimage contains the full original geometric kernel. -/
theorem ker_le_arithmeticPreimageCover :
    π.toMonoidHom.ker ≤ (arithmeticPreimageCover π U).toSubgroup := by
  intro g hg
  change π g ∈ U
  change π g = 1 at hg
  rw [hg]
  exact U.one_mem

/-- The actual image of an arithmetic preimage cover in the original first quotient. -/
def arithmeticPreimageFirstCover : OpenNormalSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) :=
  arithmeticFirstCoverImage π.toMonoidHom.ker (arithmeticPreimageCover π U)
    (ker_le_arithmeticPreimageCover π U)

/-- The original arithmetic marking detects the actual first image cover,
with no choice of coset representative. -/
theorem mem_arithmeticPreimageFirstCover (g : ArithmeticFirstQuotient π.toMonoidHom.ker) :
    g ∈ arithmeticPreimageFirstCover π U ↔ arithmeticFirstProjection π g ∈ U := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) g
  change p ∈
      (((arithmeticPreimageCover π U).toSubgroup.map
        (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).comap
          (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom) ↔ π p ∈ U
  rw [Subgroup.comap_map_eq_self
    (arithmeticFirstMk_ker_le_cover π.toMonoidHom.ker (arithmeticPreimageCover π U)
      (ker_le_arithmeticPreimageCover π U))]
  rfl

end ArithmeticPreimages

section MarkedFirst

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
    (e : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticFirstProjection π' (e g) = arithmeticFirstProjection π g)
    (U : OpenNormalSubgroup Γ)

/-- A marked first-quotient isomorphism restricts to the original image
covers of the same arithmetic open subgroup. -/
def arithmeticPreimageFirstCoverEquiv :
    (arithmeticPreimageFirstCover π U).toSubgroup ≃ₜ*
      (arithmeticPreimageFirstCover π' U).toSubgroup :=
  subgroupEquivOfMem e (arithmeticPreimageFirstCover π U).toSubgroup
    (arithmeticPreimageFirstCover π' U).toSubgroup (by
      intro g
      exact (mem_arithmeticPreimageFirstCover π U g).trans
        ((show arithmeticFirstProjection π g ∈ U ↔
            arithmeticFirstProjection π' (e g) ∈ U by rw [he]).trans
          (mem_arithmeticPreimageFirstCover π' U (e g)).symm))

/-- The restricted first isomorphism retains the original first representative. -/
theorem arithmeticPreimageFirstCoverEquiv_val
    (g : (arithmeticPreimageFirstCover π U).toSubgroup) :
    (arithmeticPreimageFirstCoverEquiv π π' e he U g).val = e g.val := rfl

variable [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q]
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]

/-- The actual original finite-cover abelianization isomorphism extracted
from the single marked first-quotient isomorphism. -/
def arithmeticPreimageCoverAbelianEquivOfFirst :
    TopologicalAbelianization (arithmeticPreimageCover π U).toSubgroup ≃ₜ*
      TopologicalAbelianization (arithmeticPreimageCover π' U).toSubgroup :=
  (arithmeticFirstCoverAbelianizationEquiv π.toMonoidHom.ker (arithmeticPreimageCover π U)
    (ker_le_arithmeticPreimageCover π U)).trans
      ((TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' e he U)).trans
        (arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
          (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)).symm)

/-- The constructed original cover isomorphism is the given restricted
first-quotient isomorphism under the actual cover comparisons. -/
theorem arithmeticPreimageCoverAbelianEquivOfFirst_comparison
    (z : TopologicalAbelianization (arithmeticPreimageCover π U).toSubgroup) :
    arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
        (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)
        (arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U z) =
      TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' e he U)
        (arithmeticFirstCoverAbelianizationEquiv π.toMonoidHom.ker
          (arithmeticPreimageCover π U) (ker_le_arithmeticPreimageCover π U) z) := by
  change arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
      (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)
      ((arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
        (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)).symm _) = _
  exact (arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
    (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)).apply_symm_apply _

/-- Agreement of the original first representatives computes the reconstructed
abelian map on the original finite arithmetic-cover subgroups. -/
theorem arithmeticPreimageCoverAbelianEquivOfFirst_mk_of_first_eq
    (g : (arithmeticPreimageCover π U).toSubgroup)
    (h : (arithmeticPreimageCover π' U).toSubgroup)
    (hgh : e (arithmeticFirstMk π.toMonoidHom.ker g.val) =
      arithmeticFirstMk π'.toMonoidHom.ker h.val) :
    arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U
        (TopologicalAbelianization.mk (arithmeticPreimageCover π U).toSubgroup g) =
      TopologicalAbelianization.mk (arithmeticPreimageCover π' U).toSubgroup h := by
  apply (arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
    (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)).injective
  rw [arithmeticPreimageCoverAbelianEquivOfFirst_comparison]
  let g₁ : (arithmeticPreimageFirstCover π U).toSubgroup :=
    arithmeticFirstCoverMap π.toMonoidHom.ker (arithmeticPreimageCover π U)
      (ker_le_arithmeticPreimageCover π U) g
  let h₁ : (arithmeticPreimageFirstCover π' U).toSubgroup :=
    arithmeticFirstCoverMap π'.toMonoidHom.ker (arithmeticPreimageCover π' U)
      (ker_le_arithmeticPreimageCover π' U) h
  change TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' e he U)
      (TopologicalAbelianization.mk (arithmeticPreimageFirstCover π U).toSubgroup g₁) =
    TopologicalAbelianization.mk (arithmeticPreimageFirstCover π' U).toSubgroup h₁
  rw [TopologicalAbelianization.congr_apply_mk]
  apply congrArg (TopologicalAbelianization.mk
    (arithmeticPreimageFirstCover π' U).toSubgroup)
  apply Subtype.ext
  exact hgh

/-- Original transfer into every actual finite arithmetic preimage
commutes with the isomorphisms extracted from the marked first quotient.
Transfer covariance is a conclusion of the construction. -/
theorem arithmeticPreimageCoverAbelianEquivOfFirst_transfer :
    have _ : Finite (P ⧸ (arithmeticPreimageCover π U).toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen
        (arithmeticPreimageCover π U).toSubgroup (arithmeticPreimageCover π U).isOpen'
    have _ : Finite (Q ⧸ (arithmeticPreimageCover π' U).toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen
        (arithmeticPreimageCover π' U).toSubgroup (arithmeticPreimageCover π' U).isOpen'
    ∀ z : TopologicalAbelianization P,
      arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U
          (openNormalTransferTopologicalAbelianization (arithmeticPreimageCover π U) z) =
        openNormalTransferTopologicalAbelianization (arithmeticPreimageCover π' U)
          (arithmeticAbelianEquivOfFirst π.toMonoidHom.ker π'.toMonoidHom.ker e z) := by
  intro hPfinite hQfinite z
  have hPfirst : Finite
      (ArithmeticFirstQuotient π.toMonoidHom.ker ⧸
        (arithmeticPreimageFirstCover π U).toSubgroup) :=
    finite_openNormalQuotientImage (arithmeticFirstMk π.toMonoidHom.ker)
      (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel π.toMonoidHom.ker))
      (arithmeticPreimageCover π U)
      (arithmeticFirstMk_ker_le_cover π.toMonoidHom.ker (arithmeticPreimageCover π U)
        (ker_le_arithmeticPreimageCover π U))
  have hQfirst : Finite
      (ArithmeticFirstQuotient π'.toMonoidHom.ker ⧸
        (arithmeticPreimageFirstCover π' U).toSubgroup) :=
    finite_openNormalQuotientImage (arithmeticFirstMk π'.toMonoidHom.ker)
      (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel π'.toMonoidHom.ker))
      (arithmeticPreimageCover π' U)
      (arithmeticFirstMk_ker_le_cover π'.toMonoidHom.ker (arithmeticPreimageCover π' U)
        (ker_le_arithmeticPreimageCover π' U))
  apply (arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
    (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U)).injective
  rw [arithmeticPreimageCoverAbelianEquivOfFirst_comparison,
    arithmeticFirstCover_transfer, arithmeticFirstCover_transfer,
    arithmeticAbelianEquivOfFirst_comparison]
  exact transfer_congr_original_subgroups e
    (arithmeticPreimageFirstCover π U) (arithmeticPreimageFirstCover π' U)
    (arithmeticPreimageFirstCoverEquiv π π' e he U)
    (arithmeticPreimageFirstCoverEquiv_val π π' e he U)
    ((arithmeticFirstAbelianizationEquiv π.toMonoidHom.ker).symm z)

end MarkedFirst

end ProCGroups.Abelian
