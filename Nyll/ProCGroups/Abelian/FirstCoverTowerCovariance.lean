/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.TransferThroughCoverEquiv

/-!
# Original transfer between any two finite constant covers

For two nested original open normal subgroups, transfer lands in the
smaller original subgroup through its literal inclusion. Passing to the
original first quotient retains this relative transfer, as well as each
cover's full abelianization.

Consequently one marked first isomorphism intertwines transfer between
every pair of nested arithmetic preimages. This supplies all transitions
of a cofinal constant-stage system; no reconstruction at its bottom stage
and no comparison of an iterated covering scheme is needed.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.FiniteStepSolvableQuotients

universe u v

local instance compactOpenNormalSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (N : OpenNormalSubgroup G) : CompactSpace N.toSubgroup :=
  isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen N.toSubgroup N.isOpen').isCompact

local instance finiteOpenNormalQuotient
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (N : OpenNormalSubgroup G) : Finite (G ⧸ N.toSubgroup) :=
  Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen'

section Inclusion

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N M : OpenNormalSubgroup G) (hNM : N.toSubgroup ≤ M.toSubgroup)

/-- The original smaller subgroup as an open normal subgroup of the
original larger subgroup. -/
def openNormalInclusion : OpenNormalSubgroup M.toSubgroup :=
  OpenNormalSubgroup.comap M.toSubgroup.subtype continuous_subtype_val N

/-- The original smaller subgroup and its literal subgroup inside the
larger one have exactly the same original group representatives. -/
def openNormalInclusionEquiv : N.toSubgroup ≃ₜ* (openNormalInclusion N M).toSubgroup where
  toMulEquiv :=
    { toFun := fun x => ⟨⟨x.val, hNM x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable [CompactSpace G]

/-- Original transfer from one actual open normal subgroup to a smaller
one, with target its original full topological abelianization. -/
def openNormalInclusionTransfer :
    TopologicalAbelianization M.toSubgroup →ₜ* TopologicalAbelianization N.toSubgroup :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (TopologicalAbelianization.congr (openNormalInclusionEquiv N M hNM)).symm).comp
      (openNormalTransferTopologicalAbelianization (openNormalInclusion N M))

end Inclusion

section Equivariance

variable {G H : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (N M : OpenNormalSubgroup G) (hNM : N.toSubgroup ≤ M.toSubgroup)
  (N' M' : OpenNormalSubgroup H) (hNM' : N'.toSubgroup ≤ M'.toSubgroup)
  (eN : N.toSubgroup ≃ₜ* N'.toSubgroup) (eM : M.toSubgroup ≃ₜ* M'.toSubgroup)
  (he : ∀ x : N.toSubgroup,
    (eM (⟨x.val, hNM x.property⟩ : M.toSubgroup)).val = (eN x).val)

include he in
/-- Original relative transfer is natural under equivalences of the
actual original nested subgroups, with their literal inclusion square. -/
theorem openNormalInclusionTransfer_equiv (a : TopologicalAbelianization M.toSubgroup) :
    TopologicalAbelianization.congr eN (openNormalInclusionTransfer N M hNM a) =
      openNormalInclusionTransfer N' M' hNM' (TopologicalAbelianization.congr eM a) := by
  let f := ContinuousMonoidHom.toContinuousMonoidHom eM
  let g := ContinuousMonoidHom.toContinuousMonoidHom eN
  have hker : f.toMonoidHom.ker ≤ (openNormalInclusion N M).toSubgroup := by
    intro x hx
    have hxone : x = 1 := eM.injective (hx.trans eM.map_one.symm)
    rw [hxone]
    exact (openNormalInclusion N M).one_mem
  have hsquare (x : N.toSubgroup) :
      (openNormalInclusionEquiv N' M' hNM' (g x)).val =
        f (openNormalInclusionEquiv N M hNM x).val := by
    apply Subtype.ext
    exact (he x).symm
  exact openNormalTransfer_through_cover_equivalences f eM.surjective
    (openNormalInclusion N M) (openNormalInclusion N' M') hker
    (openNormalInclusionEquiv N M hNM) (openNormalInclusionEquiv N' M' hNM')
    g eN.surjective hsquare a

end Equivariance

section FirstImages

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P]
  (D : Subgroup P) [D.Normal] [CompactSpace D]
  (N M : OpenNormalSubgroup P) (hDN : D ≤ N.toSubgroup)
  (hNM : N.toSubgroup ≤ M.toSubgroup)

local notation "hDM" => hDN.trans hNM
local notation "N₁" => arithmeticFirstCoverImage D N hDN
local notation "M₁" => arithmeticFirstCoverImage D M hDM

omit [CompactSpace P] [T2Space P] [CompactSpace D] in
include hNM in
/-- Original first images preserve the literal inclusion of finite
constant-cover subgroups. -/
theorem arithmeticFirstCoverImage_mono : (N₁).toSubgroup ≤ (M₁).toSubgroup :=
  Subgroup.map_mono hNM

/-- The original first quotient retains transfer between every pair of
original finite constant covers, on their original full abelianizations. -/
theorem arithmeticFirstCoverAbelianizationEquiv_inclusion_transfer
    (a : TopologicalAbelianization M.toSubgroup) :
    arithmeticFirstCoverAbelianizationEquiv D N hDN
        (openNormalInclusionTransfer N M hNM a) =
      openNormalInclusionTransfer N₁ M₁ (arithmeticFirstCoverImage_mono D N M hDN hNM)
        (arithmeticFirstCoverAbelianizationEquiv D M hDM a) := by
  let f := arithmeticFirstCoverMap D M hDM
  let g := arithmeticFirstCoverMap D N hDN
  have hf : Function.Surjective f := arithmeticFirstCoverMap_surjective D M hDM
  have hg : Function.Surjective g := arithmeticFirstCoverMap_surjective D N hDN
  have hker : f.toMonoidHom.ker ≤ (openNormalInclusion N M).toSubgroup := by
    intro x hx
    exact arithmeticFirstMk_ker_le_cover D N hDN (congrArg Subtype.val hx)
  have hsquare (x : N.toSubgroup) :
      (openNormalInclusionEquiv N₁ M₁ (arithmeticFirstCoverImage_mono D N M hDN hNM)
        (g x)).val = f (openNormalInclusionEquiv N M hNM x).val := by
    apply Subtype.ext
    rfl
  exact openNormalTransfer_through_cover_equivalences f hf
    (openNormalInclusion N M) (openNormalInclusion N₁ M₁) hker
    (openNormalInclusionEquiv N M hNM)
    (openNormalInclusionEquiv N₁ M₁ (arithmeticFirstCoverImage_mono D N M hDN hNM))
    g hg hsquare a

end FirstImages

section ArithmeticPreimages

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
    ArithmeticFirstQuotient π'.toMonoidHom.ker)
  (he : ∀ x, arithmeticFirstProjection π' (e x) = arithmeticFirstProjection π x)
  (U V : OpenNormalSubgroup Γ) (hUV : U.toSubgroup ≤ V.toSubgroup)

omit [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [CompactSpace π.toMonoidHom.ker] in
include hUV in
/-- Original inverse images retain the original arithmetic subgroup inclusion. -/
theorem arithmeticPreimageCover_mono :
    (arithmeticPreimageCover π U).toSubgroup ≤ (arithmeticPreimageCover π V).toSubgroup :=
  fun _ hx => hUV hx

local notation "N" => arithmeticPreimageCover π U
local notation "M" => arithmeticPreimageCover π V
local notation "N'" => arithmeticPreimageCover π' U
local notation "M'" => arithmeticPreimageCover π' V
local notation "hNM" => arithmeticPreimageCover_mono π U V hUV
local notation "hNM'" => arithmeticPreimageCover_mono π' U V hUV

/-- The same original marked first isomorphism intertwines actual
transfer between any nested arithmetic preimages. This is the complete
finite-stage transfer coherence, including a cofinal tail whose bottom
curve has too few distinct closed boundary points. -/
theorem arithmeticPreimageCoverAbelianEquivOfFirst_inclusion_transfer
    (a : TopologicalAbelianization (M).toSubgroup) :
    arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U
        (openNormalInclusionTransfer N M hNM a) =
      openNormalInclusionTransfer N' M' hNM'
        (arithmeticPreimageCoverAbelianEquivOfFirst π π' e he V a) := by
  apply (arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker N'
    (ker_le_arithmeticPreimageCover π' U)).injective
  rw [arithmeticPreimageCoverAbelianEquivOfFirst_comparison,
    arithmeticFirstCoverAbelianizationEquiv_inclusion_transfer,
    arithmeticFirstCoverAbelianizationEquiv_inclusion_transfer,
    arithmeticPreimageCoverAbelianEquivOfFirst_comparison]
  apply openNormalInclusionTransfer_equiv
  intro x
  rfl

end ArithmeticPreimages

end ProCGroups.Abelian
