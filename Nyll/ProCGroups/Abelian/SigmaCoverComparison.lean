/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma

/-!
# Abelian pro-Σ quotients of subgroups containing the commutator

`CoverQuotient sigma H` is `H / (H ∩ kernel sigma G)`, the canonical quotient presentation
of the image of H. The proof uses the universal property twice; it does not assemble p-adic
characters.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC

universe u

variable (sigma : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- The restricted mixed kernel is closed in every subgroup. -/
theorem coverKernel_isClosed (H : Subgroup G) : IsClosed (coverKernel sigma H : Set H) :=
  (kernel_isClosed sigma).preimage continuous_subtypeVal

instance coverQuotient_t2Space (H : Subgroup G) : T2Space (CoverQuotient sigma H) := by
  have : IsClosed (coverKernel sigma H : Set H) := coverKernel_isClosed sigma H
  infer_instance

omit [T2Space G] in
/-- Every abelian pro-Σ character of H kills the actual mixed kernel when G′ ≤ H. -/
theorem coverKernel_le_ker {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A) :
    coverKernel sigma H ≤ f.toMonoidHom.ker := by
  have : CompactSpace (Subgroup.closedCommutator G) :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  intro x hx
  obtain ⟨d, hd, hdx⟩ := hx
  have hdk : d ∈ AbelianProSigmaQuotient.kernel sigma (Subgroup.closedCommutator G) :=
    (QuotientGroup.eq_one_iff
      (N := proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
        (TopologicalAbelianization (Subgroup.closedCommutator G)))
      (TopologicalAbelianization.mk (Subgroup.closedCommutator G) d)).mpr hd
  have hkill := AbelianProSigmaQuotient.kernel_le_ker sigma
    (f.comp (MixedAbelianProP.derivedInclusion hH)) hA hdk
  have hinc : MixedAbelianProP.derivedInclusion hH d = x := Subtype.ext hdx
  change f (MixedAbelianProP.derivedInclusion hH d) = 1 at hkill
  change f x = 1
  rwa [hinc] at hkill

/-- Descend an actual character through the mixed image of H. -/
def descend {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A) :
    CoverQuotient sigma H →ₜ* A :=
  QuotientGroup.liftₜ (coverKernel sigma H) f (coverKernel_le_ker sigma hH f hA)

variable [TotallyDisconnectedSpace G]

instance coverQuotient_totallyDisconnectedSpace (H : Subgroup G) [CompactSpace H] :
    TotallyDisconnectedSpace (CoverQuotient sigma H) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (coverKernel sigma H) (coverKernel_isClosed sigma H)

/-- The canonical quotient presentation preserves the image subgroup's abelian pro-Σ quotient. -/
def abelianProSigmaEquiv {H : Subgroup G} [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) :
    AbelianProSigmaQuotient sigma H ≃ₜ*
      AbelianProSigmaQuotient sigma (CoverQuotient sigma H) := by
  let f := AbelianProSigmaQuotient.map sigma (coverMk sigma H)
  let g := AbelianProSigmaQuotient.lift sigma
    (descend sigma hH (AbelianProSigmaQuotient.mk sigma H)
      (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma H))
    (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma H)
  exact ContinuousMulEquiv.ofHomInv f g
    (by
      intro a
      obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma H a
      rfl)
    (by
      intro a
      obtain ⟨q, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma (CoverQuotient sigma H) a
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel sigma H) q
      rfl)

/-- The comparison is induced by the original quotient map, on every representative. -/
@[simp] theorem abelianProSigmaEquiv_apply_mk {H : Subgroup G} [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) (x : H) :
    abelianProSigmaEquiv sigma hH (AbelianProSigmaQuotient.mk sigma H x) =
      AbelianProSigmaQuotient.mk sigma (CoverQuotient sigma H) (coverMk sigma H x) := rfl

/-- Ambient conjugation descends through the actual mixed kernel. -/
def coverConjugation (H : Subgroup G) [H.Normal] (g : G) :
    CoverQuotient sigma H →ₜ* CoverQuotient sigma H :=
  QuotientGroup.mapContinuousMonoidHom
    (N := coverKernel sigma H) (M := coverKernel sigma H)
    (MixedAbelianProP.conjugation H g) (by
      intro x hx
      let c : G →ₜ* G :=
        { toMonoidHom := (MulAut.conj g).toMonoidHom
          continuous_toFun := IsTopologicalGroup.continuous_conj (G := G) g }
      exact map_kernel_le sigma c ⟨(x : G), hx, rfl⟩)

/-- The comparison intertwines actual ambient conjugations. -/
theorem abelianProSigmaEquiv_conjugation {H : Subgroup G} [H.Normal] [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) (g : G)
    (a : AbelianProSigmaQuotient sigma H) :
    abelianProSigmaEquiv sigma hH
        (AbelianProSigmaQuotient.map sigma (MixedAbelianProP.conjugation H g) a) =
      AbelianProSigmaQuotient.map sigma (coverConjugation sigma H g)
        (abelianProSigmaEquiv sigma hH a) := by
  obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma H a
  rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Conjugation by H itself is trivial, so the source action factors through G/H. -/
theorem abelianProSigma_map_conjugation_self {H : Subgroup G} [H.Normal] [CompactSpace H]
    (h : H) (a : AbelianProSigmaQuotient sigma H) :
    AbelianProSigmaQuotient.map sigma (MixedAbelianProP.conjugation H (h : G)) a = a := by
  obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma H a
  change AbelianProSigmaQuotient.mk sigma H (h * x * h⁻¹) =
    AbelianProSigmaQuotient.mk sigma H x
  rw [map_mul, map_mul, map_inv, mul_comm (AbelianProSigmaQuotient.mk sigma H h),
    mul_assoc, mul_inv_cancel, mul_one]

end ProCGroups.Abelian.MixedAbelianProSigma
