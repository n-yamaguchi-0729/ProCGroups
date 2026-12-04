/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaCoverComparison
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# The actual image subgroup and the quotient action

The image is the range of the restricted mixed quotient projection, with its subspace
topology. The quotient action is constructed from conjugation; its transport to the image is
checked on the original subgroup representatives.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open scoped commutatorElement

universe u

namespace AbelianProSigmaQuotient

variable (sigma : Set ℕ)
variable {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]

/-- A topological group isomorphism induces an isomorphism of abelian pro-Σ quotients. -/
noncomputable def congr (e : A ≃ₜ* B) :
    AbelianProSigmaQuotient sigma A ≃ₜ* AbelianProSigmaQuotient sigma B :=
  ContinuousMulEquiv.ofHomInv
    (map sigma (ContinuousMonoidHom.toContinuousMonoidHom e))
    (map sigma (ContinuousMonoidHom.toContinuousMonoidHom e.symm))
    (by
      intro a
      obtain ⟨x, rfl⟩ := surjective_mk sigma A a
      exact congrArg (mk sigma A) (e.symm_apply_apply x))
    (by
      intro b
      obtain ⟨y, rfl⟩ := surjective_mk sigma B b
      exact congrArg (mk sigma B) (e.apply_symm_apply y))

/-- The induced equivalence uses the original isomorphism on representatives. -/
@[simp] theorem congr_apply_mk (e : A ≃ₜ* B) (a : A) :
    congr sigma e (mk sigma A a) = mk sigma B (e a) := rfl

end AbelianProSigmaQuotient

namespace MixedAbelianProSigma

variable (sigma : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

instance quotient_t2Space : T2Space (Quotient (G := G) sigma) := by
  have : IsClosed (kernel sigma G : Set G) := kernel_isClosed sigma
  infer_instance

/-- Restrict the actual mixed quotient projection to a cover subgroup. -/
noncomputable def coverImageMap (H : Subgroup G) : H →ₜ* Quotient (G := G) sigma :=
  { toMonoidHom := (QuotientGroup.mk' (kernel sigma G)).comp H.subtype
    continuous_toFun := QuotientGroup.continuous_mk.comp continuous_subtype_val }

/-- The actual image subgroup in the mixed quotient. -/
def quotientCoverImage (H : Subgroup G) : Subgroup (Quotient (G := G) sigma) :=
  (coverImageMap sigma H).toMonoidHom.range

/-- The restricted projection, with the actual image as its codomain. -/
noncomputable def coverImageMk (H : Subgroup G) : H →ₜ* quotientCoverImage sigma H :=
  ContinuousMonoidHom.rangeRestrict (coverImageMap sigma H)

instance quotientCoverImage_compactSpace (H : Subgroup G) [CompactSpace H] :
    CompactSpace (quotientCoverImage sigma H) :=
  Function.Surjective.compactSpace (coverImageMk sigma H).continuous_toFun
    (coverImageMap sigma H).toMonoidHom.rangeRestrict_surjective

omit [T2Space G] in
/-- The first-isomorphism kernel is exactly the previously constructed restricted kernel. -/
theorem ker_coverImageMk (H : Subgroup G) :
    (coverImageMk sigma H).toMonoidHom.ker = coverKernel sigma H := by
  ext x
  change (coverImageMk sigma H x = 1) ↔ (x : G) ∈ kernel sigma G
  rw [← QuotientGroup.eq_one_iff (N := kernel sigma G) (x : G)]
  exact Subtype.ext_iff

/-- The canonical quotient presentation is topologically isomorphic to the actual image. -/
noncomputable def quotientCoverImageEquiv (H : Subgroup G) [CompactSpace H] :
    CoverQuotient sigma H ≃ₜ* quotientCoverImage sigma H := by
  let f : CoverQuotient sigma H →ₜ* quotientCoverImage sigma H :=
    QuotientGroup.liftₜ (coverKernel sigma H) (coverImageMk sigma H)
      (ker_coverImageMk sigma H).symm.le
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun ⟨?_, ?_⟩
  · exact (QuotientGroup.injective_lift_iff (coverKernel sigma H)
      (coverImageMk sigma H).toMonoidHom (ker_coverImageMk sigma H).symm.le).mpr
        (ker_coverImageMk sigma H).symm
  · intro y
    obtain ⟨x, rfl⟩ := (coverImageMap sigma H).toMonoidHom.rangeRestrict_surjective y
    exact ⟨coverMk sigma H x, rfl⟩

/-- The topological image identification is induced by the original quotient projection. -/
@[simp] theorem quotientCoverImageEquiv_apply_mk (H : Subgroup G) [CompactSpace H] (x : H) :
    quotientCoverImageEquiv sigma H (coverMk sigma H x) = coverImageMk sigma H x := rfl

variable [TotallyDisconnectedSpace G]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Containment of the closed commutator supplies normality; it is not an extra hypothesis. -/
theorem normal_of_closedCommutator_le {H : Subgroup G}
    (hH : Subgroup.closedCommutator G ≤ H) : H.Normal := by
  constructor
  intro x hx g
  have hc : ⁅g, x⁆ ∈ H := hH (Subgroup.commutator_le_closedCommutator G
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)))
  have hm := H.mul_mem hc hx
  simpa only [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one] using hm

/-- The isomorphism with the actual image subgroup as target. -/
noncomputable def abelianProSigmaImageEquiv {H : Subgroup G} [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) :
    AbelianProSigmaQuotient sigma H ≃ₜ*
      AbelianProSigmaQuotient sigma (quotientCoverImage sigma H) :=
  (abelianProSigmaEquiv sigma hH).trans
    (AbelianProSigmaQuotient.congr sigma (quotientCoverImageEquiv sigma H))

/-- The image comparison is the natural map on subgroup representatives. -/
@[simp] theorem abelianProSigmaImageEquiv_apply_mk {H : Subgroup G} [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) (x : H) :
    abelianProSigmaImageEquiv sigma hH (AbelianProSigmaQuotient.mk sigma H x) =
      AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma H)
          (coverImageMk sigma H x) := rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Ambient conjugation acts on the actual abelian pro-Σ quotient of a normal subgroup. -/
noncomputable def abelianConjugation (H : Subgroup G) [H.Normal] [CompactSpace H] :
    G →* MulAut (AbelianProSigmaQuotient sigma H) where
  toFun g := (AbelianProSigmaQuotient.congr sigma
    (Subgroup.conjNormalContinuousMulEquiv H g)).toMulEquiv
  map_one' := by
    ext a
    obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma H a
    change AbelianProSigmaQuotient.mk sigma H (MulAut.conjNormal (H := H) 1 x) = _
    rw [map_one, MulAut.one_apply]
    rfl
  map_mul' g h := by
    ext a
    obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma H a
    change AbelianProSigmaQuotient.mk sigma H (MulAut.conjNormal (H := H) (g * h) x) =
      AbelianProSigmaQuotient.mk sigma H
        (MulAut.conjNormal (H := H) g (MulAut.conjNormal (H := H) h x))
    rw [map_mul, MulAut.mul_apply]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Conjugation descends to an explicit action of G/H, since H acts trivially. -/
noncomputable def quotientAbelianConjugation (H : Subgroup G) [H.Normal] [CompactSpace H] :
    G ⧸ H →* MulAut (AbelianProSigmaQuotient sigma H) :=
  QuotientGroup.lift H (abelianConjugation sigma H) (by
    intro h hh
    ext a
    exact abelianProSigma_map_conjugation_self sigma (⟨h, hh⟩ : H) a)

/-- The action on the image is transported through the natural topological isomorphism. -/
noncomputable def quotientImageConjugation {H : Subgroup G} [H.Normal] [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) :
    G ⧸ H →* MulAut (AbelianProSigmaQuotient sigma (quotientCoverImage sigma H)) :=
  (MulAut.congr (abelianProSigmaImageEquiv sigma hH).toMulEquiv).toMonoidHom.comp
    (quotientAbelianConjugation sigma H)

/-- The comparison intertwines the explicit G/H actions. -/
theorem abelianProSigmaImageEquiv_equivariant {H : Subgroup G} [H.Normal] [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) (q : G ⧸ H)
    (a : AbelianProSigmaQuotient sigma H) :
    abelianProSigmaImageEquiv sigma hH (quotientAbelianConjugation sigma H q a) =
      quotientImageConjugation sigma hH q (abelianProSigmaImageEquiv sigma hH a) := by
  change _ = abelianProSigmaImageEquiv sigma hH
    (quotientAbelianConjugation sigma H q
      ((abelianProSigmaImageEquiv sigma hH).symm (abelianProSigmaImageEquiv sigma hH a)))
  rw [ContinuousMulEquiv.symm_apply_apply]

/-- On image representatives the transported action is the original ambient conjugation. -/
theorem quotientImageConjugation_apply_mk {H : Subgroup G} [H.Normal] [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) (g : G) (x : H) :
    quotientImageConjugation sigma hH (QuotientGroup.mk' H g)
        (AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma H)
          (coverImageMk sigma H x)) =
      AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma H)
        (coverImageMk sigma H (MixedAbelianProP.conjugation H g x)) := by
  rw [← abelianProSigmaImageEquiv_apply_mk sigma hH x,
    ← abelianProSigmaImageEquiv_equivariant]
  rfl

/-- A closed subgroup containing the commutator has an equivariant abelian pro-Σ comparison with
its image. Both quotient actions are specified on the original representatives. -/
theorem exists_equivariant_abelianProSigmaImageEquiv (H : Subgroup G)
    (hclosed : IsClosed (H : Set G))
    (hH : Subgroup.closedCommutator G ≤ H) :
    let : H.Normal := normal_of_closedCommutator_le hH
    ∃ e : AbelianProSigmaQuotient sigma H ≃ₜ*
        AbelianProSigmaQuotient sigma (quotientCoverImage sigma H),
      (∀ x : H, e (AbelianProSigmaQuotient.mk sigma H x) =
        AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma H)
          (coverImageMk sigma H x)) ∧
      ∃ (ρ : G ⧸ H →* MulAut (AbelianProSigmaQuotient sigma H))
        (ρ' : G ⧸ H →* MulAut (AbelianProSigmaQuotient sigma (quotientCoverImage sigma H))),
        (∀ g x, ρ (QuotientGroup.mk' H g) (AbelianProSigmaQuotient.mk sigma H x) =
          AbelianProSigmaQuotient.mk sigma H (MixedAbelianProP.conjugation H g x)) ∧
        (∀ g x, ρ' (QuotientGroup.mk' H g)
          (AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma H)
          (coverImageMk sigma H x)) =
          AbelianProSigmaQuotient.mk sigma (quotientCoverImage sigma H)
            (coverImageMk sigma H (MixedAbelianProP.conjugation H g x))) ∧
        ∀ q a, e (ρ q a) = ρ' q (e a) := by
  let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  intro
  exact ⟨abelianProSigmaImageEquiv sigma hH,
    abelianProSigmaImageEquiv_apply_mk sigma hH,
    quotientAbelianConjugation sigma H, quotientImageConjugation sigma hH,
    (fun _ _ => rfl), quotientImageConjugation_apply_mk sigma hH,
    abelianProSigmaImageEquiv_equivariant sigma hH⟩

end MixedAbelianProSigma
end ProCGroups.Abelian
