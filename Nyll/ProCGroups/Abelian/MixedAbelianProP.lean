/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# The mixed quotient and abelian pro-p quotients of its covers

For a compact Hausdorff group `G`, let `D` be its closed commutator subgroup.
The actual kernel of `D → Dᵃᵇ,ᵖ`, regarded as a subgroup of `G`, is closed
and normal. If `D ≤ H`, restricting a continuous abelian pro-p character of
`H` to `D` proves that this character kills that kernel. We construct its
unique descent and the resulting equivalence
`Hᵃᵇ,ᵖ ≃ (H / Nₚ)ᵃᵇ,ᵖ`, including compatibility with subgroup inclusions
and ambient conjugation. No kernel-annihilation hypothesis is imposed on
the character.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProP

open ProC

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The kernel of `G′ → (G′)ᵃᵇ,ᵖ`, embedded into the original group. -/
def kernel (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subgroup G :=
  (AbelianProPQuotient.kernel p (Subgroup.closedCommutator G)).map
    (Subgroup.closedCommutator G).subtype

/-- The mixed kernel lies in the full closed commutator; the first abelian layer is retained. -/
theorem kernel_le_closedCommutator : kernel p G ≤ Subgroup.closedCommutator G := by
  rintro x ⟨d, _, rfl⟩
  exact d.property

/-- Restriction of an actual continuous homomorphism to closed commutators. -/
def derivedMap
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (f : G →ₜ* G') : Subgroup.closedCommutator G →ₜ* Subgroup.closedCommutator G' where
  toFun x := ⟨f x, Subgroup.closedCommutator_map_le f ⟨x, x.property, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    exact f.map_one
  map_mul' x y := by
    apply Subtype.ext
    exact f.map_mul x y
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact f.continuous_toFun.comp continuous_subtype_val

variable [CompactSpace G]

private theorem compactSpace_closedCommutator : CompactSpace (Subgroup.closedCommutator G) :=
  (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace

attribute [local instance] compactSpace_closedCommutator

/-- Continuous homomorphisms preserve the actual mixed kernel. -/
theorem map_kernel_le
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (f : G →ₜ* G') : (kernel p G).map f.toMonoidHom ≤ kernel p G' := by
  rintro y ⟨x, ⟨d, hd, rfl⟩, rfl⟩
  exact ⟨derivedMap f d,
    AbelianProPQuotient.map_kernel_le p (derivedMap f) ⟨d, hd, rfl⟩, rfl⟩

/-- Normality follows from functoriality for actual continuous inner automorphisms. -/
instance kernel_normal : (kernel p G).Normal := by
  refine ⟨?_⟩
  intro x hx g
  let c : G →ₜ* G :=
    { toMonoidHom := (MulAut.conj g).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj (G := G) g }
  exact map_kernel_le p c ⟨x, hx, rfl⟩

variable [T2Space G]

/-- The actual mixed kernel is closed, since its intrinsic kernel is compact. -/
theorem kernel_isClosed : IsClosed (kernel p G : Set G) := by
  have hcompact := (AbelianProPQuotient.kernel_isClosed p
    (Subgroup.closedCommutator G)).isCompact
  change IsClosed ((Subgroup.closedCommutator G).subtype ''
    (AbelianProPQuotient.kernel p (Subgroup.closedCommutator G) :
      Set (Subgroup.closedCommutator G)))
  exact (hcompact.image
    (show Continuous ((Subgroup.closedCommutator G).subtype :
      Subgroup.closedCommutator G → G) from continuous_subtype_val)).isClosed

/-- The geometric mixed quotient, keeping the full first abelian layer. -/
abbrev Quotient := G ⧸ kernel p G

/-- The actual mixed kernel as a normal subgroup of a cover subgroup. -/
def coverKernel (H : Subgroup G) : Subgroup H := (kernel p G).subgroupOf H

instance coverKernel_normal (H : Subgroup G) : (coverKernel p H).Normal := by
  dsimp [coverKernel]
  infer_instance

/-- Closedness of the kernel inside a cover subgroup. -/
theorem coverKernel_isClosed (H : Subgroup G) : IsClosed (coverKernel p H : Set H) :=
  (kernel_isClosed p (G := G)).preimage continuous_subtype_val

/-- The quotient of the actual cover subgroup by the mixed kernel. -/
abbrev CoverQuotient (H : Subgroup G) := H ⧸ coverKernel p H

/-- The continuous projection from the actual cover subgroup. -/
def coverMk (H : Subgroup G) : H →ₜ* CoverQuotient p H :=
  { toMonoidHom := QuotientGroup.mk' (coverKernel p H)
    continuous_toFun := QuotientGroup.continuous_mk }

instance coverQuotient_t2Space (H : Subgroup G) : T2Space (CoverQuotient p H) := by
  have : IsClosed (coverKernel p H : Set H) := coverKernel_isClosed p H
  infer_instance

/-- The subgroup inclusion used to restrict a cover character to `G′`. -/
def derivedInclusion {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H) :
    Subgroup.closedCommutator G →ₜ* H :=
  { toMonoidHom := Subgroup.inclusion hH
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val }

omit [T2Space G] in
/-- Every continuous abelian pro-p character of a subgroup containing `G′`
kills the actual mixed kernel, by restricting the character to `G′`. -/
theorem coverKernel_le_ker
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    coverKernel p H ≤ f.toMonoidHom.ker := by
  intro x hx
  obtain ⟨d, hd, hdx⟩ := hx
  have hkill := AbelianProPQuotient.kernel_le_ker p
    (f.comp (derivedInclusion hH)) hA hd
  have hinc : derivedInclusion hH d = x := Subtype.ext hdx
  change f (derivedInclusion hH d) = 1 at hkill
  change f x = 1
  rwa [hinc] at hkill

/-- The continuous descent of a character, with annihilation proved from `G′ ≤ H`. -/
noncomputable def descend
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    CoverQuotient p H →ₜ* A :=
  QuotientGroup.liftₜ (coverKernel p H) f (coverKernel_le_ker p hH f hA)

omit [T2Space G] in
/-- Descent agrees with the original character on actual subgroup representatives. -/
@[simp] theorem descend_apply_mk
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A)
    (x : H) : descend p hH f hA (coverMk p H x) = f x := rfl

omit [T2Space G] in
/-- The descended map is uniquely determined by its pullback to the cover subgroup. -/
theorem descend_unique
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A)
    (g : CoverQuotient p H →ₜ* A)
    (hg : ∀ x : H, g (coverMk p H x) = f x) : g = descend p hH f hA := by
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
  exact hg x

/-- Actual continuous character groups are unchanged by the mixed quotient. -/
noncomputable def homEquiv
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    (CoverQuotient p H →ₜ* A) ≃ (H →ₜ* A) where
  toFun f := f.comp (coverMk p H)
  invFun f := descend p hH f hA
  left_inv f := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
    rfl
  right_inv f := by
    ext x
    rfl

/-- The continuous inclusion between two actual cover subgroups. -/
def inclusion {H K : Subgroup G} (hHK : H ≤ K) : H →ₜ* K :=
  { toMonoidHom := Subgroup.inclusion hHK
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val }

/-- A subgroup inclusion induces its actual map of mixed cover quotients. -/
def coverInclusion {H K : Subgroup G} (hHK : H ≤ K) :
    CoverQuotient p H →ₜ* CoverQuotient p K :=
  QuotientGroup.mapContinuousMonoidHom (N := coverKernel p H) (M := coverKernel p K)
    (inclusion hHK)
    (fun _ hx => hx)

omit [T2Space G] in
/-- The induced cover inclusion retains the original element. -/
@[simp] theorem coverInclusion_apply_mk {H K : Subgroup G} (hHK : H ≤ K) (x : H) :
    coverInclusion p hHK (coverMk p H x) = coverMk p K (inclusion hHK x) := rfl

omit [T2Space G] in
/-- Descent commutes with restriction between actual cover subgroups. -/
theorem descend_comp_inclusion
    {H K : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H) (hHK : H ≤ K)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : K →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    descend p hH (f.comp (inclusion hHK)) hA =
      (descend p (hH.trans hHK) f hA).comp (coverInclusion p hHK) := by
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
  rfl

/-- The restriction of an actual ambient continuous homomorphism to cover subgroups. -/
def restrictMap
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {H : Subgroup G} {K : Subgroup G'} (f : G →ₜ* G')
    (hHK : H ≤ K.comap f.toMonoidHom) : H →ₜ* K where
  toFun x := ⟨f x, hHK x.property⟩
  map_one' := by
    apply Subtype.ext
    exact f.map_one
  map_mul' x y := by
    apply Subtype.ext
    exact f.map_mul x y
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact f.continuous_toFun.comp continuous_subtype_val

/-- Ambient maps induce maps of actual mixed cover quotients; kernel preservation is proved. -/
def coverMap
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G']
    {H : Subgroup G} {K : Subgroup G'} (f : G →ₜ* G')
    (hHK : H ≤ K.comap f.toMonoidHom) : CoverQuotient p H →ₜ* CoverQuotient p K :=
  QuotientGroup.mapContinuousMonoidHom (N := coverKernel p H) (M := coverKernel p K)
    (restrictMap f hHK)
    (by
      intro x hx
      exact map_kernel_le p f ⟨(x : G), hx, rfl⟩)

omit [T2Space G] in
/-- Character descent is natural for ambient maps, including external automorphisms
of the geometric group such as a specified arithmetic Frobenius action. -/
theorem descend_natural_map
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G']
    {H : Subgroup G} {K : Subgroup G'}
    (hH : Subgroup.closedCommutator G ≤ H) (hK : Subgroup.closedCommutator G' ≤ K)
    (f : G →ₜ* G') (hHK : H ≤ K.comap f.toMonoidHom)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (χ : K →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    descend p hH (χ.comp (restrictMap f hHK)) hA =
      (descend p hK χ hA).comp (coverMap p f hHK) := by
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
  rfl

/-- Ambient conjugation restricts to a normal cover subgroup. -/
noncomputable def conjugation (H : Subgroup G) [H.Normal] (g : G) : H →ₜ* H :=
  ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv H g)

/-- Actual ambient conjugation descends to the mixed cover quotient. -/
noncomputable def coverConjugation (H : Subgroup G) [H.Normal] (g : G) :
    CoverQuotient p H →ₜ* CoverQuotient p H :=
  QuotientGroup.mapContinuousMonoidHom (N := coverKernel p H) (M := coverKernel p H)
    (conjugation H g)
    (by
      intro x hx
      exact (inferInstance : (kernel p G).Normal).conj_mem (x : G) hx g)

omit [T2Space G] in
/-- Descended ambient conjugation acts on representatives by the original conjugation. -/
@[simp] theorem coverConjugation_apply_mk
    (H : Subgroup G) [H.Normal] (g : G) (x : H) :
    coverConjugation p H g (coverMk p H x) = coverMk p H (conjugation H g x) := rfl

omit [T2Space G] in
/-- Character descent commutes with an inner automorphism of the ambient group. -/
theorem descend_comp_conjugation
    {H : Subgroup G} [H.Normal] (hH : Subgroup.closedCommutator G ≤ H) (g : G)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : H →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    descend p hH (f.comp (conjugation H g)) hA =
      (descend p hH f hA).comp (coverConjugation p H g) := by
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
  rfl

variable [TotallyDisconnectedSpace G]

instance coverQuotient_totallyDisconnectedSpace (H : Subgroup G) [CompactSpace H] :
    TotallyDisconnectedSpace (CoverQuotient p H) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (coverKernel p H) (coverKernel_isClosed p H)

/-- The canonical map on maximal abelian pro-p quotients is an equivalence.
Its inverse descends the actual projection `H → Hᵃᵇ,ᵖ` using `G′ ≤ H`. -/
noncomputable def abelianProPEquiv
    {H : Subgroup G} [CompactSpace H] (hH : Subgroup.closedCommutator G ≤ H) :
    AbelianProPQuotient p H ≃ₜ* AbelianProPQuotient p (CoverQuotient p H) := by
  let f := AbelianProPQuotient.map p (coverMk p H)
  let g := AbelianProPQuotient.lift p
    (descend p hH (AbelianProPQuotient.mk p H)
      (AbelianProPQuotient.hasOpenNormalBasisInClass p H))
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H)
  exact ContinuousMulEquiv.ofHomInv f g
    (by
      intro a
      obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p H a
      rfl)
    (by
      intro a
      obtain ⟨q, rfl⟩ := AbelianProPQuotient.surjective_mk p (CoverQuotient p H) a
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel p H) q
      rfl)

/-- The equivalence is the map induced by the actual mixed quotient projection. -/
@[simp] theorem abelianProPEquiv_apply_mk
    {H : Subgroup G} [CompactSpace H] (hH : Subgroup.closedCommutator G ≤ H) (x : H) :
    abelianProPEquiv p hH (AbelianProPQuotient.mk p H x) =
      AbelianProPQuotient.mk p (CoverQuotient p H) (coverMk p H x) := rfl

/-- The equivalences for two cover subgroups commute with their actual inclusion maps. -/
theorem abelianProPEquiv_natural_inclusion
    {H K : Subgroup G} [CompactSpace H] [CompactSpace K]
    (hH : Subgroup.closedCommutator G ≤ H) (hHK : H ≤ K)
    (a : AbelianProPQuotient p H) :
    abelianProPEquiv p (hH.trans hHK) (AbelianProPQuotient.map p (inclusion hHK) a) =
      AbelianProPQuotient.map p (coverInclusion p hHK) (abelianProPEquiv p hH a) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p H a
  rfl

/-- The comparison is equivariant for actual inner automorphisms of the ambient group. -/
theorem abelianProPEquiv_conjugation
    {H : Subgroup G} [H.Normal] [CompactSpace H]
    (hH : Subgroup.closedCommutator G ≤ H) (g : G)
    (a : AbelianProPQuotient p H) :
    abelianProPEquiv p hH (AbelianProPQuotient.map p (conjugation H g) a) =
      AbelianProPQuotient.map p (coverConjugation p H g) (abelianProPEquiv p hH a) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p H a
  rfl

/-- Naturality for ambient homomorphisms. In particular the comparison intertwines
an external arithmetic automorphism of the geometric group preserving the cover. -/
theorem abelianProPEquiv_natural_map
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [TotallyDisconnectedSpace G']
    {H : Subgroup G} {K : Subgroup G'} [CompactSpace H] [CompactSpace K]
    (hH : Subgroup.closedCommutator G ≤ H) (hK : Subgroup.closedCommutator G' ≤ K)
    (f : G →ₜ* G') (hHK : H ≤ K.comap f.toMonoidHom)
    (a : AbelianProPQuotient p H) :
    abelianProPEquiv p hK (AbelianProPQuotient.map p (restrictMap f hHK) a) =
      AbelianProPQuotient.map p (coverMap p f hHK) (abelianProPEquiv p hH a) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p H a
  rfl

end ProCGroups.Abelian.MixedAbelianProP
