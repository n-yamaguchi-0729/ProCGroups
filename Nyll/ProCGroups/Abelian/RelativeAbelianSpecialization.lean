/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianKernelPrimary
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma

/-! # The abelian kernel of relative specialization -/

@[expose] public section

noncomputable section

open ProCGroups.ProC

namespace ProCGroups.Abelian

universe u

variable {S B T G : Type u}
  [Group S] [Group B] [Group T] [Group G]
  [TopologicalSpace S] [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace G]
  [IsTopologicalGroup S] [IsTopologicalGroup B] [IsTopologicalGroup T] [IsTopologicalGroup G]
  [CompactSpace S] [CompactSpace B] [CompactSpace T] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]
  (a : B →ₜ* T) (α : S →ₜ* T) (q : B →ₜ* G)
  (r : T →ₜ* TopologicalAbelianization G)
  (hr : ∀ v, r (a v) = TopologicalAbelianization.mk G (q v))

include hr in
/-- The specialization defined by the same relative abelian lift is an
isomorphism on abelian pro-Sigma quotients when both fibres compare. -/
theorem bijective_abelianProSigmaSpecialization_of_relative
    (sigma : Set ℕ)
    (ha : Function.Bijective (AbelianProSigmaQuotient.map sigma a))
    (hα : Function.Bijective (AbelianProSigmaQuotient.map sigma α))
    (hq : Function.Bijective (AbelianProSigmaQuotient.map sigma q)) :
    let D := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G)
    let pr : TopologicalAbelianization G →ₜ* AbelianProSigmaQuotient sigma G :=
      ContinuousMonoidHom.quotientMk D
    Function.Bijective (AbelianProSigmaQuotient.lift sigma (pr.comp (r.comp α))
      (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma G)) := by
  intro D pr
  let hD := AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma G
  let l := AbelianProSigmaQuotient.lift sigma (pr.comp r) hD
  have he : l.comp (AbelianProSigmaQuotient.map sigma a) = AbelianProSigmaQuotient.map sigma q := by
    apply AbelianProSigmaQuotient.hom_ext
    intro v
    exact congrArg pr (hr v)
  have hlcomp : Function.Bijective (l.comp (AbelianProSigmaQuotient.map sigma a)) := by
    rw [he]
    exact hq
  have hl : Function.Bijective l := (Function.Bijective.of_comp_iff l ha).mp hlcomp
  have hc : AbelianProSigmaQuotient.lift sigma (pr.comp (r.comp α)) hD =
      l.comp (AbelianProSigmaQuotient.map sigma α) := by
    apply AbelianProSigmaQuotient.hom_ext
    intro v
    rfl
  rw [hc]
  exact hl.comp hα

include hr in
/-- An isomorphism on the original abelian pro-Sigma quotients confines
the specialization kernel to the corresponding residual core. -/
theorem ker_abelianSpecialization_le_residual_of_relative
    (sigma : Set ℕ)
    (ha : Function.Bijective (AbelianProSigmaQuotient.map sigma a))
    (hα : Function.Bijective (AbelianProSigmaQuotient.map sigma α))
    (hq : Function.Bijective (AbelianProSigmaQuotient.map sigma q)) :
    (TopologicalAbelianization.lift (r.comp α)).ker ≤
      proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization S) := by
  let D := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G)
  let pr : TopologicalAbelianization G →ₜ* AbelianProSigmaQuotient sigma G :=
    ContinuousMonoidHom.quotientMk D
  let l := AbelianProSigmaQuotient.lift sigma (pr.comp (r.comp α))
    (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma G)
  have hl : Function.Injective l :=
    (bijective_abelianProSigmaSpecialization_of_relative a α q r hr sigma ha hα hq).injective
  intro z hz
  obtain ⟨v, hv⟩ := TopologicalAbelianization.surjective_mk S z
  have hzero : l (AbelianProSigmaQuotient.mk sigma S v) = 1 := by
    change pr (TopologicalAbelianization.lift (r.comp α) (TopologicalAbelianization.mk S v)) = 1
    rw [hv, show TopologicalAbelianization.lift (r.comp α) z = 1 from hz, map_one]
  have hv' : AbelianProSigmaQuotient.mk sigma S v = 1 :=
    hl (hzero.trans (map_one l).symm)
  apply (QuotientGroup.eq_one_iff (N := proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
    (TopologicalAbelianization S)) z).mp
  rw [← hv]
  exact hv'

include hr in
/-- The full abelian specialization defined by the relative lift has
pro-p kernel once the original prime-to-p comparisons are bijective. -/
theorem proP_ker_abelianSpecialization_of_relative
    [T2Space S] [TotallyDisconnectedSpace S]
    (p : ℕ) [Fact p.Prime]
    (hCompare : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ p →
      Function.Bijective (AbelianProSigmaQuotient.map ({ℓ} : Set ℕ) a) ∧
      Function.Bijective (AbelianProSigmaQuotient.map ({ℓ} : Set ℕ) α) ∧
      Function.Bijective (AbelianProSigmaQuotient.map ({ℓ} : Set ℕ) q)) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization.lift (r.comp α)).ker := by
  let A := TopologicalAbelianization S
  let C := TopologicalAbelianization G
  let f : A →ₜ* C := TopologicalAbelianization.lift (r.comp α)
  let : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator S)
      (Subgroup.isClosed_closedCommutator S)
  let : TotallyDisconnectedSpace C :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
      (Subgroup.isClosed_closedCommutator G)
  apply proP_ker_of_primaryQuotientMap_injective f p
  intro ℓ hPrime hℓ
  obtain ⟨ha, hα, hq⟩ := hCompare ℓ hℓ
  have hc := bijective_abelianProSigmaSpecialization_of_relative a α q r hr {ℓ} ha hα hq
  let F := FiniteGroupClass.pGroup ℓ
  let Fₛ := FiniteGroupClass.sigmaGroup ({ℓ} : Set ℕ)
  let pr : C →ₜ* AbelianProSigmaQuotient ({ℓ} : Set ℕ) G :=
    ContinuousMonoidHom.quotientMk (proCResidualCore Fₛ C)
  let l := AbelianProSigmaQuotient.lift {ℓ} (pr.comp (r.comp α))
    (AbelianProSigmaQuotient.hasOpenNormalBasisInClass {ℓ} G)
  have hClass : Fₛ = F := FiniteGroupClass.sigmaGroup_singleton_eq_pGroup ℓ
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (proCResidualCore F A) z
  obtain ⟨v, hv⟩ := TopologicalAbelianization.surjective_mk S b
  have hb₁ : f b ∈ proCResidualCore F C := by
    apply (QuotientGroup.eq_one_iff (N := proCResidualCore F C) (f b)).mp
    exact (primaryQuotientMap_apply_mk ℓ f b).symm.trans
      ((congrArg (primaryQuotientMap ℓ f) hb).trans hz)
  have hb₂ : f b ∈ proCResidualCore Fₛ C := by
    rw [hClass]
    exact hb₁
  have hv' : l (AbelianProSigmaQuotient.mk {ℓ} S v) = 1 := by
    change pr (f (TopologicalAbelianization.mk S v)) = 1
    rw [hv]
    exact (QuotientGroup.eq_one_iff _).mpr hb₂
  have hlOne : AbelianProSigmaQuotient.mk {ℓ} S v = 1 :=
    hc.injective (hv'.trans (map_one l).symm)
  have hb₃ : b ∈ proCResidualCore Fₛ A := by
    apply (QuotientGroup.eq_one_iff (N := proCResidualCore Fₛ A) b).mp
    rw [← hv]
    exact hlOne
  have hb₄ : b ∈ proCResidualCore F A := by
    rw [← hClass]
    exact hb₃
  rw [← hb]
  exact (QuotientGroup.eq_one_iff _).mpr hb₄

/-- Once the specialization kernel is contained in the pure primary
factor, its projection into the primary quotient determines it. -/
theorem ker_eq_inf_primaryKernel_of_primeToResidual
    {A B : Type u} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] [TotallyDisconnectedSpace B]
    (p : ℕ) [Fact p.Prime] (f : A →ₜ* B)
    (h : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A) :
    let P := FiniteGroupClass.pGroup p
    let F := FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ
    f.ker = (primaryQuotientMap p f).ker.comap
        (QuotientGroup.mk' (proCResidualCore P A)) ⊓ proCResidualCore F A := by
  intro P F
  ext a
  constructor
  · intro ha
    refine ⟨?_, h ha⟩
    change primaryQuotientMap p f (QuotientGroup.mk' (proCResidualCore P A) a) = 1
    rw [primaryQuotientMap_apply_mk, show f a = 1 from ha, map_one]
  · rintro ⟨ha, ht⟩
    change f a = 1
    apply primaryQuotientPair_injective p B
    rw [map_one]
    apply Prod.ext
    · change QuotientGroup.mk' (proCResidualCore P B) (f a) = 1
      rw [← primaryQuotientMap_apply_mk]
      exact ha
    · change QuotientGroup.mk' (proCResidualCore F B) (f a) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      exact map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.sigmaGroup_fullFormation _).hereditary f ⟨a, ht, rfl⟩

/-- An isomorphism of the original full abelianizations identifies their
specialization kernels once it identifies the characteristic-primary kernels. -/
theorem ker_eq_comap_abelianSpecialization_of_primary
    {A A' B B' : Type u} [CommGroup A] [CommGroup A'] [CommGroup B] [CommGroup B']
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']
    [IsTopologicalGroup A] [IsTopologicalGroup A'] [IsTopologicalGroup B] [IsTopologicalGroup B']
    [CompactSpace A] [CompactSpace A'] [CompactSpace B] [CompactSpace B']
    [T2Space A] [T2Space A'] [T2Space B] [T2Space B']
    [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace B']
    (p : ℕ) [Fact p.Prime] (e : A ≃ₜ* A') (f : A →ₜ* B) (g : A' →ₜ* B')
    (hf : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A)
    (hg : g.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A') :
    let P := FiniteGroupClass.pGroup p
    (∀ a : A, primaryQuotientMap p f (QuotientGroup.mk' (proCResidualCore P A) a) = 1 ↔
      primaryQuotientMap p g (QuotientGroup.mk' (proCResidualCore P A') (e a)) = 1) →
    f.ker = g.ker.comap e.toMulEquiv.toMonoidHom := by
  intro P h
  let sigma := (Set.singleton p)ᶜ
  let C := FiniteGroupClass.sigmaGroup sigma
  have he (a : A) : a ∈ proCResidualCore C A ↔ e a ∈ proCResidualCore C A' := by
    constructor
    · intro ha
      exact map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
        (ContinuousMonoidHom.toContinuousMonoidHom e) ⟨a, ha, rfl⟩
    · intro ha
      have ha' := map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
        (ContinuousMonoidHom.toContinuousMonoidHom e.symm) ⟨e a, ha, rfl⟩
      change e.symm (e a) ∈ proCResidualCore C A at ha'
      rwa [e.symm_apply_apply] at ha'
  rw [ker_eq_inf_primaryKernel_of_primeToResidual p f hf,
    ker_eq_inf_primaryKernel_of_primeToResidual p g hg]
  ext a
  exact and_congr (h a) (he a)

/-- The closed restriction and the specified proper primary factor
determine the relative abelian lift. -/
theorem relativeAbelianLift_ext_of_primeTo_comparison
    {S T A : Type u} [Group S] [Group T] [CommGroup A]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup S] [IsTopologicalGroup T] [IsTopologicalGroup A]
    [CompactSpace S] [CompactSpace T] [CompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A]
    (p : ℕ) [Fact p.Prime] (s : S →ₜ* T)
    (hs : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ s))
    (r₁ r₂ : T →ₜ* A) (h : r₁.comp s = r₂.comp s)
    (hp : ∀ v, (primaryQuotientPair p A (r₁ v)).1 = (primaryQuotientPair p A (r₂ v)).1) :
    r₁ = r₂ := by
  let sigma := (Set.singleton p)ᶜ
  let N := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) A
  let A₀ := A ⧸ N
  let : IsClosed (N : Set A) := proCResidualCore_isClosed _ _
  have hA₀ : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A₀ :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass
      (FiniteGroupClass.sigmaGroup_formation sigma)
  let pr : A →ₜ* A₀ := (ContinuousMonoidHom.snd _ _).comp (primaryQuotientPair p A)
  let e₁ := AbelianProSigmaQuotient.lift sigma (pr.comp r₁) hA₀
  let e₂ := AbelianProSigmaQuotient.lift sigma (pr.comp r₂) hA₀
  have he : e₁.comp (AbelianProSigmaQuotient.map sigma s) =
      e₂.comp (AbelianProSigmaQuotient.map sigma s) := by
    apply AbelianProSigmaQuotient.hom_ext
    intro z
    exact congrArg pr (DFunLike.congr_fun h z)
  apply ContinuousMonoidHom.ext
  intro v
  apply primaryQuotientPair_injective p A
  apply Prod.ext (hp v)
  change e₁ (AbelianProSigmaQuotient.mk sigma T v) =
    e₂ (AbelianProSigmaQuotient.mk sigma T v)
  obtain ⟨z, hz⟩ := hs (AbelianProSigmaQuotient.mk sigma T v)
  rw [← hz]
  exact DFunLike.congr_fun he z
end ProCGroups.Abelian
