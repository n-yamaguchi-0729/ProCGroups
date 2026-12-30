/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MixedKernelFromAbelianCovers
public import Nyll.ProCGroups.Abelian.PrimePowerCharacterComparison
public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.ProCGroups.FreeProC.FreeOpenSubgroupCharacterCardinality

/-! # Recognizing the free metabelian quotient by abelian cover characters -/

public section

open ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.FreeProC

universe u

open Abelian

private theorem natCard_continuousHom_ulift
    {G : Type u} {T : Type} [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T] :
    Nat.card (G →ₜ* ULift.{u} T) = Nat.card (G →ₜ* T) := by
  let e : ULift.{u} T ≃* T := MulEquiv.ulift
  let d : ULift.{u} T →ₜ* T := ⟨e.toMonoidHom, continuous_uliftDown⟩
  let a : T →ₜ* ULift.{u} T := ⟨e.symm.toMonoidHom, continuous_uliftUp⟩
  exact Nat.card_congr
    { toFun := fun f => d.comp f
      invFun := fun f => a.comp f
      left_inv := by
        intro f
        ext x
        rfl
      right_inv := by
        intro f
        ext x
        rfl }

/-- Schreier's formula on the free source and the matching cyclic character counts on
the target's open abelian covers identify the actual metabelian quotient. -/
theorem exists_continuousMulEquiv_freeMetabelian_of_abelianCoverCharacters
    {X F H : Type u} [Finite X] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {ι : X → F}
    (hF : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.allFinite) X F ι)
    (f : F →ₜ* H) (hf : Function.Surjective f)
    (hAb : Function.Injective (TopologicalAbelianization.map f))
    (hMet : topDerivedTop H 2 = ⊥)
    (hcard : ∀ V : OpenNormalSubgroup H,
      Subgroup.closedCommutator H ≤ (V : Subgroup H) →
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
        Nat.card ((V : Subgroup H) →ₜ* Multiplicative (ZMod (p ^ n))) =
          (p ^ n) ^ (_root_.ReidemeisterSchreier.Schreier.rankTransform (Nat.card X)
            (V : Subgroup H).index)) :
    ∃ e : MixedAbelianProSigma.Quotient (G := F) Set.univ ≃ₜ* H,
      ∀ g, e (MixedAbelianProSigma.mk Set.univ g) = f g := by
  have hker := MixedAbelianProSigma.ker_le_mixedKernel_of_abelian_cover_comparisons
    Set.univ f hf hAb (by
      intro V hV
      let U := OpenNormalSubgroup.comap f.toMonoidHom f.continuous V
      let B := (U : Subgroup F)
      let s : B →ₜ* (V : Subgroup H) :=
        ContinuousMonoidHom.restrictPreimage f (V : Subgroup H)
      have hs := ContinuousMonoidHom.restrictPreimage_surjective f hf (V : Subgroup H)
      have hB : CompactSpace B :=
        U.toOpenSubgroup.isClosed.isClosedEmbedding_subtypeVal.compactSpace
      have hcount (p : ℕ) [Fact p.Prime] (n : ℕ) :
          Nat.card (B →ₜ* Multiplicative (ZMod (p ^ n))) =
            (p ^ n) ^ (_root_.ReidemeisterSchreier.Schreier.rankTransform (Nat.card X)
              (V : Subgroup H).index) := by
        let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
        rw [← natCard_continuousHom_ulift (G := B)]
        have hfree := natCard_hom_openSubgroup_freeProfinite hF U.toOpenSubgroup
          (ULift.{u} (Multiplicative (ZMod (p ^ n))))
        change Nat.card (B →ₜ* ULift.{u} (Multiplicative (ZMod (p ^ n)))) = _ at hfree
        rw [hfree, Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        rw [show B.index = (V : Subgroup H).index from
          (V : Subgroup H).index_comap_of_surjective hf]
      have hi := injective_abelianizationMap_of_primePowerCharacter_counts s hs (by
        intro p _ n
        exact ⟨(hcount p n).trans (hcard V hV p n).symm, by
          rw [hcount p n]
          exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩)
      change ∀ x : B, f x = 1 → TopologicalAbelianization.mk B x = 1
      intro x hx
      exact TopologicalAbelianization.mk_eq_one_iff.mpr
        ((TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator s hs).mp hi
          (Subtype.ext hx)))
  have hfactor : MixedAbelianProSigma.kernel Set.univ F ≤ f.ker := by
    rw [MixedAbelianProSigma.kernel_univ_eq_secondDerived]
    have hk := topDerivedTop_le_comap f 2
    rw [hMet] at hk
    exact hk
  let q := MixedAbelianProSigma.mk (G := F) Set.univ
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hqker : q.ker = MixedAbelianProSigma.kernel Set.univ F :=
    QuotientGroup.ker_mk' _
  obtain ⟨t, ht, -⟩ := existsUnique_continuous_factor_of_ker_le q hq f (hqker.symm ▸ hfactor)
  have hteq (g : F) : t (q g) = f g := DFunLike.congr_fun ht g
  have htinj : Function.Injective t := by
    apply (MonoidHom.ker_eq_bot_iff t.toMonoidHom).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro y hy
    obtain ⟨x, rfl⟩ := hq y
    exact (QuotientGroup.eq_one_iff x).mpr (hker ((hteq x).symm.trans hy))
  have htsurj : Function.Surjective t := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨q x, hteq x⟩
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 t.toMonoidHom t.continuous ⟨htinj, htsurj⟩,
    hteq⟩

end ProCGroups.FreeProC
