/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma

public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting

/-! # Detecting surjectivity by both primary factors -/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

open ProCGroups.Abelian

universe u

/-- A continuous map to a profinite abelian group is surjective if both
its primary and prime-to-primary coordinates are surjective. -/
theorem surjective_of_primaryQuotientPair_surjective
    (p : ℕ) [Fact p.Prime]
    {G A : Type u} [Group G] [CommGroup A] [TopologicalSpace G] [TopologicalSpace A]
    [IsTopologicalGroup G] [IsTopologicalGroup A] [CompactSpace G] [CompactSpace A]
    [T2Space G] [T2Space A] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace A]
    (f : G →ₜ* A)
    (hp : Function.Surjective fun g => (primaryQuotientPair p A (f g)).1)
    (h₀ : Function.Surjective fun g => (primaryQuotientPair p A (f g)).2) :
    Function.Surjective f := by
  let H := TopologicalAbelianization G
  have : TotallyDisconnectedSpace H :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let e := primaryQuotientPairEquiv p H
  let h := TopologicalAbelianization.lift f
  let P := FiniteGroupClass.pGroup p
  let P₀ := FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ
  have hP : proCResidualCore P H ≤ (proCResidualCore P A).comap h.toMonoidHom :=
    Subgroup.map_le_iff_le_comap.mp (map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.pGroup_hereditary p) h)
  have hP₀ : proCResidualCore P₀ H ≤ (proCResidualCore P₀ A).comap h.toMonoidHom :=
    Subgroup.map_le_iff_le_comap.mp (map_proCResidualCore_le_of_continuousMonoidHom
      (FiniteGroupClass.sigmaGroup_fullFormation _).hereditary h)
  let ap := QuotientGroup.mapContinuousMonoidHom h hP
  let a₀ := QuotientGroup.mapContinuousMonoidHom h hP₀
  intro x
  obtain ⟨g, hg⟩ := hp (primaryQuotientPair p A x).1
  obtain ⟨g', hg'⟩ := h₀ (primaryQuotientPair p A x).2
  let v := ((e (TopologicalAbelianization.mk G g)).1, (e (TopologicalAbelianization.mk G g')).2)
  obtain ⟨k, hk⟩ := TopologicalAbelianization.surjective_mk G (e.symm v)
  have hv : e (TopologicalAbelianization.mk G k) = v :=
    e.toMulEquiv.eq_symm_apply.mp hk
  refine ⟨k, (primaryQuotientPairEquiv p A).injective ?_⟩
  apply Prod.ext
  · change ap ((e (TopologicalAbelianization.mk G k)).1) = _
    rw [hv]
    exact hg
  · change a₀ ((e (TopologicalAbelianization.mk G k)).2) = _
    rw [hv]
    exact hg'

/-- A surjective abelian map remains surjective after precomposition when
the primary coordinate factors through a still-surjective composite and
the precomposition is surjective on abelian pro-prime-to-p quotients. -/
theorem surjective_comp_of_primary_factorization
    (p : ℕ) [Fact p.Prime]
    {S T H A : Type u} [Group S] [Group T] [Group H] [CommGroup A]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace H] [TopologicalSpace A]
    [IsTopologicalGroup S] [IsTopologicalGroup T] [IsTopologicalGroup A]
    [CompactSpace S] [CompactSpace T] [CompactSpace A] [T2Space S] [T2Space A]
    [TotallyDisconnectedSpace S] [TotallyDisconnectedSpace A]
    (a : S →ₜ* T) (b : T →ₜ* H) (r : T →ₜ* A)
    (rₚ : H →ₜ* (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A))
    (hp : ∀ v, (primaryQuotientPair p A (r v)).1 = rₚ (b v))
    (hr : Function.Surjective r) (hb : Function.Surjective (b.comp a))
    (h₀ : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ a)) :
    Function.Surjective (r.comp a) := by
  let sigma := (Set.singleton p)ᶜ
  let A₀ := A ⧸ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) A
  let pr : T →ₜ* A₀ :=
    (ContinuousMonoidHom.snd _ _).comp ((primaryQuotientPair p A).comp r)
  have : IsClosed ((proCResidualCore (FiniteGroupClass.sigmaGroup sigma) A : Subgroup A) :
      Set A) := proCResidualCore_isClosed _ _
  have hA₀ : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A₀ :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass
      (FiniteGroupClass.sigmaGroup_formation sigma)
  let l := AbelianProSigmaQuotient.lift sigma pr hA₀
  apply surjective_of_primaryQuotientPair_surjective p (r.comp a)
  · intro z
    obtain ⟨v, hv⟩ := primaryQuotientPair_surjective p A (z, 1)
    obtain ⟨g, rfl⟩ := hr v
    obtain ⟨w, hw⟩ := hb (b g)
    exact ⟨w, (hp (a w)).trans ((congrArg rₚ hw).trans ((hp g).symm.trans (congrArg Prod.fst hv)))⟩
  · intro z
    obtain ⟨v, hv⟩ := primaryQuotientPair_surjective p A (1, z)
    obtain ⟨g, rfl⟩ := hr v
    obtain ⟨w, hw⟩ := h₀ (AbelianProSigmaQuotient.mk sigma T g)
    obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma S w
    have hq : pr (a x) = pr g := congrArg l hw
    exact ⟨x, hq.trans (congrArg Prod.snd hv)⟩

end ProCGroups.ProC
