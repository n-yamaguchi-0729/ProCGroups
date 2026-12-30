/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedLiftFromFiniteStages

/-! # Functoriality of the abelian-by-abelian pro-Sigma quotient -/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups.ProC
open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- Every map from a profinite group to a mixed quotient factors through
the same mixed quotient of its source. -/
theorem kernel_le_ker_to_mixedQuotient
    {S G : Type u}
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (sigma : Set ℕ) (f : S →ₜ* Quotient (G := G) sigma) :
    kernel sigma S ≤ f.ker := by
  let Δ := Quotient (G := G) sigma
  let : TotallyDisconnectedSpace Δ :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  let P := ProfiniteGrp.of Δ
  let m : G →ₜ* P := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
  have hm : Function.Surjective m := QuotientGroup.mk'_surjective (kernel sigma G)
  intro x hx
  change (f x : P) = 1
  apply ProfiniteGrp.toLimit_injective P
  apply Subtype.ext
  funext N
  let v := N.quotientProj.comp m
  have hv : Function.Surjective v := N.quotientProj_surjective.comp hm
  have hker : kernel sigma G ≤ v.ker := by
    intro z hz
    change N.quotientProj (m z) = 1
    rw [show m z = 1 from (QuotientGroup.eq_one_iff _).mpr hz, map_one]
  obtain ⟨hComm, hQ⟩ := finite_derived_structure_of_kernel_le sigma v hv hker
  let : IsMulCommutative (Subgroup.closedCommutator (P ⧸ N.toSubgroup)) := hComm
  change N.quotientProj (f x) = N.quotientProj 1
  rw [map_one]
  exact kernel_le_ker_finite sigma (N.quotientProj.comp f) hQ hx

/-- A continuous map into an actual mixed quotient descends uniquely
and retains its values on every original representative. -/
theorem existsUnique_factor_to_mixedQuotient
    {S G : Type u}
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (sigma : Set ℕ) (f : S →ₜ* Quotient (G := G) sigma) :
    let m : S →ₜ* Quotient (G := S) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma S), QuotientGroup.continuous_mk⟩
    ∃! f' : Quotient (G := S) sigma →ₜ* Quotient (G := G) sigma, f'.comp m = f := by
  intro m
  let l := QuotientGroup.liftₜ (kernel sigma S) f (kernel_le_ker_to_mixedQuotient sigma f)
  have hl : l.comp m = f := by
    apply ContinuousMonoidHom.ext
    intro s
    rfl
  refine ⟨l, hl, fun l' hl' => ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma S) x
  exact DFunLike.congr_fun (hl'.trans hl.symm) s

end ProCGroups.Abelian.MixedAbelianProSigma
