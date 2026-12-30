/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedFiniteLift
public import Nyll.ProCGroups.Abelian.SigmaMixedProfiniteLift
public import Nyll.ProCGroups.Abelian.SigmaCoverImage

/-! # Lifting the mixed group from its actual first-stage comparisons -/

@[expose] public section

noncomputable section

open ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

variable {S T G : Type u}
  [Group S] [Group T] [Group G] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace G]
  [IsTopologicalGroup S] [IsTopologicalGroup T] [IsTopologicalGroup G]
  [CompactSpace S] [CompactSpace T] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup S] [IsTopologicalGroup T] [CompactSpace S] [CompactSpace T]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- A lift of the source abelianization gives the original commutative
square after any further quotient. -/
theorem finiteAbelianLift_comp
    (s : S →ₜ* T) (t : S →ₜ* G) (r : T →ₜ* TopologicalAbelianization G)
    (h : ∀ x, r (s x) = TopologicalAbelianization.mk G (t x))
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (q : G →ₜ* Q) :
    ((TopologicalAbelianization.map q).comp r).comp s =
      (TopologicalAbelianization.mkₜ Q).comp (q.comp t) := by
  apply ContinuousMonoidHom.ext
  intro x
  exact congrArg (TopologicalAbelianization.map q) (h x)

/-- The comparisons on the actual finite first-stage kernels determine the
relative lift of the full mixed quotient, including its abelianization. -/
theorem existsUnique_relativeMixedLift_of_finiteStages
    (sigma : Set ℕ) (s : S →ₜ* T) (t : S →ₜ* G) (ht : Function.Surjective t)
    (r : T →ₜ* TopologicalAbelianization G)
    (h : ∀ x, r (s x) = TopologicalAbelianization.mk G (t x))
    (hC : ∀ {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (q : G →ₜ* Q), Function.Surjective q →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap s (q.comp t) ((TopologicalAbelianization.map q).comp r)
          (finiteAbelianLift_comp s t r h q)))) :
    let m : G →ₜ* Quotient (G := G) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    ∃! u : T →ₜ* Quotient (G := G) sigma,
      u.comp s = m.comp t ∧
      (TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map m).comp r := by
  intro m
  let : TotallyDisconnectedSpace (Quotient (G := G) sigma) :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  let P := ProfiniteGrp.of (Quotient (G := G) sigma)
  let m' : G →ₜ* P := m
  have hm : Function.Surjective m' := QuotientGroup.mk'_surjective (kernel sigma G)
  let r' := (TopologicalAbelianization.map m').comp r
  apply existsUnique_relativeProfiniteLift_of_finiteLifts P s (m'.comp t) r'
  intro N
  let q := N.quotientProj.comp m'
  have hq : Function.Surjective q := N.quotientProj_surjective.comp hm
  have hker : kernel sigma G ≤ q.ker := by
    intro g hg
    change N.quotientProj (m' g) = 1
    rw [show m' g = 1 from (QuotientGroup.eq_one_iff _).mpr hg, map_one]
  obtain ⟨hComm, hQ⟩ := finite_derived_structure_of_kernel_le sigma q hq hker
  let : IsMulCommutative (Subgroup.closedCommutator (P ⧸ N.toSubgroup)) := hComm
  have hLift := existsUnique_finiteMixedLift_of_firstStageComparison s (q.comp t)
    ((TopologicalAbelianization.map q).comp r) (finiteAbelianLift_comp s t r h q)
    sigma (hq.comp ht) hQ (hC q hq)
  have hAb : (TopologicalAbelianization.map q).comp r =
      (TopologicalAbelianization.map N.quotientProj).comp r' := by
    change (TopologicalAbelianization.map (N.quotientProj.comp m')).comp r = _
    rw [TopologicalAbelianization.map_comp]
    rfl
  rw [hAb] at hLift
  exact hLift

end ProCGroups.Abelian.MixedAbelianProSigma
