/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.KernelTests
public import Nyll.ProCGroups.FreeProC.Subdirect.RefinementWeight

/-!
# A back-and-forth criterion for isomorphisms of profinite groups
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Order
open scoped Cardinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    {R : Subgroup (G × H)} {κ : Cardinal.{u}}

/-- Suppose every refinement with small quotient admits a finite
further refinement passing any prescribed one-sided test. Then some
refinement is the graph of an isomorphism. -/
theorem IsClosedSubdirect.exists_equiv_of_kernelTests (hR : IsClosedSubdirect R)
    (hκ : ℵ₀ ≤ κ) (hg : localWeight G ≤ κ) (hh : localWeight H ≤ κ)
    (h₀ : quotientLocalWeight H R.goursatSnd < κ)
    (h : ∀ T ≤ R, IsClosedSubdirect T → quotientLocalWeight H T.goursatSnd < κ →
      ∀ W : OpenNormalSubgroup G ⊕ OpenNormalSubgroup H,
        ∃ U ≤ T, IsClosedSubdirect U ∧
        Finite (T.goursatSnd ⧸ U.goursatSnd.subgroupOf T.goursatSnd) ∧ PassesKernelTest U W) :
    ∃ e : G ≃ₜ* H, ∀ g, (g, e g) ∈ R := by
  obtain ⟨σ, hs⟩ := exists_kernelTests hκ hg hh
  let P (i : Ordinal.{u}) (T U : Subgroup (G × H)) :=
    Finite (T.goursatSnd ⧸ U.goursatSnd.subgroupOf T.goursatSnd) ∧
      (quotientLocalWeight H T.goursatSnd < κ → PassesKernelTest U (σ i))
  have step (i) (_ : i < κ.ord) (T : Subgroup (G × H)) (ht : IsClosedSubdirect T) (hl : T ≤ R) :
      ∃ U ≤ T, IsClosedSubdirect U ∧ P i T U := by
    by_cases hw : quotientLocalWeight H T.goursatSnd < κ
    · obtain ⟨U, hu, hd, hf, hp⟩ := h T hl ht hw (σ i)
      exact ⟨U, hu, hd, hf, fun _ ↦ hp⟩
    · exact ⟨T, le_rfl, ht, inferInstance, fun hlt ↦ (hw hlt).elim⟩
  obtain ⟨S, hp⟩ := hR.exists_refinement_series κ.ord P step
  have hall (i) (hi : i < κ.ord) : PassesKernelTest (S.stage κ.ord) (σ i) := by
    have hw := S.quotientWeight_lt hκ hi h₀ (fun j hj ↦ (hp j (hj.trans hi)).1)
    exact ((hp i hi).2 hw).mono (S.antitone (succ_le_of_lt hi))
  obtain ⟨hl, hr⟩ := hs _ hall
  obtain ⟨e, he⟩ := (S.subdirect κ.ord).exists_equiv hl hr
  exact ⟨e, fun g ↦ S.le _ ((he g (e g)).mpr rfl)⟩

end ProCGroups.FreeProC.Characterization
