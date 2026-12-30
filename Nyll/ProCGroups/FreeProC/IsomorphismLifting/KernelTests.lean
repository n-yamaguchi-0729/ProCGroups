/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientWeight
public import Nyll.ProCGroups.FreeProC.Subdirect.Symmetry
public import Nyll.ProCGroups.FreeProC.Lifting.KernelSeries

/-!
# Open normal tests for both kernels of a subdirect product

An infinite bound on the two local weights gives a single ordinal
enumeration of tests. Any subgroup passing every test has both
Goursat kernels trivial.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open scoped Cardinal

section

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- A test on one kernel of a relation, specified by an open normal
subgroup of the corresponding factor. -/
def PassesKernelTest (R : Subgroup (G × H)) :
    OpenNormalSubgroup G ⊕ OpenNormalSubgroup H → Prop
  | .inl U => R.goursatFst ≤ (U : Subgroup G)
  | .inr V => R.goursatSnd ≤ (V : Subgroup H)

/-- Passing a test is preserved by further refinement. -/
theorem PassesKernelTest.mono {T R : Subgroup (G × H)} (hle : T ≤ R)
    {W : OpenNormalSubgroup G ⊕ OpenNormalSubgroup H}
    (h : PassesKernelTest R W) : PassesKernelTest T W := by
  cases W with
  | inl U => exact (goursatFst_mono hle).trans h
  | inr V => exact (goursatSnd_mono hle).trans h

end

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- A separating family of ambient tests indexed within the weight bound. -/
private theorem exists_tests (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    ∃ (ι : Type u) (U : ι → OpenNormalSubgroup G), Nonempty ι ∧
      (∀ x : G, (∀ i, x ∈ U i) → x = 1) ∧ #ι ≤ localWeight G := by
  obtain ⟨ι, U, hi, hu, hw⟩ := exists_separating_openNormal (⊤ : Subgroup G)
    (⊥ : Subgroup G) isClosed_singleton
  rw [quotientLocalWeight_top isClosed_singleton] at hw
  exact ⟨ι, U, hi, fun x hx ↦ hu x (Subgroup.mem_top _) hx,
    hw.trans (quotientLocalWeight_le _)⟩

/-- The initial ordinal of any infinite upper bound for both weights
has room to test both kernels. -/
theorem exists_kernelTests {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hg : localWeight G ≤ κ) (hh : localWeight H ≤ κ) :
    ∃ σ : Ordinal.{u} → OpenNormalSubgroup G ⊕ OpenNormalSubgroup H,
      ∀ T : Subgroup (G × H), (∀ i < κ.ord, PassesKernelTest T (σ i)) →
        T.goursatFst = ⊥ ∧ T.goursatSnd = ⊥ := by
  obtain ⟨ι, U, _, hu, hi⟩ := exists_tests G
  obtain ⟨τ, V, _, hv, ht⟩ := exists_tests H
  have hcard : #(ι ⊕ τ) ≤ κ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hκ (hi.trans hg) (ht.trans hh)
  obtain ⟨σ, hs⟩ := exists_repeated_ordinal_enumeration hκ hcard
  refine ⟨Sum.map U V ∘ σ, fun T h ↦ ⟨le_bot_iff.mp ?_, le_bot_iff.mp ?_⟩⟩
  · intro x hx
    apply hu x
    intro i
    obtain ⟨e, he⟩ := hs (.inl i)
    have hp := h (e 0).val (e 0).property
    rw [Function.comp_apply, he] at hp
    exact hp hx
  · intro x hx
    apply hv x
    intro i
    obtain ⟨e, he⟩ := hs (.inr i)
    have hp := h (e 0).val (e 0).property
    rw [Function.comp_apply, he] at hp
    exact hp hx

end ProCGroups.FreeProC.Characterization
