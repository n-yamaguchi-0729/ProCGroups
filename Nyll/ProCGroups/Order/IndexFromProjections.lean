/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.OrderLimits
public import Nyll.ProCGroups.Order.FiniteIndex

/-!
# Recovering an index from separating finite quotients

Surjective maps with downward directed kernels separating the points
compute the supernatural index of every subgroup. A constant ordinary
index in these quotients therefore gives openness for closed subgroups.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural _root_.Subgroup

variable {ι : Type*} [Nonempty ι] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {Q : ι → Type*} [∀ i, Group (Q i)]
  [∀ i, TopologicalSpace (Q i)] [∀ i, DiscreteTopology (Q i)]
  (f : ∀ i, G →ₜ* Q i) (hs : ∀ i, Function.Surjective (f i))
  (hd : Directed (· ≥ ·) (fun i ↦ (f i).toMonoidHom.ker))
  (hsep : ∀ x, (∀ i, f i x = 1) → x = 1)

include hs hd hsep

/-- Compute the supernatural index from any separating directed system
of finite epimorphic images. -/
theorem supernaturalIndex_eq_iSup_of_quotients (H : Subgroup G) :
    supernaturalIndex H = ⨆ i, ofNat (H.map (f i).toMonoidHom).index := by
  let U := fun i ↦ ProC.OpenNormalSubgroup.ker (f i)
  have he : (⨅ i, (f i).toMonoidHom.ker) = ⊥ :=
    bot_unique fun x hx ↦ hsep x (mem_iInf.mp hx)
  have hc : ∀ V : OpenNormalSubgroup G, ∃ i, U i ≤ V := by
    intro V
    obtain ⟨i, hi⟩ := exists_map_eq_map_iInf
      (fun i ↦ ContinuousMonoidHom.isClosed_ker (f i)) hd V
    rw [he, Subgroup.map_bot, Subgroup.map_eq_bot_iff,
      quotientProj_toMonoidHom, QuotientGroup.ker_mk'] at hi
    exact ⟨i, hi⟩
  rw [supernaturalIndex_eq_iSup_of_cofinal H U hc]
  apply iSup_congr
  intro i
  rw [index_map_quotientProj, index_map, MonoidHom.range_eq_top_of_surjective _
    (show Function.Surjective (f i).toMonoidHom from hs i), index_top, mul_one]
  rfl

/-- Constant finite-stage index implies the same ordinary index in the limit. -/
theorem index_eq_of_constant_quotients [TotallyDisconnectedSpace G] [∀ i, Finite (Q i)]
    {H : Subgroup G} (hc : IsClosed (H : Set G)) {d : ℕ}
    (he : ∀ i, (H.map (f i).toMonoidHom).index = d) : IsOpen (H : Set G) ∧ H.index = d := by
  have hi := supernaturalIndex_eq_iSup_of_quotients f hs hd hsep H
  simp only [he, iSup_const] at hi
  have hn : d ≠ 0 := (he (Classical.arbitrary ι)) ▸ index_ne_zero_of_finite
  have ho := (supernaturalIndex_isFinite_iff hc).mp ⟨d, hn, hi.symm⟩
  exact ⟨ho, ofNat_injective ((supernaturalIndex_of_isOpen ho).symm.trans hi)⟩

end ProCGroups
