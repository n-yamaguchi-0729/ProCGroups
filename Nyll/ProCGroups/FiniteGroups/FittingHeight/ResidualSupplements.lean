/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.FrattiniSupplements
public import Nyll.ProCGroups.FiniteGroups.FittingHeight.NilpotentLifting
public import Nyll.ProCGroups.FiniteGroups.FittingHeight.LowerSeries

/-!
# Frattini lifting for Fitting height

A nontrivial lower Fitting term of positive index cannot lie in
the Frattini subgroup. Consequently a minimal supplement of such
a term has the same bound on its height as the quotient does.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G} [Finite G]

/-- Frattini containment of a positive-index term forces it to
vanish, by lifting nilpotence of the preceding factor. -/
theorem lowerFittingSeries_eq_bot_of_le_frattini {n : ℕ}
    (h : lowerFittingSeries G (n + 1) ≤ frattini G) :
    lowerFittingSeries G (n + 1) = ⊥ := by
  let H := lowerFittingSeries G (n + 1)
  let K := lowerFittingSeries G n
  let q := QuotientGroup.mk' H
  have : Group.IsNilpotent (K.map q) := lowerFittingSeries_nilpotent_factor n
  apply nilpotentResidual_eq_bot_iff.mpr
  apply nilpotent_of_frattini_kernel (q.subgroupMap_surjective K)
  rintro _ ⟨x, hx, rfl⟩
  exact h ((QuotientGroup.eq_one_iff x.val).mp
    (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)))

/-- Passing to the Frattini quotient preserves every positive
bound on Fitting height. -/
theorem lowerFittingSeries_frattini_iff (n : ℕ) :
    lowerFittingSeries (G ⧸ frattini G) (n + 1) = ⊥ ↔
      lowerFittingSeries G (n + 1) = ⊥ := by
  rw [← lowerFittingSeries_le_iff]
  exact ⟨lowerFittingSeries_eq_bot_of_le_frattini, fun h ↦ h.le.trans bot_le⟩

/-- The lower Fitting residual has a supplement of bounded height.
A complement is not needed for normal generation. -/
theorem exists_lowerFittingSeries_supplement (G : Type u) [Group G] [Finite G] (n : ℕ) :
    ∃ L : Subgroup G, lowerFittingSeries G (n + 1) ⊔ L = ⊤ ∧
      lowerFittingSeries L (n + 1) = ⊥ := by
  obtain ⟨L, hl, hf⟩ := exists_frattini_supplement (lowerFittingSeries G (n + 1))
  refine ⟨L, hl, lowerFittingSeries_eq_bot_of_le_frattini ?_⟩
  exact (map_le_iff_le_comap.mp (map_lowerFittingSeries_le L.subtype (n + 1))).trans hf

end ProCGroups.FiniteGroups
