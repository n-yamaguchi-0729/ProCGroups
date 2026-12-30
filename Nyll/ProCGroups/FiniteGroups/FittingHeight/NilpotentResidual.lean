/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# The nilpotent residual of a finite group

The terminal term of the lower central series is the least kernel
with nilpotent image. Defining it for a subgroup of an ambient group
allows iteration without changing the ambient type.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G}

/-- Intersection of the lower central series of a subgroup. -/
def nilpotentResidual (H : Subgroup G) : Subgroup G :=
  ⨅ i : ℕ, H.lowerCentralSeries i

/-- The residual lies in the original subgroup. -/
theorem nilpotentResidual_le (H : Subgroup G) : nilpotentResidual H ≤ H :=
  iInf_le _ 0

/-- Nilpotent residuals are monotone. -/
theorem nilpotentResidual_mono (h : H ≤ K) : nilpotentResidual H ≤ nilpotentResidual K :=
  iInf_mono fun i ↦ lowerCentralSeries_mono i h

/-- The nilpotent residual of a normal subgroup is normal in the
ambient group. -/
instance nilpotentResidual_normal (H : Subgroup G) [H.Normal] : (nilpotentResidual H).Normal := by
  constructor
  intro a ha g
  exact mem_iInf.mpr fun i ↦ Normal.conj_mem _ (mem_iInf.mp ha i) g

variable [Finite G]

/-- A finite subgroup attains its residual at a finite term. -/
theorem nilpotentResidual_eq_lowerCentralSeries (H : Subgroup G) :
    ∃ i, nilpotentResidual H = H.lowerCentralSeries i := by
  obtain ⟨_, ⟨i, rfl⟩, hm⟩ := (Set.toFinite (Set.range H.lowerCentralSeries)).exists_minimal
    (Set.range_nonempty _)
  refine ⟨i, le_antisymm (iInf_le _ _) (le_iInf fun j ↦ ?_)⟩
  rcases le_total j i with h | h
  · exact H.lowerCentralSeries_antitone h
  · exact hm (Set.mem_range_self j) (H.lowerCentralSeries_antitone h)

/-- The residual is unchanged by taking its commutator with the
original subgroup. -/
theorem commutator_nilpotentResidual (H : Subgroup G) :
    ⁅nilpotentResidual H, H⁆ = nilpotentResidual H := by
  obtain ⟨i, hi⟩ := nilpotentResidual_eq_lowerCentralSeries H
  conv_lhs => rw [hi, ← lowerCentralSeries_succ]
  exact le_antisymm ((H.lowerCentralSeries_antitone i.le_succ).trans hi.ge) (iInf_le _ _)

/-- A finite subgroup is nilpotent exactly when its residual is trivial. -/
theorem nilpotentResidual_eq_bot_iff :
    nilpotentResidual H = ⊥ ↔ Group.IsNilpotent H := by
  rw [H.isNilpotent_iff_lowerCentralSeries]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := nilpotentResidual_eq_lowerCentralSeries H
    exact ⟨i, hi.symm.trans h⟩
  · rintro ⟨i, hi⟩
    exact bot_unique ((iInf_le H.lowerCentralSeries i).trans hi.le)

/-- Nilpotent residuals of finite groups commute with homomorphic images. -/
theorem map_nilpotentResidual (H : Subgroup G) (f : G →* Q) :
    (nilpotentResidual H).map f = nilpotentResidual (H.map f) := by
  apply le_antisymm
  · refine le_iInf fun i ↦ ?_
    rw [← map_lowerCentralSeries]
    exact map_mono (iInf_le _ i)
  · obtain ⟨i, hi⟩ := nilpotentResidual_eq_lowerCentralSeries H
    rw [hi, map_lowerCentralSeries]
    exact iInf_le _ i

/-- The nilpotent residual is precisely what every map with
nilpotent image must kill. -/
theorem nilpotentResidual_le_ker_iff (H : Subgroup G) (f : G →* Q) :
    nilpotentResidual H ≤ f.ker ↔ Group.IsNilpotent (H.map f) := by
  rw [← Subgroup.map_eq_bot_iff, map_nilpotentResidual]
  rw [isNilpotent_iff_lowerCentralSeries]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := nilpotentResidual_eq_lowerCentralSeries H
    exact ⟨i, by rw [← map_lowerCentralSeries, ← hi, map_nilpotentResidual, h]⟩
  · rintro ⟨i, hi⟩
    exact bot_unique ((iInf_le (H.map f).lowerCentralSeries i).trans hi.le)

end ProCGroups.FiniteGroups
