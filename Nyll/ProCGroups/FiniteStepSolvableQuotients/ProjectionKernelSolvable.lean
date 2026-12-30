/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Mathlib.GroupTheory.Solvable

/-! # Solvability of geometric kernels of truncated extensions -/

public section

universe u v

namespace ProCGroups.FiniteStepSolvableQuotients

variable {P : Type u} {Γ : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ]

/-- The ordinary derived series is contained in its closed analogue. -/
theorem derivedSeries_le_topDerivedTop (n : ℕ) :
    Subgroup.derivedSeries P n ≤ topDerivedTop P n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (Subgroup.commutator_mono ih ih).trans (Subgroup.le_topologicalClosure _)

/-- Termination of the closed derived series implies ordinary group
solvability. -/
theorem isSolvable_of_topDerivedTop_eq_bot {n : ℕ} (h : topDerivedTop P n = ⊥) :
    Group.IsSolvable P :=
  ⟨⟨n, eq_bot_iff.mpr ((derivedSeries_le_topDerivedTop n).trans h.le)⟩⟩

/-- Given an arithmetic projection, killing a normal subgroup inside
the geometric kernel that contains its embedded closed derived term
ensures that the new geometric kernel has derived length at most the
specified step. No compactness or surjectivity is needed. -/
theorem derivedSeries_ker_lift_eq_bot (π : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ π.toMonoidHom.ker) (n : ℕ)
    (hn : (topDerivedTop π.toMonoidHom.ker n).map π.toMonoidHom.ker.subtype ≤ N) :
    Subgroup.derivedSeries (QuotientGroup.liftₜ N π hN).toMonoidHom.ker n = ⊥ := by
  let D := π.toMonoidHom.ker
  let C := (QuotientGroup.liftₜ N π hN).toMonoidHom.ker
  let f : D →* C := ((QuotientGroup.mk' N).comp D.subtype).codRestrict C fun x ↦ x.property
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨⟨y, hx⟩, rfl⟩
  change Subgroup.derivedSeries C n = ⊥
  rw [← Subgroup.map_derivedSeries_eq hf]
  apply eq_bot_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  exact (QuotientGroup.eq_one_iff (N := N) x.val).mpr
    (hn ⟨x, derivedSeries_le_topDerivedTop n hx, rfl⟩)

/-- A quotient with kernel truncated at a finite geometric step has
solvable geometric kernel. -/
theorem isSolvable_ker_lift (π : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ π.toMonoidHom.ker) (n : ℕ)
    (hn : (topDerivedTop π.toMonoidHom.ker n).map π.toMonoidHom.ker.subtype ≤ N) :
    Group.IsSolvable (QuotientGroup.liftₜ N π hN).toMonoidHom.ker :=
  ⟨⟨n, derivedSeries_ker_lift_eq_bot π N hN n hn⟩⟩

end ProCGroups.FiniteStepSolvableQuotients
