/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.LeftQuotientProjectionSections

/-!
# A left-equivariant retraction onto a closed subgroup

Choose a normalized continuous section of the left-coset projection
and use inverses to parametrize the right cosets. The resulting
continuous retraction is equivariant under left multiplication. This
construction applies to coinduction from subgroups of infinite index.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC.ClosedCosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G))

/-- A continuous choice of representatives, normalized at the identity coset. -/
def representative : G ⧸ H → G :=
  (exists_continuousSection_quotientMk_of_isClosed H hH).choose

/-- Continuity of the chosen representatives. -/
theorem continuous_representative : Continuous (representative H hH) :=
  (exists_continuousSection_quotientMk_of_isClosed H hH).choose_spec.1

/-- Each chosen representative belongs to its coset. -/
theorem mk_representative (x : G ⧸ H) :
    QuotientGroup.mk (s := H) (representative H hH x) = x :=
  (exists_continuousSection_quotientMk_of_isClosed H hH).choose_spec.2.1 x

/-- Index of the left-translation orbit through a point. -/
def orbit (g : G) : G ⧸ H :=
  QuotientGroup.mk (s := H) g⁻¹

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The orbit index is continuous. -/
theorem continuous_orbit : Continuous (orbit H) :=
  QuotientGroup.continuous_mk.comp continuous_inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- The orbit index is constant under the subgroup action. -/
theorem orbit_mul (h : H) (g : G) : orbit H (h.val * g) = orbit H g := by
  symm
  apply QuotientGroup.eq.mpr
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact H.inv_mem h.property

/-- Retraction along a continuous right transversal. -/
def retract (g : G) : H :=
  ⟨g * representative H hH (orbit H g), by
    have hm : (g⁻¹)⁻¹ * representative H hH (orbit H g) ∈ H :=
      QuotientGroup.eq.mp (mk_representative H hH (orbit H g)).symm
    rwa [inv_inv] at hm⟩

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous (retract H hH) :=
  (continuous_id.mul ((continuous_representative H hH).comp (continuous_orbit H))).subtype_mk _

/-- The retraction is equivariant for the left subgroup action. -/
theorem retract_mul (h : H) (g : G) :
    retract H hH (h.val * g) = h * retract H hH g := by
  apply Subtype.ext
  change (h.val * g) * representative H hH (orbit H (h.val * g)) =
    h.val * (g * representative H hH (orbit H g))
  rw [orbit_mul, mul_assoc]

/-- The retraction fixes the subgroup pointwise. -/
theorem retract_val (h : H) : retract H hH h.val = h := by
  have he : retract H hH 1 = 1 := by
    apply Subtype.ext
    change 1 * representative H hH (QuotientGroup.mk (s := H) (1 : G)⁻¹) = (1 : G)
    rw [one_mul, inv_one]
    exact (exists_continuousSection_quotientMk_of_isClosed H hH).choose_spec.2.2
  have hm := retract_mul H hH h 1
  rwa [mul_one, he, mul_one] at hm

end ProCGroups.ProC.ClosedCosets
