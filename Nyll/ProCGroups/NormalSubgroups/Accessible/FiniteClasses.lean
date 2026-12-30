/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Characterization
public import Nyll.ProCGroups.FiniteGroups.SubnormalFactors

/-!
# Pro-C structure on accessible subgroups

The image of an accessible subgroup in every finite C-quotient belongs
to C as soon as C is closed under normal subgroups. Restricting the
open normal basis then gives a C-basis in the accessible subgroup.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

open ProC

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Ribes–Zalesskii, Corollary 8.3.3.** Accessible subgroups of pro-C
groups are pro-C whenever C is closed under normal subgroups. The basis
statement requires no further formation axioms. -/
theorem IsAccessible.hasOpenNormalBasisInClass {C : FiniteGroupClass.{u}}
    (h : IsAccessible H) (hC : C.NormalSubgroupClosed) (hG : HasOpenNormalBasisInClass C G) :
    HasOpenNormalBasisInClass C H := by
  intro W ho hw
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp ho
  rw [← he] at hw ⊢
  obtain ⟨U, hu, hq⟩ := hG O hO hw
  let V := OpenNormalSubgroup.comap H.subtype continuous_subtypeVal U
  refine ⟨V, fun x hx ↦ hu hx, ?_⟩
  let q := QuotientGroup.mk' (U : Subgroup G)
  let f := q.comp H.subtype
  have hs : f.range.IsSubnormal := by
    rw [MonoidHom.range_comp, range_subtype]
    exact h.isSubnormal_quotient U
  have hk : f.ker = (V : Subgroup H) := by
    ext x
    exact QuotientGroup.eq_one_iff (N := (U : Subgroup G)) x.val
  exact C.mem_of_mulEquiv ((QuotientGroup.quotientKerEquivRange f).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)) (hC.of_subnormal hq hs)

end ProCGroups.NormalSubgroups
