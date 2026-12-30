/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.CofinalGroups
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.LimitPresentation

/-!
# Presentations from a selected basis of open normal subgroups

We allow any family of open normal subgroups with quotient in C,
ordered by reverse inclusion. Its basis property implies directedness
and cofinality in the family of all such subgroups.
-/

@[expose] public section

namespace ProCGroups.ProC

open InverseSystems

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G] [TopologicalSpace G]

/-- The subfamily indexed by J is a basis of neighborhoods at the identity. -/
def IsQuotientBasis (J : Set (OrderDual (OpenNormalSubgroupInClass C G))) : Prop :=
  ∀ W : Set G, IsOpen W → (1 : G) ∈ W →
    ∃ i : J, (((OrderDual.ofDual i.val).val : Subgroup G) : Set G) ⊆ W

namespace IsQuotientBasis

variable {J : Set (OrderDual (OpenNormalSubgroupInClass C G))}

/-- Every quotient basis is nonempty. -/
theorem nonempty (h : IsQuotientBasis J) : Nonempty J :=
  (h Set.univ isOpen_univ (Set.mem_univ _)).nonempty

/-- A basis is cofinal for reverse inclusion. -/
theorem cofinal (h : IsQuotientBasis J) :
    ∀ U : OrderDual (OpenNormalSubgroupInClass C G), ∃ i : J, U ≤ i.val :=
  fun U ↦ h _ (OrderDual.ofDual U).val.isOpen ((OrderDual.ofDual U).val.one_mem)

/-- Intersections of two basis terms contain a further basis term. -/
theorem directed (h : IsQuotientBasis J) : IsDirectedOrder J := by
  constructor
  intro i j
  let U := (OrderDual.ofDual i.val).val
  let V := (OrderDual.ofDual j.val).val
  obtain ⟨k, hk⟩ := h _ (U.isOpen.inter V.isOpen) ⟨U.one_mem, V.one_mem⟩
  exact ⟨k, fun x hx ↦ (hk hx).1, fun x hx ↦ (hk hx).2⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- The canonical comparison for any selected basis is an equivalence.
This is the arbitrary-basis form of Ribes–Zalesskii, Theorem 2.1.3(d). -/
noncomputable def equivInverseLimit (h : IsQuotientBasis J) (hC : C.Formation) :
    G ≃ₜ* ((openNormalSubgroupInClassSystem C G).restrict J).inverseLimit := by
  have hG : HasOpenNormalBasisInClass C G := by
    intro W ho hw
    obtain ⟨i, hi⟩ := h W ho hw
    exact ⟨(OrderDual.ofDual i.val).val, hi, (OrderDual.ofDual i.val).property⟩
  exact (HasOpenNormalBasisInClass.openNormalSubgroupInClassMulEquivInverseLimit hC hG).trans
    ((openNormalSubgroupInClassSystem C G).continuousMulEquiv_restrict_cofinal J
      (directed_openNormalSubgroupInClass hC) h.cofinal)

/-- Each coordinate of the comparison is the given quotient map. -/
theorem projection_equivInverseLimit (h : IsQuotientBasis J) (hC : C.Formation)
    (i : J) (g : G) :
    ((openNormalSubgroupInClassSystem C G).restrict J).projection i
      (h.equivInverseLimit hC g) = openNormalSubgroupInClassProj i.val g := by
  rfl

end IsQuotientBasis

end ProCGroups.ProC
