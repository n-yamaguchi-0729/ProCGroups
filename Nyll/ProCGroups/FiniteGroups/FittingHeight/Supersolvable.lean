/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.NilpotentFactors
public import Nyll.ProCGroups.FiniteGroups.SupersolvableFormation
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Supersolvable groups have Fitting height at most two

Automorphisms of a cyclic group commute. The derived subgroup
therefore centralizes the cyclic factors of a normal series, which
forces its own nilpotent residual to be trivial.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroups Subgroup

variable {G : Type*} [Group G] {N K : Subgroup G}

/-- The derived subgroup centralizes every normal cyclic subgroup. -/
theorem commutator_le_centralizer_of_cyclic_normal [N.Normal] [IsCyclic N] :
    _root_.commutator G ≤ centralizer (N : Set G) := by
  let e := IsCyclic.mulAutMulEquiv N
  let f : G →* MulAut N := MulAut.conjNormal
  intro x hx
  have h := Group.Abelianization.commutator_le_ker (e.toMonoidHom.comp f) hx
  have he : f x = 1 := e.injective ((MonoidHom.mem_ker.mp h).trans e.map_one.symm)
  apply mem_centralizer_iff.mpr
  intro y hy
  have hv : x * y * x⁻¹ = y :=
    congrArg Subtype.val (DFunLike.congr_fun he (⟨y, hy⟩ : N))
  exact (mul_inv_eq_iff_eq_mul.mp hv).symm

/-- A cyclic normal step is centralized by the derived subgroup. -/
theorem CyclicNormalStep.commutator_le (h : CyclicNormalStep N K) :
    ⁅K, _root_.commutator G⁆ ≤ N := by
  have := h.1
  have hk := h.2.1
  let q := QuotientGroup.mk' N
  have : IsCyclic (K.map q) := (cyclicNormalStep_iff.mp h).2
  have := hk.map q (QuotientGroup.mk'_surjective N)
  have he : ⁅K, _root_.commutator G⁆ ≤ q.ker := by
    rw [← Subgroup.map_eq_bot_iff, map_commutator,
      map_commutator_of_surjective (QuotientGroup.mk'_surjective N),
      commutator_comm, commutator_eq_bot_iff_le_centralizer]
    exact commutator_le_centralizer_of_cyclic_normal
  rwa [QuotientGroup.ker_mk'] at he

variable [Finite G]

/-- The commutator subgroup of a finite supersolvable group is
nilpotent. -/
theorem IsSupersolvable.nilpotent_commutator (h : IsSupersolvable G) :
    Group.IsNilpotent (_root_.commutator G) := by
  let D := _root_.commutator G
  have he {H : Subgroup G} (hH : Relation.ReflTransGen CyclicNormalStep H ⊤) :
      nilpotentResidual D ≤ H := by
    induction hH using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_top
    | head hs _ ih =>
      exact (commutator_nilpotentResidual D).ge.trans
        ((commutator_mono ih le_rfl).trans hs.commutator_le)
  exact nilpotentResidual_eq_bot_iff.mp (bot_unique (he h))

/-- The lower Fitting series of a finite supersolvable group
terminates in at most two steps. -/
theorem IsSupersolvable.fittingHeightLE (h : IsSupersolvable G) :
    FiniteGroupClass.fittingHeightLE 2 G := by
  have hl : lowerFittingSeries G 1 ≤ _root_.commutator G :=
    iInf_le (⊤ : Subgroup G).lowerCentralSeries 1
  exact ⟨inferInstance, bot_unique ((nilpotentResidual_mono hl).trans
    (nilpotentResidual_eq_bot_iff.mpr h.nilpotent_commutator).le)⟩

end ProCGroups
