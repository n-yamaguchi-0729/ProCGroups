/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.TransfiniteWeight

/-!
# Local weight and the length of normal series

Ribes–Zalesskii, Theorem 2.6.4. We state the positive-length equivalence
and handle zero separately. A zero-length series exists exactly for the
trivial group, whose local weight is one. For an infinite group the least
length is the initial ordinal of its local weight.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open ProC Order
open scoped Cardinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {C : FiniteGroupClass.{u}}

/-- The degenerate series of length zero exists precisely for a trivial
group. This exceptional endpoint cannot be detected by a weight bound
of zero. -/
theorem nonempty_series_zero_iff :
    Nonempty (TransfiniteClosedNormalSeries C G 0) ↔ Subsingleton G := by
  constructor
  · rintro ⟨S⟩
    exact Subgroup.subsingleton_iff.mp
      (subsingleton_iff_bot_eq_top.mp (S.bot_eq.symm.trans S.top_eq))
  · intro h
    let A : ClosedNormalSubgroupData G := ⟨⟨⊤, isClosed_univ⟩, inferInstanceAs
      (⊤ : Subgroup G).Normal⟩
    have ht : (⊤ : Subgroup G) = ⊥ :=
      (Subgroup.subsingleton_iff.mpr h).elim _ _
    exact ⟨{
      series := fun _ ↦ A
      top_eq := rfl
      bot_eq := ht
      antitone' := fun {_ _} _ _ ↦ le_rfl
      step_mem' := fun {_} hi ↦ (not_lt_of_ge zero_le hi).elim
      limit_eq_iInf' := fun {_} hj hl ↦ (hl.ne_bot (le_antisymm hj zero_le)).elim }⟩

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Theorem 2.6.4(a,b).** A pro-`C` group admits a
continuous normal series of a given positive length with step quotients
in `C` exactly when its local weight is bounded by the cardinality of the
ordinal. Only closure under normal subgroups is needed. -/
theorem localWeight_le_iff_series (hC : C.NormalSubgroupClosed)
    (hG : HasOpenNormalBasisInClass C G) {μ : Ordinal.{u}} (hμ : μ ≠ 0) :
    localWeight G ≤ μ.card ↔ Nonempty (TransfiniteClosedNormalSeries C G μ) :=
  ⟨build_transfiniteClosedNormalSeries_of_localWeight_le C G μ hC hG,
    fun ⟨S⟩ ↦ S.localWeight_le hμ⟩

/-- The initial ordinal of local weight is the least length of such a
series for every nontrivial pro-`C` group. -/
theorem isLeast_series_length [Nontrivial G] (hC : C.NormalSubgroupClosed)
    (hG : HasOpenNormalBasisInClass C G) :
    IsLeast {μ | Nonempty (TransfiniteClosedNormalSeries C G μ)} (localWeight G).ord := by
  refine ⟨build_transfiniteClosedNormalSeries_of_localWeight_le C G _ hC hG
    (Cardinal.card_ord _).ge, ?_⟩
  rintro μ ⟨S⟩
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact not_subsingleton G (nonempty_series_zero_iff.mp ⟨S⟩)
  exact not_lt.mp fun h ↦ (Cardinal.lt_ord.mp h).not_ge (S.localWeight_le hμ)

/-- **Ribes–Zalesskii, Theorem 2.6.4(c).** At the initial ordinal of local
weight every earlier quotient has strictly smaller local weight. -/
theorem exists_series_with_smaller_quotients [Infinite G]
    (hC : C.NormalSubgroupClosed) (hG : HasOpenNormalBasisInClass C G) :
    ∃ S : TransfiniteClosedNormalSeries C G (localWeight G).ord,
      ∀ ν < (localWeight G).ord, quotientLocalWeight G (S.series ν).toSubgroup <
        localWeight G := by
  obtain ⟨S⟩ := build_transfiniteClosedNormalSeries_of_localWeight_le C G
    (localWeight G).ord hC hG (Cardinal.card_ord _).ge
  refine ⟨S, fun ν hν ↦ (S.quotientLocalWeight_le hν.le).trans_lt ?_⟩
  exact max_lt (Cardinal.one_lt_aleph0.trans_le
    (aleph0_le_localWeight_of_infinite_profiniteGroup G)) (Cardinal.lt_ord.mp hν)

end ProCGroups.LocalWeight
