/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NonarchimedeanQuotient

/-! # Detection of the closure of a subgroup by open subgroups -/

public section

namespace ProCGroups.Abelian

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    (D H : AddSubgroup A)

/-- In a group with a basis of open subgroups it suffices to compare
all discrete quotients to obtain inclusion in a closed subgroup. -/
theorem le_closed_of_open_tests (hc : IsClosed (H : Set A))
    (h : ∀ U : AddSubgroup A, IsOpen (U : Set A) → H ≤ U → D ≤ U) :
    D ≤ H := by
  let q := QuotientAddGroup.mk' H
  have := nonarchimedean_quotient H
  intro a ha
  by_contra hn
  have he : q a ≠ 0 := mt (QuotientAddGroup.eq_zero_iff a).mp hn
  obtain ⟨V, hv⟩ := NonarchimedeanAddGroup.is_nonarchimedean ({q a}ᶜ : Set (A ⧸ H))
    (isClosed_singleton.isOpen_compl.mem_nhds he.symm)
  have hk : H ≤ V.toAddSubgroup.comap q := by
    intro b hb
    change q b ∈ V
    rw [show q b = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hb]
    exact V.zero_mem
  exact hv (a := q a) (h _ (V.isOpen.preimage QuotientAddGroup.continuous_mk) hk ha) rfl

theorem topologicalClosure_eq_of_open_tests (hc : IsClosed (H : Set A))
    (h : ∀ U : AddSubgroup A, IsOpen (U : Set A) → (D ≤ U ↔ H ≤ U)) :
    D.topologicalClosure = H := by
  apply le_antisymm
  · apply AddSubgroup.topologicalClosure_minimal _ _ hc
    exact le_closed_of_open_tests D H hc fun U ho => (h U ho).mpr
  · apply le_closed_of_open_tests _ _ (AddSubgroup.isClosed_topologicalClosure _)
    exact fun U ho hu => (h U ho).mp (D.le_topologicalClosure.trans hu)

end ProCGroups.Abelian
