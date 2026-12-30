/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Norm quotients after a change from multiplicative to additive presentations -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

variable {G A : Type*} [CommGroup G] [AddCommGroup A]
    (q : G →* Multiplicative A) (hq : Function.Surjective q)
    (K M : Subgroup G) (N : AddSubgroup A)
    (hk : q.ker = K) (hm : M.map q = N.toSubgroup)

include hk hm in
/-- The full preimage of the given norm group includes the subgroup
killed in the change of presentation. -/
theorem comap_of_presentation :
    N.toSubgroup.comap q = M ⊔ K := by
  rw [← hm, Subgroup.comap_map_eq, hk]

/-- Passage to a quotient, keeping the multiplicative and additive
presentations on their respective sides. -/
def quotientPresentation (hq : Function.Surjective q) (hk : q.ker = K)
    (hm : M.map q = N.toSubgroup) : (G ⧸ (M ⊔ K)) ≃* Multiplicative (A ⧸ N) := by
  let r := (QuotientAddGroup.mk' N).toMultiplicative.comp q
  have hr : Function.Surjective r := by
    intro b
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective N b.toAdd
    obtain ⟨x, hx⟩ := hq (Multiplicative.ofAdd a)
    refine ⟨x, ?_⟩
    change Multiplicative.ofAdd (QuotientAddGroup.mk' N (q x).toAdd) = b
    rw [hx]
    exact congrArg Multiplicative.ofAdd ha
  have he : r.ker = M ⊔ K := by
    rw [← comap_of_presentation q K M N hk hm]
    ext x
    exact QuotientAddGroup.eq_zero_iff (q x).toAdd
  exact (QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective r hr)

@[simp]
theorem quotientPresentation_mk (a : G) :
    (quotientPresentation q K M N hq hk hm (QuotientGroup.mk a)).toAdd =
      QuotientAddGroup.mk (q a).toAdd := rfl

end ProCGroups.Abelian
