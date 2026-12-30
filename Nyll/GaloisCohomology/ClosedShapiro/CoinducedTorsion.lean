/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.SubgroupCoinduction
public import Mathlib.GroupTheory.Torsion

/-!
# Torsion of coinduced discrete representations

A coinduced vector has finite image. Annihilators of its values
can therefore be multiplied to obtain one annihilator of the
vector, also for unbounded primary torsion.
-/

@[expose] public section

open CategoryTheory ContRepresentation
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace TopRep

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (A : TopRep.{u} ℤ H)

open AddCommGroup

variable [CompactSpace G] [DiscreteTopology A]

/-- Any multiplicatively closed family of annihilators passes to coinduction. -/
theorem subgroupCoinduced_annihilator (S : Submonoid ℕ)
    (hA : ∀ a : A, ∃ m ∈ S, m • a = 0)
    (v : subgroupCoinduced H A) : ∃ m ∈ S, m • v = 0 := by
  have hfin : (Set.range v.val).Finite :=
    (isCompact_range v.val.continuous).finite (isDiscrete_iff_discreteTopology.mpr inferInstance)
  have h : ∀ s : Set A, s.Finite → ∃ m ∈ S, ∀ a ∈ s, m • a = 0 := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1, S.one_mem, fun a ha ↦ ha.elim⟩
    | @insert a s _ _ ih =>
      obtain ⟨m, hm, ha⟩ := hA a
      obtain ⟨n, hn, hs⟩ := ih
      refine ⟨m * n, S.mul_mem hm hn, ?_⟩
      intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · rw [mul_comm, mul_smul, ha, smul_zero]
      · rw [mul_smul, hs b hb, smul_zero]
  obtain ⟨m, hm, he⟩ := h _ hfin
  refine ⟨m, hm, subgroupCoinduced_ext H A ?_⟩
  intro g
  rw [map_nsmul, map_zero]
  exact he _ (Set.mem_range_self g)

/-- A discrete torsion representation coinduces to a torsion representation. -/
theorem subgroupCoinduced_isAddTorsion (hA : IsAddTorsion A) :
    IsAddTorsion (subgroupCoinduced H A) := by
  let S : Submonoid ℕ :=
    { carrier := {m | 0 < m}
      one_mem' := Nat.one_pos
      mul_mem' := Nat.mul_pos }
  intro v
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact subgroupCoinduced_annihilator H A S
    (fun a ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a)) v

/-- Coinduction preserves primary torsion without a bounded exponent hypothesis. -/
theorem subgroupCoinduced_primary {p : ℕ} (hA : primaryComponent A p = ⊤) :
    primaryComponent (subgroupCoinduced H A) p = ⊤ := by
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro v
  have ha (a : A) : ∃ m ∈ Submonoid.powers p, m • a = 0 := by
    obtain ⟨k, hk⟩ := mem_primaryComponent.mp ((AddSubgroup.eq_top_iff' _).mp hA a)
    exact ⟨p ^ k, ⟨k, rfl⟩, hk⟩
  obtain ⟨m, ⟨k, rfl⟩, he⟩ := subgroupCoinduced_annihilator H A (Submonoid.powers p) ha v
  exact mem_primaryComponent.mpr ⟨k, he⟩

end TopRep
