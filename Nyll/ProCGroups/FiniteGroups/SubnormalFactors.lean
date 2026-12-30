/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SubdirectExtensions
public import Mathlib.GroupTheory.IsSubnormal

/-!
# Quotients of subnormal subgroups

A simple composition factor of a finite group can be described without
choosing a composition series, as a simple quotient of a subnormal
subgroup. This file establishes transport of such sections.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u v

/-- The group `S` occurs as a quotient of some subnormal subgroup of `G`. -/
def HasSubnormalFactor (G : Type u) (S : Type v) [Group G] [Group S] : Prop :=
  ∃ H : Subgroup G, H.IsSubnormal ∧ ∃ f : H →* S, Function.Surjective f

namespace HasSubnormalFactor

variable {G H S : Type*} [Group G] [Group H] [Group S]

/-- Ordinary quotients are subnormal factors. -/
theorem of_surjective {f : G →* S} (hf : Function.Surjective f) : HasSubnormalFactor G S :=
  ⟨⊤, .top, f.comp (Subgroup.topEquiv (G := G)).toMonoidHom,
    hf.comp (Subgroup.topEquiv (G := G)).surjective⟩

/-- Every group occurs as a factor of itself. -/
theorem self (G : Type*) [Group G] : HasSubnormalFactor G G :=
  of_surjective (f := MonoidHom.id G) Function.surjective_id

/-- A subnormal factor of a quotient lifts to a subnormal factor. -/
theorem lift {q : G →* H} (hq : Function.Surjective q) (hs : HasSubnormalFactor H S) :
    HasSubnormalFactor G S := by
  obtain ⟨K, hK, f, hf⟩ := hs
  exact ⟨K.comap q, hK.comap q, f.comp (q.subgroupComap K),
    hf.comp (q.subgroupComap_surjective K hq)⟩

/-- A subnormal factor of a subnormal subgroup is a subnormal factor of
the whole group. -/
theorem of_subnormal {K : Subgroup G} (hK : K.IsSubnormal) (hs : HasSubnormalFactor K S) :
    HasSubnormalFactor G S := by
  obtain ⟨L, hL, f, hf⟩ := hs
  let e := L.equivMapOfInjective K.subtype K.subtype_injective
  exact ⟨L.map K.subtype, hL.trans' hK, f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩

/-- A nontrivial subnormal factor of a simple group is isomorphic to it. -/
theorem equiv_of_simple [IsSimpleGroup G] [Nontrivial S] (hs : HasSubnormalFactor G S) :
    Nonempty (S ≃* G) := by
  obtain ⟨K, hK, f, hf⟩ := hs
  rcases hK.eq_bot_or_top_of_isSimpleGroup (inferInstance : IsSimpleGroup G) with h | h
  · subst K
    exact (not_subsingleton S (Function.Surjective.subsingleton hf)).elim
  · subst K
    let q : G →* S := f.comp Subgroup.topEquiv.symm.toMonoidHom
    have hq : Function.Surjective q := hf.comp Subgroup.topEquiv.symm.surjective
    rcases Subgroup.Normal.eq_bot_or_eq_top q.ker with hk | hk
    · exact ⟨(MulEquiv.ofBijective q ⟨q.ker_eq_bot_iff.mp hk, hq⟩).symm⟩
    · obtain ⟨x, hx⟩ := exists_ne (1 : S)
      obtain ⟨a, rfl⟩ := hq x
      exact (hx (MonoidHom.mem_ker.mp (hk.symm ▸ Subgroup.mem_top a))).elim

/-- A nontrivial factor forces the ambient group to be nontrivial. -/
theorem nontrivial [Nontrivial S] (h : HasSubnormalFactor G S) : Nontrivial G := by
  obtain ⟨H, _, f, hf⟩ := h
  have : Nontrivial H := hf.nontrivial
  exact H.subtype_injective.nontrivial

end HasSubnormalFactor

/-- A class closed under normal subgroups is closed under subnormal subgroups. -/
theorem NormalSubgroupClosed.of_subnormal {C : FiniteGroupClass.{u}}
    (hN : NormalSubgroupClosed C) {G : Type u} [Group G] (hG : C G)
    {H : Subgroup G} (hH : H.IsSubnormal) : C H := by
  induction hH with
  | top => exact C.mem_of_mulEquiv Subgroup.topEquiv.symm hG
  | step H K h _ hn ih =>
    exact C.mem_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h) (hN (H.subgroupOf K) ih)

/-- Melnikov formations are closed under arbitrary subnormal factors. -/
theorem MelnikovFormation.of_subnormalFactor {C : FiniteGroupClass.{u}}
    (hC : MelnikovFormation C) {G S : Type u} [Group G] [Group S]
    (hG : C G) (hs : HasSubnormalFactor G S) : C S := by
  obtain ⟨H, hH, f, hf⟩ := hs
  exact C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)
    (hC.quotientClosed _ (NormalSubgroupClosed.of_subnormal hC.normalSubgroupClosed hG hH))

end ProCGroups.FiniteGroupClass
