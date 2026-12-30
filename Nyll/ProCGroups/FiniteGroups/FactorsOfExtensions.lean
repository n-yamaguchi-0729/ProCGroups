/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SubnormalFactors

/-!
# The simple factors of an extension

Given a simple quotient of a subnormal subgroup, the intersection with
a fixed normal subgroup either surjects onto the simple group or maps
trivially to it. This identifies the collection of factors of an extension
with the union of the collections for the kernel and quotient.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass.HasSubnormalFactor

variable {G Q S : Type*} [Group G] [Group Q] [Group S]

/-- Descend a surjection to a quotient through which it factors. -/
private theorem exists_surjection_of_ker_le {f : G →* S} {q : G →* Q}
    (hf : Function.Surjective f) (hq : Function.Surjective q) (h : q.ker ≤ f.ker) :
    ∃ g : Q →* S, Function.Surjective g := by
  refine ⟨q.liftOfSurjective hq ⟨f, h⟩, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := hf x
  exact ⟨q a, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩

/-- A simple factor of the middle group occurs in the kernel or in
the target of a surjection. -/
theorem ker_or_target [IsSimpleGroup S] {q : G →* Q}
    (hq : Function.Surjective q) (hs : HasSubnormalFactor G S) :
    HasSubnormalFactor q.ker S ∨ HasSubnormalFactor Q S := by
  obtain ⟨H, hH, f, hf⟩ := hs
  let g := q.subgroupMap H
  have : (g.ker.map f).Normal := (inferInstance : g.ker.Normal).map f hf
  rcases Subgroup.Normal.eq_bot_or_eq_top (g.ker.map f) with he | he
  · exact Or.inr ⟨H.map q, hH.map hq, exists_surjection_of_ker_le hf
      (q.subgroupMap_surjective H) ((Subgroup.map_eq_bot_iff _).mp he)⟩
  · left
    refine ⟨H.subgroupOf q.ker, hH.subgroupOf, f.comp (q.ker.subtype.subgroupComap H), ?_⟩
    intro x
    have hx : x ∈ g.ker.map f := he.symm ▸ Subgroup.mem_top x
    obtain ⟨a, ha, rfl⟩ := hx
    have ha' : a.val ∈ q.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    exact ⟨⟨⟨a.val, ha'⟩, a.property⟩, rfl⟩

/-- A simple group occurs in the middle of an extension if and only if
it occurs in the normal subgroup or in the quotient. -/
theorem iff_normal_or_quotient [IsSimpleGroup S] (N : Subgroup G) [N.Normal] :
    HasSubnormalFactor G S ↔ HasSubnormalFactor N S ∨ HasSubnormalFactor (G ⧸ N) S := by
  constructor
  · intro h
    have h' := ker_or_target (QuotientGroup.mk'_surjective N) h
    rwa [QuotientGroup.ker_mk'] at h'
  · exact Or.rec (of_subnormal (inferInstance : N.Normal).isSubnormal)
      (lift (QuotientGroup.mk'_surjective N))

end ProCGroups.FiniteGroupClass.HasSubnormalFactor
