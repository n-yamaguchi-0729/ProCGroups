/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Restricting a closed normal kernel through an actual compact embedding

Checking every original conjugate generator suffices even when the covering subgroup is not
normal. Compactness keeps the embedded character kernel closed, and injectivity recovers the
original covering-group element.
-/

@[expose] public section

namespace ProCGroups

/-- Original conjugate-generator killing passes through an injective compact
covering-group map to the full closed normal kernel preimage. -/
theorem closedNormalClosure_comap_le_ker_of_conjugates
    {G J Q : Type*} [Group G] [Group J] [Group Q]
    [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace Q]
    [IsTopologicalGroup G] [CompactSpace J] [T2Space G] [T2Space Q]
    (i : J →ₜ* G) (hi : Function.Injective i) (q : J →ₜ* Q)
    (S : Set G)
    (hS : ∀ (g : G) (s : G), s ∈ S →
      (MulAut.conj g) s ∈ q.toMonoidHom.ker.map i.toMonoidHom) :
    (Subgroup.normalClosure S).topologicalClosure.comap i.toMonoidHom ≤
      q.toMonoidHom.ker := by
  have hN : (Subgroup.normalClosure S).topologicalClosure ≤
      q.toMonoidHom.ker.map i.toMonoidHom := by
    apply Subgroup.topologicalClosure_minimal
    · change Subgroup.closure (Group.conjugatesOfSet S) ≤ _
      apply (Subgroup.closure_le _).mpr
      intro x hx
      obtain ⟨s, hs, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      exact hg ▸ hS g s hs
    · change IsClosed (i '' (q.toMonoidHom.ker : Set J))
      exact ((isClosed_eq q.continuous_toFun continuous_const).isCompact.image
        i.continuous_toFun).isClosed
  intro a ha
  obtain ⟨b, hb, hba⟩ := hN ha
  have heq : b = a := hi hba
  exact heq ▸ hb

end ProCGroups
