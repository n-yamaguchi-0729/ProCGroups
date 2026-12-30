/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PrimeRank
public import Nyll.ProCGroups.ProP.ContinuousH1

/-!
# Prime rank and first cohomology

With trivial coefficients in a cyclic group of prime order, nonzero
continuous characters are surjective. Thus the p-rank detects whether
the first continuous cohomology group vanishes.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open ClassFieldTower.ProP

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- At an abelian simple group, rank zero is equivalent to the
vanishing of all continuous characters with this target. -/
theorem simpleRank_eq_zero_iff_subsingleton (S : Type*) [CommGroup S]
    [TopologicalSpace S] [T1Space S] [IsSimpleGroup S] :
    simpleRank S G = 0 ↔ Subsingleton (G →ₜ* S) := by
  rw [simpleRank_eq_zero_iff, subsingleton_iff_forall_eq (1 : G →ₜ* S)]
  constructor
  · intro h f
    rcases Subgroup.Normal.eq_bot_or_eq_top f.toMonoidHom.range with hbot | htop
    · ext x
      have hx : f x ∈ f.toMonoidHom.range := ⟨x, rfl⟩
      rw [hbot] at hx
      exact hx
    exact (h ⟨f, MonoidHom.range_eq_top.mp htop⟩).elim
  rintro h ⟨f, hf⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : S)
  obtain ⟨x, hx⟩ := hf a
  rw [h f] at hx
  exact ha hx.symm

/-- **Ribes–Zalesskii, Exercise 8.2.8(1).** The p-rank vanishes
precisely when H¹ with trivial coefficients in ℤ/pℤ vanishes. -/
theorem pRank_eq_zero_iff_continuousH1 (p : ℕ) [Fact p.Prime] :
    pRank p G = 0 ↔ Subsingleton (ContinuousH1ZMod (p := p) (G := G)) := by
  have := isSimpleGroup_primeCyclic p
  exact (simpleRank_eq_zero_iff_subsingleton _).trans h1CharacterEquiv.subsingleton_congr.symm

end ProCGroups.NormalSubgroups
