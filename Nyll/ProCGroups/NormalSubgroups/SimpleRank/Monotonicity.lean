/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PowerQuotients

/-!
# Rank of quotients and products of a fixed simple group

The S-rank is monotone under continuous quotients and is unchanged
by passing to the quotient by the S-residual. For a direct power of
S it recovers exactly the number of coordinates.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open scoped Cardinal

universe u v w

variable (S : Type v) [Group S] [TopologicalSpace S]

/-- The S-residual of a direct power of S is trivial. -/
theorem simpleResidual_power (I : Type w) : simpleResidual S (I → S) = ⊥ := by
  have h := simpleResidual_le_ker_of_power (ContinuousMonoidHom.id (I → S))
    Function.surjective_id
  exact bot_unique fun _ hx ↦ Subgroup.mem_bot.mpr (h hx)

variable [DiscreteTopology S] [Finite S] [IsSimpleGroup S]

/-- The rank of an arbitrary power of S. -/
theorem simpleRank_power (I : Type w) :
    simpleRank S (I → S) = Cardinal.lift.{v} #I := by
  let f := ContinuousMonoidHom.id (I → S)
  have hk : f.toMonoidHom.ker = simpleResidual S (I → S) :=
    (MonoidHom.ker_eq_bot_iff _).mpr Function.injective_id |>.trans (simpleResidual_power S I).symm
  let e := ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective
    f Function.surjective_id hk
  have h := Cardinal.lift_mk_eq'.mpr (simpleBasis_equiv_of_quotient_equiv e)
  rw [Cardinal.lift_id'.{w, v}, Cardinal.lift_umax.{w, v}] at h
  exact h

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [CompactSpace G] [CompactSpace H]

/-- **Ribes–Zalesskii, Lemma 8.2.5(b).** A continuous epimorphism does
not increase the S-rank. -/
theorem simpleRank_le_of_surjective (f : G →ₜ* H) (hf : Function.Surjective f) :
    simpleRank S H ≤ simpleRank S G :=
  exists_surjective_power_iff.mp
    ⟨(simplePowerProjection S H).comp f, (simplePowerProjection_surjective S H).comp hf⟩

/-- Topological isomorphisms of the source preserve the S-rank. -/
theorem simpleRank_congr (e : G ≃ₜ* H) : simpleRank S G = simpleRank S H :=
  le_antisymm
    (simpleRank_le_of_surjective S ⟨e.symm.toMonoidHom, e.symm.continuous⟩ e.symm.surjective)
    (simpleRank_le_of_surjective S ⟨e.toMonoidHom, e.continuous⟩ e.surjective)

/-- **Ribes–Zalesskii, Lemma 8.2.5(c).** Factoring out the S-residual
does not change the S-rank. -/
theorem simpleRank_quotient_simpleResidual :
    simpleRank S (G ⧸ simpleResidual S G) = simpleRank S G := by
  let e := simpleResidualQuotientEquiv S G
  exact le_antisymm (simpleRank_le_of_surjective S (ContinuousMonoidHom.quotientMk _)
    (QuotientGroup.mk'_surjective _))
    (exists_surjective_power_iff.mp ⟨⟨e.toMonoidHom, e.continuous⟩, e.surjective⟩)

omit [Finite S] [DiscreteTopology S] in
/-- A group has S-rank zero if and only if it has no continuous quotient S. -/
theorem simpleRank_eq_zero_iff [T1Space S] :
    simpleRank S G = 0 ↔ ¬ ∃ f : G →ₜ* S, Function.Surjective f := by
  rw [simpleRank, Cardinal.mk_eq_zero_iff]
  constructor
  · rintro h ⟨f, hf⟩
    obtain ⟨y, hy⟩ := exists_ne (1 : S)
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ (simplePowerProjection S G).toMonoidHom.ker :=
      funext fun i ↦ isEmptyElim i
    rw [ker_simplePowerProjection, mem_simpleResidual_iff] at hx
    exact hy (hx f hf)
  · exact fun h ↦ ⟨fun i ↦ h ⟨simpleProjection i.val, simpleProjection_surjective _⟩⟩

end ProCGroups.NormalSubgroups
