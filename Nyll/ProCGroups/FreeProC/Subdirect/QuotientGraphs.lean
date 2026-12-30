/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.Descent
public import Nyll.ProCGroups.FreeProC.Subdirect.Pullbacks
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Quotient graphs of closed subdirect products
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}
    [CompactSpace G] [CompactSpace H] [T2Space G]

namespace IsClosedSubdirect

variable (hR : IsClosedSubdirect R)

include hR

/-- A closed subdirect product is a pullback over the quotient of
the second factor by its Goursat kernel. -/
theorem quotient_epimorphism (N : Subgroup H) [N.Normal] (hn : R.goursatSnd = N) :
    ∃ f : G →ₜ* H ⧸ N, Function.Surjective f ∧
      ∀ g h, (g, h) ∈ R ↔ f g = QuotientGroup.mk' N h :=
  hR.exists_epimorphism (ContinuousMonoidHom.quotientMk N)
    (QuotientGroup.mk'_surjective N) (hn.trans (QuotientGroup.ker_mk' N).symm)

/-- Topological Goursat lemma. The common abstract quotient is a
common topological quotient, with the stated values on pairs in the relation. -/
theorem quotient_equiv [IsTopologicalGroup H] [T2Space H] :
    letI := hR.normal_fst
    letI := hR.normal_snd
    ∃ e : G ⧸ R.goursatFst ≃ₜ* H ⧸ R.goursatSnd,
      ∀ g h, (g, h) ∈ R ↔ e (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ h := by
  have := hR.normal_fst
  have := hR.normal_snd
  have := hR.closed_snd
  obtain ⟨f, hs, hf⟩ := hR.quotient_epimorphism R.goursatSnd rfl
  have hk : f.toMonoidHom.ker = R.goursatFst := by
    ext g
    rw [Subgroup.mem_goursatFst, hf, map_one]
    rfl
  refine ⟨ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hs hk, ?_⟩
  intro g h
  rw [ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk]
  exact hf g h

/-- A trivial right kernel gives the graph of an epimorphism. -/
theorem exists_graph (hk : R.goursatSnd = ⊥) :
    ∃ f : G →ₜ* H, Function.Surjective f ∧ ∀ g h, (g, h) ∈ R ↔ f g = h :=
  hR.exists_epimorphism (ContinuousMonoidHom.id H) Function.surjective_id
    (hk.trans MonoidHom.ker_id.symm)

/-- With both kernels trivial the relation is the graph of an isomorphism. -/
theorem exists_equiv [T2Space H] (hl : R.goursatFst = ⊥) (hr : R.goursatSnd = ⊥) :
    ∃ e : G ≃ₜ* H, ∀ g h, (g, h) ∈ R ↔ e g = h := by
  obtain ⟨f, hs, hf⟩ := hR.exists_graph hr
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_one f).mpr fun g hg ↦ ?_
    have hm := Subgroup.mem_goursatFst.mpr ((hf g 1).mpr hg)
    rw [hl] at hm
    exact hm
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous ⟨hi, hs⟩, hf⟩

end IsClosedSubdirect

end ProCGroups.FreeProC.Characterization
