/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Supersolvable groups

A normal series with cyclic factors is a finite chain from the trivial
subgroup to the whole group. Both endpoints of each step are normal in
the ambient group. We express cyclicity by adjoining a single generator
and prove the equivalent quotient formulation.
-/

@[expose] public section

namespace ProCGroups

open Subgroup Relation

variable {G H : Type*} [Group G] [Group H] {N K : Subgroup G}

/-- One inclusion in a normal series with cyclic factors. -/
def CyclicNormalStep (N K : Subgroup G) : Prop :=
  N.Normal ∧ K.Normal ∧ ∃ x : G, K = N ⊔ zpowers x

/-- Supersolvability, with the cyclic normal series written in ascending order. -/
def IsSupersolvable (G : Type*) [Group G] : Prop :=
  ReflTransGen CyclicNormalStep (⊥ : Subgroup G) ⊤

/-- A step is an inclusion of normal subgroups. -/
theorem CyclicNormalStep.le (h : CyclicNormalStep N K) : N ≤ K := by
  obtain ⟨_, _, x, rfl⟩ := h
  exact le_sup_left

/-- Pulling a generator back from the image of `K` gives a generator
of `K` modulo the kernel. -/
theorem eq_sup_zpowers_of_isCyclic_map (f : G →* H) (h : f.ker ≤ K)
    (hc : IsCyclic (K.map f)) : ∃ x : G, K = f.ker ⊔ zpowers x := by
  obtain ⟨y, he⟩ := (K.map f).isCyclic_iff_exists_zpowers_eq.mp hc
  obtain ⟨x, _, rfl⟩ := he.le (mem_zpowers y)
  refine ⟨x, ?_⟩
  rw [← f.map_zpowers] at he
  have hh := congrArg (Subgroup.comap f) he
  rw [comap_map_eq, comap_map_eq_self h, sup_comm] at hh
  exact hh.symm

/-- In a cyclic normal step the upper subgroup has cyclic image modulo
the lower one. -/
theorem cyclicNormalStep_iff [N.Normal] [K.Normal] :
    CyclicNormalStep N K ↔ N ≤ K ∧ IsCyclic (K.map (QuotientGroup.mk' N)) := by
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    obtain ⟨x, hx⟩ := h.2.2
    have hN : N.map (QuotientGroup.mk' N) = ⊥ :=
      (N.map_eq_bot_iff).mpr (QuotientGroup.ker_mk' N).ge
    rw [hx, Subgroup.map_sup, hN, bot_sup_eq, MonoidHom.map_zpowers]
    infer_instance
  · rintro ⟨hle, hc⟩
    have hh := eq_sup_zpowers_of_isCyclic_map (QuotientGroup.mk' N)
      ((QuotientGroup.ker_mk' N).le.trans hle) hc
    rw [QuotientGroup.ker_mk'] at hh
    exact ⟨inferInstance, inferInstance, hh⟩

/-- Cyclic normal steps descend under epimorphisms. -/
theorem CyclicNormalStep.map (h : CyclicNormalStep N K) {f : G →* H}
    (hf : Function.Surjective f) : CyclicNormalStep (N.map f) (K.map f) := by
  obtain ⟨x, hx⟩ := h.2.2
  exact ⟨h.1.map f hf, h.2.1.map f hf, f x,
    by rw [hx, Subgroup.map_sup, MonoidHom.map_zpowers]⟩

/-- Taking the preimage of a cyclic normal series only restricts
its cyclic factors to subgroups. -/
theorem CyclicNormalStep.comap (h : CyclicNormalStep N K) (f : H →* G) :
    CyclicNormalStep (N.comap f) (K.comap f) := by
  have := h.1
  have := h.2.1
  let q := QuotientGroup.mk' N
  have : IsCyclic (K.map q) := (cyclicNormalStep_iff.mp h).2
  have he : (q.comp f).ker = N.comap f := by
    ext x
    exact QuotientGroup.eq_one_iff (f x)
  have hc : IsCyclic ((K.comap f).map (q.comp f)) := by
    rw [← Subgroup.map_map]
    exact isCyclic_of_le (map_mono (map_comap_le f K) :
      ((K.comap f).map f).map q ≤ K.map q)
  have hh := eq_sup_zpowers_of_isCyclic_map (q.comp f)
    (he.le.trans (comap_mono h.le)) hc
  rw [he] at hh
  exact ⟨h.1.comap f, h.2.1.comap f, hh⟩

/-- Homomorphic images of supersolvable groups are supersolvable. -/
theorem IsSupersolvable.of_surjective (h : IsSupersolvable G)
    {f : G →* H} (hf : Function.Surjective f) : IsSupersolvable H := by
  have hh : ReflTransGen CyclicNormalStep ((⊥ : Subgroup G).map f) ((⊤ : Subgroup G).map f) :=
    ReflTransGen.lift (Subgroup.map f) (fun _ _ hs ↦ CyclicNormalStep.map hs hf) _ _ h
  rwa [Subgroup.map_bot, map_top_of_surjective _ hf] at hh

/-- For a homomorphism into a supersolvable group the source has a
cyclic normal series from the kernel to the whole group. -/
theorem IsSupersolvable.above_ker (h : IsSupersolvable G) (f : H →* G) :
    ReflTransGen CyclicNormalStep f.ker ⊤ :=
  ReflTransGen.lift (Subgroup.comap f) (fun _ _ hs ↦ CyclicNormalStep.comap hs f) _ _ h

/-- Subgroups of supersolvable groups are supersolvable. -/
theorem IsSupersolvable.of_injective (h : IsSupersolvable G)
    {f : H →* G} (hf : Function.Injective f) : IsSupersolvable H := by
  have hh := h.above_ker f
  rwa [(MonoidHom.ker_eq_bot_iff f).mpr hf] at hh

end ProCGroups
