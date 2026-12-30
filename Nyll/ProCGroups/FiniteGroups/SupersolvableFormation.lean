/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Supersolvable

/-!
# The formation of finite supersolvable groups

Intersect normal series with the kernels of successive projections.
A finite, jointly injective family of homomorphisms to supersolvable
groups thus produces a cyclic normal series for the source.
-/

@[expose] public section

namespace ProCGroups

open Subgroup Relation

variable {G : Type*} [Group G]

/-- Intersecting a cyclic normal series with a normal subgroup gives
a cyclic normal series in the same ambient group. -/
theorem CyclicNormalStep.inf {N K : Subgroup G} (h : CyclicNormalStep N K)
    (D : Subgroup G) [D.Normal] : CyclicNormalStep (N ⊓ D) (K ⊓ D) := by
  have := h.1
  have := h.2.1
  obtain ⟨x, hx⟩ := (h.comap D.subtype).2.2
  have he := congrArg (Subgroup.map D.subtype) hx
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, map_comap_eq, map_comap_eq, range_subtype] at he
  rw [inf_comm D K, inf_comm D N] at he
  exact ⟨inferInstance, inferInstance, x.val, he⟩

/-- Cyclic normal series above two normal subgroups can be combined
into a series above their intersection. -/
theorem cyclic_series_inf {N K : Subgroup G} [K.Normal]
    (hn : ReflTransGen CyclicNormalStep N ⊤) (hk : ReflTransGen CyclicNormalStep K ⊤) :
    ReflTransGen CyclicNormalStep (N ⊓ K) ⊤ := by
  have h : ReflTransGen CyclicNormalStep (N ⊓ K) (⊤ ⊓ K) :=
    ReflTransGen.lift (· ⊓ K) (fun _ _ hs ↦ CyclicNormalStep.inf hs K) _ _ hn
  rw [top_inf_eq] at h
  exact h.trans hk

/-- A group separated by finitely many homomorphisms to supersolvable
groups is supersolvable. -/
theorem isSupersolvable_of_jointly_injective {ι : Type*} [Finite ι]
    {H : ι → Type*} [∀ i, Group (H i)] (f : ∀ i, G →* H i)
    (h : ∀ i, IsSupersolvable (H i)) (hf : ∀ x : G, (∀ i, f i x = 1) → x = 1) :
    IsSupersolvable G := by
  classical
  let := Fintype.ofFinite ι
  let N (s : Finset ι) := ⨅ i ∈ s, (f i).ker
  have hN (s) : ReflTransGen CyclicNormalStep (N s) ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      have he : N ∅ = ⊤ := top_unique (le_iInf fun i ↦ le_iInf fun hi ↦
        (Finset.notMem_empty i hi).elim)
      rw [he]
    | @insert i s _ ih =>
      rw [show N (insert i s) = N s ⊓ (f i).ker by
        unfold N
        rw [Finset.iInf_insert, inf_comm]]
      exact cyclic_series_inf ih ((h i).above_ker _)
  have he : N Finset.univ = ⊥ :=
    bot_unique fun x hx ↦ hf x fun i ↦
      mem_iInf.mp (mem_iInf.mp hx i) (Finset.mem_univ _)
  have hu := hN Finset.univ
  rwa [he] at hu

namespace FiniteGroupClass

universe u

/-- The class of finite groups admitting a normal series with cyclic factors. -/
def supersolvable : FiniteGroupClass.{u} where
  pred := fun G [_] ↦ Finite G ∧ IsSupersolvable G
  finite_of_mem h := h.1
  mem_of_mulEquiv := by
    intro G H _ _ e h
    have : Finite G := h.1
    exact ⟨Finite.of_equiv G e.toEquiv, h.2.of_surjective (f := e.toMonoidHom) e.surjective⟩

/-- Subgroup closure of the finite supersolvable class. -/
theorem supersolvable_subgroupClosed : SubgroupClosed supersolvable := by
  intro G _ H h
  have : Finite G := h.1
  exact ⟨inferInstance, h.2.of_injective H.subtype_injective⟩

/-- Finite supersolvable groups form a formation. -/
theorem supersolvable_formation : Formation supersolvable := by
  constructor
  · intro G _ N _ h
    have : Finite G := h.1
    exact ⟨inferInstance, h.2.of_surjective (QuotientGroup.mk'_surjective N)⟩
  · intro ι _ G _ H _ f hf _ hH
    have : ∀ i, Finite (H i) := fun i ↦ (hH i).1
    refine ⟨Finite.of_injective f hf, isSupersolvable_of_jointly_injective
      (fun i ↦ (Pi.evalMonoidHom H i).comp f) (fun i ↦ (hH i).2) ?_⟩
    intro x hx
    apply hf
    rw [map_one]
    exact funext hx

end FiniteGroupClass
end ProCGroups
