/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SubnormalFactors

/-!
# Finite groups separated by simple quotients

We first describe products of finite simple groups in Δ through separating quotient maps.
This description makes it possible to work with arbitrary normal subgroups without
choosing coordinates. The equivalence with direct products is proved separately.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u v

/-- A normal subgroup on which a simple quotient map is nontrivial
still maps onto the whole simple group. -/
theorem surjective_restrict_of_simple {G : Type u} [Group G] {S : Type v} [Group S]
    [IsSimpleGroup S] (N : Subgroup G) [hN : N.Normal] {f : G →* S}
    (hf : Function.Surjective f) {x : G} (hx : x ∈ N) (hne : f x ≠ 1) :
    Function.Surjective (f.comp N.subtype) := by
  have := hN.map f hf
  have htop : N.map f = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left
    (fun he ↦ hne ((N.map_eq_bot_iff.mp he) hx))
  intro y
  have hy : y ∈ N.map f := htop.symm ▸ Subgroup.mem_top y
  obtain ⟨z, hz, he⟩ := Subgroup.mem_map.mp hy
  exact ⟨⟨z, hz⟩, he⟩

/-- The finite groups separated by epimorphisms to simple groups in Δ.
Equivalently, these are finite direct products of such groups. -/
def simpleProducts (Δ : FiniteGroupClass.{u}) : FiniteGroupClass.{u} where
  pred G _ := Finite G ∧ ∀ x : G, x ≠ 1 → ∃ (S : Type u) (_ : Group S),
    IsSimpleGroup S ∧ Δ S ∧ ∃ f : G →* S, Function.Surjective f ∧ f x ≠ 1
  finite_of_mem := And.left
  mem_of_mulEquiv := by
    intro G H _ _ e hG
    have := hG.1
    refine ⟨Finite.of_injective e.symm e.symm.injective, ?_⟩
    intro x hx
    obtain ⟨S, g, hs, hS, f, hf, hne⟩ := hG.2 (e.symm x)
      (fun h ↦ hx (e.symm.injective (h.trans (map_one e.symm).symm)))
    exact ⟨S, g, hs, hS, f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective, hne⟩

variable (Δ : FiniteGroupClass.{u})

/-- Among simple groups we recover precisely the simple members of Δ. -/
theorem simpleProducts_simple_iff (G : Type u) [Group G] [IsSimpleGroup G] :
    simpleProducts Δ G ↔ Δ G := by
  constructor
  · intro hG
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨S, g, hs, hS, f, hf, _⟩ := hG.2 x hx
    obtain ⟨e⟩ := (HasSubnormalFactor.of_surjective hf).equiv_of_simple
    exact Δ.mem_of_mulEquiv e hS
  · intro hG
    exact ⟨finite hG, fun _ hx ↦ ⟨G, _, inferInstance, hG, MonoidHom.id G,
      Function.surjective_id, hx⟩⟩

/-- Normal subgroups inherit separation by the given simple quotients. -/
theorem simpleProducts_normalSubgroupClosed : NormalSubgroupClosed (simpleProducts Δ) := by
  intro G _ N _ hG
  have := hG.1
  refine ⟨inferInstance, ?_⟩
  intro x hx
  obtain ⟨S, g, hs, hS, f, hf, hne⟩ := hG.2 x (fun h ↦ hx (Subtype.ext h))
  exact ⟨S, g, hs, hS, f.comp N.subtype,
    surjective_restrict_of_simple N hf x.property hne, hne⟩

end ProCGroups.FiniteGroupClass
