/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices
public import Nyll.ProCGroups.ProP.ProPCharacterRank

/-!
# Bounds on continuous characters and the number of generators

For a group generated topologically by at most `d` elements, the
continuous characters modulo a prime `p` are determined by at most
`d` values. The upper bound passes to continuous quotients. For pro-`p`
groups the bound also suffices, by the generator-rank criterion.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGeneration ClassFieldTower.ProP

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
  {p d : ℕ}

/-- Pullback by a continuous epimorphism carries a bound on the
number of characters over to the quotient. -/
theorem character_bound_of_surjective (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hc : Finite (G →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (G →ₜ* Multiplicative (ZMod p)) ≤ p ^ d) :
    Finite (Q →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (Q →ₜ* Multiplicative (ZMod p)) ≤ p ^ d := by
  have := hc.1
  let pull := fun χ : Q →ₜ* Multiplicative (ZMod p) ↦ χ.comp f
  have hi : Function.Injective pull := by
    intro χ ψ h
    apply ContinuousMonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact DFunLike.congr_fun h x
  exact ⟨Finite.of_injective pull hi, (Nat.card_le_card_of_injective pull hi).trans hc.2⟩

variable [IsTopologicalGroup G]

/-- A generating set of size at most `d` bounds the number of
continuous prime characters by `p ^ d`. -/
theorem character_bound_of_topologicallyGeneratedByAtMost
    (h : TopologicallyGeneratedByAtMost d G) (hp : p.Prime) :
    Finite (G →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (G →ₜ* Multiplicative (ZMod p)) ≤ p ^ d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, hg⟩ := h
  let ev := fun χ : G →ₜ* Multiplicative (ZMod p) ↦ fun x : s ↦ χ x.val
  have hi : Function.Injective ev := fun _ _ he ↦
    continuousMonoidHom_eq_of_eqOn_topologicalGenerators hg fun x hx ↦ congrFun he ⟨x, hx⟩
  refine ⟨Finite.of_injective ev hi, (Nat.card_le_card_of_injective ev hi).trans ?_⟩
  rw [Nat.card_fun, Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p),
    Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.pow_le_pow_right hp.pos hs

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Fact p.Prime]

attribute [local instance] continuousH1ZModModule

/-- For a pro-`p` group, an upper bound on the character count suffices
for a bound on the number of generators. No finite-generation
hypothesis is required. -/
theorem topologicallyGeneratedByAtMost_of_proP_character_bound
    (hG : HasPGroupOpenNormalBasis p G)
    (hc : Finite (G →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (G →ₜ* Multiplicative (ZMod p)) ≤ p ^ d) :
    TopologicallyGeneratedByAtMost d G := by
  have := hc.1
  have : Finite (ContinuousH1ZMod (p := p) (G := G)) :=
    Finite.of_equiv (G →ₜ* Multiplicative (ZMod p)) h1CharacterEquiv.symm
  have : Module.Finite (ZMod p) (ContinuousH1ZMod (p := p) (G := G)) := .of_finite
  have he := Module.natCard_eq_pow_finrank
    (K := ZMod p) (V := ContinuousH1ZMod (p := p) (G := G))
  rw [Nat.card_congr h1CharacterEquiv, Nat.card_zmod] at he
  have hd := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (he.ge.trans hc.2)
  exact (topologicallyGeneratedByAtMost_of_character_card hG _ he).mono hd

end ProCGroups.ProC
