/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Nyll.ProCGroups.ProP.H1GeneratorRank
public import Nyll.ProCGroups.Abelian.PrimeExponentCharacters
public import Nyll.ProCGroups.FreeProC.PadicAbelianization

/-!
# Finite characters supply the missing finite-generation hypothesis

The continuous prime characters separate the actual power-commutator quotient. Their
finiteness therefore makes that quotient finite, and the existing Burnside criterion
supplies topological finite generation.
-/

@[expose] public section

noncomputable section

universe u

open scoped IsMulCommutative
open ProCGroups.Generation ProCGroups.FiniteGeneration

namespace ClassFieldTower.ProP

variable {p : ℕ} [Fact p.Prime]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

local instance : (closedPowerCommutator p G).Normal := closedPowerCommutator_normal p G
local instance : IsClosed (closedPowerCommutator p G : Set G) :=
  isClosed_closedPowerCommutator p G
local instance : IsMulCommutative (powerCommutatorQuotient p G) :=
  powerCommutatorQuotient_isMulCommutative p G
local instance : Module (ZMod p) (Additive (powerCommutatorQuotient p G)) :=
  AddCommGroup.zmodModule fun x => powerCommutatorQuotient_pow_eq_one p G x.toMul
local instance : Module (ZMod p) (ContinuousH1ZMod (p := p) (G := G)) :=
  continuousH1ZModModule

/-- Finitely many prime characters force the actual elementary quotient to be finite. -/
theorem finite_powerCommutatorQuotient_of_finite_characters
    [Finite (G →ₜ* Multiplicative (ZMod p))] : Finite (powerCommutatorQuotient p G) := by
  let Q := powerCommutatorQuotient p G
  let : TotallyDisconnectedSpace Q :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (closedPowerCommutator p G) (isClosed_closedPowerCommutator p G)
  let : Finite (Q →ₜ* Multiplicative (ZMod p)) :=
    Finite.of_equiv (G →ₜ* Multiplicative (ZMod p))
      (characterPowerCommutatorQuotientEquiv (p := p) (G := G))
  let ev : Q → ((Q →ₜ* Multiplicative (ZMod p)) → Multiplicative (ZMod p)) :=
    fun x χ => χ x
  apply Finite.of_injective ev
  intro x y hxy
  by_contra hne
  have hdiff : x * y⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  obtain ⟨χ, hχ⟩ := ProCGroups.Abelian.exists_prime_character_profinite
    (powerCommutatorQuotient_pow_eq_one p G) hdiff
  apply hχ
  rw [map_mul, map_inv, show χ x = χ y from congrFun hxy χ, mul_inv_cancel]

/-- Finite prime-character data supplies finite generation; it is not an extra assumption. -/
theorem topologicallyFinitelyGenerated_of_finite_characters
    (hG : ProCGroups.ProC.HasPGroupOpenNormalBasis p G)
    [Finite (G →ₜ* Multiplicative (ZMod p))] : TopologicallyFinitelyGenerated G := by
  classical
  let Q := powerCommutatorQuotient p G
  let : Finite Q := finite_powerCommutatorQuotient_of_finite_characters (p := p)
  let : Fintype Q := Fintype.ofFinite Q
  let q := powerCommutatorQuotientMk p G
  let lift : Q → G := Function.surjInv (powerCommutatorQuotientMk_surjective p G)
  let s : Finset G := Finset.univ.image lift
  refine ⟨s, (topologicallyGenerates_iff_powerCommutatorQuotient_image hG).mpr ?_⟩
  have hfull : q '' (s : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    refine ⟨lift y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, ?_⟩
    exact Function.surjInv_eq (powerCommutatorQuotientMk_surjective p G) y
  rw [hfull]
  change (Subgroup.closure Set.univ).topologicalClosure = ⊤
  rw [Subgroup.closure_univ]
  exact top_unique (Subgroup.le_topologicalClosure ⊤)

/-- The cardinality p^d of actual continuous prime characters gives a generating set
of size at most d, with finite generation proved from that same cardinality. -/
theorem topologicallyGeneratedByAtMost_of_character_card
    (hG : ProCGroups.ProC.HasPGroupOpenNormalBasis p G) (d : ℕ)
    (hc : Nat.card (G →ₜ* Multiplicative (ZMod p)) = p ^ d) :
    TopologicallyGeneratedByAtMost d G := by
  let : Finite (G →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hfg := topologicallyFinitelyGenerated_of_finite_characters hG
  let : Finite (ContinuousH1ZMod (p := p) (G := G)) :=
    Finite.of_equiv (G →ₜ* Multiplicative (ZMod p)) h1CharacterEquiv.symm
  have hdim : Module.finrank (ZMod p) (ContinuousH1ZMod (p := p) (G := G)) = d := by
    have hn := Module.natCard_eq_pow_finrank
      (K := ZMod p) (V := ContinuousH1ZMod (p := p) (G := G))
    rw [Nat.card_congr h1CharacterEquiv, hc, Nat.card_zmod] at hn
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hn).symm
  apply (topologicallyGeneratedByAtMost_iff_powerCommutatorQuotientRank_le hG hfg).mpr
  rw [← topologicalGeneratorRank_eq_powerCommutatorQuotientRank hG hfg,
    topologicalGeneratorRank_eq_finrank_continuousH1 hG hfg, hdim]

end ClassFieldTower.ProP
