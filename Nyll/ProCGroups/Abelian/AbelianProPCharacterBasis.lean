/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ProPCharacterRank
public import Nyll.ProCGroups.Abelian.PadicProductCharacters
public import Nyll.ProCGroups.Abelian.PrimePowerCharacters
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# A free p-adic presentation from the actual finite-character counts

The count of prime characters supplies generators. Their continuous p-adic powers give a
surjection from a finite p-adic product. Counts at every power force surjectivity on
characters; prime-power character separation then kills the kernel. Neither finite
generation nor torsion-freeness is an additional input.
-/

@[expose] public section

noncomputable section

universe u

open ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Generation

namespace ProCGroups.Abelian

variable {p : ℕ} [Fact p.Prime]
  {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The actual continuous cyclic-character counts construct a p-adic basis of the group.
The basis has exactly the geometric exponent appearing in those counts. -/
theorem exists_padicProductEquiv_of_character_card
    (hG : HasPGroupOpenNormalBasis p G) (d : ℕ)
    (hc : ∀ n : ℕ, Nat.card (G →ₜ* Multiplicative (ZMod (p ^ n))) = (p ^ n) ^ d) :
    ∃ s : Finset G, s.card = d ∧
      Nonempty (G ≃ₜ* (s → ULift.{u} (Multiplicative ℤ_[p]))) := by
  classical
  have hc₁ : Nat.card (G →ₜ* Multiplicative (ZMod p)) = p ^ d := by
    calc
      _ = Nat.card (G →ₜ* Multiplicative (ZMod (p ^ 1))) :=
        (congrArg (fun m : ℕ => Nat.card (G →ₜ* Multiplicative (ZMod m))) (pow_one p)).symm
      _ = (p ^ 1) ^ d := hc 1
      _ = _ := congrArg (fun m : ℕ => m ^ d) (pow_one p)
  obtain ⟨s, hs_card, hs_gen⟩ :=
    ClassFieldTower.ProP.topologicallyGeneratedByAtMost_of_character_card hG d hc₁
  let f := padicLinearCombination p hG (fun i : s => (i : G))
  have hf : Function.Surjective f :=
    continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f hs_gen (by
      intro g hg
      exact ⟨padicBasisVector p (⟨g, hg⟩ : s),
        padicLinearCombination_basis p hG _ (⟨g, hg⟩ : s)⟩)
  have hchars (n : ℕ) : Function.Bijective
      (fun χ : G →ₜ* Multiplicative (ZMod (p ^ n)) => χ.comp f) := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let : Finite ((s → ULift.{u} (Multiplicative ℤ_[p])) →ₜ*
        Multiplicative (ZMod (p ^ n))) :=
      Finite.of_equiv (s → Multiplicative (ZMod (p ^ n)))
        (padicProductCharacterEquiv p n).symm
    have hinj : Function.Injective
        (fun χ : G →ₜ* Multiplicative (ZMod (p ^ n)) => χ.comp f) := by
      intro χ ψ heq
      ext g
      obtain ⟨a, rfl⟩ := hf g
      exact DFunLike.congr_fun heq a
    apply hinj.bijective_of_nat_card_le
    rw [natCard_padicProductCharacters, hc, Fintype.card_coe]
    exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) hs_card
  have hfinj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro a ha
    by_contra hne
    obtain ⟨n, _, χ, hχ⟩ := exists_primePower_character_proP
      (hasPGroupOpenNormalBasis_padics p s) hne
    obtain ⟨ψ, hψ⟩ := (hchars n).surjective χ
    apply hχ
    have h := DFunLike.congr_fun hψ a
    change ψ (f a) = χ a at h
    rw [ha, map_one] at h
    exact h.symm
  have hsize : s.card = d := by
    have h := Nat.card_congr (Equiv.ofBijective _ (hchars 1))
    rw [hc, natCard_padicProductCharacters, Fintype.card_coe, pow_one] at h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm
  exact ⟨s, hsize, ⟨(ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom f.continuous ⟨hfinj, hf⟩).symm⟩⟩

end ProCGroups.Abelian
