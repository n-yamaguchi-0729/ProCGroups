/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # Primary factors of a finite image of an abelian quotient -/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v

variable (p : ℕ) [Fact p.Prime]

local notation "P" => FiniteGroupClass.pGroup p
local notation "P₀" => FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
variable {B : Type u} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Finite B] [DiscreteTopology B]

/-- For a finite abelian quotient the complementary coordinate has degree
prime to p. The primary coordinate retains the supplied factorization. -/
theorem exists_finitePrimaryPair_of_factorization
    {H H' : Type v} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    (g : H →ₜ* H') (r : H →ₜ* A) (f : A →ₜ* B)
    (rₚ : H' →ₜ* (A ⧸ proCResidualCore P A))
    (h : ∀ t, (primaryQuotientPair p A (r t)).1 = rₚ (g t)) :
    ∃ (q₀ : H →ₜ* (B ⧸ proCResidualCore P₀ B))
      (qₚ : H' →ₜ* (B ⧸ proCResidualCore P B)),
      Nat.Coprime p (Nat.card (B ⧸ proCResidualCore P₀ B)) ∧
      ∀ t, primaryQuotientPair p B (f (r t)) = (qₚ (g t), q₀ t) := by
  let B₀ := B ⧸ proCResidualCore P₀ B
  let k₀ : B →ₜ* B₀ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let q₀ := k₀.comp (f.comp r)
  have hN : proCResidualCore P A ≤ (proCResidualCore P B).comap f.toMonoidHom :=
    Subgroup.map_le_iff_le_comap.mp
      (map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.pGroup_hereditary p) f)
  let fₚ := QuotientGroup.mapContinuousMonoidHom f hN
  let qₚ := fₚ.comp rₚ
  have hB₀ : HasOpenNormalBasisInClass P₀ B₀ :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass
      (FiniteGroupClass.sigmaGroup_formation _)
  have : DiscreteTopology B₀ := QuotientGroup.discreteTopology (isOpen_discrete _)
  let bot : OpenNormalSubgroup B₀ :=
    { toOpenSubgroup := ⟨⊥, isOpen_discrete _⟩
      isNormal' := inferInstanceAs (⊥ : Subgroup B₀).Normal }
  have hB₀' := hB₀.quotient_mem (FiniteGroupClass.sigmaGroup_formation _) bot
  have hCard : FiniteGroupClass.sigmaGroup (({p} : Set ℕ)ᶜ) B₀ :=
    (FiniteGroupClass.sigmaGroup _).mem_of_mulEquiv
      (QuotientGroup.quotientBot : (B₀ ⧸ (⊥ : Subgroup B₀)) ≃* B₀) hB₀'
  have hp : Nat.Coprime p (Nat.card B₀) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (hCard.2 p Fact.out (fun hp => hp (Set.mem_singleton p)))
  refine ⟨q₀, qₚ, hp, ?_⟩
  intro t
  apply Prod.ext
  · change fₚ ((primaryQuotientPair p A (r t)).1) = fₚ (rₚ (g t))
    rw [h t]
  · rfl

end ProCGroups.ProC
