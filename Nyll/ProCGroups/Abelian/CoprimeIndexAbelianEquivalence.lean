/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting
public import Nyll.ProCGroups.Abelian.ResidualEquivalenceOfFiniteIndex

/-! # Coprime-index embeddings of profinite abelian groups -/

public section

noncomputable section

namespace ProCGroups.ProC

universe u

variable {A B : Type u} [CommGroup A] [CommGroup B]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
  [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
  [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

attribute [local instance] proCResidualCore_isClosed

/-- The index-three embedding on the original pro-two quotient and the
index-two embedding on its complementary quotient give a continuous
equivalence commuting with every pair of compatible automorphisms. -/
theorem exists_equivariantEquiv_of_index_two_and_three
    (f₂ f₃ : A →ₜ* B) (hf₂ : Function.Injective f₂) (hf₃ : Function.Injective f₃)
    (hd₂ : f₂.toMonoidHom.range.index = 2) (hd₃ : f₃.toMonoidHom.range.index = 3) :
    ∃ e : A ≃ₜ* B, ∀ (a : A ≃ₜ* A) (b : B ≃ₜ* B),
      (∀ x, f₂ (a x) = b (f₂ x)) → (∀ x, f₃ (a x) = b (f₃ x)) →
      ∀ x, e (a x) = b (e x) := by
  let P := FiniteGroupClass.pGroup 2
  let T := FiniteGroupClass.sigmaGroup ({2}ᶜ : Set ℕ)
  let hP := FiniteGroupClass.pGroup_hereditary 2
  let hT := (FiniteGroupClass.sigmaGroup_fullFormation ({2}ᶜ : Set ℕ)).hereditary
  let u := residualQuotientMap hP f₃
  let v := residualQuotientMap hT f₂
  have hu : Function.Bijective u := by
    apply residualQuotientMap_bijective_of_coprime_index
      (FiniteGroupClass.pGroup_formation 2) hP f₃ hf₃ 3 hd₃
    intro J _ hJ
    let : Finite J := hJ.1
    obtain ⟨n, hn⟩ := hJ.2.exists_card_eq
    rw [hn]
    exact (show Nat.Coprime 2 3 from by decide).pow_left n
  have hv : Function.Bijective v := by
    apply residualQuotientMap_bijective_of_coprime_index
      (FiniteGroupClass.sigmaGroup_formation ({2}ᶜ : Set ℕ)) hT f₂ hf₂ 2 hd₂
    intro J _ hJ
    have hTwo : 2 ∉ ({2}ᶜ : Set ℕ) := fun h => h (Set.mem_singleton 2)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (hJ.2 2 Nat.prime_two hTwo)).symm
  let w := u.prodMap v
  have hw : Function.Bijective w := by
    refine ⟨?_, ?_⟩
    · intro x y h
      exact Prod.ext (hu.injective (congrArg Prod.fst h))
        (hv.injective (congrArg Prod.snd h))
    · rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := hu.surjective x
      obtain ⟨b, hb⟩ := hv.surjective y
      exact ⟨(a, b), Prod.ext ha hb⟩
  have : IsClosed (proCResidualCore (FiniteGroupClass.pGroup 2) B : Set B) :=
    proCResidualCore_isClosed _ _
  have : IsClosed (proCResidualCore (FiniteGroupClass.sigmaGroup ({2}ᶜ : Set ℕ)) B : Set B) :=
    proCResidualCore_isClosed _ _
  let W := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    w.toMonoidHom w.continuous hw
  let eA := primaryQuotientPairEquiv 2 A
  let eB := primaryQuotientPairEquiv 2 B
  let e := eA.trans (W.trans eB.symm)
  have hE (x : A) : eB (e x) =
      (QuotientGroup.mk' (proCResidualCore P B) (f₃ x),
       QuotientGroup.mk' (proCResidualCore T B) (f₂ x)) := by
    change eB (eB.symm (W (eA x))) = _
    rw [eB.apply_symm_apply]
    rfl
  refine ⟨e, fun a b ha₂ ha₃ x => eB.injective ?_⟩
  change eB (e (a x)) = primaryQuotientPair 2 B (b (e x))
  rw [primaryQuotientPair_equivariant, hE]
  change (QuotientGroup.mk' (proCResidualCore P B) (f₃ (a x)),
          QuotientGroup.mk' (proCResidualCore T B) (f₂ (a x))) =
    (residualQuotientContinuousMulEquiv hP b (eB (e x)).1,
     residualQuotientContinuousMulEquiv hT b (eB (e x)).2)
  rw [hE]
  rw [ha₂ x, ha₃ x]
  rfl

end ProCGroups.ProC
