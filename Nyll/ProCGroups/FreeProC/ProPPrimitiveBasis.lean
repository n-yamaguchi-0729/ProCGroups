/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.GeneratorRank
public import Nyll.ProCGroups.FreeProC.FiniteBasis
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A primitive element belongs to an actual finite free pro-p basis

A nonzero vector of the finite Frattini quotient extends to a vector-space basis. Lift that
basis, prescribing the chosen element at its own coordinate, and use the existing Burnside
criterion. For a free source, an equally sized generating family is again an actual free
basis.

This gives the group-theoretic step needed after proving that a geometric inertia generator
has primitive abelian image; that geometric primitivity is not assumed implicitly here.
-/

@[expose] public section

noncomputable section

namespace ClassFieldTower.ProP

open ProCGroups ProCGroups.FreeProC ProCGroups.Generation ProCGroups.FiniteGeneration
open scoped IsMulCommutative

universe u

private theorem topologicallyGenerates_zmod_basis
    {p : ℕ} [Fact p.Prime] {Q : Type u}
    [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Module (ZMod p) (Additive Q)] {I : Type u}
    (b : Module.Basis I (ZMod p) (Additive Q)) :
    TopologicallyGenerates (Set.range fun i => (b i).toMul) := by
  let H : Subgroup Q := Subgroup.closure (Set.range fun i => (b i).toMul)
  let A : AddSubgroup (Additive Q) :=
    { carrier := {x | x.toMul ∈ H}
      zero_mem' := H.one_mem
      add_mem' := fun ha hb => H.mul_mem ha hb
      neg_mem' := fun ha => H.inv_mem ha }
  have hspan : Submodule.span (ZMod p) (Set.range b) ≤
      AddSubgroup.toZModSubmodule p A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (b i).toMul ∈ H
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have htop : H = ⊤ := by
    apply top_unique
    intro q _
    have hq : Additive.ofMul q ∈ Submodule.span (ZMod p) (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    exact hspan hq
  change H.topologicalClosure = ⊤
  rw [htop]
  exact top_unique (Subgroup.le_topologicalClosure ⊤)

/-- An element outside the actual Frattini subgroup belongs to a minimal finite
topological generating family. -/
theorem exists_minimal_generatingFamily_containing_of_not_mem_powerCommutator
    {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : ProC.HasPGroupOpenNormalBasis p G)
    (hfg : TopologicallyFinitelyGenerated G)
    (x : G) (hx : x ∉ closedPowerCommutator p G) :
    ∃ (I : Type u), Finite I ∧ ∃ μ : I → G,
      Cardinal.mk I = topologicalGeneratorRank G ∧
        TopologicallyGenerates (Set.range μ) ∧ x ∈ Set.range μ := by
  classical
  let : (closedPowerCommutator p G).Normal := closedPowerCommutator_normal p G
  let : IsClosed (closedPowerCommutator p G : Set G) := isClosed_closedPowerCommutator p G
  let Q := powerCommutatorQuotient p G
  let : IsMulCommutative Q := powerCommutatorQuotient_isMulCommutative p G
  let : CommGroup Q := inferInstance
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule fun a => powerCommutatorQuotient_pow_eq_one p G a.toMul
  let : Finite Q := powerCommutatorQuotient_finite_of_topologicallyFinitelyGenerated hfg
  let q : G →ₜ* Q := powerCommutatorQuotientMk p G
  let v : Additive Q := Additive.ofMul (q x)
  have hv : v ≠ 0 := by
    intro h
    apply hx
    exact (QuotientGroup.eq_one_iff x).mp h
  have hs : LinearIndepOn (ZMod p) id ({v} : Set (Additive Q)) := by
    apply LinearIndepOn.singleton'
    intro r hr
    change r • v = 0 at hr
    by_contra hr0
    apply hv
    calc
      v = (r⁻¹ * r) • v := by rw [inv_mul_cancel₀ hr0, one_smul]
      _ = r⁻¹ • (r • v) := mul_smul _ _ _
      _ = 0 := by rw [hr, smul_zero]
  let I : Type u := hs.extend (Set.subset_univ {v})
  let b : Module.Basis I (ZMod p) (Additive Q) := Module.Basis.extend hs
  have hI : Finite I :=
    Finite.of_injective (fun i : I => (i.val : Additive Q)) Subtype.val_injective
  let bfun : I → Additive Q := fun i => i.val
  let i₀ : I := ⟨v, Module.Basis.subset_extend hs (Set.mem_singleton v)⟩
  let μ₀ : I → G := fun i =>
    Function.surjInv (powerCommutatorQuotientMk_surjective p G) (bfun i).toMul
  let μ : I → G := Function.update μ₀ i₀ x
  have hqμ (i : I) : q (μ i) = (bfun i).toMul := by
    change q (Function.update μ₀ i₀ x i) = (bfun i).toMul
    by_cases hi : i = i₀
    · subst i
      exact congrArg q (Function.update_self i₀ x μ₀)
    · rw [Function.update_of_ne hi]
      exact Function.surjInv_eq (powerCommutatorQuotientMk_surjective p G) (bfun i).toMul
  have himage : q '' Set.range μ = Set.range (fun i => (bfun i).toMul) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hqμ i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨μ i, ⟨i, rfl⟩, hqμ i⟩
  have hgen : TopologicallyGenerates (Set.range μ) := by
    apply (topologicallyGenerates_iff_powerCommutatorQuotient_image hG).mpr
    rw [himage]
    have h := congrArg
      (fun f : I → Additive Q => TopologicallyGenerates (Set.range fun i => (f i).toMul))
      (Module.Basis.coe_extend hs)
    exact h.mp (topologicallyGenerates_zmod_basis b)
  have hcard : Cardinal.mk I = topologicalGeneratorRank G := by
    have hbcard : Module.finrank (ZMod p) (Additive Q) = Nat.card I :=
      Module.finrank_eq_nat_card_basis b
    rw [topologicalGeneratorRank_eq_powerCommutatorQuotient_finrank hG hfg]
    exact (@Nat.cast_card I hI).symm.trans
      (congrArg (fun n : ℕ => (n : Cardinal)) hbcard.symm)
  refine ⟨I, hI, μ, hcard, hgen, i₀, ?_⟩
  exact Function.update_self i₀ x μ₀

/-- In the actual free pro-p source, every element outside the Frattini subgroup is an
element of a free basis with the original finite cardinality. -/
theorem exists_freeProPBasis_containing_of_not_mem_powerCommutator
    {p : ℕ} [Fact p.Prime]
    (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
      (FiniteGroupClass.pGroup p))
    {d : ℕ} (hbasis : Cardinal.mk sourceData.basis = d)
    (x : sourceData.carrier) (hx : x ∉ closedPowerCommutator p sourceData.carrier) :
    ∃ (I : Type u) (μ : I → sourceData.carrier),
      Cardinal.mk I = d ∧
        IsEpimorphicallyFreeProCGroupOnConvergingSet
          (C := FiniteGroupClass.pGroup p) I sourceData.carrier μ ∧ x ∈ Set.range μ := by
  classical
  let eBasis : sourceData.basis ≃ Fin d :=
    Classical.choice (Cardinal.mk_eq_nat_iff.mp hbasis)
  let : Fintype sourceData.basis := Fintype.ofEquiv (Fin d) eBasis.symm
  have hfg : TopologicallyFinitelyGenerated sourceData.carrier := by
    refine ⟨Finset.univ.image sourceData.inclusion, ?_⟩
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      sourceData.isEpimorphicallyFree.generates_range
  have hcyc : ∃ (A : Type u) (_ : Group A) (_ : Finite A),
      FiniteGroupClass.pGroup p A ∧ IsCyclic A ∧ Nontrivial A := by
    refine ⟨ULift.{u} (Multiplicative (ZMod p)), inferInstance, inferInstance,
      ⟨inferInstance, ?_⟩, ?_, inferInstance⟩
    · exact IsPGroup.of_card (n := 1) (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_ulift,
          Fintype.card_multiplicative, ZMod.card, pow_one])
    · exact (MulEquiv.ulift (α := Multiplicative (ZMod p))).isCyclic.mpr inferInstance
  have hrank : topologicalGeneratorRank sourceData.carrier = d := by
    change (topologicalRank sourceData.carrier).toNat = d
    rw [← basisCard_eq_topologicalRank_of_finiteBasis (FiniteGroupClass.pGroup p)
      (FiniteGroupClass.pGroup_formation p).quotientClosed hcyc sourceData,
      hbasis, Cardinal.toNat_natCast]
  obtain ⟨I, hI, μ, hcard, hgen, hmem⟩ :=
    exists_minimal_generatingFamily_containing_of_not_mem_powerCommutator
      sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass hfg x hx
  let : Finite I := hI
  rw [hrank] at hcard
  exact ⟨I, μ, hcard, finite_generatingFamily_is_basis sourceData.isEpimorphicallyFree
    (hbasis.trans hcard.symm) hgen, hmem⟩

end ClassFieldTower.ProP
