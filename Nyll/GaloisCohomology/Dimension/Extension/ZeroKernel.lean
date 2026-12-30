/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.Subadditivity
public import Nyll.GaloisCohomology.Dimension.TopDegree.Nonvanishing

/-!
# A kernel of p-dimension zero

Acyclicity on the kernel compares vanishing in positive degrees
with vanishing for the quotient action on the fixed vectors. For
trivial prime-field coefficients this fixed module is nonzero.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation AddCommGroup
open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime]

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The zero-dimensional kernel case of Ribes–Zalesskii,
Proposition 7.4.2(b). If the quotient is pro-p of finite p-dimension,
its p-dimension is a lower bound for the ambient p-dimension. -/
theorem quotient_dimension_le_of_zero_kernel (K : Subgroup G) [K.Normal]
    (hK : IsClosed (K : Set G)) (hq : HasPGroupOpenNormalBasis p (G ⧸ K))
    (hn : pDimension K p = 0) {m : ℕ} (hm : pDimension (G ⧸ K) p = ↑m) :
    ↑m ≤ pDimension G p := by
  cases m with
  | zero =>
    rw [Nat.cast_zero]
    exact zero_le
  | succ m =>
    have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
    let A := trivialIntegralZModPLifted p G
    have : DiscreteTopology A := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
    have : Finite A := inferInstanceAs (Finite (ULift.{u} (ZMod p)))
    have hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2) := continuous_snd
    have he (a : A) : p • a = 0 := by
      apply ULift.ext
      change p • (show ULift.{u} (ZMod p) from a).down = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have : DiscreteTopology (res K.subtype A) := inferInstanceAs (DiscreteTopology A)
    have hac (i : ℕ) : ∀ x : continuousCohomology (i + 1) (res K.subtype A), x = 0 := by
      have hi : pDimension K p < ↑(i + 1) := by rw [hn]; exact Nat.cast_pos.mpr i.succ_pos
      exact vanishesOnExponent_of_pDimension_lt Fact.out hi (res K.subtype A)
        (hA.comp (continuous_subtypeVal.prodMap continuous_id)) he
    let T := quotientInvariants A K
    have : Finite T := Finite.of_injective (fun a : T ↦ a.val) Subtype.val_injective
    let t : T := ⟨ULift.up (1 : ZMod p), fun _ ↦ rfl⟩
    have : Nontrivial T := nontrivial_of_ne t 0 fun ht ↦
      one_ne_zero (congrArg (fun a : T ↦ a.val.down) ht)
    have hd := (dimension_eq_pDimension_of_proP hq).trans hm
    have := nontrivial_top_of_proP hq hd T (quotientInvariants_action_continuous K hA)
      (primaryComponent_eq_top_of_annihilator (fun a : T ↦ Subtype.ext (he a.val)))
    apply le_of_not_gt
    intro hlt
    have hv := vanishesOnExponent_of_pDimension_lt Fact.out hlt A hA he
    have hz := (vanishing_iff_of_acyclic_kernel K hK A hA hac m).mp hv
    exact not_subsingleton (continuousCohomology (m + 1) T) (subsingleton_of_forall_eq 0 hz)

end ContinuousCohomology
