/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.TopClass
public import Nyll.GaloisCohomology.Dimension.Extension.ZeroKernel
public import Nyll.GaloisCohomology.Dimension.Extension.Reduction

/-!
# The lower dimension bound for extensions

After pulling back to a Sylow subgroup of the quotient, the trivial
prime-field module detects the lower bound. The vanishing and nonvanishing
hypotheses are used only on its restriction to the kernel.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime] (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G))

include hK

private theorem lower_bound_proP_quotient
    (hq : HasPGroupOpenNormalBasis p (G ⧸ K)) {n m : ℕ}
    (hn : pDimension K p = ↑n) (hm : pDimension (G ⧸ K) p = ↑m)
    (ht : Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p K)))
    (hf : Finite (continuousCohomology n (trivialIntegralZModPLifted p K)) ∨
      K ≤ Subgroup.center G) : ↑(n + m) ≤ pDimension G p := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  cases n with
  | zero =>
    rw [Nat.zero_add]
    rw [Nat.cast_zero] at hn
    exact quotient_dimension_le_of_zero_kernel K hK hq hn hm
  | succ i =>
    cases m with
    | zero =>
      rw [Nat.add_zero, ← hn]
      exact pDimension_closedSubgroup_le K hK p
    | succ j =>
      let T := trivialIntegralZModPLifted p G
      have : DiscreteTopology T := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
      have : DiscreteTopology (res K.subtype T) := inferInstanceAs (DiscreteTopology T)
      have he (a : T) : p • a = 0 := by
        apply ULift.ext
        change p • (show ULift.{u} (ZMod p) from a).down = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hT : Continuous (fun t : G × T ↦ T.ρ t.1 t.2) := continuous_snd
      rw [Nat.succ_add, Nat.add_succ]
      by_contra! hd
      apply not_vanishing_of_top_kernel K hK hq hm T hT he i _ ht _
        (vanishesOnExponent_of_pDimension_lt Fact.out hd T hT he)
      · intro r
        have hi : pDimension K p < ↑(i + r + 2) :=
          hn.trans_lt (Nat.cast_lt.mpr (by omega))
        exact vanishesOnExponent_of_pDimension_lt Fact.out hi (res K.subtype T)
          (hT.comp (continuous_subtypeVal.prodMap continuous_id)) he
      · exact hf.imp_right fun hc ↦ ⟨hc,
          centralActionTrivial_of_trivial K hc T (fun _ _ ↦ rfl) (i + 1)⟩

/-- The two hypotheses on top cohomology give the reverse of subadditivity. -/
theorem pDimension_add_le_of_top_kernel {n m : ℕ}
    (hn : pDimension K p = ↑n) (hm : pDimension (G ⧸ K) p = ↑m)
    (ht : Nontrivial (continuousCohomology n (trivialIntegralZModPLifted p K)))
    (hf : Finite (continuousCohomology n (trivialIntegralZModPLifted p K)) ∨
      K ≤ Subgroup.center G) : ↑(n + m) ≤ pDimension G p :=
  pDimension_add_le_of_proP_reduction K hK hn hm ht hf
    (fun N _ hN hq ↦ lower_bound_proP_quotient N hN hq)

end ContinuousCohomology
