/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.TopInvariants

/-!
# Nonvanishing over a kernel with cohomology concentrated in degrees zero and one

Shifting once leaves an acyclic module on the kernel, so the fixed-vector
calculation on the quotient applies directly.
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
  (hq : HasPGroupOpenNormalBasis p (G ⧸ K)) {m : ℕ} (hm : pDimension (G ⧸ K) p = ↑(m + 1))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (he : ∀ a : A, p • a = 0)

include hK hq hm hA he

/-- A nonzero first cohomology group on the kernel forces nonvanishing one
degree above the dimension of the quotient, under the finiteness or centrality
hypothesis of Ribes–Zalesskii, Proposition 7.4.2(b). -/
theorem not_vanishing_of_first_kernel
    (hn : ∀ j : ℕ, ∀ x : continuousCohomology (j + 2) (res K.subtype A), x = 0)
    (ht : Nontrivial (continuousCohomology 1 (res K.subtype A)))
    (hf : Finite (continuousCohomology 1 (res K.subtype A)) ∨
      ∃ hc : K ≤ Subgroup.center G, CentralActionTrivial K hc A 1) :
    ¬ ∀ x : continuousCohomology (m + 2) A, x = 0 := by
  intro hz
  have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
  have hY := coinducedQuotient_action_continuous ℤ G A hA
  have ha := fun j ↦ (res_coinducedQuotient_vanishing_iff K hK A hA j).mp (hn j)
  have hv := (vanishing_iff_of_acyclic_kernel K hK (coinducedQuotient ℤ G A) hY ha m).mp
    ((coinducedQuotient_vanishing_iff A hA m).mp hz)
  have h := nontrivial_top_shifted_invariants K hK hq hm A hA he ht hf
  exact (not_subsingleton_iff_nontrivial.mpr h) (subsingleton_of_forall_eq 0 hv)

end ContinuousCohomology
