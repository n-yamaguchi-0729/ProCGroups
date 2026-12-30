/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.QuotientIsomorphisms

/-!
# Uniqueness of strong lifting groups of given infinite weight
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Order
open scoped Cardinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [Infinite G] {C : FiniteGroupClass.{u}}

namespace HasStrongLiftingProperty

variable (hC : C.Formation) (hG : HasOpenNormalBasisInClass C G)
    (hH : HasOpenNormalBasisInClass C H)
    (hg : HasStrongLiftingProperty G (.proC C)) (hh : HasStrongLiftingProperty H (.proC C))
    (hw : localWeight G = localWeight H)

include hC hG hH hg hh hw

/-- Strong lifting pro-`C` groups of the same weight are isomorphic
compatibly with any two continuous epimorphisms onto a common
profinite group of smaller weight. -/
theorem exists_equiv_over_proC {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (φ : G →ₜ* B) (α : H →ₜ* B) (hφ : Function.Surjective φ) (hα : Function.Surjective α)
    (hb : localWeight B < localWeight G) :
    ∃ e : G ≃ₜ* H, ∀ g, α (e g) = φ g := by
  have ht := hG.of_surjective hC φ hφ
  exact exists_equiv_over (EpimorphismClass.admissible_proC hC) hg hh hw φ α hφ hα
    ⟨hG, ht⟩ ⟨hH, ht⟩ hb

/-- **Ribes–Zalesskii, Corollary 3.5.7.** Infinite pro-`C` groups of
the same local weight with the strong lifting property are isomorphic. -/
theorem nonempty_equiv_proC : Nonempty (G ≃ₜ* H) := by
  let φ : G →ₜ* PUnit.{u + 1} := 1
  let α : H →ₜ* PUnit.{u + 1} := 1
  have hb : localWeight PUnit.{u + 1} < localWeight G := by
    rw [localWeight_of_finite]
    exact Cardinal.one_lt_aleph0.trans_le (aleph0_le_localWeight_of_infinite_profiniteGroup G)
  obtain ⟨e, _⟩ := exists_equiv_over_proC hC hG hH hg hh hw φ α
    (Function.surjective_to_subsingleton φ) (Function.surjective_to_subsingleton α) hb
  exact ⟨e⟩

end HasStrongLiftingProperty

end ProCGroups.FreeProC.Characterization
