/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InverseLimits.CountableRank
public import Nyll.ProCGroups.FreeProC.InverseLimits.QuotientDiagrams

/-!
# A criterion for freeness using only quotient maps

One can apply the countable inverse-limit theorem directly to a
family of epimorphisms whose kernels separate points and have
common refinements.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open InverseSystems

/-- A countably generated profinite group with generators converging
to one is free if it has enough free quotients to separate points,
with downward directed kernels. Neither chosen bases nor transition
maps are required on the quotients. -/
theorem isFreeOfRank_of_separating_quotients (hC : C.Formation)
    (hr : convergentGeneratorRank G = some κ) (hκ : κ ≤ ℵ₀)
    {I : Type u} [Nonempty I] {Q : I → Type u} [∀ i, Group (Q i)]
    [∀ i, TopologicalSpace (Q i)] [∀ i, IsTopologicalGroup (Q i)]
    [∀ i, CompactSpace (Q i)] [∀ i, T2Space (Q i)] [∀ i, TotallyDisconnectedSpace (Q i)]
    (q : ∀ i, G →ₜ* Q i) (hs : ∀ i, Function.Surjective (q i))
    (hd : Directed (· ≥ ·) fun i ↦ (q i).toMonoidHom.ker)
    (hsep : ∀ g, (∀ i, q i g = 1) → g = 1)
    (hf : ∀ i, ∃ μ, IsFreeOfRank C (Q i) μ) : IsFreeOfRank C G κ := by
  let : Preorder I := Preorder.lift fun i ↦ OrderDual.toDual (q i).toMonoidHom.ker
  have : IsDirectedOrder I := ⟨hd⟩
  have hm : Antitone fun i ↦ (q i).toMonoidHom.ker := fun _ _ hij ↦ hij
  let S := EpimorphismFamily.system q hs hm
  have : IsGroupSystem S := EpimorphismFamily.isGroupSystem q hs hm
  let e := S.equivOfSeparating q (EpimorphismFamily.compatible q hs hm) hs hsep
  obtain ⟨_, _, he⟩ := exists_generators_convergentGeneratorRank (G := S.inverseLimit)
  have hu := convergentGeneratorRank_le_of_surjective e.toContinuousMonoidHom e.surjective
  have hl := convergentGeneratorRank_le_of_surjective e.symm.toContinuousMonoidHom e.symm.surjective
  rw [he, hr, Option.some_le_some] at hu hl
  have h := S.isFreeOfRank_of_cofinal_free_stages directed_id
    (EpimorphismFamily.surjective_map q hs hm) hC (fun i ↦ ⟨i, le_rfl, hf i⟩)
    (he.trans (congrArg some (le_antisymm hu hl))) hκ
  exact h.of_equiv e.symm

end ProCGroups.FreeProC.Characterization
