/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.OrderHomomorphisms
public import Nyll.ProCGroups.Profinite.FrattiniIntersections
public import Nyll.ProCGroups.InverseSystems.CofinalityAndDensity

/-!
# Supernatural orders of inverse limits

The index of a downward filtered intersection is the lcm of the indices
of the members. Applying this to the kernels of the projections gives
the order of a surjective inverse limit.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup InverseSystems Supernatural

variable {ι : Type*} [Nonempty ι] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Ribes–Zalesskii, Proposition 2.3.2(e).** The index of a downward
filtered intersection of closed subgroups is the lcm of their indices. -/
theorem supernaturalIndex_iInf {H : ι → Subgroup G} (hc : ∀ i, IsClosed (H i : Set G))
    (hd : Directed (· ≥ ·) H) :
    supernaturalIndex (iInf H) = ⨆ i, supernaturalIndex (H i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ supernaturalIndex_antitone (iInf_le _ i))
  rw [supernaturalIndex_eq_iSup_map]
  refine iSup_le fun U ↦ ?_
  obtain ⟨i, hi⟩ := exists_map_eq_map_iInf hc hd U
  refine le_iSup_of_le i ?_
  rw [supernaturalIndex_eq_iSup_map, ← hi]
  exact le_iSup_of_le U le_rfl

/-- The target orders of a separating family of quotient maps with
downward directed kernels have lcm the order of the source. -/
theorem supernaturalOrder_eq_iSup_of_quotients {Q : ι → Type*}
    [∀ i, Group (Q i)] [∀ i, TopologicalSpace (Q i)] [∀ i, IsTopologicalGroup (Q i)]
    [∀ i, CompactSpace (Q i)] [∀ i, T2Space (Q i)] (f : ∀ i, G →ₜ* Q i)
    (hs : ∀ i, Function.Surjective (f i))
    (hd : Directed (· ≥ ·) (fun i ↦ (f i).toMonoidHom.ker))
    (hsep : ∀ x, (∀ i, f i x = 1) → x = 1) :
    supernaturalOrder G = ⨆ i, supernaturalOrder (Q i) := by
  have he : (⨅ i, (f i).toMonoidHom.ker) = ⊥ :=
    bot_unique fun x hx ↦ hsep x (Subgroup.mem_iInf.mp hx)
  rw [supernaturalOrder, ← he, supernaturalIndex_iInf
    (fun i ↦ ContinuousMonoidHom.isClosed_ker (f i)) hd]
  exact iSup_congr fun i ↦ supernaturalIndex_ker _ (hs i)

/-- **Ribes–Zalesskii, Proposition 2.3.2(f).** The order of a surjective
inverse limit of profinite groups is the lcm of the component orders.
The components need not be finite. -/
theorem supernaturalOrder_inverseLimit [Preorder ι] (S : InverseSystem (I := ι))
    [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
    [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    (hdir : Directed (· ≤ ·) (id : ι → ι))
    (hsurj : ∀ {i j : ι} (hij : i ≤ j), Function.Surjective (S.map hij)) :
    supernaturalOrder S.inverseLimit = ⨆ i, supernaturalOrder (S.X i) := by
  let f (i : ι) : S.inverseLimit →ₜ* S.X i := ⟨projectionHom S i, S.continuous_projection i⟩
  have hle {i j : ι} (hij : i ≤ j) : (f j).toMonoidHom.ker ≤ (f i).toMonoidHom.ker := by
    intro x hx
    change S.projection j x = 1 at hx
    change S.projection i x = 1
    rw [← S.projection_compatible x i j hij, hx, IsGroupSystem.map_one]
  refine supernaturalOrder_eq_iSup_of_quotients f (S.surjective_π hdir hsurj) ?_ ?_
  · intro i j
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, hle hik, hle hjk⟩
  · intro x hx
    exact S.ext fun i ↦ (hx i).trans (map_one (f i)).symm

end ProCGroups
