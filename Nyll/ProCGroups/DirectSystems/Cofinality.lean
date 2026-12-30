/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.Representatives

/-!
# Cofinal changes of index for abelian direct limits

The comparison map exists for any monotone change of index. Cofinality
ensures the existence of representatives in the restricted system and
detection of zero there.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open AddCommGroup.DirectLimit

variable {I J : Type*} [Preorder I] [Preorder J]
  {A : I → Type*} [∀ i, AddCommGroup (A i)] (f : ∀ i j, i ≤ j → A i →+ A j)
  (u : J →o I)

/-- Transition maps after a monotone change of index. -/
def reindex (i j : J) (h : i ≤ j) : A (u i) →+ A (u j) := f (u i) (u j) (u.monotone h)

instance [DirectedSystem A (f · · ·)] :
    DirectedSystem (fun j ↦ A (u j)) (reindex f u · · ·) where
  map_self _ x := DirectedSystem.map_self' f x
  map_map _ _ _ hij hjk x := DirectedSystem.map_map' f (u.monotone hij) (u.monotone hjk) x

variable [DecidableEq I] [DecidableEq J]

/-- The canonical map from the direct limit of the reindexed system. -/
def reindexMap :
    AddCommGroup.DirectLimit (fun j ↦ A (u j)) (reindex f u) →+ AddCommGroup.DirectLimit A f :=
  lift _ _ _ (fun j ↦ of A f (u j)) fun _ _ h x ↦ of_f (u.monotone h) x

theorem reindexMap_of (j : J) (x : A (u j)) :
    reindexMap f u (of _ (reindex f u) j x) = of A f (u j) x :=
  lift_of (f := reindex f u) _ (fun k ↦ of A f (u k)) (fun _ _ h y ↦ of_f (u.monotone h) y) j x

variable [Nonempty I] [IsDirectedOrder I] [DirectedSystem A (f · · ·)]

/-- Restriction to any monotone cofinal family with directed domain
induces an isomorphism on direct limits. -/
theorem bijective_reindexMap [IsDirectedOrder J] (hu : ∀ i, ∃ j, i ≤ u j) :
    Function.Bijective (reindexMap f u) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have : Nonempty J := (hu i₀).nonempty
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨j, x, rfl⟩ := exists_representative (reindex f u) a
    rw [reindexMap_of] at ha
    obtain ⟨i, hji, hi⟩ := (of_eq_zero_iff f _ _).mp ha
    obtain ⟨k, hik⟩ := hu i
    obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
    apply (of_eq_zero_iff (reindex f u) _ _).mpr
    refine ⟨l, hjl, ?_⟩
    exact (DirectedSystem.map_map' f hji (hik.trans (u.monotone hkl)) x).symm.trans
      ((congrArg (f i (u l) _) hi).trans (map_zero _))
  · intro a
    obtain ⟨i, x, rfl⟩ := exists_representative f a
    obtain ⟨j, h⟩ := hu i
    exact ⟨of _ (reindex f u) j (f i (u j) h x), (reindexMap_of f u j _).trans (of_f h x)⟩

/-- **Ribes–Zalesskii, Exercise 1.2.2.** Passing to a cofinal subset
of a directed set does not change the direct limit. -/
def cofinalEquiv {s : Set I} (hs : IsCofinal s) :
    AddCommGroup.DirectLimit _ (reindex f (OrderHom.Subtype.val (· ∈ s))) ≃+
      AddCommGroup.DirectLimit A f := by
  have : IsDirectedOrder s := by
    constructor
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i.val j.val
    obtain ⟨l, hl, hkl⟩ := hs k
    exact ⟨⟨l, hl⟩, hik.trans hkl, hjk.trans hkl⟩
  refine AddEquiv.ofBijective _ (bijective_reindexMap f (OrderHom.Subtype.val (· ∈ s)) ?_)
  intro i
  obtain ⟨j, hj, hij⟩ := hs i
  exact ⟨⟨j, hj⟩, hij⟩

/-- The cofinal comparison commutes with canonical homomorphisms. -/
theorem cofinalEquiv_of {s : Set I} (hs : IsCofinal s) (i : s) (x : A i) :
    cofinalEquiv f hs (of _ (reindex f (OrderHom.Subtype.val (· ∈ s))) i x) = of A f i x :=
  reindexMap_of f (OrderHom.Subtype.val (· ∈ s)) i x

end ProCGroups.DirectSystems
