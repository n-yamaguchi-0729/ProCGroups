/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.Rank
public import Nyll.ProCGroups.FiniteGeneration.StableRank

/-!
# Free pro-C groups mapping onto a given pro-C group

The finite and infinite generator bounds each give a necessary and
sufficient condition for the existence of a surjection.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open FiniteGroupClass FiniteGeneration Generation LocalWeight ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {X : Type u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass C G)

/-- A continuous covering homomorphism from the free pro-\(C\) group
on the index set of a converging generating family. -/
def freeCover (φ : ConvergingGeneratingMap X G) : freeOnSet hC X →ₜ* G :=
  (freeOnSet_isFree hC X).liftConvergingGeneratingMap hG φ

/-- Each generator is mapped to the corresponding member of the family. -/
@[simp]
theorem freeCover_apply (φ : ConvergingGeneratingMap X G) (x : X) :
    freeCover hC hG φ (setGenerator hC X x) = φ x :=
  (freeOnSet_isFree hC X).liftConvergingGeneratingMap_apply _ _ x

/-- The homomorphism determined by a generating family is surjective. -/
theorem freeCover_surjective (φ : ConvergingGeneratingMap X G) :
    Function.Surjective (freeCover hC hG φ) := by
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range _ φ.generates
  rintro _ ⟨x, rfl⟩
  exact ⟨setGenerator hC X x, freeCover_apply _ _ _ x⟩

include hG

/-- A surjection from a free group on `X` exists exactly when there is
a convergent generating subset of cardinality at most that of `X`. -/
theorem exists_surjective_iff_generators (X : Type u) :
    (∃ π : freeOnSet hC X →ₜ* G, Function.Surjective π) ↔
      ∃ Y : Set G, GeneratesAndConvergesToOneAlongOpenSubgroups Y ∧
        Cardinal.mk Y ≤ Cardinal.mk X := by
  constructor
  · rintro ⟨π, hπ⟩
    have h := freeOnSet_isFree hC X
    refine ⟨Set.range (π ∘ setGenerator hC X), ⟨?_, ?_⟩, Cardinal.mk_range_le⟩
    · rw [Set.range_comp]
      exact topologicallyGenerates_image_of_continuousMonoidHom_surjective π hπ h.generates_range
    · exact (h.convergesToOneAlongOpenSubgroups.comp π).range
  · rintro ⟨Y, ⟨hg, hc⟩, hle⟩
    obtain ⟨e⟩ := (Cardinal.le_def Y X).mp hle
    let φ : ConvergingGeneratingMap Y G :=
      ⟨Subtype.val, FamilyConvergesToOneAlongOpenSubgroups.of_set_of_injective
        (by rwa [Subtype.range_coe]) Subtype.val_injective, by rwa [Subtype.range_coe]⟩
    exact ⟨_, freeCover_surjective hC hG (φ.extendOne e)⟩

/-- **Ribes–Zalesskii, Theorem 3.3.16.** Every pro-\(C\) group is a
continuous quotient of a free group on a set converging to one. -/
theorem exists_free_cover :
    ∃ Y : Set G, ∃ π : freeOnSet hC Y →ₜ* G, Function.Surjective π := by
  obtain ⟨Y, hy⟩ := exists_generatorsConvergingToOne (G := G)
  exact ⟨Y, (exists_surjective_iff_generators hC hG Y).mpr ⟨Y, hy, le_rfl⟩⟩

/-- For finitely generated groups the exact threshold for the size of
the free basis is the least cardinality of a topological generating set. -/
theorem exists_free_cover_iff_of_fg (hfg : TopologicallyFinitelyGenerated G) (X : Type u) :
    (∃ π : freeOnSet hC X →ₜ* G, Function.Surjective π) ↔
      topologicalRank G ≤ Cardinal.mk X := by
  rw [exists_surjective_iff_generators hC hG X]
  constructor
  · rintro ⟨Y, hy, hle⟩
    exact (topologicalRank_le_mk_of_topologicallyGenerates hy.1).trans hle
  · intro hle
    obtain ⟨Y, hy, he⟩ := exists_topologicallyGenerates_card_eq_topologicalRank (G := G)
    have hf : Finite Y := Cardinal.mk_lt_aleph0_iff.mp (lt_of_eq_of_lt he
      (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hfg))
    exact ⟨Y, ⟨hy, .of_finite (Set.finite_coe_iff.mp hf)⟩, he.le.trans hle⟩

/-- For a group which is not finitely generated, the exact threshold
for the size of the free basis is the local weight. -/
theorem exists_free_cover_iff_of_not_fg (hfg : ¬ TopologicallyFinitelyGenerated G) (X : Type u) :
    (∃ π : freeOnSet hC X →ₜ* G, Function.Surjective π) ↔
      localWeight G ≤ Cardinal.mk X := by
  have he (Y : Set G) (hy : GeneratesAndConvergesToOneAlongOpenSubgroups Y) :
      Cardinal.mk Y = localWeight G := by
    apply cardinalEqLocalWeight_of_generatesAndConvergesToOneAlongOpenSubgroups_infinite G Y hy
    intro hf
    exact hfg ⟨hf.toFinset, hf.coe_toFinset.symm ▸ hy.1⟩
  rw [exists_surjective_iff_generators hC hG X]
  constructor
  · rintro ⟨Y, hy, hle⟩
    exact (he Y hy).ge.trans hle
  · intro hle
    obtain ⟨Y, hy⟩ := exists_generatorsConvergingToOne (G := G)
    exact ⟨Y, hy, (he Y hy).le.trans hle⟩

end ProCGroups.FreeProC
