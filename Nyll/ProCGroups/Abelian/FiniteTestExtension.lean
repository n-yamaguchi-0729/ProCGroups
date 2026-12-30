/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CorrespondenceExtension
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Descent of discrete characters along finite tests -/

public section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [CompactSpace B]

/-- Inclusion of the pullback of one open subgroup suffices for the full
correspondence of a subgroup of the source of a dense homomorphism. -/
theorem corresponds_of_comap_le (ρ : A →+ B) (H : AddSubgroup A) (hd : DenseRange ρ)
    (U : OpenAddSubgroup B) (h : U.toAddSubgroup.comap ρ ≤ H) : Corresponds ρ H := by
  apply corresponds_of_dense ρ H hd
  let V := U.toAddSubgroup ⊔ H.map ρ
  refine ⟨⟨V, AddSubgroup.isOpen_mono le_sup_left U.isOpen⟩, le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨b, hb, _, ⟨c, hc, rfl⟩, he⟩ := AddSubgroup.mem_sup.mp (show ρ a ∈ V from ha)
    have h' : a - c ∈ U.toAddSubgroup.comap ρ := by
      change ρ (a - c) ∈ U.toAddSubgroup
      rwa [map_sub, ← he, add_sub_cancel_right]
    simpa only [sub_add_cancel] using H.add_mem (h h') hc
  · intro a ha
    exact (show H.map ρ ≤ V from le_sup_right) ⟨a, ha, rfl⟩

variable {G Q T : Type*} [Group G] [Group Q] [CommGroup T]
    [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace T] [T1Space T]

/-- A character killing the kernel of a discrete quotient kills every
element trivial in the abelianization of that quotient. -/
theorem eq_one_of_discrete_abelian_test [IsTopologicalGroup Q]
    (δ : G →* Q) (hs : Function.Surjective δ) (χ : G →* T)
    (h : δ.ker ≤ χ.ker) (a : G) (ha : TopologicalAbelianization.mk _ (δ a) = 1) :
    χ a = 1 := by
  let r := δ.liftOfSurjective hs ⟨χ, h⟩
  have hr : r (δ a) = χ a := δ.liftOfRightInverse_comp_apply _ _ _ a
  let q : Q →ₜ* T := ⟨r, continuous_of_discreteTopology⟩
  rw [← hr]
  exact (congrArg (TopologicalAbelianization.lift q) ha).trans (map_one _)

end ProCGroups.Abelian
