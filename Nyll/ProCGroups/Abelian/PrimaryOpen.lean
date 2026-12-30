/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.PrimaryCharacters
public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.GroupTheory.Index

/-! # Combining primary characters by an open image -/

public section

namespace ProCGroups.Abelian

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {B D : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [T2Space B] [CompactSpace B] [AddCommGroup D] [TopologicalSpace D]
    [IsTopologicalAddGroup D] [CompactSpace D]
    (ρ : A →+ B) (H : AddSubgroup A)

/-- An open image in the compact target suffices to promote a subgroup
correspondence on a test group to openness of the closure of the image. -/
theorem isOpen_closure_map_of_open_range (σ : C →+ D) (u : C →+ A) (v : D →+ B)
    (hd : DenseRange σ) (hc : Continuous v) (ho : IsOpen (Set.range v))
    (he : ∀ c, ρ (u c) = v (σ c)) (h : Corresponds σ (H.comap u)) :
    IsOpen ((H.map ρ).topologicalClosure : Set B) := by
  obtain ⟨V, hV, _⟩ := h.1
  have hop : IsOpen (V.toAddSubgroup.map v : Set B) := by
    have hi : (V.toAddSubgroup.map v).FiniteIndex := by
      constructor
      rw [AddSubgroup.index_map]
      have := AddSubgroup.quotient_finite_of_isOpen v.range ho
      have := AddSubgroup.quotient_finite_of_isOpen (V.toAddSubgroup ⊔ v.ker)
        (AddSubgroup.isOpen_mono le_sup_left V.isOpen)
      exact mul_ne_zero AddSubgroup.index_ne_zero_of_finite AddSubgroup.index_ne_zero_of_finite
    exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex _
      ((V.isClosed.isCompact.image hc).isClosed)
  refine AddSubgroup.isOpen_mono ?_ hop
  rintro _ ⟨x, hx, rfl⟩
  refine hd.induction_on (p := fun d => d ∈ V → v d ∈ (H.map ρ).topologicalClosure)
    x (isClosed_imp V.isOpen ((AddSubgroup.isClosed_topologicalClosure _).preimage hc)) ?_ hx
  intro c hmem
  change σ c ∈ V.toAddSubgroup at hmem
  have h' : u c ∈ H := (show c ∈ H.comap u by rw [← hV]; exact hmem)
  exact AddSubgroup.le_topologicalClosure _ ⟨u c, h', he c⟩

local notation "T" => AddCircle (1 : ℚ)

omit [T2Space B] in
/-- Primary characters separate arbitrary discrete quotients. If the
closure of the image is open and each such character extends, the
original subgroup is exactly the pullback of that closure. -/
theorem corresponds_of_primary [TopologicalSpace A] [IsTopologicalAddGroup A]
    (hd : DenseRange ρ) (ho : IsOpen (H : Set A))
    (hc : IsOpen ((H.map ρ).topologicalClosure : Set B))
    (he : ∀ (ℓ : ℕ), ℓ.Prime → ∀ χ : A →+ T, IsPrimaryCharacter ℓ χ →
      @Continuous A T _ ⊥ χ → ∃ ψ : B →+ T, @Continuous B T _ ⊥ ψ ∧ ψ.comp ρ = χ) :
    Corresponds ρ H := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have := QuotientAddGroup.discreteTopology ho
  apply corresponds_of_dense ρ H hd
  refine ⟨⟨_, hc⟩, le_antisymm ?_ (fun a ha =>
    AddSubgroup.le_topologicalClosure (H.map ρ) ⟨a, ha, rfl⟩)⟩
  intro a ha
  by_contra hne
  obtain ⟨ℓ, hℓ, χ, hχ, hker, hne'⟩ := exists_primary_character_of_notMem hne
  have hcont : Continuous χ :=
    (show Continuous (QuotientAddGroup.lift H χ hker) from continuous_of_discreteTopology).comp
      QuotientAddGroup.continuous_mk
  obtain ⟨ψ, hψ, hψχ⟩ := he ℓ hℓ χ hχ hcont
  have hl : (H.map ρ).topologicalClosure ≤ ψ.ker := by
    refine AddSubgroup.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage hψ)
    rintro _ ⟨x, hx, rfl⟩
    change ψ.comp ρ x = 0
    rw [hψχ]
    exact hker hx
  exact hne' ((DFunLike.congr_fun hψχ a).symm.trans (hl ha))

end ProCGroups.Abelian
