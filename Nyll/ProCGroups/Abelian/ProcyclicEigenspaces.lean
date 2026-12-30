/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ProcyclicEigencharacters
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Equivariant eigenspaces on a procyclic kernel -/

@[expose] public section

universe u v w

open Function Module

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    {K : Type w} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (π : G →* Γ) (hπ : Continuous π)
    (a : G →* Kˣ) (ha : Continuous (fun g ↦ (a g : K)))
    (haπ : ∀ x : π.ker, a x = 1) (t : G) (ht : Dense (Subgroup.zpowers (π t) : Set Γ))
    {V : Type*} [AddCommGroup V] [Module K V]
    (T : Module.End K V) (L : V ≃ₗ[K] additiveCharacterSpace π.ker K)
    (hL : ∀ v x, (L (T v)).val x = (L v).val (MulAut.conjNormal t x))

include hπ ha haπ ht hL in
/-- A comparison carrying an endomorphism to conjugation by the chosen
lift identifies the whole corresponding eigenspace of characters. -/
noncomputable def procyclicEigenspaceEquiv :
    T.eigenspace (a t : K) ≃ₗ[K] normalCharacterSpace π.ker a := by
  have he (v : V) : v ∈ T.eigenspace (a t : K) ↔
      ∀ x, (L v).val (MulAut.conjNormal t x) = (a t : K) * (L v).val x := by
    rw [Module.End.mem_eigenspace_iff, ← L.injective.eq_iff, map_smul]
    constructor
    · intro e x
      rw [← hL, e]
      rfl
    intro h
    exact Subtype.ext (funext fun x ↦ (hL v x).trans (h x))
  let f : T.eigenspace (a t : K) →ₗ[K] normalCharacterSpace π.ker a :=
    { toFun := fun v ↦ ⟨(L v.val).val, mem_normalCharacterSpace_of_lift
        π hπ a ha haπ t ht (L v.val) ((he _).mp v.property)⟩
      map_add' := fun x y ↦ by
        have h := congrArg Subtype.val (map_add L x.val y.val)
        exact Subtype.ext h
      map_smul' := fun c x ↦ by
        have h := congrArg Subtype.val (map_smul L c x.val)
        exact Subtype.ext h }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he' := congrArg Subtype.val h
    exact Subtype.ext (L.injective (Subtype.ext he'))
  intro χ
  let z : additiveCharacterSpace π.ker K :=
    ⟨χ.val, normalCharacterSpace_le _ _ χ.property⟩
  obtain ⟨v, hv⟩ := L.surjective z
  have hm : v ∈ T.eigenspace (a t : K) := by
    rw [he, hv]
    exact normalCharacterSpace.conj χ t
  have hv' := congrArg Subtype.val hv
  exact ⟨⟨v, hm⟩, Subtype.ext hv'⟩

end ProCGroups.Abelian
