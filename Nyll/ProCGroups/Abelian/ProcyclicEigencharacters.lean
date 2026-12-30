/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ContinuousAdditiveCharacters
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Testing scalar conjugation on a lift of a topological generator -/

public section

universe u v

open Function

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

private theorem continuous_conj_arg (D : Subgroup G) [D.Normal] (x : D) :
    Continuous (fun g : G ↦ MulAut.conjNormal g x) :=
  ((continuous_id.mul (continuous_const (y := x.val))).mul continuous_id.inv).subtype_mk _

/-- A nonzero eigencharacter already forces continuity of its scalar. -/
theorem continuous_of_nontrivial_normalCharacterSpace
    {D : Subgroup G} [D.Normal] {a : G →* Kˣ}
    (h : Nontrivial (normalCharacterSpace D a)) :
    Continuous (fun g ↦ (a g : K)) := by
  obtain ⟨f, hf⟩ := exists_ne (0 : normalCharacterSpace D a)
  obtain ⟨x, hx⟩ : ∃ x : D, f.val x ≠ 0 :=
    not_forall.mp fun he ↦ hf (Subtype.ext (funext he))
  have hc := ((normalCharacterSpace.continuous f).comp (continuous_conj_arg D x)).mul
    (continuous_const (y := (f.val x)⁻¹))
  apply hc.congr
  intro g
  change f.val (MulAut.conjNormal g x) * (f.val x)⁻¹ = _
  rw [normalCharacterSpace.conj, mul_assoc, mul_inv_cancel₀ hx, mul_one]

omit [IsTopologicalGroup G] in
/-- Every occurring weight kills the subgroup carrying its eigencharacter. -/
theorem normalCharacterSpace_le_weight_ker
    {D : Subgroup G} [D.Normal] {a : G →* Kˣ}
    (h : Nontrivial (normalCharacterSpace D a)) (x : D) : a x = 1 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : normalCharacterSpace D a)
  obtain ⟨y, hy⟩ : ∃ y : D, f.val y ≠ 0 :=
    not_forall.mp fun he ↦ hf (Subtype.ext (funext he))
  let F : additiveCharacterSpace D K := ⟨f.val, normalCharacterSpace_le _ _ f.property⟩
  apply Units.ext
  apply mul_right_cancel₀ hy
  rw [Units.val_one, one_mul, ← normalCharacterSpace.conj]
  exact additiveCharacterSpace.conj F x y

variable [T2Space K] [CompactSpace G]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : G →* Γ) (hπ : Continuous π)
    (a : G →* Kˣ) (ha : Continuous (fun g ↦ (a g : K)))
    (haπ : ∀ x : π.ker, a x = 1) (t : G) (ht : Dense (Subgroup.zpowers (π t) : Set Γ))

include hπ ha haπ ht

/-- On a compact group with a procyclic quotient the eigencharacter
equation on the kernel can be tested on a single arithmetic lift. -/
theorem mem_normalCharacterSpace_of_lift (f : additiveCharacterSpace π.ker K)
    (hf : ∀ x : π.ker, f.val (MulAut.conjNormal t x) = (a t : K) * f.val x) :
    f.val ∈ normalCharacterSpace π.ker a := by
  let P (g : G) (x : π.ker) := f.val (MulAut.conjNormal g x) = (a g : K) * f.val x
  let S : Subgroup G :=
    { carrier := {g | ∀ x, P g x}
      one_mem' := by
        intro x
        unfold P
        rw [map_one, MulAut.one_apply, map_one, Units.val_one, one_mul]
      mul_mem' := by
        intro g h hg hh x
        change ∀ x, P g x at hg
        change ∀ x, P h x at hh
        unfold P at hg hh ⊢
        rw [map_mul, map_mul, MulAut.mul_apply, hg, hh, Units.val_mul, mul_assoc]
      inv_mem' := by
        intro g hg x
        change ∀ x, P g x at hg
        have he := hg (MulAut.conjNormal g⁻¹ x)
        unfold P at he ⊢
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at he
        change f.val x = _ at he
        rw [map_inv a, he, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul] }
  have hS : IsClosed (S : Set G) := by
    change IsClosed {g | ∀ x, P g x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((additiveCharacterSpace.continuous f).comp (continuous_conj_arg π.ker x))
      (ha.mul continuous_const)
  have hm : ∀ y : Γ, y ∈ π '' (S : Set G) := by
    intro y
    refine closure_minimal ?_ ((hS.isCompact.image hπ).isClosed) (ht y)
    intro z hz
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨t ^ n, S.zpow_mem hf n, map_zpow π t n⟩
  refine ⟨f.property.1, f.property.2, ?_⟩
  intro g
  obtain ⟨z, hz, he⟩ := hm (π g)
  let u : π.ker := ⟨g * z⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  have hu : u.val ∈ S := by
    intro x
    unfold P
    rw [haπ u, Units.val_one, one_mul]
    exact additiveCharacterSpace.conj f u x
  have hgz : u.val * z = g := inv_mul_cancel_right g z
  have hmem : g ∈ S := hgz ▸ S.mul_mem hu hz
  exact hmem

end ProCGroups.Abelian
