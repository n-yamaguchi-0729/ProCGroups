/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne

/-! # Detecting finite subgroups by a uniform bound on all finite images -/

public section

open ProCGroups.ProC.OpenNormalSubgroup

namespace ProCGroups.Abelian

/-- In a profinite group a uniform order bound for the images of a
subgroup in all finite quotients forces the subgroup to be finite.
The subgroup need not be closed. -/
theorem finite_of_card_map_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (N : ℕ)
    (h : ∀ V : OpenNormalSubgroup G, Nat.card (H.map (quotientProj V).toMonoidHom) ≤ N) :
    Finite H := by
  classical
  by_contra hinf
  let : Infinite H := ⟨hinf⟩
  let e := (Fin.valEmbedding (n := N + 1)).trans (Infinite.natEmbedding H)
  let S := Set.range (fun i : {x : Fin (N + 1) × Fin (N + 1) // x.1 ≠ x.2} ↦
    (e i.val.1).val / (e i.val.2).val)
  have hs : (1 : G) ∈ Sᶜ := by
    rintro ⟨i, hi⟩
    exact i.property (e.injective (Subtype.ext (div_eq_one.mp hi)))
  obtain ⟨V, hV⟩ := ProC.exists_openNormalSubgroup_sub_open_nhds_of_one
    (Set.finite_range _).isClosed.isOpen_compl hs
  let f : Fin (N + 1) → H.map (quotientProj V).toMonoidHom :=
    fun i ↦ ⟨quotientProj V (e i).val, _, (e i).property, rfl⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    have hx : (e i).val / (e j).val ∈ V.toSubgroup :=
      quotientProj_eq_quotientProj_iff.mp (congrArg Subtype.val he)
    exact hV hx ⟨⟨(i, j), hne⟩, rfl⟩
  have hle := (Nat.card_le_card_of_injective f hf).trans (h V)
  rw [Nat.card_fin] at hle
  exact Nat.not_succ_le_self N hle

/-- A finite family of finite subgroups of a commutative group
generates a finite subgroup. -/
theorem finite_iSup_of_finite {G ι : Type*} [CommGroup G]
    [Finite ι] (H : ι → Subgroup G) (h : ∀ i, Finite (H i)) :
    Finite ↥(⨆ i, H i) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : Finite ↥(s.sup H) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      infer_instance
    | @insert i s hi ih =>
      rw [Finset.sup_insert]
      have := h i
      let f : H i × ↥(s.sup H) → ↥(H i ⊔ s.sup H) :=
        fun x ↦ ⟨x.1.val * x.2.val, Subgroup.mul_mem_sup x.1.property x.2.property⟩
      apply Finite.of_surjective f
      intro x
      obtain ⟨a, b, he⟩ := Subgroup.mem_sup'.mp x.property
      exact ⟨(a, b), Subtype.ext he⟩
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos] using aux Finset.univ

end ProCGroups.Abelian
