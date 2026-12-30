/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ComponentTopology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Algebra.DirectSum.Basic

/-! # Subgroup neighbourhoods in countable sums and their quotients

A decreasing sequence with twice the next neighbourhood in the previous
one controls finite sums of arbitrary length. This avoids any separation
or local compactness assumption on the target.
-/

public section

open Topology Set Filter
open scoped Pointwise

namespace ProCGroups.Abelian

variable {ι A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A countable family of sufficiently small neighbourhoods controls all
finite partial sums simultaneously, including the empty sum. -/
theorem exists_nhds_sum_subset (ι : Type*) [Countable ι] {U : Set A} (hU : U ∈ 𝓝 0) :
    ∃ V : ι → Set A, (∀ i, V i ∈ 𝓝 0) ∧ ∀ x : ι → A,
      (∀ i, x i ∈ V i) → ∀ s : Finset ι, ∑ i ∈ s, x i ∈ U := by
  classical
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat ι
  let N := {W : Set A // W ∈ 𝓝 0}
  have step (W : N) : ∃ T : N, T.val + T.val ⊆ W.val := by
    obtain ⟨V, ho, hz, hv⟩ := exists_open_nhds_zero_add_subset W.property
    exact ⟨⟨V, ho.mem_nhds hz⟩, hv⟩
  let W : ℕ → N := Nat.rec ⟨U, hU⟩ fun _ V ↦ (step V).choose
  have hW (m : ℕ) : (W (m + 1)).val + (W (m + 1)).val ⊆ (W m).val :=
    (step (W m)).choose_spec
  have hmono : Antitone (fun m ↦ (W m).val) := by
    apply antitone_nat_of_succ_le
    intro m x hx
    simpa only [add_zero] using hW m (add_mem_add hx (mem_of_mem_nhds (W (m + 1)).property))
  refine ⟨fun i ↦ (W (c i + 1)).val, fun i ↦ (W (c i + 1)).property, ?_⟩
  intro x hx s
  suffices ∀ n, (∀ i ∈ s, n ≤ c i) → ∑ i ∈ s, x i ∈ (W n).val from
    this 0 fun _ _ ↦ Nat.zero_le _
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro n hn
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty]
      exact mem_of_mem_nhds (W n).property
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s c hs
    rw [← Finset.sum_erase_add _ x hj]
    apply hmono (hn j hj)
    apply hW (c j)
    refine add_mem_add (ih _ (Finset.erase_ssubset hj) (c j + 1) ?_) (hx j)
    intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hmin i hi) (fun e ↦ hne (hc e.symm))

/-- Choose a neighbourhood for each summand so that any corresponding
family of subgroups generates a subgroup inside the given neighbourhood. -/
theorem exists_nhds_iSup_subset (ι : Type*) [Countable ι] {U : Set A} (hU : U ∈ 𝓝 0) :
    ∃ V : ι → Set A, (∀ i, V i ∈ 𝓝 0) ∧ ∀ H : ι → AddSubgroup A,
      (∀ i, (H i : Set A) ⊆ V i) → (↑(⨆ i, H i) : Set A) ⊆ U := by
  classical
  obtain ⟨V, hv, hsum⟩ := exists_nhds_sum_subset ι hU
  refine ⟨V, hv, fun H hH x hx ↦ ?_⟩
  let f := DirectSum.toAddMonoid (fun i ↦ (H i).subtype)
  have hle : (⨆ i, H i) ≤ f.range := by
    refine iSup_le fun i y hy ↦ ⟨DirectSum.of (fun j ↦ H j) i ⟨y, hy⟩, ?_⟩
    exact DirectSum.toAddMonoid_of _ _ _
  obtain ⟨a, rfl⟩ := hle hx
  have he := congrArg f (DirectSum.sum_support_of a)
  rw [← he, map_sum]
  exact hsum (fun i ↦ f (DirectSum.of (fun j ↦ H j) i (a i))) (fun i ↦ by
    rw [show f _ = (a i).val from DirectSum.toAddMonoid_of _ _ _]
    exact hH i (a i).property) _

variable {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalAddGroup (G i)] [∀ i, LocallyCompactSpace (G i)]
  [Countable ι] (f : ∀ i, G i →+ A) (hf : ∀ i, Continuous (f i))
  (hopen : ∀ H : AddSubgroup A, (∀ i, IsOpen (f i ⁻¹' (H : Set A))) → IsOpen (H : Set A))

include hf hopen

/-- A countable family of maps annihilating the identity components
gives a basis of open subgroups in the final group topology. Only the
finality test for subgroups is needed. -/
theorem nonarchimedean_of_countable_family
    (hd : ∀ i, AddSubgroup.connectedComponentOfZero (G i) ≤ (f i).ker) :
    NonarchimedeanAddGroup A := by
  constructor
  intro U hU
  obtain ⟨V, hv, hsum⟩ := exists_nhds_iSup_subset ι hU
  have h (i : ι) : ∃ H : OpenAddSubgroup (G i), (H : Set (G i)) ⊆ f i ⁻¹' V i := by
    let D := AddSubgroup.connectedComponentOfZero (G i)
    let g := QuotientAddGroup.lift D (f i) (hd i)
    have hg : Continuous g := (QuotientAddGroup.isQuotientMap_mk D).continuous_iff.mpr (hf i)
    have := nonarchimedean_componentQuotient (G i)
    obtain ⟨L, hl⟩ := NonarchimedeanAddGroup.is_nonarchimedean (g ⁻¹' V i)
      (hg.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hv i))
    exact ⟨⟨L.toAddSubgroup.comap (QuotientAddGroup.mk' D),
      L.isOpen.preimage QuotientAddGroup.continuous_mk⟩, fun x hx ↦ hl (a := (x : G i ⧸ D)) hx⟩
  choose H hH using h
  let K (i : ι) := (H i).toAddSubgroup.map (f i)
  have ho : IsOpen (↑(⨆ i, K i) : Set A) := by
    apply hopen
    intro i
    exact AddSubgroup.isOpen_mono (AddSubgroup.map_le_iff_le_comap.mp (le_iSup K i))
      (H i).isOpen
  refine ⟨⟨_, ho⟩, hsum K ?_⟩
  rintro i _ ⟨x, hx, rfl⟩
  exact hH i hx

/-- Quotienting by any subgroup that contains the images of the individual
identity components gives a group with a basis of open subgroups. -/
theorem nonarchimedean_quotient_of_countable_family (D : AddSubgroup A)
    (hd : ∀ i, (AddSubgroup.connectedComponentOfZero (G i)).map (f i) ≤ D) :
    NonarchimedeanAddGroup (A ⧸ D) := by
  let q := QuotientAddGroup.mk' D
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk D
  apply nonarchimedean_of_countable_family (fun i ↦ q.comp (f i))
    (fun i ↦ hq.continuous.comp (hf i))
  · exact fun H h ↦ hq.isOpen_preimage.mp (hopen (H.comap q) h)
  · exact fun i x hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hd i ⟨x, hx, rfl⟩)

omit hf hopen in
/-- A subgroup topology on a Hausdorff quotient detects nonmembers of
the kernel by open subgroups of the source. -/
theorem iInf_openAddSubgroup_le (D : AddSubgroup A) (hd : IsClosed (D : Set A))
    [NonarchimedeanAddGroup (A ⧸ D)] :
    (⨅ H : OpenAddSubgroup A, H.toAddSubgroup) ≤ D := by
  let q := QuotientAddGroup.mk' D
  intro x hx
  by_contra hn
  have he : q x ≠ 0 := fun h ↦ hn ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨V, hv⟩ := NonarchimedeanAddGroup.is_nonarchimedean ({q x}ᶜ : Set (A ⧸ D))
    (isClosed_singleton.isOpen_compl.mem_nhds he.symm)
  let H : OpenAddSubgroup A :=
    ⟨V.toAddSubgroup.comap q, V.isOpen.preimage QuotientAddGroup.continuous_mk⟩
  exact hv (a := q x) (AddSubgroup.mem_iInf.mp hx H) rfl

/-- Kerz–Schmidt 6.6 and 7.2. The identity component is both the closure
of the sum of the component images and the intersection of the open
subgroups. The target may be a non-Hausdorff quotient. -/
theorem component_of_countable_family :
    NonarchimedeanAddGroup (A ⧸ AddSubgroup.connectedComponentOfZero A) ∧
    AddSubgroup.connectedComponentOfZero A =
      (⨆ i, (AddSubgroup.connectedComponentOfZero (G i)).map (f i)).topologicalClosure ∧
    AddSubgroup.connectedComponentOfZero A = ⨅ H : OpenAddSubgroup A, H.toAddSubgroup := by
  let D := AddSubgroup.connectedComponentOfZero A
  let S := ⨆ i, (AddSubgroup.connectedComponentOfZero (G i)).map (f i)
  have hs : S ≤ D := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := (hf i).mapsTo_connectedComponent 0 hx
    rw [map_zero] at h
    exact h
  have h₁ : S.topologicalClosure ≤ D := S.topologicalClosure_minimal hs
    isClosed_connectedComponent
  have h₂ : D ≤ ⨅ H : OpenAddSubgroup A, H.toAddSubgroup := by
    refine le_iInf fun H ↦ ?_
    have hc : IsClopen (H : Set A) := ⟨H.isClosed, H.isOpen⟩
    exact hc.connectedComponent_subset H.zero_mem
  have := nonarchimedean_quotient_of_countable_family f hf hopen S.topologicalClosure
    (iSup_le_iff.mp S.le_topologicalClosure)
  have h₃ := iInf_openAddSubgroup_le S.topologicalClosure S.isClosed_topologicalClosure
  exact ⟨nonarchimedean_quotient_of_countable_family f hf hopen D (iSup_le_iff.mp hs),
    le_antisymm (h₂.trans h₃) h₁, le_antisymm h₂ (h₃.trans h₁)⟩

end ProCGroups.Abelian
