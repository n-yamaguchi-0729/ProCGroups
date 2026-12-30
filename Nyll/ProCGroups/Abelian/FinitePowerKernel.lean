/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.BoundedExponentKernel
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne
public import Mathlib.GroupTheory.Index

/-! # Finiteness of torsion from finite character groups -/

public section

universe u v

open ProCGroups.ProC.OpenNormalSubgroup

namespace ProCGroups.Abelian

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]

/-- In a finite abelian group the kernel and cokernel of taking
the nth power have the same cardinality. -/
theorem card_pow_ker_eq_card_quotient (A : Type*) [CommGroup A] [Finite A] (n : ℕ) :
    Nat.card (powMonoidHom (α := A) n).ker =
      Nat.card (A ⧸ (powMonoidHom (α := A) n).range) := by
  let f : A →* A := powMonoidHom n
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  exact (Subgroup.card_ker_mul_card_range f).trans
    (Subgroup.card_eq_card_quotient_mul_card_subgroup f.range)

/-- A single open subgroup invisible to all finite abelian quotients
of exponent dividing n bounds the n-torsion in every finite quotient. -/
theorem card_pow_ker_le_of_common_kernel (n : ℕ) (U : OpenNormalSubgroup G)
    (hU : ∀ (A : Type u) [CommGroup A] [Finite A]
      [TopologicalSpace A] [DiscreteTopology A], (∀ a : A, a ^ n = 1) →
      ∀ χ : G →ₜ* A, U.toSubgroup ≤ χ.toMonoidHom.ker) (V : OpenNormalSubgroup G) :
    Nat.card (powMonoidHom (α := G ⧸ V.toSubgroup) n).ker ≤ Nat.card (G ⧸ U.toSubgroup) := by
  rw [card_pow_ker_eq_card_quotient]
  let Q := G ⧸ V.toSubgroup
  let H := (powMonoidHom (α := Q) n).range
  let B := Q ⧸ H
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  let q : Q →ₜ* B := ⟨QuotientGroup.mk' H, continuous_of_discreteTopology⟩
  let π := quotientProj V
  have hB (b : B) : b ^ n = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H b
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  let f := QuotientGroup.lift U.toSubgroup (q.comp π).toMonoidHom (hU B hB (q.comp π))
  apply Nat.card_le_card_of_surjective f
  intro b
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H b
  obtain ⟨x, rfl⟩ := quotientProj_surjective V a
  exact ⟨QuotientGroup.mk' U.toSubgroup x, rfl⟩

/-- Finitely many characters of order dividing n imply that the
n-torsion of the compact totally disconnected abelian group is finite. -/
theorem finite_pow_ker_of_finite_characters (G : Type u)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (n : ℕ) [NeZero n] (K : Type v) [Field K]
    [HasEnoughRootsOfUnity K n] [TopologicalSpace (rootsOfUnity n K)]
    [DiscreteTopology (rootsOfUnity n K)] [Finite (G →ₜ* rootsOfUnity n K)] :
    Finite (powMonoidHom (α := G) n).ker := by
  classical
  obtain ⟨U, hU⟩ :=
    exists_openNormal_le_ker_of_finite_rootsOfUnity_characters.{u, u, v} G n K
  let N := Nat.card (G ⧸ U.toSubgroup)
  let P : G →* G := powMonoidHom n
  by_contra h
  let : Infinite P.ker := ⟨h⟩
  let e := (Fin.valEmbedding (n := N + 1)).trans (Infinite.natEmbedding P.ker)
  let S := Set.range (fun i : {x : Fin (N + 1) × Fin (N + 1) // x.1 ≠ x.2} ↦
    (e i.val.1).val / (e i.val.2).val)
  have hs : (1 : G) ∈ Sᶜ := by
    rintro ⟨i, hi⟩
    exact i.property (e.injective (Subtype.ext (div_eq_one.mp hi)))
  obtain ⟨V, hV⟩ := ProC.exists_openNormalSubgroup_sub_open_nhds_of_one
    (Set.finite_range _).isClosed.isOpen_compl hs
  let f : Fin (N + 1) → (powMonoidHom (α := G ⧸ V.toSubgroup) n).ker :=
    fun i ↦ ⟨quotientProj V (e i).val, by
      change quotientProj V (e i).val ^ n = 1
      rw [← map_pow, show (e i).val ^ n = 1 from (e i).property, map_one]⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    have hx : (e i).val / (e j).val ∈ V.toSubgroup :=
      quotientProj_eq_quotientProj_iff.mp (congrArg Subtype.val he)
    exact hV hx ⟨⟨(i, j), hne⟩, rfl⟩
  have hle := (Nat.card_le_card_of_injective f hf).trans
    (card_pow_ker_le_of_common_kernel n U hU V)
  rw [Nat.card_fin] at hle
  exact Nat.not_succ_le_self N hle

end ProCGroups.Abelian
