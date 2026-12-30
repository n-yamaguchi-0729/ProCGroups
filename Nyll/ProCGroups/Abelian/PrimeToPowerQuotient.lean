/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Prime-to-p power quotients across a pro-p kernel -/

@[expose] public section

noncomputable section

open ProCGroups.ProC

namespace ProCGroups

/-- The image of the power map on a compact Hausdorff abelian group is closed. -/
theorem isClosed_powMonoidHom_range_of_compact
    (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (N : ℕ) :
    IsClosed ((powMonoidHom (α := G) N).range : Set G) := by
  change IsClosed (Set.range (fun x : G => x ^ N))
  have h : Continuous (fun x : G => x ^ N) := continuous_id.pow N
  exact (isCompact_range h).isClosed

namespace ProC

/-- Powers of order prime to p are surjective on a profinite abelian pro-p group. -/
theorem HasOpenNormalBasisInClass.pow_surjective_of_prime_not_dvd
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {p N : ℕ} [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) (hN : ¬ p ∣ N) :
    Function.Surjective (fun x : G => x ^ N) := by
  intro x
  let P := (powMonoidHom (α := G) N).range
  have hclosed : IsClosed (P : Set G) := isClosed_powMonoidHom_range_of_compact G N
  have hx : x ∈ P := by
    apply (mem_closed_iff_forall_openNormal_quotient hclosed).mpr
    intro U
    let π := QuotientGroup.mk' (U : Subgroup G)
    have hp : IsPGroup p (G ⧸ (U : Subgroup G)) :=
      (hG.quotient_mem (FiniteGroupClass.pGroup_formation p) U).2
    obtain ⟨z, hz⟩ := (hp.powEquiv' hN).surjective (π x)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) z
    refine ⟨y ^ N, ⟨y, rfl⟩, ?_⟩
    change π (y ^ N) = π x
    rw [map_pow]
    exact hz
  exact hx

end ProC

/-- A surjective map with pro-p kernel induces the original map as a continuous
equivalence of the quotients by Nth powers when p does not divide N. -/
def quotientPowersContinuousMulEquiv
    {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] [TotallyDisconnectedSpace A]
    (f : A →ₜ* B) (hf : Function.Surjective f) {p N : ℕ} [Fact p.Prime]
    (hker : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.toMonoidHom.ker)
    (hN : ¬ p ∣ N) :
    (A ⧸ (powMonoidHom (α := A) N).range) ≃ₜ*
      (B ⧸ (powMonoidHom (α := B) N).range) := by
  let P := (powMonoidHom (α := A) N).range
  let Q := (powMonoidHom (α := B) N).range
  have hQclosed : IsClosed (Q : Set B) := isClosed_powMonoidHom_range_of_compact B N
  let : T2Space (B ⧸ Q) := QuotientGroup.instT2Space (H := Q)
  let : CompactSpace f.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker f).isClosedEmbedding_subtypeVal.compactSpace
  have hkerP : f.toMonoidHom.ker ≤ P := by
    intro a ha
    obtain ⟨x, hx⟩ := hker.pow_surjective_of_prime_not_dvd hN ⟨a, ha⟩
    exact ⟨x.val, congrArg Subtype.val hx⟩
  have hPQ : P.map f.toMonoidHom = Q := by
    ext b
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨f a, (map_pow f a N).symm⟩
    · rintro ⟨b₀, rfl⟩
      obtain ⟨a, rfl⟩ := hf b₀
      exact ⟨a ^ N, ⟨a, rfl⟩, map_pow f a N⟩
  exact QuotientGroup.mapContinuousMulEquivOfSurjective f hf hPQ hkerP

/-- The induced equivalence evaluates by applying the original map to a representative. -/
@[simp]
theorem quotientPowersContinuousMulEquiv_apply_mk
    {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] [TotallyDisconnectedSpace A]
    (f : A →ₜ* B) (hf : Function.Surjective f) {p N : ℕ} [Fact p.Prime]
    (hker : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.toMonoidHom.ker)
    (hN : ¬ p ∣ N) (a : A) :
    quotientPowersContinuousMulEquiv f hf hker hN
        (QuotientGroup.mk' (powMonoidHom (α := A) N).range a) =
      QuotientGroup.mk' (powMonoidHom (α := B) N).range (f a) :=
  rfl

end ProCGroups
