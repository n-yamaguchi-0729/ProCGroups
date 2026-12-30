/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallIntersections
public import Nyll.ProCGroups.Profinite.HallTransfer

/-!
# Hall subgroups from intersections in a profinite group

Intersecting subgroups whose excluded prime sets are pairwise disjoint
commutes with finite quotient images. Thus an arbitrary choice of one
p-complement for each prime produces compatible σ-Hall subgroups for
all prime sets at once.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {I : Type*}
  {σ : I → Set ℕ} {H : I → Subgroup G}

/-- The image of an intersection of Hall subgroups with pairwise
coprime indices is the intersection of their images. -/
theorem map_iInf_profiniteHall (h : ∀ i, IsProfiniteHall (σ i) (H i))
    (hd : Pairwise fun i j ↦ Disjoint (σ i)ᶜ (σ j)ᶜ) (U : OpenNormalSubgroup G) :
    (⨅ i, H i).map (quotientProj U).toMonoidHom =
      ⨅ i, (H i).map (quotientProj U).toMonoidHom := by
  let M (V : OpenNormalSubgroup G) := ⨅ i, (H i).map (quotientProj V).toMonoidHom
  have hm {V W : OpenNormalSubgroup G} (hle : V ≤ W) :
      (M V).map (transition (U := V) (V := W) hle).toMonoidHom = M W := by
    unfold M
    rw [map_iInf_hall _ (transition_surjective hle)
        (fun i ↦ (isProfiniteHall_iff (h i).isClosed).mp (h i) V) hd]
    exact iInf_congr fun i ↦ (H i).map_map _ _
  obtain ⟨L, hc, he⟩ := exists_closed_subgroup_of_finite_images
    (G := G) (fun V K ↦ K = M V) (fun _ ↦ ⟨_, rfl⟩) (by
      intro V W hle K hk
      exact (congrArg (Subgroup.map _) hk).trans (hm hle))
  have hL : L ≤ ⨅ i, H i := by
    refine le_iInf fun i ↦ subgroup_le_of_quotient_images (h i).isClosed fun V ↦ ?_
    exact (he V).trans_le (iInf_le _ i)
  exact le_antisymm (le_iInf fun i ↦ Subgroup.map_mono (iInf_le H i))
    ((he U).symm.trans_le (Subgroup.map_mono hL))

/-- Hall subgroups of pairwise coprime indices intersect to give a Hall
subgroup for the intersection of the allowed prime sets. -/
theorem isProfiniteHall_iInf (h : ∀ i, IsProfiniteHall (σ i) (H i))
    (hd : Pairwise fun i j ↦ Disjoint (σ i)ᶜ (σ j)ᶜ) :
    IsProfiniteHall (⋂ i, σ i) (⨅ i, H i) := by
  have hc : IsClosed ((⨅ i, H i : Subgroup G) : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i ↦ (h i).isClosed
  apply (isProfiniteHall_iff hc).mpr
  intro U
  rw [map_iInf_profiniteHall h hd U]
  exact isFiniteHall_iInf (fun i ↦ (isProfiniteHall_iff (h i).isClosed).mp (h i) U) hd

/-- Only the primes in the parameter set affect the Hall condition. -/
theorem IsProfiniteHall.congr {σ τ : Set ℕ} {H : Subgroup G}
    (h : IsProfiniteHall σ H) (he : ∀ p : ℕ, p.Prime → (p ∈ σ ↔ p ∈ τ)) :
    IsProfiniteHall τ H := by
  apply (isProfiniteHall_iff h.isClosed).mpr
  intro U
  have hn := (isProfiniteHall_iff h.isClosed).mp h U
  exact ⟨fun p hp hnp ↦ hn.1 p hp (mt (he p hp).mp hnp),
    fun p hp hnp ↦ hn.2 p hp (mt (mt (he p hp).mpr) hnp)⟩

/-- Intersect the chosen p-complements over primes outside σ. -/
def hallIntersection (M : Nat.Primes → Subgroup G) (σ : Set ℕ) : Subgroup G :=
  ⨅ p : {p : Nat.Primes // p.val ∉ σ}, M p.val

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- More allowed primes give a larger intersection. -/
theorem hallIntersection_mono {M : Nat.Primes → Subgroup G} {σ τ : Set ℕ}
    (h : σ ⊆ τ) : hallIntersection M σ ≤ hallIntersection M τ :=
  le_iInf fun p ↦ iInf_le (fun q : {q : Nat.Primes // q.val ∉ σ} ↦ M q.val)
    ⟨p.val, fun he ↦ p.property (h he)⟩

/-- Choosing a p-complement for every prime produces Hall subgroups
for all prime sets. This includes the Sylow subgroups of
Ribes–Zalesskii, Proposition 2.3.9(a). -/
theorem isProfiniteHall_hallIntersection {M : Nat.Primes → Subgroup G}
    (h : ∀ p, IsProfiniteHall {p.val}ᶜ (M p)) (τ : Set ℕ) :
    IsProfiniteHall τ (hallIntersection M τ) := by
  let T := {p : Nat.Primes // p.val ∉ τ}
  have hd : Pairwise fun i j : T ↦ Disjoint ({i.val.val}ᶜ : Set ℕ)ᶜ ({j.val.val}ᶜ : Set ℕ)ᶜ := by
    intro i j hij
    rw [compl_compl, compl_compl, Set.disjoint_singleton]
    exact fun he ↦ hij (Subtype.ext (Subtype.ext he))
  apply (isProfiniteHall_iInf (fun i : T ↦ h i.val) hd).congr
  intro p hp
  rw [Set.mem_iInter]
  constructor
  · intro hall
    by_contra he
    exact hall ⟨⟨p, hp⟩, he⟩ rfl
  · intro he i hi
    exact i.property (Set.mem_singleton_iff.mp hi ▸ he)

end ProCGroups
