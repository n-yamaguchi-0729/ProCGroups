/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.SupernaturalIndex
public import Nyll.ProCGroups.Profinite.Hall
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne

/-!
# Prime support and Hall subgroups

These equivalences identify the prime-support definitions of
Ribes–Zalesskii, §2.3 with the finite-quotient tests used for Hall and
Sylow subgroups in the library.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup Supernatural

variable {σ : Set ℕ}

/-- Integer support agrees with the finite-group prime-support predicate. -/
theorem primeSupport_ofNat_subset_iff {m : ℕ} :
    (ofNat m).primeSupport ⊆ σ ↔ IsSigmaNumber σ m := by
  constructor
  · exact fun h p hp hne hd ↦ hne (h (mem_primeSupport_ofNat.mpr ⟨hp, hd⟩))
  · intro h p hp
    obtain ⟨hp', hd⟩ := mem_primeSupport_ofNat.mp hp
    by_contra hn
    exact h p hp' hn hd

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- The prime divisors of the supernatural index are detected on
the indices of subgroup images in open normal quotients. -/
theorem primeSupport_index_subset_iff :
    (supernaturalIndex H).primeSupport ⊆ σ ↔
      ∀ U : OpenNormalSubgroup G,
        IsSigmaNumber σ (H.map (quotientProj U).toMonoidHom).index := by
  rw [supernaturalIndex_eq_iSup_map, primeSupport_iSup, Set.iUnion_subset_iff]
  exact forall_congr' fun _ ↦ primeSupport_ofNat_subset_iff

/-- The prime divisors of the supernatural order are precisely the
prime divisors of orders of finite quotients. -/
theorem mem_primeSupport_order_iff {p : ℕ} :
    p ∈ (supernaturalOrder G).primeSupport ↔
      p.Prime ∧ ∃ U : OpenNormalSubgroup G, p ∣ Nat.card (G ⧸ (U : Subgroup G)) := by
  rw [supernaturalOrder_eq_iSup, primeSupport_iSup, Set.mem_iUnion]
  constructor
  · rintro ⟨U, hu⟩
    obtain ⟨hp, hd⟩ := mem_primeSupport_ofNat.mp hu
    exact ⟨hp, U, hd⟩
  · rintro ⟨hp, U, hu⟩
    exact ⟨U, mem_primeSupport_ofNat.mpr ⟨hp, hu⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Pro-σ groups are exactly those whose supernatural order has all
its prime divisors in σ. -/
theorem hasSigmaBasis_iff_primeSupport_subset :
    HasOpenNormalBasisInClass (sigmaGroup σ) G ↔ (supernaturalOrder G).primeSupport ⊆ σ := by
  rw [supernaturalOrder_eq_iSup, primeSupport_iSup, Set.iUnion_subset_iff]
  constructor
  · exact fun h U ↦ primeSupport_ofNat_subset_iff.mpr
      (h.quotient_mem (sigmaGroup_formation σ) U).2
  · intro h V ho h1
    obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one ho h1
    exact ⟨U, hu, inferInstance, primeSupport_ofNat_subset_iff.mp (h U)⟩

/-- **Ribes–Zalesskii, §2.3.** A closed subgroup is a σ-Hall subgroup
if and only if its order is a σ-number and its index a σᶜ-number. -/
theorem isProfiniteHall_iff_primeSupport (hc : IsClosed (H : Set G)) :
    IsProfiniteHall σ H ↔
      (supernaturalOrder H).primeSupport ⊆ σ ∧ (supernaturalIndex H).primeSupport ⊆ σᶜ := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  rw [← hasSigmaBasis_iff_primeSupport_subset, primeSupport_index_subset_iff]
  exact ⟨fun h ↦ ⟨h.proSigma, h.index⟩, fun h ↦ ⟨hc, h.1, h.2⟩⟩

/-- A pro-`p` group has supernatural order a power of `p`, allowing
both the zero exponent and infinite exponent. -/
theorem hasPGroupBasis_iff_order_primePower (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    HasPGroupOpenNormalBasis p.val G ↔
      ∃ n : ℕ∞, supernaturalOrder G = primePower p n := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [HasPGroupOpenNormalBasis, ← sigmaGroup_singleton_eq_pGroup,
    hasSigmaBasis_iff_primeSupport_subset]
  constructor
  · intro h
    refine ⟨supernaturalOrder G p, ?_⟩
    funext q
    by_cases he : q = p
    · rw [he, primePower_self]
    · rw [primePower_of_ne he]
      by_contra hn
      exact he (Subtype.ext (h (show q.val ∈ (supernaturalOrder G).primeSupport from
        ⟨q.property, hn⟩)))
  · rintro ⟨n, hn⟩
    rw [hn]
    rintro q ⟨hq, he⟩
    by_contra hqp
    let r : Nat.Primes := ⟨q, hq⟩
    have hne : r ≠ p := fun e ↦ hqp (show r.val = p.val from congrArg Subtype.val e)
    exact he (primePower_of_ne hne n)

end ProCGroups
