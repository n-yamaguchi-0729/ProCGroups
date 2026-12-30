/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.SylowSpan

/-!
# Simultaneous conjugacy of Sylow bases

The cosets of a family of p-complements satisfy a Chinese remainder
property. Correcting one congruence using the corresponding Sylow
factor preserves every other congruence. Compactness then assembles a
single conjugator for all primes.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Any choice of one left coset of each p-complement has a common
point. The subgroups need not be normal. -/
theorem exists_mem_cosets_hall_complements {M : Nat.Primes → Subgroup G}
    (h : ∀ p, IsProfiniteHall {p.val}ᶜ (M p)) (g : Nat.Primes → G) :
    ∃ x : G, ∀ p, ∃ b ∈ M p, g p * b = x := by
  classical
  let C (p : Nat.Primes) := (g p * ·) '' (M p : Set G)
  have hc (p) : IsClosed (C p) :=
    ((h p).isClosed.isCompact.image (continuous_const_mul (g p))).isClosed
  have hne (s : Finset Nat.Primes) : (⋂ p ∈ s, C p).Nonempty := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Set.mem_iInter₂.mpr fun p hp ↦ (Finset.notMem_empty p hp).elim⟩
    | @insert p s hp ih =>
      obtain ⟨x, hx⟩ := ih
      have hP := isProfiniteHall_hallIntersection h {p.val}
      obtain ⟨⟨a, b⟩, he⟩ := (hP.isComplement (h p)).2 (x⁻¹ * g p)
      change a.val * b.val = x⁻¹ * g p at he
      refine ⟨x * a.val, Set.mem_iInter₂.mpr fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨b.val⁻¹, (M _).inv_mem b.property, by
          change g q * b.val⁻¹ = x * a.val
          have he' := inv_mul_eq_iff_eq_mul.mp he.symm
          rw [he', ← mul_assoc, mul_inv_cancel_right]⟩
      · have hqp : q.val ∉ ({p.val} : Set ℕ) :=
          fun he ↦ hp ((Subtype.ext he : q = p) ▸ hq)
        have ha : a.val ∈ M q := Subgroup.mem_iInf.mp a.property ⟨q, hqp⟩
        obtain ⟨y, hy, hyx⟩ := Set.mem_iInter₂.mp hx q hq
        exact ⟨y * a.val, (M q).mul_mem hy ha, by
          change g q * (y * a.val) = x * a.val
          rw [← mul_assoc, show g q * y = x from hyx]⟩
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hc hne
  exact ⟨x, Set.mem_iInter.mp hx⟩

/-- A single element conjugates the entire family of p-complements of
a prosolvable group to any other such family. -/
theorem exists_conjugator_hall_complements {M N : Nat.Primes → Subgroup G}
    (hs : HasOpenNormalBasisInClass solvable G)
    (hm : ∀ p, IsProfiniteHall {p.val}ᶜ (M p)) (hn : ∀ p, IsProfiniteHall {p.val}ᶜ (N p)) :
    ∃ x : G, ∀ p, (M p).map (MulAut.conj x).toMonoidHom = N p := by
  choose g hg using fun p ↦
    (hasProfiniteHallTheory_of_prosolvable {p.val}ᶜ hs).conjugate _ _ (hm p) (hn p)
  obtain ⟨x, hx⟩ := exists_mem_cosets_hall_complements hm g
  refine ⟨x, fun p ↦ ?_⟩
  obtain ⟨b, hb, he⟩ := hx p
  have hb' : (M p).map (MulAut.conj b).toMonoidHom = M p :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hb)
  rw [← he, ← map_conjugate_mul, hb', hg p]

/-- **Ribes–Zalesskii, Proposition 2.3.9(c).** Any two Sylow bases of a
prosolvable group are conjugate, simultaneously for all primes. -/
theorem IsProfiniteSylowBasis.conjugate {S T : Nat.Primes → Subgroup G}
    (hS : IsProfiniteSylowBasis S) (hT : IsProfiniteSylowBasis T)
    (hs : HasOpenNormalBasisInClass solvable G) :
    ∃ x : G, ∀ p, (S p).map (MulAut.conj x).toMonoidHom = T p := by
  obtain ⟨x, hx⟩ := exists_conjugator_hall_complements
    (M := fun p ↦ sylowSpan S {p.val}ᶜ) (N := fun p ↦ sylowSpan T {p.val}ᶜ) hs
    (fun p ↦ hS.isHall_span _) (fun p ↦ hT.isHall_span _)
  refine ⟨x, fun p ↦ ?_⟩
  have hh := IsProfiniteHall.map (hS.sylow p)
    (show G →ₜ* G from ⟨(MulAut.conj x).toMonoidHom, IsTopologicalGroup.continuous_conj x⟩)
    (MulAut.conj x).surjective
  apply hh.eq_of_le (hT.sylow p).proSigma
  rw [← hT.hallIntersection_eq p]
  refine le_iInf fun i ↦ ?_
  change (S p).map (MulAut.conj x).toMonoidHom ≤ sylowSpan T {i.val.val}ᶜ
  rw [← hx i.val]
  exact Subgroup.map_mono (le_sylowSpan fun he ↦ i.property (Set.mem_singleton_iff.mp he).symm)

end ProCGroups
