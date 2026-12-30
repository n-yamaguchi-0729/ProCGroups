/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SolvableFixedPoints
public import Nyll.ProCGroups.FiniteGroups.HallComplements
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Solvable subgroups in coprime extensions

A normal subgroup acting regularly identifies each nonempty fixed set
with a centralizer. Hence a solvable group of coprime order has a fixed
point. On a coset space this conjugates the acting group into the given
complement. No solvability assumption on the normal subgroup is needed.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open MulAction Subgroup

variable {G : Type*} [Group G] {N H C : Subgroup G} [hn : N.Normal]

/-- In a regular action of a normal subgroup, a nonempty subgroup fixed
set has size dividing the order of the regular subgroup. -/
theorem card_fixedPoints_dvd_of_regular {X : Type*} [MulAction G X]
    (hreg : ∀ x : X, Function.Bijective (fun n : N ↦ (n : G) • x))
    (B : Subgroup H) (hne : (fixedPoints B X).Nonempty) :
    Nat.card (fixedPoints B X) ∣ Nat.card N := by
  obtain ⟨x, hx⟩ := hne
  let S := Set.range (fun b : B ↦ (b.val : G))
  let Z := (centralizer S).subgroupOf N
  let e := Equiv.ofBijective _ (hreg x)
  have he (n : N) : n ∈ Z ↔ e n ∈ fixedPoints B X := by
    change (n : G) ∈ centralizer S ↔ (n : G) • x ∈ fixedPoints B X
    rw [mem_centralizer_iff]
    constructor
    · intro hc b
      change (b.val : G) • ((n : G) • x) = _
      rw [← mul_smul, hc _ ⟨b, rfl⟩, mul_smul, show (b.val : G) • x = x from hx b]
    · rintro hf _ ⟨b, rfl⟩
      let y := (b.val : G)
      have hy : y • x = x := hx b
      have hy' : y⁻¹ • x = x := inv_smul_eq_iff.mpr hy.symm
      have hfix : y • ((n : G) • x) = (n : G) • x := hf b
      let m : N := ⟨y * n.val * y⁻¹, hn.conj_mem _ n.property _⟩
      have hm : m = n := by
        apply (hreg x).injective
        change (y * n.val * y⁻¹) • x = n.val • x
        rw [mul_smul, hy', mul_smul, hfix]
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hm)
  have hc : Nat.card Z = Nat.card (fixedPoints B X) :=
    Nat.card_congr (Equiv.subtypeEquiv e he)
  exact hc ▸ Z.card_subgroup_dvd_card

/-- In the presence of a regular normal subgroup, a finite solvable
subgroup of coprime order fixes a point. -/
theorem exists_fixed_of_regular {X : Type*} [MulAction G X] [Nonempty X]
    (hreg : ∀ x : X, Function.Bijective (fun n : N ↦ (n : G) • x))
    [Finite H] [Group.IsSolvable H] (h : (Nat.card H).Coprime (Nat.card N)) :
    (fixedPoints H X).Nonempty :=
  exists_fixed_of_coprime_fixedPoints H X fun B hB ↦
    h.coprime_dvd_right (card_fixedPoints_dvd_of_regular hreg B hB)

omit hn in
/-- A complement makes the normal factor act regularly on its coset space. -/
theorem bijective_smul_quotient_of_complement (hc : N.IsComplement' C) (x : G ⧸ C) :
    Function.Bijective (fun n : N ↦ (n : G) • x) := by
  let e : N ≃ G ⧸ C := hc.leftQuotientEquiv.symm
  obtain ⟨a, rfl⟩ := e.surjective x
  exact e.bijective.comp (Equiv.mulRight a).bijective

/-- A solvable subgroup of order coprime to the kernel lies in a conjugate
of any chosen complement, with the conjugator in the kernel. -/
theorem exists_le_conjugate_complement [Finite H] [Group.IsSolvable H]
    (hc : N.IsComplement' C) (h : (Nat.card H).Coprime (Nat.card N)) :
    ∃ n : N, H ≤ C.map (MulAut.conj n.val).toMonoidHom := by
  obtain ⟨x, hx⟩ := exists_fixed_of_regular (bijective_smul_quotient_of_complement hc) h
  let o : G ⧸ C := QuotientGroup.mk 1
  obtain ⟨n, rfl⟩ := (bijective_smul_quotient_of_complement hc o).surjective x
  refine ⟨n, ?_⟩
  have he : stabilizer G ((n : G) • o) = C.map (MulAut.conj n.val).toMonoidHom := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  rw [← he]
  exact fun g hg ↦ hx ⟨g, hg⟩

/-- Solvable complements of a normal finite Hall subgroup are conjugate
by an element of the normal subgroup. -/
theorem conjugate_complements_of_solvable [Finite G] [Group.IsSolvable H]
    (hN : (Nat.card N).Coprime N.index) (hc : N.IsComplement' C) (hh : N.IsComplement' H) :
    ∃ n : N, C.map (MulAut.conj n.val).toMonoidHom = H := by
  obtain ⟨n, hn⟩ := exists_le_conjugate_complement hc
    (H := H) (hh.symm.index_eq_card ▸ hN.symm)
  refine ⟨n, (Subgroup.eq_of_index_dvd_index hn ?_).symm⟩
  have he : (C.map (MulAut.conj n.val).toMonoidHom).index = C.index :=
    Subgroup.index_map_equiv C (MulAut.conj n.val)
  rw [he, hc.index_eq_card, hh.index_eq_card]

end ProCGroups.FiniteGroups
