/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CoprimeActions
public import Nyll.ProCGroups.FiniteGroups.SolvableComplements

/-!
# Schur–Zassenhaus with solvable kernel

On the coset space of a complement the regular action of the kernel
identifies conjugacy with the vanishing of a nonabelian cocycle.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup MulAction

variable {G : Type*} [Group G] {N H C : Subgroup G} [N.Normal]

/-- In the presence of a finite solvable regular normal subgroup,
a finite subgroup of coprime order has a fixed point. -/
theorem exists_fixed_of_solvable_regular [Finite N] [Group.IsSolvable N] [Finite H]
    {X : Type*} [MulAction G X] [Nonempty X]
    (hreg : ∀ x : X, Function.Bijective (fun n : N ↦ (n : G) • x))
    (h : (Nat.card N).Coprime (Nat.card H)) : (fixedPoints H X).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let ρ : H →* MulAut N := MulAut.conjNormal.comp H.subtype
  choose b hb using fun a : H ↦ (hreg x).surjective (a.val • x)
  have he (a : H) (n : N) : ((ρ a n * b a : N) : G) • x = a.val • (n.val • x) := by
    change (a.val * n.val * a.val⁻¹ * (b a).val) • x = _
    rw [mul_smul, show (b a).val • x = a.val • x from hb a, ← mul_smul,
      inv_mul_cancel_right, mul_smul]
  have hc (a c : H) : b (a * c) = ρ a (b c) * b a := by
    apply (hreg x).injective
    exact (hb _).trans ((mul_smul a.val c.val x).trans
      ((congrArg (a.val • ·) (hb c).symm).trans (he a _).symm))
  obtain ⟨z, hz⟩ := exists_fixed_of_solvable_target ρ b hc h
  exact ⟨z.val • x, fun a ↦ (he a z).symm.trans (by rw [hz])⟩

/-- Subgroups of order coprime to a finite normal solvable factor
are conjugate into a complement by an element of that factor. -/
theorem exists_le_conjugate_of_solvable_kernel [Finite N] [Group.IsSolvable N] [Finite H]
    (hc : N.IsComplement' C) (h : (Nat.card N).Coprime (Nat.card H)) :
    ∃ n : N, H ≤ C.map (MulAut.conj n.val).toMonoidHom := by
  obtain ⟨x, hx⟩ := exists_fixed_of_solvable_regular
    (bijective_smul_quotient_of_complement hc) h
  let o : G ⧸ C := QuotientGroup.mk 1
  obtain ⟨n, rfl⟩ := (bijective_smul_quotient_of_complement hc o).surjective x
  refine ⟨n, ?_⟩
  have he : stabilizer G ((n : G) • o) = C.map (MulAut.conj n.val).toMonoidHom := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  rw [← he]
  exact fun g hg ↦ hx ⟨g, hg⟩

/-- Complements of a normal solvable Hall subgroup are conjugate
by an element of that subgroup. -/
theorem conjugate_complements_of_solvable_kernel [Finite G] [Group.IsSolvable N]
    (hN : (Nat.card N).Coprime N.index) (hc : N.IsComplement' C) (hh : N.IsComplement' H) :
    ∃ n : N, C.map (MulAut.conj n.val).toMonoidHom = H := by
  obtain ⟨n, hn⟩ := exists_le_conjugate_of_solvable_kernel hc
    (H := H) (hh.symm.index_eq_card ▸ hN)
  refine ⟨n, (eq_of_index_dvd_index hn ?_).symm⟩
  have he : (C.map (MulAut.conj n.val).toMonoidHom).index = C.index :=
    index_map_equiv C (MulAut.conj n.val)
  rw [he, hc.index_eq_card, hh.index_eq_card]

end ProCGroups.FiniteGroups
