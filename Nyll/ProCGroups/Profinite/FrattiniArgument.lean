/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Sylow

/-!
# The Frattini argument in profinite groups

The normalizer is closed for purely topological reasons. The factorization
only requires the normal subgroup to be compact.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The normalizer of a closed subgroup in a topological group is closed. -/
theorem isClosed_normalizer {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    IsClosed (normalizer (L : Set G) : Set G) := by
  let A (l : L) := {g : G | g * l.val * g⁻¹ ∈ L}
  have hc (l : L) : IsClosed (A l) :=
    hL.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  have he : (normalizer (L : Set G) : Set G) =
      ⋂ l : L, (A l ∩ Inv.inv ⁻¹' A l) := by
    ext g
    rw [SetLike.mem_coe, Set.mem_iInter]
    constructor
    · intro hg l
      exact ⟨(mem_normalizer_iff.mp hg l).mp l.property,
        (mem_normalizer_iff.mp ((normalizer (L : Set G)).inv_mem hg) l).mp l.property⟩
    · intro hg
      refine mem_normalizer_iff.mpr fun l ↦ ⟨fun hl ↦ (hg ⟨l, hl⟩).1, fun hl ↦ ?_⟩
      have hx : g⁻¹ * (g * l * g⁻¹) * (g⁻¹)⁻¹ ∈ L := (hg ⟨_, hl⟩).2
      rwa [← mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel_right] at hx
  rw [he]
  exact isClosed_iInter fun l ↦ (hc l).inter ((hc l).preimage continuous_inv)

variable [T2Space G] [TotallyDisconnectedSpace G] {H : Subgroup G} [H.Normal]
  [CompactSpace H] {p : ℕ} [Fact p.Prime] {P : Subgroup H}

/-- **Frattini argument**, Ribes–Zalesskii, Exercise 2.3.13. The normalizer
of a Sylow subgroup of a closed normal subgroup is closed and, together
with the normal subgroup, generates the whole group. -/
theorem IsProfiniteSylow.frattini_argument (hP : IsProfiniteSylow p P) :
    IsClosed (normalizer (P.map H.subtype : Set G) : Set G) ∧
      H ⊔ normalizer (P.map H.subtype : Set G) = ⊤ := by
  refine ⟨isClosed_normalizer (hP.isClosed.isCompact.image continuous_subtypeVal).isClosed,
    top_unique fun g _ ↦ ?_⟩
  let c : H →ₜ* H := ⟨(MulAut.conjNormal g).toMonoidHom,
    ((IsTopologicalGroup.continuous_conj g).comp continuous_subtypeVal).subtype_mk _⟩
  have hQ : IsProfiniteSylow p (P.map c.toMonoidHom) :=
    hP.map c (MulAut.conjNormal g).surjective
  obtain ⟨h, he⟩ := hQ.conjugate hP
  refine mem_sup_of_normal_left.mpr ⟨h.val⁻¹, H.inv_mem h.property, h.val * g,
    mem_normalizer_iff_map_conj_eq.mpr ?_, inv_mul_cancel_left _ _⟩
  have he' := congrArg (map H.subtype) he
  rw [map_map, map_map] at he'
  rw [map_map]
  refine Eq.trans (congrArg (fun f : H →* G ↦ P.map f) ?_) he'
  ext x
  change h.val * g * x.val * (h.val * g)⁻¹ = h.val * (g * x.val * g⁻¹) * h.val⁻¹
  rw [mul_inv_rev]
  simp only [mul_assoc]

end ProCGroups
