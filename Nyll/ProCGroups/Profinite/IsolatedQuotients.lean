/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.IsolatedConjugacy

/-!
# Isolated Hall subgroups in quotients

Under any continuous epimorphism to a Hausdorff group an isolated Hall
subgroup either maps onto the target or embeds as an isolated subgroup.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [T2Space Q] {H : Subgroup G} {σ : Set ℕ}

/-- If the image is proper then the quotient map is injective on the
isolated Hall subgroup. -/
theorem injective_of_map_ne_top (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (f : G →ₜ* Q) (hf : Function.Surjective f) (ht : H.map f.toMonoidHom ≠ ⊤) :
    Function.Injective (fun x : H ↦ f x.val) := by
  have hd : Disjoint f.toMonoidHom.ker H := by
    by_contra he
    have he' := h.sup_eq_top_of_not_disjoint hh (ContinuousMonoidHom.isClosed_ker f) he
    apply ht
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ f.toMonoidHom.ker ⊔ H from he'.symm ▸ mem_top x)
    exact ⟨b, hb, (by rw [map_mul, show f a = 1 from ha, one_mul]; rfl)⟩
  intro x y he
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply disjoint_def.mp hd _ (H.mul_mem (H.inv_mem x.property) y.property)
  change f (x.val⁻¹ * y.val) = 1
  rw [map_mul, map_inv, show f x.val = f y.val from he, inv_mul_cancel]

/-- Every proper image of an isolated Hall subgroup is isolated.
The conjugacy argument works with the full preimage of the image. -/
theorem map_of_ne_top (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (f : G →ₜ* Q) (hf : Function.Surjective f) (ht : H.map f.toMonoidHom ≠ ⊤) :
    IsIsolatedSubgroup (H.map f.toMonoidHom) := by
  let L := (H.map f.toMonoidHom).comap f.toMonoidHom
  have hl : IsClosed (L : Set G) :=
    (hh.isClosed.isCompact.image f.continuous).isClosed.preimage f.continuous
  have hle : H ≤ L := map_le_iff_le_comap.mp le_rfl
  refine ⟨fun he ↦ h.ne_bot ?_, ht, ?_⟩
  · refine bot_unique fun x hx ↦ ?_
    have hx' := mem_bot.mp (he ▸ mem_map_of_mem f.toMonoidHom hx)
    exact congrArg Subtype.val (h.injective_of_map_ne_top hh f hf ht
      (a₁ := ⟨x, hx⟩) (a₂ := 1) (hx'.trans (map_one f.toMonoidHom).symm))
  · rintro _ b ⟨x, hx, rfl⟩ hn hb
    obtain ⟨g, rfl⟩ := hf b
    change g ∈ L
    apply h.mem_of_not_disjoint_map hh hl hle
    intro hd
    have hx' : g * x * g⁻¹ ∈ L := by
      change f (g * x * g⁻¹) ∈ H.map f.toMonoidHom
      rw [map_mul, map_mul, map_inv]
      exact hb
    have he := disjoint_def.mp hd (mem_map_of_mem _ hx) hx'
    exact hn (by rw [show x = 1 from (MulAut.conj g).injective (he.trans (map_one _).symm),
      map_one])

end ProCGroups.IsIsolatedSubgroup
