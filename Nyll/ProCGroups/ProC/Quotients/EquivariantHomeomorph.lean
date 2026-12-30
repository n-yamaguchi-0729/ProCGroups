/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.EquivariantRetraction

/-!
# Equivariant product decomposition over a closed subgroup

For a closed subgroup `H` of a profinite group `G`, the left
`H`-space `G` is a product of the regular `H`-space and the coset
space with trivial action. This is the transversal used for
restriction of free modules in Ribes–Zalesskii, Corollary 5.7.2.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC.ClosedCosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G))

/-- The inverse of a chosen representative belongs to its indexed orbit. -/
theorem orbit_inv_representative (x : G ⧸ H) :
    orbit H (representative H hH x)⁻¹ = x := by
  rw [orbit, inv_inv, mk_representative]

/-- The right transversal is the fiber of the retraction over one. -/
theorem retract_inv_representative (x : G ⧸ H) :
    retract H hH (representative H hH x)⁻¹ = 1 := by
  apply Subtype.ext
  change (representative H hH x)⁻¹ *
    representative H hH (orbit H (representative H hH x)⁻¹) = (1 : G)
  rw [orbit_inv_representative, inv_mul_cancel]

/-- Equivariant coordinates of the ambient profinite group. -/
def homeomorph : G ≃ₜ H × (G ⧸ H) where
  toFun g := (retract H hH g, orbit H g)
  invFun p := p.1.val * (representative H hH p.2)⁻¹
  left_inv g := mul_inv_cancel_right g _
  right_inv p := by
    change (retract H hH (p.1.val * (representative H hH p.2)⁻¹),
      orbit H (p.1.val * (representative H hH p.2)⁻¹)) = p
    rw [retract_mul, orbit_mul, retract_inv_representative, orbit_inv_representative, mul_one]
  continuous_toFun := (continuous_retract H hH).prodMk (continuous_orbit H)
  continuous_invFun := (continuous_subtypeVal.comp continuous_fst).mul
    (((continuous_representative H hH).comp continuous_snd).inv)

/-- Left translation acts on the first coordinate of the product. -/
theorem homeomorph_mul (h : H) (g : G) :
    homeomorph H hH (h.val * g) =
      (h * (homeomorph H hH g).1, (homeomorph H hH g).2) :=
  Prod.ext (retract_mul H hH h g) (orbit_mul H h g)

/-- Multiplication in the first coordinate translates the represented group element. -/
theorem homeomorph_symm_mul (h k : H) (x : G ⧸ H) :
    (homeomorph H hH).symm (h * k, x) = h.val * (homeomorph H hH).symm (k, x) :=
  mul_assoc h.val k.val _

end ProCGroups.ProC.ClosedCosets
