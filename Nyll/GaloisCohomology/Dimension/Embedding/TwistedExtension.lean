/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.FactorSets

/-!
# Twisted group extensions from normalized continuous factor sets

The factor set specifies the deviation from the semidirect product
law. The underlying space is still the product of the coefficient
group and the base group.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : TopRep.{u} ℤ G}

namespace FactorSet

/-- The extension defined by a normalized factor set c. -/
structure Extension (c : FactorSet A) (_ : c.Normalized) where
  /-- Coordinate in the abelian coefficient module. -/
  coeff : A
  /-- Coordinate in the base group. -/
  base : G

namespace Extension

variable {c : FactorSet A} {hc : c.Normalized}

/-- The two coordinates determine a point of the extension. -/
@[ext]
theorem ext {x y : c.Extension hc} (h : x.coeff = y.coeff) (k : x.base = y.base) : x = y := by
  cases x
  cases y
  congr

instance : Group (c.Extension hc) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.coeff + A.ρ x.base y.coeff + c.value x.base y.base, x.base * y.base⟩
  inv x := ⟨-A.ρ x.base⁻¹ x.coeff - c.value x.base⁻¹ x.base, x.base⁻¹⟩
  mul_assoc x y z := by
    refine ext ?_ (mul_assoc _ _ _)
    change x.coeff + A.ρ x.base y.coeff + c.value x.base y.base +
        A.ρ (x.base * y.base) z.coeff + c.value (x.base * y.base) z.base =
      x.coeff + A.ρ x.base (y.coeff + A.ρ y.base z.coeff + c.value y.base z.base) +
        c.value x.base (y.base * z.base)
    rw [act_mul, map_add, map_add]
    calc
      _ = x.coeff + A.ρ x.base y.coeff + A.ρ x.base (A.ρ y.base z.coeff) +
          (c.value x.base y.base + c.value (x.base * y.base) z.base) := by abel
      _ = _ := by rw [c.cocycle]; abel
  one_mul x := by
    refine ext ?_ (one_mul _)
    change 0 + A.ρ 1 x.coeff + c.value 1 x.base = x.coeff
    rw [act_one, c.one_left, show c.value 1 1 = 0 from hc, zero_add, add_zero]
  mul_one x := by
    refine ext ?_ (mul_one _)
    change x.coeff + A.ρ x.base 0 + c.value x.base 1 = x.coeff
    rw [c.one_right, show c.value 1 1 = 0 from hc, map_zero, add_zero, add_zero]
  inv_mul_cancel x := by
    refine ext ?_ (inv_mul_cancel _)
    change -A.ρ x.base⁻¹ x.coeff - c.value x.base⁻¹ x.base + A.ρ x.base⁻¹ x.coeff +
      c.value x.base⁻¹ x.base = 0
    abel

/-- The underlying space is the product of the kernel coordinate and G. -/
def equivProd (c : FactorSet A) (hc : c.Normalized) : c.Extension hc ≃ A × G where
  toFun x := (x.coeff, x.base)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace (c.Extension hc) :=
  TopologicalSpace.induced (equivProd c hc) inferInstance

/-- The group extension has product topology. -/
def homeomorphProd (c : FactorSet A) (hc : c.Normalized) : c.Extension hc ≃ₜ A × G :=
  (equivProd c hc).toHomeomorphOfIsInducing (Topology.IsInducing.induced _)

instance [CompactSpace A] [CompactSpace G] : CompactSpace (c.Extension hc) :=
  (homeomorphProd c hc).symm.compactSpace

instance [T2Space A] [T2Space G] : T2Space (c.Extension hc) :=
  (homeomorphProd c hc).symm.t2Space

instance [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (c.Extension hc) :=
  (homeomorphProd c hc).symm.totallyDisconnectedSpace

end Extension
end FactorSet
end ContinuousCohomology
