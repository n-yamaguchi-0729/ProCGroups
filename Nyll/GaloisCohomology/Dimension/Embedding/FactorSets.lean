/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCupLow

/-!
# Continuous factor sets with arbitrary coefficient action

A factor set need not be normalized. Its splitting equation uses the
coordinates of a section in the associated extension, hence the
negative of the usual degree-one coboundary convention.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : TopRep.{u} ℤ G}

/-- A continuous inhomogeneous two-cocycle, written as a factor set. -/
structure FactorSet (A : TopRep.{u} ℤ G) where
  /-- The defect of multiplicativity of a section. -/
  value : G → G → A
  /-- Joint continuity of the defect. -/
  continuous : Continuous (fun t : G × G ↦ value t.1 t.2)
  /-- Associativity in extension coordinates. -/
  cocycle : ∀ g h k : G, value g h + value (g * h) k =
    A.ρ g (value h k) + value g (h * k)

namespace FactorSet

omit [TopologicalSpace G] in
/-- The representation action respects products of elements of G. -/
theorem act_mul (A : TopRep.{u} ℤ G) (g h : G) (x : A) :
    A.ρ (g * h) x = A.ρ g (A.ρ h x) :=
  DFunLike.congr_fun (map_mul A.ρ g h) x

omit [TopologicalSpace G] in
/-- The identity acts trivially. -/
theorem act_one (A : TopRep.{u} ℤ G) (x : A) : A.ρ 1 x = x :=
  DFunLike.congr_fun (map_one A.ρ) x

variable (c : FactorSet A)

/-- The equation for the coordinates of a continuous splitting. -/
def Splits : Prop :=
  ∃ b : C(G, A), ∀ g h : G, b (g * h) = b g + A.ρ g (b h) + c.value g h

/-- It suffices to check normalization at the pair of identities. -/
def Normalized : Prop := c.value 1 1 = 0

/-- Values along the left edge are constant. -/
theorem one_left (g : G) : c.value 1 g = c.value 1 1 := by
  have h := c.cocycle 1 1 g
  rw [one_mul, one_mul, act_one] at h
  exact (add_right_cancel h).symm

/-- Values along the right edge form the orbit of the constant. -/
theorem one_right (g : G) : c.value g 1 = A.ρ g (c.value 1 1) := by
  have h := c.cocycle g 1 1
  rw [mul_one, one_mul] at h
  exact add_right_cancel h

variable (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

/-- Remove the coboundary of a constant to normalize the factor set. -/
def normalize : FactorSet A where
  value g h := c.value g h - A.ρ g (c.value 1 1)
  continuous := c.continuous.sub <| hA.comp (continuous_fst.prodMk continuous_const)
  cocycle g h k := by
    rw [map_sub, act_mul]
    calc
      _ = c.value g h + c.value (g * h) k -
          (A.ρ g (c.value 1 1) + A.ρ g (A.ρ h (c.value 1 1))) := by abel
      _ = _ := by rw [c.cocycle]; abel

/-- The normalized factor set vanishes at the identity. -/
theorem normalized_normalize : (c.normalize hA).Normalized := by
  change c.value 1 1 - A.ρ 1 (c.value 1 1) = 0
  rw [act_one, sub_self]

/-- A section for the normalized factor set gives a section for c. -/
theorem splits_of_normalize (h : (c.normalize hA).Splits) : c.Splits := by
  obtain ⟨b, hb⟩ := h
  refine ⟨⟨fun g ↦ b g - c.value 1 1, b.continuous.sub continuous_const⟩, fun g k ↦ ?_⟩
  change b (g * k) - c.value 1 1 =
    b g - c.value 1 1 + A.ρ g (b k - c.value 1 1) + c.value g k
  rw [hb, map_sub]
  dsimp only [normalize]
  abel

end FactorSet
end ContinuousCohomology
