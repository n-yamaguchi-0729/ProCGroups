/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Factors
public import Nyll.ProCGroups.FreeProducts.Cartesian.Remainder

/-!
# The pointed profinite space of mixed commutators

The actual image of the two factors under the commutator map is
compact. Induction on right multiplication by letters proves that
this space topologically generates the cartesian subgroup.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC Generation

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)

noncomputable section

/-- The subspace of all mixed commutators, including the identity. -/
def cartesianBasis : Set (hF.cartesianSubgroup hA hB) :=
  Set.range (hF.cartesianLetter hA hB)

/-- The topology inherited from the kernel makes this subspace
a profinite space. -/
instance cartesianBasis_compact : CompactSpace (hF.cartesianBasis hA hB) :=
  isCompact_iff_compactSpace.mp (isCompact_range (hF.continuous_cartesianLetter hA hB))

/-- The distinguished point of the commutator space. -/
def cartesianBase : hF.cartesianBasis hA hB :=
  ⟨1, (1, 1), hF.cartesianLetter_one_left hA hB 1⟩

/-- Mixed commutators topologically generate the cartesian subgroup. -/
theorem generates_cartesianBasis (hC : C.Variety) :
    TopologicallyGenerates (hF.cartesianBasis hA hB) := by
  let K := hF.cartesianSubgroup hA hB
  let L := Subgroup.closure (hF.cartesianBasis hA hB)
  let M := L.topologicalClosure
  have hm (z : A × B) : hF.cartesianLetter hA hB z ∈ M :=
    L.le_topologicalClosure (Subgroup.subset_closure (show hF.cartesianLetter hA hB z ∈
      hF.cartesianBasis hA hB from Set.mem_range_self z))
  have hall (g : F) : hF.cartesianRemainder hA hB g ∈ M := by
    apply hF.induction_of_isClosed hC (p := fun x ↦ hF.cartesianRemainder hA hB x ∈ M)
    · exact L.isClosed_topologicalClosure.preimage (hF.continuous_cartesianRemainder hA hB)
    · have he : hF.cartesianRemainder hA hB 1 = 1 :=
        hF.cartesianRemainder_subgroup hA hB (1 : K)
      rw [he]
      exact M.one_mem
    · intro y hy a
      rw [hF.cartesianRemainder_mul_left]
      exact M.mul_mem (M.mul_mem hy (hm _)) (M.inv_mem (hm _))
    · intro y hy b
      rwa [hF.cartesianRemainder_mul_right]
  apply top_unique
  intro x _
  exact (hF.cartesianRemainder_subgroup hA hB x) ▸ hall x

/-- The inclusion of the pointed commutator space is a topological
generating map. -/
theorem generates_cartesianInclusion (hC : C.Variety) :
    TopologicallyGenerates (Set.range (Subtype.val : hF.cartesianBasis hA hB →
      hF.cartesianSubgroup hA hB)) := by
  rw [Subtype.range_coe]
  exact hF.generates_cartesianBasis hA hB hC

end

end ProCGroups.FreeProducts.IsFreeProCProduct
