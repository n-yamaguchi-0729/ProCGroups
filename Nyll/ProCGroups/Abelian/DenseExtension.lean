/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-! # Extending homomorphisms of dense additive subgroups -/

public section

open Topology

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [UniformSpace B] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]

/-- A dense subgroup and its ambient group have the same continuous
homomorphisms into any complete Hausdorff abelian group. -/
theorem existsUnique_extend_addHom {S : AddSubgroup A} (hs : Dense (S : Set A))
    (f : S →+ B) (hf : Continuous f) :
    ∃! g : A →+ B, Continuous g ∧ ∀ s : S, g s = f s := by
  let : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have := isUniformAddGroup_of_addCommGroup (G := A)
  have hu := uniformContinuous_addMonoidHom_of_continuous hf
  let g : A → B := hs.extend f
  have he (x : S) : g x = f x := hs.extend_of_ind hu x
  have hg : Continuous g := (hs.uniformContinuous_extend hu).continuous
  have h0 : g 0 = 0 := (he 0).trans (map_zero f)
  have ha : ∀ x y, g (x + y) = g x + g y := by
    refine hs.denseRange_subtypeVal.induction_on₂ ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_fst.add continuous_snd))
        ((hg.comp continuous_fst).add (hg.comp continuous_snd))
    · intro x y
      exact (he (x + y)).trans ((map_add f x y).trans (congrArg₂ (· + ·) (he x) (he y)).symm)
  refine ⟨⟨⟨g, h0⟩, ha⟩, ⟨hg, he⟩, ?_⟩
  rintro φ ⟨hc, hφ⟩
  exact DFunLike.coe_injective (hs.denseRange_subtypeVal.equalizer hc hg
    (funext fun x => (hφ x).trans (he x).symm))

end ProCGroups.Abelian
