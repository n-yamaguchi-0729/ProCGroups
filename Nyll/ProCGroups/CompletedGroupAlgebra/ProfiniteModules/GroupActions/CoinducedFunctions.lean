/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.EquivariantMaps
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous functions with the right translation action

Coinduction from the trivial subgroup is realized by the continuous
function space with the compact-open topology. It is discrete when the
group is compact and the target discrete, as needed in the construction
of injectives in Ribes–Zalesskii, Proposition 5.4.5.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

/-- Continuous functions on the group with values in an additive group,
equipped with right translation by the group. -/
def Coinduced (G E : Type*) [TopologicalSpace G] [TopologicalSpace E] := C(G, E)
  deriving TopologicalSpace

namespace Coinduced

variable {G E : Type*} [TopologicalSpace G] [TopologicalSpace E]

/-- The underlying continuous function. -/
def toMap (f : Coinduced G E) : C(G, E) := f

/-- A continuous function as an element of the coinduced module. -/
def ofMap (f : C(G, E)) : Coinduced G E := f

/-- The compact-open topology is unchanged. -/
theorem continuous_toMap : Continuous (toMap : Coinduced G E → C(G, E)) := continuous_id

/-- A continuous family determines a continuous map to the coinduced space. -/
theorem continuous_of_uncurry {X : Type*} [TopologicalSpace X] (f : X → Coinduced G E)
    (h : Continuous (fun p : X × G ↦ (f p.1).toMap p.2)) : Continuous f :=
  ContinuousMap.continuous_of_continuous_uncurry (fun x ↦ (f x).toMap) h

/-- Coinduced functions are determined pointwise. -/
@[ext] theorem ext {f g : Coinduced G E} (h : ∀ x, f.toMap x = g.toMap x) : f = g :=
  ContinuousMap.ext h

variable [AddCommGroup E] [IsTopologicalAddGroup E]

instance : AddCommGroup (Coinduced G E) := inferInstanceAs (AddCommGroup C(G, E))

instance : IsTopologicalAddGroup (Coinduced G E) :=
  inferInstanceAs (IsTopologicalAddGroup C(G, E))

instance [CompactSpace G] [DiscreteTopology E] : DiscreteTopology (Coinduced G E) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : ({0} : Set (Coinduced G E)) =
      toMap ⁻¹' {f : C(G, E) | Set.MapsTo f Set.univ {0}} := by
    ext f
    constructor
    · rintro (rfl : f = 0)
      exact fun _ _ ↦ rfl
    · exact fun h ↦ ext fun x ↦ h (Set.mem_univ x)
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _)).preimage
    continuous_toMap

variable [Group G] [IsTopologicalGroup G]

instance : DistribMulAction G (Coinduced G E) where
  smul g f := ofMap (f.toMap.comp ⟨fun h ↦ h * g, continuous_id.mul continuous_const⟩)
  one_smul f := ext fun x ↦ congrArg f.toMap (mul_one x)
  mul_smul g k f := ext fun x ↦ congrArg f.toMap (mul_assoc x g k).symm
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl

/-- Right translation computes the action on functions. -/
theorem smul_apply (g : G) (f : Coinduced G E) (x : G) :
    (g • f).toMap x = f.toMap (x * g) := rfl

instance [LocallyCompactSpace G] : ContinuousSMul G (Coinduced G E) where
  continuous_smul := continuous_of_uncurry _ ((continuous_eval (F := C(G, E))).comp
    ((continuous_toMap.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst))))

end Coinduced

end GroupModule

end CompletedGroupAlgebra
