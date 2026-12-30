/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Standard generators of products of procyclic groups

The finite partial products of the coordinate inclusions converge
pointwise to any prescribed tuple.
-/

@[expose] public section

open scoped Topology

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u v

variable {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    {X : Type u} [DecidableEq X]

omit [IsTopologicalGroup A] in
/-- The coordinate vectors in an arbitrary cartesian power converge to one. -/
theorem converges_mulSingle (a : A) :
    FamilyConvergesToOne (G := X → A) (fun i : X ↦ Pi.mulSingle i a) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  refine (Filter.eventually_cofinite_ne j).mono ?_
  intro i hi
  change (1 : A) = (Pi.mulSingle i a : X → A) j
  rw [Pi.mulSingle_eq_of_ne hi.symm]

omit [IsTopologicalGroup A] in
/-- Products of the coordinate inclusions over finite subsets converge
in the product topology to the original tuple. -/
theorem tendsto_prod_mulSingle (x : X → A) :
    Filter.Tendsto (fun s : Finset X ↦ ∏ i ∈ s, (Pi.mulSingle i (x i) : X → A))
      Filter.atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  refine Filter.eventually_atTop.mpr ⟨{j}, ?_⟩
  intro s hs
  have hj : j ∈ s := hs (Finset.mem_singleton_self _)
  change x j = (∏ i ∈ s, (Pi.mulSingle i (x i) : X → A)) j
  rw [Finset.prod_apply, Finset.prod_eq_single_of_mem j hj, Pi.mulSingle_eq_same]
  exact fun i _ hi ↦ Pi.mulSingle_eq_of_ne (M := fun _ : X ↦ A) hi.symm _

/-- A topological generator in one coordinate gives a converging
generating family for the full product, with no finiteness hypothesis. -/
theorem topologicallyGenerates_mulSingle {a : A} (ha : TopologicallyGenerates {a}) :
    TopologicallyGenerates (G := X → A) (Set.range fun i : X ↦ Pi.mulSingle i a) := by
  let K := Subgroup.closure (Set.range fun i : X ↦ (Pi.mulSingle i a : X → A))
  have hin (i : X) (x : A) : (Pi.mulSingle i x : X → A) ∈ K.topologicalClosure := by
    let f := MonoidHom.mulSingle (fun _ : X ↦ A) i
    have hle : (Subgroup.closure {a}).map f ≤ K.topologicalClosure := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro _ rfl
      exact Subgroup.le_topologicalClosure K (Subgroup.subset_closure ⟨i, rfl⟩)
    have ht := Subgroup.map_topologicalClosure_le_of_map_le
      (f := f) (continuous_mulSingle (A := fun _ : X ↦ A) i) hle K.isClosed_topologicalClosure
    have hx : x ∈ (Subgroup.closure {a}).topologicalClosure := by
      rw [ha]
      exact Subgroup.mem_top x
    exact ht ⟨x, hx, rfl⟩
  apply top_unique
  intro x _
  refine K.isClosed_topologicalClosure.mem_of_tendsto (tendsto_prod_mulSingle x) ?_
  exact Filter.Eventually.of_forall fun _ ↦ K.topologicalClosure.prod_mem (fun i _ ↦ hin i _)

end ProCGroups.FreeProC
