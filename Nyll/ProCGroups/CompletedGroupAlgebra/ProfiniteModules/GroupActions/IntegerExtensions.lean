/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Mathlib.GroupTheory.Torsion

/-!
# Extension of integral scalar orbits

For a profinite abelian group use continuous profinite powers. For a
discrete torsion group the orbit of each element factors through the
residue ring modulo its order. These are the orbit maps for the canonical
action of the profinite integers (Ribes–Zalesskii, Proposition 5.3.6(b)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion

namespace IntegerAction

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

/-- The orbit map of every element for the integer action extends to a
continuous additive map on the profinite integers. -/
def Extends (M : Type*) [AddCommGroup M] [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ e : ProfiniteInteger →ₜ+ M, ∀ n : ℤ, e n = n • x

/-- Density of the integer casts in the profinite integers. -/
theorem denseRange_cast : DenseRange (fun n : ℤ ↦ (n : ProfiniteInteger)) :=
  denseRange_intToProCInteger_allFinite

/-- Profinite powers give the required continuous extension. -/
theorem extends_profinite [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] : Extends M := by
  intro x
  let e := profinitePowerHom (Multiplicative.ofAdd x)
  let f : ProfiniteInteger →+ M := AddMonoidHom.toMultiplicative.symm e.toMonoidHom
  have hc : Continuous f := continuous_toAdd.comp (e.continuous.comp continuous_ofAdd)
  exact ⟨⟨f, hc⟩, fun n ↦ congrArg Multiplicative.toAdd
    (profinitePowerHom_int (Multiplicative.ofAdd x) n)⟩

/-- The order of an element determines the finite cyclic quotient needed
to extend the orbit map of that element. -/
theorem extends_discrete_torsion (h : IsAddTorsion M) : Extends M := by
  intro x
  let i := ProCIntegerIndex.ofAllFiniteModulus (addOrderOf x)
    (addOrderOf_pos_iff.mpr (h x))
  let p : ProfiniteInteger →+* ZMod (addOrderOf x) :=
    proCIntegerProjRingHom (C := ProCGroups.FiniteGroupClass.allFinite) i
  have hp : Continuous p :=
    continuous_proCIntegerProj (C := ProCGroups.FiniteGroupClass.allFinite) i
  have hx : (zmultiplesHom M x) (addOrderOf x) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, addOrderOf_nsmul_eq_zero]
  let f := ZMod.lift (addOrderOf x) ⟨zmultiplesHom M x, hx⟩
  have hf : Continuous f := continuous_of_discreteTopology
  refine ⟨⟨f.comp p.toAddMonoidHom, hf.comp hp⟩, fun n ↦ ?_⟩
  change f (p n) = n • x
  rw [map_intCast]
  exact ZMod.lift_coe _ _ n

/-- The extension is unique for a Hausdorff target. -/
theorem unique_extension [T2Space M] {e f : ProfiniteInteger →ₜ+ M}
    (h : ∀ n : ℤ, e n = f n) : e = f :=
  DFunLike.ext _ _ (congrFun (denseRange_cast.equalizer e.continuous f.continuous (funext h)))

end IntegerAction

end CompletedGroupAlgebra
