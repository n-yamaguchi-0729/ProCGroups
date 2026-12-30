/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.FiniteLifting
public import Nyll.ProCGroups.FreeProC.Pointed.GenerationInLimits
public import Nyll.ProCGroups.ProC.InverseLimits.Limits

/-!
# Pointed free groups and inverse limits

The result applies to any system of free groups in which the
transition homomorphisms induce the given maps of generators.
Surjectivity of the transition maps is not required.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation InverseSystems ProC

universe u

variable {I : Type u} [Preorder I] [Nonempty I] {S T : InverseSystem.{u, u} (I := I)}
    [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    [∀ i, Group (T.X i)] [IsGroupSystem T] [∀ i, IsTopologicalGroup (T.X i)]
    [∀ i, CompactSpace (T.X i)] [∀ i, T2Space (T.X i)]
    [∀ i, TotallyDisconnectedSpace (T.X i)] (θ : S.Morphism T)
    (hdir : Directed (· ≤ ·) (id : I → I))

variable [∀ i, TotallyDisconnectedSpace (S.X i)] {C : FiniteGroupClass.{u}}
    (hC : C.Formation) (x₀ : S.inverseLimit)
    (hθ : ∀ i, IsEpimorphicallyPointedFreeProCGroupOn (C := C)
      (S.X i) (S.projection i x₀) (T.X i) (θ.map i))

include hdir hC hθ in
/-- **Ribes–Zalesskii, Proposition 3.3.9(a).** A compatible inverse
system of pointed free groups is free on the inverse limit of the
pointed profinite spaces. -/
theorem of_inverseLimit :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C)
      S.inverseLimit x₀ T.inverseLimit (S.limMap θ) := by
  have hT := ProC.inverseLimit T C.isomClosed hC.quotientClosed hdir
    (fun i ↦ (hθ i).hasOpenNormalBasisInClass)
  have hb : S.limMap θ x₀ = 1 := T.ext fun i ↦ (hθ i).map_base
  have hg := θ.topologicallyGenerates_limMap hdir (fun i ↦ (hθ i).generates_range)
  apply of_finite_lifts hC hT (S.continuous_limMap θ) hb hg
  intro Q _ _ _ hQ φ hc hbase hgen
  have : Finite Q := C.finite hQ
  obtain ⟨i, ψ, hψ, rfl⟩ := S.factors_through_projection_finite hdir φ hc
  have hg' : TopologicallyGenerates (Set.range ψ) :=
    topologicallyGenerates_mono hgen (by rintro _ ⟨x, rfl⟩; exact ⟨S.projection i x, rfl⟩)
  have hQ' := HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hQ
  let p : T.inverseLimit →ₜ* T.X i := ⟨projectionHom (S := T) i, T.continuous_projection i⟩
  refine ⟨((hθ i).lift hQ' ψ hψ hbase hg').comp p, ?_⟩
  exact fun x ↦ (hθ i).lift_apply hQ' ψ hψ hbase hg' (S.projection i x)

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
