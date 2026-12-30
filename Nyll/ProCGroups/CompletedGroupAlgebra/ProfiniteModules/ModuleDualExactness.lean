/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.DualExactness
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDualMaps

/-!
# Exactness of the duality on modules

Character duality interchanges injections and surjections. It preserves
and reflects exactness both for profinite and for discrete modules, with
arbitrary continuous linear maps. See Ribes–Zalesskii, §5.1.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Duality

namespace ModuleDual

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [Module R M] [Module R N] [Module R P]
  [ContinuousConstSMul R M] [ContinuousConstSMul R N] [ContinuousConstSMul R P]

section Profinite

variable [CompactSpace M] [CompactSpace N] [T2Space N] [IsTopologicalAddGroup N]
  [TotallyDisconnectedSpace N]

/-- A continuous map to a profinite module is onto precisely when pullback is
injective, provided the domain is compact. -/
theorem profinite_map_injective_iff (f : M →L[R] N) :
    Function.Injective (map f) ↔ Function.Surjective f := by
  have : NonarchimedeanGroup (Multiplicative N) := nonarchimedean_of_profinite
  exact injective_map_iff (multiplicativeHom f) f.continuous.isClosedMap

/-- Every character extends across an injection of profinite modules. Conversely
surjectivity on duals implies injectivity. -/
theorem profinite_map_surjective_iff [IsTopologicalAddGroup M] [T2Space M]
    [TotallyDisconnectedSpace M] (f : M →L[R] N) :
    Function.Surjective (map f) ↔ Function.Injective f := by
  have : NonarchimedeanGroup (Multiplicative M) := nonarchimedean_of_profinite
  have : NonarchimedeanGroup (Multiplicative N) := nonarchimedean_of_profinite
  have : T2Space (Multiplicative M) := inferInstanceAs (T2Space M)
  exact surjective_map_iff (multiplicativeHom f) f.continuous.isClosedMap

/-- Exactness of a sequence of profinite modules is equivalent to exactness of the
reversed sequence of discrete duals. -/
theorem profinite_exact_iff [IsTopologicalAddGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (f : M →L[R] N) (g : N →L[R] P) :
    Function.Exact (map g) (map f) ↔ Function.Exact f g := by
  have : NonarchimedeanGroup (Multiplicative N) := nonarchimedean_of_profinite
  have : NonarchimedeanGroup (Multiplicative P) := nonarchimedean_of_profinite
  have : T2Space (Multiplicative P) := inferInstanceAs (T2Space P)
  exact dual_exact_iff (multiplicativeHom f) (multiplicativeHom g)
    f.continuous.isClosedMap g.continuous.isClosedMap

end Profinite

section Discrete

variable [DiscreteTopology N]

/-- A map into a discrete module is onto precisely when pullback is injective. -/
theorem discrete_map_injective_iff (f : M →L[R] N) :
    Function.Injective (map f) ↔ Function.Surjective f := by
  have : NonarchimedeanGroup (Multiplicative N) := nonarchimedean_of_discrete
  exact injective_map_iff (multiplicativeHom f) (fun _ _ ↦ isClosed_discrete _)

/-- Injections of discrete modules correspond to surjections on duals. -/
theorem discrete_map_surjective_iff [DiscreteTopology M] (f : M →L[R] N) :
    Function.Surjective (map f) ↔ Function.Injective f := by
  have : NonarchimedeanGroup (Multiplicative M) := nonarchimedean_of_discrete
  have : NonarchimedeanGroup (Multiplicative N) := nonarchimedean_of_discrete
  exact surjective_map_iff (multiplicativeHom f) (fun _ _ ↦ isClosed_discrete _)

/-- Exactness of a sequence of discrete modules is equivalent to exactness of the
reversed sequence of character modules. -/
theorem discrete_exact_iff [DiscreteTopology P] (f : M →L[R] N) (g : N →L[R] P) :
    Function.Exact (map g) (map f) ↔ Function.Exact f g := by
  have : NonarchimedeanGroup (Multiplicative N) := nonarchimedean_of_discrete
  have : NonarchimedeanGroup (Multiplicative P) := nonarchimedean_of_discrete
  exact dual_exact_iff (multiplicativeHom f) (multiplicativeHom g)
    (fun _ _ ↦ isClosed_discrete _) (fun _ _ ↦ isClosed_discrete _)

end Discrete

end ModuleDual

end CompletedGroupAlgebra
