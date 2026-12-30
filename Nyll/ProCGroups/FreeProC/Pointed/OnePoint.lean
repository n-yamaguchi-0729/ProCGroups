/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Nyll.ProCGroups.Abelian.OpenCharacterKernel
public import Nyll.ProCGroups.FreeProC.Pointed.UniversalProperty

/-!
# Free groups on families converging to one

Restriction away from infinity on the one-point compactification of a
discrete space gives exactly the convergent-family universal property.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
/-- A pointed family indexed by a one-point compactification generates
precisely when its restriction away from infinity generates. -/
theorem generates_onePoint_iff {ι : OnePoint X → F} (hb : ι OnePoint.infty = 1) :
    TopologicallyGenerates (Set.range ι) ↔
      TopologicallyGenerates (Set.range fun x : X ↦ ι x) := by
  have he : Set.range ι = insert 1 (Set.range fun x : X ↦ ι x) := by
    ext y
    rw [Set.mem_range, OnePoint.exists, hb]
    exact or_congr eq_comm Iff.rfl
  rw [he, topologicallyGenerates_insert_one_iff]

/-- **Ribes–Zalesskii, Lemma 3.3.4.** Pointed freeness on the
one-point compactification of a discrete space is equivalent to
freeness on the corresponding set converging to one. -/
theorem pointed_iff_converging [TopologicalSpace X] [DiscreteTopology X]
    {ι : OnePoint X → F} (hb : ι OnePoint.infty = 1) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) (OnePoint X) OnePoint.infty F ι ↔
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F (fun x : X ↦ ι x) := by
  constructor
  · intro h
    have hc := (OnePoint.continuous_iff_from_discrete ι).mp h.continuous_ι
    rw [hb] at hc
    refine ⟨h.hasOpenNormalBasisInClass, FamilyConvergesToOne.to_alongOpenSubgroups hc,
      (generates_onePoint_iff hb).mp h.generates_range, ?_⟩
    intro G _ _ _ _ _ _ hG φ hφ hg
    have : NonarchimedeanGroup G := Duality.nonarchimedean_of_profinite
    let ψ := OnePoint.continuousMapMkDiscrete φ 1 hφ.to_familyConvergesToOne
    have hb' : ψ OnePoint.infty = 1 := rfl
    obtain ⟨f, ⟨hf, he⟩, hu⟩ := h.existsUnique_lift hG ψ ψ.continuous hb'
      ((generates_onePoint_iff hb').mpr hg)
    refine ⟨f, ⟨hf, fun x ↦ he x⟩, ?_⟩
    rintro g ⟨hc', he'⟩
    apply hu g
    exact ⟨hc', OnePoint.forall.mpr ⟨by rw [hb, hb', map_one], he'⟩⟩
  · intro h
    have : NonarchimedeanGroup F := Duality.nonarchimedean_of_profinite
    refine ⟨h.hasOpenNormalBasisInClass, ?_, hb,
      (generates_onePoint_iff hb).mpr h.generates_range, ?_⟩
    · rw [OnePoint.continuous_iff_from_discrete, hb]
      exact h.convergesToOneAlongOpenSubgroups.to_familyConvergesToOne
    intro G _ _ _ _ _ _ hG φ hφ hb' hg
    rw [OnePoint.continuous_iff_from_discrete, hb'] at hφ
    obtain ⟨f, ⟨hf, he⟩, hu⟩ := h.existsUnique_lift hG _
      (FamilyConvergesToOne.to_alongOpenSubgroups hφ) ((generates_onePoint_iff hb').mp hg)
    refine ⟨f, ⟨hf, OnePoint.forall.mpr ⟨by rw [hb, hb', map_one], he⟩⟩, ?_⟩
    exact fun g hg' ↦ hu g ⟨hg'.1, fun x ↦ hg'.2 x⟩

/-- The free pro-\(C\) group on a set converging to one. -/
def freeOnSet (hC : C.Formation) (X : Type u) : ProCGrp C :=
  letI : TopologicalSpace X := ⊥
  Space.groupOn hC {(OnePoint.infty : OnePoint X)}

/-- Its canonical family of generators. -/
def setGenerator (hC : C.Formation) (X : Type u) (x : X) : freeOnSet hC X :=
  letI : TopologicalSpace X := ⊥
  Space.generator hC {OnePoint.infty} (OnePoint.some x)

/-- The canonical family exhibits the free group on a convergent
set of generators for every formation. -/
theorem freeOnSet_isFree (hC : C.Formation) (X : Type u) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X (freeOnSet hC X)
      (setGenerator hC X) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have h := Space.pointedFree hC (OnePoint.infty : OnePoint X)
  exact (pointed_iff_converging h.map_base).mp h

end ProCGroups.FreeProC
