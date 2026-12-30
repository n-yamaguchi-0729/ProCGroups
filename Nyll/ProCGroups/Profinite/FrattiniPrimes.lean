/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrattiniPrimes
public import Nyll.ProCGroups.Order.PrimeSupport
public import Nyll.ProCGroups.Profinite.Prosupersolvable

/-!
# Prime support of the Frattini quotient

Openness of the Frattini subgroup forces both finite generation and
finite prime support, without any solvability hypothesis. Together with
the prime-index theorem this gives a characterization for arbitrary
prosupersolvable groups.
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC ProC.OpenNormalSubgroup Supernatural
open FiniteGroupClass FiniteGeneration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The supernatural index of the Frattini subgroup has precisely the
same prime support as the order of the group. -/
theorem primeSupport_index :
    (supernaturalIndex (profiniteFrattini G)).primeSupport =
      (supernaturalOrder G).primeSupport := by
  ext p
  rw [supernaturalIndex_eq_iSup_map, primeSupport_iSup, Set.mem_iUnion,
    mem_primeSupport_order_iff]
  constructor
  · rintro ⟨U, hu⟩
    obtain ⟨hp, hd⟩ := mem_primeSupport_ofNat.mp hu
    exact ⟨hp, U, dvd_trans hd (Subgroup.index_dvd_card _)⟩
  · rintro ⟨hp, U, hd⟩
    have : Fact p.Prime := ⟨hp⟩
    have hle : (profiniteFrattini G).map (quotientProj U).toMonoidHom ≤
        frattini (G ⧸ (U : Subgroup G)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_profiniteFrattini_iff.mp hx U
    exact ⟨U, mem_primeSupport_ofNat.mpr ⟨hp,
      dvd_trans (dvd_frattini_index_iff.mpr hd) (Subgroup.index_dvd_of_le hle)⟩⟩

/-- A profinite group with open Frattini subgroup involves only finitely many primes. -/
theorem finite_primeSupport_of_isOpen (ho : IsOpen (profiniteFrattini G : Set G)) :
    (supernaturalOrder G).primeSupport.Finite := by
  have := (profiniteFrattini G).quotient_finite_of_isOpen ho
  rw [← primeSupport_index, supernaturalIndex_of_isOpen ho]
  apply (profiniteFrattini G).index.primeFactors.finite_toSet.subset
  intro p hp
  obtain ⟨hpr, hd⟩ := mem_primeSupport_ofNat.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpr, hd, Subgroup.index_ne_zero_of_finite⟩

/-- **Ribes–Zalesskii, Proposition 2.8.11**, including the necessity of
the finite prime-support hypothesis when the Frattini subgroup is open. -/
theorem isOpen_iff_of_prosupersolvable [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass supersolvable G) :
    IsOpen (profiniteFrattini G : Set G) ↔
      TopologicallyFinitelyGenerated G ∧ (supernaturalOrder G).primeSupport.Finite := by
  refine ⟨fun h ↦ ⟨finitelyGenerated_of_isOpen h, finite_primeSupport_of_isOpen h⟩, ?_⟩
  rintro ⟨hg, hp⟩
  exact (finitelyGenerated_iff_isOpen_of_prosupersolvable_sigma hG hp
    (hasSigmaBasis_iff_primeSupport_subset.mpr le_rfl)).mp hg

end ProCGroups.Frattini
