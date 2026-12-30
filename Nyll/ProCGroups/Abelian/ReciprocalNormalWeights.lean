/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterTransport
public import Nyll.ProCGroups.Abelian.FiniteWeightReflections
public import Nyll.ProCGroups.Abelian.FiniteCharacterWeights

/-! # Comparison of reciprocal symmetries on geometric character spaces -/

public section

universe u v

open scoped commutatorElement

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {D E : Subgroup G} [D.Normal] [E.Normal] {a b : G →* Kˣ}
    (hD : ∀ x y : G, ⁅x, y⁆ ∈ D) (hE : ∀ x y : G, ⁅x, y⁆ ∈ E)

include hD hE

/-- A weight distinct from one occurs on both normal subgroups or
on neither, provided that it is trivial on both of them. -/
theorem nontrivial_normalCharacterSpace_iff
    (haD : ∀ x : D, a x = 1) (haE : ∀ x : E, a x = 1) (ha : a ≠ 1) :
    Nontrivial (normalCharacterSpace D a) ↔ Nontrivial (normalCharacterSpace E a) := by
  obtain ⟨g, hg⟩ : ∃ g : G, a g ≠ 1 :=
    not_forall.mp (fun h ↦ ha (MonoidHom.ext h))
  exact (normalCharacterSpace.changeKernelEquiv hD hE haD haE g hg).toEquiv.nontrivial_congr

/-- Suppose each normal subgroup has a reciprocal symmetry on
its spectrum, with exceptions allowed at torsion reciprocals.
If both centers are nontrivial weights and kill both subgroups,
their ratio has finite order. -/
theorem isOfFinOrder_div_of_reciprocal_weights
    (hf : {x : G →* Kˣ | Nontrivial (normalCharacterSpace D x)}.Finite)
    (haD : ∀ x : D, a x = 1) (haE : ∀ x : E, a x = 1) (ha : a ≠ 1)
    (hbD : ∀ x : D, b x = 1) (hbE : ∀ x : E, b x = 1) (hb : b ≠ 1)
    (na : Nontrivial (normalCharacterSpace D a))
    (nb : Nontrivial (normalCharacterSpace E b))
    (ra : ∀ x : G →* Kˣ, Nontrivial (normalCharacterSpace D x) →
      ¬IsOfFinOrder (a / x) → Nontrivial (normalCharacterSpace D (a / x)))
    (rb : ∀ x : G →* Kˣ, Nontrivial (normalCharacterSpace E x) →
      ¬IsOfFinOrder (b / x) → Nontrivial (normalCharacterSpace E (b / x))) :
    IsOfFinOrder (a / b) := by
  let S := {x : G →* Kˣ | x ≠ 1 ∧ (∀ u : D, x u = 1) ∧ (∀ v : E, x v = 1) ∧
    Nontrivial (normalCharacterSpace D x)}
  have hs : S.Finite := hf.subset fun _ h ↦ h.2.2.2
  have hsa : a ∈ S := ⟨ha, haD, haE, na⟩
  have hsb : b ∈ S := ⟨hb, hbD, hbE,
    (nontrivial_normalCharacterSpace_iff hD hE hbD hbE hb).mpr nb⟩
  apply isOfFinOrder_div_of_reflections hs hsa hsb
  · rintro x ⟨_, hxD, hxE, nx⟩ hne
    refine ⟨fun h ↦ hne (h.symm ▸ IsOfFinOrder.one), ?_, ?_, ra x nx hne⟩
    · intro u
      rw [MonoidHom.div_apply, haD u, hxD u, div_one]
    · intro v
      rw [MonoidHom.div_apply, haE v, hxE v, div_one]
  rintro x ⟨hx, hxD, hxE, nx⟩ hne
  have hn : b / x ≠ 1 := fun h ↦ hne (h.symm ▸ IsOfFinOrder.one)
  have hd (u : D) : (b / x) u = 1 := by
    rw [MonoidHom.div_apply, hbD u, hxD u, div_one]
  have he (v : E) : (b / x) v = 1 := by
    rw [MonoidHom.div_apply, hbE v, hxE v, div_one]
  refine ⟨hn, hd, he, (nontrivial_normalCharacterSpace_iff hD hE hd he hn).mpr ?_⟩
  exact rb x ((nontrivial_normalCharacterSpace_iff hD hE hxD hxE hx).mp nx) hne

end ProCGroups.Abelian
