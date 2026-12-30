/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Inverse systems of discrete quotients of an abelian group -/

@[expose] public section

noncomputable section

namespace ProCGroups.InverseSystems

universe u v

variable {I : Type u} [Preorder I] {G : Type v} [AddCommGroup G]
    (L : I → AddSubgroup G) (h : Antitone L)

/-- The transition homomorphism induced by the identity on representatives. -/
def addQuotientMap (h : Antitone L) {i j : I} (hij : i ≤ j) : (G ⧸ L j) →+ (G ⧸ L i) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id G) (h hij)

@[simp]
theorem addQuotientMap_mk {i j : I} (hij : i ≤ j) (x : G) :
    addQuotientMap L h hij (QuotientAddGroup.mk' (L j) x) =
      QuotientAddGroup.mk' (L i) x := rfl

/-- An antitone family of subgroups gives a system of discrete quotient groups.
The source does not require a topology. -/
def discreteAddQuotientSystem (h : Antitone L) : InverseSystem (I := I) where
  X i := G ⧸ L i
  topologicalSpace _ := ⊥
  map hij := addQuotientMap L h hij
  continuous_map {i j} _ := by
    let : TopologicalSpace (G ⧸ L i) := ⊥
    let : TopologicalSpace (G ⧸ L j) := ⊥
    have : DiscreteTopology (G ⧸ L j) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  map_id i := by
    funext a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (L i) a
    rfl
  map_comp {i j k} hij hjk := by
    funext a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (L k) a
    rfl

instance (i : I) : AddCommGroup ((discreteAddQuotientSystem L h).X i) :=
  inferInstanceAs (AddCommGroup (G ⧸ L i))

instance : IsAddGroupSystem (discreteAddQuotientSystem L h) where
  map_zero hij := map_zero (addQuotientMap L h hij)
  map_add hij := map_add (addQuotientMap L h hij)
  map_neg hij := map_neg (addQuotientMap L h hij)

instance (i : I) : DiscreteTopology ((discreteAddQuotientSystem L h).X i) := ⟨rfl⟩

/-- The natural projection of the original group to a discrete stage. -/
def toDiscreteAddQuotient (h : Antitone L) (i : I) :
    G →+ (discreteAddQuotientSystem L h).X i := QuotientAddGroup.mk' (L i)

theorem toDiscreteAddQuotient_surjective (i : I) :
    Function.Surjective (toDiscreteAddQuotient L h i) :=
  QuotientAddGroup.mk'_surjective (L i)

@[simp]
theorem toDiscreteAddQuotient_eq_zero (i : I) (x : G) :
    toDiscreteAddQuotient L h i x = 0 ↔ x ∈ L i :=
  QuotientAddGroup.eq_zero_iff x

@[simp]
theorem map_toDiscreteAddQuotient {i j : I} (hij : i ≤ j) (x : G) :
    (discreteAddQuotientSystem L h).map hij (toDiscreteAddQuotient L h j x) =
      toDiscreteAddQuotient L h i x := rfl

theorem discreteAddQuotientSystem_surjective {i j : I} (hij : i ≤ j) :
    Function.Surjective ((discreteAddQuotientSystem L h).map hij) := by
  intro a
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (L i) a
  exact ⟨QuotientAddGroup.mk' (L j) x, rfl⟩

end ProCGroups.InverseSystems
