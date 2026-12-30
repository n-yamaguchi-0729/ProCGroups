/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Mathlib.GroupTheory.Torsion

/-! # Torsion-free characters through compact quotients -/

public section

universe u

open Function

namespace ProCGroups.Abelian

variable {G : Type u} {H A : Type*}
    [Group G] [Group H] [CommGroup A] [TopologicalSpace G]
    [TopologicalSpace H] [TopologicalSpace A] [CompactSpace G] [T2Space H] [T1Space A]
    [IsTopologicalGroup H]

/-- A character into a torsion-free abelian group factoring through
a quotient vanishes on every element of finite order in the
topological abelianization of that quotient. -/
theorem character_eq_one_of_quotient_torsion [IsMulTorsionFree A]
    (f : G →ₜ* H) (hf : Surjective f) (χ : G →ₜ* A)
    (h : f.toMonoidHom.ker ≤ χ.toMonoidHom.ker) (x : G)
    (hx : IsOfFinOrder (TopologicalAbelianization.mk H (f x))) : χ x = 1 := by
  let r := f.toMonoidHom.liftOfSurjective hf ⟨χ.toMonoidHom, h⟩
  have hr (g : G) : r (f g) = χ g := f.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ g
  have hc : Continuous r :=
    (f.continuous.isClosedMap.isQuotientMap f.continuous hf).continuous_iff.mpr
      (χ.continuous.congr fun g ↦ (hr g).symm)
  let q : H →ₜ* A := ⟨r, hc⟩
  rw [← hr x]
  exact ((TopologicalAbelianization.lift q).toMonoidHom.isOfFinOrder hx).eq_one'

end ProCGroups.Abelian
