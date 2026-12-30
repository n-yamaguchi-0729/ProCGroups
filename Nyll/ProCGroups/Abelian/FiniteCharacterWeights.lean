/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Finiteness of weights on a finite-dimensional space of characters -/

public section

universe u v

open Function

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (D : Subgroup G) [D.Normal]

/-- Distinct weights of nonzero eigencharacters give linearly
independent functions on the subgroup. -/
theorem linearIndependent_normalCharacters
    {ι : Type*} (a : ι → G →* Kˣ) (ha : Injective a)
    (f : ∀ i, normalCharacterSpace D (a i)) (hf : ∀ i, f i ≠ 0) :
    LinearIndependent K (fun i ↦ (f i).val) := by
  let b : ι → G →* K := fun i ↦ (Units.coeHom K).comp (a i)
  have hb : Injective b := by
    intro i j h
    apply ha
    exact MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun h g)
  have hi := (linearIndependent_monoidHom G K).comp b hb
  apply linearIndependent_iff'.mpr
  intro s c hc i hsi
  by_contra hne
  apply hf i
  apply Subtype.ext
  funext x
  have hsum : ∑ j ∈ s, (c j * (f j).val x) • (b j : G → K) = 0 := by
    funext g
    have he := congrFun hc (MulAut.conjNormal g x)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      normalCharacterSpace.conj] at he ⊢
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j _
    change c j * (f j).val x * (a j g : K) = _
    rw [mul_assoc, mul_comm ((f j).val x)]
  have hz := linearIndependent_iff'.mp hi s _ hsum i hsi
  exact (mul_eq_zero.mp hz).resolve_left hne

/-- When all eigencharacters lie in a finite-dimensional function
space there are only finitely many possible weights. -/
theorem finite_normalCharacter_weights
    (V : Submodule K (D → K)) [Module.Finite K V]
    (hV : ∀ a : G →* Kˣ, normalCharacterSpace D a ≤ V) :
    {a : G →* Kˣ | Nontrivial (normalCharacterSpace D a)}.Finite := by
  let S := {a : G →* Kˣ | Nontrivial (normalCharacterSpace D a)}
  have he (a : S) : ∃ f : normalCharacterSpace D a.val, f ≠ 0 := by
    have : Nontrivial (normalCharacterSpace D a.val) := a.property
    exact exists_ne 0
  choose f hf using he
  let v : S → V := fun a ↦ ⟨(f a).val, hV a.val (f a).property⟩
  have hi : LinearIndependent K v :=
    LinearIndependent.of_comp V.subtype
      (linearIndependent_normalCharacters D (fun a : S ↦ a.val) Subtype.val_injective f hf)
  exact Set.finite_coe_iff.mp hi.finite

end ProCGroups.Abelian
