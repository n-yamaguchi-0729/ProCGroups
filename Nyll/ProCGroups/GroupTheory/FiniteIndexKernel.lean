/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Index

/-! # Detecting finite kernels on a finite-index image -/

public section

namespace MonoidHom

/-- If the image of `i` has finite index and the composite with `p` has
finite kernel, then `p` has finite kernel. The intersection with the
image is itself the image of the smaller kernel. -/
theorem finite_ker_of_finiteIndex_range {A B C : Type*} [Group A] [Group B] [Group C]
    (p : B →* C) (i : A →* B) (hi : i.range.FiniteIndex)
    (hf : Finite (p.comp i).ker) : Finite p.ker := by
  let H := i.range.subgroupOf p.ker
  let q : (p.comp i).ker → H :=
    fun a ↦ ⟨⟨i a.val, a.property⟩, ⟨a.val, rfl⟩⟩
  refine (Subgroup.finite_iff_finite_and_finiteIndex H).2 ⟨Finite.of_surjective q ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := b.property
    have he : (p.comp i) a = 1 := (congrArg p ha).trans b.val.property
    exact ⟨⟨a, he⟩, Subtype.ext (Subtype.ext ha)⟩
  · exact Subgroup.instFiniteIndex_subgroupOf _ _

end MonoidHom
