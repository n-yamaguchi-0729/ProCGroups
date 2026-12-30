/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.FieldExtensions.FiniteIntermediateFieldDegree
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# The intermediate fields over a finite field

Normality turns an abstract embedding into literal inclusion of the
subfields in the specified extension. Thus divisibility controls the
whole lattice of finite intermediate fields.
-/

@[expose] public section

namespace ProCGroups

variable {k Ω : Type*} [Field k] [Finite k] [Field Ω] [Algebra k Ω]

/-- Inclusion of two finite subextensions is equivalent to divisibility
of their degrees, even in an ambient field with transcendental elements. -/
theorem finiteSubfield_le_iff_degree_dvd (E L : IntermediateField k Ω)
    [FiniteDimensional k E] [FiniteDimensional k L] :
    E ≤ L ↔ Module.finrank k E ∣ Module.finrank k L := by
  refine ⟨IntermediateField.finrank_dvd_of_le_right, fun hd ↦ ?_⟩
  have : Finite E := Module.finite_of_finite k
  have : Finite L := Module.finite_of_finite k
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  intro x hx
  rw [← (L.val.comp f).fieldRange_of_normal] at hx
  obtain ⟨y, rfl⟩ := hx
  exact (f y).property

/-- Inside an algebraically closed overfield of a finite field there
is exactly one intermediate field of each positive degree. -/
theorem existsUnique_finiteSubfield (k Ω : Type*) [Field k] [Finite k]
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (n : ℕ) (hn : 0 < n) :
    ∃! E : IntermediateField k Ω, Module.finrank k E = n := by
  let := Fintype.ofFinite k
  have : NeZero n := ⟨hn.ne'⟩
  let E := LocalClassFieldTheory.finiteResidueGaloisIntermediateFieldIn k Ω n
  have he : Module.finrank k E = n :=
    LocalClassFieldTheory.finrank_finiteResidueGaloisIntermediateFieldIn k Ω n
  refine ⟨E.toIntermediateField, he, fun F hf ↦ ?_⟩
  have : FiniteDimensional k F := Module.finite_of_finrank_pos (hf.symm ▸ hn)
  refine le_antisymm ((finiteSubfield_le_iff_degree_dvd F E.toIntermediateField).mpr ?_)
    ((finiteSubfield_le_iff_degree_dvd E.toIntermediateField F).mpr ?_)
  · exact dvd_of_eq (hf.trans he.symm)
  · exact dvd_of_eq (he.trans hf.symm)

end ProCGroups
