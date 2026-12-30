/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups

/-! # Extending a quotient to the ambient group of a dense image -/

public section

namespace ProCGroups.Abelian

variable {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] {ρ : A →+ B} {H : AddSubgroup A}

/-- The quotient mapping extends canonically whenever the given kernel
is the exact preimage of an open subgroup. -/
theorem Corresponds.exists_quotient [TopologicalSpace (A ⧸ H)]
    (h : Corresponds ρ H) (hd : DenseRange ρ) :
    ∃ ψ : B →+ (A ⧸ H), Continuous ψ ∧ Function.Surjective ψ ∧
      ψ.comp ρ = QuotientAddGroup.mk' H := by
  obtain ⟨V, hv, _⟩ := h.1
  let q := QuotientAddGroup.mk' V.toAddSubgroup
  have := QuotientAddGroup.discreteTopology V.isOpen
  have hc : Continuous q := QuotientAddGroup.continuous_mk
  have hk : H = (q.comp ρ).ker := by
    ext a
    rw [← hv]
    exact (QuotientAddGroup.eq_zero_iff (N := V.toAddSubgroup) (ρ a)).symm
  have hs : Function.Surjective (q.comp ρ) := by
    intro b
    obtain ⟨b', rfl⟩ := QuotientAddGroup.mk'_surjective V.toAddSubgroup b
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (show Dense (Set.range ρ) from hd).exists_mem_open
      ((isOpen_discrete {q b'}).preimage hc) ⟨b', rfl⟩
    exact ⟨a, ha⟩
  let e := QuotientAddGroup.liftEquiv H (φ := q.comp ρ) hs hk
  refine ⟨e.symm.toAddMonoidHom.comp q, (continuous_of_discreteTopology (f := e.symm)).comp hc,
    e.symm.surjective.comp (QuotientAddGroup.mk'_surjective _), ?_⟩
  exact AddMonoidHom.ext fun a ↦ e.symm_apply_apply (QuotientAddGroup.mk' H a)

variable [AddCommGroup T] [TopologicalSpace T]

/-- A continuous ambient character with prescribed values on the
dense image is unique. -/
theorem Corresponds.existsUnique_extension [T2Space T]
    (φ : A →+ T) [TopologicalSpace (A ⧸ φ.ker)] [DiscreteTopology (A ⧸ φ.ker)]
    (h : Corresponds ρ φ.ker) (hd : DenseRange ρ) :
    ∃! ψ : B →+ T, Continuous ψ ∧ ψ.comp ρ = φ := by
  obtain ⟨q, hq, _, he⟩ := h.exists_quotient hd
  let u := QuotientAddGroup.kerLift φ
  have hu : Continuous u := continuous_of_discreteTopology
  have hm : (u.comp q).comp ρ = φ := by rw [AddMonoidHom.comp_assoc, he]; rfl
  refine ⟨u.comp q, ⟨hu.comp hq, hm⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  exact DFunLike.coe_injective (hd.equalizer hv (hu.comp hq)
    (congrArg DFunLike.coe (hv'.trans hm.symm)))

end ProCGroups.Abelian
