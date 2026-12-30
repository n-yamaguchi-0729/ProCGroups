/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Right exactness of topological abelianization for discrete quotients -/

@[expose] public section

namespace ProCGroups.Abelian.TopologicalAbelianization

variable {K G H : Type*} [Group K] [Group G] [Group H]
    [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup K] [IsTopologicalGroup G] [DiscreteTopology H]

/-- The map to the abstract abelianization of a discrete target factors
through topological abelianization of the source. -/
def discreteTargetHom (q : G →ₜ* H) : TopologicalAbelianization G →* Group.Abelianization H := by
  let e : H →* Group.Abelianization H := Group.Abelianization.of
  let u := e.comp q.toMonoidHom
  have hu : IsClosed (u.ker : Set G) :=
    (isClosed_discrete (e.ker : Set H)).preimage q.continuous
  exact QuotientGroup.lift (Subgroup.closedCommutator G) u
    (Subgroup.topologicalClosure_minimal (s := commutator G) (t := u.ker)
      (Group.Abelianization.commutator_le_ker u) hu)

variable (f : K →ₜ* G) (q : G →ₜ* H)

@[simp]
theorem discreteTargetHom_mk (x : G) :
    discreteTargetHom q (mk G x) = Group.Abelianization.of (q x) :=
  rfl

/-- The image of the first arrow of an exact sequence is the kernel
of the second arrow after abelianization, provided the last group is
discrete and the last arrow surjects. -/
theorem range_map_eq_ker_discreteTargetHom (hq : Function.Surjective q)
    (hf : f.toMonoidHom.range = q.toMonoidHom.ker) :
    (map f).toMonoidHom.range = (discreteTargetHom q).ker := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨k, rfl⟩ := surjective_mk _ a
    have hk : f k ∈ q.toMonoidHom.ker := hf ▸ (show f k ∈ f.toMonoidHom.range from ⟨k, rfl⟩)
    change Group.Abelianization.of (q (f k)) = 1
    rw [show q (f k) = 1 from hk, map_one]
  · intro a ha
    obtain ⟨g, rfl⟩ := surjective_mk _ a
    have hg : Group.Abelianization.of g ∈ (Group.Abelianization.map q.toMonoidHom).ker := ha
    rw [← Group.Abelianization.map_ker_eq_ker_map q.toMonoidHom hq, ← hf] at hg
    obtain ⟨_, ⟨k, rfl⟩, he⟩ := hg
    exact ⟨mk K k, congrArg (Group.Abelianization.lift (mk G)) he⟩

/-- For a discrete quotient, the cokernel after topological abelianization
is the ordinary abelianization of the quotient group. -/
noncomputable def discreteCokernelEquiv (hq : Function.Surjective q)
    (hf : f.toMonoidHom.range = q.toMonoidHom.ker) :
    (TopologicalAbelianization G ⧸ (map f).toMonoidHom.range) ≃* Group.Abelianization H := by
  have hs : Function.Surjective (discreteTargetHom q) := by
    intro a
    obtain ⟨h, rfl⟩ := Group.Abelianization.surjective_of _ a
    obtain ⟨g, rfl⟩ := hq h
    exact ⟨mk G g, rfl⟩
  exact QuotientGroup.liftEquiv _ hs (range_map_eq_ker_discreteTargetHom f q hq hf)

@[simp]
theorem discreteCokernelEquiv_mk (hq : Function.Surjective q)
    (hf : f.toMonoidHom.range = q.toMonoidHom.ker) (x : G) :
    discreteCokernelEquiv f q hq hf (QuotientGroup.mk' _ (mk G x)) =
      Group.Abelianization.of (q x) :=
  rfl

end ProCGroups.Abelian.TopologicalAbelianization
