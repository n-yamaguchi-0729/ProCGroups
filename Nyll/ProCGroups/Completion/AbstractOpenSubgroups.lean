/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Completion.AbstractHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Finite-index subgroups via an abelian profinite completion -/

@[expose] public section

noncomputable section

open LocalClassFieldTheory

namespace ProCGroups.Abelian

variable {A G : Type*} [AddCommGroup A] [CommGroup G] [TopologicalSpace G]

local notation "η" => abstractProfiniteCompletionMapMonoidHom (Multiplicative A)

variable (e : AbstractProfiniteCompletion (Multiplicative A) ≃ₜ* G)
    (N : AddSubgroup A) [Finite (A ⧸ N)]

/-- The finite discrete quotient attached to a subgroup of the original
group. Only the target of the completion is topologized. -/
def quotientOfCompletion :
    let _ : TopologicalSpace (Multiplicative (A ⧸ N)) := ⊥
    G →ₜ* Multiplicative (A ⧸ N) := by
  let : TopologicalSpace (Multiplicative (A ⧸ N)) := ⊥
  have : DiscreteTopology (Multiplicative (A ⧸ N)) := ⟨rfl⟩
  have : Finite (Multiplicative (A ⧸ N)) :=
    Finite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  have : CompactSpace (Multiplicative (A ⧸ N)) := ⟨Set.finite_univ.isCompact⟩
  let f := abstractCompletionHom (QuotientAddGroup.mk' N).toMultiplicative
  exact ⟨f.toMonoidHom.comp e.symm.toMonoidHom, f.continuous.comp e.symm.continuous⟩

/-- Compute the quotient map on the original group. -/
theorem quotientOfCompletion_apply (a : A) :
    quotientOfCompletion e N (e (η (Multiplicative.ofAdd a))) =
      Multiplicative.ofAdd (QuotientAddGroup.mk' N a) := by
  let : TopologicalSpace (Multiplicative (A ⧸ N)) := ⊥
  have : DiscreteTopology (Multiplicative (A ⧸ N)) := ⟨rfl⟩
  have : Finite (Multiplicative (A ⧸ N)) :=
    Finite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  have : CompactSpace (Multiplicative (A ⧸ N)) := ⟨Set.finite_univ.isCompact⟩
  change abstractCompletionHom (QuotientAddGroup.mk' N).toMultiplicative
    (e.symm (e (η (Multiplicative.ofAdd a)))) = _
  rw [e.symm_apply_apply, abstractCompletionHom_apply]
  rfl

/-- The extension to the completion remains onto. -/
theorem quotientOfCompletion_surjective : Function.Surjective (quotientOfCompletion e N) := by
  intro y
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective N y.toAdd
  exact ⟨_, (quotientOfCompletion_apply e N a).trans (congrArg Multiplicative.ofAdd ha)⟩

variable [IsTopologicalGroup G] [CompactSpace G] (ρ : A →+ Additive G)
    (hd : DenseRange ρ.toMultiplicativeLeft)
    (he : ∀ a, e (abstractProfiniteCompletionMapMonoidHom
      (Multiplicative A) (Multiplicative.ofAdd a)) = (ρ a).toMul)

/-- The preimage of an open subgroup of a compact abelian group has finite index. -/
def openPreimage (U : OpenSubgroup G) : {S : AddSubgroup A // Finite (A ⧸ S)} :=
  let f := (QuotientGroup.mk' U.toSubgroup).toAdditive.comp ρ
  have : Finite (Additive (G ⧸ U.toSubgroup)) :=
    Finite.of_injective Additive.toMul Additive.toMul.injective
  ⟨f.ker, Finite.of_injective _ (QuotientAddGroup.kerLift_injective f)⟩

/-- Membership in the preimage is ordinary membership of the image. -/
theorem mem_openPreimage (U : OpenSubgroup G) (a : A) :
    a ∈ (openPreimage ρ U).val ↔ (ρ a).toMul ∈ U :=
  QuotientGroup.eq_one_iff (N := U.toSubgroup) (ρ a).toMul

include hd in
/-- A dense subgroup detects inclusion of open subgroups. -/
theorem openPreimage_le_iff (U V : OpenSubgroup G) :
    openPreimage ρ U ≤ openPreimage ρ V ↔ U ≤ V := by
  constructor
  · intro h g
    apply hd.induction_on (p := fun t ↦ t ∈ U → t ∈ V) g
    · exact isClosed_imp U.isOpen V.isClosed
    · intro a ha
      exact (mem_openPreimage ρ V a.toAdd).mp (h ((mem_openPreimage ρ U a.toAdd).mpr ha))
  · intro h a ha
    exact (mem_openPreimage ρ V a).mpr (h ((mem_openPreimage ρ U a).mp ha))

include he in
/-- Every finite-index subgroup is pulled back from an open subgroup. -/
theorem openPreimage_surjective : Function.Surjective (openPreimage ρ) := by
  rintro ⟨S, hS⟩
  let : TopologicalSpace (Multiplicative (A ⧸ S)) := ⊥
  have : DiscreteTopology (Multiplicative (A ⧸ S)) := ⟨rfl⟩
  let q := quotientOfCompletion e S
  let U : OpenSubgroup G :=
    ⟨q.toMonoidHom.ker,
      (isOpen_discrete ({1} : Set (Multiplicative (A ⧸ S)))).preimage q.continuous⟩
  refine ⟨U, Subtype.ext (AddSubgroup.ext fun a ↦ ?_)⟩
  rw [mem_openPreimage, ← he]
  change quotientOfCompletion e S (e (η (Multiplicative.ofAdd a))) = 1 ↔ a ∈ S
  rw [quotientOfCompletion_apply]
  exact QuotientAddGroup.eq_zero_iff a

/-- Open subgroups of an abelian profinite completion correspond,
in inclusion order, to all finite-index subgroups of the original group. -/
def openPreimageOrderIso (hd : DenseRange ρ.toMultiplicativeLeft)
    (he : ∀ a, e (η (Multiplicative.ofAdd a)) = (ρ a).toMul) :
    OpenSubgroup G ≃o {S : AddSubgroup A // Finite (A ⧸ S)} := by
  refine OrderIso.ofBijective (openPreimage ρ) ⟨?_, openPreimage_surjective e ρ he⟩
    (openPreimage_le_iff ρ hd)
  exact fun U V h ↦ le_antisymm ((openPreimage_le_iff ρ hd U V).mp h.le)
    ((openPreimage_le_iff ρ hd V U).mp h.ge)

end ProCGroups.Abelian
