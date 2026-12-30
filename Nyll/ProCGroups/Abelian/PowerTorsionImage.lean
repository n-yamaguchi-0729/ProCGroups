/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.FinitePowerComparison

/-! # Power torsion in the image of an injective profinite endomorphism -/

public section

universe u

open Function ProCGroups.ProC.OpenNormalSubgroup

namespace ProCGroups.Abelian

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A]

omit [IsTopologicalGroup A] [CompactSpace A] in
/-- A uniform bound on torsion in finite quotients is attained
at a single finite quotient. -/
theorem exists_quotient_max_pow_ker (n : ℕ) (N : ℕ)
    (h : ∀ V : OpenNormalSubgroup A,
      Nat.card (powMonoidHom (α := A ⧸ V.toSubgroup) n).ker ≤ N) :
    ∃ U : OpenNormalSubgroup A, ∀ V : OpenNormalSubgroup A,
      Nat.card (powMonoidHom (α := A ⧸ V.toSubgroup) n).ker ≤
        Nat.card (powMonoidHom (α := A ⧸ U.toSubgroup) n).ker := by
  let c := fun V : OpenNormalSubgroup A ↦
    Nat.card (powMonoidHom (α := A ⧸ V.toSubgroup) n).ker
  have hb : BddAbove (Set.range c) := ⟨N, by rintro _ ⟨V, rfl⟩; exact h V⟩
  obtain ⟨U, hU⟩ := Nat.sSup_mem (show (Set.range c).Nonempty from ⟨c ⊤, ⊤, rfl⟩) hb
  exact ⟨U, fun V ↦ (le_csSup hb (Set.mem_range_self V)).trans_eq hU.symm⟩

variable [TotallyDisconnectedSpace A] [T2Space A]

/-- For an injective continuous endomorphism of a profinite
abelian group of bounded power rank, all sufficiently fine finite
quotients have their power torsion in its image. -/
theorem exists_open_pow_ker_le_map (n : ℕ) (N : ℕ)
    (h : ∀ V : OpenNormalSubgroup A,
      Nat.card (powMonoidHom (α := A ⧸ V.toSubgroup) n).ker ≤ N)
    (f : A →ₜ* A) (hf : Injective f) :
    ∃ W : OpenNormalSubgroup A, ∀ V : OpenNormalSubgroup A, V ≤ W →
      ∀ x : A, x ^ n ∈ V → ∃ y, quotientProj V (f y) = quotientProj V x := by
  obtain ⟨U, hU⟩ := exists_quotient_max_pow_ker n N h
  have h1 : (1 : A) ∈ (f '' (U : Set A)ᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx ((hf (he.trans (map_one f).symm)).symm ▸ U.one_mem)
  obtain ⟨W, hW⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one
    (f.continuous.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl h1
  refine ⟨W, ?_⟩
  intro V hV x hx
  let a := ((quotientProj V).comp f).toMonoidHom
  let b := a.rangeRestrict
  let c := (quotientProj U).toMonoidHom
  have hb : b.ker ≤ c.ker := by
    intro y hy
    have hv : f y ∈ V := quotientProj_eq_one_iff.mp
      (congrArg Subtype.val (show b y = 1 from hy))
    apply quotientProj_eq_one_iff.mpr
    exact Classical.byContradiction fun hu ↦ hW (hV hv) ⟨y, hu, rfl⟩
  let q := b.liftOfSurjective a.rangeRestrict_surjective ⟨c, hb⟩
  have hq : Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := quotientProj_surjective U z
    exact ⟨b y, b.liftOfRightInverse_comp_apply _ _ _ y⟩
  have he : quotientProj V x ^ n = 1 := by
    rw [← map_pow]
    exact quotientProj_eq_one_iff.mpr hx
  exact mem_of_pow_eq_one_of_surjective n a.range q hq (hU V) _ he

end ProCGroups.Abelian
