/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPKernel
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # The arithmetic quotient with the whole primary geometric abelianization -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (p : ℕ) [Fact p.Prime]

/-- Embed the kernel of the maximal abelian pro-p quotient of the geometric
group in the original arithmetic group. -/
def arithmeticPrimaryKernel (D : Subgroup P) :=
  (AbelianProPQuotient.kernel p D).map D.subtype

/-- Conjugation in the original group preserves the primary geometric kernel. -/
instance arithmeticPrimaryKernel_normal (D : Subgroup P) [D.Normal] [CompactSpace D] :
    (arithmeticPrimaryKernel p D).Normal := by
  refine ⟨?_⟩
  rintro x ⟨d, hd, rfl⟩ g
  let e := Subgroup.conjNormalContinuousMulEquiv D g
  let f := ContinuousMonoidHom.toContinuousMonoidHom e
  refine ⟨e d, AbelianProPQuotient.map_kernel_le p f ⟨d, hd, rfl⟩, rfl⟩

/-- The geometric kernel projects to its full abelian pro-p quotient
while the arithmetic marking is retained. -/
abbrev ArithmeticPrimaryQuotient (D : Subgroup P) [D.Normal] [CompactSpace D] :=
  P ⧸ arithmeticPrimaryKernel p D

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker]

/-- The original projection to the arithmetic primary quotient. -/
def arithmeticPrimaryMk (D : Subgroup P) [D.Normal] [CompactSpace D] :
    P →ₜ* ArithmeticPrimaryQuotient p D :=
  ⟨QuotientGroup.mk' (arithmeticPrimaryKernel p D), QuotientGroup.continuous_mk⟩

/-- The projection to the original arithmetic base on the primary quotient. -/
def arithmeticPrimaryProjection : ArithmeticPrimaryQuotient p π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ (arithmeticPrimaryKernel p π.toMonoidHom.ker) π (by
    rintro x ⟨d, _, rfl⟩
    exact d.property)

variable (f : P →ₜ* Q) (hf : Function.Surjective f) (hbase : ∀ x, ρ (f x) = π x)

/-- The literal induced map of geometric kernels of a marked arithmetic map. -/
def arithmeticPrimaryGeometricMap : π.toMonoidHom.ker →ₜ* ρ.toMonoidHom.ker where
  toFun x := ⟨f x.val, (hbase x.val).trans x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

/-- A marked arithmetic homomorphism induces a continuous homomorphism
on the quotients retaining the primary geometric abelianization. -/
def arithmeticPrimaryMap : ArithmeticPrimaryQuotient p π.toMonoidHom.ker →ₜ*
    ArithmeticPrimaryQuotient p ρ.toMonoidHom.ker :=
  QuotientGroup.mapContinuousMonoidHom f (by
    rintro x ⟨d, hd, rfl⟩
    let a := arithmeticPrimaryGeometricMap π ρ f hbase
    exact ⟨a d, AbelianProPQuotient.map_kernel_le p a ⟨d, hd, rfl⟩, rfl⟩)

/-- The induced homomorphism compares representatives by the original map. -/
theorem arithmeticPrimaryMap_apply_mk (x : P) :
    arithmeticPrimaryMap p π ρ f hbase (arithmeticPrimaryMk p π.toMonoidHom.ker x) =
      arithmeticPrimaryMk p ρ.toMonoidHom.ker (f x) := rfl

section Composition

variable {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  (τ : S →ₜ* Γ) [CompactSpace τ.toMonoidHom.ker]
  (g : Q →ₜ* S) (hg : ∀ y, τ (g y) = ρ y)

/-- Inclusions and marked comparisons commute after passage to the
arithmetic primary quotients, by evaluating on the same representatives. -/
theorem arithmeticPrimaryMap_comp :
    (arithmeticPrimaryMap p ρ τ g hg).comp (arithmeticPrimaryMap p π ρ f hbase) =
      arithmeticPrimaryMap p π τ (g.comp f) (fun x => (hg (f x)).trans (hbase x)) := by
  apply ContinuousMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p π.toMonoidHom.ker) q
  rfl

end Composition

include hf in
omit [IsTopologicalGroup P] [IsTopologicalGroup Q]
  [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker] in
/-- A surjective marked map is surjective on the original geometric kernels. -/
theorem arithmeticPrimaryGeometricMap_surjective :
    Function.Surjective (arithmeticPrimaryGeometricMap π ρ f hbase) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  have hx' : π x = 1 := (hbase x).symm.trans ((congrArg ρ hx).trans y.property)
  exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩

include hf in
omit [CompactSpace ρ.toMonoidHom.ker] in
/-- An arithmetic surjection retaining the source primary geometric
abelianization maps its embedded primary kernel onto the target kernel. -/
theorem arithmeticPrimaryKernel_map_eq
    (hinj : Function.Injective
      (AbelianProPQuotient.map p (arithmeticPrimaryGeometricMap π ρ f hbase))) :
    (arithmeticPrimaryKernel p π.toMonoidHom.ker).map f.toMonoidHom =
      arithmeticPrimaryKernel p ρ.toMonoidHom.ker := by
  let a := arithmeticPrimaryGeometricMap π ρ f hbase
  let A := AbelianProPQuotient.map p a
  ext y
  constructor
  · rintro ⟨x, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨a d, AbelianProPQuotient.map_kernel_le p a ⟨d, hd, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨v, rfl⟩ := arithmeticPrimaryGeometricMap_surjective π ρ f hf hbase d
    have hv : AbelianProPQuotient.mk p π.toMonoidHom.ker v = 1 := by
      apply hinj
      exact ((AbelianProPQuotient.map_apply_mk p a v).trans
        ((AbelianProPQuotient.mem_kernel p _).mp hd)).trans (map_one A).symm
    exact ⟨v.val, ⟨v, hv, rfl⟩, rfl⟩

omit [CompactSpace ρ.toMonoidHom.ker] in
/-- Injectivity on the actual geometric primary abelianizations shows that
the marked quotient kills only elements in the embedded primary kernel. -/
theorem ker_le_arithmeticPrimaryKernel_of_injective_geometricMap
    (hinj : Function.Injective
      (AbelianProPQuotient.map p (arithmeticPrimaryGeometricMap π ρ f hbase))) :
    f.toMonoidHom.ker ≤ arithmeticPrimaryKernel p π.toMonoidHom.ker := by
  intro x hx
  have hfx : f x = 1 := hx
  have hπx : π x = 1 := (hbase x).symm.trans ((congrArg ρ hfx).trans (map_one ρ))
  let d : π.toMonoidHom.ker := ⟨x, hπx⟩
  let a := arithmeticPrimaryGeometricMap π ρ f hbase
  let A := AbelianProPQuotient.map p a
  have had : a d = 1 := Subtype.ext hfx
  have hd : AbelianProPQuotient.mk p π.toMonoidHom.ker d = 1 := by
    apply hinj
    change A (AbelianProPQuotient.mk p π.toMonoidHom.ker d) = A 1
    rw [AbelianProPQuotient.map_apply_mk, had, map_one, map_one]
  exact ⟨d, (AbelianProPQuotient.mem_kernel p _).mpr hd, rfl⟩

variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] [T2Space Q]

/-- The marked primary quotient is retained by a surjection that only
kills elements in the embedded primary kernel. -/
def retainedArithmeticPrimaryEquiv
    (hker : f.toMonoidHom.ker ≤ arithmeticPrimaryKernel p π.toMonoidHom.ker) :
    ArithmeticPrimaryQuotient p π.toMonoidHom.ker ≃ₜ*
      ArithmeticPrimaryQuotient p ρ.toMonoidHom.ker := by
  let a := arithmeticPrimaryGeometricMap π ρ f hbase
  have ha : Function.Surjective a := arithmeticPrimaryGeometricMap_surjective π ρ f hf hbase
  have hsub : a.toMonoidHom.ker ≤ AbelianProPQuotient.kernel p π.toMonoidHom.ker := by
    intro d hd
    have hd' : f d.val = 1 := congrArg Subtype.val (show a d = 1 from hd)
    obtain ⟨y, hy, hdy⟩ := hker hd'
    exact (Subtype.ext hdy : y = d) ▸ hy
  have hinj : Function.Injective (AbelianProPQuotient.map p a) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [AbelianProPQuotient.ker_map_of_surjective p a ha]
    apply bot_unique
    rintro z ⟨d, hd, rfl⟩
    exact (Subgroup.mem_bot).mpr ((AbelianProPQuotient.mem_kernel p _).mp (hsub hd))
  have : IsClosed (arithmeticPrimaryKernel p ρ.toMonoidHom.ker : Set Q) :=
    (AbelianProPQuotient.kernel_isClosed p ρ.toMonoidHom.ker).isCompact.image
      continuous_subtype_val |>.isClosed
  exact QuotientGroup.mapContinuousMulEquivOfSurjective f hf
    (arithmeticPrimaryKernel_map_eq p π ρ f hf hbase hinj) hker

/-- The retained comparison sends primary classes to the classes of their
actual arithmetic images. -/
theorem retainedArithmeticPrimaryEquiv_apply_mk
    (hker : f.toMonoidHom.ker ≤ arithmeticPrimaryKernel p π.toMonoidHom.ker)
    (a : P) :
    retainedArithmeticPrimaryEquiv p π ρ f hf hbase hker
        (arithmeticPrimaryMk p π.toMonoidHom.ker a) =
      arithmeticPrimaryMk p ρ.toMonoidHom.ker (f a) := rfl

/-- The retained equivalence is the functorial primary map induced by the
same marked homomorphism. -/
theorem retainedArithmeticPrimaryEquiv_toContinuousMonoidHom
    (hker : f.toMonoidHom.ker ≤ arithmeticPrimaryKernel p π.toMonoidHom.ker) :
    ContinuousMonoidHom.toContinuousMonoidHom
        (retainedArithmeticPrimaryEquiv p π ρ f hf hbase hker) =
      arithmeticPrimaryMap p π ρ f hbase := by
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p π.toMonoidHom.ker) a
  rfl

/-- The retained primary quotients are compared over the original base. -/
theorem retainedArithmeticPrimaryEquiv_over_base
    (hker : f.toMonoidHom.ker ≤ arithmeticPrimaryKernel p π.toMonoidHom.ker)
    (a : ArithmeticPrimaryQuotient p π.toMonoidHom.ker) :
    arithmeticPrimaryProjection p ρ (retainedArithmeticPrimaryEquiv p π ρ f hf hbase hker a) =
      arithmeticPrimaryProjection p π a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p π.toMonoidHom.ker) a
  exact hbase x


section Square

variable {A A' B B' : Type u}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group A'] [TopologicalSpace A'] [IsTopologicalGroup A']
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Group B'] [TopologicalSpace B'] [IsTopologicalGroup B']
  (a : A →ₜ* Γ) (a' : A' →ₜ* Γ) (b : B →ₜ* Γ) (b' : B' →ₜ* Γ)
  [CompactSpace a.toMonoidHom.ker] [CompactSpace a'.toMonoidHom.ker]
  [CompactSpace b.toMonoidHom.ker] [CompactSpace b'.toMonoidHom.ker]
  (i : A →ₜ* B) (i' : A' →ₜ* B') (F : A →ₜ* A') (G : B →ₜ* B')
  (hi : ∀ x, b (i x) = a x) (hi' : ∀ x, b' (i' x) = a' x)
  (hF : ∀ x, a' (F x) = a x) (hG : ∀ x, b' (G x) = b x)

/-- A commuting square of marked maps induces a commuting square of the
actual arithmetic primary quotients. -/
theorem arithmeticPrimaryMap_square (h : ∀ x, G (i x) = i' (F x)) :
    (arithmeticPrimaryMap p b b' G hG).comp (arithmeticPrimaryMap p a b i hi) =
      (arithmeticPrimaryMap p a' b' i' hi').comp (arithmeticPrimaryMap p a a' F hF) := by
  apply ContinuousMonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p a.toMonoidHom.ker) q
  exact congrArg (arithmeticPrimaryMk p b'.toMonoidHom.ker) (h x)

end Square

section Congr

variable (e : P ≃ₜ* Q) (he : ∀ x, ρ (e x) = π x)

/-- An equivalence of marked arithmetic groups induces an equivalence of
their primary arithmetic quotients. -/
def arithmeticPrimaryCongr :
    ArithmeticPrimaryQuotient p π.toMonoidHom.ker ≃ₜ*
      ArithmeticPrimaryQuotient p ρ.toMonoidHom.ker :=
  retainedArithmeticPrimaryEquiv p π ρ (ContinuousMonoidHom.toContinuousMonoidHom e) e.surjective he
    (fun x hx => (e.injective ((show e x = 1 from hx).trans (map_one e).symm)).symm ▸
      (arithmeticPrimaryKernel p π.toMonoidHom.ker).one_mem)

/-- The induced equivalence is the quotient map on the original arithmetic
representatives. -/
theorem arithmeticPrimaryCongr_apply_mk (x : P) :
    arithmeticPrimaryCongr p π ρ e he (arithmeticPrimaryMk p π.toMonoidHom.ker x) =
      arithmeticPrimaryMk p ρ.toMonoidHom.ker (e x) := rfl

/-- The primary comparison retains the marking of every element. -/
theorem arithmeticPrimaryCongr_over_base (x : ArithmeticPrimaryQuotient p π.toMonoidHom.ker) :
    arithmeticPrimaryProjection p ρ (arithmeticPrimaryCongr p π ρ e he x) =
      arithmeticPrimaryProjection p π x :=
  retainedArithmeticPrimaryEquiv_over_base p π ρ
    (ContinuousMonoidHom.toContinuousMonoidHom e) e.surjective he _ x

end Congr

end ProCGroups.Abelian
