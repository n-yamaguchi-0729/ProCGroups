/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Embeddings.FiniteExtension

/-!
# Binary free products preserve closed embeddings

Testing against finite quotients detects injectivity on the
cartesian subgroup. The projection to the direct product then
detects triviality of the full kernel.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {Y : Type u} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {k : X →ₜ* P} {l : Y →ₜ* P} (hP : IsFreeProCProduct (C := C) k l)
    (f : A →ₜ* X) (g : B →ₜ* Y)
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)
    (hX : HasOpenNormalBasisInClass C X) (hY : HasOpenNormalBasisInClass C Y)

/-- Injections of pro-`C` factors induce an injection of cartesian
subgroups when the variety is extension-closed. -/
theorem injective_mapCartesian (hC : C.Variety) (he : C.ExtensionClosed)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (hF.mapCartesian hP f g hA hB hX hY) := by
  intro x y h
  have hK := hF.hasBasis_cartesianSubgroup hA hB hC.subgroupClosed
  apply hK.eq_of_forall_openNormalSubgroupInClass_quotient_eq
  intro U
  obtain ⟨p, hp⟩ := hF.exists_extension_mapCartesian hP f g hA hB hX hY
    hC he hf hg U.quotient_mem U.quotientProj
  exact (DFunLike.congr_fun hp x).symm.trans ((congrArg p h).trans (DFunLike.congr_fun hp y))

include hA hB hX hY

/-- **Ribes–Zalesskii, Corollary 9.1.7.** For an extension-closed
variety, the homomorphism of free pro-`C` products induced by
injective maps on the factors is itself injective. -/
theorem injective_mapFactors (hC : C.Variety) (he : C.ExtensionClosed)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (hF.mapFactors hP f g) := by
  apply (MonoidHom.ker_eq_bot_iff (hF.mapFactors hP f g).toMonoidHom).mp
  apply bot_unique
  intro z hz
  change hF.mapFactors hP f g z = 1 at hz
  have hm := (hF.mapFactors_mem_cartesianSubgroup_iff hP f g hA hB hX hY hf hg z).mp
    (hz.symm ▸ (hP.cartesianSubgroup hX hY).one_mem)
  let x : hF.cartesianSubgroup hA hB := ⟨z, hm⟩
  have hx : hF.mapCartesian hP f g hA hB hX hY x = 1 := Subtype.ext hz
  have h1 := (map_eq_one_iff _ (hF.injective_mapCartesian hP f g hA hB hX hY hC he hf hg)).mp hx
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)

/-- The induced map is a closed topological embedding. In particular
this applies to the inclusions of closed subgroups of both factors. -/
theorem isClosedEmbedding_mapFactors (hC : C.Variety) (he : C.ExtensionClosed)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Topology.IsClosedEmbedding (hF.mapFactors hP f g) :=
  (hF.mapFactors hP f g).continuous.isClosedEmbedding
    (hF.injective_mapFactors hP f g hA hB hX hY hC he hf hg)

end ProCGroups.FreeProducts.IsFreeProCProduct
