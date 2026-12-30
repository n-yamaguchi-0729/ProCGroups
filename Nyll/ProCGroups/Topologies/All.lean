/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.CommonQuotient
public import Nyll.ProCGroups.Topologies.DenseSubgroupPullback
public import Nyll.ProCGroups.Topologies.FiniteQuotientLift
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.ContinuousQuotientEquiv
public import Nyll.ProCGroups.Topologies.PreimageRangeComparison
public import Nyll.ProCGroups.Topologies.FullSubgroupTopology.All
public import Nyll.ProCGroups.Topologies.OpenFiniteIndexSubgroup
import Nyll.ProCGroups.Topologies.OpenSubgroup
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.OpenSubgroupQuotientEquivalence
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Nyll.ProCGroups.Topologies.OpenActionKernel
public import Nyll.ProCGroups.Topologies.ArithmeticInnerCorrectionFiberTransport
public import Nyll.ProCGroups.Topologies.FixedFieldConjugatorStrictTransport
public import Nyll.ProCGroups.Topologies.ClosedNormalGeneratorRestriction
public import Nyll.ProCGroups.Topologies.MarkedEquivalenceTransport
public import Nyll.ProCGroups.Topologies.NormalizerConjugation
public import Nyll.ProCGroups.Topologies.RestrictedPreimageCharacters
public import Nyll.ProCGroups.Topologies.AdicRepresentations
public import Nyll.ProCGroups.Topologies.OpenMatrixCentralizer
public import Nyll.ProCGroups.Topologies.ProfiniteContinuousAutomorphisms
public import Nyll.ProCGroups.Topologies.ContinuousOuterCongr
public import Nyll.ProCGroups.Topologies.ContinuousOuterProfinite

/-!
# Topological-group infrastructure

This aggregate module exposes continuous homomorphisms and equivalences, conjugation, open and
characteristic subgroups, quotient maps, and full subgroup topologies.
-/
