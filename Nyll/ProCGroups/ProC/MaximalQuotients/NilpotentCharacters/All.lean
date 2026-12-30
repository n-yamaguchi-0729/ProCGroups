/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.ArithmeticKernel
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.CharacterBounds
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.Generation
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.MaximalQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.SylowDetection
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.SylowGeneration

/-!
# Uniform bounds on prime characters and pronilpotent generation

The generator bound for a pronilpotent group can be read from
continuous prime characters. The same counts on the original group
detect the generator bound on its maximal pronilpotent quotient, and
give finite generation for geometric kernels after arithmetic reduction.
-/
