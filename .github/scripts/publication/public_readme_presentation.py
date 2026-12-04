"""Consistent reader-facing introductions and result hierarchy for public extracts.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
https://github.com/n-yamaguchi-0729
"""
import re

NYLL = '[NYLL](https://github.com/n-yamaguchi-0729/NYLL)'
GUIDES = 'https://n-yamaguchi-0729.github.io/NYLL/libraries/'
from ci_templates.generate_manifest import PUBLISHED_PAPER_ROOTS


# Published revisions can precede the move to the conjecture directories.
GENUS_ZERO_WEAK_ISOM_PATHS = (
    'Nyll/AnabelianGeometry/GrothendieckConjecture/Full/GenusZero/PuncturedCurves/GenusZeroWeakIsom.lean',
    'Nyll/AnabelianGeometry/GrothendieckConjecture/Full/GenusZero/GenusZeroWeakIsom.lean',
    'Nyll/AnabelianGeometry/WeightFiltration/GenusZeroNakamura.lean',
)

INTRODUCTIONS = {
    ('ProCGroups',): ('pro-c-groups',
        'Developed as part of {nyll}, this Lean library studies profinite and pro-C groups,\n'
        'from finite quotients and completions to free groups, Golod–Shafarevich criteria\n'
        'and completed Crowell sequences. The {guide} explains the main constructions\n'
        'and selected theorems, with links to their proofs.'),
    ('ClassFieldTheory',): ('class-field-theory',
        'Developed as part of {nyll}, this Lean library treats class field theory for\n'
        'nonarchimedean local fields, number fields and function fields over finite fields.\n'
        'The {guide} presents reciprocity, existence and the other selected results\n'
        'with their mathematical hypotheses and links to the formal proofs.'),
    ('SawinTotallyRealTowers',): ('sawin-totally-real-towers',
        'This Lean component of {nyll} develops Sawin’s theorem on totally real fields\n'
        'of unbounded degree and bounded root discriminant, together with Martinet’s\n'
        'corollary and Shafarevich’s relation-rank bound. The {guide} describes these\n'
        'three results and their relationship to the formalized benchmark statements.'),
    ('EtaleFundamentalGroups', 'EtaleCohomology'): (None,
        'These Lean libraries develop étale fundamental groups and étale cohomology within {nyll}. '
        'The Stacks Project inventory below links finite étale covers, Galois categories, comparison theorems '
        'and trace constructions to the corresponding formal statements.'),
    ('JacobianVarieties',): ('jacobian-varieties',
        'This Lean component of {nyll} develops generalized Jacobians of algebraic\n'
        'curves, with ordinary Jacobians as the zero-modulus case. It includes\n'
        'Abel–Jacobi maps, unique factorization through generalized Jacobians,\n'
        'torsion and cohomological comparisons. The {guide} explains the main results\n'
        'and their hypotheses.'),
    ('Papers',): (None,
        'This collection in {nyll} relates results from Naganori Yamaguchi’s papers to their Lean declarations. '
        'The tables below give the hypotheses and the available formal statements.'),
    ('AnabelianGeometry',): ('anabelian-geometry',
        'This Lean component of {nyll} studies the recovery of algebraic curves from\n'
        'their étale fundamental groups, with results on genus-zero reconstruction\n'
        'over finitely generated fields of characteristic zero, geometric slimness and explicit fundamental-group calculations.\n'
        'The {guide} presents the reconstruction theorems and geometric applications\n'
        'with links to their formal proofs.')}


def presentation(text, primary):
    """Rewrite the reviewed opening; keep source credits and mathematical hypotheses."""
    key = tuple(primary)
    if key not in INTRODUCTIONS:
        return text
    text = re.sub(r'<!-- nyll-publication:distribution:begin -->.*?'
                  r'<!-- nyll-publication:distribution:end -->\s*', '', text, flags=re.S)
    text = re.sub(r'^## Included sources\n.*?(?=^## |\Z)', '', text, flags=re.M | re.S)
    start = re.search(r'^## ', text, re.M)
    if not start:
        raise ValueError('Missing README sections')
    prefix, body = text[:start.start()], text[start.start():]
    title = prefix.splitlines()[0]
    if key == ('JacobianVarieties',):
        title = re.sub(r'^# (?:Generalized)?JacobianVarieties\b', '# Generalized Jacobians', title)
    badges = '\n'.join(line for line in prefix.splitlines() if line.startswith('[!['))
    slug, prose = INTRODUCTIONS[key]
    intro = prose.format(nyll=NYLL, guide=f'[mathematical guide]({GUIDES}{slug}/)')
    if key == ('JacobianVarieties',):
        intro += ('\n\nThe curve and Jacobian development builds substantially on\n'
                  '[Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem),\n'
                  'whose code is adapted and extended here. The original source credits\n'
                  'are retained in the files and in [NOTICE](NOTICE).')
    text = '\n\n'.join(part for part in (title, badges, intro) if part) + '\n\n' + body
    text = re.sub(r'Elaboration and linter options are shared in `lakefile.toml`:\n'
                  r'.*?Maintained sources do not override these options\.\n', '', text, flags=re.S)
    if key in {('ProCGroups',), ('ClassFieldTheory',)}:
        verification = (
            '[CI](.github/workflows/lean.yml) checks the import closure, builds with\n'
            'warnings as errors, audits declarations, and verifies proofs with NanoDa\n'
            'and the Lean kernel. The [public API contract](.github/verification/main-declarations.json)\n'
            'checks the named declarations and their source modules.\n\n')
        text = re.sub(r'(?<=## Verification\n)\n.*?(?=^## |\Z)',
                      '\n' + verification, text, flags=re.M | re.S)
    if key == ('SawinTotallyRealTowers',):
        verification = (
            'The accepted [Martinet and Shafarevich Lean Eval submissions]\n'
            '(https://github.com/leanprover/lean-eval-submissions/blob/main/results/n-yamaguchi-0729.json)\n'
            'and the [earlier Sawin proof]\n'
            '(https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/blob/'
            '3a455e1aa9140dbbe7b7d68f508392a69c86d0f4/Lean4/SawinTotallyRealTowers/SawinTotallyRealTower.lean#L31)\n'
            'concern earlier revisions.\n\n'
            '[CI](.github/workflows/lean.yml) builds the current import closure with warnings\n'
            'as errors and verifies proofs with NanoDa and the Lean kernel. It checks the\n'
            'Formal Conjectures and Martinet benchmark statements, and the public\n'
            'Shafarevich theorem. The latter has a different interface from the accepted\n'
            'submission. See the [verification notes](.github/verification/README.md)\n'
            'for the source audit and verification commands.\n\n')
        verification = verification.replace(']\n(', '](')
        text = re.sub(r'(?<=## Verification\n)\n.*?(?=^## |\Z)',
                      '\n' + verification, text, flags=re.M | re.S)

    if key == ('ProCGroups',):
        old = re.search(r'^The current library also includes finite and profinite abelian\n'
                        r'.*?from a topological generator and finite quotients of every positive order\.\n',
                        text, re.M | re.S)
        if old:
            rows = ('| [Pontryagin biduality](Nyll/ProCGroups/Abelian/ProfiniteBidual.lean) | '
                    'Biduality for finite and profinite abelian groups. |\n'
                    '| [Recognition of the profinite integers](Nyll/ProCGroups/Completion/ProfiniteIntegerRecognition.lean) | '
                    'A topological generator and finite quotients of every positive order '
                    'characterize the profinite integers. |\n')
            text = text[:old.start()].rstrip() + '\n' + rows + text[old.end():]
            text = text.replace('## Main results\n',
                'The [full Tate module](Nyll/ProCGroups/Abelian/FullTateModule.lean) is also\n'
                'constructed as an inverse limit of actual torsion subgroups.\n\n## Main results\n', 1)
    if key == ('JacobianVarieties',):
        text = text.replace('## Main results\n\nFor a smooth',
                            '## Main results\n\n### Zero modulus: ordinary Jacobians\n\nFor a smooth')
        text = text.replace('### Jacobians and curves\n', '### Zero modulus: ordinary Jacobians\n')
        text = re.sub(r'^#{2,3} Generalized Jacobians\n', '### General moduli and factorization\n', text, flags=re.M)
        text = text.replace('Import the Jacobian library and its required curve modules with:',
                            'Import the generalized Jacobian library with:')
        text = text.replace('For the Jacobian construction and its principal properties:',
                            'For the ordinary Jacobian construction and its principal properties:')
    if key == ('AnabelianGeometry',):
        arithmetic = re.search(r'^## Genus-zero arithmetic reconstruction\n(.*?)'
                               r'(?=^## |\Z)', text, re.M | re.S)
        if arithmetic:
            text = text[:arithmetic.start()] + text[arithmetic.end():]
            heading = '### Grothendieck’s conjecture for genus-zero curves over finitely generated fields\n'
            text = text.replace('## Main results\n', '## Main results\n\n' + heading +
                                arithmetic[1] + '### Geometric fundamental groups\n', 1)
        text = text.replace('The proofs realize open subgroups by finite étale covers\n'
                            'and use geometric cohomology and ramification calculations.\n', '')
        text = text.replace('the ambient group. \n', 'the ambient group.\n\n')
    text = text.replace('inverse limit of actual torsion subgroups', 'inverse limit of torsion subgroups')
    text = text.replace('`Jacobian C` over `k` without requiring a rational point.',
                        '`Jacobian C` over `k`.')
    text = text.replace('actual étale H¹', 'étale H¹')
    text = text.replace('the library studies the actual map of étale fundamental',
                        'the library studies the map of étale fundamental')
    text = text.replace(' Completeness is not required.', '')
    text = re.sub(r'\n{3,}', '\n\n', text)
    return concise_results(text, primary)

# Keep result selection in the common publisher, so scheduled sync preserves it.
def section(text, title, content=None):
    pattern = r'^## ' + re.escape(title) + r'\n.*?(?=^## |\Z)'
    if content is None:
        return re.sub(pattern, '', text, flags=re.M | re.S)
    return re.sub(pattern, lambda _: '## ' + title + '\n\n' + content.strip() + '\n\n',
                  text, flags=re.M | re.S)


def result_table(rows):
    return '| Result | Mathematical content |\n| --- | --- |\n' + '\n'.join(rows)


def concise_results(text, primary):
    key = tuple(primary)
    if key == ('ProCGroups',) and 'Nyll/ProCGroups/FreeProC/Basic.lean' in text:
        paths = ('FreeProC/Basic.lean', 'GolodShafarevich/WeightedFiniteCriterion.lean',
                 'CrowellExactSequence/Profinite/MainTheorem.lean', 'Abelian/ProfiniteBidual.lean')
        rows = [line for line in text.splitlines() if line.startswith('| [')
                and any(path in line for path in paths)]
        if len(rows) != 4:
            raise ValueError('Expected four principal pro-C results')
        text = section(section(text, 'Main results', result_table(rows)), 'Scope')
    elif key == ('ClassFieldTheory',):
        # Reciprocity and existence are presented equally for all three settings.
        if 'Nyll/ClassFieldTheory/' in text:
            text = section(text, 'Scope')
        text = re.sub(r'^\| \[(?:Profinite reciprocity|Topological reciprocity)\].*\n',
                      '', text, flags=re.M)
    elif key == ('SawinTotallyRealTowers',) and 'Nyll/SawinTotallyRealTowers/SawinTotallyRealTower.lean' in text:
        text = section(text, 'Scope')
        text = re.sub(r'^### Problem statements and related projects\n.*?(?=^## |\Z)',
                      '', text, flags=re.M | re.S)
        text = text.replace('with bounded root discriminant. |',
                            'with root discriminant at most 255255. |')
    elif key == ('EtaleFundamentalGroups', 'EtaleCohomology'):
        text = section(text, 'Current results and open problems')
        text = text.replace('## Goal and coverage', '## Stacks Project coverage')
    elif key == ('JacobianVarieties',) and 'nyll-publication:jacobian-main-results' in text:
        text = section(text, 'Scope')
    elif key == ('Papers',):
        drop = ('Theorem3Dot6MixedCharacteristic', 'Theorem6Dot6AbsoluteCenter',
                '[Center-freeness (Corollary 6.6)]',
                'Theorem6Dot4RelativeCriterion', 'Theorem1Dot1BoundaryQuotient',
                'Theorem1Dot3BoundaryInvariance', 'Theorem1Dot4FundamentalGroupIntegers')
        text = '\n'.join(line for line in text.splitlines()
                         if not (line.startswith('| [') and any(x in line for x in drop))) + '\n'
        text = re.sub(r'^The formalization includes numbered results.*?(?=^## |\Z)',
                      '', text, flags=re.M | re.S)
    elif key == ('AnabelianGeometry',) and (
            path := next((path for path in GENUS_ZERO_WEAK_ISOM_PATHS if path in text), None)):
        link = re.search(r'\]\((' + re.escape(path) + r'#L\d+)\)', text)
        if not link:
            raise ValueError('Missing source-backed genus-zero theorem')
        rows = [
            '| [Grothendieck’s conjecture for genus-zero curves over finitely generated fields — weak reconstruction](' +
            link[1] + ') | For opens in smooth proper geometrically integral genus-zero curves over a field finitely generated over the rationals, '
            'each with at least three geometric punctures, an isomorphism of pointed arithmetic fundamental '
            'groups over G_k implies an isomorphism of the curves over k. This does not identify the induced '
            'group map with the supplied isomorphism. |']
        rows += [line for line in text.splitlines() if line.startswith('| [')
                 and any(x in line for x in ('ProperCurveSlim.lean', 'OpenCurveSlim.lean'))]
        if len(rows) != 3:
            raise ValueError('Expected reconstruction and two geometric slimness results')
        text = section(text, 'Main results', result_table(rows) +
                       '\n\nA profinite group is slim if every open subgroup has trivial centralizer in the ambient group.')
    return re.sub(r'\n{3,}', '\n\n', text)


REPOSITORIES = {
    ('ProCGroups',): 'ProCGroups',
    ('ClassFieldTheory',): 'ClassFieldTheory',
    ('SawinTotallyRealTowers',): 'SawinTotallyRealTowers',
    ('EtaleFundamentalGroups', 'EtaleCohomology'): 'EtaleFundamentalGroupsAndCohomology',
    ('JacobianVarieties',): 'GeneralizedJacobianVarieties',
    ('Papers',): 'YamaguchiPapersFormalization',
    ('AnabelianGeometry',): 'AnabelianGeometry',
    ('JannsenWingberg',): 'JannsenWingberg',
}


def installation(text, primary, files):
    """Use the actual package identity and toolchain, with repository-specific imports."""
    import tomllib
    package = tomllib.loads(files['lakefile.toml'].decode())['name']
    if package != 'Nyll':
        raise ValueError('Review the installation instructions for the new package identity')
    toolchain = files['lean-toolchain'].decode().strip()
    version = toolchain.removeprefix('leanprover/lean4:v')
    text = re.sub(r'\A(# [^\n]*?) \(Lean [^)\n]+\)(?=\n|$)',
                  lambda match: match[1] + ' (Lean ' + version + ')', text, count=1)
    roots = (PUBLISHED_PAPER_ROOTS if primary == ['Papers'] else
             ('Nyll.' + family + '.All' for family in primary))
    imports = '\n'.join('import ' + root for root in roots)
    repository = REPOSITORIES[tuple(primary)]
    content = (
        'Use [' + toolchain + '](lean-toolchain) and the Mathlib revision pinned in\n'
        '[lake-manifest.json](lake-manifest.json). Add this dependency to your project’s\n'
        'lakefile.toml:\n\n'
        '```toml\n[[require]]\nname = "Nyll"\n'
        'git = "https://github.com/n-yamaguchi-0729/' + repository + '.git"\nrev = "main"\n```\n\n'
        'Run `lake update Nyll`, then commit your generated lake-manifest.json to retain\n'
        'the resolved revisions. Import the library in a Lean file:\n\n'
        '```lean\n' + imports + '\n```\n\n'
        'The standalone distributions share the package name Nyll. Choose one distribution;\n'
        'for several libraries together, use [NYLL](https://github.com/n-yamaguchi-0729/NYLL).\n\n'
        'To build a checkout of this repository, run from its root:\n\n'
        '```sh\nlake exe cache get\nlake --wfail build\n```')
    text = section(text, 'Build')
    text = text.replace('## Use and build\n', '## Public API\n')
    if '## Public API\n' not in text:
        raise ValueError('Missing installation section')
    return section(text, 'Public API', content)
