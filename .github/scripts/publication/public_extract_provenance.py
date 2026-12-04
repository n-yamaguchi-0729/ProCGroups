"""Pure publication provenance/README transformations; no writes, builds or Git commands.

Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Apache-2.0. Authors: Naganori Yamaguchi (assisted by OpenAI Codex).

Use canonical files at the exact source commit and the selected Lean path set.
Upstream license/NOTICE/ATTRIBUTION bytes are kept intact when relevant; local
indexes and source manifests describe only this extract. Source headers are never
changed. This module is deliberately independent of the module-closure algorithm.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
import posixpath
import re
from urllib.parse import unquote, urlsplit
from public_readme_presentation import GENUS_ZERO_WEAK_ISOM_PATHS, presentation, installation

PI1 = 'Nyll/EtaleFundamentalGroups/Pi1/'
ANTHROPIC = 'https://github.com/anthropics/fermats-last-theorem/'
ANTHROPIC_REV = 'aa2d8b34692b16c70f699536de0d8e75b9a3e9ef'
# Both revisions retain identical reviewed NOTICE and ATTRIBUTION Git blobs:
# 5411679f5f1878e72d1622a88c54b8fbb3f29282 / ac80b9de81c8132d3bccc57f13463b293a340422.
ANTHROPIC_REVIEWED_REVISIONS = {ANTHROPIC_REV, '6e837e75355538c7f80bab5b956861e86c4eacc2'}
SHA = re.compile(r'[0-9a-f]{40}')
FAMILIES = ('SchemeTheory', 'AlgebraicCurves', 'JacobianVarieties')
METADATA_NAMES = ('LICENSE', 'README.md', 'ATTRIBUTION.md', 'UPSTREAM.json')


def require(test, message):
    if not test:
        raise ValueError(message)


def encoded(text):
    return (text.rstrip() + '\n').encode('utf-8')


def header(data, path=None):
    text = data.decode('utf-8')
    match = re.match(r'\s*(?:module[ \t]*\r?\n\s*)?/-(?!!)(.*?)\-/', text, flags=re.S)
    require(match is not None, 'Missing source attribution header' + (': ' + path if path else ''))
    return match.group(1).strip()


def urls(text):
    return sorted(set(re.findall(r'https?://[^\s<>\)\]]+', text)))


def selected_records(files, selected_paths):
    selected = sorted(p for p in selected_paths if p.endswith('.lean'))
    require(all(p in files for p in selected), 'Selected source missing from canonical snapshot')
    manifest = json.loads(files[PI1 + 'UPSTREAM.json'])
    indexed = {r['path']: r for r in manifest['local_source_snapshot']['files']}
    pi1, anthropic, other = [], {}, []
    for path in selected:
        notice = header(files[path], path)
        normalized_notice = ' '.join(notice.split())
        source_urls = urls(notice)
        base = {'path': path, 'header': notice, 'source_urls': source_urls,
                'sha256': hashlib.sha256(files[path]).hexdigest(),
                'byte_count': len(files[path])}
        if path in indexed and indexed[path]['role'] != 'aggregate':
            entry = deepcopy(indexed[path])
            entry['canonical_record_sha256'] = entry.get('sha256')
            entry.update(base)
            pi1.append(entry)
        elif any('github.com/chrisflav/pi1/' in u for u in source_urls):
            raise ValueError('pi1 source absent from reviewed manifest: ' + path)
        if any(u.startswith(ANTHROPIC) for u in source_urls):
            owner = path.split('/')[1]
            revisions = re.findall(re.escape(ANTHROPIC) + r'blob/([0-9a-f]{40})/', notice)
            require(revisions and set(revisions) <= ANTHROPIC_REVIEWED_REVISIONS,
                    'Anthropic revision requires a new upstream-notice audit: ' + path)
            base['upstream_sources'] = [u for u in source_urls
                                        if u.startswith(ANTHROPIC) and urlsplit(u).path.endswith('.lean')]
            if base['upstream_sources']:
                base['attribution_kind'] = 'exact_source'
            elif ('source material is identified by code comparison' in normalized_notice
                    or ('Anthropic FLT material was identified by code comparison' in normalized_notice
                        and 'exact source-file correspondence remains unresolved' in normalized_notice)):
                base['attribution_kind'] = 'identified_source_unresolved'
            elif ('no direct Anthropic source-file match is established' in normalized_notice
                    or 'no established direct Anthropic source-file match' in normalized_notice):
                # A library-wide historical remark is not evidence this file was copied.
                # The unchanged source header retains that context and its links.
                continue
            else:
                raise ValueError('Unclassified Anthropic attribution header: ' + path)
            anthropic.setdefault(owner, []).append(base)
        elif path not in indexed:
            credit_lines = [line for line in notice.splitlines()
                            if re.search(r'Copyright|^Authors?:', line) and 'http' not in line]
            if any('Naganori Yamaguchi' not in line for line in credit_lines):
                other.append(base)
    return manifest, pi1, anthropic, other


def managed_provenance_paths(files):
    """Only these exact metadata paths may be removed if absent from the new result."""
    candidates = {PI1 + n for n in METADATA_NAMES} | {'NOTICE'}
    families = set(FAMILIES) | {p.split('/')[1] for p in files if p.startswith('Nyll/') and len(p.split('/')) > 2}
    candidates.update(f'Nyll/{f}/ANTHROPIC_FLT_{n}' for f in families
                      for n in ('SOURCE.md', 'NOTICE', 'ATTRIBUTION.md'))
    return candidates


def source_link(path, base):
    return posixpath.relpath(path, base.rstrip('/'))


def provenance_files(files, selected_paths, source_sha=None):
    """Return exact retained/generated attribution documents, never Lean sources."""
    require(source_sha is None or SHA.fullmatch(source_sha), 'Invalid canonical source SHA')
    manifest, pi1, anthropic, other = selected_records(files, selected_paths)
    result = {}
    notice = ['COPYRIGHT AND THIRD-PARTY NOTICES', '',
              'Apache License, Version 2.0. See LICENSE.',
              'The following notices apply only to the Lean files included in this extract.',
              'Source-specific copyright and author notices remain in those files.', '']
    if pi1:
        license_path = PI1 + 'LICENSE'
        result[license_path] = files[license_path]
        require(hashlib.sha256(result[license_path]).hexdigest() == manifest['license']['sha256'],
                'pi1 upstream license does not match its reviewed manifest')
        upstream = manifest['upstream']
        revision = upstream['comparison_commit']
        preamble = [
            '# pi1 attribution for this extract', '',
            f'Upstream: [chrisflav/pi1]({upstream["repository"]}); Apache-2.0.',
            f'Comparison revision: `{revision}`. [Upstream license](LICENSE).',
            'The exact commit historically copied into NYLL remains unverified; the',
            'comparison revision is not asserted to be the original import revision.',
            'Missing upstream copyright notices do not establish a copyright holder.',
            'The entries below retain the current source headers and distinguish local',
            'NYLL extensions from adapted upstream ports. Only included files are listed.', '']
        attribution = list(preamble)
        for entry in pi1:
            path = entry['path']
            attribution += [f'## [{path}]({source_link(path, PI1)})', '',
                            f'Role: `{entry["role"]}`.', '',
                            entry.get('local_change_description', ''), '',
                            '```text', entry['header'], '```', '']
            for upstream_path in entry['upstream_paths']:
                attribution += [f'- [Upstream `{upstream_path}`]'
                    f'({upstream["repository"]}/blob/{revision}/{upstream_path})']
            attribution.append('')
        result[PI1 + 'ATTRIBUTION.md'] = encoded('\n'.join(attribution))
        result[PI1 + 'README.md'] = encoded('\n'.join([
            '# pi1 adaptations included in this extract', '',
            f'{len(pi1)} adapted or related NYLL source files are recorded in',
            '[ATTRIBUTION.md](ATTRIBUTION.md) and [UPSTREAM.json](UPSTREAM.json).',
            '[LICENSE](LICENSE) retains the exact upstream Apache-2.0 license.',
            'The source files retain their original copyright and author notices.',
            'The recorded upstream revision is a comparison pin; the original import',
            'commit remains unverified. This inventory is not a build certificate.']))
        extract = {'schema': 'nyll.pi1.provenance.public-extract.v1',
            'description': 'Included source evidence only; not a build-success certificate.',
            'upstream': {k: deepcopy(upstream[k]) for k in (
                'repository', 'comparison_commit', 'original_import_commit',
                'original_import_commit_status')},
            'license': deepcopy(manifest['license']),
            'attribution_policy': deepcopy(manifest.get('attribution_policy')),
            'local_source_snapshot': {'hash_algorithm': 'SHA-256 over raw bytes', 'files': pi1}}
        included = {r['path'] for r in pi1}
        mappings = []
        for record in manifest['original_to_current_mappings']:
            destinations = [d for d in record['destinations'] if d['path'] in included]
            if destinations:
                record = deepcopy(record)
                record['destinations'] = destinations
                mappings.append(record)
        extract['original_to_current_mappings'] = mappings
        result[PI1 + 'UPSTREAM.json'] = encoded(json.dumps(extract, indent=2, ensure_ascii=False))
        notice += ['pi1', '---', '', upstream['repository'],
                   'License: Apache License, Version 2.0.',
                   f'Comparison revision: {revision}. Original import commit unverified.',
                   'Included-file attribution and exact license:',
                   PI1 + 'ATTRIBUTION.md', license_path, '']
        for entry in pi1:
            notice += [entry['path'], f'Role: {entry["role"]}', entry['header'], '']
    for family, records in sorted(anthropic.items()):
        prefix = f'Nyll/{family}/ANTHROPIC_FLT_'
        for suffix in ('NOTICE', 'ATTRIBUTION.md'):
            if prefix + suffix in files:
                result[prefix + suffix] = files[prefix + suffix]
            else:
                # Relocated adaptations retain their source attribution. Where the new
                # owner has no copied notice yet, only reuse identical reviewed copies.
                copies = [files[f'Nyll/{f}/ANTHROPIC_FLT_{suffix}'] for f in FAMILIES
                          if f'Nyll/{f}/ANTHROPIC_FLT_{suffix}' in files]
                require(copies and all(c == copies[0] for c in copies),
                        'Cannot establish matching upstream attribution: ' + prefix + suffix)
                result[prefix + suffix] = copies[0]
        local = ['# Anthropic FLT sources included in this extract', '',
            '[ANTHROPIC_FLT_NOTICE](ANTHROPIC_FLT_NOTICE) and',
            '[ANTHROPIC_FLT_ATTRIBUTION.md](ANTHROPIC_FLT_ATTRIBUTION.md) preserve',
            'the upstream documents byte-for-byte, including earlier FLT and Mathlib',
            'credits. References to “this repository” in those copies mean the upstream',
            'repository, not this extract. The included local source files are listed below.', '',
            '| Included source | Upstream attribution |', '| --- | --- |']
        for entry in records:
            path = entry['path']
            local.append(f'| [{path}]({source_link(path, "Nyll/" + family)}) | ' +
                         ('<br>'.join(f'[{u.rsplit("/", 1)[-1]}]({u})'
                                     for u in entry['upstream_sources']) if entry['upstream_sources']
                          else 'Source identified by code comparison; exact upstream file unresolved.') + ' |')
        result[prefix + 'SOURCE.md'] = encoded('\n'.join(local))
        notice += ['Anthropic FLT: ' + family, '-' * (15 + len(family)), '',
                   'Copyright 2026 Anthropic, PBC.', 'License: Apache License, Version 2.0.',
                   'Included-file source mapping: ' + prefix + 'SOURCE.md',
                   'Preserved upstream NOTICE: ' + prefix + 'NOTICE',
                   'Preserved earlier-source attribution: ' + prefix + 'ATTRIBUTION.md',
                   'Earlier copyright holders and authors are not replaced by Anthropic.', '']
        notice += [r['path'] for r in records] + ['']
    if other:
        notice += ['Additional source-specific credits', '----------------------------------', '']
        for entry in other:
            notice += [entry['path'], entry['header'], '']
    if pi1 or anthropic or other:
        result['NOTICE'] = encoded('\n'.join(notice))
    return result


def managed_block(text, name, content, bootstrap=None):
    """Update one explicit generated region; preserve all text outside that region."""
    begin, end = '<!-- nyll-publication:' + name + ':begin -->', '<!-- nyll-publication:' + name + ':end -->'
    block = begin + '\n' + content.strip() + '\n' + end
    require(text.count(begin) == text.count(end) <= 1, 'Malformed managed block: ' + name)
    if begin in text:
        return re.sub(re.escape(begin) + r'.*?' + re.escape(end), lambda _: block, text, flags=re.S)
    require(bootstrap is not None, 'Missing managed block: ' + name)
    return bootstrap(text, block)



def branched_coverings_readme(text, files, selected_paths):
    """Publish reviewed paper endpoints only when their actual sources are selected."""
    prefix = 'Nyll/ShimizuYamaguchi26BranchedCoverings/'
    normal = prefix + 'Theorem2Dot3NormalCrossings.lean'
    multiplicity = prefix + 'Theorem2Dot3SpecialFiberMultiplicity.lean'
    quotient = prefix + 'Geometry/PadicNormalCrossingsQuotient.lean'
    example = prefix + 'Geometry/SquareTripleNormalCrossings.lean'
    complement = prefix + 'Geometry/RationalSectionComplementGeometry.lean'
    def included(path):
        return path in selected_paths and path in files
    nc, length, quadratic, triple = map(included, (normal, multiplicity, quotient, example))
    geometry = all(included(path) for path in (complement,
        'Nyll/SchemeTheory/ProjectiveSpace/Smooth.lean',
        'Nyll/SchemeTheory/ProjectiveSpace/GenericPoint.lean'))
    if not any((nc, length, quadratic, triple, geometry)):
        return text
    title = 'Branched coverings of the projective line over the integers'
    section = re.search(r'^### ' + re.escape(title) + r'\n(.*?)(?=^#{2,3} |\Z)',
                        text, flags=re.M | re.S)
    require(section is not None, 'Missing reviewed branched-coverings results section')
    rows = [line for line in section.group(1).splitlines() if line.startswith('| [')]
    def row(label):
        matches = [line for line in rows if line.startswith('| [' + label)]
        require(len(matches) == 1, 'Expected one reviewed paper result row: ' + label)
        return matches[0]
    lemma = row('Lemma 2.3')
    if nc:
        links = f'[Lemma 2.3: normal crossings]({normal})'
        content = ('The finite rational-section divisor has ordinary normal crossings over `Z_p` '
                   'exactly under the original special-fibre conditions.')
        if length:
            links += f'; [intersection multiplicity]({multiplicity})'
            content += ' The local intersection length is the determinant valuation.'
        lemma = f'| {links} | {content} |'
    elif length:
        lemma = (f'| [Lemma 2.3: intersection multiplicity]({multiplicity}) | '
                 'At any point of the original prime special fibre on a section, '
                 'the local intersection length is the determinant valuation. |')
    prop = row('Proposition 2.5')
    if quadratic:
        prop = (f'| [Proposition 2.5]({quotient}) | Failure of ordinary normal crossings '
                'over `Z_2` gives a continuous quotient of the original complement\'s '
                'etale fundamental group onto the cyclic group of order two, '
                'at every geometric base point. |')
    table = ['| Result | Mathematical content |', '| --- | --- |']
    if geometry:
        table.append(f'| [Observation 2.1: complement geometry]({complement}) | '
                     'The complement of finitely many rational sections is smooth over '
                     '`Spec Z` and has geometrically connected fibres. |')
    table += [lemma, row('Lemma 2.4'), prop, row('Corollary 2.7')]
    if triple:
        table.append(f'| [Example 2.8: geometry]({example}) | The boundary '
                     '`{0, p^2, infinity}` has ordinary normal crossings exactly away '
                     'from `p`. Fundamental-group triviality remains unfinished. |')
    def initial_results(text, block):
        pattern = r'(^### ' + re.escape(title) + r'\n).*?(?=^#{2,3} |\Z)'
        updated, count = re.subn(pattern, lambda m: m.group(1) + '\n' + block + '\n\n',
                                text, flags=re.M | re.S)
        require(count == 1, 'Expected one branched-coverings results section')
        return updated
    text = managed_block(text, 'branched-coverings-results', '\n'.join(table), initial_results)
    remaining = []
    if not nc:
        remaining.append('The full finite-divisor normal-crossing criterion over `Z_p` '
                         'is not yet included in this extract.')
    if not geometry:
        remaining.append('Observation 2.1\'s smoothness and geometric connectedness '
                         'are not yet included in this extract.')
    remaining.append('The geometric inertia inputs and the main solvable-quotient criterion '
                     'of Theorem 2.6 remain incomplete.')
    # The partial-example row already states its precise missing assertion.
    if not triple:
        remaining.append('The fundamental-group triviality in Example 2.8 remains unfinished.')
    def initial_remaining(text, block):
        pattern = (r'(^\*\*' + re.escape(title) + r'\*\*\n).*?'
                   r'(?=^\*\*[^*\n]+\*\*\n|^## |\Z)')
        updated, count = re.subn(pattern, lambda m: m.group(1) + '\n' + block + '\n\n',
                                text, flags=re.M | re.S)
        require(count == 1, 'Expected one branched-coverings remaining-work paragraph')
        return updated
    return managed_block(text, 'branched-coverings-remaining', '\n'.join(remaining),
                         initial_remaining)


def readme_lean_link(files, selected_paths, path, declaration):
    """Link a reviewed endpoint only when its declaration is in this extract."""
    require(path in selected_paths and path in files, 'README endpoint is not included: ' + path)
    source = files[path].decode('utf-8')
    pattern = (r'^(?:(?:noncomputable|protected)\s+)?'
               r'(?:def|opaque|theorem|lemma|instance|abbrev|class|structure)\s+'
               + re.escape(declaration) + r'(?=[\s:{(])')
    matches = list(re.finditer(pattern, source, re.M))
    require(len(matches) == 1, 'README declaration is missing or ambiguous: ' + declaration)
    line = source.count('\n', 0, matches[0].start()) + 1
    return f'[`{declaration}`]({path}#L{line})'


def readme_section(text, title, name, content, before=None):
    """Manage a reviewed section body, preserving all other README sections."""
    def bootstrap(text, block):
        heading = '## ' + title + '\n'
        if heading in text:
            pattern = r'^' + re.escape(heading) + r'.*?(?=^## |\Z)'
            updated, count = re.subn(pattern, heading + '\n' + block + '\n\n',
                                     text, flags=re.M | re.S)
            require(count == 1, 'Ambiguous README section: ' + title)
            return updated
        anchor = '## ' + before + '\n' if before else None
        require(anchor is not None and text.count(anchor) == 1,
                'Missing README insertion point: ' + title)
        return text.replace(anchor, heading + '\n' + block + '\n\n' + anchor)
    return managed_block(text, name, content, bootstrap)


# Reviewed legacy README anchors. Names, rather than old line numbers, are the
# stable correspondence; subsequent output computes the current declaration line.
_STACKS_LEGACY_ENDPOINTS = {
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/EtaleOverFieldEquivalence.lean', 1643): 'equivDiscreteContAction',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/CoveringFamilies.lean', 33): 'ofArrows_mem_smallEtaleTopology_iff_geometricFiber_jointlySurjective',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/AutomorphismProfiniteCompletion.lean', 459): 'profiniteCompletionEquivAutForget',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/FiberFunctorUniqueness.lean', 969): 'nonempty_iso_forget_of_exact',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/FiberFunctorComparison.lean', 73): 'nonempty_iso_comp_of_exact',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/Surjectivity.lean', 351): 'autHomOfCompIso_surjective_tfae',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/TrivialComposite.lean', 210): 'autHomOfCompIso_comp_eq_one_iff',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/ExactSequence.lean', 153): 'autHomOfCompIso_exact_sequence_tfae',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/Injectivity.lean', 145): 'autHomOfCompIso_injective_iff_exists_epi_mono_span',
    ('Nyll/EtaleFundamentalGroups/GaloisCategories/NormalImage.lean', 140): 'autHomOfCompIso_range_normal_iff_terminal_decomposition',
    ('Nyll/SchemeTheory/Pi1/FiniteEtale/Geometry.lean', 458): 'equivFintypeCat',
    ('Nyll/SchemeTheory/FiniteEtale/Forget/FiniteCoequalizers.lean', 2448): 'forgetPreservesFiniteColimits',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/InternalHom.lean', 36): 'exists_internalHom',
    ('Nyll/EtaleFundamentalGroups/Pi1/FiniteEtale/GaloisCategory.lean', 148): 'galoisCategory',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/BasePoint.lean', 38): 'nonempty_fiber_iso',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/AlgebraicClosure.lean', 146): 'absoluteGaloisEquivFundamentalGroup',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/PullbackEquivalence.lean', 48): 'fundamentalGroupEquivOfPullbackEquivalence',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/HenselianPair.lean', 37): 'pullback_isEquivalence_of_henselian',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/Thickening.lean', 37): 'pullback_isEquivalence_of_surjective_closedImmersion',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/UniversalHomeomorphism.lean', 89): 'pullback_isEquivalence_of_universalHomeomorphism',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/DensePullback.lean', 28): 'pullback_faithful_of_denseRange',
    ('Nyll/EtaleFundamentalGroups/Purity/PuncturedStrictStalk.lean', 45): 'puncturedSpectrumPullbackFullyFaithful_of_connected_geometricStalk',
    ('Nyll/EtaleFundamentalGroups/Purity/LocallyConnectedRestriction.lean', 134): 'denseOpenPullbackFullyFaithful_of_noetherianSpace',
    ('Nyll/EtaleFundamentalGroups/Purity/RetrocompactRestriction.lean', 39): 'denseOpenPullbackFullyFaithful_of_retrocompact_closed_complement',
    ('Nyll/EtaleFundamentalGroups/Purity/LocallyConnectedRestriction.lean', 43): 'denseOpenPullbackFullyFaithful_of_finite_components',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/UnibranchSurjective.lean', 31): 'irreducible_geometricallyUnibranch_fundamentalGroup_surjections',
    ('Nyll/EtaleFundamentalGroups/Normalization/UnramifiedNormalization.lean', 112): 'unramified_normalization_iff_etale_iff_finiteEtale',
    ('Nyll/EtaleFundamentalGroups/Purity/PuncturedSpectrumConnectedRestriction.lean', 230): 'connectedCoverGenericNormalizationDesc_isIso',
    ('Nyll/EtaleFundamentalGroups/Normalization/UnramifiedSubfield.lean', 77): 'mem_genericKernelFixedField_iff_exists_unramified_finite_subfield',
    ('Nyll/EtaleFundamentalGroups/StrictHenselian/NormalLocalExactSequence.lean', 143): 'geometricStalk_normalLocal_exactSequence',
    ('Nyll/EtaleFundamentalGroups/StrictHenselian/SeparablyClosedFractionResidue.lean', 109): 'isAlgClosed_primeResidueField_of_isSepClosed_fractionRing',
    ('Nyll/EtaleFundamentalGroups/StrictHenselian/SeparablyClosedFractionHenselian.lean', 150): 'henselianLocalRing_and_isSepClosed_residueField_of_isSepClosed_fractionRing',
    ('Nyll/EtaleFundamentalGroups/Inertia/InvariantBaseChange.lean', 122): 'inertia_invariantBaseChange',
    ('Nyll/EtaleFundamentalGroups/Inertia/InvariantEtaleNeighborhood.lean', 253): 'inertia_invariants_exists_etale_away',
    ('Nyll/EtaleFundamentalGroups/Inertia/FiniteLevelEtaleColimit.lean', 184): 'finiteLevelEtaleCoconeIsColimit',
    ('Nyll/EtaleFundamentalGroups/StrictHenselian/OriginalLocalHenselizationDiagram.lean', 44): 'originalLocalGaloisDiagram_of_actualHenselizations',
    ('Nyll/EtaleFundamentalGroups/Inertia/GenericKernelStrictNormalGeneration.lean', 165): 'genericAbsoluteGaloisHom_ker_eq_pointInertia_and_chosenStrictGalois',
    ('Nyll/EtaleFundamentalGroups/Normalization/UnramifiedCriteria.lean', 48): 'unramified_normalization_criteria_tfae',
    ('Nyll/EtaleFundamentalGroups/Inertia/NormalizationDVRRamification.lean', 49): 'normalizationDVR_ramification',
    ('Nyll/EtaleFundamentalGroups/Inertia/NormalizationDVRAbsoluteRamification.lean', 40): 'normalizationDVR_absolute_ramification',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/InverseLimitComparison.lean', 58): 'fundamentalGroupInverseLimitEquiv',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/Perfection.lean', 61): 'perfection_invariance',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/ArithmeticAlgebraicClosure.lean', 207): 'arithmetic_exactSequence_of_isAlgClosure',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/ProperNormalization.lean', 80): 'finite_etale_fromNormalization_of_proper_flat_geometricallyReduced',
    ('Nyll/EtaleFundamentalGroups/GeometricFiber/ProperHomotopyExact.lean', 36): 'fundamentalGroupHom_proper_geometricFiber_ker_eq_range',
    ('Nyll/EtaleFundamentalGroups/FiniteEtale/ConnectedComponentFaithful.lean', 38): 'pullback_faithful_of_meets_connectedComponents',
    ('Nyll/EtaleFundamentalGroups/Purity/PuncturedHypersurfaceFaithful.lean', 49): 'pullback_faithful_punctured_hypersurface_of_minimalPrime_dimension',
    ('Nyll/EtaleFundamentalGroups/Purity/Local/PuncturedCoverExtensionCriterion.lean', 31): 'exists_punctured_finiteEtale_extension_iff_sections_finiteEtale',
    ('Nyll/SchemeTheory/RingTheory/PrimeContainingAtHeightOne.lean', 170): 'exists_prime_containing_ringKrullDim_localization_eq_one',
    ('Nyll/EtaleFundamentalGroups/Purity/LocalToGlobalExtension.lean', 82): 'pullback_essSurj_of_isOpenImmersion_of_hasPuncturedPurity',
    ('Nyll/EtaleFundamentalGroups/Purity/PuncturedHypersurfaceNeighborhoodFaithful.lean', 90): 'pullback_faithful_punctured_hypersurface_neighborhood_of_minimalPrime_dimension',
    ('Nyll/EtaleFundamentalGroups/Purity/PuncturedHypersurfaceNeighborhoodExistence.lean', 106): 'exists_punctured_hypersurface_neighborhood_faithful',
    ('Nyll/EtaleFundamentalGroups/Purity/PuncturedHypersurfaceQuotientGerms.lean', 145): 'restrictionToQuotientPuncture_faithful',
    ('Nyll/EtaleCohomology/Classical/FieldHilbert90.lean', 195): 'etaleMultiplicativeGroup_H1_eq_zero_of_field',
    ('Nyll/EtaleCohomology/Classical/KummerSequence.lean', 141): 'etaleKummerComplex_shortExact',
    ('Nyll/EtaleCohomology/Constructible/FiniteLocallyConstantEquivalence.lean', 51): 'finiteEtaleEquivFiniteLocallyConstantSetSheaf',
    ('Nyll/EtaleCohomology/Sites/Localization.lean', 83): 'openClosedLocalization_shortExact',
    ('Nyll/EtaleCohomology/Sites/ProperHenselianH0.lean', 69): 'etaleClosedFiber_globalSections_bijective',
}


def refresh_stacks_lean_links(text, files, selected_paths):
    """Replace generic Lean labels and stale anchors with reviewed declaration names."""
    moved = 'Nyll/SchemeTheory/RingTheory/PrimeContainingAtHeightOne.lean'
    anonymous = {
        ('Nyll/SchemeTheory/Pi1/FiniteEtale/Basic.lean', 319):
            ('HasTerminal', 'instance : HasTerminal (FiniteEtale X)'),
        ('Nyll/EtaleFundamentalGroups/Pi1/FiniteEtale/GaloisCategory.lean', 160):
            ('π₁ᵉᵗ', 'notation:arg "π₁ᵉᵗ"'),
        ('Nyll/EtaleFundamentalGroups/Pi1/GeometricFiber/FieldPoints.lean', 89):
            ('MulAction', 'instance : MulAction (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma)')}
    anonymous_by_name = {(path, name): (name, pattern)
                         for (path, _), (name, pattern) in anonymous.items()}

    def replace(match):
        label, path, old_line = match.groups()
        key = (path, int(old_line))
        name = label[1:-1] if label.startswith('`') and label.endswith('`') else None
        endpoint = anonymous_by_name.get((path, name)) if name else anonymous.get(key)
        if endpoint:
            name, pattern = endpoint
            require(path in selected_paths and path in files, 'Missing README source: ' + path)
            source = files[path].decode('utf-8')
            require(source.count(pattern) == 1, 'Missing reviewed instance or notation: ' + name)
            line = source.count('\n', 0, source.index(pattern)) + 1
            return f'[`{name}`]({path}#L{line})'
        if name is None:
            name = _STACKS_LEGACY_ENDPOINTS.get(key)
        if name is None:
            return match.group(0)
        if path == moved:
            path = 'Nyll/SchemeTheory/RingTheory/Dimension/PrimeContainingAtHeightOne.lean'
        return readme_lean_link(files, selected_paths, path, name)
    text = re.sub(r'\[([^]]+)\]\((Nyll/[^)#]+\.lean)#L(\d+)\)', replace, text)
    # These URLs identify immutable Mathlib source, inspected at the pinned revision.
    mathlib = {
        'CategoryTheory/Action/Continuous.lean#L150': 'DiscreteContAction',
        'CategoryTheory/Galois/Topology.lean#L103': 'autEmbedding_range_isClosed',
        'CategoryTheory/Action/Continuous.lean#L81': 'HasForget₂',
        'CategoryTheory/Galois/Equivalence.lean#L40': 'functorToContAction',
        'CategoryTheory/Galois/Basic.lean#L66': 'PreGaloisCategory',
        'CategoryTheory/Galois/Decomposition.lean#L314': 'exists_hom_from_galois_of_connected',
        'CategoryTheory/Galois/Prorepresentability.lean#L455': 'FiberFunctor.isPretransitive_of_isConnected',
        'CategoryTheory/Galois/Equivalence.lean#L90': 'IsEquivalence'}
    base = ('https://github.com/leanprover-community/mathlib4/blob/'
            '065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/')
    for suffix, name in mathlib.items():
        text = text.replace(f'[Mathlib]({base}{suffix})', f'[`{name}` (Mathlib)]({base}{suffix})')
    return text


def current_stacks_readme(text, files, selected_paths):
    """Keep the chapter inventory; update only explicitly reviewed correspondences."""
    def endpoint(family, relative, name):
        return readme_lean_link(files, selected_paths, f'Nyll/{family}/{relative}.lean', name)
    def efg(relative, name):
        return endpoint('EtaleFundamentalGroups', relative, name)
    def ec(relative, name):
        return endpoint('EtaleCohomology', relative, name)
    def entry(number, tag, evidence):
        return f'[{number}](https://stacks.math.columbia.edu/tag/{tag}) ({evidence})'
    def update(number, tag, evidence, complete):
        nonlocal text
        prefix = f'[{number}](https://stacks.math.columbia.edu/tag/{tag})'
        lines = text.splitlines()
        matches = [i for i, line in enumerate(lines) if line.startswith('| [') and prefix in line]
        require(len(matches) == 1, 'Expected exactly one Stacks inventory item: ' + number)
        i = matches[0]
        cells = lines[i].strip()[1:-1].strip().split(' | ')
        require(len(cells) == 3, 'Unexpected Stacks table row: ' + number)
        done, remaining = [], []
        for cell, destination in ((cells[1], done), (cells[2], remaining)):
            destination.extend(x for x in re.split(r';\s*(?=\[\d)', cell.strip())
                               if x != '—' and not x.startswith(prefix))
        (done if complete else remaining).append(entry(number, tag, evidence))
        def ordered(items):
            return '; '.join(sorted(items, key=lambda x: tuple(map(int,
                re.match(r'\[(\d+(?:\.\d+)+)', x)[1].split('.'))))) if items else '—'
        lines[i] = '| ' + cells[0] + ' | ' + ordered(done) + ' | ' + ordered(remaining) + ' |'
        text = '\n'.join(lines) + '\n'

    text = text.replace('Coverage below refers to the published source, checked on 2026-10-13.',
                        'Coverage below refers to the source included in this extract.')
    update('58.3.7', '0BN0', efg('GaloisCategories/MorphismComponents',
        'exists_component_maps_of_given_coproduct_decompositions') +
        '; component maps complete the existing Galois-category decomposition results', True)
    update('58.9.3', '0A49', efg('FiniteEtale/ProperAlgebraicallyClosedExtension',
        'pullback_isEquivalence_of_isProper_of_isAlgClosed_constant_extension'), True)
    update('58.31.4', '0EYF', efg('Kummer/AdjoinRoot/StandardTameCodimensionOne',
        'standardKummerCover_isTamelyRamifiedInCodimensionOne'), True)
    update('58.30.1', '0C0P', 'partial: geometric-fibre-to-total-space surjectivity over a '
        'strictly henselian local base for proper flat finitely presented families with '
        'geometrically reduced connected fibres; ' +
        efg('GeometricFiber/StrictHenselianProperFiberSurjective',
            'fundamentalGroupHom_proper_geometricFiber_surjective_of_strictHenselian') +
        '; the general specialization map is not yet constructed', False)
    update('59.55.1', '03QO', 'partial: strictly local exactness and positive-degree vanishing; ' +
        ec('Classical/HenselianLocal', 'etaleAbelianCohomology_succ_subsingleton_of_henselianLocalRing'), False)
    update('59.55.2', '03QP',
        ec('Sites/FinitePushforwardStalkSurjectivity', 'etalePushforwardStalkComparison_isIso') +
        '; ' + ec('Classical/FinitePushforward', 'etaleAbelianPushforwardFinite_rightDerived_succ_isZero'), True)
    update('59.55.3', '0959', 'module-sheaf case; ' +
        ec('Sites/FiniteBaseChange', 'finiteDirectImageBaseChange_app_isIso'), False)
    update('59.82.3', '0CAM', endpoint('SchemeTheory', 'Topology/SpectralClosedRestriction',
        'exists_clopen_partition_of_connected_closed_intersections'), True)
    update('59.82.4', '09ZG', endpoint('SchemeTheory', 'Topology/SpectralClosedSheafRestriction',
        'sheaf_globalSections_restriction_bijective'), True)
    update('59.91.4', '0A3T', 'degree zero over an affine base; ' +
        ec('Sites/ProperGeometricFiberSections', 'etalePushforwardGeometricFiberSections_bijective'), False)
    summary = ('### Étale fundamental groups\n\n'
        'Finite étale covers of a proper scheme are invariant under extension\n'
        'of separably closed fields (including transcendental extension): ' +
        efg('FiniteEtale/ProperSeparablyClosedExtension',
            'pullback_isEquivalence_of_isProper_of_isSepClosed_constant_extension') + '.\n'
        'The projection induces the continuous fundamental-group isomorphism ' +
        efg('GeometricFiber/ProperConstantExtensionFundamentalGroup',
             'fundamentalGroupEquivProperConstantExtension') + '.\n\n'
        'For a proper scheme over a henselian local ring, closed-fibre restriction is\n'
        'fully faithful. Affine adic effectivity and compatible closed-projective\n'
        'generators and syzygy comparisons are constructed. Global algebraization\n'
        'and essential surjectivity for [58.9.1](https://stacks.math.columbia.edu/tag/0A48)\n'
        'and [58.9.2](https://stacks.math.columbia.edu/tag/0GS2), and the general\n'
        'specialization maps of [58.16](https://stacks.math.columbia.edu/tag/0BUP) and\n'
        '[58.30](https://stacks.math.columbia.edu/tag/0BUQ), remain unfinished.\n\n'
        '### Étale cohomology and traces\n\n'
        'The cohomology library proves proper henselian H⁰ comparison and H¹\n'
        'injectivity for arbitrary commutative-ring coefficients: ' +
        ec('Sites/ProperHenselianH0', 'etaleClosedFiber_globalSections_bijective') + ' and ' +
        ec('Classical/ProperHenselianH1', 'etaleClosedFiber_cohomology_one_injective') +
        '. Finite direct image has no positive higher direct images and gives the\n'
        'coefficient-linear comparison Hⁿ(Y, f_*F) ≃ Hⁿ(X, F) for every n: ' +
        ec('Classical/FinitePushforward', 'etaleCohomologyFinitePushforwardEquiv') + '.\n'
        'It commutes with arbitrary base change for module sheaves.\n\n'
        'The trace of an endomorphism of a supplied perfect complex is defined by ' +
        ec('Trace/Perfect', 'perfectComplexTrace') +
        ', with model independence, cyclicity, shift signs and the proved cone formula.\n'
        'Constant-coefficient Frobenius actions and all positive iterates are compared in ' +
        ec('Frobenius/ModuleConstantFieldAction',
           'finiteFieldFrobeniusCohomology_pow_eq_constantFieldAction') + '.\n\n'
        'Higher proper base change, general Nagata compactification, compactly\n'
        'supported cohomology and its finiteness/perfectness, the nonconstant\n'
        'coefficient Frobenius comparison, and the geometric trace calculation\n'
        'remain open. The Grothendieck–Lefschetz formulas\n'
        '[64.20.4](https://stacks.math.columbia.edu/tag/03V3) and\n'
        '[64.20.5](https://stacks.math.columbia.edu/tag/03V2) are not yet proved.')
    text = text.replace('## Current endpoints and remaining comparisons\n',
                        '## Current results and open problems\n')
    text = readme_section(text, 'Current results and open problems',
                          'etale-current-endpoints', summary,
                          before='Use and build' if '## Use and build\n' in text else 'Public API')
    return refresh_stacks_lean_links(text, files, selected_paths)


NUMBER_FIELD_AFFINE = 'Nyll/AnabelianGeometry/GrothendieckConjecture/Full/NumberField/AffineCurves/NumberFieldFullAffineIsom.lean'


def anabelian_readme(text, files, selected_paths):
    root = 'Nyll/AnabelianGeometry/'
    full = 'GrothendieckConjecture/Full/'
    steps = 'GrothendieckConjecture/MStep/'
    geo = 'GeometricFundamentalGroup/'
    results = (
        ('Affine étale Isom over a number field', NUMBER_FIELD_AFFINE,
         'numberFieldEtaleAffineCurveIsomEquiv',
         'For hyperbolic affine curves over a number field, curve isomorphisms correspond bijectively to continuous outer isomorphisms of the full étale fundamental groups over the absolute Galois group.'),
        ('Geometric three-step quotient in characteristic zero', root + steps + 'NumberField/ThreeStep/AffineCurves/NumberFieldThreeStepAffineIsom.lean',
         'finitelyGeneratedEtaleThreeStepAffineCurveIsomEquiv',
         'Over a field finitely generated over the rationals, the affine theorem relates curve isomorphisms to the actions on geometric abelianization induced by three-step outer isomorphisms.'),
        ('Marked full group over a finite field', root + full + 'FiniteField/AffineCurves/MarkedAffineCurveIsom.lean',
         'finiteField_marked_full_isomMap_bijective',
         'The affine curve isomorphism map is bijective for the marked full fundamental-group classes in the finite-field theorem.'),
        ('Three-step reconstruction over a finite field', root + steps + 'FiniteField/ThreeStep/AffineCurves/ThreeStepAffineCurveReconstruction.lean',
         'finiteField_threeStep_affine_scheme_isomorphism',
         'A compatible three-step group isomorphism yields an affine curve isomorphism under the hypotheses of the finite-field theorem.'),
        ('Mixed quotients over finitely generated fields', root + steps + 'NumberField/MixedQuotient/PuncturedCurves/FinitelyGeneratedMixedPuncturedCurveReconstruction.lean',
         'finitelyGeneratedMixedCurveReconstruction_of_isSepClosure',
         'With at least three geometric punctures on the source, a marked mixed isomorphism gives the full geometric abelian action of a unique curve isomorphism over a characteristic-zero finitely generated field.'),
        ('Mixed quotients over finite fields', root + steps + 'FiniteField/MixedQuotient/AffineCurves/MixedAffineCurveReconstruction.lean',
         'finiteField_mixed_reconstruction',
         'With at least three geometric punctures on the source and a prime in the selected set different from the characteristic, the reconstructed semilinear isomorphism realizes the marked first quotient up to geometric conjugation.'),
        ('The pro-ℓ metabelian Isom theorem', root + steps + 'GenusZero/Metabelian/PuncturedCurves/PuncturedGenusZeroIsom.lean',
         'genusZeroProPMetabelianIsomEquiv',
         'For hyperbolic genus-zero curves over a field finitely generated over the rationals, curve isomorphisms correspond to marked outer isomorphisms of the geometrically pro-ℓ metabelian groups.'),
    )
    title = text.splitlines()[0]
    badges = '\n'.join(line for line in text.splitlines() if line.startswith('[!['))
    overview = ('This Lean library studies how arithmetic étale fundamental groups determine curves. '
                'It includes affine reconstruction over number fields and finite fields, results for geometrically solvable quotients, '
                'and the structure of geometric fundamental groups in characteristic zero. '
                'The [mathematical guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/anabelian-geometry/) gives the statements and hypotheses.')
    rows = ['| Result | Mathematical content |', '| --- | --- |']
    for label, path, name, statement in results:
        target = readme_lean_link(files, selected_paths, path, name)
        rows.append('| ' + target.replace(f'[`{name}`]', f'[{label}]') + ' | ' + statement + ' |')
    api = re.search(r'^## Public API\s*$', text, re.M)
    require(api is not None, 'AnabelianGeometry README has no public API section')
    return '\n\n'.join([title, badges, overview, '## Main results', '\n'.join(rows), text[api.start():].lstrip()])


def current_mathematics_readme(text, files, selected_paths, primary):
    """Reviewed source-backed updates; partial endpoints never complete a chapter."""
    def link(family, relative, name):
        return readme_lean_link(files, selected_paths, f'Nyll/{family}/{relative}.lean', name)
    if primary == ['ClassFieldTheory']:
        text = readme_section(text, 'Scope', 'cft-scope',
            'Local class field theory covers nonarchimedean local fields. Global class field\n'
            'theory covers number fields and function fields over finite fields, including\n'
            'reciprocity, existence, norm subgroups, conductors and ray class fields.', before='Main results')
        # Keep the three settings at the same level, with source-backed main results.
        settings = (
            ('Local class field theory', 'Let K be a nonarchimedean local field.', (
                ('Finite abelian reciprocity',
                 'Theorems/LocalClassFieldTheory/FiniteAbelianLocalReciprocity',
                 'finiteAbelianLocalReciprocity',
                 'For each finite abelian extension L/K, a continuous surjective Artin map '
                 'Kˣ → Gal(L/K) has kernel N(Lˣ).'),
                ('Existence and classification',
                 'Theorems/LocalClassFieldTheory/FiniteAbelianLocalExistenceOrderIso',
                 'finiteAbelianLocalExistence_orderIso',
                 'Finite abelian extensions in a fixed separable closure correspond, '
                 'with reversed inclusion, to open finite-index subgroups of Kˣ via norms.'),
                ('Profinite reciprocity',
                 'Theorems/LocalClassFieldTheory/ProfiniteLocalReciprocity',
                 'profiniteLocalReciprocity',
                 'The topological profinite completion of Kˣ is isomorphic '
                 'to the abelianized absolute Galois group.'))),
            ('Global class field theory: number fields', 'Let K be a number field.', (
                ('Finite abelian reciprocity',
                 'Theorems/GlobalClassFieldTheory/FiniteAbelianGlobalReciprocity',
                 'finiteAbelianGlobalReciprocity',
                 'Each finite abelian extension L/K admits a modulus and a surjective '
                 'ray-class Artin map to Gal(L/K), sending prime classes away from '
                 'the modulus to arithmetic Frobenius.'),
                ('Class-field existence',
                 'Theorems/ConductorsAndRayClassFields/RayClassSubgroupExistence',
                 'rayClassSubgroup_existence',
                 'Every subgroup of a ray class group is the kernel of the '
                 'Frobenius-normalized Artin map of a finite abelian extension.'),
                ('Topological reciprocity',
                 'Theorems/GlobalClassFieldTheory/TopologicalGlobalReciprocity',
                 'topologicalGlobalReciprocity',
                 'The idèle class group modulo its identity component is isomorphic '
                 'as a topological group to the abelianized absolute Galois group.'))),
            ('Global class field theory: function fields',
             'Let K be a function field in one variable over a finite field k.', (
                ('Finite abelian reciprocity',
                 'Theorems/FunctionField/FiniteReciprocity',
                 'finiteAbelianGlobalReciprocityQuotient',
                 'For each finite abelian extension L/K, the Artin map identifies '
                 'C_K / N(C_L) with Gal(L/K), where C denotes the idèle class group.'),
                ('Class-field existence and uniqueness',
                 'Theorems/FunctionField/ClassField', 'existsUnique_classField',
                 'Every open finite-index subgroup of C_K in its usual topology is '
                 'the norm subgroup of a unique finite abelian extension in a fixed '
                 'separable closure.'),
                ('Profinite reciprocity',
                 'Definitions/FunctionField/ProfiniteReciprocity', 'profiniteReciprocity',
                 'The topological profinite completion of C_K is isomorphic '
                 'to the abelianized absolute Galois group.'))))
        sections = []
        for heading, hypotheses, rows in settings:
            table = []
            for label, relative, name, statement in rows:
                proof = link('ClassFieldTheory', relative, name).replace(
                    '[`' + name + '`]', '[' + label + ']')
                table.append(f'| {proof} | {statement} |')
            sections.append('### ' + heading + '\n\n' + hypotheses + '\n\n'
                            '| Result | Mathematical content |\n| --- | --- |\n' + '\n'.join(table))
        text = re.sub(r'^## (?:Function-field class field theory|Incomplete results)\n.*?(?=^## |\Z)',
                      '', text, flags=re.M | re.S)
        text = readme_section(text, 'Main results', 'cft-main-results',
                              '\n\n'.join(sections),
                              before='Included sources' if '## Included sources\n' in text else 'Public API')
        api = ('Import the complete library for local fields, number fields and function fields:\n\n'
               '```lean\nimport Nyll.ClassFieldTheory.All\n```\n\n'
               'For a smaller dependency set, import an individual result directly, for example:\n\n'
               '```lean\nimport Nyll.ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocity\n```\n\n'
               'The [Definitions](Nyll/ClassFieldTheory/Definitions/All.lean) and '
               '[Theorems](Nyll/ClassFieldTheory/Theorems/All.lean) facades provide the vocabulary '
               'and statements collected in those sublibraries; the full entry point above '
               'includes every maintained part of the development.')
        text = readme_section(text, 'Public API', 'cft-public-api', api)
    if primary == ['JacobianVarieties']:
        def jv(relative, name, label):
            return link('JacobianVarieties', 'Generalized/' + relative, name).replace(
                '[`' + name + '`]', '[' + label + ']')
        ordinary = jv('EmptyOrdinaryComparison', 'zeroDegreeOrdinaryComparison', 'Zero modulus')
        sheaf = jv('ExistingJacobianSheafRepresentation', 'groupSheafRepresentation', 'Picard-zero sheaf')
        scalar = jv('ScalarExtensionGroupScheme', 'groupActualScalarExtensionIso', 'field extensions')
        unpointed = jv('GeneralGroupPicardOneFactorization', 'exists_modulus_unique_picardOneFactor',
                       'Modulus existence and factorization')
        pointed = jv('GeneralGroupPointedFactorization', 'exists_modulus_unique_pointedGroupFactor',
                     'pointed form')
        conductor = jv('GeneralGroupLocalSymbolExistence',
                       'existsUnique_group_regularMap_modulus_classification', 'Least conductor')
        product = jv('GeneralGroupProductConductor', 'exists_group_regularMap_product_conductors',
                     'product formula')
        rows = [
            (ordinary + ' and ' + sheaf,
             'For a smooth proper geometrically integral curve over an arbitrary field, '
             'the zero-modulus generalized Jacobian is the ordinary Jacobian representing '
             'the fppf Picard-zero sheaf. The generalized construction commutes with ' + scalar + '.'),
            (unpointed + ' and its ' + pointed,
             'A morphism from a nonempty open of such a curve to a separated commutative '
             'group scheme locally of finite type admits a modulus and a unique equivariant '
             'factor through the Picard degree-one torsor for that modulus. The pointed form '
             'assumes a rational point in the open sent to the identity, and gives a group factor.'),
            (conductor + ' and ' + product,
             'Over an algebraically closed field in any characteristic, a least full conductor '
             'classifies the moduli of the point-value function extended by the identity outside '
             'the open. The conductor of a product is the coefficientwise maximum.'),
            ('[Tate-module comparison](Nyll/JacobianVarieties/Kummer/AbelJacobiTate.lean)',
             'Over an algebraically closed field of characteristic zero, a Picard representation '
             'and Abel–Jacobi morphism compatible with point line bundles induce a topological '
             'isomorphism π₁(C)ᵃᵇ ≃ T(J).')]
        text = re.sub(r'^## Generalized Jacobians\n.*?(?=^## |\Z)', '', text, flags=re.M | re.S)
        text = readme_section(text, 'Main results', 'jacobian-main-results',
            '| Result | Mathematical content |\n| --- | --- |\n' + '\n'.join(
                f'| {label} | {statement} |' for label, statement in rows))
        text = readme_section(text, 'Incomplete results', 'jacobian-remaining',
            'The positive-genus Abel–Jacobi closed immersion and the principal polarization\n'
            'are not yet formalized. Lie/differential and Witt comparisons, symmetric powers,\n'
            'analytic uniformization and pinching comparisons also remain open.')
        if 'Nyll/AlgebraicCurves/All.lean' not in selected_paths:
            text = text.replace('import Nyll.AlgebraicCurves.All\n', '')
    if primary == ['Papers']:
        # This paper moved to the private, unmaintained progress area. Its old
        # public prose and imports must not survive removal of the source tree.
        text = re.sub(r'The collection also includes an ongoing formalization of\n.*?\n\n',
                      '', text, flags=re.S)
        text = re.sub(r'^### Branched coverings of the projective line over the integers\n'
                      r'.*?(?=^## |\Z)', '', text, flags=re.M | re.S)
        text = re.sub(r'^\*\*Branched coverings of the projective line over the integers\*\*\n'
                      r'.*?(?=^## |\Z)', '', text, flags=re.M | re.S)
        text = text.replace('import Nyll.ShimizuYamaguchi26BranchedCoverings.All\n', '')
        former_ab = 'Nyll/Yamaguchi26AbfaithfulGalois/'
        former_coverings = 'Nyll/Yamaguchi26SolvableCoverings/'
        ab = 'Nyll/GaloisCohomology/FieldTheory/AbFaithfulness/'
        boundary = 'Nyll/EtaleFundamentalGroups/Inertia/CartierBoundary/'
        def named(path, name, label):
            return readme_lean_link(files, selected_paths, path, name).replace(
                '[`' + name + '`]', '[' + label + ']')
        # Keep the published labels and update both legacy and current line anchors.
        for former, path, name in (
            (former_ab + 'Theorem4Dot2HigherLocalFields.lean', ab + 'HigherLocalFields.lean',
             'higher_local_field_roots_and_abFaithful'),
            (former_coverings + 'Theorem2Dot5PerfectKernel.lean', boundary + 'PerfectKernel.lean',
             'boundaryKernel_topologicallyPerfect_and_prosolvableEquiv'),
            (former_coverings + 'Theorem2Dot6ResidualExtension.lean',
             boundary + 'ResidualRepresentationExtension.lean', 'representationExtension_iff_residue_and_unique')):
            paths = re.escape(former) + '|' + re.escape(path)
            pattern = r'\[([^\]\n]+)\]\((?:' + paths + r')(?:#L\d+)?\)'
            text = re.sub(pattern, lambda m: named(path, name, m[1]), text)
        absolute = ab + 'SolvableQuotients.lean'
        center = named(absolute, 'absoluteGalois_finiteStepSolvable_centerfree',
                       'Center-freeness (Corollary 6.6)')
        slim = named(absolute, 'absoluteGalois_finiteStepSolvable_slim_of_cyclotomic_and_cyclic_extensions',
                     'slimness')
        toral = ab + 'TorallyKummerFaithful.lean'
        fields = '; '.join(named(path, name, label) for path, name, label in (
            (toral, 'torallyKummerFaithful_finiteStepSolvable_slim', 'Toral fields'),
            (ab + 'FinitelyGeneratedSolvableQuotients.lean', 'finitelyGenerated_finiteStepSolvable_slim',
             'Finitely generated fields'),
            (ab + 'SubpadicSolvableQuotients.lean', 'subpadic_finiteStepSolvable_slim', 'Sub-p-adic fields'),
            (ab + 'HigherLocalSolvableQuotients.lean', 'higherLocalField_finiteStepSolvable_slim',
             'Higher local fields')))
        rows = [
            (former_ab + 'Theorem6Dot6AbsoluteCenter.lean', absolute,
             '| ' + center + ' ; ' + slim + ' | For every m ≥ 2, ab-faithfulness '
             'of the absolute Galois group implies center-freeness of its maximal m-step solvable '
             'quotient in any characteristic. Slimness additionally assumes infinite p-primary '
             'cyclotomic extensions for p different from the characteristic, and a cyclic '
              'degree-p extension in characteristic p. |'),
            (former_ab + 'Theorem6Dot7FieldSlimExamples.lean', toral,
             '| ' + fields + ' | For every m ≥ 2, slimness is proved directly for '
             'infinite fields finitely generated over their prime field, fields embedding into '
             'a finitely generated extension of Q_p, and positive-dimensional higher local fields. '
             'The separate toral application assumes characteristic zero, toral '
             'Kummer-faithfulness and ab-faithfulness. Slimness means every open subgroup '
             'has trivial centralizer in the ambient quotient. |')]
        for former, path, row in rows:
            if former not in text and path not in text:
                continue
            paths = re.escape(former) + '|' + re.escape(path)
            pattern = r'^\| [^\n]*\]\((?:' + paths + r')(?:#L\d+)?\)[^\n]*\|$'
            text, count = re.subn(pattern, lambda _: row, text, flags=re.M)
            require(count == 1, 'Expected one research-paper result row: ' + path)
    if primary == ['AnabelianGeometry']:
        def relocated_link(paths, declaration):
            path = next((path for path in paths if path in files), paths[0])
            return readme_lean_link(files, selected_paths, path, declaration)

        genus_zero = relocated_link(
            GENUS_ZERO_WEAK_ISOM_PATHS, 'exists_schemeIso_of_genusZero_arithmeticFundamentalGroupEquiv')
        genus_zero_dir = 'Nyll/AnabelianGeometry/GrothendieckConjecture/Full/GenusZero/'
        rational = relocated_link(
            (genus_zero_dir + 'PuncturedCurves/RationalConfigurationReconstruction.lean',
             genus_zero_dir + 'RationalConfigurationReconstruction.lean',
             'Nyll/AnabelianGeometry/WeightFiltration/RationalConfigurationNakamura.lean'),
            'exists_projectiveTransformation_with_inertia_of_arithmeticFundamentalGroupEquiv')
        geometry = 'Nyll/AnabelianGeometry/GeometricFundamentalGroup/'
        for curves, name in (('OpenCurves', 'OpenCurveSlim'), ('ProperCurves', 'ProperCurveSlim')):
            old_path = geometry + name + '.lean'
            new_path = geometry + curves + '/' + name + '.lean'
            if new_path in files and old_path in text:
                require(new_path in selected_paths, 'README endpoint is not included: ' + new_path)
                text = re.sub(r'\]\(' + re.escape(old_path) + r'(?=#L\d+\)|\))',
                              '](' + new_path, text)
        text = text.replace(
            'A Lean 4 library **under development**, aiming to formalize the Grothendieck\n'
            'conjecture for hyperbolic curves. It currently develops geometric étale\n'
            'fundamental groups, their slimness, and explicit genus-zero calculations.',
            'A Lean 4 library proving genus-zero weak reconstruction over finitely generated fields of characteristic zero,\n'
            'geometric fundamental-group slimness, and explicit genus-zero calculations.\n'
            'Weak reconstruction establishes a curve isomorphism; realizing the supplied\n'
            'group isomorphism and the full Grothendieck correspondence remain further goals.')
        text = readme_section(text, 'Scope', 'anabelian-scope',
            'The arithmetic results concern smooth geometrically integral genus-zero curves\n'
            'over fields finitely generated over the rationals with at least three geometric punctures. The geometric\n'
            'slimness and fundamental-group calculations below concern algebraically closed\n'
            'fields of characteristic zero.')
        content = ('Let k be a number field and let U₁ and U₂ be opens in smooth proper\n'
                   'geometrically integral curves of geometric genus zero, each with at least\n'
                   'three geometric boundary points. A continuous isomorphism of their pointed\n'
                   'arithmetic fundamental groups commuting with the maps to G_k implies that\n'
                   'U₁ and U₂ are isomorphic over k: ' + genus_zero + '.\n\n'
                   'For complements of finite sets of at least three k-rational points on\n'
                   'the projective line, ' + rational + ' also constructs a projective\n'
                   'linear transformation carrying one puncture set to the other, together\n'
                   'with the puncture bijection characterized by geometric inertia conjugacy.\n\n'
                   'These are weak reconstruction results in the direction of\n'
                   '[Nakamura’s genus-zero theorem](https://doi.org/10.1515/crll.1990.411.205):\n'
                   'the conclusion produces a curve isomorphism. It does not identify its\n'
                   'induced fundamental-group map with the supplied isomorphism.')
        if '\n### Existing main results\n' in text:
            paths = '|'.join(re.escape(path) for path in GENUS_ZERO_WEAK_ISOM_PATHS)
            target = genus_zero.split('](', 1)[1]
            text, count = re.subn(r'\]\((?:' + paths + r')(?:#L\d+)?\)',
                                  lambda _: '](' + target, text)
            require(count > 0, 'Missing existing genus-zero reconstruction link')
        else:
            text = readme_section(text, 'Genus-zero arithmetic reconstruction',
                                  'anabelian-genus-zero', content, before='Main results')
        text = readme_section(text, 'Incomplete results', 'anabelian-reconstruction',
            'Realization of a prescribed arithmetic fundamental-group isomorphism by the\n'
            'reconstructed curve map, uniqueness in that correspondence, and reconstruction\n'
            'for general hyperbolic curves of positive genus or more general finitely\n'
            'generated characteristic-zero fields remain unfinished.')
    if primary == ['EtaleFundamentalGroups', 'EtaleCohomology']:
        text = current_stacks_readme(text, files, selected_paths)
    return text


def readme_for_extract(text, files, selected_paths, primary, source_sha=None):
    """Preserve prose outside reviewed presentation, credit and mathematical blocks.

    Dependency inventories live in the publication manifest and source notices.
    No commit SHA is embedded: unchanged selected source gives unchanged prose.
    """
    require(source_sha is None or SHA.fullmatch(source_sha), 'Invalid canonical source SHA')
    _, pi1, anthropic, other = selected_records(files, selected_paths)
    text = text.replace('\r\n', '\n')
    text = re.sub(r'<!-- nyll-publication:distribution:begin -->.*?'
                  r'<!-- nyll-publication:distribution:end -->\s*', '', text, flags=re.S)
    text = re.sub(r'^## Included sources\n.*?(?=^## |\Z)', '', text, flags=re.M | re.S)
    text = text.replace('Bundled dependencies use the same `Nyll` imports as the complete library.', '')
    text = re.sub(r'The class-field-theory modules use Mathlib and the bundled\n.*?foundations\.\n',
                  '', text, flags=re.S)
    if primary == ['AnabelianGeometry'] and NUMBER_FIELD_AFFINE in selected_paths:
        text = anabelian_readme(text, files, selected_paths)
    else:
        text = current_mathematics_readme(text, files, selected_paths, primary)
        text = presentation(text, primary)
    text = installation(text, primary, files)
    license_lines = ['Apache License 2.0. See [LICENSE](LICENSE).']
    credits = []
    if pi1:
        credits.append('[pi1](https://github.com/chrisflav/pi1)')
    if anthropic:
        credits.append("[Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem)")
    if credits:
        license_lines += ['', 'Included adaptations from ' + ' and '.join(credits) +
                          ' retain their source-specific copyrights and authors.',
                          'The included-file inventories and preserved upstream notices are in [NOTICE](NOTICE).']
    elif other:
        license_lines += ['', 'Additional source-specific credits are preserved in [NOTICE](NOTICE).']
    def initial_license(text, block):
        text, count = re.subn(r'(^## License(?: and acknowledgements)?\n).*?(?=^## |\Z)',
            lambda m: m.group(1) + '\n' + block + '\n', text, flags=re.M | re.S)
        require(count == 1, 'Expected exactly one README license section')
        return text
    text = managed_block(text, 'credits', '\n'.join(license_lines), initial_license)
    def fix_all(match):
        path = match.group(1)
        if path in selected_paths:
            return match.group(0)
        directory = path[:-len('All.lean')]
        require(any(p.startswith(directory) for p in selected_paths),
                'README references a removed dependency: ' + path)
        return '](' + directory + ')'
    text = re.sub(r'\]\((Nyll/[^)]+/All\.lean)\)', fix_all, text)
    if 'ShimizuYamaguchi26BranchedCoverings' in primary:
        text = branched_coverings_readme(text, files, selected_paths)
    return encoded(text)


def sawin_verification_readme(text):
    """Remove obsolete expanded-extract counts without changing historical evidence."""
    text = text.replace('\r\n', '\n')
    text = text.replace('`source-manifest.json`: the exact SHA-pinned 4,141-module closure.',
                        '`source-manifest.json`: the exact SHA-pinned module closure listed in `moduleRows`.')
    old = ('- `historical-partial-baseline.json`: 31 pre-existing compiler-generated recursion declarations\n'
           '  and their exact source, copyright-header, and body hashes. Seven belonged to\n'
           '  the previous extract; the expanded dependency families contribute another\n'
           '  eleven from ProCGroups and thirteen from SchemeTheory. The baseline records\n'
           '  each declaration and the immutable source commit used for the compiler audit.')
    new = ('- `historical-partial-baseline.json`: the pre-existing compiler-generated recursion\n'
           '  declarations in the current import closure, with exact source, copyright-header,\n'
           '  and body hashes. The original compiler-audit commits are retained as historical\n'
           '  evidence; the baseline membership matches the current source manifest.')
    return encoded(text.replace(old, new))


def local_markdown_links(document_path, data, available_paths):
    """Report broken relative Markdown paths; root/external/anchor URLs are distinguished."""
    missing = []
    for target in re.findall(r'\]\(([^\s)]+)(?:\s+"[^"]*")?\)', data.decode('utf-8')):
        parsed = urlsplit(target.strip('<>'))
        if parsed.scheme or parsed.netloc or not parsed.path:
            continue
        rel = unquote(parsed.path)
        path = posixpath.normpath(posixpath.join(posixpath.dirname(document_path), rel))
        if path in available_paths or any(p.startswith(path.rstrip('/') + '/') for p in available_paths):
            continue
        missing.append({'document': document_path, 'target': target, 'resolved': path})
    return missing
