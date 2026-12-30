#!/usr/bin/env python3
"""Build-free Lake TOML source inventory. This lexical audit is not a proof checker."""
from __future__ import annotations
import argparse
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tomllib

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")
HEADER_WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
HEADER_MODIFIERS = {"noncomputable", "private", "protected", "unsafe", "partial",
                    "nonrec", "public", "meta", "local", "scoped"}
BODY_COMMANDS = {
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
    "axiom", "opaque", "constant", "namespace", "section", "end", "universe", "universes",
    "variable", "variables", "open", "export", "attribute", "include", "omit", "set_option",
    "syntax", "macro", "macro_rules", "elab", "elab_rules", "initialize", "builtin_initialize",
    "example", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "run_cmd",
    "mutual", "deriving", "declare_syntax_cat", "register_option", "with_weak_namespace",
    "alias", "notation3", "unif_hint", "assert_not_exists", "assert_not_imported",
}
FORBIDDEN = re.compile(r"(?<![\w'.])(?:sorry|admit|native_decide|axiom)(?![\w'])")
# In Lean 4, "constant" also names genuine functions such as constant sheaves.
# Only a declaration command is suspect. All axiom declarations are checked
# again in the elaborated environment, including those introduced by macros.
CONSTANT_COMMAND = re.compile(
    r"(?m)^[ \t]*(?:(?:@\[[^\n\]]*\]|public|private|protected|noncomputable)\s+)*"
    r"constant\s+[\w'][\w'.]*\s*(?=:|\([^()\n]*:[^()\n]*\)\s*:|\{[^{}\n]*:[^{}\n]*\}\s*:)"
)
LIMITATION = ("Static lexical/configuration checks do not establish proof safety. "
              "They do not elaborate Lean, expand macros, resolve external modules, "
              "or verify compiled proof terms. Run the private-level axiom inventory, "
              "the Lean kernel checker, and the independent checker on the same source snapshot.")
PUBLISHED_PAPER_ROOTS = ('Nyll.Papers.Yamaguchi26AbfaithfulGalois', 'Nyll.Papers.Yamaguchi26SolvableCoverings')


SUPPLEMENTAL_ROOTS = ('Nyll.GaloisCohomology.ProP.All', 'Nyll.GaloisCohomology.Dimension.All', 'Nyll.GaloisCohomology.ClosedShapiro.All', 'Nyll.GaloisCohomology.FiniteQuotientCohomology.All', 'Nyll.Papers.KerzSchmidt09HigherDimensionalClassFieldTheory', 'Nyll.ModuliOfCurves.Belyi.Projective', 'Nyll.Papers.Yamaguchi26MetabelianGeometryI', 'Nyll.Papers.Achinger17WildRamification')


def canonical_primary_order(ordered, primary):
    """Use the two published indexes for the paper extract and library aggregates elsewhere."""
    if primary == list(PUBLISHED_PAPER_ROOTS):
        return 'Papers' in ordered
    primary = [p for p in primary if p not in SUPPLEMENTAL_ROOTS]
    return bool(primary) and primary == ['Nyll.' + owner + '.All' for owner in ordered
                       if 'Nyll.' + owner + '.All' in primary]


RESERVED_OWNERS = {"all-selected", "primary", "repaired", "repaired-outside-primary", ".", ".."}


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            if key in out:
                raise ValueError(f"Duplicate JSON key: {key}")
            out[key] = value
        return out
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def valid_name(value):
    return isinstance(value, str) and bool(NAME.fullmatch(value))


def prefix_of(prefix, name):
    return name == prefix or name.startswith(prefix + ".")


def header_imports(source):
    """Return (module, start, end) for Lean's header, preserving source offsets.

    Follow the pinned Lean Parser.Module.Syntax grammar, including arbitrary
    whitespace/comments between header tokens. Read one module per import, and
    stop at the first recognized body command so quotations and strings in
    declarations cannot create dependencies. Unsupported header spellings fail
    closed. As in the guide parser, escaped/Unicode module names are unsupported.
    """
    position, size = (1 if source.startswith("\ufeff") else 0), len(source)

    def fail(message, start):
        line = source.count("\n", 0, start) + 1
        raise ValueError(f"Unsupported or malformed Lean header at line {line}: {message}")

    def token():
        nonlocal position
        while position < size:
            if source[position].isspace():
                position += 1
            elif source.startswith("--", position):
                end = source.find("\n", position + 2)
                position = size if end < 0 else end + 1
            elif source.startswith("/-", position):
                start, depth, position = position, 1, position + 2
                while depth and position < size:
                    if source.startswith("/-", position):
                        depth, position = depth + 1, position + 2
                    elif source.startswith("-/", position):
                        depth, position = depth - 1, position + 2
                    else:
                        position += 1
                if depth:
                    fail("unterminated comment", start)
            else:
                break
        start = position
        if position == size:
            return "", start, start
        match = HEADER_WORD.match(source, position)
        if match:
            position = match.end()
            return match.group(), start, position
        if source.startswith("@[", position):
            position += 2
            return "@[", start, position
        position += 1
        return source[start], start, position

    word, start, end = token()
    modular = word == "module"
    if modular:
        word, start, end = token()
    if word == "prelude":
        word, start, end = token()
    imports = []
    reserved = BODY_COMMANDS | HEADER_MODIFIERS | {"import", "module", "prelude", "all"}
    while word:
        modifiers = []
        while word in HEADER_MODIFIERS:
            modifiers.append(word)
            word, start, end = token()
        if word != "import":
            if word in BODY_COMMANDS or (not modifiers and word in {"@[", "#"}):
                return imports
            fail(f"unexpected token {word!r}", start)
        if modifiers not in ([], ["public"], ["meta"], ["public", "meta"]):
            fail("unsupported import modifiers", start)
        if modifiers and not modular:
            fail("import modifiers require 'module'", start)
        word, start, end = token()
        if word == "all":
            if not modular or "public" in modifiers:
                fail("'import all' requires 'module' and cannot be public", start)
            word, start, end = token()
        if not valid_name(word) or word in reserved:
            fail(f"expected a supported module name, found {word!r}", start)
        imports.append((word, start, end))
        word, start, end = token()
    return imports


def mask_noncode(text):
    """Mask nested comments, strings and escaped identifiers; preserve line offsets."""
    out = list(text)
    i, depth, string, escaped, quoted = 0, 0, False, False, False
    while i < len(text):
        ch, two = text[i], text[i:i + 2]
        if depth:
            if two == "/-":
                out[i:i + 2] = "  "; depth += 1; i += 2; continue
            if two == "-/":
                out[i:i + 2] = "  "; depth -= 1; i += 2; continue
            if ch != "\n": out[i] = " "
        elif string:
            if ch != "\n": out[i] = " "
            if escaped: escaped = False
            elif ch == "\\": escaped = True
            elif ch == '"': string = False
        elif quoted:
            if ch != "\n": out[i] = " "
            if ch == "»": quoted = False
        elif two == "--":
            end = text.find("\n", i)
            if end < 0: end = len(text)
            out[i:end] = " " * (end - i); i = end; continue
        elif two == "/-":
            out[i:i + 2] = "  "; depth = 1; i += 2; continue
        elif ch == '"':
            out[i] = " "; string = True
        elif ch == "«":
            out[i] = " "; quoted = True
        i += 1
    if depth or string or quoted:
        raise ValueError("Unterminated comment, string, or escaped identifier.")
    return "".join(out)


def source_policy(clean):
    errors = []
    if re.search(r"(?<![\w'.])set_option(?![\w'])", clean):
        errors.append("Source set_option is forbidden; use package-wide Lake options.")
    if re.search(r"(?<![\w'.])(?:unsafe|partial|nolint)(?![\w'])", clean):
        errors.append("Unsafe/partial declarations and nolint suppression are forbidden.")
    return errors


def glob_matches(glob, module):
    if glob.endswith(".+"): return module.startswith(glob[:-2] + ".")
    if glob.endswith(".*"): return prefix_of(glob[:-2], module)
    return module == glob


def physical_sources(root, config, error):
    """Discover the maintained physical inventory for both audits and snapshot guards."""
    excluded_dirs = set(config.get("excludedDirectories", [".git", ".lake"]))
    excluded_paths = [Path(p).as_posix().rstrip("/") for p in config.get("excludedPaths", [])]
    def excluded(relative):
        return any(prefix == relative or relative.startswith(prefix + "/") for prefix in excluded_paths)
    files, skipped = [], []
    for directory, dirs, names in os.walk(root, followlinks=False):
        base = Path(directory)
        kept = []
        for name in sorted(dirs):
            path = base / name; relative = path.relative_to(root).as_posix()
            if name in excluded_dirs or excluded(relative):
                skipped.append(relative)
            elif path.is_symlink():
                error("symlink", "Nonexcluded symlink directories are unsupported.", path=relative)
            else: kept.append(name)
        dirs[:] = kept
        for name in sorted(names):
            path = base / name; relative = path.relative_to(root).as_posix()
            if path.suffix != ".lean" or excluded(relative): continue
            if path.is_symlink():
                error("symlink", "Nonexcluded Lean source symlinks are unsupported.", path=relative)
            else: files.append(path)
    return files, skipped


def analyze_snapshot(root, config):
    root = Path(root).resolve()
    errors, warnings = [], []
    def error(kind, message, **context):
        errors.append(dict(kind=kind, message=message, **context))
    def inside(relative):
        path = (root / relative).resolve()
        if not path.is_relative_to(root):
            raise ValueError(f"Path escapes package root: {relative}")
        return path

    owners = config["owners"]
    roots = config["roots"]
    excluded_dirs = set(config.get("excludedDirectories", [".git", ".lake"]))
    excluded_paths = [Path(p).as_posix().rstrip("/") for p in config.get("excludedPaths", [])]
    external = config.get("externalModuleRoots", ["Mathlib", "Lean", "Init", "Std", "Batteries"])
    repaired = config.get("repairedModules", [])
    if not isinstance(owners, dict) or not owners:
        raise ValueError("owners must be a nonempty object mapping labels to module-prefix arrays.")
    for label, prefixes in owners.items():
        if (not re.fullmatch(r"[A-Za-z0-9_.-]+", label) or label in RESERVED_OWNERS
                or not isinstance(prefixes, list) or not prefixes or not all(map(valid_name, prefixes))):
            raise ValueError(f"Invalid owner specification: {label}")
    for label, names in [("roots", roots), ("externalModuleRoots", external), ("repairedModules", repaired)]:
        if not isinstance(names, list) or not all(map(valid_name, names)) or len(set(names)) != len(names):
            raise ValueError(f"{label} must contain distinct simple module names.")
    if not roots: raise ValueError("roots must not be empty.")
    for part in excluded_dirs:
        if not isinstance(part, str) or not part or "/" in part or "\\" in part or part in {".", ".."}:
            raise ValueError("excludedDirectories must contain directory basenames.")
    for relative in excluded_paths: inside(relative)

    if (root / "lakefile.lean").exists():
        raise ValueError("lakefile.lean is unsupported, including packages containing both Lake formats.")
    lake_path = root / "lakefile.toml"
    lake = tomllib.loads(lake_path.read_text(encoding="utf-8"))
    options = lake.get("leanOptions", {})
    expected_options = {
        "autoImplicit": False,
        "linter": {"unusedVariables": True, "missingDocs": True},
        "weak": {"linter": {"mathlibStandardSet": True}},
    }
    for key, value in expected_options.items():
        if options.get(key) != value:
            error("lake-options", "Required centralized elaboration/linter options differ.", option=key)
    if any(lib.get("leanOptions") for lib in lake.get("lean_lib", [])):
        error("lake-options", "Library-local options must not override centralized checks.")
    lock_path = root / "lake-manifest.json"
    lock = load_json(lock_path)
    expected_lean, expected_mathlib = config["leanToolchain"], config["mathlibRevision"]
    expected_url = config.get("mathlibRepository", "https://github.com/leanprover-community/mathlib4")
    if not re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?", expected_lean):
        raise ValueError("leanToolchain must be an exact release or release candidate, not stable/nightly.")
    if not isinstance(expected_mathlib, str) or not SHA.fullmatch(expected_mathlib):
        raise ValueError("mathlibRevision must be a lowercase 40-hex commit.")
    actual_lean = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if actual_lean != expected_lean:
        error("lean-pin", "lean-toolchain differs from the configured fixed release.", actual=actual_lean)
    requirements = [p for p in lake.get("require", []) if p.get("name") == "mathlib"]
    if len(requirements) != 1:
        error("mathlib-require", "Exactly one direct mathlib requirement is required.")
    else:
        requirement = requirements[0]
        if requirement.get("rev") != expected_mathlib or not SHA.fullmatch(str(requirement.get("rev", ""))):
            error("mathlib-require-pin", "Direct mathlib rev must equal the fixed 40-hex commit.")
        git = requirement.get("git")
        url = git.get("url") if isinstance(git, dict) else git
        if "path" in requirement or (url and str(url).removesuffix(".git") != expected_url.removesuffix(".git")):
            error("mathlib-require-source", "mathlib must use the configured Git repository.")
        if not url and requirement.get("scope") != "leanprover-community":
            error("mathlib-require-source", "Unsupported mathlib source; use explicit git or community scope.")
    packages = lock.get("packages", [])
    package_names = [p.get("name") for p in packages]
    if len(package_names) != len(set(package_names)):
        error("lock-duplicate", "Duplicate package names in lake-manifest.json.")
    for package in packages:
        if package.get("type") != "git":
            error("lock-source", "Only Git lock entries are supported by this static gate.", package=package.get("name"))
        elif not SHA.fullmatch(str(package.get("rev", ""))):
            error("lock-revision", "Every resolved Git rev must be a fixed 40-hex commit.", package=package.get("name"))
    mathlibs = [p for p in packages if p.get("name") == "mathlib"]
    if len(mathlibs) != 1 or mathlibs[0].get("rev") != expected_mathlib:
        error("mathlib-lock-pin", "Resolved mathlib must equal the configured commit.")
    elif str(mathlibs[0].get("url", "")).removesuffix(".git") != expected_url.removesuffix(".git"):
        error("mathlib-lock-source", "Resolved mathlib repository differs from the configured repository.")
    # inputRev may legitimately be main/tag for inherited mathlib dependencies; resolved rev is checked.

    package_src = inside(lake.get("srcDir", "."))
    libraries = []
    for lib in lake.get("lean_lib", []):
        name = lib.get("name")
        lib_roots = lib.get("roots", [name])
        globs = lib.get("globs", lib_roots)
        if not valid_name(name) or not all(map(valid_name, lib_roots)):
            raise ValueError("Unsupported lean_lib name/roots; only simple dotted names are supported.")
        if not isinstance(globs, list) or not all(valid_name(g[:-2] if g.endswith((".+", ".*")) else g) for g in globs):
            raise ValueError(f"Unsupported glob in {name}; use a name, Name.+, or Name.*.")
        source = (package_src / lib.get("srcDir", ".")).resolve()
        if not source.is_relative_to(root): raise ValueError(f"Library source directory escapes root: {name}")
        libraries.append(dict(name=name, roots=lib_roots, globs=globs, source=source))
    if not libraries: raise ValueError("No supported lean_lib configuration found.")

    if "stacksRevision" in config:
        pin = config["stacksRevision"]
        url = "https://github.com/n-yamaguchi-0729/Stacks.git"
        pulls = [p for p in lake.get("require", []) if p.get("name") == "Stacks"]
        locks = [p for p in packages if p.get("name") == "Stacks"]
        if (not SHA.fullmatch(pin) or len(pulls) != 1 or len(locks) != 1 or
            pulls[0].get("rev") != pin or pulls[0].get("git") != url or
            locks[0].get("rev") != pin or locks[0].get("url") != url or
            locks[0].get("configFile") != "lakefile.toml" or locks[0].get("subDir") is not None):
            error("stacks-pin", "The Stacks dependency must match the audited upstream source.")
    files, skipped = physical_sources(root, config, error)
    rows, texts, hashes = {}, {}, {}
    for path in sorted(files):
        relative = path.relative_to(root).as_posix()
        candidates = set()
        for lib in libraries:
            if not path.is_relative_to(lib["source"]): continue
            module = ".".join(path.relative_to(lib["source"]).with_suffix("").parts)
            if not valid_name(module): continue
            local = any(prefix_of(p, module) for p in lib["roots"]) or any(glob_matches(g, module) for g in lib["globs"])
            buildable = any(glob_matches(g, module) for g in lib["globs"]) or any(
                prefix_of(p, module) and any(glob_matches(g, p) for g in lib["globs"]) for p in lib["roots"])
            if local: candidates.add((module, buildable))
        modules = {candidate[0] for candidate in candidates}
        if len(modules) != 1:
            error("source-mapping", "Physical source has no unique local Lake module mapping.", path=relative, candidates=sorted(modules))
            continue
        module = next(iter(modules))
        if not any(b for m, b in candidates if m == module):
            error("not-buildable", "Maintained source is not buildable under Lake roots/globs.", path=relative, module=module)
        labels = (["EntryPoint"] if module in {"Nyll", "Nyll.All"} else
                  [owner for owner, prefixes in owners.items() if owner != "EntryPoint"
                   and any(prefix_of(p, module) for p in prefixes)])
        if len(labels) != 1:
            error("owner-mapping", "Module must have exactly one configured owner.", module=module, owners=labels)
            continue
        if module in rows:
            error("duplicate-module", "Multiple physical files map to one module.", module=module, path=relative)
            continue
        rows[module] = {"owner": labels[0], "path": relative}
        hashes[relative] = sha256(path)
        texts[module] = path.read_text(encoding="utf-8")
    if not rows: error("empty-scope", "No maintained modules were selected.")
    for owner in owners:
        if not any(row["owner"] == owner for row in rows.values()):
            error("empty-owner", "Configured owner has no maintained source.", owner=owner)

    graph = {module: set() for module in rows}
    external_imports, import_count = set(), 0
    local_roots = {prefix.split(".")[0] for prefixes in owners.values() for prefix in prefixes}
    module_imports = {}
    for module, text in texts.items():
        path = rows[module]["path"]
        try: clean = mask_noncode(text)
        except ValueError as exc:
            error("lexical-unsupported", str(exc), path=path); continue
        for finding in CONSTANT_COMMAND.finditer(clean):
            error("forbidden-source-token", "constant declaration", path=path, line=clean.count("\n", 0, finding.start()) + 1)
        for finding in FORBIDDEN.finditer(clean):
            error("forbidden-source-token", finding.group(), path=path, line=clean.count("\n", 0, finding.start()) + 1)
        if re.search(r"(?<![\w'.])set_option(?![\w'])", clean):
            error("source-option", "Source set_option is forbidden; options are centralized in Lake.", path=path)
        if config.get("enforceSourcePolicy", False):
            for message in source_policy(clean):
                error("source-policy", message, path=path)
        try:
            module_imports[module] = header_imports(text)
        except ValueError as exc:
            error("import-unsupported", str(exc), path=path)
            continue
        for target, start, _ in module_imports[module]:
            line_no = text.count("\n", 0, start) + 1
            import_count += 1
            if target in rows: graph[module].add(target)
            elif target.split(".")[0] in local_roots or not any(prefix_of(p, target) for p in external):
                error("unresolved-local-import", "Import has no included local source or explicitly allowed external prefix.", module=module, target=target, line=line_no)
            else: external_imports.add(target)
    # Public extracts register only primary roots. Dependency families may be partial,
    # with no All.lean at all. Physical closure is still audited below from Nyll.
    if "primaryRoots" in config:
        primary = config["primaryRoots"]
        ordered = config.get("orderedLibraries", [])
        depths = config.get("depths", {})
        if (not isinstance(primary, list) or not primary or
                not all(valid_name(name) for name in primary) or len(set(primary)) != len(primary)):
            raise ValueError("primaryRoots must be distinct nonempty module names.")
        published_indexes = primary == list(PUBLISHED_PAPER_ROOTS)
        library_aggregates = all(name in SUPPLEMENTAL_ROOTS or name.startswith("Nyll.") and name.endswith(".All")
                                 and len(name.split(".")) == 3 for name in primary)
        if roots != ["Nyll"] or not (published_indexes or library_aggregates):
            error("public-primary-roots", "Public entry policy must name primary library roots.")
        actual_owners = {row["owner"] for row in rows.values()} - {"EntryPoint"}
        if (not isinstance(ordered, list) or len(set(ordered)) != len(ordered)
                or set(ordered) != actual_owners or set(depths) != actual_owners):
            error("public-owner-policy", "Physical owners differ from ordered library/depth policy.")
        elif any(not isinstance(depths[owner], int) or isinstance(depths[owner], bool)
                 or depths[owner] < 1 for owner in ordered):
            error("public-depth-policy", "Library depths must be positive integers.")
        else:
            if [depths[owner] for owner in ordered] != sorted(depths.values()):
                error("public-depth-order", "Library order is not shallow to deep.")
            if not canonical_primary_order(ordered, primary):
                error("public-primary-order", "Primary roots differ from canonical library order.")
            for name, deps in graph.items():
                if name in {"Nyll", "Nyll.All"}:
                    continue
                for dep in deps:
                    if dep in {"Nyll", "Nyll.All"} or (
                            depths[rows[dep]["owner"]] > depths[rows[name]["owner"]]):
                        error("reverse-depth-import", "Import points to a deeper library or entry.",
                              module=name, target=dep)
        if "Nyll.All" in texts:
            actual = [name for name, _, _ in module_imports.get("Nyll.All", [])]
            if actual != primary:
                error("public-root-order", "Nyll.All must import exactly the primary roots.",
                      expected=primary, actual=actual)
        if "Nyll" in graph and graph["Nyll"] != {"Nyll.All"}:
            error("public-entry", "Nyll must import only Nyll.All.")
        expected_globs = ["Nyll.All", "Nyll"] + ["Nyll." + owner + ".+" for owner in ordered]
        if len(libraries) != 1 or libraries[0]["name"] != "Nyll" or (
                libraries[0]["globs"] != expected_globs):
            error("public-globs", "Lake globs differ from the physical-family order.")
    for module in roots + repaired:
        if module not in rows:
            error("missing-requested-module", "Requested root/subset module is absent from maintained sources.", module=module)
    reachable, todo = set(), deque(roots)
    while todo:
        module = todo.popleft()
        if module in reachable or module not in graph: continue
        reachable.add(module); todo.extend(sorted(graph[module]))
    unreachable = sorted(set(rows) - reachable)
    if unreachable:
        error("unreachable-sources", "All maintained local sources must be reachable from the explicit roots.", modules=unreachable)
    # Kahn's algorithm flags a local import cycle (and any declarations depending on it).
    incoming = {module: len(deps) for module, deps in graph.items()}
    dependents = {module: [] for module in graph}
    for module, deps in graph.items():
        for dep in deps: dependents[dep].append(module)
    ready = deque(module for module, degree in incoming.items() if degree == 0)
    while ready:
        module = ready.popleft()
        for user in dependents[module]:
            incoming[user] -= 1
            if incoming[user] == 0: ready.append(user)
    cyclic = sorted(module for module, degree in incoming.items() if degree)
    if cyclic: error("import-cycle", "Local cycle or dependence on a local cycle.", modules=cyclic)
    manifest = {"roots": roots, "moduleRows": dict(sorted(rows.items()))}
    if repaired: manifest["repairedModules"] = repaired
    report = {
        "schemaVersion": 1, "staticPassed": not errors, "proofSafetyEstablished": False,
        "limitation": LIMITATION, "supportedConfiguration": "Lake TOML; simple module names; tokenized Lean headers; Git lock entries",
        "packageRoot": str(root), "moduleCount": len(rows), "physicalMaintainedLeanFiles": len(files),
        "allPhysicalSourcesMapped": len(rows) == len(files),
        "ownerModuleCounts": dict(sorted(Counter(row["owner"] for row in rows.values()).items())),
        "importCount": import_count, "externalImports": sorted(external_imports), "externalImportsResolved": False,
        "excludedDirectories": sorted(excluded_dirs), "excludedPaths": excluded_paths,
        "skippedDirectoryRoots": skipped, "sourceSha256": dict(sorted(hashes.items())),
        "configurationSha256": {name: sha256(root / name) for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]},
        "fixedLean": expected_lean, "fixedMathlibRevision": expected_mathlib,
        "resolvedGitRevisions": {p.get("name"): p.get("rev") for p in packages},
        "inheritedInputRevPolicy": "Symbolic inherited inputRev is allowed; every resolved Git rev must be 40-hex.",
        "errors": errors, "warnings": warnings,
    }
    return manifest, report, graph


def analyze(root, config):
    """Compatibility API for consumers needing only the manifest and audit report."""
    manifest, report, _ = analyze_snapshot(root, config)
    return manifest, report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True)
    parser.add_argument("--config", required=True)
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--report", required=True)
    parser.add_argument("--check-manifest")
    args = parser.parse_args(argv)
    try:
        manifest, report = analyze(args.root, load_json(args.config))
        if args.check_manifest and load_json(args.check_manifest) != manifest:
            report["errors"].append({"kind": "manifest-mismatch", "message": "Existing manifest differs from all maintained physical sources/configured roots."})
            report["staticPassed"] = False
        report["auditConfigSha256"] = sha256(args.config)
        if report["staticPassed"]:
            Path(args.manifest).write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        Path(args.report).write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"staticPassed": report["staticPassed"], "moduleCount": report["moduleCount"],
                          "errorCount": len(report["errors"]), "proofSafetyEstablished": False, "limitation": LIMITATION}))
        return 0 if report["staticPassed"] else 1
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as exc:
        failure = {"staticPassed": False, "proofSafetyEstablished": False, "error": str(exc), "limitation": LIMITATION}
        Path(args.report).write_text(json.dumps(failure, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(failure), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
