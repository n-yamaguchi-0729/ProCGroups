"""Stage optional pinned checker outputs inside fresh tool checkouts."""

import os
from pathlib import Path, PurePosixPath
import platform
import shutil
import subprocess

from verify import LEAN, LEAN_COMMIT, digest, read_json, write_json


MANIFEST = "tool-artifacts.json"
SCHEMA = "nyll-checker-artifacts-v1"
EXPORT_LIB = PurePosixPath("lean4export/.lake/build/lib/lean")
EXPORT_CORE = str(EXPORT_LIB / "Export.olean")
NANODA = "nanoda_lib/target/release/nanoda_bin"
EXPORT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".hash", ".trace")
INPUT_NAMES = ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml",
               "Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml",
               ".cargo/config", ".cargo/config.toml")
BUILD_ENV = ("CC", "CXX", "CFLAGS", "CXXFLAGS", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
             "CARGO_BUILD_TARGET", "CARGO_TARGET_DIR", "LEAN_PATH")


class ArtifactMismatch(ValueError):
    pass


def checker_identity(checkouts, pins, recipes):
    exporter, nanoda = checkouts / "lean4export", checkouts / "nanoda_lib"
    lean = subprocess.check_output(["lake", "env", "lean", "--version"],
                                   cwd=exporter, env=dict(os.environ, ELAN_TOOLCHAIN=LEAN), text=True).strip()
    if LEAN_COMMIT not in lean:
        raise ArtifactMismatch("Active Lean compiler does not match the checker pin")
    return {
        "pins": {name: commit for name, (_, commit) in pins.items()},
        "system": platform.system(),
        "release": platform.release(),
        "machine": platform.machine(),
        "libc": list(platform.libc_ver()),
        "lean": lean,
        "rustc": subprocess.check_output(["rustc", "-vV"], cwd=nanoda, text=True).strip(),
        "cargo": subprocess.check_output(["cargo", "-V"], cwd=nanoda, text=True).strip(),
        "recipes": recipes,
        "environment": {name: os.environ.get(name) for name in BUILD_ENV},
        "configuration": {
            f"{name}/{path}": digest(root / path)
            for name, root in (("lean4export", exporter), ("nanoda_lib", nanoda))
            for path in INPUT_NAMES if (root / path).is_file()
        },
    }


def artifact_path(root, relative):
    path = PurePosixPath(relative)
    if (path.as_posix() != relative or path.is_absolute() or ".." in path.parts
            or (relative != NANODA and not
                (path.is_relative_to(EXPORT_LIB) and path.name.endswith(EXPORT_SUFFIXES)))):
        raise ArtifactMismatch("Unsupported checker output: " + relative)
    dest = root.joinpath(*path.parts)
    if any(parent.is_symlink() for parent in (dest, *dest.parents) if parent != root
           and parent.is_relative_to(root)):
        raise ArtifactMismatch("Symlink in checker output path: " + relative)
    return dest


def output_paths(checkouts):
    outputs = [str(path.relative_to(checkouts)) for path in (checkouts / str(EXPORT_LIB)).rglob("*")
               if path.is_file() and path.name.endswith(EXPORT_SUFFIXES)]
    return sorted([*outputs, NANODA])


def copy_exclusive(source, dest, executable):
    dest.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, dest.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing)
    if executable:
        dest.chmod(0o755)


def save(checkouts, directory, identity):
    paths = output_paths(checkouts)
    if EXPORT_CORE not in paths or not os.access(checkouts / NANODA, os.X_OK):
        raise ArtifactMismatch("Missing built checker outputs")
    directory.mkdir(parents=True, exist_ok=False)
    files = {}
    for name in paths:
        source = artifact_path(checkouts, name)
        dest = artifact_path(directory, name)
        copy_exclusive(source, dest, name == NANODA)
        files[name] = {"bytes": dest.stat().st_size, "sha256": digest(dest)}
    write_json(directory / MANIFEST, {"schema": SCHEMA, "identity": identity, "files": files})
    return sum(row["bytes"] for row in files.values())


def restore(checkouts, directory, identity):
    manifest = directory / MANIFEST
    if not manifest.is_file():
        return {"status": "miss", "bytes": 0}
    data = read_json(manifest)
    if data.get("schema") != SCHEMA or data.get("identity") != identity:
        return {"status": "incompatible", "bytes": 0}
    files = data.get("files")
    if not isinstance(files, dict) or not {EXPORT_CORE, NANODA} <= set(files):
        raise ArtifactMismatch("Missing required checker outputs in manifest")
    copies = []
    for name, row in files.items():
        source, dest = artifact_path(directory, name), artifact_path(checkouts, name)
        if (not source.is_file() or source.stat().st_size != row["bytes"]
                or digest(source) != row["sha256"]):
            raise ArtifactMismatch("Checker output checksum mismatch: " + name)
        if dest.exists():
            raise ArtifactMismatch("Fresh checkout already contains output: " + name)
        copies.append((source, dest, name == NANODA))
    for source, dest, executable in copies:
        copy_exclusive(source, dest, executable)
        if digest(dest) != files[dest.relative_to(checkouts).as_posix()]["sha256"]:
            raise ArtifactMismatch("Checker output changed while restoring: " + str(source))
    return {"status": "restored", "bytes": sum(row["bytes"] for row in files.values())}
