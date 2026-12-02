"""Check the built three-agent proof with the independent Nanoda type checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def output(*command):
    return subprocess.check_output(command, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--nanoda", type=Path, help="Nanoda executable; default: nanoda_bin on PATH")
    parser.add_argument("--negative-control", action="store_true",
                        help="Remove Classical.choice and require that Nanoda rejects it")
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    package = here.parent
    manifest = json.loads((package / "manifest.json").read_text())
    module = "MinimumMultiplicity"
    theorems = [f"{module}.literal_answer", f"{module}.exact_three"]
    require(manifest["target"] == module and set(manifest["theorems"]) == set(theorems),
            "Unexpected theorem manifest")

    lean = args.lean.resolve()
    mat = args.mathlib.resolve()
    build = args.build.resolve()
    nanoda = args.nanoda.resolve() if args.nanoda else shutil.which("nanoda_bin")
    require(nanoda, "Install nanoda_bin or pass --nanoda")
    suffix = lean.suffix if lean.suffix.lower() == ".exe" else ""
    exporter = lean.with_name("leanexport" + suffix)
    require(exporter.is_file(), "The pinned Lean distribution must provide leanexport")
    require(output(lean, "--githash") == manifest["leanCommit"], "Wrong Lean commit")
    require(output("git", "-C", mat, "rev-parse", "HEAD") == manifest["mathlibCommit"],
            "Wrong Mathlib commit")
    require(digest(mat / "lake-manifest.json") == manifest["mathlibPackageLock"],
            "Wrong Mathlib package lock")

    receipt = json.loads((build / "receipt.json").read_text())
    require([row["name"] for row in receipt] == manifest["order"],
            "The build receipt must cover the entire source manifest")
    objects = build / "objects"
    for row in receipt:
        obj = objects.joinpath(*row["name"].split(".")).with_suffix(".olean")
        require(obj.is_file() and digest(obj) == row["objectSha256"],
                "Missing or changed built object: " + row["name"])

    mathpaths = [mat / ".lake" / "build" / "lib" / "lean"]
    package_builds = (p / ".lake" / "build" / "lib" / "lean"
                      for p in (mat / ".lake" / "packages").iterdir())
    mathpaths.extend(sorted(p for p in package_builds if p.is_dir()))
    require(mathpaths[0].is_dir(), "Build the pinned Mathlib objects first")
    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None)
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *mathpaths]))

    config = json.loads((here / "nanoda.json").read_text())
    require(config["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
            and config["unpermitted_axiom_hard_error"]
            and not config["unsafe_permit_all_axioms"], "Unexpected axiom policy")
    if args.negative_control:
        config["permitted_axioms"].remove("Classical.choice")

    # Stream all constants transitively referenced by the targets, without writing
    # the export to disk. Check both processes to reject partial or empty exports.
    with tempfile.TemporaryDirectory() as tmp:
        settings = Path(tmp) / "nanoda.json"
        settings.write_text(json.dumps(config), encoding="utf-8")
        # The intentional rejection can close the pipe before export finishes.
        export_errors = subprocess.DEVNULL if args.negative_control else None
        with subprocess.Popen([exporter, module, "--", *theorems],
                              cwd=package, env=env, stdout=subprocess.PIPE,
                              stderr=export_errors) as export:
            with subprocess.Popen([nanoda, settings], stdin=export.stdout,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, encoding="utf-8") as checker:
                export.stdout.close()
                result, _ = checker.communicate()
            export_code = export.wait()

    print(result, end="")
    if args.negative_control:
        require(checker.returncode != 0 and 'unpermitted axiom "Classical.choice"' in result,
                "Negative control did not fail for the expected reason")
        print("PASS: the external checker rejected the unpermitted axiom.")
        return
    require(export_code == 0 and checker.returncode == 0, "Proof export or checking failed")
    require(re.search(r"^Checked [1-9][0-9]* declarations with no errors\s*$",
                      result, re.MULTILINE), "No clean external verification receipt")
    require(all(f"theorem {t}" in result for t in theorems),
            "The named targets were not present in the checked export")


if __name__ == "__main__":
    main()
