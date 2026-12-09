#!/usr/bin/env bash
# Rebuild the complete Lean proof using the pinned manifest and toolchain.
set -euo pipefail

fail() { printf 'Error: %s\n' "$*" >&2; exit 1; }
for cmd in git elan python3; do
  command -v "$cmd" >/dev/null 2>&1 || fail "$cmd is required"
done
python3 -c 'import sys; sys.exit(sys.version_info < (3, 10))' || fail 'Python 3.10 or newer is required'
lean_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo_dir=$(cd -- "$lean_dir/.." && pwd -P)
parent_dir=$(cd -- "$repo_dir/.." && pwd -P)
manifest="$lean_dir/manifest.json"
toolchain=leanprover/lean4:v4.36.0
manifest_value() {
  python3 - "$manifest" "$1" <<'PY'
import json, sys
with open(sys.argv[1], encoding='utf-8') as f:
    print(json.load(f)[sys.argv[2]])
PY
}
mathlib_commit=$(manifest_value mathlibCommit)
lean_commit=$(manifest_value leanCommit)
mathlib_dir=${MATHLIB_DIR:-"$parent_dir/mathlib4-${mathlib_commit:0:12}"}
mathlib_dir=$(python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$mathlib_dir")
case "$mathlib_dir/" in "$repo_dir/"*) fail 'Keep Mathlib outside the proof repository';; esac

# Never switch, reset or overwrite an existing Mathlib checkout.
if [[ ! -e "$mathlib_dir" ]]; then
  git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4.git "$mathlib_dir"
  git -C "$mathlib_dir" checkout --detach "$mathlib_commit"
fi
[[ -d "$mathlib_dir" ]] || fail 'MATHLIB_DIR is not a directory'
mathlib_dir=$(cd -- "$mathlib_dir" && pwd -P)
[[ $(git -C "$mathlib_dir" rev-parse --show-toplevel) == "$mathlib_dir" ]] || fail 'MATHLIB_DIR must be the root of its own Git checkout'
[[ $(git -C "$mathlib_dir" rev-parse HEAD) == "$mathlib_commit" ]] || fail "Mathlib is not at the pinned commit $mathlib_commit; use another checkout"
[[ -z $(git -C "$mathlib_dir" status --porcelain --untracked-files=no) ]] || fail 'Mathlib has modified tracked files; use a clean checkout'
python3 - "$manifest" "$mathlib_dir/lake-manifest.json" <<'PY'
import hashlib, json, pathlib, sys
manifest = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding='utf-8'))
actual = hashlib.sha256(pathlib.Path(sys.argv[2]).read_bytes()).hexdigest()
if actual != manifest['mathlibPackageLock']:
    raise SystemExit('Mathlib package lock does not match the proof manifest')
PY

elan toolchain install "$toolchain"
lean_prefix=$(elan run "$toolchain" lean --print-prefix)
lean_bin="$lean_prefix/bin/lean"
if [[ ! -x "$lean_bin" && -x "$lean_bin.exe" ]]; then lean_bin="$lean_bin.exe"; fi
[[ -x "$lean_bin" ]] || fail 'Cannot find the pinned Lean executable'
[[ $("$lean_bin" --githash) == "$lean_commit" ]] || fail 'Lean commit does not match the proof manifest'

# The verifier requires a non-existent output path. Keep all output outside Git.
run_dir=$(mktemp -d "$parent_dir/efx-multiplicity-$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
out="$run_dir/build"
printf 'Build records: %s\n' "$run_dir"
{
  printf 'UTC start: %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  printf 'Proof commit: %s\n' "$(git -C "$repo_dir" rev-parse HEAD)"
  printf 'Proof checkout status (empty means clean):\n'
  git -C "$repo_dir" status --porcelain
  "$lean_bin" --version
  printf 'Lean commit: %s\nMathlib commit: %s\n' "$lean_commit" "$mathlib_commit"
} | tee "$run_dir/environment.txt"
(cd -- "$mathlib_dir" && elan run "$toolchain" lake exe cache get) 2>&1 | tee "$run_dir/cache.log"
python3 "$lean_dir/verify.py" --lean "$lean_bin" --mathlib "$mathlib_dir" --out "$out" 2>&1 | tee "$run_dir/verify.log"
grep -F 'depends on axioms:' "$out/logs/MinimumMultiplicity.log"
printf 'Verification completed. Per-module logs and receipt: %s\n' "$out"
