#!/usr/bin/env bash
# Run Lean's default kernel and the verified con-ron checker via Lake Comparator.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
root=$(pwd -P)
prefix=$(lean --print-prefix)
[[ -x "$prefix/bin/con-ron" ]] || { echo 'Missing con-ron in Lean toolchain' >&2; exit 2; }
mkdir -p .lake/audit
temp=$(mktemp -d "$root/.lake/audit/comparator.XXXXXXXX")
config="$temp/config.json"
trap 'rm -f -- "$config" "$temp/targets"; rmdir "$temp" 2>/dev/null || true' EXIT

# If verify.sh has already produced a verified build matching the current inputs,
# export directly from it to avoid rebuilding all 895 modules a second time.
# Otherwise write the temporary config and let lake comparator build cleanly.
if [[ -f "$root/.lake/verified-quantum-bkt.json" ]] && \
   verified_path=$(python3 -B scripts/check.py --prepare-exports "$temp" 2>/dev/null); then
  exports=$(mktemp -d "$root/.lake/audit/exports.XXXXXXXX")
  echo "Fresh exports from the verified build in $exports"
  judge='
set -euo pipefail
dir=$1
cfg=$2
path=$3
shift 3
read -r -a targets < "$(dirname "$cfg")/targets"
for module in Challenge Solution; do
  echo "Exporting $module"
  LEAN_PATH="$path" leanexport "$module" -- "${targets[@]}" > "$dir/$module.ndjson"
  wc -c "$dir/$module.ndjson"
done
lake comparator --config "$cfg" \
  --challenge-from-export "$dir/Challenge.ndjson" \
  --solution-from-export "$dir/Solution.ndjson" "$@"
'
  if [[ $(uname -s) == Darwin ]]; then
    profile='(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath (param "OUTPUT")) (subpath (param "TMP")) (literal "/dev/null"))
(deny file-read-data (subpath (param "PRIVATE")))
(allow file-read-data (subpath (param "PROJECT")) (subpath (param "TOOLCHAIN")))'
    /usr/bin/sandbox-exec -D "OUTPUT=$exports" -D "TMP=$temp" -D "PRIVATE=$HOME" \
      -D "TOOLCHAIN=$prefix" -D "PROJECT=$root" -p "$profile" \
      /usr/bin/env -i "PATH=$prefix/bin:/usr/bin:/bin:/usr/sbin:/sbin" "HOME=$temp" "TMPDIR=$temp/" \
      LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
      VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 \
      PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C \
      /bin/bash --noprofile --norc -c "$judge" compare \
        "$exports" "$config" "$verified_path" --inadvisably-no-sandbox
  else
    PATH="$prefix/bin:$PATH" /bin/bash --noprofile --norc -c "$judge" compare \
      "$exports" "$config" "$verified_path"
  fi
else
  rm -f -- "$config" "$temp/targets"
  python3 -B - "$config" "$prefix/bin/con-ron" <<'PY'
import json
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
expected = dict(
    challenge_module="Challenge",
    solution_module="Solution",
    theorem_names=[
        "QXY.model_faithfulness",
        "QXY.thermal_response",
        "QXY.mass_criterion",
        "QXY.all_spin_dichotomy",
        "QXY.power_law",
        "QXY.high_temperature",
        "QXY.bkt_transition",
        "QXY.full_fock",
        "QXY.bose_response",
        "QXY.bose_power_law",
        "QXY.bose_bkt",
    ],
    permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
)
if cfg != expected:
    raise SystemExit("Unexpected submitted configuration")
cfg["external_kernels"] = {"con-ron": [sys.argv[2], "--jobs=2", "--verified"]}
with open(sys.argv[1], "x", encoding="utf-8") as f:
    json.dump(cfg, f, indent=2)
print("Local external checker: con-ron --jobs=2 --verified", flush=True)
PY
  if [[ $(uname -s) == Darwin ]]; then
    profile='(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath (param "OUTPUT")) (subpath (param "TMP")) (literal "/dev/null"))
(deny file-read-data (subpath (param "PRIVATE")))
(allow file-read-data (subpath (param "PROJECT")) (subpath (param "TOOLCHAIN")))'
    /usr/bin/sandbox-exec -D "OUTPUT=$root/.lake" -D "TMP=$temp" -D "PRIVATE=$HOME" \
      -D "TOOLCHAIN=$prefix" -D "PROJECT=$root" -p "$profile" \
      /usr/bin/env -i "PATH=$prefix/bin:/usr/bin:/bin:/usr/sbin:/sbin" "HOME=$temp" "TMPDIR=$temp/" \
      LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
      VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 \
      PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C \
      lake comparator --config "$config" --inadvisably-no-sandbox
  else
    lake comparator --config "$config"
  fi
fi
