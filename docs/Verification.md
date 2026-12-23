# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Finite certificates](Certificates.md) · [Module index](Modules.md) ·
[Build log](verification/verify.log) ·
[Comparator log](verification/compare.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local mechanical verification and Palomar static
validation performed for this standalone repository on 2026-12-23 UTC on an
arm64 macOS host (`macOS 27.2.1`, 10 logical CPUs, 24 GiB RAM).

## Observed timings and resource usage

The complete clean build ([verify.log](verification/verify.log)) and dual-kernel
Lake Comparator replay ([compare.log](verification/compare.log)) were executed
sequentially on 2026-12-23 UTC (`10:09:51` to `11:35:00` UTC) with each Lean
worker restricted to a single thread (`VERIFY_JOBS=2`, `LEAN_NUM_THREADS=1`),
excluding one-time Mathlib cache preparation:

| Stage | UTC window | Wall (s) | User (s) | Sys (s) | Peak RSS (bytes) | Exit |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [`VERIFY_JOBS=2 ./scripts/verify.sh`](verification/verify.log) | 10:09:51–10:45:25 | 2,133.57 | 1,685.76 | 1,312.18 | 2,995,224,576 | 0 |
| [`./scripts/compare.sh`](verification/compare.log) | 10:45:25–11:35:00 | 2,975.45 | 2,086.19 | 756.99 | 4,345,921,536 | 0 |
| Combined local verification | 10:09:51–11:35:00 | 5,109.02 | 3,771.95 | 2,069.17 | — | 0 |

Peak RSS values are reported by macOS `/usr/bin/time -lp` and represent a
single-process high-water mark rather than the simultaneous sum across
concurrent workers or a Linux cgroup memory limit. Key breakdowns from the
recorded logs:

* **Single-pass clean build (`verify.log`).** All 895 buildable modules
  (`Challenge.lean`, `Solution.lean`, and all 893 modules under `QXY/`, longest
  import chain 171) compiled cleanly into an empty output directory with zero
  warnings across all 894 proof modules (the only 11 warnings are the
  intentional `declaration uses sorry` slots at lines 288–298 of
  `Challenge.lean`). Process-tree RSS sampling peaked at 4.75 GiB.
* **Dual-kernel comparison (`compare.log`).** Lake Comparator exported
  `Challenge` (76,539,277 bytes, SHA-256
  `aa68063eb73a75b60048b2a857c0ff321bf35b51b69744b003c6ae0fe2aeb3f4`) and
  `Solution` (629,093,209 bytes, SHA-256
  `f9cff3bde6685a8b2e4b081b35daca9953623234067cff5fe0de0c5e8698bd56`). The
  external checker `con-ron --jobs=2 --verified` accepted all **68,608 exported
  declarations** (alongside 30 in-process `Lean.Syntax` records folded by
  `con-ron`) in approximately **262.57 s** (about 7.3% of Palomar's 3,600 s
  first-attempt checker budget, with peak single-process RSS ~4.02 GiB),
  followed by Lean's default kernel (`leanchecker`) in approximately
  **310.78 s**, ending with `Your solution is okay!`. In that run, `compare.sh`
  invoked `lake comparator` from an empty `.lake/build` directory (rebuilding
  before exporting); the standalone `scripts/compare.sh` now also supports a
  fast path that exports directly via `leanexport` from `verify.sh`'s verified
  `.olean` tree after rechecking all input and artifact SHA-256 digests.

### Standalone packaging updates after the full timed run

The timed logs above were recorded on the pre-packaging source snapshot
(`lean-sha256`: `98c5e8f50101a866a2a2933a1b8e93a3f6d1e5c93ec6b3f4f6acdaaf0688380e`;
`inputs-sha256`: `fd4e2a0a8b4650e704c791bcb50b4d1256c8943ef74508fb0f1905a6d7959b56`,
project size `6,093,398` bytes and `906` verification inputs in
[verify.log](verification/verify.log) lines 2–3, prior to adding
`CITATION.cff`, `.github/workflows/palomar-preflight.yml`, and the standalone
English documentation suite; the final standalone repository has `908`
verification inputs and `918` tracked files). Standalone packaging for Palomar
then performed the following strictly non-mathematical updates:

1. **Lean source comments only:** cleaned five one-line module-header comments
   (`/-! ... -/`) in `QXY/ProductLimit.lean`, `QXY/Far.lean`,
   `QXY/FourPoint.lean`, `QXY/Transition.lean`, and `QXY/Spin196.lean` so no
   comment references external note numbers or non-existent local files, and
   polished singular/plural diagnostic phrasing in `scripts/Interface.lean`.
   Comment-stripped comparison confirmed that 100% of executable Lean code,
   definitions, theorem statements, and proof terms across all 895 buildable
   modules remained byte-for-byte identical.
2. **Release hygiene and Palomar metadata:** replaced `LICENSE` with the
   verbatim canonical Apache-2.0 text from `apache.org` (11,358 bytes, SHA-256
   `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`), removed
   historical development scratch files and pre-fix logs, removed `nice` from
   the shell scripts, added [`CITATION.cff`](../CITATION.cff) and
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   updated [`formalization.yaml`](../formalization.yaml) to the v0.4 layout,
   added an independent `Restated.lean` check and verified-build export path to
   `scripts/check.py` and `scripts/compare.sh`, and prepared the English
   documentation suite.
3. **Post-packaging verification on the final tree:** against the verified
   `.olean` build from the timed run, all five comment-edited modules
   (`QXY/ProductLimit.lean`, `QXY/Far.lean`, `QXY/FourPoint.lean`,
   `QXY/Transition.lean`, `QXY/Spin196.lean`) compiled cleanly with exit status
   0 and zero warnings; [`Axioms.lean`](../Axioms.lean) and the newly generated
   11-theorem independent restatement file (`Restated.lean`) both exited 0 and
   reported exclusively `[propext, Classical.choice, Quot.sound]`;
   [`scripts/Interface.lean`](../scripts/Interface.lean) re-verified all 894
   solution modules, 14,286 local kernel declaration entries (14,212 distinct
   names), and 100 challenge model declarations; `python3 -B scripts/check.py
   --manifest` passed against the updated 908-input manifest
   [docs/verification/sources.sha256](verification/sources.sha256); and the full
   `PalomarSubmission` static check suite passed
   ([docs/verification/registry.log](verification/registry.log)).

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) validates the pinned Lean toolchain
   and Mathlib revision, clean Git checkouts of all nine packages in
   `lake-manifest.json` against Mathlib's upstream lockfile, canonical
   Apache-2.0 `LICENSE` text, consistency of
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff), exactness of
   [`comparator.json`](../comparator.json), repository and file size limits,
   `module` headers, prohibited tokens (`sorry`, `admit`, `axiom`,
   `native_decide`, `unsafe`, `partial`, `implemented_by`, etc.) outside the
   eleven intentional placeholders in `Challenge.lean`, verbatim agreement
   between every `def`/`abbrev` clause in `Challenge.lean` and `QXY/*.lean`,
   acyclicity of the import graph, reachability of every proof module, and
   absence of `Challenge` from the transitive import closure of `Solution`.
2. **Single clean build.**
   `scripts/verify.sh` strips `.lake/build/lib/lean` from `LEAN_PATH`, verifies
   that no dependency root contains project artifacts, creates a fresh
   `.lake/verify-*/lib` directory, and builds all 895 buildable modules once in
   topological order using at most two single-threaded `lean -j1` workers
   (prioritizing the longest import chains, maximum depth 171). Any build error
   or unexpected warning aborts the run.
3. **Axiom audit and independent restatement.**
   `scripts/verify.sh` checks [`Axioms.lean`](../Axioms.lean) in parallel with a
   generated `Restated.lean` that re-elaborates all model definitions and all
   eleven theorem statements from `Challenge.lean` in a fresh namespace
   `Restated` and proves each directly from `Solution.lean`. All 11 public
   targets and all 11 restated targets depend exclusively on
   `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same immutable Mathlib
   import state and traverses every local kernel declaration. It audited all
   **14,286 local kernel declaration entries** across **14,212 distinct local
   names** in `Solution`—10,652 distinct theorems (10,726 module entries
   including 74 repeated compiler-generated equational lemmas), 3,121
   definitions (including 27 compiler-generated `_unsafe_rec` implementations
   whose total kernel parents were verified and 1 enumeration constructor-index
   implementation `QXY.Gen.ctorIdx._impl`, with zero logical dependency on any
   `partial` or `unsafe` constant), 141 inductive types, 157 constructors, 141
   recursors, 0 opaques, and 0 axioms—and all **100 distinct non-placeholder
   declarations** in `Challenge` (28 theorems, 72 definitions, and 0
   inductives, constructors, recursors, opaques, or axioms), confirming exact
   model, type, and axiom agreement for all 11 targets via
   `Lake.Check.compareAt` and `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) validates that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels`, writes a
   temporary configuration enabling `con-ron --jobs=2 --verified`, and runs
   `lake comparator` (either exporting directly from `verify.sh`'s verified
   build via `leanexport` or building cleanly if run standalone) so that both
   `con-ron` and Lean's default kernel independently accept all eleven targets.
   The temporary configuration is removed on exit.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 with PyYAML 6.0.2 (post-packaging and Palomar static checks); 3.15.3 (pre-packaging full timed run) |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` (bundled with Lean 4.36.0) |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `lean-sha256` (897 Lean files, final standalone tree) | `b5d5075d45034a1ef21360e0e9d47bea808566598ac5e505bf867162ec5cdb0d` |
| `inputs-sha256` (908 verification inputs, final standalone tree) | `fde62ba04f015d0f1b29be97a0d0f136265d71ff35426cd560b3032a95d56201` |
| `lean-sha256` (pre-packaging full timed run) | `98c5e8f50101a866a2a2933a1b8e93a3f6d1e5c93ec6b3f4f6acdaaf0688380e` |
| Lean source inventory | 897 files, 79,245 physical lines, every file starting with `module`, longest file `QXY/DegreeGrid1.lean` at 473 lines |
| `Challenge.lean` | 300 physical lines, 15,246 bytes, `public import Mathlib` (within Palomar's preferred 300-line / 32 KiB review surface) |

The manifest [docs/verification/sources.sha256](verification/sources.sha256)
lists the raw SHA-256 digest of each of the 908 verification inputs (897 `.lean`
files plus 11 workflow, citation, license, configuration, and script files) in
sorted relative-path order. Documentation files (`README.md`, `docs/`) and
`.gitignore` lie outside the verification input digest.

## Reproducing the verification

Start from a clean checkout of this repository with Git, Bash, `elan`, and
Python 3.10 or newer installed, and run all commands from the repository root.
Fetching the Mathlib cache is a one-time preparation step excluded from the
timed runs above.

```bash
python3 -B scripts/check.py --manifest
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 /usr/bin/time -l ./scripts/verify.sh
/usr/bin/time -l ./scripts/compare.sh
```

On Linux, omit `/usr/bin/time -l` (or use `/usr/bin/time -v`). The offline
command `python3 -B scripts/check.py --manifest` checks all 908 Lean and
support file digests against
[docs/verification/sources.sha256](verification/sources.sha256) without
invoking Lean.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/da3848c7ad9afbcc0b500209447885d2578bd38a)
at commit `da3848c7ad9afbcc0b500209447885d2578bd38a`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/scripts/submission_contract.py),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/scripts/verify_submission.py)
locally against this standalone repository. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID checksum
extraction (`0009-0002-7439-7066`), arXiv and MSC2020 classifications, 11
targets with 3 permitted axioms and no `external_kernels`, verbatim Apache-2.0
`LICENSE` matching `CITATION.cff` and `formalization.yaml`, 9 pinned packages,
and 897 `module` Lean files with `Challenge.lean` importing only `Mathlib` and
sitting within Palomar's preferred 300-line / 32 KiB review surface (300 lines,
15,246 bytes; zero advisory warnings).

<details>
<summary>Reproducing the PalomarSubmission static check</summary>

Set `PALOMAR` to a local checkout of `PalomarRegistry/PalomarSubmission` at
commit `da3848c7ad9afbcc0b500209447885d2578bd38a` with Python 3.11+ and PyYAML
installed, and run from the repository root:

```bash
python3 -B - <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path
root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
import yaml
from scripts import submission_contract as sc, source_requirements as sr, verify_submission as vs
rev = subprocess.check_output(["git", "-C", str(pal), "rev-parse", "HEAD"], text=True).strip()
assert rev == "da3848c7ad9afbcc0b500209447885d2578bd38a"
assert vs.ROOT == pal
print("PalomarSubmission", rev, "PyYAML", yaml.__version__)
m = sc.load_formalization_metadata(root / "formalization.yaml")
p = sc.normalized_provenance(m)
print(m["version"], p["result_origin"], p["repository_role"], m["classification"])
assert sc.declared_orcids(m, p) == ["0009-0002-7439-7066"]
c = vs.load_comparator_config(root / "comparator.json")
assert c["theorem_names"] == m["alignment"]["targets"] and "external_kernels" not in c
print(len(c["theorem_names"]), "targets and", len(c["permitted_axioms"]), "axioms")
lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == m["project"]["license"] == "Apache-2.0"
print(lic.name, hashlib.sha256(lic.read_bytes()).hexdigest())
t = (root / "lean-toolchain").read_text().strip()
rc = json.loads((pal / "checker-revisions.json").read_text())["checkers"][t]
print("Lean", vs.supported_toolchain(t), "Registry con-ron", rc["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
e, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert all(imp == "Mathlib" or imp.startswith("Mathlib.") for imp in headers[q].imports)
assert q.stat().st_size <= vs.MAX_CHALLENGE_BYTES
assert sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES
assert q.stat().st_size <= 32 * 1024 and sr.physical_lines(q.read_text()) <= 300
print(
    f"{e['files_checked']} Lean modules. Challenge: "
    f"{sr.physical_lines(q.read_text())} lines, {q.stat().st_size} bytes, "
    f"imports={list(headers[q].imports)}."
)
print("Static checks passed.")
PY
```

</details>

## Platform differences and limitations

On Linux, Lake Comparator isolates builds using `bubblewrap` and unprivileged
Linux user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the entire process tree in
macOS Seatbelt (`sandbox-exec`) with a fresh temporary `HOME`, disabled network
access, and writes restricted to `.lake/` (or the export directory), the
temporary directory, and `/dev/null`, passing `--inadvisably-no-sandbox` to
Lake (which prints `WARNING: Sandbox disabled, this run is not trustworthy.` at
the top of [compare.log](verification/compare.log)). Local scripts should only
be executed on trusted checkouts.

The pinned Palomar
[checker table](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/checker-revisions.json)
pairs Lean 4.36.0 with a `con-ron` build tagged `v4.37.0-rc2`, whereas the
local run used the `con-ron` binary bundled with Lean 4.36.0. Hosted Linux
GitHub Actions execution (for example on `palomar-standard-v1` or
`palomar-namespace-16x32-v1`), live ORCID lookup, Verso HTML rendering, Palomar
Registry acceptance, and independent peer review are outside the scope of this
local verification record.
