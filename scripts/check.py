#!/usr/bin/env python3
"""Build and audit the proof once, or verify the recorded input manifest offline."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ.get("JOBS", "2"))
LAST = Path(".lake/verified-quantum-bkt.json")
AX = ["propext", "Classical.choice", "Quot.sound"]
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MATHLIB_LOCK_SHA256 = "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5"
LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
LAKEFILE_SHA256 = "33f4af60307b142a6c5b523a455ed3d3bd94f00a20a8a0f3ddc87a077909ed88"
MANIFEST_SHA256 = "178c1bf232f7fb7880eef4b20a113dd61206a7caa5560658496e72e98148f8bb"
GOALS = [
    ("QXY.model_faithfulness", "ModelFaithfulness", Path("Solution.lean")),
    ("QXY.thermal_response", "ThermalResponse", Path("Solution.lean")),
    ("QXY.mass_criterion", "MassCriterion", Path("Solution.lean")),
    ("QXY.all_spin_dichotomy", "AllSpinDichotomy", Path("Solution.lean")),
    ("QXY.power_law", "PowerLaw", Path("Solution.lean")),
    ("QXY.high_temperature", "HotRegion", Path("Solution.lean")),
    ("QXY.bkt_transition", "BKTTransition", Path("Solution.lean")),
    ("QXY.full_fock", "FullFock", Path("Solution.lean")),
    ("QXY.bose_response", "BoseResponse", Path("Solution.lean")),
    ("QXY.bose_power_law", "BosePowerLaw", Path("Solution.lean")),
    ("QXY.bose_bkt", "BoseBKT", Path("Solution.lean")),
]
TARGETS = [name for name, _, _ in GOALS]
STATEMENTS = [f"theorem {name.split('.')[1]} : {prop} := by sorry" for name, prop, _ in GOALS]
BAN = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
    r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
    r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b"
)
COMPILED = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
SUPPORT = tuple(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "comparator.json",
    "formalization.yaml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "scripts/check.py",
    "scripts/compare.sh",
    "scripts/verify.sh",
)))


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(file):
    return Path(file).read_text(encoding="utf-8")


def imports(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def check_metadata(cfg):
    """Check the Palomar v0.4 metadata and CFF layout without an external YAML dependency."""
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [person]
        and project["responsible_maintainers"] == [person["name"]]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata",
    )
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    methods = meta["automation"]["methods"]
    require(
        len(methods) == 1
        and methods[0].get("method") == "agent"
        and methods[0].get("framework") == "OpenAI Codex"
        and methods[0].get("tool_setup")
        and methods[0].get("prompting_notes"),
        "Unexpected automation metadata",
    )
    proof, *references = meta["sources"]
    require(
        proof["title"] == project["name"]
        and proof["authors"] == [person]
        and proof["type"] == "original-proof"
        and proof["relationship"] == "other"
        and proof.get("note"),
        "Unexpected proof provenance",
    )
    require(
        len(references) >= 1
        and all(
            ref["relationship"] == "background"
            and ref["type"] == "paper"
            and ref.get("id")
            and ref.get("title")
            and ref.get("location")
            and ref.get("authors")
            and all(isinstance(a, str) and a.strip() for a in ref["authors"])
            for ref in references
        ),
        "Invalid background references",
    )
    related = meta["related_formalizations"]
    require(
        isinstance(related, list)
        and all(
            isinstance(r, dict)
            and isinstance(r.get("id"), str)
            and r["id"].startswith("https://github.com/")
            and isinstance(r.get("relationship"), str)
            and r["relationship"].strip()
            and r.get("note")
            for r in related
        ),
        "Invalid related_formalizations metadata",
    )
    require(
        meta["classification"] == {
            "arxiv": ["math-ph", "cond-mat.stat-mech"],
            "msc2020": ["82B10", "82B20", "82B26"],
        },
        "Unexpected subject classification",
    )
    require(
        meta["review"]["status"] == "self-assessed" and meta["fidelity"]["divergences"],
        "Unexpected review or fidelity metadata",
    )
    status = meta["status"]
    require(
        status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
        "Proof metadata mismatch",
    )
    results = status["main_results"]
    require(len(results) == len(GOALS), "Wrong number of main results")
    for result, (name, _, path) in zip(results, GOALS):
        require(
            result["declaration"] == name
            and result["file"] == str(path)
            and result["comparator_config"] == "comparator.json"
            and result["sorry_count"] == 0
            and result["axioms"] == AX
            and result["literature_dependencies"] == [],
            f"Result metadata mismatch for {name}",
        )
    given, family = person["name"].split()
    header, _, keywords = read("CITATION.cff").partition("keywords:\n")
    require(
        header.splitlines() == [
            "cff-version: 1.2.0",
            'message: "If you use this Lean 4 formalization, please cite it using these metadata."',
            f'title: "{project["name"]} (Lean 4 Formalization)"',
            "type: software",
            "authors:",
            f"  - family-names: {family}",
            f"    given-names: {given}",
            '    affiliation: "Sakana AI"',
            f'    orcid: "https://orcid.org/{person["orcid"]}"',
            'repository-code: "https://github.com/takkyu2/quantum-bkt-lean"',
            f'license: {project["license"]}',
        ],
        "CITATION.cff does not match formalization.yaml",
    )
    terms = keywords.splitlines()
    require(terms and all(t.startswith("  - ") and len(t) > 4 for t in terms), "Invalid CFF keywords")


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", "__pycache__"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name in (".git", ".DS_Store"):
                continue
            path = Path(folder, name)
            require(
                path.is_file() and not path.is_symlink() and path.suffix not in COMPILED,
                f"Unexpected file type at {path}",
            )
            require(
                not path.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                f"Git LFS pointer at {path}",
            )
            yield path


def audit_sources():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    require(
        hashlib.sha256(Path("lakefile.toml").read_bytes()).hexdigest() == LAKEFILE_SHA256,
        "Unexpected build settings",
    )
    require(
        hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest() == MANIFEST_SHA256,
        "Unexpected package manifest",
    )
    deps = load_json("lake-manifest.json")["packages"]
    require(
        [(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"]
        == [("v4.36.0", MATHLIB_REV)],
        "Unexpected Mathlib revision",
    )
    cfg = load_json("comparator.json")
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=TARGETS,
            permitted_axioms=AX,
        ),
        "Unexpected comparator config",
    )
    spec = read("Challenge.lean")
    require(
        len(spec.splitlines()) <= 1000 and Path("Challenge.lean").stat().st_size <= 102400,
        "Challenge too large",
    )
    require(
        spec.startswith("module\n\npublic import Mathlib\n\n") and imports(spec) == ["Mathlib"],
        "Unexpected challenge imports",
    )
    # Compare every independent definition and abbreviation in Challenge.lean against QXY/*.lean.
    # The kernel-level comparison in scripts/Interface.lean also checks the resolved constants.
    model = "\n".join(read(p) for p in sorted(Path("QXY").glob("*.lean")))
    clauses = re.findall(r"^(?:def|abbrev) [^\n]*(?:\n[ \t][^\n]*)*", spec, re.M)
    require(clauses, "Empty independent model")
    for clause in clauses:
        require(
            "\n" + clause + "\n" in model,
            "Independent clause differs from solution: " + clause.splitlines()[0],
        )
    require(
        re.findall(r"^theorem .*", spec, re.M) == STATEMENTS and spec.count("sorry") == len(GOALS),
        "Only the independent statements may contain placeholders",
    )
    solution = read("Solution.lean")
    inventory = ["QXY." + t for t in re.findall(r"^theorem\s+(\w+)", solution, re.M)]
    for (name, prop, path), statement in zip(GOALS, STATEMENTS):
        require(
            read(path).count(statement.removesuffix(" by sorry")) == 1,
            f"Missing unconditional proof of {name} : {prop}",
        )
    require(inventory == TARGETS, "Invalid solution inventory")
    require(
        re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == inventory,
        "Update Axioms.lean",
    )
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("QXY").rglob("*.lean"))]
    files = [*nodes, Path("Axioms.lean"), Path("scripts/Interface.lean")]
    actual = set()
    all_release = set()
    total = 0
    sizes = {
        "comparator.json": 2**20,
        "lakefile.toml": 2**20,
        "lakefile.lean": 2**20,
        "LICENSE": 2**20,
        "formalization.yaml": 256 * 1024,
    }
    require(
        Path("lakefile.toml").is_file() and not Path("lakefile.lean").exists(),
        "Expected only lakefile.toml",
    )
    require(
        hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() == LICENSE_SHA256,
        "Unexpected Apache-2.0 text",
    )
    check_metadata(cfg)
    for path in release_files():
        all_release.add(path)
        size = path.stat().st_size
        if path.name in sizes or path.name.startswith("lakefile."):
            require(size <= sizes.get(path.name, 2**20), f"Oversized {path}")
        total += size
        if path.suffix == ".lean":
            actual.add(path)
    require(set(SUPPORT) <= all_release, "Missing verification support files")
    extra = all_release - actual - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), f"Unexpected files outside docs: {extra}")
    print(f"Project size {total} bytes, {len(all_release)} files, {len(actual)} Lean files.", flush=True)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    require(actual == set(files), "Unexpected or missing Lean source")
    graph = {}
    for p in files:
        code = read(p)
        require(
            not p.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
            f"Module header, symlink or line limit: {p}",
        )
        scan = re.sub(r"^#print axioms ", "", code, flags=re.M) if p == Path("Axioms.lean") else code
        if p == Path("Challenge.lean"):
            for statement in STATEMENTS:
                scan = scan.replace(statement, "", 1)
        match = BAN.search(scan)
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        if p not in nodes:
            continue
        deps_mod = imports(code)
        require(
            all(n == "Mathlib" or n.startswith(("Mathlib.", "QXY.")) for n in deps_mod),
            f"Forbidden import in {p}",
        )
        graph[p] = {Path(n.replace(".", "/") + ".lean") for n in deps_mod if n.startswith("QXY.")}
    visited = {Path("Challenge.lean")}
    stack = [Path("Solution.lean")]
    while stack:
        path = stack.pop()
        require(path in graph, f"Missing module {path}")
        if path not in visited:
            visited.add(path)
            stack.extend(graph[path])
    require(visited == set(graph), "Unreachable proof module")
    return graph, inventory, files


def audit():
    require(JOBS in (1, 2), "Invalid number of workers")
    graph, inventory, files = audit_sources()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), version)
    print(version, flush=True)
    require(f"commit {LEAN_REV}" in version, "Unexpected Lean revision")
    deps = load_json("lake-manifest.json")["packages"]
    lock = Path(".lake/packages/mathlib/lake-manifest.json")
    require(
        lock.is_file()
        and hashlib.sha256(lock.read_bytes()).hexdigest() == MATHLIB_LOCK_SHA256,
        "Fetch pinned Mathlib cache first or check Mathlib lockfile",
    )
    inherited = [p for p in deps if p["inherited"]]
    require(
        len(inherited) == len(deps) - 1
        and inherited == [dict(p, inherited=True) for p in load_json(lock)["packages"]],
        "Inherited packages do not match Mathlib's upstream lockfile",
    )
    for dep in deps:
        root = Path(".lake/packages", dep["name"])
        actual = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True)
        require(actual.strip() == dep["rev"], f"Wrong revision in {root}")
        subprocess.run(["git", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
        extra = subprocess.check_output(
            ["git", "-C", root, "ls-files", "--others", "--exclude-standard", "--", "*.lean"]
        )
        require(not extra, f"Untracked Lean sources in {root}")
    require(
        read(".lake/packages/mathlib/lean-toolchain") == read("lean-toolchain"),
        "Mathlib and project toolchains must match",
    )
    print(f"All {len(deps)} pinned dependency trees clean. Mathlib {MATHLIB_REV}.", flush=True)
    return graph, inventory, files


def manifest(paths):
    """Hash the raw bytes of files in sorted relative-path order."""
    return "".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
        for p in sorted(paths, key=lambda p: p.as_posix())
    )


def fingerprint(files):
    return manifest([*files, *SUPPORT])


def digest(rows):
    return hashlib.sha256(rows.encode("utf-8")).hexdigest()


def check_manifest():
    """Check the recorded inputs offline without requiring any Lean build artifacts."""
    _, _, lean_files = audit_sources()
    all_files = set(release_files())
    rows = fingerprint(lean_files)
    require(
        rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
        "Verification inputs differ from the recorded manifest",
    )
    print(f"Repository: {len(all_files)} files, {sum(p.stat().st_size for p in all_files)} bytes")
    print(f"Lean files: {len(lean_files)}. Verification inputs: {len(rows.splitlines())}.")
    print(f"lean-sha256        {digest(manifest(lean_files))}")
    print(f"inputs-sha256      {digest(rows)}")


def run(logs, job):
    label, args = job
    dest = logs / (label + ".log")
    dest.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    with dest.open("xb") as output:
        p = subprocess.run(
            ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
            stdout=output,
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
        )
    return label, p.returncode, dest, time.monotonic() - started


def report(result):
    label, status, path, _ = result
    output = read(path)
    print(output, end="", flush=True)
    if label == "Challenge.lean":
        lines = read(label).splitlines()
        expected = [
            f"{label}:{lines.index(s) + 1}:8: warning: declaration uses `sorry`"
            for s in STATEMENTS
        ]
        require(status == 0 and output.splitlines() == expected, "Unexpected statement diagnostics")
    else:
        require(status == 0 and "warning:" not in output, f"{label} failed or warned (status {status})")
    return output


def batch(pool, logs, jobs):
    tasks = [pool.submit(run, logs, job) for job in jobs]
    return {job[0]: report(task.result()) for job, task in zip(jobs, tasks)}


def schedule(pool, logs, lib, graph):
    """Keep the longest chains moving. Check logs in a fixed topological order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not graph[p].intersection(pending))
        require(ready, "Cycle in project imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Building {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    queue = [(-depth[p], p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    index = 0
    while running or queue:
        while queue and len(running) < JOBS:
            _, p = heapq.heappop(queue)
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = (str(p), ["-o", str(obj), str(p)])
            running[pool.submit(run, logs, job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            if results[p][1] != 0:
                report(results[p])
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, (-depth[c], c))
        while index < len(order) and order[index] in results:
            p = order[index]
            result = results.pop(p)
            report(result)
            index += 1
            print(f"[{index}/{len(order)}] Built {p} in {result[3]:.1f}s", flush=True)
    require(index == len(order), "Incomplete clean build")


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(
            m
            and sorted("Classical.choice" if a == "choice" else a for a in m[2].split(", "))
            == sorted(AX),
            "Unexpected axiom report: " + line,
        )
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def restate():
    """Independently re-elaborate Challenge.lean in a fresh namespace and prove each goal via Solution."""
    code = read("Challenge.lean")
    require(code.endswith("end QXY\n"), "Unexpected Challenge.lean terminator")
    code = code.removesuffix("end QXY\n")
    for statement in STATEMENTS:
        code = code.replace(statement + "\n", "", 1)
    code = code.replace("public import Mathlib", "public import Mathlib\npublic import Solution", 1)
    code = code.replace("namespace QXY\n", "namespace Restated\n", 1)
    names = []
    for name, prop, _ in GOALS:
        short = name.split(".")[1]
        code += (
            f"theorem {short}_type : {prop} = QXY.{prop} := rfl\n"
            f"theorem {short} : {prop} := Eq.mpr {short}_type {name}\n\n"
        )
        names.append("Restated." + short)
    require("sorry" not in code and "import Challenge" not in code, "Restatement not independent")
    return (
        code
        + "end Restated\n\nset_option pp.fullNames true\n"
        + "".join("#print axioms " + n + "\n" for n in names),
        names,
    )


def build(work, graph, inventory):
    lib = work / "lib"
    lib.mkdir()
    logs = work / "logs"
    logs.mkdir()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    roots = [
        p
        for p in lean_path.split(os.pathsep)
        if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"
    ]
    for root in roots:
        for item in ("QXY", "Solution.olean", "Challenge.olean"):
            require(not (Path(root) / item).exists(), f"Unexpected project artifacts in {root}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *roots])
    print(f"One build pass, at most {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        schedule(pool, logs, lib, graph)
        shadow = work / "Restated.lean"
        source, names = restate()
        shadow.write_text(source, encoding="utf-8")
        reports = batch(pool, logs, [("axioms", ["Axioms.lean"]), ("independent", [str(shadow)])])
        check_axioms(reports["axioms"], inventory)
        check_axioms(reports["independent"], names)
        print(
            f"Checked {len(inventory)} public and {len(names)} restated theorems.",
            flush=True,
        )
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        modules = work / "modules.txt"
        modules.write_text(
            "".join(
                ".".join(p.with_suffix("").parts) + "\n"
                for p in sorted(graph)
                if p != Path("Challenge.lean")
            ),
            encoding="utf-8",
        )
        driver = Path("scripts/Interface.lean")
        batch(
            pool,
            logs,
            [("interface", [f"--load-dynlib={lake}", "--run", str(driver), "comparator.json", str(modules)])],
        )


def sysroot():
    return subprocess.check_output(["lean", "--print-prefix"], text=True).strip()


def prepare_exports(temp):
    """Check the exact result of this checkout's single build before invoking leanexport."""
    record = load_json(LAST)
    require(re.fullmatch("verify-[a-z0-9_]+", record["dir"]), "Invalid work path")
    work = ROOT / ".lake" / record["dir"]
    lib = work / "lib"
    require(not work.is_symlink() and not lib.is_symlink() and lib.is_dir(), "Missing build")
    require(record["prefix"] == sysroot(), "Toolchain changed")
    lean = {p for p in release_files() if p.suffix == ".lean"}
    rows = fingerprint(lean)
    require(
        digest(rows) == record["inputs"] and rows == read(work / "sources.sha256"),
        "Sources changed after verification",
    )
    require(
        record["artifacts"] == digest(manifest(p for p in lib.rglob("*") if p.is_file())),
        "Project build changed after verification",
    )
    path = record["lean_path"]
    require(path.split(os.pathsep)[0] == str(lib.resolve()), "Unexpected artifact root")
    cfg = load_json("comparator.json")
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=TARGETS,
            permitted_axioms=AX,
        ),
        "Unexpected comparator config",
    )
    # Lake 4.36.0, Lake/CLI/Check.lean, compareIt and primitiveTargets.
    builtin = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
    primitives = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
        Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
        List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
    targets = builtin + TARGETS + AX + primitives
    (temp / "targets").write_text(" ".join(targets) + "\n", encoding="utf-8")
    cfg["external_kernels"] = {
        "con-ron": [str(Path(sysroot(), "bin/con-ron")), "--jobs=2", "--verified"]
    }
    with (temp / "config.json").open("x", encoding="utf-8") as f:
        json.dump(cfg, f, indent=2)
    print(path)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--prepare-exports":
        prepare_exports(Path(sys.argv[2]))
        raise SystemExit(0)
    if sys.argv[1:] == ["--manifest"]:
        check_manifest()
        raise SystemExit(0)
    if sys.argv[1:] == ["--sources"]:
        _, _, files = audit_sources()
        inputs = fingerprint(files)
        print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.")
        print(f"lean-sha256        {digest(manifest(files))}")
        print(f"inputs-sha256      {digest(inputs)}")
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest | --sources]")
    start = time.monotonic()
    graph, inventory, files = audit()
    inputs = fingerprint(files)
    print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.", flush=True)
    print(f"lean-sha256        {digest(manifest(files))}", flush=True)
    print(f"inputs-sha256      {digest(inputs)}", flush=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=ROOT / ".lake"))
    print("Build directory:", work, flush=True)
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    build(work, graph, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during build")
    hashes = digest(manifest(p for p in (work / "lib").rglob("*") if p.is_file()))
    record = {
        "dir": work.name,
        "inputs": digest(inputs),
        "artifacts": hashes,
        "lean_path": os.environ["LEAN_PATH"],
        "prefix": sysroot(),
    }
    (work / "record.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    (work / "record.json").replace(LAST)
    print(f"artifact-sha256    {hashes}", flush=True)
    print(f"All local Lean checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)
