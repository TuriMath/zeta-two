#!/usr/bin/env python3
"""The TuriMath gate. A PR is green only if every check here passes (docs/pipeline.md in TuriMath/mathlab).

  python3 scripts/gate.py            run every check (CI and locally); exit 1 on any failure
  python3 scripts/gate.py --selftest prove the gate catches a planted sorry and a planted extra axiom (Gate 0)

Checks:
  1. every .lean file under Theorems/ is imported by Theorems.lean (else `lake build` silently skips it)
  2. `lake build` succeeds
  3. no `sorry` / `admit` / `axiom` declarations in Theorems/
  4. `#print axioms` for every `main` and `equiv`: only propext, Classical.choice, Quot.sound
  5. every Proof.lean proves exactly A.Statement
  5b. every `equiv`: no closed proof of A or B inside it; each `Iff.intro` direction is `fun h => …` using `h` (Lean, elaborated term)
  6. locked.txt: every hash matches, and lines are only ever added (compared with $GATE_BASE, default origin/main)
  7. data/tasks/*.json has the required fields
Plus a red-flag report (not a failure): statements closed outright by decide/simp/norm_num/trivial.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
THMS = ROOT / "Theorems"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_FIELDS = {"slug", "issue", "tier", "source", "statement_provenance", "verdict", "attempts",
                   "mathlib_lemmas", "toolchain", "mathlib_rev"}
# Check 3 has two parts. (a) The words that hide or silence things (`native_decide`, `guard_msgs`, `elab`, `macro`, ...)
# are matched in the RAW file text, comments and strings included: no lexer to fool, and a trick has to spell the word
# somewhere. (b) `sorry`, `admit` and `axiom` are matched as whole-word TOKENS of the code, after comments (`--`,
# nested `/- -/`, doc comments) and string literals are blanked, so prose like "we admit a cover" is fine. Part (b)
# is backed by Lean itself, so a lexer slip cannot let one through: check 3b walks the environment for any `axiom`,
# the build fails the check on "declaration uses `sorry`" (`admit` elaborates to `sorry`), and `#print axioms` (check 4)
# sees `sorryAx`. Silencing that warning needs a raw-scanned word (`guard_msgs`, `warn.`); guillemet names keep their text visible to (b), so `«sorry»` and `warn».` are seen. `\b` keeps `axioms`,
# `axiomatic`, `my_axiom` out.
FORBIDDEN_WORDS = ["native_decide", "guard_msgs", "implemented_by", "extern", "elab",
                   "macro", "syntax", "run_cmd", "run_tac", "run_elab", "macro_rules", "elab_rules"]
FORBIDDEN = re.compile(r"\b(?:" + "|".join(FORBIDDEN_WORDS) + r")\b|\b(?:warn|debug)»?\s*\.|#eval")
CODE_WORDS = re.compile(r"\b(?:sorry|sorryAx|admit|axiom)\b")
_INTERP = re.compile(r"[A-Za-z_][A-Za-z0-9_']*!\"")
_RAWSTR = re.compile(r'r(#*)"')
_CHAR = re.compile(r"'(?:\\.[^']*|[^\\\n])'")


def code_only(src: str) -> str:
    """`src` with comments and string literals blanked, code kept. One pass, so `"/-"` cannot open a comment and
    `--` inside a string is not one. Interpolated strings (`s!"…{code}…"`) keep their `{…}` parts as code."""
    n = len(src)

    def string(i: int, interp: bool) -> tuple[str, int]:
        """`i` is just after the opening quote; returns (code inside it, index after the closing quote)."""
        out = []
        while i < n and src[i] != '"':
            if src[i] == "\\":
                i += 2
            elif interp and src[i] == "{":
                inner, i = code(i + 1, True)
                out.append(" " + inner + " ")
            else:
                i += 1
        return "".join(out), i + 1

    def code(i: int, in_brace: bool) -> tuple[str, int]:
        out, depth = [], 0
        while i < n:
            two = src[i:i + 2]
            ident_before = i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'.")
            if two == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif two == "/-":
                d, i = 1, i + 2
                while i < n and d:
                    if src.startswith("/-", i):
                        d, i = d + 1, i + 2
                    elif src.startswith("-/", i):
                        d, i = d - 1, i + 2
                    else:
                        i += 1
                out.append(" ")
            elif (m := _INTERP.match(src, i)) and not ident_before:
                inner, i = string(m.end(), True)
                out.append(" " + inner + " ")
            elif (m := _RAWSTR.match(src, i)) and not ident_before:
                end = src.find('"' + m.group(1), m.end())
                i = n if end < 0 else end + 1 + len(m.group(1))
                out.append(" ")
            elif src[i] == "«":
                j = src.find("»", i)
                out.append(" " + src[i + 1:(n if j < 0 else j)] + " ")
                i = n if j < 0 else j + 1
            elif src[i] == '"':
                _, i = string(i + 1, False)
                out.append(" ")
            elif (m := _CHAR.match(src, i)) and not ident_before:
                i = m.end()
                out.append(" ")
            elif in_brace and src[i] == "{":
                depth += 1
                out.append("{")
                i += 1
            elif in_brace and src[i] == "}":
                if depth == 0:
                    return "".join(out), i + 1
                depth -= 1
                out.append("}")
                i += 1
            else:
                out.append(src[i])
                i += 1
        return "".join(out), i

    return code(0, False)[0]


def forbidden_hits(text: str) -> list[str]:
    """Forbidden words in a Lean source: raw-text words anywhere, `sorry`/`admit`/`axiom` only as code tokens."""
    return [m.group(0) for m in FORBIDDEN.finditer(text)] + [m.group(0) for m in CODE_WORDS.finditer(code_only(text))]


failures: list[str] = []


def fail(msg: str):
    failures.append(msg)
    print(f"  ✗ {msg}")


def ok(msg: str):
    print(f"  ✓ {msg}")


def run(cmd, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, **kw)


def module(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def slugs() -> list[str]:
    return sorted(d.name for d in THMS.iterdir() if d.is_dir() and (d / "A.lean").exists()) if THMS.exists() else []


# ---------- checks ----------
INDEX_LINE = re.compile(r"^(?:import\s+Theorems(?:\.\w+)+\s*|--.*|\s*)$")


def index_violations(text: str) -> list[str]:
    """Lines of Theorems.lean that are not `import Theorems.…`, blank, or a `--` comment. It is an index file only."""
    return [l for l in text.splitlines() if not INDEX_LINE.match(l)]


def check_imports():
    print("1. Every file is imported by Theorems.lean, and Theorems.lean is only an index")
    root = ROOT / "Theorems.lean"
    for l in index_violations(root.read_text()) if root.exists() else []:
        fail(f"Theorems.lean may only contain `import Theorems.…` lines, blanks and `--` comments; found: {l.strip()}")
    imported = set(re.findall(r"^import\s+(\S+)", root.read_text(), re.M)) if root.exists() else set()
    missing = [module(p) for p in sorted(THMS.rglob("*.lean"))] if THMS.exists() else []
    missing = [m for m in missing if m not in imported]
    for m in missing:
        fail(f"{m} is not imported by Theorems.lean, so it would never be built")
    if not missing:
        ok(f"{len(imported)} modules imported")


def check_build():
    print("2. lake build")
    r = run(["lake", "build"])
    if r.returncode != 0:
        fail("lake build failed")
        print((r.stdout + r.stderr)[-4000:])
    elif SORRY_WARNING.search(r.stdout + r.stderr):
        fail("lake build reports `declaration uses sorry` (Lean's own warning; covers `example`, which check 3b cannot see)")
        print("\n".join(l for l in (r.stdout + r.stderr).splitlines() if SORRY_WARNING.search(l)))
    else:
        ok("lake build succeeded, no sorry warnings")


def check_forbidden():
    print("3. Text scan: no sorry / admit / axiom tokens (comments and strings ignored); no native_decide / warning-silencing / meta-programming words anywhere")
    bad = 0
    files = (sorted(THMS.rglob("*.lean")) if THMS.exists() else []) + [ROOT / "Theorems.lean"]  # root file is built too
    for p in files:
        if not p.exists():
            continue
        for w in forbidden_hits(p.read_text()):
            fail(f"{p.relative_to(ROOT)}: `{w.strip()}`")
            bad += 1
    if not bad:
        ok("none found")


def lean_snippet(body: str, imports: str = "import Theorems") -> subprocess.CompletedProcess:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT / ".lake", delete=False) as f:
        f.write(f"{imports}\n\n{body}\n")
        name = f.name
    try:
        return run(["lake", "env", "lean", name], timeout=1200)
    finally:
        os.unlink(name)


# The decisive check: let Lean list every declaration. Text scanning cannot match Lean's lexer (`«/-»`, `s!"{"/-"}"`...),
# so this walks the environment instead. Any `axiom` declared in a Theorems module fails, and every declaration there
# (helpers and sanity sections included, not just main/equiv) must depend only on the standard axioms.
# Residual: an `example` is never added to the environment, so this cannot see it. A `sorry` there is still caught by
# check 2 (Lean's own "declaration uses `sorry`" warning). `example := by native_decide` is not caught by Lean-side
# checks (its aux axiom is discarded with the example); only the raw-text scan looks for it. That is a trust issue
# (compiled code decides a true statement), not a false claim.
SORRY_WARNING = re.compile(r"declaration uses [`']sorry")
LEAN_SCAN = """
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let consts := env.constants.fold (init := #[]) fun acc n ci => acc.push (n, ci)
  let mut count := 0
  for (n, ci) in consts do
    let ours := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!.getRoot == `Theorems
      | none => LOCAL_TOO
    unless ours do continue
    count := count + 1
    match ci with
    | .axiomInfo _ => IO.println s!"GATE-AXIOM {n}"
    | _ =>
      let axs ← collectAxioms n
      let extra := axs.toList.filter (fun a => !allowed.contains a)
      unless extra.length == 0 do IO.println s!"GATE-BAD {n}: {extra}"
  IO.println s!"GATE-SCANNED {count}"
"""
LEAN_LINE = re.compile(r"^GATE-(AXIOM|BAD) (.*)$", re.M)


def lean_scan(local_too: bool = False, imports: str = "import Lean\nimport Theorems", body: str = ""):
    """(compiled ok, scanned count, [problem lines]) from walking the environment in Lean."""
    r = lean_snippet(body + "\n" + LEAN_SCAN.replace("LOCAL_TOO", "true" if local_too else "false"), imports)
    out = r.stdout + r.stderr
    m = re.search(r"GATE-SCANNED (\d+)", out)
    return r.returncode == 0 and m is not None, int(m.group(1)) if m else 0, \
        [f"{k.lower()} {v}" for k, v in LEAN_LINE.findall(out)], out


def check_lean_scan():
    print("3b. Lean walks every Theorems declaration: no axiom, only standard axioms")
    good, count, problems, out = lean_scan()
    if not good:
        fail("Lean declaration scan did not run")
        print(out[-3000:])
    for pr in problems:
        fail(f"Lean scan: {pr}")
    if good and not problems:
        ok(f"{count} declarations in Theorems modules checked")


AXIOM_LINE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def bad_axioms(output: str) -> dict[str, set[str]]:
    """{declaration: axioms outside the allowed three} from `#print axioms` output."""
    out = {}
    for name, axs in AXIOM_LINE.findall(output):
        extra = {a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()} - ALLOWED_AXIOMS
        if extra:
            out[name] = extra
    return out


def check_axioms_and_statements():
    print("4–5. Axioms, and each proof proves A.Statement")
    lines, decls = [], []
    for s in slugs():
        d = THMS / s
        if (d / "Equiv.lean").exists():
            decls.append(f"TuriMath.{s}.equiv")
        if (d / "Proof.lean").exists():
            decls.append(f"TuriMath.{s}.main")
            lines.append(f"example : TuriMath.{s}.A.Statement := TuriMath.{s}.main")
    if not decls:
        ok("no proofs or equivalences yet")
        return
    lines += [f"#print axioms {x}" for x in decls]
    r = lean_snippet("\n".join(lines))
    out = r.stdout + r.stderr
    if r.returncode != 0:
        fail("axiom/statement check did not compile (a proof may not prove exactly A.Statement)")
        print(out[-3000:])
        return
    for name, extra in bad_axioms(out).items():
        fail(f"{name} uses axioms outside the standard three: {', '.join(sorted(extra))}")
    if not bad_axioms(out):
        ok(f"{len(decls)} declarations use only standard axioms")



# Check 5b: each direction of `equiv` must USE its hypothesis. `Iff.intro (fun _ => <Mathlib's proof of the other side>) …`
# builds and keeps `#print axioms` clean, yet proves nothing about meaning (Gate 1 finding, issue #13/#14). Lean checks the
# elaborated term: normalise it (beta, zeta so an unused `have` vanishes, constructor projections, inline the repo's own
# theorems), then two layers.
#   Layer 1 (any proof shape, incl. `rw`/`simp` proofs): no closed subterm of the term may itself prove A or B, up to
#     unfolding. `fun _ => thm`, `iff_of_true a b`, `Function.const …`, a helper `P → Q` ignoring its argument all fail.
#   Layer 2 (when the head is `Iff.intro`): both directions are `fun h => body` with the fvar `h` occurring in `body`.
# Residual (left to Gödel's critique): a hypothesis that is mentioned but still irrelevant, e.g. `fun h => (iff_of_true a b).mp h`
# where a, b are stated in some normal form other than A or B, and any definition that discards an argument
# (`Function.const`, structure projection functions such as `And.left ⟨h, x⟩`, …).
EQUIV_LEAN = """
open Lean Meta Elab Command

def gateOurs (env : Environment) (n : Name) (localToo : Bool) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Theorems
  | none => localToo

/-- Normalise a proof term so that tricks which only *mention* the hypothesis disappear: beta, zeta (an unused
`have`/`let` vanishes), mdata and projections of constructors. -/
def gateNorm (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .mdata _ b => return .visit b
    | .proj _ i s =>
      let s ← whnfCore s
      let args := s.getAppArgs
      if (s.getAppFn.isConstOf `And.intro || s.getAppFn.isConstOf `Prod.mk || s.getAppFn.isConstOf `Exists.intro)
          && 2 + i < args.size then
        return .visit args[2 + i]!
      return .continue
    | _ => return .continue)

/-- Unfold the repo's own theorem at the head of `e` (helper lemmas, `equiv.proof_n`), then normalise. -/
partial def gateUnfoldOurs (localToo : Bool) (fuel : Nat) (e : Expr) : MetaM Expr := do
  let e ← gateNorm e
  match fuel, e.getAppFn with
  | fuel + 1, .const c us =>
    let env ← getEnv
    if gateOurs env c localToo then
      if let some (.thmInfo ci) := env.find? c then
        return ← gateUnfoldOurs localToo fuel ((ci.value.instantiateLevelParams ci.levelParams us).beta e.getAppArgs)
    return e
  | _, _ => return e

/-- Look through the wrappers `rw`/`unfold` put around a proof. -/
partial def gateStrip (e : Expr) : Expr :=
  let e := e.consumeMData
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some `Eq.mpr | some `Eq.mp | some `cast => if args.size == 4 then gateStrip args[3]! else e
  | some `id => if args.size == 2 then gateStrip args[1]! else e
  | _ => e

def gateDir (localToo : Bool) (dir : String) (f : Expr) : MetaM (Option String) := do
  let f := gateStrip (← gateUnfoldOurs localToo 8 f)
  match f with
  | .lam .. =>
    lambdaBoundedTelescope f 1 fun xs b =>
      if b.containsFVar xs[0]!.fvarId! then return none
      else return some s!"{dir}: the hypothesis is never used (`fun _ => …`): the direction proves its goal without the other statement"
  | _ => return none      -- not a lambda (`Iff.mp foo`, a rewrite): layer 1 still rejects closed proofs of either side

/-- `isDefEq` under a small heartbeat budget; running out of it counts as "not the same statement". -/
def gateDefEq (x y : Expr) : MetaM Bool :=
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) (isDefEq x y))
    (fun _ => pure false)

/-- The outer-shape keys of a statement at every unfolding level of its head definition (so `Set.Infinite s` and its
unfolded `¬ Set.Finite s` share a key whatever depth each side was written at). Used only to skip hopeless defeq checks. -/
partial def gateShapes (e : Expr) : MetaM (Array String) := do
  let e ← instantiateMVars e
  let rec go (e : Expr) (fuel : Nat) (acc : Array String) : MetaM (Array String) := do
    let e ← whnfCore e
    let k := match e with
      | .forallE .. => "forall"
      | e => match e.getAppFn with | .const c _ => c.toString | _ => "other"
    let acc := acc.push k
    match fuel with
    | 0 => return acc
    | fuel + 1 => match ← unfoldDefinition? e with
      | some e' => go e' fuel acc
      | none => return acc
  go e 32 #[]

def gateSameShape (x y : Array String) : Bool := x.any (y.contains ·)

structure GateScan where
  seen : Std.HashSet Expr := {}
  consts : Std.HashSet Name := {}
  found : Array String := #[]

/-- Layer 1: no closed subterm of the proof (nor of the repo's own helper theorems it uses) may itself prove A or B,
up to unfolding. Subterms of a different outer shape are skipped without a defeq check. -/
partial def gateClosedProofs (localToo : Bool) (a b : Expr) (sa sb : Array String) (e : Expr) : StateRefT GateScan MetaM Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  if !e.hasLooseBVars && !e.hasFVar && !e.isSort then
    try
      if (← isProof e) then
        let ty ← inferType e
        let sh ← gateShapes ty
        let hit ← if gateSameShape sh sa && (← gateDefEq ty a) then pure (some "left")
                  else if gateSameShape sh sb && (← gateDefEq ty b) then pure (some "right") else pure none
        if let some side := hit then
          let shown ← ppExpr e
          modify fun s => { s with found := s.found.push s!"a closed proof of the {side} statement is built into the term ({shown})" }
          return
    catch _ => pure ()
  match e with
  | .const c _ =>
    let env ← getEnv
    if gateOurs env c localToo && !(← get).consts.contains c then
      modify fun s => { s with consts := s.consts.insert c }
      if let some (.thmInfo ci) := env.find? c then gateClosedProofs localToo a b sa sb ci.value
  | .app f x => gateClosedProofs localToo a b sa sb f; gateClosedProofs localToo a b sa sb x
  | .lam _ t b' _ => gateClosedProofs localToo a b sa sb t; gateClosedProofs localToo a b sa sb b'
  | .forallE _ t b' _ => gateClosedProofs localToo a b sa sb t; gateClosedProofs localToo a b sa sb b'
  | .letE _ t v b' _ =>
    gateClosedProofs localToo a b sa sb t; gateClosedProofs localToo a b sa sb v; gateClosedProofs localToo a b sa sb b'
  | .mdata _ x => gateClosedProofs localToo a b sa sb x
  | .proj _ _ x => gateClosedProofs localToo a b sa sb x
  | _ => pure ()

set_option maxHeartbeats 0 in
def gateEquiv (localToo : Bool) (n : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo ci) := env.find? n | IO.println s!"GATE-EQUIV-BAD {n}: not found or not a theorem"; return
  let ty ← whnfR ci.type
  let (a, b) ← match ty.getAppFnArgs with
    | (`Iff, #[a, b]) => pure (a, b)
    | _ => do IO.println s!"GATE-EQUIV-BAD {n}: not stated as `A.Statement ↔ B.Statement`"; return
  let v ← gateUnfoldOurs localToo 8 ci.value
  let (_, st) ← (gateClosedProofs localToo a b (← gateShapes a) (← gateShapes b) v).run {}
  let mut bad : Array String := st.found
  let v := gateStrip v
  let args := v.getAppArgs
  if v.getAppFn.isConstOf `Iff.intro && args.size == 4 then
    for r in [← gateDir localToo "mp (A → B)" args[2]!, ← gateDir localToo "mpr (B → A)" args[3]!] do
      if let some m := r then bad := bad.push m
  if bad.isEmpty then IO.println s!"GATE-EQUIV-OK {n}"
  else for m in bad do IO.println s!"GATE-EQUIV-BAD {n}: {m.replace "\n" " "}"
"""
EQUIV_LINE = re.compile(r"^GATE-EQUIV-(OK|BAD) (\S+?)(?::|$) ?(.*)$", re.M)


def equiv_scan(names: list[str], local_too: bool = False, imports: str = "import Lean\nimport Theorems", body: str = ""):
    """(compiled ok, {name: [problems]}) from Lean's view of each `equiv` proof term."""
    names_lit = ", ".join(f"`{n}" for n in names)
    run_it = (f"\nset_option maxHeartbeats 0 in\n#eval show MetaM Unit from do\n  for n in [{names_lit}] do gateEquiv {'true' if local_too else 'false'} n\n")
    r = lean_snippet(body + "\n" + EQUIV_LEAN + run_it, imports)
    out = r.stdout + r.stderr
    res: dict[str, list[str]] = {}
    for kind, name, msg in EQUIV_LINE.findall(out):
        res.setdefault(name, [])
        if kind == "BAD":
            res[name].append(msg)
    return r.returncode == 0 and all(n in res for n in names), res, out


def check_equiv_uses_hypothesis():
    print("5b. Each direction of every equiv uses its hypothesis")
    names = [f"TuriMath.{s}.equiv" for s in slugs() if (THMS / s / "Equiv.lean").exists()]
    if not names:
        ok("no equivalences yet")
        return
    good, res, out = equiv_scan(names)
    if not good:
        fail("equiv hypothesis check did not run")
        print(out[-3000:])
        return
    for n, probs in res.items():
        for p in probs:
            fail(f"{n}: {p}")
    if not any(res.values()):
        ok(f"{len(names)} equivalences: both directions use their hypothesis")


def check_locked():
    print("6. Locked statements")
    path = ROOT / "locked.txt"
    if not path.exists():
        fail("locked.txt is missing")
        return
    entries = [l.split() for l in path.read_text().splitlines() if l.strip() and not l.startswith("#")]
    bad = 0
    for digest, file in entries:
        f = ROOT / file
        if not f.exists():
            fail(f"locked file {file} was deleted"); bad += 1
        elif hashlib.sha256(f.read_bytes()).hexdigest() != digest:
            fail(f"locked file {file} was changed"); bad += 1
    base = os.environ.get("GATE_BASE", "origin/main")
    old = run(["git", "show", f"{base}:locked.txt"])
    if old.returncode == 0:
        now = set(path.read_text().splitlines())
        for line in old.stdout.splitlines():
            if line.strip() and line not in now:
                fail(f"locked.txt line removed or changed: {line}"); bad += 1
    if not bad:
        ok(f"{len(entries)} locked files unchanged")


def check_metadata():
    print("7. Task metadata")
    bad = 0
    for p in sorted((ROOT / "data/tasks").glob("*.json")):
        if p.name.startswith("_"):
            continue
        try:
            missing = REQUIRED_FIELDS - set(json.loads(p.read_text()))
        except json.JSONDecodeError as e:
            fail(f"{p.name}: not valid JSON ({e})"); bad += 1
            continue
        if missing:
            fail(f"{p.name}: missing {', '.join(sorted(missing))}"); bad += 1
    for s in slugs():
        if (THMS / s / "Proof.lean").exists() and not (ROOT / f"data/tasks/{s}.json").exists():
            fail(f"{s} has a proof but no data/tasks/{s}.json"); bad += 1
    if not bad:
        ok("metadata complete")


def red_flags():
    print("Red flags (report only; Gödel reads this)")
    found = 0
    for s in slugs():
        for side in ("A", "B"):
            if not (THMS / s / f"{side}.lean").exists():
                continue
            body = (f"set_option maxHeartbeats 20000 in\n"
                    f"example : TuriMath.{s}.{side}.Statement := by\n"
                    f"  unfold TuriMath.{s}.{side}.Statement\n"
                    f"  first | trivial | decide | simp | norm_num")
            r = lean_snippet(body, f"import Theorems.{s}.{side}\nimport Mathlib")
            if r.returncode == 0:
                print(f"  ⚑ {s}.{side}: closed outright by trivial/decide/simp/norm_num: probably weakened")
                found += 1
    if not found:
        print("  none")


# ---------- Gate 0 self-test ----------
PLANTED = {
    "sorry": ("theorem planted : 1 + 1 = 3 := by sorry", "sorryAx"),
    "attribute axiom": ("@[simp] axiom planted_ax : 1 + 1 = 3\ntheorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "modified axiom": ("set_option autoImplicit false in\n@[simp]\nprivate axiom planted_ax : 1 + 1 = 3\n"
                       "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "same-line axiom": ("theorem t0 : True := trivial axiom planted_ax : 1 + 1 = 3\n"
                        "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "axiom hidden by strings": ('def s1 := "/-"\naxiom planted_ax : 1 + 1 = 3\ndef s2 := "-/"\n'
                                "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "quoted set_option": ('set_option trace.profiler.output "a b" in axiom planted_ax : 1 + 1 = 3\n'
                          "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "guillemet-hidden axiom": ("def «/-» := 1\naxiom planted_ax : 1 + 1 = 3\ndef «-/» := 2\n"
                               "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "interpolation-hidden axiom": ('def x1 := s!"{"/-"}"\naxiom planted_ax : 1 + 1 = 3\ndef x2 := s!"{"-/"}"\n'
                                   "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "guillemet line comment": ("def «--» := 3 axiom planted_ax : 1 + 1 = 3\n"
                               "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "guillemet quote": ('def «"» := 4\naxiom planted_ax : 1 + 1 = 3\ndef «x"» := 5\n'
                        "theorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
    "axiom": ("axiom planted_ax : 1 + 1 = 3\ntheorem planted : 1 + 1 = 3 := planted_ax", "planted_ax"),
}


# Forms that silence Lean's own sorry warning, so only the raw-text scan can catch them.
RAW_PLANTS = {
    "guard_msgs silences sorry warning": 'def x1 := s!"{"/-"}"\n/-- warning: declaration uses `sorry` -/\n#guard_msgs in\n'
                                         'example : ∃ n : Nat, n + 1 = 0 := by sorry\ndef x2 := s!"{"-/"}"',
    "guillemet warn».«sorry» false + sorryAx": 'set_option «warn».«sorry» false in\nexample : ∃ n : Nat, n + 1 = 0 := sorryAx _ true\n',
    "warn.«sorry» false + sorryAx": 'set_option warn.«sorry» false in\nexample : ∃ n : Nat, n + 1 = 0 := sorryAx _ true\n',
    "warn.sorry false": 'def x1 := s!"{"/-"}"\nset_option warn.sorry false in\nexample : ∃ n : Nat, n + 1 = 0 := by sorry\n'
                        'def x2 := s!"{"-/"}"',
}
# Prose that must NOT trip the scan: the English word in comments and strings (issue theorems#16).
CLEAN_TEXTS = {
    "admit in a line comment": "-- every cover admits a finite subcover\ntheorem t : True := trivial\n",
    "admit in a doc comment": "/-- A set that admits a bound; no sorry here, no axiom either. -/\ndef d := 1\n",
    "words in a nested block comment": "/- outer /- inner admit -/ still comment: sorry axiom -/\ndef d := 1\n",
    "words in a string": 'def s := "we admit it: sorry, axiom"\n',
    "words in a raw string": 'def s := r#"admit " sorry"#\n',
    "`--` inside a string is not a comment": 'def s := "--"\ntheorem t : True := trivial\n',
}
# Real tokens that MUST trip the scan even when dressed up with comments and strings around them.
CODE_TEXTS = {
    "sorry in code": "theorem t : 1 + 1 = 3 := by sorry\n",
    "sorry after a comment on the line above": "-- fine\ntheorem t : 1 + 1 = 3 := by sorry\n",
    "admit tactic": "theorem t : 1 + 1 = 3 := by admit\n",
    "sorry inside an interpolation": 'def s := s!"{(sorry : Nat)}"\n',
    "axiom after a string with `/-`": 'def s := "/-"\naxiom a : False\n',
    "axiom after a comment closed on the same line": "/- c -/ axiom a : False\n",
    "sorry after a block comment containing `--`": "/- -- -/ def x : Nat := sorry\n",
    "sorry after a char literal": "def c := '\"'\ndef x : Nat := sorry\n",
}
SORRY_PLANT = ('def x1 := s!"{"/-"}"\nexample : ∃ n : Nat, n + 1 = 0 := by sorry\ndef x2 := s!"{"-/"}"')


# Gate 1 (issue #14) plants: every one of these builds, but an `equiv` direction ignores its hypothesis, so check 5b must flag it.
EQUIV_PRELUDE = ("set_option linter.unusedVariables false\n"
                 "def P : Prop := ∀ n : Nat, n = n\ndef Q : Prop := ∀ m : Nat, m + 0 = m\n"
                 "theorem aux_pq : P → Q := fun _ m => rfl\n"
                 "def R (n : Nat) : Prop := n = n\ndef S (n : Nat) : Prop := n + 0 = n\n"
                 "def P2 : Prop := R 3\ndef Q2 : Prop := S 3\n"
                 "theorem hp : R 3 := rfl\ntheorem hq : S 3 := rfl\n")
EQUIV_PLANTS = {
    "fun _ forward": "theorem t : P ↔ Q := Iff.intro (fun _ m => rfl) (fun h n => h n ▸ rfl)",
    "fun _ backward": "theorem t : P ↔ Q := Iff.intro (fun h m => h m) (fun _ n => rfl)",
    "tactic intro _": "theorem t : P ↔ Q := by\n  constructor\n  · intro _ m; rfl\n  · intro h n; exact h n",
    "intro then clear": "theorem t : P ↔ Q := by\n  constructor\n  · intro h; clear h; intro m; rfl\n  · intro h; exact fun n => h n",
    "unused have": "theorem t : P ↔ Q := by\n  constructor\n  · intro h; have _ := h; intro m; rfl\n  · intro h; exact fun n => h n",
    "mentioned only by beta": "theorem t : P ↔ Q := Iff.intro (fun h => (fun (_ : P) => (fun m => rfl : Q)) h) (fun h => h)",
    "unfolded then intro _": "theorem t : P ↔ Q := by\n  unfold P Q\n  constructor\n  · intro _ m; rfl\n  · intro h n; exact h n",
    "iff_of_true": "theorem t : P ↔ Q := iff_of_true (fun n => rfl) (fun m => rfl)",
    "Function.const direction": "theorem t : P ↔ Q := Iff.intro (Function.const P (fun m => rfl)) (fun h => h)",
    "direction hidden in helper": "theorem t : P ↔ Q := Iff.intro aux_pq (fun h => h)",
    "simp closes with closed lemma": "theorem t : P ↔ Q := by\n  have hq : Q := fun m => rfl\n  simp [hq, P]",
    "rewrite with proof of A": "theorem t : P ↔ Q := by\n  have hp : P := fun n => rfl\n  have hq : Q := fun m => rfl\n  rw [iff_true_intro hp, iff_true_intro hq]",
    "def-headed iff_of_true": "theorem t : P2 ↔ Q2 := iff_of_true hp hq",
    "def-headed simp only": "theorem t : P2 ↔ Q2 := by simp only [P2, Q2, hp, hq]",
    "wrapped by Eq.mpr": "theorem t : P ↔ Q := by\n  unfold P Q\n  constructor\n  · intro _ m; rfl\n  · intro h; exact h",
}
EQUIV_CONTROLS = {
    "both directions use h": "theorem t : P ↔ Q := Iff.intro (fun h m => h m) (fun h n => h n)",
    "tactic, unfolded": "theorem t : P ↔ Q := by\n  unfold P Q\n  constructor\n  · intro h m; exact h m\n  · intro h n; exact h n",
    "Iff.rfl": "theorem t : P ↔ P := Iff.rfl",
    "proved by rewriting (rw)": "theorem t : P ↔ Q := by\n  have e : P = Q := rfl\n  rw [e]",
    "def-headed both used": "theorem t : P2 ↔ Q2 := Iff.intro (fun h => h) (fun h => h)",
    "not_congr rewrite": "theorem t : ¬ P ↔ ¬ Q := not_congr (Iff.intro (fun h m => h m) (fun h n => h n))",
}


def equiv_selftest() -> int:
    errors = 0
    for name, src in {**EQUIV_PLANTS, **EQUIV_CONTROLS}.items():
        must_fail = name in EQUIV_PLANTS
        good, res, out = equiv_scan(["t"], local_too=True, imports="import Lean\nimport Mathlib.Init", body=EQUIV_PRELUDE + src)
        flagged = good and bool(res.get("t"))
        passed = good and not res.get("t")
        verdict = "caught" if must_fail and flagged else "accepted" if not must_fail and passed else "WRONG"
        print(f"  equiv {'plant' if must_fail else 'control'} {name}: {verdict}")
        if not good:
            print(out[-1500:])
        errors += verdict == "WRONG"
    return errors


def selftest() -> int:
    print("Gate 0 self-test: the gate must reject a planted sorry and a planted extra axiom")
    errors = 0
    for name, (src, axiom) in PLANTED.items():
        caught_text = bool(forbidden_hits(src))
        good, _, problems, out = lean_scan(local_too=True, imports="import Lean\nimport Mathlib.Init", body=src)
        caught_lean = good and any(" planted" in pr or axiom in pr for pr in problems)
        status = "caught" if caught_lean and caught_text else "MISSED"      # both the raw scan and Lean must catch it
        print(f"  {name}: Lean scan {'✓' if caught_lean else '✗'} · raw scan {'✓' if caught_text else '✗'} → {status}")
        if not good:
            print(out[-1500:])
        errors += status != "caught"
    for name, src in RAW_PLANTS.items():
        caught = bool(forbidden_hits(src))
        print(f"  {name}: raw text scan {'✓' if caught else '✗'} → {'caught' if caught else 'MISSED'}")
        errors += not caught
    for name, src in CLEAN_TEXTS.items():
        hits = forbidden_hits(src)
        print(f"  {name}: passes the scan {'✓' if not hits else '✗ ' + str(hits)} → {'ok' if not hits else 'FALSE POSITIVE'}")
        errors += bool(hits)
    for name, src in CODE_TEXTS.items():
        hits = forbidden_hits(src)
        print(f"  {name}: raw/token scan {'✓' if hits else '✗'} → {'caught' if hits else 'MISSED'}")
        errors += not hits
    root_plant = "import Theorems.Tmp.A\nimport Mathlib.Init\nset_option warn.sorry false in\nexample : ∃ n : Nat, n + 3 = 0 := by sorry\n"
    ok_index = not index_violations("-- note\n\nimport Theorems.Tmp.A\nimport Theorems.Foo.Proof\n")
    caught = bool(index_violations(root_plant)) and bool(forbidden_hits(root_plant)) and ok_index
    print(f"  code in root Theorems.lean: index check + raw scan {'✓' if caught else '✗'} → {'caught' if caught else 'MISSED'}")
    errors += not caught
    r = lean_snippet(SORRY_PLANT, "import Mathlib.Init")
    caught = bool(SORRY_WARNING.search(r.stdout + r.stderr))
    print(f"  example-sorry hidden by interpolation: raw scan {'✓' if forbidden_hits(SORRY_PLANT) else '✗'}"
          f" · Lean's sorry warning {'✓' if caught else '✗'} → {'caught' if caught else 'MISSED'}")
    errors += not caught
    errors += equiv_selftest()
    print("Gate 0 passed" if not errors else "Gate 0 FAILED")
    return 1 if errors else 0


def main() -> int:
    (ROOT / ".lake").mkdir(exist_ok=True)
    if "--selftest" in sys.argv:
        return selftest()
    check_imports()
    check_build()
    check_forbidden()
    check_lean_scan()
    if not failures:                 # the Lean checks need a successful build
        check_axioms_and_statements()
        check_equiv_uses_hypothesis()
    check_locked()
    check_metadata()
    if not failures:
        red_flags()
    print("\nGATE " + ("GREEN" if not failures else f"RED ({len(failures)} problem{'s' * (len(failures) != 1)})"))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
