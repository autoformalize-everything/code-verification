#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

"""Checks import rules for the `Symbolic/` and `LibsignalBinary/` Lean trees.

Usage (from any directory): Symbolic/scripts/check_symbolic_deps.py [--root REPO]

Scans non-ignored `.lean` files outside `arm64-semantics/`, `.GeneratedLean/`, and
`Symbolic/docs/` (except `lakefile.lean`), plus any materialized checkpoint files under
`BugInjection/Proofs/Binary/*/Call<k>/`. A module is local if its first component is a
top-level repository directory or file; all other modules are treated as external packages.

1. `Symbolic.*` and symbolic `BugInjection.*` modules import only `Symbolic.*`, symbolic
   `BugInjection.*`, `LibsignalBinary.*`, `GeneratedLean.*`, `DyLeanLemmas.*`, and external
   packages (never `Computational.*` or computational `BugInjection.*`). Furthermore, `Symbolic.*`
   modules may import only `LibsignalBinary.Specifications.*` and `LibsignalBinary.UntrustedSpecs.*`
   from `LibsignalBinary` (never `LibsignalBinary.Proofs.*` or other internal `LibsignalBinary`
   modules). Computational
   bug-injection modules split into three roles:
   - `BugInjection/Framework/Computational*.lean` (trusted computational disproof predicates):
     may import `Computational.Specifications.*`, `LibsignalBinary.Specifications.*`, and other
     computational framework modules;
   - `BugInjection/**/DisproofComputational.lean` (thin statement-only disproof wrappers): may
     import only `BugInjection.Framework.Computational*`, `Computational.Specifications.*`,
     `LibsignalBinary.Specifications.*`, `GeneratedLean.BugInjectionMutant`, and (privately)
     carrier modules under `BugInjection.Proofs.Computational.*` (never `LibsignalBinary.Proofs.*`,
     `ProofLib.*`, `BugInjection.Proofs.{Binary,Spec}.*`, or on-demand `Call<k>` modules);
   - `BugInjection/Proofs/Computational/**` (untrusted disproof proof tree): may import
     `Computational.{Specifications,Proofs}.*`, other computational `BugInjection.*` modules, and
     symbolic-free shared binary carriers (`BugInjection/Proofs/Binary/`, `DirectElfCompat`,
     `BugInjection/Proofs/Spec/CliExec/`), and must not reach `Symbolic.*`.
2. `LibsignalBinary.*` imports only `LibsignalBinary.*`, `GeneratedLean.*`, `DyLeanLemmas.*`, and
   external packages (never `Symbolic.*` or `BugInjection.*`). In addition,
   `LibsignalBinary.UntrustedSpecs.*` modules may privately `import LibsignalBinary.Proofs.*` for
   theorem proofs, but never `public import` proofs, tests, or machine-code modules
   (`LibsignalBinary.Proofs.*`, `LibsignalBinary.SpecAudit`, `Arm64.Legacy.*`, `GeneratedLean.*`,
   `ProofLib.*`, `VerifiedLibraries.*`, or any `Proofs`/`Tests` component), and
   `LibsignalBinary/UntrustedSpecs/**/*Defs.lean` may not import those modules even privately.
3. Modules outside `Symbolic/` and `BugInjection/` do not import `Symbolic.*` or `BugInjection.*`,
   except `comparator/` (`COMPARATOR_DIRS`).
4. The local import closure of `STATEMENT_ROOTS` contains no computational or CryptoGames module
   (`CRYPTO_GAMES`).
5. The local import closure of `HEADLINE_ROOTS` contains no proof, untrusted-spec, test,
   bug-injection, bridge, theorem, spec-audit, or computational module (`HEADLINE_FORBIDDEN`, or
   any `Proofs`/`Tests` component).
6. `Symbolic/Theorems/*.lean` modules do not `public import` proof, untrusted-spec, test,
   bug-injection, or bridge modules (`THEOREM_PUBLIC_FORBIDDEN`, or any `Proofs` component),
   `BugInjection/**/DisproofComputational.lean` wrappers do not `public import` any `Proofs` module,
   and `comparator/ComparatorChallenge/Symbolic/*.lean` modules do not import proof,
   untrusted-spec, test, bug-injection, bridge, theorem, or computational modules.

Rules 1 and 2 also report local `Symbolic.*`, `LibsignalBinary.*`, and `DyLeanLemmas.*` imports
with no source file.
Exits with status 1 if any rule is violated. Requires only Python 3 (and `git` in a worktree).
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys

EXCLUDE = ("arm64-semantics/", ".GeneratedLean/", "Symbolic/docs/")
# Comparator challenge and solution tree, exempt from rule 3.
COMPARATOR_DIRS = ("comparator/",)
IGNORE_DIRS = frozenset({".git", ".lake", "build", "target", "vendor", ".GeneratedLean"})
SYMBOLIC = "Symbolic"
BUG_INJECTION = "BugInjection"
BINARY = "LibsignalBinary"
GENERATED = "GeneratedLean"
# Theorem-only lemmas for `DY.*` and `Comparse.*` (`DyLeanLemmas/README.md`), importable by any tree.
DYLEAN_LEMMAS = "DyLeanLemmas"
# Trusted statement roots of the machine-free symbolic chain (rule 4).
STATEMENT_ROOTS = (
    # Symbolic protocol models and security queries.
    "Symbolic.Specifications.Model.MsgKeys",
    "Symbolic.Specifications.Model.TripleRatchet",
    "Symbolic.Specifications.Model.PQXDH",
    "Symbolic.Specifications.Model.Composed",
    "Symbolic.Specifications.Security.Model",
    # Concrete extern interpretation laws.
    "Symbolic.Specifications.Concrete.ExternInterpretation",
    # CLI refinement statement. `ElfBinding.lean`, `Security/Binary.lean`, and
    # `RefinementPreservation.lean` are checked under `HEADLINE_ROOTS` (rule 5) instead because
    # `HooksMatchInterpretation` imports `LibsignalBinary.Specifications.CryptoGames`;
    # `machine_free_check.py` checks constant-level machine-freedom of `Statement.lean`,
    # `CliSetup.lean`, and `Security/AsmSecure.lean`.
    "Symbolic.Specifications.Refinement.Statement",
    # Hardware-trace attacker and security queries.
    "Symbolic.Specifications.Security.AsmSecure",
)
# Computational and CryptoGames module prefixes forbidden in `STATEMENT_ROOTS` closures.
CRYPTO_GAMES = ("Computational", "LibsignalBinary.Specifications.CryptoGames",
                "LibsignalBinary.Proofs.CryptoGames")
# Binary-level headline specification roots (rule 5). `LibsignalBinary.Specifications.CryptoGames`
# is permitted here because `HooksMatchInterpretationKg` in `ElfBinding.lean` references CryptoGames
# primitive definitions (`aesCbcEncrypt`, `bytesToKey32`, `bytesToBlock`, `kyber1024KeyPair`,
# `realXeddsaSign`).
HEADLINE_ROOTS = (
    "Symbolic.Specifications.Security.Binary",
    "Symbolic.Specifications.Security.Readable",
    "Symbolic.Specifications.Refinement.ElfBinding",
    "Symbolic.Specifications.Refinement.RefinementPreservation",
    "LibsignalBinary.Specifications.SignalSession.CliElf",
)
HEADLINE_FORBIDDEN = (
    "Symbolic.Proofs",
    "Symbolic.Tests",
    "BugInjection",
    "DyLeanLemmas",
    "Symbolic.Theorems",
    "LibsignalBinary.Proofs",
    "LibsignalBinary.UntrustedSpecs",
    "LibsignalBinary.SpecAudit",
    "Computational",
)
THEOREM_PUBLIC_FORBIDDEN = (
    "Symbolic.Proofs",
    "Symbolic.Tests",
    "BugInjection",
    "DyLeanLemmas",
    "LibsignalBinary.Proofs",
    "LibsignalBinary.UntrustedSpecs",
    "Computational.Proofs",
)
# Gitignored per-call aggregators (`Call<k>.lean`) and checkpoint directories (`Call<k>/`)
# generated at prove-time by `scripts/bug_injection.py gen-ckpt` from per-bug `calls_spec.json`.
# - When `Call<k>.lean` and `Call<k>/` do not exist on disk, rule 1 allows a missing `Call<k>`
#   import only from the matching `<BugDir>.NodesPlaced` module and only when `k` is explicitly
#   declared in `<BugDir>/calls_spec.json`.
# - When `Call<k>/` does not exist on disk, rule 1 allows missing `{Call<k>.C<name>, Call<k>.Ckpt<dst>}`
#   imports only within that same declared `Call<k>` (or strictly matching `ckpt_chunk_plan.json`
#   if a static plan file is present). Once `Call<k>/` exists (even if empty or partial), zero
#   relaxation applies and `lean_files()` includes `Call<k>.lean` and `Call<k>/*.lean` in rules 1-6.
GENERATED_CKPT_BUG_DIRS = {
    "small-subgroup": "SmallSubgroup",
    "weak-state": "WeakState",
    "wrong-receiver-uks": "WrongReceiverUks",
    "addr-key-leak": "AddrKeyLeak",
    "unack-prekey-omitted": "UnackPrekeyOmitted",
    "recv-chain-priv-retained": "RecvChainPrivRetained",
    "keep-opk": "KeepOpk",
    "verify-mac-skip": "VerifyMacSkip",
    "promoted-prekey-headers": "PromotedPrekeyHeaders",
    "implicit-reject-mac": "ImplicitRejectMac",
    "evicted-chain-skipped-key": "EvictedChainSkippedKey",
    "zero-base-key-pqxdh": "ZeroBaseKeyPqxdh",
    "pqxdh-kem-ss-omitted": "PqxdhKemSsOmitted",
    "dh-ratchet-no-send-step": "DhRatchetNoSendStep",
    "decrypt-clone-not-persisted": "DecryptCloneNotPersisted",
    "signal-msg-canonical-mac": "SignalMsgCanonicalMac",
    "prekey-start-v3-accept": "PrekeyStartV3Accept",
    "skipped-key-replay": "SkippedKeyReplay",
    "exit1-eager-session-commit": "Exit1EagerSessionCommit",
    "pre-abort-stdout-exfil": "PreAbortStdoutExfil",
    # --- natural-02 ---
    "02-pqxdh-missing-discontinuity-prefix": "N02PqxdhMissingDiscontinuityPrefix",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-03 ---
    "03-pqxdh-canonicality-wrong-key": "N03PqxdhCanonicalityWrongKey",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-05 ---
    "05-kem-ciphertext-prefix-slice": "N05KemCiphertextPrefixSlice",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-08 ---
    "08-prekey-version-lt-bound": "N08PrekeyVersionLtBound",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-18 ---
    "18-chain-key-hmac-swapped-key-and-seed": "N18ChainKeyHmacSwappedKeyAndSeed",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-19 ---
    "19-root-key-create-chain-omits-prior-root-salt": "N19RootKeyCreateChainOmitsPriorRootSalt",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-20 ---
    "20-skipped-message-key-find-without-remove": "N20SkippedMessageKeyFindWithoutRemove",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-22 ---
    "22-consume-message-key-off-by-one-chain-update": "N22ConsumeMessageKeyOffByOneChainUpdate",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-25 ---
    "25-signal-message-mac-omits-version-byte": "N25SignalMessageMacOmitsVersionByte",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-31 ---
    "31-pqxdh-otpk-identity-key-dh": "N31PqxdhOtpkIdentityKeyDh",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-33 ---
    "33-prekey-omitted-otpk-removal": "N33PrekeyOmittedOtpkRemoval",
    # ----------------------------------------------------------------
    #
    # ----------------------------------------------------------------
    # --- natural-39 ---
    "39-signal-message-version-low-nibble-mask": "N39SignalMessageVersionLowNibbleMask",
    # ----------------------------------------------------------------
}
GENERATED_CKPT_CALL_PARENTS = tuple(
    f"BugInjection/Proofs/Binary/{d}"
    for d in sorted(set(GENERATED_CKPT_BUG_DIRS.values()))
)
GENERATED_CKPT_PLAN_REL = "BugInjection/Proofs/Binary/ckpt_chunk_plan.json"
GENERATED_CKPT_CALL_DIR_RE = re.compile(r"\ACall(?:K[01]|\d+)\Z")
GENERATED_CKPT_CALL_FILE_RE = re.compile(r"\ACall(?:K[01]|\d+)\.lean\Z")
GENERATED_CKPT_BASE_LINES_FILE_RE = re.compile(r"\ABaseLines(?:1[0-5]|[0-9])\.lean\Z")
GENERATED_CKPT_BASE_CHECK_FILE_RE = re.compile(r"\ABaseCheck(?:1[0-5]|[0-9])\.lean\Z")
GENERATED_CKPT_SHARD_MOD_RE = re.compile(
    r"\ABugInjection\.Proofs\.Binary\.([A-Za-z0-9_]+)\.(Call(?:K[01]|\d+))\.(?:C|Ckpt)[0-9]+(?:s[0-9A-Za-z]+)?\Z"
)
GENERATED_CKPT_BASE_LINES_MOD_RE = re.compile(
    r"\ABugInjection\.Proofs\.Binary\.([A-Za-z0-9_]+)\.BaseLines(1[0-5]|[0-9])\Z"
)
GENERATED_CKPT_BASE_CHECK_MOD_RE = re.compile(
    r"\ABugInjection\.Proofs\.Binary\.([A-Za-z0-9_]+)\.BaseCheck(1[0-5]|[0-9])\Z"
)

_COMMENT_TOKEN = re.compile(r"/-|-/|--")
_IMPORT = re.compile(r"(public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)")

def strip_line(line, depth):
    """Returns the non-comment code in `line` and the updated `/- ... -/` nesting depth."""
    out = []
    pos = 0
    for m in _COMMENT_TOKEN.finditer(line):
        tok = m.group()
        if depth == 0:
            if tok == "--":
                out.append(line[pos:m.start()])
                return "".join(out), 0
            if tok == "/-":
                out.append(line[pos:m.start()])
                depth = 1
        elif tok == "/-":
            depth += 1
        elif tok == "-/":
            depth -= 1
            if depth == 0:
                pos = m.end()
    if depth == 0:
        out.append(line[pos:])
    return "".join(out), depth

def read_header_entries(path):
    """Returns `(module, is_public)` pairs imported by a Lean header, and whether code follows."""
    entries = []
    depth = 0
    with open(path, encoding="utf-8") as fp:
        for line in fp:
            code, depth = strip_line(line, depth)
            code = code.strip()
            if not code or code in ("module", "prelude"):
                continue
            m = _IMPORT.fullmatch(code)
            if m is None:
                return entries, True
            is_public = m.group(1) is not None
            for mod in m.group(2).split():
                entries.append((mod, is_public))
    return entries, False


def read_header(path):
    """Returns modules imported by a Lean file header, and whether code follows."""
    entries, has_body = read_header_entries(path)
    return [mod for mod, _ in entries], has_body

def _is_git_worktree(root):
    if not os.path.exists(os.path.join(root, ".git")):
        return False
    try:
        res = subprocess.run(
            ["git", "-C", root, "rev-parse", "--is-inside-work-tree"],
            capture_output=True, text=True, check=False,
        )
        return res.returncode == 0 and res.stdout.strip() == "true"
    except OSError:
        return False


def _generated_ckpt_lean_files(root):
    """Returns materialized gitignored `BaseLines{0..15}.lean`, `BaseCheck{0..15}.lean`,
    `Call<k>.lean`, and `Call<k>/*.lean` files under `BugInjection/Proofs/Binary/*/`."""
    found = []
    bin_root = os.path.join(root, "BugInjection", "Proofs", "Binary")
    parent_rels = set(GENERATED_CKPT_CALL_PARENTS)
    if os.path.isdir(bin_root):
        for name in os.listdir(bin_root):
            if os.path.isdir(os.path.join(bin_root, name)):
                parent_rels.add(f"BugInjection/Proofs/Binary/{name}")
    for rel_parent in sorted(parent_rels):
        parent_dir = os.path.join(root, rel_parent)
        if not os.path.isdir(parent_dir):
            continue
        for entry in sorted(os.listdir(parent_dir)):
            full = os.path.join(parent_dir, entry)
            if (
                GENERATED_CKPT_CALL_FILE_RE.match(entry)
                or GENERATED_CKPT_BASE_LINES_FILE_RE.match(entry)
                or GENERATED_CKPT_BASE_CHECK_FILE_RE.match(entry)
            ) and os.path.isfile(full):
                found.append(f"{rel_parent}/{entry}")
                continue
            if not GENERATED_CKPT_CALL_DIR_RE.match(entry) or not os.path.isdir(full):
                continue
            for fn in sorted(os.listdir(full)):
                if fn.endswith(".lean"):
                    found.append(f"{rel_parent}/{entry}/{fn}")
    return found


def lean_files(root):
    """Returns `.lean` files in scope for import checks, relative to `root`."""
    if _is_git_worktree(root):
        out = subprocess.run(
            ["git", "-C", root, "ls-files", "--cached", "--others", "--exclude-standard", "--",
             "*.lean"], capture_output=True, text=True, check=True).stdout
        raw_files = out.splitlines() + _generated_ckpt_lean_files(root)
    else:
        raw_files = []
        for dirpath, dirs, filenames in os.walk(root):
            dirs[:] = sorted(d for d in dirs if d not in IGNORE_DIRS)
            for fn in filenames:
                if fn.endswith(".lean"):
                    raw_files.append(
                        os.path.relpath(os.path.join(dirpath, fn), root).replace(os.sep, "/")
                    )
    return sorted({f for f in raw_files
                   if f.endswith(".lean") and not f.startswith(EXCLUDE) and f != "lakefile.lean"
                   and os.path.isfile(os.path.join(root, f))})

def top(module):
    return module.split(".", 1)[0]

def under(module, prefixes):
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def has_component(module, names):
    return any(part in names for part in module.split("."))


def _bfs_closure(roots, path_of, imports_of):
    parent = {}
    missing = []
    queue = collections.deque()
    for r in roots:
        if r in path_of:
            parent[r] = None
            queue.append(r)
        else:
            missing.append(r)
    while queue:
        m = queue.popleft()
        for imp in imports_of[m]:
            if imp in path_of and imp not in parent:
                parent[imp] = m
                queue.append(imp)
    return parent, missing


def _format_chain(m, parent):
    chain = [m]
    while parent[chain[-1]] is not None:
        chain.append(parent[chain[-1]])
    return " <- ".join(chain)


def _register_bug_call_plan(
    label, bug_key, bug_dir, call_map, planned_by_call, owner_of_planned_mod, errors
):
    for call_str, chunks in sorted(call_map.items()):
        if not (isinstance(call_str, str) and call_str.isdigit() and isinstance(chunks, list)):
            errors.append(f"{label}: invalid call entry {bug_key}.{call_str!r}")
            continue
        call_tag = "K0" if call_str == "100" else ("K1" if call_str == "101" else call_str)
        call_dir_rel = f"BugInjection/Proofs/Binary/{bug_dir}/Call{call_tag}"
        call_mod = f"BugInjection.Proofs.Binary.{bug_dir}.Call{call_tag}"
        expected = set()
        valid_call = True
        for ch in chunks:
            if not isinstance(ch, dict) or not isinstance(ch.get("name"), str) or not ch["name"]:
                errors.append(f"{label}: invalid chunk entry in {bug_key}.{call_str}")
                valid_call = False
                break
            expected.add(f"{call_mod}.C{ch['name']}")
            dst = ch.get("dst")
            if dst is not None:
                if not isinstance(dst, str) or not dst:
                    errors.append(f"{label}: invalid dst in {bug_key}.{call_str}")
                    valid_call = False
                    break
                expected.add(f"{call_mod}.Ckpt{dst}")
        if valid_call:
            frozen = frozenset(expected)
            planned_by_call[call_mod] = (call_dir_rel, frozen)
            for m in frozen:
                owner_of_planned_mod[m] = call_mod


def _load_planned_ckpt_modules(root):
    """Loads planned `{Call<k>.C<name>, Call<k>.Ckpt<dst>}` modules from `ckpt_chunk_plan.json`
    and any per-bug `BugInjection/Proofs/Binary/<BugDir>/ckpt_chunk_plan.json`.

    Returns `(planned_by_call, owner_of_planned_mod, plan_errors)` where:
      - `planned_by_call[call_mod] = (call_dir_rel, frozenset(expected_mods))`
      - `owner_of_planned_mod[imp_mod] = call_mod`
      - `plan_errors` is non-empty if a `ckpt_chunk_plan.json` file exists and is malformed.
    """
    planned_by_call = {}
    owner_of_planned_mod = {}
    errors = []

    plan_path = os.path.join(root, GENERATED_CKPT_PLAN_REL)
    if os.path.isfile(plan_path):
        try:
            with open(plan_path, encoding="utf-8") as fp:
                raw = json.load(fp)
        except (OSError, ValueError) as exc:
            return {}, {}, [f"{GENERATED_CKPT_PLAN_REL}: invalid JSON: {exc}"]
        if not isinstance(raw, dict):
            return {}, {}, [f"{GENERATED_CKPT_PLAN_REL}: root must be a JSON object"]
        for bug_key, call_map in sorted(raw.items()):
            bug_dir = GENERATED_CKPT_BUG_DIRS.get(bug_key)
            if bug_dir is None or not isinstance(call_map, dict):
                errors.append(f"{GENERATED_CKPT_PLAN_REL}: invalid bug entry {bug_key!r}")
                continue
            _register_bug_call_plan(
                GENERATED_CKPT_PLAN_REL,
                bug_key,
                bug_dir,
                call_map,
                planned_by_call,
                owner_of_planned_mod,
                errors,
            )

    for bug_key, bug_dir in sorted(GENERATED_CKPT_BUG_DIRS.items()):
        rel_per_bug = f"BugInjection/Proofs/Binary/{bug_dir}/ckpt_chunk_plan.json"
        per_bug_path = os.path.join(root, rel_per_bug)
        if not os.path.isfile(per_bug_path):
            continue
        try:
            with open(per_bug_path, encoding="utf-8") as fp:
                pb_raw = json.load(fp)
        except (OSError, ValueError) as exc:
            errors.append(f"{rel_per_bug}: invalid JSON: {exc}")
            continue
        if not isinstance(pb_raw, dict):
            errors.append(f"{rel_per_bug}: root must be a JSON object")
            continue
        if bug_key in pb_raw and isinstance(pb_raw[bug_key], dict):
            pb_calls = pb_raw[bug_key]
        else:
            pb_calls = pb_raw
        _register_bug_call_plan(
            rel_per_bug,
            bug_key,
            bug_dir,
            pb_calls,
            planned_by_call,
            owner_of_planned_mod,
            errors,
        )

    if errors:
        return {}, {}, errors
    return planned_by_call, owner_of_planned_mod, []


def _load_declared_ckpt_calls(root):
    """Loads declared per-bug `Call<k>` modules from `BugInjection/Proofs/Binary/*/calls_spec.json`.

    Returns `(declared_calls, spec_errors)` where:
      - `declared_calls[call_mod] = (nodes_placed_mod, call_file_rel, call_dir_rel)`
      - `spec_errors` is non-empty if any `calls_spec.json` is malformed.
    """
    declared_calls = {}
    errors = []
    bin_root = os.path.join(root, "BugInjection", "Proofs", "Binary")
    if not os.path.isdir(bin_root):
        return {}, []
    for bug_dir in sorted(os.listdir(bin_root)):
        rel_spec = f"BugInjection/Proofs/Binary/{bug_dir}/calls_spec.json"
        spec_path = os.path.join(root, rel_spec)
        if not os.path.isfile(spec_path):
            continue
        try:
            with open(spec_path, encoding="utf-8") as fp:
                raw = json.load(fp)
        except (OSError, ValueError) as exc:
            errors.append(f"{rel_spec}: invalid JSON: {exc}")
            continue
        if not isinstance(raw, dict):
            errors.append(f"{rel_spec}: root must be a JSON object")
            continue
        calls = raw.get("calls")
        if not isinstance(calls, list) or not calls:
            errors.append(f"{rel_spec}: missing non-empty 'calls' array")
            continue
        seen_k = set()
        nodes_placed_mod = f"BugInjection.Proofs.Binary.{bug_dir}.NodesPlaced"
        for idx, item in enumerate(calls):
            if (
                not isinstance(item, dict)
                or isinstance(item.get("call"), bool)
                or not isinstance(item.get("call"), int)
                or item["call"] < 0
            ):
                errors.append(f"{rel_spec}: calls[{idx}] missing non-negative integer 'call'")
                continue
            k = item["call"]
            if k in seen_k:
                errors.append(f"{rel_spec}: duplicate call index {k}")
                continue
            seen_k.add(k)
            call_tag = "K0" if k == 100 else ("K1" if k == 101 else str(k))
            call_mod = f"BugInjection.Proofs.Binary.{bug_dir}.Call{call_tag}"
            call_file_rel = f"BugInjection/Proofs/Binary/{bug_dir}/Call{call_tag}.lean"
            call_dir_rel = f"BugInjection/Proofs/Binary/{bug_dir}/Call{call_tag}"
            declared_calls[call_mod] = (nodes_placed_mod, call_file_rel, call_dir_rel)
    if errors:
        return {}, errors
    return declared_calls, []


def _load_declared_ckpt_base_dirs(root):
    """Returns `<BugDir>` names under `BugInjection/Proofs/Binary/` that declare on-demand
    `gen-ckpt` artifacts via `calls_spec.json` or `bug_config.json`."""
    bug_dirs = set()
    bin_root = os.path.join(root, "BugInjection", "Proofs", "Binary")
    if not os.path.isdir(bin_root):
        return bug_dirs
    for bug_dir in sorted(os.listdir(bin_root)):
        dir_path = os.path.join(bin_root, bug_dir)
        if not os.path.isdir(dir_path):
            continue
        if (
            os.path.isfile(os.path.join(dir_path, "calls_spec.json"))
            or os.path.isfile(os.path.join(dir_path, "bug_config.json"))
        ):
            bug_dirs.add(bug_dir)
    return bug_dirs


def main(argv=None):
    default_root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                 "..", ".."))
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=default_root, help="repository root (default: %(default)s)")
    args = ap.parse_args(argv)

    path_of = {}  # module -> file
    imports_of = {}  # module -> imported modules
    public_imports_of = {}  # module -> publicly imported modules
    for f in lean_files(args.root):
        mod = f[:-len(".lean")].replace("/", ".")
        entries, _ = read_header_entries(os.path.join(args.root, f))
        path_of[mod] = f
        imports_of[mod] = [imp for imp, _ in entries]
        public_imports_of[mod] = [imp for imp, is_pub in entries if is_pub]
    local_tops = {top(m) for m in path_of}

    def kind(imp):
        t = top(imp)
        if t == GENERATED or t not in local_tops:
            return "external"
        if t in (SYMBOLIC, BUG_INJECTION, BINARY, DYLEAN_LEMMAS):
            return t
        return "computational"

    planned_by_call, owner_of_planned_mod, plan_errors = _load_planned_ckpt_modules(args.root)
    declared_calls, spec_errors = _load_declared_ckpt_calls(args.root)
    declared_base_dirs = _load_declared_ckpt_base_dirs(args.root)
    base_lines_present_cache = {}
    base_checks_present_cache = {}

    def _any_base_shards_present(bug_dir, prefix, cache):
        if bug_dir not in cache:
            bug_abs = os.path.join(args.root, "BugInjection", "Proofs", "Binary", bug_dir)
            cache[bug_dir] = any(
                os.path.lexists(os.path.join(bug_abs, f"{prefix}{i}.lean"))
                for i in range(16)
            )
        return cache[bug_dir]

    violations = collections.defaultdict(list)
    for err in plan_errors + spec_errors:
        violations[1].append(err)
    def is_comp_bug_injection_framework(rel):
        return rel.startswith("BugInjection/Framework/Computational")

    def is_comp_bug_injection_disproof(rel):
        return rel.startswith("BugInjection/") and rel.endswith("/DisproofComputational.lean")

    def is_sym_bug_injection_disproof(rel):
        return rel.startswith("BugInjection/") and rel.endswith("/DisproofSymbolic.lean")

    def is_comp_bug_injection_proof(rel):
        return rel.startswith("BugInjection/Proofs/Computational/")

    def is_comp_bug_injection(rel):
        return (
            is_comp_bug_injection_framework(rel)
            or is_comp_bug_injection_disproof(rel)
            or is_comp_bug_injection_proof(rel)
        )

    def is_shared_binary_carrier(rel):
        return (
            rel.startswith("BugInjection/Proofs/Binary/")
            or rel == "BugInjection/Framework/DirectElfCompat.lean"
            or rel.startswith("BugInjection/Proofs/Spec/CliExec/")
        )

    symbolic_reach_cache = {}

    def reaches_symbolic_chain(start_mod):
        """Returns a shortest import chain `[start_mod, ..., sym_mod]` reaching any
        `SYMBOLIC` module, or `None` if `start_mod`'s transitive import closure is
        free of `SYMBOLIC`."""
        if start_mod in symbolic_reach_cache:
            return symbolic_reach_cache[start_mod]
        q = collections.deque([(start_mod, [start_mod])])
        seen = {start_mod}
        found = None
        while q:
            cur, chain = q.popleft()
            if kind(cur) == SYMBOLIC:
                found = chain
                break
            for nxt in imports_of.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt, chain + [nxt]))
        symbolic_reach_cache[start_mod] = found
        return found

    for mod in sorted(imports_of):
        f, t = path_of[mod], top(mod)
        for imp in imports_of[mod]:
            k = kind(imp)
            if t == BUG_INJECTION and is_comp_bug_injection_framework(f):
                if k == SYMBOLIC or (
                    k == BUG_INJECTION and imp in path_of and not is_comp_bug_injection(path_of[imp])
                ):
                    violations[1].append(f"{f}: imports {k} module {imp}")
                elif k != "external" and imp not in path_of:
                    violations[1].append(f"{f}: imports {imp}, which has no source file")
            elif t == BUG_INJECTION and is_comp_bug_injection_disproof(f):
                if k == SYMBOLIC or (
                    k == BUG_INJECTION
                    and imp in path_of
                    and not (
                        is_comp_bug_injection_framework(path_of[imp])
                        or is_comp_bug_injection_proof(path_of[imp])
                    )
                ):
                    violations[1].append(f"{f}: imports {k} module {imp}")
                elif k == BINARY and not under(imp, ("LibsignalBinary.Specifications",)):
                    violations[1].append(
                        f"{f}: imports non-specification {BINARY} module {imp}"
                    )
                elif k == "external" and imp != "GeneratedLean.BugInjectionMutant":
                    violations[1].append(
                        f"{f}: imports forbidden external/proof module {imp}"
                    )
                elif imp in path_of and reaches_symbolic_chain(imp) is not None:
                    chain = reaches_symbolic_chain(imp)
                    violations[1].append(
                        f"{f}: transitively imports {SYMBOLIC} module {chain[-1]} "
                        f"via {' -> '.join(chain)}"
                    )
                elif k != "external" and imp not in path_of:
                    violations[1].append(f"{f}: imports {imp}, which has no source file")
            elif t == BUG_INJECTION and is_comp_bug_injection_proof(f):
                if k == SYMBOLIC or (
                    k == BUG_INJECTION
                    and imp in path_of
                    and not (
                        is_comp_bug_injection(path_of[imp])
                        or is_shared_binary_carrier(path_of[imp])
                    )
                ):
                    violations[1].append(f"{f}: imports {k} module {imp}")
                elif imp in path_of and reaches_symbolic_chain(imp) is not None:
                    chain = reaches_symbolic_chain(imp)
                    violations[1].append(
                        f"{f}: transitively imports {SYMBOLIC} module {chain[-1]} "
                        f"via {' -> '.join(chain)}"
                    )
                elif k != "external" and imp not in path_of:
                    decl_info = declared_calls.get(imp)
                    if decl_info is not None:
                        _, call_file_rel, call_dir_rel = decl_info
                        call_file_abs = os.path.join(args.root, call_file_rel)
                        call_dir_abs = os.path.join(args.root, call_dir_rel)
                        if (
                            not os.path.lexists(call_file_abs)
                            and not os.path.lexists(call_dir_abs)
                        ):
                            continue
                    violations[1].append(f"{f}: imports {imp}, which has no source file")
            elif t == BUG_INJECTION and is_sym_bug_injection_disproof(f):
                if k == "computational":
                    violations[1].append(f"{f}: imports {k} module {imp}")
                elif k == SYMBOLIC and not under(imp, ("Symbolic.Specifications",)):
                    violations[1].append(
                        f"{f}: imports non-specification {SYMBOLIC} module {imp}"
                    )
                elif k == BINARY and not under(imp, ("LibsignalBinary.Specifications",)):
                    violations[1].append(
                        f"{f}: imports non-specification {BINARY} module {imp}"
                    )
                elif k == BUG_INJECTION and imp in path_of:
                    imp_rel = path_of[imp]
                    ok_bi = (
                        (imp_rel.startswith("BugInjection/") and imp_rel.endswith("/Witness.lean"))
                        or imp_rel.startswith("BugInjection/Proofs/Binary/")
                        or (
                            imp_rel.startswith("BugInjection/Framework/")
                            and not is_comp_bug_injection_framework(imp_rel)
                        )
                    )
                    if not ok_bi:
                        violations[1].append(f"{f}: imports {k} module {imp}")
                elif k == "external" and imp != "GeneratedLean.BugInjectionMutant":
                    violations[1].append(
                        f"{f}: imports forbidden external/proof module {imp}"
                    )
                elif k != "external" and imp not in path_of:
                    violations[1].append(f"{f}: imports {imp}, which has no source file")
            elif t in (SYMBOLIC, BUG_INJECTION):
                if k == "computational" or (
                    k == BUG_INJECTION and imp in path_of and is_comp_bug_injection(path_of[imp])
                ):
                    violations[1].append(f"{f}: imports {k} module {imp}")
                elif t == SYMBOLIC and k == BINARY and not under(
                    imp, ("LibsignalBinary.Specifications", "LibsignalBinary.UntrustedSpecs")
                ):
                    violations[1].append(
                        f"{f}: imports forbidden {BINARY} module {imp} "
                        "(Symbolic.* may import only LibsignalBinary.Specifications.* or "
                        "LibsignalBinary.UntrustedSpecs.*)"
                    )
                elif k != "external" and imp not in path_of:
                    decl_info = declared_calls.get(imp)
                    if decl_info is not None:
                        nodes_placed_mod, call_file_rel, call_dir_rel = decl_info
                        call_file_abs = os.path.join(args.root, call_file_rel)
                        call_dir_abs = os.path.join(args.root, call_dir_rel)
                        if (
                            mod == nodes_placed_mod
                            and not os.path.lexists(call_file_abs)
                            and not os.path.lexists(call_dir_abs)
                        ):
                            continue
                    owner_call_mod = owner_of_planned_mod.get(imp)
                    if owner_call_mod is not None:
                        call_dir_rel, expected_mods = planned_by_call[owner_call_mod]
                        call_dir_abs = os.path.join(args.root, call_dir_rel)
                        imp_abs = os.path.join(args.root, imp.replace(".", "/") + ".lean")
                        if (
                            (mod == owner_call_mod or mod in expected_mods)
                            and not os.path.lexists(call_dir_abs)
                            and not os.path.lexists(imp_abs)
                        ):
                            continue
                    m_shard = GENERATED_CKPT_SHARD_MOD_RE.match(imp)
                    if m_shard is not None:
                        shard_bug_dir, shard_call_name = m_shard.group(1), m_shard.group(2)
                        parent_call_mod = f"BugInjection.Proofs.Binary.{shard_bug_dir}.{shard_call_name}"
                        shard_decl = declared_calls.get(parent_call_mod)
                        if shard_decl is not None and parent_call_mod not in planned_by_call:
                            _, _, shard_call_dir_rel = shard_decl
                            shard_call_dir_abs = os.path.join(args.root, shard_call_dir_rel)
                            imp_abs = os.path.join(args.root, imp.replace(".", "/") + ".lean")
                            if (
                                (mod == parent_call_mod or mod.startswith(parent_call_mod + "."))
                                and not os.path.lexists(shard_call_dir_abs)
                                and not os.path.lexists(imp_abs)
                            ):
                                continue
                    m_base_lines = GENERATED_CKPT_BASE_LINES_MOD_RE.match(imp)
                    if m_base_lines is not None:
                        base_bug_dir, base_idx = m_base_lines.group(1), m_base_lines.group(2)
                        imp_abs = os.path.join(args.root, imp.replace(".", "/") + ".lean")
                        if (
                            base_bug_dir in declared_base_dirs
                            and mod in (
                                f"BugInjection.Proofs.Binary.{base_bug_dir}.BaseFull",
                                f"BugInjection.Proofs.Binary.{base_bug_dir}.BaseCheck{base_idx}",
                            )
                            and not _any_base_shards_present(
                                base_bug_dir, "BaseLines", base_lines_present_cache
                            )
                            and not os.path.lexists(imp_abs)
                        ):
                            continue
                    m_base_check = GENERATED_CKPT_BASE_CHECK_MOD_RE.match(imp)
                    if m_base_check is not None:
                        base_bug_dir = m_base_check.group(1)
                        imp_abs = os.path.join(args.root, imp.replace(".", "/") + ".lean")
                        if (
                            base_bug_dir in declared_base_dirs
                            and mod == f"BugInjection.Proofs.Binary.{base_bug_dir}.Base"
                            and not _any_base_shards_present(
                                base_bug_dir, "BaseCheck", base_checks_present_cache
                            )
                            and not os.path.lexists(imp_abs)
                        ):
                            continue
                    violations[1].append(f"{f}: imports {imp}, which has no source file")
            elif t == BINARY:
                if k in ("computational", SYMBOLIC, BUG_INJECTION):
                    violations[2].append(f"{f}: imports {k} module {imp}")
                elif k != "external" and imp not in path_of:
                    violations[2].append(f"{f}: imports {imp}, which has no source file")
            elif k in (SYMBOLIC, BUG_INJECTION) and not f.startswith(COMPARATOR_DIRS):
                violations[3].append(f"{f}: imports {imp}")
        if under(mod, ("LibsignalBinary.UntrustedSpecs",)):
            for imp in public_imports_of[mod]:
                if (
                    under(imp, ("LibsignalBinary.Proofs", "LibsignalBinary.SpecAudit", "Arm64.Legacy"))
                    or top(imp) in (GENERATED, "ProofLib", "VerifiedLibraries")
                    or has_component(imp, ("Proofs", "Tests"))
                ):
                    violations[2].append(
                        f"{f}: public imports {imp} "
                        "(LibsignalBinary.UntrustedSpecs.* may not publicly import proofs or "
                        "machine-code modules)"
                    )
            if f.endswith("Defs.lean"):
                for imp in imports_of[mod]:
                    if (
                        under(imp, ("LibsignalBinary.Proofs", "LibsignalBinary.SpecAudit", "Arm64.Legacy"))
                        or top(imp) in (GENERATED, "ProofLib", "VerifiedLibraries")
                        or has_component(imp, ("Proofs", "Tests"))
                    ):
                        violations[2].append(
                            f"{f}: imports {imp} "
                            "(LibsignalBinary.UntrustedSpecs/*Defs.lean must stay proof-free and "
                            "machine-code-free)"
                        )

    # Rule 4: local import closure of `STATEMENT_ROOTS`.
    parent, missing_roots = _bfs_closure(STATEMENT_ROOTS, path_of, imports_of)
    for r in missing_roots:
        violations[4].append(f"statement root {r} has no source file")
    for m in sorted(parent):
        if under(m, CRYPTO_GAMES):
            violations[4].append(f"{m} is in the closure: {_format_chain(m, parent)}")

    # Rule 5: local import closure of `HEADLINE_ROOTS`.
    headline_parent, missing_headlines = _bfs_closure(HEADLINE_ROOTS, path_of, imports_of)
    for r in missing_headlines:
        violations[5].append(f"headline root {r} has no source file")
    for m in sorted(headline_parent):
        if under(m, HEADLINE_FORBIDDEN) or has_component(m, ("Proofs", "Tests")):
            violations[5].append(f"{m} is in the closure: {_format_chain(m, headline_parent)}")

    # Rule 6: `Symbolic/Theorems/*.lean` and `DisproofComputational.lean` `public import`s,
    # plus comparator challenge imports.
    theorem_mods = [m for m in sorted(public_imports_of) if under(m, ("Symbolic.Theorems",))]
    for mod in theorem_mods:
        f = path_of[mod]
        for imp in public_imports_of[mod]:
            if under(imp, THEOREM_PUBLIC_FORBIDDEN) or has_component(imp, ("Proofs",)):
                violations[6].append(f"{f}: public imports {imp}")
    disproof_comp_mods = [
        m for m in sorted(public_imports_of) if is_comp_bug_injection_disproof(path_of[m])
    ]
    for mod in disproof_comp_mods:
        f = path_of[mod]
        for imp in public_imports_of[mod]:
            if has_component(imp, ("Proofs", "Tests")) or top(imp) == "ProofLib":
                violations[6].append(f"{f}: public imports {imp}")
    challenge_mods = [
        m
        for m in sorted(imports_of)
        if under(
            m,
            (
                "comparator.ComparatorChallenge.Symbolic",
                "ComparatorChallenge.Symbolic",
            ),
        )
    ]
    for mod in challenge_mods:
        f = path_of[mod]
        for imp in imports_of[mod]:
            if (
                under(imp, THEOREM_PUBLIC_FORBIDDEN)
                or under(imp, ("Symbolic.Theorems", "Computational"))
                or has_component(imp, ("Proofs", "Tests"))
            ):
                violations[6].append(f"{f}: imports {imp}")

    for rule in sorted(violations):
        for v in violations[rule]:
            print(f"RULE{rule} {v}")
    n = collections.Counter(top(m) for m in path_of)
    other = len(path_of) - n[SYMBOLIC] - n[BINARY]
    print(f"check_symbolic_deps: {n[SYMBOLIC]} Symbolic, {n[BINARY]} LibsignalBinary and {other} "
          "other modules")
    print(f"  rule 1 (Symbolic imports): {len(violations[1])} violations")
    print(f"  rule 2 (LibsignalBinary imports): {len(violations[2])} violations")
    print(f"  rule 3 (Symbolic imported from outside Symbolic/): {len(violations[3])} violations")
    print(f"  rule 4 (closure of the {len(STATEMENT_ROOTS)} statement roots, {len(parent)} local "
          f"modules): {len(violations[4])} violations")
    print(f"  rule 5 (closure of the {len(HEADLINE_ROOTS)} headline roots, {len(headline_parent)} "
          f"local modules): {len(violations[5])} violations")
    print(f"  rule 6 (public imports of the {len(theorem_mods)} Symbolic/Theorems/ modules): "
          f"{len(violations[6])} violations")
    return 1 if any(violations.values()) else 0

if __name__ == "__main__":
    sys.exit(main())
