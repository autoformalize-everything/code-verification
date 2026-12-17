/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleEnv

import ProofLib.Pure.Bytes

/-!
# Pure Models & Spatial Lemmas for Musl `__get_locale` / `setlocale` (`LocaleGetPure`)

Pure string-selection, name-normalization, `loc_head` cache predicates, and `envStringsPtsTo`
focusing/unfocusing lemmas shared by `LocaleGet.lean` and `LocaleSet.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ABI AtomSep.ObjLink

public section

/-- POSIX category environment variable name table matching musl's `envvars[6][12]`. -/
@[expose] def localeEnvVarName : Nat → List (BitVec 8)
  | 0 => [0x4c#8, 0x43#8, 0x5f#8, 0x43#8, 0x54#8, 0x59#8, 0x50#8, 0x45#8]
  | 1 => [0x4c#8, 0x43#8, 0x5f#8, 0x4e#8, 0x55#8, 0x4d#8, 0x45#8, 0x52#8, 0x49#8, 0x43#8]
  | 2 => [0x4c#8, 0x43#8, 0x5f#8, 0x54#8, 0x49#8, 0x4d#8, 0x45#8]
  | 3 => [0x4c#8, 0x43#8, 0x5f#8, 0x43#8, 0x4f#8, 0x4c#8, 0x4c#8, 0x41#8, 0x54#8, 0x45#8]
  | 4 => [0x4c#8, 0x43#8, 0x5f#8, 0x4d#8, 0x4f#8, 0x4e#8, 0x45#8, 0x54#8, 0x41#8, 0x52#8, 0x59#8]
  | _ => [0x4c#8, 0x43#8, 0x5f#8, 0x4d#8, 0x45#8, 0x53#8, 0x53#8, 0x41#8, 0x47#8, 0x45#8, 0x53#8]

@[expose] def strBytesLCAll : List (BitVec 8) :=
  [0x4c#8, 0x43#8, 0x5f#8, 0x41#8, 0x4c#8, 0x4c#8]

@[expose] def strBytesLang : List (BitVec 8) :=
  [0x4c#8, 0x41#8, 0x4e#8, 0x47#8]

@[expose] def strBytesMuslLocpath : List (BitVec 8) :=
  [0x4d#8, 0x55#8, 0x53#8, 0x4c#8, 0x5f#8, 0x4c#8, 0x4f#8, 0x43#8, 0x50#8, 0x41#8, 0x54#8, 0x48#8]

@[expose] def strBytesCDotUtf8 : List (BitVec 8) :=
  [0x43#8, 0x2e#8, 0x55#8, 0x54#8, 0x46#8, 0x2d#8, 0x38#8]

@[expose] def strBytesPosix : List (BitVec 8) :=
  [0x50#8, 0x4f#8, 0x53#8, 0x49#8, 0x58#8]

@[expose] def strBytesC : List (BitVec 8) := [0x43#8]

/-- Pure `getenv` lookup returning `(valPtr, valBytes)` when an entry matches `name=val`. -/
@[expose] def envLookupVal (name : List (BitVec 8)) :
    List (BitVec 64 × List (BitVec 8)) → Option (BitVec 64 × List (BitVec 8))
  | [] => none
  | (p, s) :: rest =>
    if bytesNCmp name.length name s = 0#32 ∧ (s ++ [0#8]).getD name.length 0#8 = 0x3d#8 then
      some (p + BitVec.ofNat 64 (name.length + 1), s.drop (name.length + 1))
    else
      envLookupVal name rest

/-- Effective locale string selected by `__get_locale(cat, val)` before name validation. -/
@[expose] def localeSelectRaw (cat : Nat) (val : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) : List (BitVec 8) :=
  if val ≠ [] then val
  else if envp = 0#64 then strBytesCDotUtf8
  else
    let pick := fun (opt : Option (BitVec 64 × List (BitVec 8))) (k : List (BitVec 8)) =>
      match opt with
      | some (_, v) => if v ≠ [] then v else k
      | none => k
    pick (envLookupVal strBytesLCAll entries)
      (pick (envLookupVal (localeEnvVarName cat) entries)
        (pick (envLookupVal strBytesLang entries) strBytesCDotUtf8))

/-- Loop body for musl's 23-byte name scanner (`+0028..+0044`). -/
@[expose] def localeScanFrom (s : List (BitVec 8)) (i : Nat) : Nat :=
  if h : i < 23 then
    let b := (s ++ [0#8]).getD i 0#8
    if b == 0x2f#8 || b == 0#8 then i
    else localeScanFrom s (i + 1)
  else i
termination_by 23 - i

/-- Length of the valid prefix scanned before `'/'`, NUL, or index `23`. -/
@[expose] def localeScanLen (s : List (BitVec 8)) : Nat :=
  localeScanFrom s 0

/-- Name normalization performed by `__get_locale`: rejects leading `'.'`, `'/'`, or `len ≥ 23`
    by falling back to `"C.UTF-8"`. -/
@[expose] def localeNormalizeName (s : List (BitVec 8)) : List (BitVec 8) :=
  if s.getD 0 0#8 == 0x2e#8 || ((s ++ [0#8]).getD (localeScanLen s) 0#8 != 0#8) then
    strBytesCDotUtf8
  else
    s

/-- Spatial ownership of a single 48-byte `struct __locale_map` node with 16-byte header,
    NUL-terminated `name` (`name.length ≤ 23`), and `next` pointer. -/
@[expose] def localeMapNodePtsTo (p : BitVec 64) (dq : Dfrac)
    (name : List (BitVec 8)) (next : BitVec 64) : SepProp :=
  sepExists fun hdr : List (BitVec 8) => sepExists fun pad : List (BitVec 8) =>
    ⌜p ≠ 0#64 ∧ p ≠ 0xffffffffffffffff#64 ∧ 0#8 ∉ name ∧ name.length ≤ 23 ∧
      hdr.length = 16 ∧ name.length + 1 + pad.length = 24 ∧ p.toNat + 48 ≤ 2 ^ 64⌝ ∗
    ptsTo p dq hdr ∗
    ptsTo (p + 16#64) dq (name ++ [0#8] ++ pad) ∗
    ptsTo (p + 40#64) dq (leBytes64 next)

/-- Spatial ownership of the singly-linked `loc_head` cache list of `struct __locale_map` nodes. -/
@[expose] def localeCachePtsTo : BitVec 64 → List (BitVec 64 × List (BitVec 8)) → SepProp
  | head, [] => ⌜head = 0#64⌝
  | head, (p, name) :: rest =>
    sepExists fun next : BitVec 64 =>
      ⌜head = p⌝ ∗ localeMapNodePtsTo p .full name next ∗ localeCachePtsTo next rest

/-- Lookup a cached locale node by name in `nodes`. -/
@[expose] def localeCacheFind (name : List (BitVec 8)) :
    List (BitVec 64 × List (BitVec 8)) → Option (BitVec 64)
  | [] => none
  | (p, n) :: rest => if n == name then some p else localeCacheFind name rest

/-- Postcondition predicate describing the return value `res` and updated cache of `__get_locale`. -/
@[expose] def GetLocaleOutcome (pl : LinkPlacement) (cat : BitVec 32)
    (norm : List (BitVec 8)) (nodes newNodes : List (BitVec 64 × List (BitVec 8)))
    (res : BitVec 64) : Prop :=
  res ≠ 0xffffffffffffffff#64 ∧
  if norm = strBytesC ∨ norm = strBytesPosix then
    res = 0#64 ∧ newNodes = nodes
  else if norm = strBytesCDotUtf8 then
    res = (if cat = 0#32 then pl.symAddr "__c_dot_utf8" else 0#64) ∧ newNodes = nodes
  else
    match localeCacheFind norm nodes with
    | some p => res = p ∧ newNodes = nodes
    | none =>
      (res = (if cat = 0#32 then pl.symAddr "__c_dot_utf8" else 0#64) ∧ newNodes = nodes) ∨
      (res ≠ 0#64 ∧ newNodes = (res, norm) :: nodes)

/-- Parametric `AbiSpec` for `__libc_malloc(48)` used when `__get_locale` allocates a custom
    `struct __locale_map` node. -/
@[expose] def localeMalloc48Spec (malStk : Nat) (P : SepProp) (Q : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := malStk
  pre rb := ⌜rb.x0 = 48#64⌝ ∗ P
  post _ rb' :=
    Q rb'.x0 ∗
    if rb'.x0 = 0#64 then emp
    else sepExists fun raw : List (BitVec 8) =>
      ⌜rb'.x0 ≠ 0xffffffffffffffff#64 ∧ raw.length = 48 ∧ rb'.x0.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsTo rb'.x0 .full raw

/-- `envLookupVal` returns `none` iff `envLookup` returns `0`. -/
public theorem envLookupVal_eq_none_iff (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8))) :
    envLookupVal name entries = none → envLookup name entries = 0#64 := by
  induction entries with
  | nil => intro _; rfl
  | cons hd rest ih =>
    rcases hd with ⟨p, s⟩
    simp only [envLookupVal, envLookup]
    split
    · intro h; cases h
    · exact ih

/-- `envLookupVal` returning `some (vp, vb)` agrees with `envLookup`. -/
public theorem envLookupVal_some_addr (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8)))
    {vp : BitVec 64} {vb : List (BitVec 8)}
    (h : envLookupVal name entries = some (vp, vb)) :
    envLookup name entries = vp := by
  induction entries with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨p, s⟩
    simp only [envLookupVal, envLookup] at h ⊢
    split at h
    · rename_i hc
      split
      · injection h with hEq; exact congrArg Prod.fst hEq
      · contradiction
    · rename_i hc
      split
      · contradiction
      · exact ih h

/-- If `s` has `0#8 ∉ s`, `s[name.length] = '='`, and `name.length < s.length`, then splitting
    `s ++ [0#8]` at `name.length + 1` extracts `cstrPtsTo (p + name.length + 1) dq (s.drop (name.length + 1)) []`. -/
public theorem envStringsPtsTo_extract (dq : Dfrac) (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8)))
    {vp : BitVec 64} {vb : List (BitVec 8)}
    (h : envLookupVal name entries = some (vp, vb)) :
    ∃ R : SepProp,
      (envStringsPtsTo dq entries ⊢ ⌜vp ≠ 0#64⌝ ∗ cstrPtsTo vp dq vb [] ∗ R) ∧
      (cstrPtsTo vp dq vb [] ∗ R ⊢ envStringsPtsTo dq entries) := by
  induction entries with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨p, s⟩
    simp only [envLookupVal] at h
    split at h
    · rename_i hc
      injection h with hEq
      have hvp : vp = p + BitVec.ofNat 64 (name.length + 1) := (congrArg Prod.fst hEq).symm
      have hvb : vb = s.drop (name.length + 1) := (congrArg Prod.snd hEq).symm
      subst hvp; subst hvb
      have hlt : name.length < s.length := by
        rcases Nat.lt_or_ge name.length s.length with hlt | hge'
        · exact hlt
        · exfalso
          have hget : (s ++ [0#8]).getD name.length 0#8 = 0#8 := by
            rcases Nat.eq_or_lt_of_le hge' with heq | hlt2
            · simp [List.getD, heq]
            · have hlen : (s ++ [0#8]).length ≤ name.length := by simp; omega
              simp [List.getD, List.getElem?_eq_none hlen]
          rw [hget] at hc
          exact absurd hc.2 (by decide)
      refine ⟨⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
        ptsTo p dq (s.take (name.length + 1)) ∗ envStringsPtsTo dq rest, ?_, ?_⟩
      · simp only [envStringsPtsTo, cstrPtsTo]
        refine pure_sepConj_elim_left fun hp => ?_
        refine Entails.trans (by sep_frame <;> assumption : _ ⊢ ⌜0#8 ∉ s ∧ p.toNat + s.length + 1 + [].length ≤ 2 ^ 64⌝ ∗
            (ptsTo p dq (s ++ [0#8] ++ []) ∗ envStringsPtsTo dq rest)) ?_
        refine pure_sepConj_elim_left fun ⟨h0, hbound⟩ => ?_
        have hsum : p.toNat + (name.length + 1) < 2 ^ 64 := by omega
        have hvpNe : p + BitVec.ofNat 64 (name.length + 1) ≠ 0#64 := by
          intro hz
          have h1 : (p + BitVec.ofNat 64 (name.length + 1)).toNat = 0 := by rw [hz]; rfl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
          have hlt2 : name.length + 1 < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hsum] at h1
          omega
        have h0drop : 0#8 ∉ s.drop (name.length + 1) :=
          fun hmem => h0 (List.mem_of_mem_drop hmem)
        have hvpBound : (p + BitVec.ofNat 64 (name.length + 1)).toNat +
            (s.drop (name.length + 1)).length + 1 + 0 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hlt2 : name.length + 1 < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hsum, List.length_drop]
          omega
        have hsplit : s ++ [0#8] ++ [] =
            s.take (name.length + 1) ++ (s.drop (name.length + 1) ++ [0#8] ++ []) := by
          simp only [List.append_nil, ← List.append_assoc, List.take_append_drop]
        have hlenTake : (s.take (name.length + 1)).length = name.length + 1 := by
          simp [List.length_take]; omega
        rw [hsplit, ptsTo_append (addr := p) (dq := dq)
          (bs1 := s.take (name.length + 1)) (bs2 := s.drop (name.length + 1) ++ [0#8] ++ [])
          (by simp [List.length_take, List.length_drop]; omega), hlenTake]
        sep_frame
      · simp only [envStringsPtsTo, cstrPtsTo]
        refine Entails.trans (by sep_frame <;> assumption : _ ⊢ ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
            (⌜0#8 ∉ s.drop (name.length + 1) ∧
                (p + BitVec.ofNat 64 (name.length + 1)).toNat +
                  (s.drop (name.length + 1)).length + 1 + [].length ≤ 2 ^ 64⌝ ∗
              ptsTo (p + BitVec.ofNat 64 (name.length + 1)) dq (s.drop (name.length + 1) ++ [0#8] ++ []) ∗
              ptsTo p dq (s.take (name.length + 1)) ∗ envStringsPtsTo dq rest)) ?_
        refine pure_sepConj_elim_left fun ⟨hp, h0, hbound⟩ => ?_
        refine pure_sepConj_elim_left fun ⟨_, _⟩ => ?_
        have hlenTake : (s.take (name.length + 1)).length = name.length + 1 := by
          simp [List.length_take]; omega
        have hsplit : s ++ [0#8] ++ [] =
            s.take (name.length + 1) ++ (s.drop (name.length + 1) ++ [0#8] ++ []) := by
          simp only [List.append_nil, ← List.append_assoc, List.take_append_drop]
        rw [hsplit, ptsTo_append (addr := p) (dq := dq)
          (bs1 := s.take (name.length + 1)) (bs2 := s.drop (name.length + 1) ++ [0#8] ++ [])
          (by simp [List.length_take, List.length_drop]; omega), hlenTake]
        sep_frame
    · obtain ⟨R, hF, hU⟩ := ih h
      refine ⟨⌜p ≠ 0#64⌝ ∗ cstrPtsTo p dq s [] ∗ R, ?_, ?_⟩
      · simp only [envStringsPtsTo]
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hF)) (by sep_perm)
      · simp only [envStringsPtsTo]
        exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hU))

/-- `localeScanLen s ≤ 23` and `localeScanLen s ≤ s.length`. -/
public theorem localeScanFrom_le (s : List (BitVec 8)) (i : Nat) (hi : i ≤ 23) (his : i ≤ s.length)
    (h0 : 0#8 ∉ s) :
    localeScanFrom s i ≤ 23 ∧ localeScanFrom s i ≤ s.length := by
  rw [localeScanFrom]
  split
  · rename_i hlt
    dsimp only
    by_cases hstop : ((s ++ [0#8]).getD i 0#8 == 0x2f#8 || (s ++ [0#8]).getD i 0#8 == 0#8) = true
    · simp only [hstop, ↓reduceIte]; exact ⟨by omega, his⟩
    · simp only [hstop]
      have hi_lt : i < s.length := by
        rcases Nat.lt_or_ge i s.length with hlt' | hge
        · exact hlt'
        · exfalso
          have heq : i = s.length := by omega
          have hget : (s ++ [0#8]).getD i 0#8 = 0#8 := by
            simp [List.getD, heq]
          rw [hget] at hstop
          exact hstop (by decide)
      exact localeScanFrom_le s (i + 1) (by omega) (by omega) h0
  · exact ⟨hi, his⟩
termination_by 23 - i

/-- If `(s ++ [0#8]).getD (localeScanLen s) 0#8 = 0#8` and `0#8 ∉ s`, then
    `localeScanLen s = s.length` and `s.length ≤ 23`. -/
public theorem localeScanLen_eq_len_of_nul {s : List (BitVec 8)} (h0 : 0#8 ∉ s)
    (hnul : (s ++ [0#8]).getD (localeScanLen s) 0#8 = 0#8) :
    localeScanLen s = s.length ∧ s.length ≤ 23 := by
  unfold localeScanLen at *
  have ⟨hle23, hleS⟩ := localeScanFrom_le s 0 (by omega) (by omega) h0
  have hlenEq : localeScanFrom s 0 = s.length := by
    rcases Nat.eq_or_lt_of_le hleS with heq | hlt
    · exact heq
    · exfalso
      have hget : (s ++ [0#8]).getD (localeScanFrom s 0) 0#8 = s[localeScanFrom s 0] := by
        simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
          Option.getD_some]
      rw [hget] at hnul
      exact h0 (hnul ▸ List.getElem_mem hlt)
  exact ⟨hlenEq, by omega⟩

public theorem localeCachePtsTo_find_ne (s : List (BitVec 8))
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8))) {p : BitVec 64}
    (hfind : localeCacheFind s nodes = some p) :
    localeCachePtsTo head nodes ⊢
      ⌜p ≠ 0#64 ∧ p ≠ 0xffffffffffffffff#64⌝ ∗ localeCachePtsTo head nodes := by
  induction nodes generalizing head with
  | nil => simp [localeCacheFind] at hfind
  | cons hd rest ih =>
    rcases hd with ⟨q, n⟩
    dsimp only [localeCacheFind] at hfind
    dsimp only [localeCachePtsTo]
    refine sepExists_elim fun next => ?_
    refine pure_sepConj_elim_left fun hq => ?_
    subst hq
    by_cases hnq : (n == s) = true
    · simp only [hnq, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      dsimp only [localeMapNodePtsTo]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun hdr => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun pad => ?_
      refine Entails.trans (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hp0, hpNeg, hn0, hnLen, hhdr, hpad, hpbd⟩ => ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ next))
      have hNode : (ptsTo head .full hdr ∗ ptsTo (head + 16#64) .full (n ++ [0#8] ++ pad) ∗
          ptsTo (head + 40#64) .full (leBytes64 next)) ⊢
          sepExists fun hdr => sepExists fun pad =>
            ⌜head ≠ 0#64 ∧ head ≠ 0xffffffffffffffff#64 ∧ 0#8 ∉ n ∧ n.length ≤ 23 ∧
              hdr.length = 16 ∧ n.length + 1 + pad.length = 24 ∧ head.toNat + 48 ≤ 2 ^ 64⌝ ∗
            ptsTo head .full hdr ∗ ptsTo (head + 16#64) .full (n ++ [0#8] ++ pad) ∗
            ptsTo (head + 40#64) .full (leBytes64 next) := by
        refine Entails.trans ?_ (sepExists_intro _ hdr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        sep_frame
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo head .full hdr ∗ ptsTo (head + 16#64) .full (n ++ [0#8] ++ pad) ∗
            ptsTo (head + 40#64) .full (leBytes64 next)) ∗ localeCachePtsTo next rest) ?_
      refine Entails.trans (sepConj_mono hNode (Entails.refl _)) ?_
      sep_frame
    · simp only [hnq, Bool.false_eq_true, ↓reduceIte] at hfind
      have hih := ih next hfind
      refine Entails.trans (sepConj_mono (Entails.refl _) hih) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜p ≠ 0#64 ∧ p ≠ 0xffffffffffffffff#64⌝ ∗
            (localeMapNodePtsTo head .full n next ∗ localeCachePtsTo next rest)) ?_
      refine sepConj_mono (Entails.refl _) ?_
      refine Entails.trans ?_ (sepExists_intro _ next)
      sep_frame

public theorem readSlice_byte_eq_getD {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    [bs.getD i 0#8] = AtomSep.Pure.readSlice bs i 1 := by
  have hdrop := List.drop_eq_getElem_cons hi
  rw [AtomSep.Pure.readSlice, hdrop]
  simp only [List.take_succ_cons, List.take_zero, List.getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

public theorem ptsTo_read_byte_at {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {i : Nat}
    (hi : i < bs.length) :
    ptsTo p dq bs =
      (ptsTo (p + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗
        PtsToFocusedRest p dq bs i 1) :=
  ptsTo_focus_eq_simplified (base := p) (addr := p + BitVec.ofNat 64 i)
    (dq := dq) (fullBs := bs) (sliceBs := [bs.getD i 0#8]) (off := i) (len := 1)
    rfl (by omega) (readSlice_byte_eq_getD hi).symm

public theorem reaches_unfocus_ro_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs sliceBs : List (BitVec 8)} {off : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hslice : sliceBs = AtomSep.Pure.readSlice fullBs off 1)
    (hPerm : P ⊢ (ptsTo addr dq sliceBs ∗ PtsToFocusedRest base dq fullBs off 1) ∗ R)
    (hNext : Reaches onExit pc (ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hPerm (sepConj_mono (ptsTo_unfocus_ro haddr hslice) (Entails.refl _))) hNext

public theorem read_cstr_byte {s tail : List (BitVec 8)} {i : Nat} (hi : i ≤ s.length) :
    (s ++ [0#8] ++ tail).getD i 0#8 = (s ++ [0#8]).getD i 0#8 := by
  have hlen : i < (s ++ [0#8]).length := by simp; omega
  simp only [List.getD, List.getElem?_append_left hlen]

public theorem smaddl_envvars_off (base : BitVec 64) (cat : BitVec 32) (hcat : cat.toNat < 6) :
    base + BitVec.ofInt 64 (cat.toInt * (12#32).toInt) = base + BitVec.ofNat 64 (12 * cat.toNat) := by
  congr 1
  have h1 : cat.toInt = (cat.toNat : Int) := by rw [BitVec.toInt_eq_toNat_of_lt]; omega
  have h2 : (12#32 : BitVec 32).toInt = 12 := rfl
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

public theorem cstr_head_eq_zero_iff {s : List (BitVec 8)} (h0 : 0#8 ∉ s) :
    (s ++ [0#8]).getD 0 0#8 = 0#8 ↔ s = [] := by
  cases s with
  | nil => simp [List.getD]
  | cons b rest =>
    simp only [List.cons_append, List.getD, List.getElem?_cons_zero, Option.getD_some,
      List.cons_ne_nil, iff_false]
    intro hb; exact h0 (hb ▸ List.mem_cons_self)

public theorem cstr_head_append {s : List (BitVec 8)} (hne : s ≠ []) :
    (s ++ [0#8]).getD 0 0#8 = s.getD 0 0#8 := by
  cases s with
  | nil => exact absurd rfl hne
  | cons b rest => simp [List.getD]

public theorem cstr_eq_C_iff {s : List (BitVec 8)} (h0 : 0#8 ∉ s)
    (h1 : (s ++ [0#8]).getD 0 0#8 = 0x43#8) :
    (s ++ [0#8]).getD 1 0#8 = 0#8 ↔ s = strBytesC := by
  cases s with
  | nil => simp [List.getD] at h1
  | cons b rest =>
    simp only [List.cons_append, List.getD, List.getElem?_cons_zero, Option.getD_some] at h1
    subst h1
    cases rest with
    | nil => simp [strBytesC, List.getD]
    | cons b2 rest2 =>
      simp only [List.cons_append, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, strBytesC, List.cons.injEq, List.cons_ne_nil, and_false, iff_false]
      intro hb2; exact h0 (List.mem_cons_of_mem _ (hb2 ▸ List.mem_cons_self))

public theorem cstr_ne_C_of_head_ne {s : List (BitVec 8)}
    (h1 : (s ++ [0#8]).getD 0 0#8 ≠ 0x43#8) : s ≠ strBytesC := by
  intro heq; subst heq; exact h1 (by decide)

public theorem envvar_nonempty_no_eq (cat : Nat) (hcat : cat < 6) :
    ¬ (localeEnvVarName cat = [] ∨ 0x3d#8 ∈ localeEnvVarName cat) := by
  match cat with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => omega

public theorem localeScanFrom_step_done (s : List (BitVec 8)) (i : Nat) (hlt : i < 23)
    (h : ((s ++ [0#8]).getD i 0#8 == 0x2f#8 || (s ++ [0#8]).getD i 0#8 == 0#8) = true) :
    localeScanFrom s i = i := by
  rw [localeScanFrom]; simp only [hlt, ↓reduceDIte, h, ↓reduceIte]

public theorem localeScanFrom_step_next (s : List (BitVec 8)) (i : Nat) (hlt : i < 23)
    (h : ((s ++ [0#8]).getD i 0#8 == 0x2f#8 || (s ++ [0#8]).getD i 0#8 == 0#8) = false) :
    localeScanFrom s i = localeScanFrom s (i + 1) := by
  rw [localeScanFrom]; simp only [hlt, ↓reduceDIte, h, Bool.false_eq_true, ↓reduceIte]

public theorem localeScanFrom_at_23 (s : List (BitVec 8)) :
    localeScanFrom s 23 = 23 := by
  rw [localeScanFrom]; simp

public theorem ccmp_slash_or_nul_true (b : BitVec 8)
    (h : ConditionHolds .EQ
      (if (BitVec.zeroExtend 32 b != BitVec.truncate 32 0x2f#64) = true
       then subPState (BitVec.zeroExtend 32 b) (BitVec.truncate 32 0#64)
       else PState.ofBits4 4#4) = true) :
    (b == 0x2f#8 || b == 0#8) = true := by
  by_cases h1 : b = 0x2f#8
  · simp [h1]
  · by_cases h2 : b = 0#8
    · simp [h2]
    · exfalso
      have hne1 : (BitVec.zeroExtend 32 b != BitVec.truncate 32 0x2f#64) = true := by
        simp only [bne_iff_ne]; bv_omega
      rw [hne1] at h
      simp only [↓reduceIte, ConditionHolds, subPState, AddWithCarry] at h
      have hsub : BitVec.setWidth 32 (1#33 + (BitVec.setWidth 33 (~~~0#32) +
          BitVec.setWidth 33 (BitVec.zeroExtend 32 b))) ≠ 0#32 := by bv_omega
      have hEq : BitVec.setWidth 32 (1#33 + (BitVec.setWidth 33 (~~~0#32) +
          BitVec.setWidth 33 (BitVec.zeroExtend 32 b))) = 0#32 := by
        simpa [BitVec.zeroExtend, BitVec.truncate] using h
      exact hsub hEq

public theorem ccmp_slash_or_nul_false (b : BitVec 8)
    (h : ConditionHolds .EQ
      (if (BitVec.zeroExtend 32 b != BitVec.truncate 32 0x2f#64) = true
       then subPState (BitVec.zeroExtend 32 b) (BitVec.truncate 32 0#64)
       else PState.ofBits4 4#4) = false) :
    (b == 0x2f#8 || b == 0#8) = false := by
  by_cases h1 : b = 0x2f#8
  · subst h1; exact absurd h (by decide)
  · by_cases h2 : b = 0#8
    · subst h2; exact absurd h (by decide)
    · simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

public theorem pack_locale_node_and_cache
    (p : BitVec 64) (s : List (BitVec 8)) (hdr pad : List (BitVec 8))
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (hp0 : p ≠ 0#64) (hpNeg : p ≠ 0xffffffffffffffff#64) (h0 : 0#8 ∉ s) (hlen : s.length ≤ 23)
    (hhdr : hdr.length = 16) (hpad : s.length + 1 + pad.length = 24) (hbd : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full hdr ∗ ptsTo (p + 16#64) .full (s ++ [0#8] ++ pad) ∗
      ptsTo (p + 40#64) .full (leBytes64 head) ∗ localeCachePtsTo head nodes) ⊢
      localeCachePtsTo p ((p, s) :: nodes) := by
  dsimp only [localeCachePtsTo, localeMapNodePtsTo]
  have hNode : (ptsTo p .full hdr ∗ ptsTo (p + 16#64) .full (s ++ [0#8] ++ pad) ∗
      ptsTo (p + 40#64) .full (leBytes64 head)) ⊢
      sepExists fun hdr => sepExists fun pad =>
        ⌜p ≠ 0#64 ∧ p ≠ 0xffffffffffffffff#64 ∧ 0#8 ∉ s ∧ s.length ≤ 23 ∧
          hdr.length = 16 ∧ s.length + 1 + pad.length = 24 ∧ p.toNat + 48 ≤ 2 ^ 64⌝ ∗
        ptsTo p .full hdr ∗ ptsTo (p + 16#64) .full (s ++ [0#8] ++ pad) ∗
        ptsTo (p + 40#64) .full (leBytes64 head) := by
    refine Entails.trans ?_ (sepExists_intro _ hdr)
    refine Entails.trans ?_ (sepExists_intro _ pad)
    sep_frame
    exact ⟨hp0, hpNeg, h0, hlen, hhdr, hpad, by omega⟩
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo p .full hdr ∗ ptsTo (p + 16#64) .full (s ++ [0#8] ++ pad) ∗
        ptsTo (p + 40#64) .full (leBytes64 head)) ∗ localeCachePtsTo head nodes) ?_
  refine Entails.trans (sepConj_mono hNode (Entails.refl _)) ?_
  refine Entails.trans ?_ (sepExists_intro _ head)
  sep_frame

public theorem pack_get_locale_post
    (pl : LinkPlacement) (headAddr : BitVec 64) (cat : BitVec 32) (norm : List (BitVec 8))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8))) (res newHead : BitVec 64)
    (hOut : GetLocaleOutcome pl cat norm nodes newNodes res) (Ptail : SepProp) :
    (ptsTo headAddr .full (leBytes64 newHead) ∗
      localeCachePtsTo newHead newNodes ∗ Ptail) ⊢
      sepExists fun nh : BitVec 64 => sepExists fun nn : List (BitVec 64 × List (BitVec 8)) =>
        ⌜GetLocaleOutcome pl cat norm nodes nn res⌝ ∗
        ptsTo headAddr .full (leBytes64 nh) ∗
        localeCachePtsTo nh nn ∗ Ptail := by
  refine Entails.trans ?_ (sepExists_intro _ newHead)
  refine Entails.trans ?_ (sepExists_intro _ newNodes)
  sep_frame

end

end VerifiedLibraries.MuslRust
