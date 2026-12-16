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
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleC
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# Musl Error-String & Environment Lookups (`xpg_strerror_r`, `getenv`)

Placement-generic AtomSep `AbiCallOk` proofs for musl 1.2.5's:
* `xpg_strerror_r` (`30` insns, `48` B stack; calls `strerror`, `strlen`, `memcpy`).
* `getenv` (`34` insns, `80` B stack; calls `__strchrnul`, `strncmp`, reads GOT `__environ`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure Models & Contracts -/

public section

/-- Pure result bytes of `xpg_strerror_r` written into `oldBuf` for error string `msg`. -/
@[expose] def strerrorRBufBytes (msg oldBuf : List (BitVec 8)) : List (BitVec 8) :=
  if msg.length < oldBuf.length then
    msg ++ [0#8] ++ oldBuf.drop (msg.length + 1)
  else if oldBuf.length = 0 then
    oldBuf
  else
    msg.take (oldBuf.length - 1) ++ [0#8]

/-- Contract for `xpg_strerror_r(int e, char *buf, size_t buflen)` under C locale (`cat5 = 0`). -/
@[expose] def xpgStrerrorRSpec (pl : LinkPlacement) (e : BitVec 32)
    (tp locPtr : BitVec 64) (dqLoc dqMsg : Dfrac)
    (c0 c1 c2 c3 c4 : BitVec 64)
    (msg pad : List (BitVec 8))
    (buf : BitVec 64) (oldBuf : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre rb :=
    ⌜BitVec.truncate 32 rb.x0 = e ∧ rb.x1 = buf ∧ rb.x2.toNat = oldBuf.length ∧
      buf.toNat + oldBuf.length ≤ 2 ^ 64⌝ ∗
    muslTlsLocalePtsTo tp locPtr dqLoc c0 c1 c2 c3 c4 0#64 ∗
    cstrPaddedPtsTo (strerrorMsgAddr pl e) dqMsg msg pad ∗
    ptsTo buf .full oldBuf
  post _ rb' :=
    ⌜rb'.x0 = if msg.length < oldBuf.length then 0#64 else 34#64⌝ ∗
    muslTlsLocalePtsTo tp locPtr dqLoc c0 c1 c2 c3 c4 0#64 ∗
    cstrPaddedPtsTo (strerrorMsgAddr pl e) dqMsg msg pad ∗
    ptsTo buf .full (strerrorRBufBytes msg oldBuf)

/-- Encoded pointer table bytes for a NULL-terminated `char **envp` array. -/
@[expose] def envPtrsBytes (entries : List (BitVec 64 × List (BitVec 8))) : List (BitVec 8) :=
  (entries.map (fun e => leBytes64 e.1)).flatten ++ leBytes64 0#64

/-- Spatial ownership of all NUL-terminated strings referenced by an `envp` entry list. -/
@[expose] def envStringsPtsTo (dq : Dfrac) : List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (p, s) :: rest =>
    ⌜p ≠ 0#64⌝ ∗ cstrPtsTo p dq s [] ∗ envStringsPtsTo dq rest

/-- Spatial ownership of a NULL-terminated `char **envp` array and its strings. -/
@[expose] def envArrayPtsTo (envp : BitVec 64) (dqArr dqStr : Dfrac)
    (entries : List (BitVec 64 × List (BitVec 8))) : SepProp :=
  ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
  ptsTo envp dqArr (envPtrsBytes entries) ∗
  envStringsPtsTo dqStr entries

/-- Pure lookup model for POSIX `getenv(name)` over `(ptr, bytes)` environment entries. -/
@[expose] def envLookup (name : List (BitVec 8)) :
    List (BitVec 64 × List (BitVec 8)) → BitVec 64
  | [] => 0#64
  | (p, s) :: rest =>
    if bytesNCmp name.length name s = 0#32 ∧ (s ++ [0#8]).getD name.length 0#8 = 0x3d#8 then
      p + BitVec.ofNat 64 (name.length + 1)
    else
      envLookup name rest

/-- Contract for `getenv(const char *name)` over a NULL-terminated `__environ` table. -/
@[expose] def getenvSpec (pl : LinkPlacement)
    (namePtr : BitVec 64) (dqName dqEnvPtr dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) : AbiSpec where
  stackNeed := 80
  pre rb :=
    ⌜rb.x0 = namePtr⌝ ∗
    cstrPaddedPtsTo namePtr dqName name pad ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)
  post _ rb' :=
    ⌜rb'.x0 =
      if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64
      else envLookup name entries⌝ ∗
    cstrPaddedPtsTo namePtr dqName name pad ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)

end

/-! ## 2. Private Helpers -/

private theorem envPtrsBytes_length (entries : List (BitVec 64 × List (BitVec 8))) :
    (envPtrsBytes entries).length = 8 * (entries.length + 1) := by
  induction entries with
  | nil => simp [envPtrsBytes, leBytes64]
  | cons e rest ih =>
    simp only [envPtrsBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    have h8 : (leBytes64 e.1).length = 8 := by simp [leBytes64]
    omega

private theorem envPtrsBytes_cons (e : BitVec 64 × List (BitVec 8))
    (rest : List (BitVec 64 × List (BitVec 8))) :
    envPtrsBytes (e :: rest) = leBytes64 e.1 ++ envPtrsBytes rest := by
  simp [envPtrsBytes, List.append_assoc]

private theorem readSlice_one_getD_le (bs : List (BitVec 8)) (off : Nat) :
    (readSlice bs off 1).getD 0 0#8 = bs.getD off 0#8 := by
  simp only [readSlice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp

private theorem bytesFindIdx_go_none_iff (c : BitVec 8) :
    ∀ (i : Nat) (s : List (BitVec 8)), bytesFindIdx.go c i s = none ↔ c ∉ s
  | _, [] => by simp [bytesFindIdx.go]
  | i, b :: rest => by
    simp only [bytesFindIdx.go, List.mem_cons, not_or]
    by_cases hbc : b = c
    · subst hbc; simp
    · simp only [beq_iff_eq, hbc, ↓reduceIte]
      rw [bytesFindIdx_go_none_iff c (i + 1) rest]
      exact ⟨fun h => ⟨Ne.symm hbc, h⟩, fun h => h.2⟩

private theorem bytesFindIdx_none_iff_not_mem (s : List (BitVec 8)) (c : BitVec 8) :
    bytesFindIdx s c = none ↔ c ∉ s :=
  bytesFindIdx_go_none_iff c 0 s

private theorem bytesFindIdx_some_mem {s : List (BitVec 8)} {c : BitVec 8} {idx : Nat}
    (h : bytesFindIdx s c = some idx) : c ∈ s := by
  exact Classical.byContradiction fun hnm => by
    rw [(bytesFindIdx_none_iff_not_mem s c).2 hnm] at h; cases h

private theorem bytesFindIdx_go_lt_get (c : BitVec 8) :
    ∀ (i : Nat) (s : List (BitVec 8)) {idx : Nat},
      bytesFindIdx.go c i s = some idx → i ≤ idx ∧ idx < i + s.length ∧ s.getD (idx - i) 0#8 = c
  | _, [], _, h => by simp [bytesFindIdx.go] at h
  | i, b :: rest, idx, h => by
    simp only [bytesFindIdx.go] at h
    by_cases hbc : b = c
    · subst hbc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp only [beq_iff_eq, hbc, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := bytesFindIdx_go_lt_get c (i + 1) rest h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : idx - i = (idx - (i + 1)) + 1 := by omega
      rw [hsub]; simpa using h3

private theorem bytesFindIdx_lt_and_get_le {s : List (BitVec 8)} {c : BitVec 8} {idx : Nat}
    (h : bytesFindIdx s c = some idx) : idx < s.length ∧ s.getD idx 0#8 = c := by
  have ⟨_, h2, h3⟩ := bytesFindIdx_go_lt_get c 0 s h
  exact ⟨by omega, by simpa using h3⟩

private theorem leBytes64_len_e (w : BitVec 64) : (leBytes64 w).length = 8 := by
  simp [leBytes64]

private theorem word64OfBytesLE_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hrd : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [readSlice, List.take_of_length_le (Nat.le_of_eq h16)]
  rw [hrd]
  have h8 : (leBytes64 a).length = 8 := leBytes64_len_e a
  have hget : ∀ k < 8, (leBytes64 a ++ leBytes64 b).getD k 0#8 = (leBytes64 a).getD k 0#8 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < (leBytes64 a).length)]
  have heq : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = word64OfBytesLE (leBytes64 a) 0 := by
    unfold word64OfBytesLE word32OfBytesLE
    simp only [Nat.zero_add, hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
      hget 3 (by decide), hget 4 (by decide), hget 5 (by decide), hget 6 (by decide),
      hget 7 (by decide)]
  rw [heq]; exact word64OfBytesLE_leBytes64 a

private theorem word64OfBytesLE_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hrd : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [readSlice, List.take_of_length_le (Nat.le_of_eq h16)]
  rw [hrd]
  have h8 : (leBytes64 a).length = 8 := leBytes64_len_e a
  have hget : ∀ k < 8, (leBytes64 a ++ leBytes64 b).getD (8 + k) 0#8 = (leBytes64 b).getD k 0#8 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (leBytes64 a).length ≤ 8 + k), h8]
  have heq : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = word64OfBytesLE (leBytes64 b) 0 := by
    unfold word64OfBytesLE word32OfBytesLE
    rw [show 8 + 4 + 3 = 8 + 7 from rfl, show 8 + 4 + 2 = 8 + 6 from rfl,
        show 8 + 4 + 1 = 8 + 5 from rfl,
        hget 7 (by decide), hget 6 (by decide), hget 5 (by decide), hget 4 (by decide),
        hget 3 (by decide), hget 2 (by decide), hget 1 (by decide)]
    have h0 : (leBytes64 a ++ leBytes64 b).getD 8 0#8 = (leBytes64 b).getD 0 0#8 := hget 0 (by decide)
    rw [h0]
  rw [heq]; exact word64OfBytesLE_leBytes64 b

private theorem word64OfBytesLE_readSlice_head (w : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w ++ rest) 0 8) 0 = w := by
  have htake : readSlice (leBytes64 w ++ rest) 0 8 = leBytes64 w := by
    simp only [readSlice, List.drop_zero]
    have h8 : (leBytes64 w).length = 8 := leBytes64_len_e w
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake]
  exact word64OfBytesLE_leBytes64 w

private theorem bytesNCmp_zero_iff_len_le {n : Nat} {s1 s2 : List (BitVec 8)}
    (h1 : 0#8 ∉ s1) (h2 : 0#8 ∉ s2) (hn : n ≤ s1.length)
    (heq : bytesNCmp n s1 s2 = 0#32) : n ≤ s2.length := by
  induction n generalizing s1 s2 with
  | zero => omega
  | succ k ih =>
    cases s1 with
    | nil => simp at hn
    | cons a r1 =>
      cases s2 with
      | nil =>
        simp only [bytesNCmp] at heq
        have ha : a ≠ 0#8 := fun h => h1 (by simp [h])
        have h0 : a.zeroExtend 32 - 0#32 ≠ 0#32 := by
          intro h; apply ha; bv_omega
        exact absurd heq h0
      | cons b r2 =>
        simp only [bytesNCmp] at heq
        by_cases hab : a = b
        · subst hab
          simp only [beq_self_eq_true, ↓reduceIte] at heq
          have hk := ih (fun h => h1 (List.mem_cons_of_mem _ h))
            (fun h => h2 (List.mem_cons_of_mem _ h)) (by simpa using hn) heq
          simp; omega
        · simp only [beq_iff_eq, hab, ↓reduceIte] at heq
          have hne : a.zeroExtend 32 - b.zeroExtend 32 ≠ 0#32 := by
            intro h; apply hab; bv_omega
          exact absurd heq hne

private theorem envLookup_eq_head {name : List (BitVec 8)} {p : BitVec 64} {s : List (BitVec 8)}
    {rest : List (BitVec 64 × List (BitVec 8))} :
    envLookup name ((p, s) :: rest) =
      if bytesNCmp name.length name s = 0#32 ∧ (s ++ [0#8]).getD name.length 0#8 = 0x3d#8 then
        p + BitVec.ofNat 64 (name.length + 1)
      else
        envLookup name rest := rfl

private theorem reaches_swap_env {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (B ∗ A ∗ C) post) :
    Reaches onExit pc (A ∗ B ∗ C) post :=
  Reaches.mono_pre (by sep_perm) h

/-! ## 3. `xpg_strerror_r` Atom Proof -/

private theorem xpg_strerror_r_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrerror ctxStrlen ctxMemcpy : SepProp}
    [SepPersistent ctxStrerror] [SepPersistent ctxStrlen] [SepPersistent ctxMemcpy]
    (e : BitVec 32) (tp locPtr : BitVec 64) (dqLoc dqMsg : Dfrac)
    (c0 c1 c2 c3 c4 : BitVec 64) (msg pad : List (BitVec 8))
    (buf : BitVec 64) (oldBuf : List (BitVec 8))
    (hVen1 : pl.veneerAt xpg_strerror_rAtom.id 24 = none)
    (hVen2 : pl.veneerAt xpg_strerror_rAtom.id 32 = none)
    (hVen3 : pl.veneerAt xpg_strerror_rAtom.id 60 = none)
    (hVen4 : pl.veneerAt xpg_strerror_rAtom.id 108 = none)
    (hStrerror : AbiCallOk onExit (pl.symAddr "strerror") ctxStrerror
      (strerrorSpec pl e tp locPtr dqLoc c0 c1 c2 c3 c4 0))
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen
      (strlenPaddedSpec (strerrorMsgAddr pl e) dqMsg msg pad))
    (hMemcpy : ∀ dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpySpec dqMsg dstBs srcBs)) :
    AbiCallOk onExit (pl.atomAddr xpg_strerror_rAtom.id)
      (CodeAtomLoaded xpg_strerror_rAtom pl ∗ ctxStrerror ∗ ctxStrlen ∗ ctxMemcpy)
      (xpgStrerrorRSpec pl e tp locPtr dqLoc dqMsg c0 c1 c2 c3 c4 msg pad buf oldBuf) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [xpgStrerrorRSpec]
  refine Reaches.mono_pre
    (P' := ⌜BitVec.truncate 32 rb0.x0 = e ∧ rb0.x1 = buf ∧ rb0.x2.toNat = oldBuf.length ∧
      buf.toNat + oldBuf.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨he, hbuf, hblen, hbbnd⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call hStrerror
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = strerrorMsgAddr pl e⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hmsg => ?_)
  sym_steps
  sym_call hStrlen
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 msg.length⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hmlen => ?_)
  dsimp only [cstrPaddedPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜strerrorMsgAddr pl e ≠ 0#64 ∧ 0#8 ∉ msg ∧ 7 ≤ pad.length ∧
      (strerrorMsgAddr pl e).toNat + msg.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hmsg0, h0, hpad, hmbnd⟩ => ?_)
  have hmlen_nat : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_steps
  sym_branch
  · -- b.hs taken: oldBuf.length ≤ msg.length -> ERANGE (34)
    have hge : oldBuf.length ≤ msg.length := by
      simp only [decide_eq_true_eq, hmlen] at hbr
      have : rb0.x2.toNat ≤ (BitVec.ofNat 64 msg.length).toNat := by bv_omega
      omega
    have hnotlt : ¬ msg.length < oldBuf.length := by omega
    clear hbr
    sym_steps
    by_cases hlen0 : oldBuf.length = 0
    · have hx2_0 : rb0.x2 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hblen, hlen0]; rfl)
      sym_branch
      · clear hbr
        sym_steps
        sym_stack_free
        rw [word64OfBytesLE_pair_0, word64OfBytesLE_pair_8]
        simp only [hlen0, strerrorRBufBytes, ↓reduceIte]
        sym_ret
      · simp [hx2_0] at hbr
    · have hx2_ne0 : rb0.x2 ≠ 0#64 := fun h => hlen0 (by rw [← hblen, h]; rfl)
      sym_branch
      · simp [hx2_ne0] at hbr
      · clear hbr
        sym_steps
        let k := oldBuf.length - 1
        have hk_eq : k + 1 = oldBuf.length := by omega
        have hbuf_eq : oldBuf = oldBuf.take k ++ oldBuf.drop k := (List.take_append_drop k oldBuf).symm
        have hsrc_eq : msg ++ [0#8] ++ pad = msg.take k ++ (msg.drop k ++ [0#8] ++ pad) := by
          rw [List.append_assoc, List.append_assoc, ← List.append_assoc (msg.take k),
              List.take_append_drop]
        have hbuf_split : ptsTo buf .full oldBuf =
            (ptsTo buf .full (oldBuf.take k) ∗ ptsTo (buf + BitVec.ofNat 64 k) .full (oldBuf.drop k)) := by
          have h1 : ptsTo buf .full oldBuf = ptsTo buf .full (oldBuf.take k ++ oldBuf.drop k) :=
            congrArg (ptsTo buf .full) hbuf_eq
          rw [h1, ptsTo_append (by simp; omega)]
          have : (oldBuf.take k).length = k := by simp; omega
          rw [this]
        have hsrc_split : ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8] ++ pad) =
            (ptsTo (strerrorMsgAddr pl e) dqMsg (msg.take k) ∗
             ptsTo (strerrorMsgAddr pl e + BitVec.ofNat 64 k) dqMsg (msg.drop k ++ [0#8] ++ pad)) := by
          have h1 : ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8] ++ pad) =
              ptsTo (strerrorMsgAddr pl e) dqMsg (msg.take k ++ (msg.drop k ++ [0#8] ++ pad)) :=
            congrArg (ptsTo (strerrorMsgAddr pl e) dqMsg) hsrc_eq
          rw [h1, ptsTo_append (by simp; omega)]
          have : (msg.take k).length = k := by simp; omega
          rw [this]
        have hmc := hMemcpy (oldBuf.take k) (msg.take k)
        have hlen_x2 : (rb0.x2 - 1#64).toNat = k := by
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          have hpos : 1 ≤ rb0.x2.toNat := by omega
          have : (rb0.x2 - 1#64).toNat = rb0.x2.toNat - 1 := by bv_omega
          omega
        have htake_buf_len : (oldBuf.take k).length = (rb0.x2 - 1#64).toNat := by
          rw [hlen_x2, List.length_take]; omega
        have htake_src_len : (msg.take k).length = (rb0.x2 - 1#64).toNat := by
          rw [hlen_x2, List.length_take]; omega
        have hdst_bnd : buf.toNat + (rb0.x2 - 1#64).toNat ≤ 2 ^ 64 := by rw [hlen_x2]; omega
        have hsrc_bnd : (strerrorMsgAddr pl e).toNat + (rb0.x2 - 1#64).toNat ≤ 2 ^ 64 := by
          rw [hlen_x2]; omega
        rw [hbuf_split, hsrc_split, hmsg, hbuf]
        sym_call hmc
        have haddr_k : buf + BitVec.ofNat 64 k = buf + (rb0.x2 - 1#64) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [hlen_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hdrop_len : (oldBuf.drop k).length = 1 := by simp; omega
        rw [haddr_k]
        sym_steps
        sym_stack_free
        rw [← haddr_k, word64OfBytesLE_pair_0, word64OfBytesLE_pair_8]
        have hwr_nul : writeSlice (oldBuf.drop k) 0 [0#8] = [0#8] := by
          cases hd : oldBuf.drop k with
          | nil => rw [hd] at hdrop_len; simp at hdrop_len
          | cons b tl =>
            rw [hd] at hdrop_len
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hdrop_len)
            subst htl; rfl
        have hbuf_join : (ptsTo buf .full (msg.take k) ∗ ptsTo (buf + BitVec.ofNat 64 k) .full [0#8]) =
            ptsTo buf .full (msg.take k ++ [0#8]) := by
          rw [ptsTo_append (by simp; omega)]
          have : (msg.take k).length = k := by simp; omega
          rw [this]
        have hsrc_join : (ptsTo (strerrorMsgAddr pl e) dqMsg (msg.take k) ∗
            ptsTo (strerrorMsgAddr pl e + BitVec.ofNat 64 k) dqMsg (msg.drop k ++ [0#8] ++ pad)) =
            ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8] ++ pad) := hsrc_split.symm
        simp only [hnotlt, hlen0, strerrorRBufBytes, ↓reduceIte]
        try rw [hwr_nul]
        refine Reaches.mono_pre
          (P' := (ptsTo buf .full (msg.take k) ∗ ptsTo (buf + BitVec.ofNat 64 k) .full [0#8]) ∗
                 (ptsTo (strerrorMsgAddr pl e) dqMsg (msg.take k) ∗
                  ptsTo (strerrorMsgAddr pl e + BitVec.ofNat 64 k) dqMsg (msg.drop k ++ [0#8] ++ pad)) ∗ _)
          (by sep_perm) ?_
        rw [hbuf_join, hsrc_join]
        sym_ret
  · -- b.hs not taken: msg.length < oldBuf.length -> copy msg ++ [0#8], return 0
    have hlt : msg.length < oldBuf.length := by
      simp only [decide_eq_false_iff_not, hmlen] at hbr
      have : (BitVec.ofNat 64 msg.length).toNat < rb0.x2.toNat := by bv_omega
      omega
    clear hbr
    sym_steps
    let m1 := msg.length + 1
    have hbuf_eq : oldBuf = oldBuf.take m1 ++ oldBuf.drop m1 := (List.take_append_drop m1 oldBuf).symm
    have hbuf_split : ptsTo buf .full oldBuf =
        (ptsTo buf .full (oldBuf.take m1) ∗ ptsTo (buf + BitVec.ofNat 64 m1) .full (oldBuf.drop m1)) := by
      have h1 : ptsTo buf .full oldBuf = ptsTo buf .full (oldBuf.take m1 ++ oldBuf.drop m1) :=
        congrArg (ptsTo buf .full) hbuf_eq
      rw [h1, ptsTo_append (by simp; omega)]
      have : (oldBuf.take m1).length = m1 := by simp; omega
      rw [this]
    have hsrc_split : ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8] ++ pad) =
        (ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8]) ∗
         ptsTo (strerrorMsgAddr pl e + BitVec.ofNat 64 m1) dqMsg pad) := by
      rw [ptsTo_append (by simp; omega)]
      have : (msg ++ [0#8]).length = m1 := by simp [m1]
      rw [this]
    have hmc := hMemcpy (oldBuf.take m1) (msg ++ [0#8])
    have hlen_m1 : (rb_ret.x0 + 1#64).toNat = m1 := by
      rw [hmlen, BitVec.toNat_add, hmlen_nat]
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have htake_buf_len : (oldBuf.take m1).length = (rb_ret.x0 + 1#64).toNat := by
      rw [hlen_m1, List.length_take]; omega
    have hsrc_len : (msg ++ [0#8]).length = (rb_ret.x0 + 1#64).toNat := by
      rw [hlen_m1]; simp [m1]
    have hdst_bnd : buf.toNat + (rb_ret.x0 + 1#64).toNat ≤ 2 ^ 64 := by rw [hlen_m1]; omega
    have hsrc_bnd : (strerrorMsgAddr pl e).toNat + (rb_ret.x0 + 1#64).toNat ≤ 2 ^ 64 := by
      rw [hlen_m1]; omega
    rw [hbuf_split, hsrc_split, hmsg, hbuf]
    sym_call hmc
    sym_steps
    sym_stack_free
    rw [word64OfBytesLE_pair_0, word64OfBytesLE_pair_8]
    have hbuf_join : (ptsTo buf .full (msg ++ [0#8]) ∗ ptsTo (buf + BitVec.ofNat 64 m1) .full (oldBuf.drop m1)) =
        ptsTo buf .full (msg ++ [0#8] ++ oldBuf.drop m1) := by
      rw [ptsTo_append (bs1 := msg ++ [0#8]) (bs2 := oldBuf.drop m1) (by simp; omega)]
      have : (msg ++ [0#8]).length = m1 := by simp [m1]
      rw [this]
    have hsrc_join : (ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8]) ∗
        ptsTo (strerrorMsgAddr pl e + BitVec.ofNat 64 m1) dqMsg pad) =
        ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8] ++ pad) := hsrc_split.symm
    simp only [hlt, strerrorRBufBytes, ↓reduceIte]
    refine Reaches.mono_pre
      (P' := (ptsTo buf .full (msg ++ [0#8]) ∗ ptsTo (buf + BitVec.ofNat 64 m1) .full (oldBuf.drop m1)) ∗
             (ptsTo (strerrorMsgAddr pl e) dqMsg (msg ++ [0#8]) ∗
              ptsTo (strerrorMsgAddr pl e + BitVec.ofNat 64 m1) dqMsg pad) ∗ _)
      (by sep_perm) ?_
    rw [hbuf_join, hsrc_join]
    sym_ret

/-! ## 4. `getenv` Loop Helper & Atom Proof -/

private theorem getenv_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrncmp : SepProp} [SepPersistent ctxStrncmp]
    (namePtr : BitVec 64) (dqName dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8))
    (hName0 : 0#8 ∉ name) (hNameBnd : namePtr.toNat + name.length + 1 + pad.length ≤ 2 ^ 64)
    (hVen2 : pl.veneerAt getenvAtom.id 100 = none)
    (hStrncmp : ∀ p2 s2,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxStrncmp
        (strncmpSpec namePtr p2 dqName dqStr name s2 pad [] name.length))
    (rb0 : MachineRegs) (hsp : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (R : SepProp) :
    ∀ (entries : List (BitVec 64 × List (BitVec 8))) (cur : BitVec 64) (rb : MachineRegs),
      cur.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64 →
      rb.x19 = cur →
      rb.x20 = namePtr →
      rb.x21 = BitVec.ofNat 64 name.length →
      rb.x29 = rb0.sp - 48#64 →
      rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr getenvAtom.id + 84#64)
        (CodeAtomLoaded getenvAtom pl ∗ ctxStrncmp ∗
         regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 48#64 + 16#64 + 16#64) .full (leBytes64 rb0.x21) ∗
         ptsToUninit (rb0.sp - 48#64 + 16#64 + 16#64 + 8#64) 8 ∗
         StackBelow (rb0.sp - 48#64) 32 ∗
         ptsTo namePtr dqName (name ++ [0#8] ++ pad) ∗
         ptsTo cur dqArr (envPtrsBytes entries) ∗
         envStringsPtsTo dqStr entries ∗
         R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp 80 ∗
          ⌜rb'.x0 = envLookup name entries⌝ ∗
          ptsTo namePtr dqName (name ++ [0#8] ++ pad) ∗
          ptsTo cur dqArr (envPtrsBytes entries) ∗
          envStringsPtsTo dqStr entries ∗
          R) := by
  intro entries
  induction entries with
  | nil =>
    intro cur rb hcurBnd hx19 hx20 hx21 hx29 hsp_rb hcs0
    have hrb : rb = { rb with x19 := cur, x20 := namePtr, x21 := BitVec.ofNat 64 name.length, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; simp_all
    rw [hrb]
    have hnil_len : (envPtrsBytes []).length = 8 := by simp [envPtrsBytes, leBytes64]
    sym_steps
    sym_stack_free
    sym_ret
  | cons entry rest ih =>
    rcases entry with ⟨p, s⟩
    intro cur rb hcurBnd hx19 hx20 hx21 hx29 hsp_rb hcs0
    have hrb : rb = { rb with x19 := cur, x20 := namePtr, x21 := BitVec.ofNat 64 name.length, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; simp_all
    rw [hrb]
    dsimp only [envStringsPtsTo, cstrPtsTo]
    refine Reaches.mono_pre (P' := ⌜p ≠ 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hp0 => ?_)
    refine Reaches.mono_pre
      (P' := ⌜0#8 ∉ s ∧ p.toNat + s.length + 1 + ([] : List (BitVec 8)).length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hs0, hsbnd⟩ => ?_)
    have hcur_split : ptsTo cur dqArr (envPtrsBytes ((p, s) :: rest)) =
        (ptsTo cur dqArr (leBytes64 p) ∗ ptsTo (cur + 8#64) dqArr (envPtrsBytes rest)) := by
      rw [envPtrsBytes_cons, ptsTo_append (by rw [leBytes64_len_e, envPtrsBytes_length]; simp at hcurBnd; omega)]
      simp []
    rw [hcur_split]
    have hp_len : (leBytes64 p).length = 8 := leBytes64_len_e p
    sym_steps
    sym_branch
    · simp [hp0] at hbr
    · clear hbr
      have hncmp := hStrncmp p s
      dsimp only [strncmpSpec, cstrPtsTo] at hncmp
      have hnlen_bv : (BitVec.ofNat 64 name.length).toNat = name.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hname_lt : name.length < 2 ^ 64 := by omega
      have hsbnd' : p.toNat + s.length + 1 + 0 ≤ 2 ^ 64 := by simpa using hsbnd
      simp only [List.append_nil] at hncmp ⊢
      sym_call hncmp
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = (bytesNCmp name.length name s).zeroExtend 64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hcmp => ?_)
      sym_branch
      · -- cbnz w0 taken: bytesNCmp ≠ 0 -> advance cur + 8 and loop
        have hcmp_ne : bytesNCmp name.length name s ≠ 0#32 := by
          intro h0; simp [hcmp, h0] at hbr
        clear hbr
        sym_step
        have hrestBnd : (cur + 8#64).toNat + 8 * (rest.length + 1) ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hcurBnd
          have : (cur + 8#64).toNat = cur.toNat + 8 := by bv_omega
          omega
        let rbNext : MachineRegs := { rb_ret with x19 := cur + 8#64, x20 := namePtr, x21 := BitVec.ofNat 64 name.length, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 }
        have hcsNext : CalleeSavedPreserved { rb0 with x19 := rbNext.x19, x20 := rbNext.x20, x21 := rbNext.x21, x29 := rbNext.x29, sp := rbNext.sp } rbNext :=
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x22_eq := hcs0.x22_eq, x23_eq := hcs0.x23_eq,
            x24_eq := hcs0.x24_eq, x25_eq := hcs0.x25_eq,
            x26_eq := hcs0.x26_eq, x27_eq := hcs0.x27_eq,
            x28_eq := hcs0.x28_eq, d8_eq := hcs.d8_eq.trans hcs0.d8_eq,
            d9_eq := hcs.d9_eq.trans hcs0.d9_eq, d10_eq := hcs.d10_eq.trans hcs0.d10_eq,
            d11_eq := hcs.d11_eq.trans hcs0.d11_eq, d12_eq := hcs.d12_eq.trans hcs0.d12_eq,
            d13_eq := hcs.d13_eq.trans hcs0.d13_eq, d14_eq := hcs.d14_eq.trans hcs0.d14_eq,
            d15_eq := hcs.d15_eq.trans hcs0.d15_eq }
        refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
          (Reaches.frame (ptsTo cur dqArr (leBytes64 p) ∗ ptsTo p dqStr (s ++ [0#8]))
            (ih (cur + 8#64) rbNext hrestBnd rfl rfl rfl rfl rfl hcsNext))
        refine Entails.trans (by sep_perm) ?_
        refine sepConj_mono Entails.rfl ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
        simp only [envLookup_eq_head, hcmp_ne, false_and, ↓reduceIte]
        have hp_ent : (emp : SepProp) ⊢ ⌜p ≠ 0#64⌝ := pure_intro hp0
        have hs_ent : (emp : SepProp) ⊢
            ⌜0#8 ∉ s ∧ p.toNat + s.length + 1 + ([] : List (BitVec 8)).length ≤ 2 ^ 64⌝ :=
          pure_intro ⟨hs0, hsbnd⟩
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hp_ent
            (Entails.trans (by sep_perm) (sepConj_mono hs_ent Entails.rfl))) (by sep_cancel))
      · -- cbnz w0 not taken: bytesNCmp = 0 -> check s[name.length] == '='
        have hcmp_eq : bytesNCmp name.length name s = 0#32 := by
          have : BitVec.truncate 32 ((bytesNCmp name.length name s).zeroExtend 64) = 0#32 := by
            simpa [hcmp] using hbr
          simpa using this
        have hlen_le : name.length ≤ s.length :=
          bytesNCmp_zero_iff_len_le hName0 hs0 (Nat.le_refl _) hcmp_eq
        clear hbr
        have hs_len : (s ++ [0#8]).length = s.length + 1 := by simp
        have hidx_lt : (BitVec.ofNat 64 name.length).toNat + 1 ≤ (s ++ [0#8]).length := by omega
        sym_steps 1
        sym_step
        sym_step
        have hb_rd : (readSlice (s ++ [0#8]) name.length 1).getD 0 0#8 =
            (s ++ [0#8]).getD name.length 0#8 := by
          rw [readSlice_one_getD_le]
        sym_branch
        · -- b.ne taken: s[name.length] ≠ '=' -> advance cur + 8 and loop
          have hne_eq : (s ++ [0#8]).getD name.length 0#8 ≠ 0x3d#8 := by
            intro h3d
            rw [hb_rd, h3d] at hbr
            exact absurd hbr (by decide)
          clear hbr
          sym_step
          have hrestBnd : (cur + 8#64).toNat + 8 * (rest.length + 1) ≤ 2 ^ 64 := by
            simp only [List.length_cons] at hcurBnd
            have : (cur + 8#64).toNat = cur.toNat + 8 := by bv_omega
            omega
          let rbNext : MachineRegs := { rb_ret with x0 := p, x1 := BitVec.zeroExtend 64 ((readSlice (s ++ [0#8]) name.length 1).getD 0 0#8), x19 := cur + 8#64, x20 := namePtr, x21 := BitVec.ofNat 64 name.length, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64, pstate := subPState (BitVec.zeroExtend 32 ((readSlice (s ++ [0#8]) name.length 1).getD 0 0#8)) (BitVec.truncate 32 61#64) }
          have hcsNext : CalleeSavedPreserved { rb0 with x19 := rbNext.x19, x20 := rbNext.x20, x21 := rbNext.x21, x29 := rbNext.x29, sp := rbNext.sp } rbNext :=
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x22_eq := hcs0.x22_eq, x23_eq := hcs0.x23_eq,
              x24_eq := hcs0.x24_eq, x25_eq := hcs0.x25_eq,
              x26_eq := hcs0.x26_eq, x27_eq := hcs0.x27_eq,
              x28_eq := hcs0.x28_eq, d8_eq := hcs.d8_eq.trans hcs0.d8_eq,
              d9_eq := hcs.d9_eq.trans hcs0.d9_eq, d10_eq := hcs.d10_eq.trans hcs0.d10_eq,
              d11_eq := hcs.d11_eq.trans hcs0.d11_eq, d12_eq := hcs.d12_eq.trans hcs0.d12_eq,
              d13_eq := hcs.d13_eq.trans hcs0.d13_eq, d14_eq := hcs.d14_eq.trans hcs0.d14_eq,
              d15_eq := hcs.d15_eq.trans hcs0.d15_eq }
          refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
            (Reaches.frame (ptsTo cur dqArr (leBytes64 p) ∗ ptsTo p dqStr (s ++ [0#8]))
              (ih (cur + 8#64) rbNext hrestBnd rfl rfl rfl rfl rfl hcsNext))
          refine Entails.trans (by sep_perm) ?_
          refine sepConj_mono Entails.rfl ?_
          rw [sepExists_sepConj_left]
          refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
          simp only [envLookup_eq_head, hne_eq, and_false, ↓reduceIte]
          have hp_ent : (emp : SepProp) ⊢ ⌜p ≠ 0#64⌝ := pure_intro hp0
          have hs_ent : (emp : SepProp) ⊢
              ⌜0#8 ∉ s ∧ p.toNat + s.length + 1 + ([] : List (BitVec 8)).length ≤ 2 ^ 64⌝ :=
            pure_intro ⟨hs0, hsbnd⟩
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hp_ent
              (Entails.trans (by sep_perm) (sepConj_mono hs_ent Entails.rfl))) (by sep_cancel))
        · -- b.ne not taken: match! Return p + name.length + 1
          have heq_3d : (s ++ [0#8]).getD name.length 0#8 = 0x3d#8 := by
            rw [hb_rd] at hbr
            simp only [bne_eq_false_iff_eq] at hbr
            bv_omega
          clear hbr
          sym_steps
          sym_stack_free
          simp only [envLookup_eq_head, hcmp_eq, heq_3d, and_self, ↓reduceIte]
          sym_ret
          bv_omega

private theorem getenv_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxChrnul ctxStrncmp : SepProp} [SepPersistent ctxChrnul] [SepPersistent ctxStrncmp]
    (namePtr : BitVec 64) (dqName dqEnvPtr dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hVen1 : pl.veneerAt getenvAtom.id 24 = none)
    (hVen2 : pl.veneerAt getenvAtom.id 100 = none)
    (hChrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctxChrnul
      (strchrnulSpec namePtr dqName name pad))
    (hStrncmp : ∀ p2 s2,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxStrncmp
        (strncmpSpec namePtr p2 dqName dqStr name s2 pad [] name.length)) :
    AbiCallOk onExit (pl.atomAddr getenvAtom.id)
      (CodeAtomLoaded getenvAtom pl ∗ GotSlotFrozen pl (TargetRef.sym "__environ" false) ∗
       ctxChrnul ∗ ctxStrncmp)
      (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = namePtr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hnamePtr => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call hChrnul
  dsimp only [cstrPaddedPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜namePtr ≠ 0#64 ∧ 0#8 ∉ name ∧ 7 ≤ pad.length ∧
      namePtr.toNat + name.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hnp0, h0, hpad, hnbnd⟩ => ?_)
  have h3d : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 61#64)) = 0x3d#8 := rfl
  rw [h3d]
  cases hfind : bytesFindIdx name 0x3d#8 with
  | some idx =>
    have ⟨hlt, hget⟩ := bytesFindIdx_lt_and_get_le hfind
    have hmem3d : 0x3d#8 ∈ name := bytesFindIdx_some_mem hfind
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = namePtr + BitVec.ofNat 64 idx⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hres => ?_)
    rw [hres]
    sym_steps
    sym_branch
    · clear hbr
      sym_steps
      sym_stack_free
      simp only [hmem3d, true_or, or_true, ↓reduceIte]
      sym_ret
    · clear hbr
      have hbi : (BitVec.ofNat 64 idx).toNat = idx := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlen_all : (name ++ [0#8] ++ pad).length = name.length + 1 + pad.length := by simp; omega
      have hlt_all : (BitVec.ofNat 64 idx).toNat + 1 ≤ (name ++ [0#8] ++ pad).length := by omega
      sym_step
      have hread3d : (readSlice (name ++ [0#8] ++ pad) idx 1).getD 0 0#8 = 0x3d#8 := by
        rw [readSlice_one_getD_le, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD, hget]
      sym_branch
      · clear hbr
        sym_steps
        sym_stack_free
        simp only [hmem3d, true_or, or_true, ↓reduceIte]
        sym_ret
      · rw [hread3d] at hbr; simp at hbr
  | none =>
    have hnot3d : 0x3d#8 ∉ name := (bytesFindIdx_none_iff_not_mem name 0x3d#8).1 hfind
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = namePtr + BitVec.ofNat 64 name.length⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hres => ?_)
    rw [hres]
    sym_steps
    by_cases hnil : name = []
    · subst hnil
      rw [hnamePtr]
      sym_branch
      sym_steps
      sym_stack_free
      simp only [true_or, ↓reduceIte, List.length_nil, BitVec.add_zero]
      sym_ret
    · have hpos : 0 < name.length := List.length_pos_iff.2 hnil
      have hdiff : namePtr + BitVec.ofNat 64 name.length - rb0.x0 = BitVec.ofNat 64 name.length := by
        rw [hnamePtr]; bv_omega
      have hne0 : BitVec.ofNat 64 name.length ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have h0' : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [h0'] at this; omega
      sym_branch
      · exfalso; apply hne0; rw [← hdiff]
        simp only [beq_iff_eq] at hbr; rw [hbr]; bv_omega
      · clear hbr
        have hbi : (BitVec.ofNat 64 name.length).toNat = name.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hlen_all : (name ++ [0#8] ++ pad).length = name.length + 1 + pad.length := by simp; omega
        sym_step
        have hread0 : (readSlice (name ++ [0#8] ++ pad) name.length 1).getD 0 0#8 = 0#8 := by
          rw [readSlice_one_getD_le, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _)]
          simp
        sym_branch
        · rw [hread0] at hbr; simp at hbr
        · clear hbr
          have henv_len : (leBytes64 envp).length = 8 := leBytes64_len_e envp
          sym_steps
          by_cases henv0 : envp = 0#64
          · simp only [henv0, or_true, ↓reduceIte]
            sym_branch
            sym_steps
            sym_stack_free
            sym_ret
          · simp only [hnil, hnot3d, henv0, or_self, ↓reduceIte]
            sym_branch
            · clear hbr
              dsimp only [envArrayPtsTo]
              refine Reaches.mono_pre
                (P' := ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗ _) (by sep_perm)
                (Reaches.pure_left fun hcurBnd => ?_)
              let rbInit : MachineRegs := { rb_ret with x0 := pl.symAddr "__environ", x19 := envp, x20 := rb0.x0, x21 := namePtr + BitVec.ofNat 64 name.length - rb0.x0, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64, pstate := subPState (namePtr + BitVec.ofNat 64 name.length) rb0.x0 }
              have hcsInit : CalleeSavedPreserved { rb0 with x19 := rbInit.x19, x20 := rbInit.x20, x21 := rbInit.x21, x29 := rbInit.x29, sp := rbInit.sp } rbInit :=
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
                  d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq,
                  d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
              refine Reaches.conseq (by sep_cancel) (fun pc' => ?_)
                (getenv_loop_ok onExit pl namePtr dqName dqArr dqStr name pad
                  h0 hnbnd hVen2 hStrncmp rb0 hsp hsp_bound
                  (GotSlotFrozen pl (TargetRef.sym "__environ" false) ∗ ctxChrnul ∗
                   ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp))
                  entries envp rbInit hcurBnd rfl hnamePtr hdiff rfl rfl hcsInit)
              refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => ?_)
              refine Entails.trans ?_ (sepExists_intro _ rb')
              have hname_ent : (emp : SepProp) ⊢
                  ⌜namePtr ≠ 0#64 ∧ 0#8 ∉ name ∧ 7 ≤ pad.length ∧
                    namePtr.toNat + name.length + 1 + pad.length ≤ 2 ^ 64⌝ :=
                pure_intro ⟨hnp0, h0, hpad, hnbnd⟩
              have hcur_ent : (emp : SepProp) ⊢ ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ :=
                pure_intro hcurBnd
              exact Entails.trans (by sep_perm)
                (Entails.trans (sepConj_mono hname_ent
                  (Entails.trans (by sep_perm) (sepConj_mono hcur_ent Entails.rfl))) (by sep_cancel))
            · simp [henv0] at hbr

/-! ## 5. Public Interface -/

public section

/-- Persistent code + GOT context for `xpg_strerror_r` and `getenv`. -/
@[expose] def localeEnvCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded xpg_strerror_rAtom pl ∗
  CodeAtomLoaded getenvAtom pl ∗
  GotSlotFrozen pl (TargetRef.sym "__environ" false)

instance instSepPersistentLocaleEnvCodeCtx (pl : LinkPlacement) :
    SepPersistent (localeEnvCodeCtx pl) := by
  unfold localeEnvCodeCtx; infer_instance

/-- Placement & veneer obligations for `xpg_strerror_r` and `getenv` in `MuslRustAtoms`. -/
@[expose] def LocaleEnvPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "strerror_r" = pl.atomAddr xpg_strerror_rAtom.id ∧
  pl.symAddr "getenv" = pl.atomAddr getenvAtom.id ∧
  pl.veneerAt xpg_strerror_rAtom.id 24 = none ∧
  pl.veneerAt xpg_strerror_rAtom.id 32 = none ∧
  pl.veneerAt xpg_strerror_rAtom.id 60 = none ∧
  pl.veneerAt xpg_strerror_rAtom.id 108 = none ∧
  pl.veneerAt getenvAtom.id 24 = none ∧
  pl.veneerAt getenvAtom.id 100 = none

/-- Bundled contracts for `strerror_r` (`xpg_strerror_r`) and `getenv`. -/
structure LocaleEnvIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  strerror_r_ok : ∀ (e : BitVec 32) (tp locPtr : BitVec 64) (dqLoc dqMsg : Dfrac)
      (c0 c1 c2 c3 c4 : BitVec 64) (msg pad : List (BitVec 8))
      (buf : BitVec 64) (oldBuf : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strerror_r") Ctx
        (xpgStrerrorRSpec pl e tp locPtr dqLoc dqMsg c0 c1 c2 c3 c4 msg pad buf oldBuf)
  getenv_ok : ∀ (namePtr : BitVec 64) (dqName dqEnvPtr dqArr dqStr : Dfrac)
      (name pad : List (BitVec 8)) (envp : BitVec 64)
      (entries : List (BitVec 64 × List (BitVec 8))),
      AbiCallOk onExit (pl.symAddr "getenv") Ctx
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries)

attribute [instance] LocaleEnvIface.isPers

/-- Construct `LocaleEnvIface` from placement obligations and callee contracts. -/
def mkLocaleEnvIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleEnvPlacement pl)
    (hStrerror : ∀ e tp locPtr dq c0 c1 c2 c3 c4,
      AbiCallOk onExit (pl.symAddr "strerror") ctxDeps
        (strerrorSpec pl e tp locPtr dq c0 c1 c2 c3 c4 0))
    (hStrlen : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hStrncmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2 n,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxDeps (strncmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n)) :
    LocaleEnvIface onExit pl where
  Ctx := localeEnvCodeCtx pl ∗ ctxDeps
  strerror_r_ok e tp locPtr dqLoc dqMsg c0 c1 c2 c3 c4 msg pad buf oldBuf := by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold localeEnvCodeCtx; sep_cancel)
      (xpg_strerror_r_atom_ok onExit pl e tp locPtr dqLoc dqMsg c0 c1 c2 c3 c4 msg pad buf oldBuf
        hPl.2.2.1 hPl.2.2.2.1 hPl.2.2.2.2.1 hPl.2.2.2.2.2.1
        (hStrerror e tp locPtr dqLoc c0 c1 c2 c3 c4)
        (hStrlen (strerrorMsgAddr pl e) dqMsg msg pad)
        (fun dstBs srcBs => hMemcpy dqMsg dstBs srcBs))
  getenv_ok namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries := by
    rw [hPl.2.1]
    exact AbiCallOk.mono_ctx (by unfold localeEnvCodeCtx; sep_cancel)
      (getenv_atom_ok onExit pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries
        hPl.2.2.2.2.2.2.1 hPl.2.2.2.2.2.2.2
        (hChrnul namePtr dqName name pad)
        (fun p2 s2 => hStrncmp namePtr p2 dqName dqStr name s2 pad [] name.length))

theorem mkLocaleEnvIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleEnvPlacement pl)
    (hStrerror : ∀ e tp locPtr dq c0 c1 c2 c3 c4,
      AbiCallOk onExit (pl.symAddr "strerror") ctxDeps
        (strerrorSpec pl e tp locPtr dq c0 c1 c2 c3 c4 0))
    (hStrlen : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hStrncmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2 n,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxDeps (strncmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n)) :
    (mkLocaleEnvIface onExit pl hPl hStrerror hStrlen hMemcpy hChrnul hStrncmp).Ctx =
      localeEnvCodeCtx pl ∗ ctxDeps := by rfl

@[fn_spec "strerror_r"]
theorem xpg_strerror_r_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxStrerror ctxStrlen ctxMemcpy : SepProp}
    [SepPersistent ctxStrerror] [SepPersistent ctxStrlen] [SepPersistent ctxMemcpy]
    (e : BitVec 32) (tp locPtr : BitVec 64) (dqLoc dqMsg : Dfrac)
    (c0 c1 c2 c3 c4 : BitVec 64) (msg pad : List (BitVec 8))
    (buf : BitVec 64) (oldBuf : List (BitVec 8))
    (hsym : pl.symAddr "strerror_r" = pl.atomAddr xpg_strerror_rAtom.id)
    (hVen1 : pl.veneerAt xpg_strerror_rAtom.id 24 = none)
    (hVen2 : pl.veneerAt xpg_strerror_rAtom.id 32 = none)
    (hVen3 : pl.veneerAt xpg_strerror_rAtom.id 60 = none)
    (hVen4 : pl.veneerAt xpg_strerror_rAtom.id 108 = none)
    (hStrerror : AbiCallOk onExit (pl.symAddr "strerror") ctxStrerror
      (strerrorSpec pl e tp locPtr dqLoc c0 c1 c2 c3 c4 0))
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen
      (strlenPaddedSpec (strerrorMsgAddr pl e) dqMsg msg pad))
    (hMemcpy : ∀ dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpySpec dqMsg dstBs srcBs)) :
    AbiCallOk onExit (pl.symAddr "strerror_r")
      (CodeAtomLoaded xpg_strerror_rAtom pl ∗ ctxStrerror ∗ ctxStrlen ∗ ctxMemcpy)
      (xpgStrerrorRSpec pl e tp locPtr dqLoc dqMsg c0 c1 c2 c3 c4 msg pad buf oldBuf) := by
  rw [hsym]
  exact xpg_strerror_r_atom_ok onExit pl e tp locPtr dqLoc dqMsg c0 c1 c2 c3 c4 msg pad buf oldBuf
    hVen1 hVen2 hVen3 hVen4 hStrerror hStrlen hMemcpy

@[fn_spec "getenv"]
theorem getenv_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxChrnul ctxStrncmp : SepProp} [SepPersistent ctxChrnul] [SepPersistent ctxStrncmp]
    (namePtr : BitVec 64) (dqName dqEnvPtr dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hsym : pl.symAddr "getenv" = pl.atomAddr getenvAtom.id)
    (hVen1 : pl.veneerAt getenvAtom.id 24 = none)
    (hVen2 : pl.veneerAt getenvAtom.id 100 = none)
    (hChrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctxChrnul
      (strchrnulSpec namePtr dqName name pad))
    (hStrncmp : ∀ p2 s2,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxStrncmp
        (strncmpSpec namePtr p2 dqName dqStr name s2 pad [] name.length)) :
    AbiCallOk onExit (pl.symAddr "getenv")
      (CodeAtomLoaded getenvAtom pl ∗ GotSlotFrozen pl (TargetRef.sym "__environ" false) ∗
       ctxChrnul ∗ ctxStrncmp)
      (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries) := by
  rw [hsym]
  exact getenv_atom_ok onExit pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries
    hVen1 hVen2 hChrnul hStrncmp

end

end VerifiedLibraries.MuslRust
