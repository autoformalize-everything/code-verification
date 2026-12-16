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
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGetPure

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# Musl `__get_locale` Machine Proof (`LocaleGet`)

Placement-generic AtomSep `AbiCallOk` proof for `musl 1.2.5`'s `__get_locale(int cat, const char *val)`
(`193` insns, `0x170` B frame) for all categories `cat < 6` whenever `MUSL_LOCPATH` is unset
(covering all C/POSIX and unset-`MUSL_LOCPATH` environments).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ABI AtomSep.ObjLink

/-! ## 1. Public Context, Contract, & Placement -/

public section

/-- Address of musl's static `loc_head` cache pointer (`loc_head_4881Atom`). -/
@[expose] def localeCacheHeadAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr loc_head_4881Atom.id

/-- Persistent `.rodata` string tables for `__get_locale`. -/
@[expose] def localeGetRodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded get_locale_str1_8_off0Atom pl ∗
  RODataAtomLoaded get_locale_str1_8_off18Atom pl ∗
  (sepExists fun hdr : List (BitVec 8) =>
    ⌜hdr.length = 16⌝ ∗ ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr) ∗
  (sepExists fun padAll : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll) ∗
  (sepExists fun padLang : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded strBytesLang padLang) ∗
  (sepExists fun padLoc : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded strBytesMuslLocpath padLoc) ∗
  (sepExists fun pad0 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 0#64) .discarded (localeEnvVarName 0) pad0) ∗
  (sepExists fun pad1 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 12#64) .discarded (localeEnvVarName 1) pad1) ∗
  (sepExists fun pad2 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 24#64) .discarded (localeEnvVarName 2) pad2) ∗
  (sepExists fun pad3 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 36#64) .discarded (localeEnvVarName 3) pad3) ∗
  (sepExists fun pad4 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 48#64) .discarded (localeEnvVarName 4) pad4) ∗
  (sepExists fun pad5 : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + 60#64) .discarded (localeEnvVarName 5) pad5)

instance instSepPersistentLocaleGetRodataCtx (pl : LinkPlacement) :
    SepPersistent (localeGetRodataCtx pl) := by
  unfold localeGetRodataCtx; infer_instance

/-- Persistent code + rodata context for `__get_locale`. -/
@[expose] def localeGetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl

instance instSepPersistentLocaleGetCodeCtx (pl : LinkPlacement) :
    SepPersistent (localeGetCodeCtx pl) := by
  unfold localeGetCodeCtx; infer_instance

/-- Unified `AbiSpec` for `__get_locale(cat, val)` when `MUSL_LOCPATH` is unset. -/
@[expose] def getLocaleSpec (pl : LinkPlacement)
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 0x170 + max 80 malStk
  pre rb :=
    ⌜rb.x0.truncate 32 = cat ∧ cat.toNat < 6 ∧ rb.x1 = valPtr ∧
      envLookup strBytesMuslLocpath entries = 0#64 ∧
      pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64⌝ ∗
    cstrPtsTo valPtr dqVal val valTail ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
    ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
    ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
    localeCachePtsTo head nodes ∗
    Pmal
  post _ rb' :=
    let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
    sepExists fun newHead : BitVec 64 =>
    sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
      ⌜GetLocaleOutcome pl cat norm nodes newNodes rb'.x0⌝ ∗
      cstrPtsTo valPtr dqVal val valTail ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
      localeCachePtsTo newHead newNodes ∗
      (if norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
          (localeCacheFind norm nodes).isSome
        then Pmal
        else sepExists fun mRes : BitVec 64 =>
          ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, norm) :: nodes)⌝ ∗
          Qmal mRes)

/-- Placement conditions for `__get_locale`. -/
@[expose] def LocaleGetPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__get_locale" = pl.atomAddr get_localeAtom.id ∧
  pl.veneerAt get_localeAtom.id 0x50 = none ∧
  pl.veneerAt get_localeAtom.id 0x74 = none ∧
  pl.veneerAt get_localeAtom.id 0x90 = none ∧
  pl.veneerAt get_localeAtom.id 0x110 = none ∧
  pl.veneerAt get_localeAtom.id 0x140 = none ∧
  pl.veneerAt get_localeAtom.id 0x160 = none ∧
  pl.veneerAt get_localeAtom.id 0x184 = none ∧
  pl.veneerAt get_localeAtom.id 0x2a0 = none ∧
  pl.veneerAt get_localeAtom.id 0x2d4 = none

/-- Compositional interface for `__get_locale`. -/
structure LocaleGetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  ctx : SepProp
  [ctx_persistent : SepPersistent ctx]
  get_locale : ∀ (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
      (val valTail : List (BitVec 8))
      (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
      (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
      (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp),
    (let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
     norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
       localeCacheFind norm nodes = none →
     AbiCallOk onExit (pl.symAddr "__libc_malloc") ctx (localeMalloc48Spec malStk Pmal Qmal)) →
    AbiCallOk onExit (pl.symAddr "__get_locale") ctx
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal)

end

/-! ## 2. Rodata & Atom-Local Helpers -/

private theorem rodata_c_dot_utf8_bytes :
    get_locale_str1_8_off0Atom.bytes = strBytesCDotUtf8 ++ [0#8] := by decide

private theorem rodata_posix_bytes :
    get_locale_str1_8_off18Atom.bytes = strBytesPosix ++ [0#8] := by decide

private theorem rodata_c_dot_utf8_cstr (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [] := by
  refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
  refine sepConj_mono (Entails.refl _) ?_
  have hro : localeGetRodataCtx pl ⊢
      ptsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded
        get_locale_str1_8_off0Atom.bytes := by
    unfold localeGetRodataCtx
    exact Entails.trans (sepConj_elim_left _ _)
      (roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel))
  rw [rodata_c_dot_utf8_bytes] at hro
  refine Entails.trans hro ?_
  have hne : (strBytesCDotUtf8 ++ [0#8] : List (BitVec 8)) ≠ [] := by decide
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded (strBytesCDotUtf8 ++ [0#8]) ∗
      ptsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded (strBytesCDotUtf8 ++ [0#8]))
    (sepConj_mono (ptsTo_va_bound hne) (Entails.refl _))) ?_
  refine pure_sepConj_elim_left fun hva => ?_
  unfold cstrPtsTo
  have h0 : 0#8 ∉ strBytesCDotUtf8 := by decide
  have hlt : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hbd : (pl.atomAddr get_locale_str1_8_off0Atom.id).toNat + strBytesCDotUtf8.length + 1 +
      ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hva ⊢; omega
  simp only [List.append_nil]
  sep_frame

private theorem rodata_posix_cstr (pl : LinkPlacement) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      cstrPtsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded strBytesPosix [] := by
  refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
  refine sepConj_mono (Entails.refl _) ?_
  have hro : localeGetRodataCtx pl ⊢
      ptsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded
        get_locale_str1_8_off18Atom.bytes := by
    unfold localeGetRodataCtx
    exact Entails.trans (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
      (roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel))
  rw [rodata_posix_bytes] at hro
  refine Entails.trans hro ?_
  have hne : (strBytesPosix ++ [0#8] : List (BitVec 8)) ≠ [] := by decide
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded (strBytesPosix ++ [0#8]) ∗
      ptsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded (strBytesPosix ++ [0#8]))
    (sepConj_mono (ptsTo_va_bound hne) (Entails.refl _))) ?_
  refine pure_sepConj_elim_left fun hva => ?_
  unfold cstrPtsTo
  have h0 : 0#8 ∉ strBytesPosix := by decide
  have hlt : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hbd : (pl.atomAddr get_locale_str1_8_off18Atom.id).toNat + strBytesPosix.length + 1 +
      ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hva ⊢; omega
  simp only [List.append_nil]
  sep_frame

private theorem rodata_envvar_extract (pl : LinkPlacement) (cat : BitVec 32) (hcat : cat.toNat < 6) :
    localeGetRodataCtx pl ⊢
      localeGetRodataCtx pl ∗
      sepExists fun pad : List (BitVec 8) =>
        cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat)) .discarded
          (localeEnvVarName cat.toNat) pad := by
  refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
  refine sepConj_mono (Entails.refl _) ?_
  unfold localeGetRodataCtx
  match hc : cat.toNat with
  | 0 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | 1 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | 2 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | 3 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | 4 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | 5 => exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  | _ + 6 => omega

private theorem sp_sub_170_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbd : 0x170 ≤ sp.toNat) : (sp - 0x170#64).toNat % 16 = 0 := by
  have h368 : (0x170#64 : BitVec 64).toNat = 0x170 := rfl
  rw [BitVec.toNat_sub_of_le (by exact hbd), h368]; omega

private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice, leBytes64]

private instance instSepPersistentCstrPtsToDisc (p : BitVec 64) (s t : List (BitVec 8)) :
    SepPersistent (cstrPtsTo p .discarded s t) := by
  unfold cstrPtsTo; infer_instance

private instance instSepPersistentCstrPaddedDisc (p : BitVec 64) (s t : List (BitVec 8)) :
    SepPersistent (cstrPaddedPtsTo p .discarded s t) := by
  unfold cstrPaddedPtsTo; infer_instance

private theorem open_cstrPtsTo (p : BitVec 64) (dq : Dfrac) (s t : List (BitVec 8)) :
    cstrPtsTo p dq s t ⊢
      ⌜0#8 ∉ s ∧ p.toNat + s.length + 1 + t.length ≤ 2 ^ 64⌝ ∗ ptsTo p dq (s ++ [0#8] ++ t) :=
  Entails.refl _

private theorem mov32_zext8 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 b)) =
    BitVec.zeroExtend 64 b := by
  revert b; decide

private theorem mov32_zext32 (w : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 w)) =
    BitVec.zeroExtend 64 w := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rw [h0, BitVec.zero_or]
  bv_omega

private theorem smaddl_envvars_signext (base : BitVec 64) (cat : BitVec 32) (hcat : cat.toNat < 6) :
    base + BitVec.signExtend 64 cat * BitVec.signExtend 64 (BitVec.truncate 32 12#64) =
    base + BitVec.ofNat 64 (12 * cat.toNat) := by
  congr 1
  have h1 : BitVec.signExtend 64 cat = BitVec.ofNat 64 cat.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat]
    have hmsb : cat.msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp [hmsb]
  rw [h1]
  have h2 : BitVec.signExtend 64 (BitVec.truncate 32 12#64) = 12#64 := by decide
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

private theorem repack_dispatch_post (A1 A2 B : SepProp)
    (F G : BitVec 64 → List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hFG : ∀ nh nn, (B ∗ F nh nn) ⊢ G nh nn) :
    (A1 ∗ A2 ∗ (sepExists fun nh => sepExists fun nn => F nh nn) ∗ B) ⊢
      A1 ∗ A2 ∗ sepExists fun nh => sepExists fun nn => G nh nn := by
  refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun nh => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun nn => ?_
  refine Entails.trans (by sep_perm : _ ⊢ B ∗ F nh nn) ?_
  refine Entails.trans (hFG nh nn) ?_
  refine Entails.trans ?_ (sepExists_intro _ nh)
  exact sepExists_intro _ nn

private theorem open_envArray (envp : BitVec 64) (dqArr dqStr : Dfrac)
    (entries : List (BitVec 64 × List (BitVec 8))) (henvNZ : envp ≠ 0#64) :
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ⊢
      ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
      ptsTo envp dqArr (envPtrsBytes entries) ∗ envStringsPtsTo dqStr entries := by
  simp only [henvNZ, ↓reduceIte, envArrayPtsTo]; exact Entails.refl _

private theorem close_envArray (envp : BitVec 64) (dqArr dqStr : Dfrac)
    (entries : List (BitVec 64 × List (BitVec 8))) (henvNZ : envp ≠ 0#64)
    (hbd : envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64) :
    (ptsTo envp dqArr (envPtrsBytes entries) ∗ envStringsPtsTo dqStr entries) ⊢
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) := by
  simp only [henvNZ, ↓reduceIte, envArrayPtsTo]; sep_frame

/-! ## 3. Epilogue, Scanner Loop, & Cache Loop -/

/-- Shared epilogue at `+00ec`: moves `x21` to `x0`, restores `x19..x22, x29, x30`, frees `0x170`, returns. -/
private theorem get_locale_epilogue_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rb : MachineRegs) (hsp : rb0.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp - 0x170#64) (hsp_bd : 0x170 ≤ rb0.sp.toNat)
    (hcs : CalleeSavedPreserved rb0 { rb with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x29 := rb0.x29, sp := rb0.sp })
    (res : BitVec 64) (hx21 : rb.x21 = res)
    (cap : Nat)
    {P : SepProp} :
    Reaches onExit (pl.atomAddr get_localeAtom.id + 0xec#64)
      (CodeAtomLoaded get_localeAtom pl ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x170#64) cap ∗
        ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (rb0.sp - 0x140#64) 16 ∗
        ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = res⌝ ∗ StackBelow rb0.sp (cap + 0x170) ∗ P := by
  have hrb : rb = { rb with sp := rb0.sp - 0x170#64, x21 := res } := by
    cases rb; simp_all
  rw [hrb]
  sym_steps
  simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]
  stack_frame join (rb0.sp - 0x170#64)
  sym_stack_free
  sym_ret

/-- Scanner loop at `+0028..+0044`: advances `x19` from `i` to `localeScanFrom s i` (≤ 23). -/
private theorem get_locale_scan_loop_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (srcPtr : BitVec 64) (dqSrc : Dfrac) (s sTail : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hbd : srcPtr.toNat + s.length + 1 + sTail.length ≤ 2 ^ 64)
    (i : Nat) (hi : i < 23) (his : i ≤ s.length)
    (rb : MachineRegs) (hx20 : rb.x20 = srcPtr)
    (hx19 : rb.x19 = BitVec.ofNat 64 i)
    (hx2 : rb.x2 = BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8))
    {R : SepProp} {Q : BitVec 64 → SepProp}
    (hCont : ∀ rb1 : MachineRegs,
      rb1.x19 = BitVec.ofNat 64 (localeScanFrom s i) →
      rb1.x20 = srcPtr → rb1.x3 = rb.x3 → rb1.x22 = rb.x22 →
      rb1.sp = rb.sp → CalleeSavedPreserved rb { rb1 with x19 := rb.x19 } →
      Reaches onExit (pl.atomAddr get_localeAtom.id + 0xc4#64)
        (CodeAtomLoaded get_localeAtom pl ∗ regsOwn rb1 ∗
          ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ R) Q) :
    Reaches onExit (pl.atomAddr get_localeAtom.id + 0x28#64)
      (CodeAtomLoaded get_localeAtom pl ∗ regsOwn rb ∗
        ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ R) Q := by
  have hrb : rb = { rb with
      x2 := BitVec.zeroExtend 64 ((s ++ [0#8]).getD i 0#8),
      x19 := BitVec.ofNat 64 i, x20 := srcPtr } := by
    cases rb; simp_all
  rw [hrb]
  sym_steps! 2
  sym_branch hStop
  · have hcond := ccmp_slash_or_nul_true ((s ++ [0#8]).getD i 0#8) hStop
    rw [localeScanFrom_step_done s i hi hcond] at hCont
    sym_bind_regs rb1
    exact hCont rb1 rfl rfl rfl rfl rfl { x20_eq := hx20.symm }
  · have hcond := ccmp_slash_or_nul_false ((s ++ [0#8]).getD i 0#8) hStop
    have hi_lt : i < s.length := by
      rcases Nat.lt_or_ge i s.length with hlt | hge
      · exact hlt
      · exfalso
        have heq : i = s.length := by omega
        have hget : (s ++ [0#8]).getD i 0#8 = 0#8 := by simp [List.getD, heq]
        rw [hget] at hcond; exact absurd hcond (by decide)
    rw [localeScanFrom_step_next s i hi hcond] at hCont
    sym_steps
    sym_branch hEq23
    · have hi23 : i + 1 = 23 := by
        have h := of_decide_eq_true hEq23
        have h2 : (BitVec.ofNat 64 i + 1#64).toNat = 23 := by rw [h]; rfl
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at h2; omega
      rw [hi23, localeScanFrom_at_23] at hCont
      sym_bind_regs rb1
      exact hCont rb1 (of_decide_eq_true hEq23)
        rfl rfl rfl rfl { x20_eq := hx20.symm }
    · have hi_next : i + 1 < 23 := by
        have h := of_decide_eq_false hEq23
        by_cases h22 : i + 1 = 23
        · exfalso; apply h; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · omega
      have hlen : i + 1 < (s ++ [0#8] ++ sTail).length := by simp; omega
      have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hadd]
      sep_rw [ptsTo_read_byte_at (p := srcPtr) (dq := dqSrc) (bs := s ++ [0#8] ++ sTail) hlen]
      sym_steps 2
      refine reaches_unfocus_ro_byte (base := srcPtr) (dq := dqSrc) (fullBs := s ++ [0#8] ++ sTail)
        (off := i + 1) rfl (readSlice_byte_eq_getD hlen) (by sep_perm) ?_
      sym_bind_regs rbNext
      have hrbNext2 : rbNext.x2 = BitVec.zeroExtend 64 ((s ++ [0#8]).getD (i + 1) 0#8) := by
        dsimp only [rbNext]
        rw [read_cstr_byte (by omega : i + 1 ≤ s.length)]
      exact Reaches.mono_pre (by sep_perm)
        (get_locale_scan_loop_ok onExit pl srcPtr dqSrc s sTail h0 hbd (i + 1) hi_next (by omega)
          rbNext rfl rfl hrbNext2 (fun rb1 h1 h2 h3 h4 h5 h6 =>
            hCont rb1 h1 h2 h3 h4 h5 { h6 with x19_eq := rfl, x20_eq := h6.x20_eq.trans hx20.symm }))
termination_by 23 - i

/-- Cache-list search loop at `+0154..+016c`: walks `localeCachePtsTo cur rem`. -/
private theorem get_locale_cache_loop_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxCmp : SepProp} [SepPersistent ctxCmp]
    (hVenCmp : pl.veneerAt get_localeAtom.id 0x160 = none)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxCmp (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (srcPtr : BitVec 64) (dqSrc : Dfrac) (s sTail : List (BitVec 8))
    (h0 : 0#8 ∉ s)
    (cur : BitVec 64) (rem : List (BitVec 64 × List (BitVec 8)))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hx20 : rb.x20 = srcPtr) (hx21 : rb.x21 = cur)
    {cap : Nat} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hHit : ∀ p rb1, localeCacheFind s rem = some p →
      rb1.x21 = p → rb1.sp = rb.sp →
      CalleeSavedPreserved rb { rb1 with x21 := cur } →
      Reaches onExit (pl.atomAddr get_localeAtom.id + 0x2fc#64)
        (CodeAtomLoaded get_localeAtom pl ∗ ctxCmp ∗ regsOwn rb1 ∗
          StackBelow rb.sp cap ∗ cstrPtsTo srcPtr dqSrc s sTail ∗
          localeCachePtsTo cur rem ∗ R) Q)
    (hMiss : ∀ rb1, localeCacheFind s rem = none →
      rb1.x21 = 0#64 → rb1.x19 = rb.x19 → rb1.x20 = srcPtr → rb1.x22 = rb.x22 →
      rb1.x23 = rb.x23 → rb1.sp = rb.sp →
      CalleeSavedPreserved rb { rb1 with x21 := cur } →
      Reaches onExit (pl.atomAddr get_localeAtom.id + 0x170#64)
        (CodeAtomLoaded get_localeAtom pl ∗ ctxCmp ∗ regsOwn rb1 ∗
          StackBelow rb.sp cap ∗ cstrPtsTo srcPtr dqSrc s sTail ∗
          localeCachePtsTo cur rem ∗ R) Q) :
    Reaches onExit (pl.atomAddr get_localeAtom.id + 0x154#64)
      (CodeAtomLoaded get_localeAtom pl ∗ ctxCmp ∗ regsOwn rb ∗
        StackBelow rb.sp cap ∗ cstrPtsTo srcPtr dqSrc s sTail ∗
        localeCachePtsTo cur rem ∗ R) Q := by
  induction rem generalizing cur rb R with
  | nil =>
    dsimp only [localeCachePtsTo]
    sym_open_inv as ⟨hcur⟩
    subst hcur
    have hrb : rb = { rb with x20 := srcPtr, x21 := 0#64 } := by cases rb; simp_all
    rw [hrb]
    sym_steps 1
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_ (hMiss rb1 rfl rfl rfl rfl rfl rfl rfl { x20_eq := hx20.symm, x21_eq := hx21.symm })
    unfold localeCachePtsTo; sep_frame
  | cons hd rest ih =>
    rcases hd with ⟨p, n⟩
    dsimp only [localeCachePtsTo]
    sym_open_inv as ⟨next, hcur⟩
    subst hcur
    dsimp only [localeMapNodePtsTo]
    sym_open_inv as ⟨hdr, pad, hp0, hpNeg, hn0, hnLen, hhdr, hpad, hpbd⟩
    have hrb : rb = { rb with x20 := srcPtr, x21 := cur } := by cases rb; simp_all
    rw [hrb]
    sym_branch hZ
    · exfalso; exact hp0 (of_decide_eq_true hZ)
    · sym_steps
      have hcstrNode : ptsTo (cur + 16#64) .full (n ++ [0#8] ++ pad) ⊢
          cstrPtsTo (cur + 16#64) .full n pad := by
        unfold cstrPtsTo
        have hbd16 : (cur + 16#64).toNat + n.length + 1 + pad.length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add]; have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
          rw [h16, Nat.mod_eq_of_lt (by omega)]; omega
        sep_frame
      sep_apply hcstrNode
      sym_call (hStrcmp srcPtr (cur + 16#64) dqSrc .full s n sTail pad)
      sym_open_inv as ⟨hcmp⟩
      have hcs' : CalleeSavedPreserved _ rb_ret := hcs
      have hnodePack : (ptsTo cur .full hdr ∗ cstrPtsTo (cur + 16#64) .full n pad ∗
          ptsTo (cur + 40#64) .full (leBytes64 next)) ⊢
          localeMapNodePtsTo cur .full n next := by
        dsimp only [localeMapNodePtsTo, cstrPtsTo]
        refine Entails.trans (by sep_perm : _ ⊢
            ⌜0#8 ∉ n ∧ (cur + 16#64).toNat + n.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
              (ptsTo cur .full hdr ∗ ptsTo (cur + 16#64) .full (n ++ [0#8] ++ pad) ∗
                ptsTo (cur + 40#64) .full (leBytes64 next))) ?_
        refine pure_sepConj_elim_left fun _ => ?_
        refine Entails.trans ?_ (sepExists_intro _ hdr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        sep_frame
        exact ⟨hp0, hpNeg, hn0, hnLen, hhdr, hpad, by omega⟩
      have hPackCache : (localeMapNodePtsTo cur .full n next ∗ localeCachePtsTo next rest) ⊢
          localeCachePtsTo cur ((cur, n) :: rest) := by
        dsimp only [localeCachePtsTo]
        refine Entails.trans ?_ (sepExists_intro _ next)
        sep_frame
      sym_branch hEq
      · have hzero : bytesCmp s n = 0#32 := by
          have h1 := of_decide_eq_true hEq; rw [hcmp] at h1
          have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (bytesCmp s n)) = 0#32 := h1
          simpa [BitVec.truncate, BitVec.zeroExtend] using h2
        have hsn : s = n := (bytesCmp_eq_zero_iff h0 hn0).mp hzero
        have hfind : localeCacheFind s ((cur, n) :: rest) = some cur := by simp [localeCacheFind, hsn]
        sep_apply hnodePack
        sep_apply hPackCache
        sym_bind_regs rbHit
        exact Reaches.mono_pre (by sep_perm)
          (hHit cur rbHit hfind rfl rfl
            { x20_eq := hx20.symm, x21_eq := hx21.symm,
              d8_eq := hcs'.d8_eq, d9_eq := hcs'.d9_eq, d10_eq := hcs'.d10_eq,
              d11_eq := hcs'.d11_eq, d12_eq := hcs'.d12_eq, d13_eq := hcs'.d13_eq,
              d14_eq := hcs'.d14_eq, d15_eq := hcs'.d15_eq })
      · have hne : s ≠ n := by
          intro hsn; subst hsn
          have hzero : bytesCmp s s = 0#32 := (bytesCmp_eq_zero_iff h0 hn0).mpr rfl
          apply of_decide_eq_false hEq; rw [hcmp, hzero]; decide
        have hfind : localeCacheFind s ((cur, n) :: rest) = localeCacheFind s rest := by
          simp [localeCacheFind, beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        sym_steps
        sep_apply hnodePack
        sym_bind_regs rbNext
        have hspN : rbNext.sp = rb.sp := rfl
        refine Reaches.mono_pre (by rw [hspN]; sep_perm)
          (ih (R := localeMapNodePtsTo cur .full n next ∗ R) next rbNext hsp rfl rfl
            (fun pHit rb1 hf h1 h2 h3 =>
              Reaches.mono_pre (by
                rw [hspN]
                exact Entails.trans (by sep_perm : _ ⊢
                  (localeMapNodePtsTo cur .full n next ∗ localeCachePtsTo next rest) ∗
                    (CodeAtomLoaded get_localeAtom pl ∗ ctxCmp ∗ regsOwn rb1 ∗
                      StackBelow rb.sp cap ∗ cstrPtsTo srcPtr dqSrc s sTail ∗ R))
                  (Entails.trans (sepConj_mono hPackCache (Entails.refl _)) (by sep_perm)))
                (hHit pHit rb1 (by rw [hfind]; exact hf) h1 h2
                  { h3 with
                    x20_eq := h3.x20_eq.trans hx20.symm, x21_eq := hx21.symm,
                    d8_eq := h3.d8_eq.trans hcs'.d8_eq, d9_eq := h3.d9_eq.trans hcs'.d9_eq,
                    d10_eq := h3.d10_eq.trans hcs'.d10_eq, d11_eq := h3.d11_eq.trans hcs'.d11_eq,
                    d12_eq := h3.d12_eq.trans hcs'.d12_eq, d13_eq := h3.d13_eq.trans hcs'.d13_eq,
                    d14_eq := h3.d14_eq.trans hcs'.d14_eq, d15_eq := h3.d15_eq.trans hcs'.d15_eq }))
            (fun rb1 hf h1 h2 h3 h4 h5 h6 h7 =>
              Reaches.mono_pre (by
                rw [hspN]
                exact Entails.trans (by sep_perm : _ ⊢
                  (localeMapNodePtsTo cur .full n next ∗ localeCachePtsTo next rest) ∗
                    (CodeAtomLoaded get_localeAtom pl ∗ ctxCmp ∗ regsOwn rb1 ∗
                      StackBelow rb.sp cap ∗ cstrPtsTo srcPtr dqSrc s sTail ∗ R))
                  (Entails.trans (sepConj_mono hPackCache (Entails.refl _)) (by sep_perm)))
                (hMiss rb1 (by rw [hfind]; exact hf) h1 h2 h3 h4 h5 h6
                  { h7 with
                    x20_eq := h7.x20_eq.trans hx20.symm, x21_eq := hx21.symm,
                    d8_eq := h7.d8_eq.trans hcs'.d8_eq, d9_eq := h7.d9_eq.trans hcs'.d9_eq,
                    d10_eq := h7.d10_eq.trans hcs'.d10_eq, d11_eq := h7.d11_eq.trans hcs'.d11_eq,
                    d12_eq := h7.d12_eq.trans hcs'.d12_eq, d13_eq := h7.d13_eq.trans hcs'.d13_eq,
                    d14_eq := h7.d14_eq.trans hcs'.d14_eq, d15_eq := h7.d15_eq.trans hcs'.d15_eq })))

/-! ## 4. Custom-Locale Alloc & Cache Path (`+0148..+0300`) -/

/-- Allocation + cache-prepend path starting at `+029c`. -/
private theorem get_locale_alloc_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (hcat : cat.toNat < 6)
    (_hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (srcPtr : BitVec 64) (dqSrc : Dfrac) (s sTail : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hlen : s.length ≤ 23)
    (hneC : s ≠ strBytesC) (hnePosix : s ≠ strBytesPosix) (hneUtf8 : s ≠ strBytesCDotUtf8)
    (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (hMiss : localeCacheFind s nodes = none)
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 : AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
      (localeMalloc48Spec malStk Pmal Qmal))
    (rb0 rb : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp - 0x170#64) (hsp_bd : 0x170 ≤ rb0.sp.toNat)
    (hcs0 : CalleeSavedPreserved rb0 { rb with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (hx19 : rb.x19 = BitVec.ofNat 64 s.length) (hx20 : rb.x20 = srcPtr)
    (hx22 : rb.x22 = cat.zeroExtend 64)
    (hx23 : rb.x23 = Obj.pageOf (pl.atomAddr loc_head_4881Atom.id))
    (cap : Nat) (hcap : malStk ≤ cap)
    (envBundle envRest : SepProp)
    (hFocus : envBundle ⊢ cstrPtsTo srcPtr dqSrc s sTail ∗ envRest)
    (hUnfocus : cstrPtsTo srcPtr dqSrc s sTail ∗ envRest ⊢ envBundle) :
    Reaches onExit (pl.atomAddr get_localeAtom.id + 0x29c#64)
      (localeGetCodeCtx pl ∗ ctxDeps ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x170#64) cap ∗
        ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x140#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
        envBundle ∗
        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
        localeCachePtsTo head nodes ∗ Pmal)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
          (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
            ⌜GetLocaleOutcome pl cat s nodes newNodes rb'.x0⌝ ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
            localeCachePtsTo newHead newNodes ∗
            (if s = strBytesC ∨ s = strBytesPosix ∨ s = strBytesCDotUtf8 ∨
                (localeCacheFind s nodes).isSome
              then Pmal
              else sepExists fun mRes : BitVec 64 =>
                ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, s) :: nodes)⌝ ∗
                Qmal mRes)) ∗
          envBundle := by
  have hVenMal := hPl.2.2.2.2.2.2.2.2.1
  have hVenCpy := hPl.2.2.2.2.2.2.2.2.2
  have hNotFast : ¬ (s = strBytesC ∨ s = strBytesPosix ∨ s = strBytesCDotUtf8 ∨
      (localeCacheFind s nodes).isSome) := by
    simp [hneC, hnePosix, hneUtf8, hMiss]
  have hrb : rb = { rb with
      sp := rb0.sp - 0x170#64, x19 := BitVec.ofNat 64 s.length, x20 := srcPtr,
      x22 := cat.zeroExtend 64,
      x23 := Obj.pageOf (pl.atomAddr loc_head_4881Atom.id) } := by
    cases rb; simp_all
  rw [hrb]
  have hsp16 : (rb0.sp - 0x170#64).toNat % 16 = 0 := sp_sub_170_mod16 hsp0 hsp_bd
  unfold localeGetCodeCtx at hMalloc48 ⊢
  sym_steps
  sym_call hMalloc48
  have hcsMal : CalleeSavedPreserved _ rb_ret := hcs
  sym_steps
  sym_branch hNull
  · have hres0 : rb_ret.x0 = 0#64 := of_decide_eq_true hNull
    rw [hres0]
    simp only [↓reduceIte]
    sym_steps 1
    simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]
    sym_branch hCatZ
    · have hcz : cat = 0#32 := by
        have h1 := of_decide_eq_true hCatZ
        simpa [BitVec.truncate, BitVec.zeroExtend] using h1
      sym_steps 2
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x140#64)
        (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [leBytes64]))
      sym_bind_regs rbEpi
      have hOut : GetLocaleOutcome pl cat s nodes nodes (pl.symAddr "__c_dot_utf8") := by
        simp [GetLocaleOutcome, hcUtf8_neg, hneC, hnePosix, hneUtf8, hMiss, hcz]
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_)
        (get_locale_epilogue_ok onExit pl rb0 rbEpi hsp0 rfl hsp_bd
          { x25_eq := hcs0.x25_eq, x26_eq := hcs0.x26_eq, x27_eq := hcs0.x27_eq, x28_eq := hcs0.x28_eq,
            d8_eq := hcsMal.d8_eq.trans hcs0.d8_eq, d9_eq := hcsMal.d9_eq.trans hcs0.d9_eq,
            d10_eq := hcsMal.d10_eq.trans hcs0.d10_eq, d11_eq := hcsMal.d11_eq.trans hcs0.d11_eq,
            d12_eq := hcsMal.d12_eq.trans hcs0.d12_eq, d13_eq := hcsMal.d13_eq.trans hcs0.d13_eq,
            d14_eq := hcsMal.d14_eq.trans hcs0.d14_eq, d15_eq := hcsMal.d15_eq.trans hcs0.d15_eq }
          (pl.symAddr "__c_dot_utf8") rfl cap
          (P := (localeGetRodataCtx pl ∗ ctxDeps) ∗ envBundle ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
            localeCachePtsTo head nodes ∗ Qmal 0#64)))
      · refine pure_sepConj_elim_left fun hpc => ?_
        refine sepExists_elim fun rb' => ?_
        refine pure_sepConj_elim_left fun hcs' => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = pl.symAddr "__c_dot_utf8"⌝ ∗ _)
          (pure_sepConj_elim_left fun hx0' => ?_)
        simp only [hNotFast, ↓reduceIte]
        have hP : (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ localeCachePtsTo head nodes ∗ Qmal 0#64) ⊢
            sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              ⌜GetLocaleOutcome pl cat s nodes newNodes rb'.x0⌝ ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              sepExists fun mRes : BitVec 64 =>
                ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, s) :: nodes)⌝ ∗ Qmal mRes := by
          refine Entails.trans ?_ (sepExists_intro _ head)
          refine Entails.trans ?_ (sepExists_intro _ nodes)
          refine pure_sepConj_intro_left (hx0' ▸ hOut) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
          refine Entails.trans ?_ (sepExists_intro _ 0#64)
          exact pure_sepConj_intro_left ⟨fun _ => rfl, fun h => False.elim (h rfl)⟩ (Entails.refl _)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ localeCachePtsTo head nodes ∗ Qmal 0#64) ∗
          (regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗ envBundle ∗ (localeGetRodataCtx pl ∗ ctxDeps))) ?_
        refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
        unfold localeCacheHeadAddr; sep_frame
    · have hcnz : cat ≠ 0#32 := by
        intro hc; apply of_decide_eq_false hCatZ; subst hc; decide
      sym_steps 2
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x140#64)
        (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [leBytes64]))
      sym_bind_regs rbEpi
      have hOut : GetLocaleOutcome pl cat s nodes nodes 0#64 := by
        simp [GetLocaleOutcome, hneC, hnePosix, hneUtf8, hMiss, hcnz]
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_)
        (get_locale_epilogue_ok onExit pl rb0 rbEpi hsp0 rfl hsp_bd
          { x25_eq := hcs0.x25_eq, x26_eq := hcs0.x26_eq, x27_eq := hcs0.x27_eq, x28_eq := hcs0.x28_eq,
            d8_eq := hcsMal.d8_eq.trans hcs0.d8_eq, d9_eq := hcsMal.d9_eq.trans hcs0.d9_eq,
            d10_eq := hcsMal.d10_eq.trans hcs0.d10_eq, d11_eq := hcsMal.d11_eq.trans hcs0.d11_eq,
            d12_eq := hcsMal.d12_eq.trans hcs0.d12_eq, d13_eq := hcsMal.d13_eq.trans hcs0.d13_eq,
            d14_eq := hcsMal.d14_eq.trans hcs0.d14_eq, d15_eq := hcsMal.d15_eq.trans hcs0.d15_eq }
          0#64 rfl cap
          (P := (localeGetRodataCtx pl ∗ ctxDeps) ∗ envBundle ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
            localeCachePtsTo head nodes ∗ Qmal 0#64)))
      · refine pure_sepConj_elim_left fun hpc => ?_
        refine sepExists_elim fun rb' => ?_
        refine pure_sepConj_elim_left fun hcs' => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = 0#64⌝ ∗ _)
          (pure_sepConj_elim_left fun hx0' => ?_)
        simp only [hNotFast, ↓reduceIte]
        have hP : (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ localeCachePtsTo head nodes ∗ Qmal 0#64) ⊢
            sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              ⌜GetLocaleOutcome pl cat s nodes newNodes rb'.x0⌝ ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              sepExists fun mRes : BitVec 64 =>
                ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, s) :: nodes)⌝ ∗ Qmal mRes := by
          refine Entails.trans ?_ (sepExists_intro _ head)
          refine Entails.trans ?_ (sepExists_intro _ nodes)
          refine pure_sepConj_intro_left (hx0' ▸ hOut) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
          refine Entails.trans ?_ (sepExists_intro _ 0#64)
          exact pure_sepConj_intro_left ⟨fun _ => rfl, fun h => False.elim (h rfl)⟩ (Entails.refl _)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ localeCachePtsTo head nodes ∗ Qmal 0#64) ∗
          (regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗ envBundle ∗ (localeGetRodataCtx pl ∗ ctxDeps))) ?_
        refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
        unfold localeCacheHeadAddr; sep_frame
  · have hp0 : rb_ret.x0 ≠ 0#64 := of_decide_eq_false hNull
    simp only [hp0, ↓reduceIte]
    sym_open_inv as ⟨raw, hpNeg, hrawLen, hpBd⟩
    have hHdrExt : localeGetRodataCtx pl ⊢
        localeGetRodataCtx pl ∗
        (sepExists fun hdr : List (BitVec 8) =>
          ⌜hdr.length = 16⌝ ∗ ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr) := by
      refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
      refine sepConj_mono (Entails.refl _) ?_
      unfold localeGetRodataCtx
      exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
    sep_apply hHdrExt
    sym_open_inv as ⟨hdr, hhdrLen⟩
    have hhdrSplit : ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr ⊢
        ptsTo (pl.symAddr "__c_dot_utf8") .discarded (hdr.take 8) ∗
        ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (hdr.drop 8) := by
      have hne : hdr ≠ [] := by intro h; simp [h] at hhdrLen
      refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
          ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr ∗
          ptsTo (pl.symAddr "__c_dot_utf8") .discarded hdr)
        (sepConj_mono (ptsTo_va_bound hne) (Entails.refl _))) ?_
      refine pure_sepConj_elim_left fun hva => ?_
      have hlt : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      have heq : hdr = hdr.take 8 ++ hdr.drop 8 := (List.take_append_drop 8 hdr).symm
      have hlen8 : (hdr.take 8).length = 8 := by simp [hhdrLen]
      have h := ptsTo_append (addr := pl.symAddr "__c_dot_utf8") (dq := .discarded)
        (bs1 := hdr.take 8) (bs2 := hdr.drop 8) (by simp [hhdrLen])
      rw [← heq, hlen8] at h
      exact Entails.of_eq h
    sep_apply hhdrSplit
    have hhdrTake8 : (hdr.take 8).length = 8 := by simp [hhdrLen]
    have hhdrDrop8 : (hdr.drop 8).length = 8 := by simp [hhdrLen]
    let p := rb_ret.x0
    have hrawSplit : ptsTo p .full raw ⊢
        ptsTo p .full (raw.take 8) ∗
        ptsTo (p + 8#64) .full ((raw.drop 8).take 8) ∗
        ptsTo (p + 16#64) .full ((raw.drop 16).take s.length) ∗
        ptsTo (p + BitVec.ofNat 64 s.length + 16#64) .full [raw.getD (16 + s.length) 0#8] ∗
        ptsTo (p + BitVec.ofNat 64 (16 + s.length + 1)) .full ((raw.drop (16 + s.length + 1)).take (23 - s.length)) ∗
        ptsTo (p + 40#64) .full (raw.drop 40) := by
      have h0_8 : raw = raw.take 8 ++ raw.drop 8 := (List.take_append_drop 8 raw).symm
      have h8_16 : raw.drop 8 = (raw.drop 8).take 8 ++ raw.drop 16 := by
        simpa [List.drop_drop] using (List.take_append_drop 8 (raw.drop 8)).symm
      have h16_40 : raw.drop 16 = (raw.drop 16).take 24 ++ raw.drop 40 := by
        simpa [List.drop_drop] using (List.take_append_drop 24 (raw.drop 16)).symm
      have h24a : (raw.drop 16).take 24 =
          (raw.drop 16).take s.length ++ ((raw.drop (16 + s.length)).take (24 - s.length)) := by
        have h1 := (List.take_append_drop s.length ((raw.drop 16).take 24)).symm
        simp only [List.take_take, Nat.min_eq_left (by omega : s.length ≤ 24),
          List.drop_take, List.drop_drop] at h1
        exact h1
      have h24b : (raw.drop (16 + s.length)).take (24 - s.length) =
          [raw.getD (16 + s.length) 0#8] ++ (raw.drop (16 + s.length + 1)).take (23 - s.length) := by
        have hlt : 16 + s.length < raw.length := by omega
        have hdrop := List.drop_eq_getElem_cons hlt
        have hsub : 24 - s.length = (23 - s.length) + 1 := by omega
        rw [hdrop, hsub, List.take_succ_cons]
        simp [List.getD, List.getElem?_eq_getElem hlt]
      have hl1 : (raw.take 8).length = 8 := by simp [hrawLen]
      have hl2 : ((raw.drop 8).take 8).length = 8 := by simp [hrawLen]
      have hl3 : ((raw.drop 16).take s.length).length = s.length := by simp [hrawLen]; omega
      have hl4 : ((raw.drop 16).take 24).length = 24 := by simp [hrawLen]
      have hstep1 : ptsTo p .full raw ⊢ ptsTo p .full (raw.take 8) ∗ ptsTo (p + 8#64) .full (raw.drop 8) := by
        have h := ptsTo_append (addr := p) (dq := .full) (bs1 := raw.take 8) (bs2 := raw.drop 8) (by simp [hrawLen])
        rw [← h0_8, hl1] at h; exact Entails.of_eq h
      have hstep2 : ptsTo (p + 8#64) .full (raw.drop 8) ⊢
          ptsTo (p + 8#64) .full ((raw.drop 8).take 8) ∗ ptsTo (p + 16#64) .full (raw.drop 16) := by
        have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := (raw.drop 8).take 8) (bs2 := raw.drop 16) (by simp [hrawLen])
        have ha : p + 8#64 + BitVec.ofNat 64 8 = p + 16#64 := by bv_omega
        rw [← h8_16, hl2, ha] at h; exact Entails.of_eq h
      have hstep3 : ptsTo (p + 16#64) .full (raw.drop 16) ⊢
          ptsTo (p + 16#64) .full ((raw.drop 16).take 24) ∗ ptsTo (p + 40#64) .full (raw.drop 40) := by
        have h := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := (raw.drop 16).take 24) (bs2 := raw.drop 40) (by simp [hrawLen])
        have ha : p + 16#64 + BitVec.ofNat 64 24 = p + 40#64 := by bv_omega
        rw [← h16_40, hl4, ha] at h; exact Entails.of_eq h
      have hstep4 : ptsTo (p + 16#64) .full ((raw.drop 16).take 24) ⊢
          ptsTo (p + 16#64) .full ((raw.drop 16).take s.length) ∗
          ptsTo (p + BitVec.ofNat 64 s.length + 16#64) .full [raw.getD (16 + s.length) 0#8] ∗
          ptsTo (p + BitVec.ofNat 64 (16 + s.length + 1)) .full ((raw.drop (16 + s.length + 1)).take (23 - s.length)) := by
        have h1 := ptsTo_append (addr := p + 16#64) (dq := .full)
          (bs1 := (raw.drop 16).take s.length)
          (bs2 := [raw.getD (16 + s.length) 0#8] ++ (raw.drop (16 + s.length + 1)).take (23 - s.length))
          (by simp [hrawLen]; omega)
        have ha1 : p + 16#64 + BitVec.ofNat 64 s.length = p + BitVec.ofNat 64 s.length + 16#64 := by bv_omega
        rw [hl3, ha1] at h1
        have h2 := ptsTo_append (addr := p + BitVec.ofNat 64 s.length + 16#64) (dq := .full)
          (bs1 := [raw.getD (16 + s.length) 0#8])
          (bs2 := (raw.drop (16 + s.length + 1)).take (23 - s.length)) (by simp [hrawLen]; omega)
        have ha2 : p + BitVec.ofNat 64 s.length + 16#64 + BitVec.ofNat 64 1 = p + BitVec.ofNat 64 (16 + s.length + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        simp only [List.length_singleton, ha2] at h2
        rw [h2, ← h24b, ← h24a] at h1
        exact Entails.of_eq h1
      exact hstep1.trans ((sepConj_mono (Entails.refl _) (hstep2.trans
        (sepConj_mono (Entails.refl _) (hstep3.trans
          (sepConj_mono hstep4 (Entails.refl _)))))).trans (by sep_perm))
    sep_apply hrawSplit
    sep_apply hFocus
    unfold cstrPtsTo
    sym_open_inv as ⟨_, hsrcBd⟩
    have hsrcSplit : ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ⊢
        ptsTo srcPtr dqSrc s ∗ ptsTo (srcPtr + BitVec.ofNat 64 s.length) dqSrc ([0#8] ++ sTail) := by
      rw [List.append_assoc, ptsTo_append (addr := srcPtr) (dq := dqSrc) (bs1 := s) (bs2 := [0#8] ++ sTail) (by simp; omega)]
      exact Entails.refl _
    sep_apply hsrcSplit
    sym_steps
    have hpage : Add.add (Obj.pageOf (pl.symAddr "__c_dot_utf8")) (Obj.lo12Of (pl.symAddr "__c_dot_utf8")) =
        pl.symAddr "__c_dot_utf8" := Pure.pageOf_add_lo12Of _
    rw [hpage]
    sym_steps
    sym_call (hMemcpy dqSrc ((raw.drop 16).take s.length) s)
    have hcsCpy : CalleeSavedPreserved _ rb_ret := hcs
    unfold localeCacheHeadAddr
    have hlocId : loc_head_4881Atom.id = loc_head_4881AtomId := rfl
    have hadd16 : p + BitVec.ofNat 64 s.length + 16#64 = p + BitVec.ofNat 64 (s.length + 16) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd16, hlocId]
    sym_steps 6
    rw [← hadd16, ← hlocId]
    simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]
    have hsrcJoin : (ptsTo srcPtr dqSrc s ∗ ptsTo (srcPtr + BitVec.ofNat 64 s.length) dqSrc ([0#8] ++ sTail)) ⊢
        cstrPtsTo srcPtr dqSrc s sTail := by
      unfold cstrPtsTo
      rw [List.append_assoc, ptsTo_append (addr := srcPtr) (dq := dqSrc) (bs1 := s) (bs2 := [0#8] ++ sTail) (by simp; omega)]
      sep_frame
    sep_apply hsrcJoin
    sep_apply hUnfocus
    have hHdrJoin : (ptsTo p .full (leBytes64 (word64OfBytesLE (hdr.take 8) 0)) ∗
        ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE (hdr.drop 8) 0))) ⊢ ptsTo p .full hdr := by
      have h1 : leBytes64 (word64OfBytesLE (hdr.take 8) 0) = hdr.take 8 := by
        have h := Pure.leBytes64_word64OfBytesLE (xs := hdr.take 8) (off := 0) (by omega)
        simpa [List.take_of_length_le (by omega : (hdr.take 8).length ≤ 8)] using h
      have h2 : leBytes64 (word64OfBytesLE (hdr.drop 8) 0) = hdr.drop 8 := by
        have h := Pure.leBytes64_word64OfBytesLE (xs := hdr.drop 8) (off := 0) (by omega)
        simpa [List.take_of_length_le (by omega : (hdr.drop 8).length ≤ 8)] using h
      rw [h1, h2]
      have hl8 : (hdr.take 8).length = 8 := by simp [hhdrLen]
      have heq : hdr = hdr.take 8 ++ hdr.drop 8 := (List.take_append_drop 8 hdr).symm
      have h := ptsTo_append (addr := p) (dq := .full) (bs1 := hdr.take 8) (bs2 := hdr.drop 8) (by simp [hhdrLen])
      rw [← heq, hl8] at h
      exact Entails.of_eq h.symm
    let pad := (raw.drop (16 + s.length + 1)).take (23 - s.length)
    have hpadLen : pad.length = 23 - s.length := by simp [pad, hrawLen]; omega
    have hNameJoin : (ptsTo (p + 16#64) .full s ∗
        ptsTo (p + BitVec.ofNat 64 s.length + 16#64) .full [0#8] ∗
        ptsTo (p + BitVec.ofNat 64 (16 + s.length + 1)) .full pad) ⊢
        ptsTo (p + 16#64) .full (s ++ [0#8] ++ pad) := by
      have ha1 : p + BitVec.ofNat 64 (16 + s.length + 1) =
          p + BitVec.ofNat 64 s.length + 16#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
        simp only [List.length_singleton]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ha2 : p + BitVec.ofNat 64 s.length + 16#64 = p + 16#64 + BitVec.ofNat 64 s.length := by bv_omega
      have h1 := ptsTo_append (addr := p + BitVec.ofNat 64 s.length + 16#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := pad) (by simp [hpadLen]; omega)
      rw [← ha1] at h1
      have h2 := ptsTo_append (addr := p + 16#64) (dq := .full)
        (bs1 := s) (bs2 := [0#8] ++ pad) (by simp [hpadLen]; omega)
      rw [← ha2, h1, ← List.append_assoc] at h2
      exact Entails.of_eq h2.symm
    sep_apply hHdrJoin
    sep_apply hNameJoin
    have hPack := pack_locale_node_and_cache p s hdr pad head nodes hp0 hpNeg h0 hlen hhdrLen (by omega) (by dsimp only [p]; omega)
    sep_apply hPack
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x140#64)
      (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [leBytes64]))
    sym_bind_regs rbEpi
    have hOut : GetLocaleOutcome pl cat s nodes ((p, s) :: nodes) p := by
      simp [GetLocaleOutcome, p, hp0, hpNeg, hneC, hnePosix, hneUtf8, hMiss]
    refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_)
      (get_locale_epilogue_ok onExit pl rb0 rbEpi hsp0 rfl hsp_bd
        { x25_eq := hcs0.x25_eq, x26_eq := hcs0.x26_eq, x27_eq := hcs0.x27_eq, x28_eq := hcs0.x28_eq,
          d8_eq := hcsCpy.d8_eq.trans (hcsMal.d8_eq.trans hcs0.d8_eq),
          d9_eq := hcsCpy.d9_eq.trans (hcsMal.d9_eq.trans hcs0.d9_eq),
          d10_eq := hcsCpy.d10_eq.trans (hcsMal.d10_eq.trans hcs0.d10_eq),
          d11_eq := hcsCpy.d11_eq.trans (hcsMal.d11_eq.trans hcs0.d11_eq),
          d12_eq := hcsCpy.d12_eq.trans (hcsMal.d12_eq.trans hcs0.d12_eq),
          d13_eq := hcsCpy.d13_eq.trans (hcsMal.d13_eq.trans hcs0.d13_eq),
          d14_eq := hcsCpy.d14_eq.trans (hcsMal.d14_eq.trans hcs0.d14_eq),
          d15_eq := hcsCpy.d15_eq.trans (hcsMal.d15_eq.trans hcs0.d15_eq) }
        p rfl cap
        (P := (localeGetRodataCtx pl ∗ ctxDeps ∗
            ptsTo (pl.symAddr "__c_dot_utf8") .discarded (hdr.take 8) ∗
            ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (hdr.drop 8)) ∗
          envBundle ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 p) ∗
          localeCachePtsTo p ((p, s) :: nodes) ∗ Qmal p)))
    · refine pure_sepConj_elim_left fun hpc => ?_
      refine sepExists_elim fun rb' => ?_
      refine pure_sepConj_elim_left fun hcs' => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = p⌝ ∗ _)
        (pure_sepConj_elim_left fun hx0' => ?_)
      simp only [hNotFast, ↓reduceIte]
      have hP : (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 p) ∗ localeCachePtsTo p ((p, s) :: nodes) ∗ Qmal p) ⊢
          sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
            ⌜GetLocaleOutcome pl cat s nodes newNodes rb'.x0⌝ ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
            localeCachePtsTo newHead newNodes ∗
            sepExists fun mRes : BitVec 64 =>
              ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, s) :: nodes)⌝ ∗ Qmal mRes := by
        refine Entails.trans ?_ (sepExists_intro _ p)
        refine Entails.trans ?_ (sepExists_intro _ ((p, s) :: nodes))
        refine pure_sepConj_intro_left (hx0' ▸ hOut) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
        refine Entails.trans ?_ (sepExists_intro _ p)
        exact pure_sepConj_intro_left ⟨fun h => False.elim (hp0 h), fun _ => rfl⟩ (Entails.refl _)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 p) ∗
          localeCachePtsTo p ((p, s) :: nodes) ∗ Qmal p) ∗
        (regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗ envBundle ∗
          (localeGetRodataCtx pl ∗ ctxDeps ∗
            ptsTo (pl.symAddr "__c_dot_utf8") .discarded (hdr.take 8) ∗
            ptsTo (pl.symAddr "__c_dot_utf8" + 8#64) .discarded (hdr.drop 8)))) ?_
      refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
      unfold localeCacheHeadAddr; sep_frame

/-- Custom locale path starting at `+0148`: cache walk + `MUSL_LOCPATH` check + allocation. -/
private theorem get_locale_custom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (hcat : cat.toNat < 6)
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (valPtr : BitVec 64) (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (srcPtr : BitVec 64) (dqSrc : Dfrac) (s sTail : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hlen : s.length ≤ 23)
    (hneC : s ≠ strBytesC) (hnePosix : s ≠ strBytesPosix) (hneUtf8 : s ≠ strBytesCDotUtf8)
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 : localeCacheFind s nodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal))
    (rb0 rb : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp - 0x170#64) (hsp_bd : 0x170 ≤ rb0.sp.toNat)
    (hcs0 : CalleeSavedPreserved rb0 { rb with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x29 := rb0.x29, sp := rb0.sp })
    (hx19 : rb.x19 = BitVec.ofNat 64 s.length) (hx20 : rb.x20 = srcPtr)
    (hx22 : rb.x22 = cat.zeroExtend 64)
    (cap : Nat) (hcap : max 80 malStk ≤ cap)
    (envRest : SepProp)
    (hFocus : (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗ envRest)
    (hUnfocus : (cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ⊢
      (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries))) :
    Reaches onExit (pl.atomAddr get_localeAtom.id + 0x148#64)
      (localeGetCodeCtx pl ∗ ctxDeps ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x170#64) cap ∗
        ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (rb0.sp - 0x140#64) 16 ∗
        ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
        cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
        ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
        localeCachePtsTo head nodes ∗ Pmal)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
          (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
            ⌜GetLocaleOutcome pl cat s nodes newNodes rb'.x0⌝ ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
            localeCachePtsTo newHead newNodes ∗
            (if s = strBytesC ∨ s = strBytesPosix ∨ s = strBytesCDotUtf8 ∨
                (localeCacheFind s nodes).isSome
              then Pmal
              else sepExists fun mRes : BitVec 64 =>
                ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, s) :: nodes)⌝ ∗
                Qmal mRes)) ∗
          cstrPtsTo valPtr dqVal val valTail ∗
          ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
          (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] := by
  have hVenCmp := hPl.2.2.2.2.2.2.1
  have hVenEnv := hPl.2.2.2.2.2.2.2.1
  have hx23 : rb.x23 = rb0.x23 := hcs0.x23_eq
  have hx24 : rb.x24 = rb0.x24 := hcs0.x24_eq
  have hrb : rb = { rb with
      sp := rb0.sp - 0x170#64, x19 := BitVec.ofNat 64 s.length, x20 := srcPtr,
      x22 := cat.zeroExtend 64, x23 := rb0.x23, x24 := rb0.x24 } := by
    cases rb; simp_all
  rw [hrb]
  have hsp16 : (rb0.sp - 0x170#64).toNat % 16 = 0 := sp_sub_170_mod16 hsp0 hsp_bd
  let envBundle := localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)
  unfold localeGetCodeCtx localeCacheHeadAddr
  refine Reaches.mono_pre (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl ∗ _) ?_
  sep_apply hFocus
  sym_steps
  sym_bind_regs rbLoop
  have hspLoop : rbLoop.sp = rb0.sp - 0x170#64 := rfl
  refine Reaches.mono_pre (by rw [hspLoop]; sep_perm)
    (get_locale_cache_loop_ok onExit pl hVenCmp hStrcmp srcPtr dqSrc s sTail h0 head nodes rbLoop
      hsp16 rfl rfl (cap := cap)
      (R := localeGetRodataCtx pl ∗
        ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x140#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
        envRest ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
        ptsTo (pl.atomAddr loc_head_4881Atom.id) .full (leBytes64 head) ∗ Pmal)
      (fun pHit rb1 hfind hx21' hsp1 hcs1 => by
        have hsp1' : rb1.sp = rb0.sp - 0x170#64 := hsp1
        have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x170#64, x21 := pHit } := by
          cases rb1; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx21', hsp1'⟩
        rw [hrb1]
        sep_apply (localeCachePtsTo_find_ne s head nodes hfind)
        sym_open_inv as ⟨_, hpHitNeg⟩
        sym_steps 2
        simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
          word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]
        sep_apply hUnfocus
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x140#64)
          (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [leBytes64]))
        sym_bind_regs rbEpi
        have hOut : GetLocaleOutcome pl cat s nodes nodes pHit := by
          simp [GetLocaleOutcome, hpHitNeg, hneC, hnePosix, hneUtf8, hfind]
        have hIsSome : (localeCacheFind s nodes).isSome = true := by simp [hfind]
        refine Reaches.mono_pre (by rw [hspLoop]; dsimp only [envBundle]; sep_perm)
          (Reaches.mono_post (fun pc' => ?_)
          (get_locale_epilogue_ok onExit pl rb0 rbEpi hsp0 rfl hsp_bd
            { x25_eq := hcs1.x25_eq.trans hcs0.x25_eq,
              x26_eq := hcs1.x26_eq.trans hcs0.x26_eq,
              x27_eq := hcs1.x27_eq.trans hcs0.x27_eq,
              x28_eq := hcs1.x28_eq.trans hcs0.x28_eq,
              d8_eq := hcs1.d8_eq.trans hcs0.d8_eq, d9_eq := hcs1.d9_eq.trans hcs0.d9_eq,
              d10_eq := hcs1.d10_eq.trans hcs0.d10_eq, d11_eq := hcs1.d11_eq.trans hcs0.d11_eq,
              d12_eq := hcs1.d12_eq.trans hcs0.d12_eq, d13_eq := hcs1.d13_eq.trans hcs0.d13_eq,
              d14_eq := hcs1.d14_eq.trans hcs0.d14_eq, d15_eq := hcs1.d15_eq.trans hcs0.d15_eq }
            pHit rfl cap
            (P := (localeGetRodataCtx pl ∗ ctxDeps) ∗ envBundle ∗
              ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
              ptsTo (pl.atomAddr loc_head_4881Atom.id) .full (leBytes64 head) ∗
              localeCachePtsTo head nodes ∗ Pmal)))
        · refine pure_sepConj_elim_left fun hpc => ?_
          refine sepExists_elim fun rb' => ?_
          refine pure_sepConj_elim_left fun hcs' => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = pHit⌝ ∗ _)
            (pure_sepConj_elim_left fun hx0' => ?_)
          simp only [hIsSome, or_true, ↓reduceIte]
          have hP := pack_get_locale_post pl (pl.atomAddr loc_head_4881Atom.id) cat s nodes nodes rb'.x0 head
            (hx0' ▸ hOut) Pmal
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (pl.atomAddr loc_head_4881Atom.id) .full (leBytes64 head) ∗ localeCachePtsTo head nodes ∗ Pmal) ∗
            (regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗ envBundle ∗
              ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗ (localeGetRodataCtx pl ∗ ctxDeps))) ?_
          refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
          refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
          dsimp only [envBundle]; sep_frame)
      (fun rb1 hMiss _ hx19' hx20' hx22' hx23' hsp1 hcs1 => by
        sep_apply hUnfocus
        have hsp1' : rb1.sp = rb0.sp - 0x170#64 := hsp1
        have hx19'' : rb1.x19 = BitVec.ofNat 64 s.length := hx19'
        have hx22'' : rb1.x22 = cat.zeroExtend 64 := hx22'
        have hx23'' : rb1.x23 = Obj.pageOf (pl.atomAddr loc_head_4881Atom.id) := hx23'
        have hrb1 : rb1 = { rb1 with
            sp := rb0.sp - 0x170#64, x19 := BitVec.ofNat 64 s.length, x20 := srcPtr,
            x22 := cat.zeroExtend 64,
            x23 := Obj.pageOf (pl.atomAddr loc_head_4881Atom.id) } := by
          cases rb1; simp only [MachineRegs.mk.injEq, true_and, and_true]
          exact ⟨hx19'', hx20', hx22'', hx23'', hsp1'⟩
        rw [hrb1]
        sym_steps
        sym_branch hSec
        · sym_bind_regs rbAlloc
          refine Reaches.mono_pre (by rw [hspLoop]; dsimp only [envBundle]; unfold localeGetCodeCtx localeCacheHeadAddr; sep_perm)
            (Reaches.mono_post (fun pc' => by
              refine pure_sepConj_elim_left fun hpc => ?_
              refine sepExists_elim fun rb' => ?_
              refine pure_sepConj_elim_left fun hcs' => ?_
              refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
              dsimp only [envBundle]; unfold localeCacheHeadAddr; sep_frame)
              (get_locale_alloc_ok onExit pl hPl hMemcpy cat hcat hcUtf8_0 hcUtf8_neg
                srcPtr dqSrc s sTail h0 hlen hneC hnePosix hneUtf8 head nodes hMiss
                malStk Pmal Qmal (hMalloc48 hMiss) rb0 rbAlloc hsp0 rfl hsp_bd
                { x25_eq := hcs1.x25_eq.trans hcs0.x25_eq,
                  x26_eq := hcs1.x26_eq.trans hcs0.x26_eq,
                  x27_eq := hcs1.x27_eq.trans hcs0.x27_eq,
                  x28_eq := hcs1.x28_eq.trans hcs0.x28_eq,
                  d8_eq := hcs1.d8_eq.trans hcs0.d8_eq, d9_eq := hcs1.d9_eq.trans hcs0.d9_eq,
                  d10_eq := hcs1.d10_eq.trans hcs0.d10_eq, d11_eq := hcs1.d11_eq.trans hcs0.d11_eq,
                  d12_eq := hcs1.d12_eq.trans hcs0.d12_eq, d13_eq := hcs1.d13_eq.trans hcs0.d13_eq,
                  d14_eq := hcs1.d14_eq.trans hcs0.d14_eq, d15_eq := hcs1.d15_eq.trans hcs0.d15_eq }
                rfl rfl rfl rfl cap (by omega)
                (envBundle ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte])
                (envRest ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte])
                (Entails.trans (sepConj_mono hFocus (Entails.refl _)) (by sep_perm))
                (Entails.trans (by sep_perm) (sepConj_mono hUnfocus (Entails.refl _)))))
        · have hLocExt : localeGetRodataCtx pl ⊢
              localeGetRodataCtx pl ∗
              (sepExists fun padLoc : List (BitVec 8) =>
                cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded
                  strBytesMuslLocpath padLoc) := by
            refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
            refine sepConj_mono (Entails.refl _) ?_
            unfold localeGetRodataCtx
            exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
          sep_apply hLocExt
          sym_open_inv as ⟨padLoc⟩
          sym_steps
          sym_call (hGetenv (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded
            dqEnvPtr dqArr dqStr strBytesMuslLocpath padLoc envp entries)
          sym_open_inv as ⟨hEnvRes⟩
          have hcsEnv : CalleeSavedPreserved _ rb_ret := hcs
          have hRes0 : rb_ret.x0 = 0#64 := by
            rw [hEnvRes]; split
            · rfl
            · exact hNoLocpath
          rw [hRes0]
          sym_steps 2
          sym_bind_regs rbAlloc
          refine Reaches.mono_pre (by dsimp only [envBundle]; unfold localeGetCodeCtx localeCacheHeadAddr; sep_perm)
            (Reaches.mono_post (fun pc' => by
              refine pure_sepConj_elim_left fun hpc => ?_
              refine sepExists_elim fun rb' => ?_
              refine pure_sepConj_elim_left fun hcs' => ?_
              refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
              dsimp only [envBundle]; unfold localeCacheHeadAddr; sep_frame)
              (get_locale_alloc_ok onExit pl hPl hMemcpy cat hcat hcUtf8_0 hcUtf8_neg
                srcPtr dqSrc s sTail h0 hlen hneC hnePosix hneUtf8 head nodes hMiss
                malStk Pmal Qmal (hMalloc48 hMiss) rb0 rbAlloc hsp0 rfl hsp_bd
                { x25_eq := hcs1.x25_eq.trans hcs0.x25_eq,
                  x26_eq := hcs1.x26_eq.trans hcs0.x26_eq,
                  x27_eq := hcs1.x27_eq.trans hcs0.x27_eq,
                  x28_eq := hcs1.x28_eq.trans hcs0.x28_eq,
                  d8_eq := hcsEnv.d8_eq.trans (hcs1.d8_eq.trans hcs0.d8_eq),
                  d9_eq := hcsEnv.d9_eq.trans (hcs1.d9_eq.trans hcs0.d9_eq),
                  d10_eq := hcsEnv.d10_eq.trans (hcs1.d10_eq.trans hcs0.d10_eq),
                  d11_eq := hcsEnv.d11_eq.trans (hcs1.d11_eq.trans hcs0.d11_eq),
                  d12_eq := hcsEnv.d12_eq.trans (hcs1.d12_eq.trans hcs0.d12_eq),
                  d13_eq := hcsEnv.d13_eq.trans (hcs1.d13_eq.trans hcs0.d13_eq),
                  d14_eq := hcsEnv.d14_eq.trans (hcs1.d14_eq.trans hcs0.d14_eq),
                  d15_eq := hcsEnv.d15_eq.trans (hcs1.d15_eq.trans hcs0.d15_eq) }
                rfl rfl rfl rfl cap (by omega)
                (envBundle ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                  cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded
                    strBytesMuslLocpath padLoc)
                (envRest ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                  cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off20Atom.id) .discarded
                    strBytesMuslLocpath padLoc)
                (Entails.trans (sepConj_mono hFocus (Entails.refl _)) (by sep_perm))
                (Entails.trans (by sep_perm) (sepConj_mono hUnfocus (Entails.refl _)))))))

/-! ## 5. Name Dispatch (`+0020..+0148`) & Top-Level Entry (`+0000..+00c0`) -/

/-- Dispatch at `+0020`: validates `s` (non-empty, `0#8 ∉ s`), checks `"C"`, `"C.UTF-8"`,
    `"POSIX"`, or falls through to `get_locale_custom_ok`. -/
private theorem get_locale_dispatch_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (hcat : cat.toNat < 6)
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (valPtr : BitVec 64) (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (srcPtr : BitVec 64) (dqSrc : Dfrac) (s sTail : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hne : s ≠ [])
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 :
      localeNormalizeName s ≠ strBytesC ∧
      localeNormalizeName s ≠ strBytesPosix ∧
      localeNormalizeName s ≠ strBytesCDotUtf8 ∧
      localeCacheFind (localeNormalizeName s) nodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal))
    (rb0 rb : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp - 0x170#64) (hsp_bd : 0x170 ≤ rb0.sp.toNat)
    (hcs0 : CalleeSavedPreserved rb0 { rb with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x29 := rb0.x29, sp := rb0.sp })
    (hx3 : rb.x3 = BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8))
    (hx20 : rb.x20 = srcPtr) (hx22 : rb.x22 = cat.zeroExtend 64)
    (cap : Nat) (hcap : max 80 malStk ≤ cap)
    (envRest : SepProp)
    (hFocus : (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) ⊢
      cstrPtsTo srcPtr dqSrc s sTail ∗ envRest)
    (hUnfocus : (cstrPtsTo srcPtr dqSrc s sTail ∗ envRest) ⊢
      (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries))) :
    Reaches onExit (pl.atomAddr get_localeAtom.id + 0x20#64)
      (localeGetCodeCtx pl ∗ ctxDeps ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x170#64) cap ∗
        ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (rb0.sp - 0x140#64) 16 ∗
        ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
        cstrPtsTo valPtr dqVal val valTail ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
        ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
        localeCachePtsTo head nodes ∗ Pmal)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
          (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
            ⌜GetLocaleOutcome pl cat (localeNormalizeName s) nodes newNodes rb'.x0⌝ ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
            localeCachePtsTo newHead newNodes ∗
            (if localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
                localeNormalizeName s = strBytesCDotUtf8 ∨
                (localeCacheFind (localeNormalizeName s) nodes).isSome
              then Pmal
              else sepExists fun mRes : BitVec 64 =>
                ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName s) :: nodes)⌝ ∗
                Qmal mRes)) ∗
          cstrPtsTo valPtr dqVal val valTail ∗
          ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
          (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] := by
  have hVenCmp1 := hPl.2.2.2.2.1
  have hVenCmp2 := hPl.2.2.2.2.2.1
  have hsp16 : (rb0.sp - 0x170#64).toNat % 16 = 0 := sp_sub_170_mod16 hsp0 hsp_bd
  let envBundle := localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)
  have hrb : rb = { rb with
      sp := rb0.sp - 0x170#64, x3 := BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8),
      x20 := srcPtr, x22 := cat.zeroExtend 64 } := by
    cases rb; simp_all
  rw [hrb]
  unfold localeGetCodeCtx
  refine Reaches.mono_pre (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl ∗ _) ?_
  sep_apply hFocus
  sep_apply (open_cstrPtsTo srcPtr dqSrc s sTail)
  sym_open_inv as ⟨_, hsrcBd⟩
  sym_steps 2
  sym_bind_regs rbScan
  have hrepackSrc : ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ⊢ cstrPtsTo srcPtr dqSrc s sTail := by
    unfold cstrPtsTo; sep_frame
  -- Helper: finish with fast return `res` (no malloc, cache unchanged) at `+00ec`
  have hFastEpi : ∀ (rbE : MachineRegs) (res : BitVec 64)
      (hNormFast : localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
        localeNormalizeName s = strBytesCDotUtf8)
      (hOut : GetLocaleOutcome pl cat (localeNormalizeName s) nodes nodes res)
      (hspE : rbE.sp = rb0.sp - 0x170#64) (hx21E : rbE.x21 = res)
      (hcsE : CalleeSavedPreserved rb0 { rbE with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x29 := rb0.x29, sp := rb0.sp })
      (Pextra : SepProp) [SepPersistent Pextra],
      Reaches onExit (pl.atomAddr get_localeAtom.id + 0xec#64)
        (CodeAtomLoaded get_localeAtom pl ∗ regsOwn rbE ∗
          StackBelow (rb0.sp - 0x170#64) cap ∗
          ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsToUninit (rb0.sp - 0x140#64) 16 ∗
          ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
          envBundle ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
          localeCachePtsTo head nodes ∗ Pmal ∗ Pextra)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
            (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              ⌜GetLocaleOutcome pl cat (localeNormalizeName s) nodes newNodes rb'.x0⌝ ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              (if localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
                  localeNormalizeName s = strBytesCDotUtf8 ∨
                  (localeCacheFind (localeNormalizeName s) nodes).isSome
                then Pmal
                else sepExists fun mRes : BitVec 64 =>
                  ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName s) :: nodes)⌝ ∗
                  Qmal mRes)) ∗
            cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] := fun rbE res hNormFast hOut hspE hx21E hcsE Pextra _ => by
    refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_)
      (get_locale_epilogue_ok onExit pl rb0 rbE hsp0 hspE hsp_bd hcsE res hx21E cap
        (P := envBundle ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
          localeCachePtsTo head nodes ∗ Pmal ∗ Pextra)))
    · refine pure_sepConj_elim_left fun hpc => ?_
      refine sepExists_elim fun rb' => ?_
      refine pure_sepConj_elim_left fun hcs' => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = res⌝ ∗ _)
        (pure_sepConj_elim_left fun hx0' => ?_)
      have hCond : (localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
          localeNormalizeName s = strBytesCDotUtf8 ∨
          (localeCacheFind (localeNormalizeName s) nodes).isSome) := by
        rcases hNormFast with h | h | h <;> simp [h]
      simp only [hCond, ↓reduceIte]
      have hP := pack_get_locale_post pl (localeCacheHeadAddr pl) cat (localeNormalizeName s)
        nodes nodes rb'.x0 head (hx0' ▸ hOut) Pmal
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ localeCachePtsTo head nodes ∗ Pmal) ∗
        (regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗ envBundle ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗ Pextra)) ?_
      refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ rb'))
      dsimp only [envBundle]; sep_frame
  -- Helper: `+0118` path when `x20` points to `"C.UTF-8"` or `"POSIX"`
  have hMatchStd : ∀ (rbM : MachineRegs) (tPtr : BitVec 64) (dqT : Dfrac) (t tTail : List (BitVec 8))
      (htStd : t = strBytesCDotUtf8 ∨ t = strBytesPosix)
      (hNormEq : localeNormalizeName s = t)
      (hspM : rbM.sp = rb0.sp - 0x170#64) (hx20M : rbM.x20 = tPtr) (hx22M : rbM.x22 = cat.zeroExtend 64)
      (hcsM : CalleeSavedPreserved rb0 { rbM with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x29 := rb0.x29, sp := rb0.sp })
      (Pextra : SepProp) [SepPersistent Pextra]
      (envBundleRest : SepProp)
      (hF : envBundle ∗ Pextra ⊢ cstrPtsTo tPtr dqT t tTail ∗ envBundleRest)
      (hU : cstrPtsTo tPtr dqT t tTail ∗ envBundleRest ⊢ envBundle ∗ Pextra),
      Reaches onExit (pl.atomAddr get_localeAtom.id + 0x118#64)
        (CodeAtomLoaded get_localeAtom pl ∗ regsOwn rbM ∗
          StackBelow (rb0.sp - 0x170#64) cap ∗
          ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsToUninit (rb0.sp - 0x140#64) 16 ∗
          ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
          envBundle ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
          localeCachePtsTo head nodes ∗ Pmal ∗ Pextra)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
            (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              ⌜GetLocaleOutcome pl cat (localeNormalizeName s) nodes newNodes rb'.x0⌝ ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              (if localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
                  localeNormalizeName s = strBytesCDotUtf8 ∨
                  (localeCacheFind (localeNormalizeName s) nodes).isSome
                then Pmal
                else sepExists fun mRes : BitVec 64 =>
                  ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName s) :: nodes)⌝ ∗
                  Qmal mRes)) ∗
            cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] :=
    fun rbM tPtr dqT t tTail htStd hNormEq hspM hx20M hx22M hcsM Pextra _ envBundleRest hF hU => by
      have hrbM : rbM = { rbM with sp := rb0.sp - 0x170#64, x20 := tPtr, x22 := cat.zeroExtend 64 } := by
        cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx20M, hx22M, hspM⟩
      rw [hrbM]
      have hNormFast : localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
          localeNormalizeName s = strBytesCDotUtf8 := by
        rcases htStd with rfl | rfl <;> simp [hNormEq]
      sym_branch hCatNZ
      · have hcnz : cat ≠ 0#32 := bne_iff_ne.mp hCatNZ
        sym_steps 1
        sym_bind_regs rbE
        have hOut : GetLocaleOutcome pl cat (localeNormalizeName s) nodes nodes 0#64 := by
          rcases htStd with rfl | rfl <;> simp [GetLocaleOutcome, hNormEq, hcnz, strBytesC, strBytesPosix, strBytesCDotUtf8]
        exact hFastEpi rbE 0#64 hNormFast hOut rfl rfl
          { x23_eq := hcsM.x23_eq, x24_eq := hcsM.x24_eq, x25_eq := hcsM.x25_eq,
            x26_eq := hcsM.x26_eq, x27_eq := hcsM.x27_eq, x28_eq := hcsM.x28_eq,
            d8_eq := hcsM.d8_eq, d9_eq := hcsM.d9_eq, d10_eq := hcsM.d10_eq, d11_eq := hcsM.d11_eq,
            d12_eq := hcsM.d12_eq, d13_eq := hcsM.d13_eq, d14_eq := hcsM.d14_eq, d15_eq := hcsM.d15_eq }
          Pextra
      · have hcz : cat = 0#32 := bne_eq_false_iff_eq.mp hCatNZ
        sep_apply hF
        sep_apply (open_cstrPtsTo tPtr dqT t tTail)
        sym_open_inv as ⟨ht0, htBd⟩
        have hlen1 : 1 < (t ++ [0#8] ++ tTail).length := by
          rcases htStd with rfl | rfl <;> simp [strBytesCDotUtf8, strBytesPosix]
        sep_rw [ptsTo_read_byte_at (p := tPtr) (dq := dqT) (bs := t ++ [0#8] ++ tTail) hlen1]
        sym_steps 2
        refine reaches_unfocus_ro_byte (base := tPtr) (dq := dqT) (fullBs := t ++ [0#8] ++ tTail)
          (off := 1) rfl (readSlice_byte_eq_getD hlen1) (by sep_perm) ?_
        have hrepackT : ptsTo tPtr dqT (t ++ [0#8] ++ tTail) ⊢ cstrPtsTo tPtr dqT t tTail := by
          unfold cstrPtsTo; sep_frame
        sep_apply hrepackT
        sep_apply hU
        have hb1 : (t ++ [0#8] ++ tTail).getD 1 0#8 = (t ++ [0#8]).getD 1 0#8 :=
          read_cstr_byte (by rcases htStd with rfl | rfl <;> decide)
        rw [hb1]
        rcases htStd with rfl | rfl
        · have hd : (strBytesCDotUtf8 ++ [0#8]).getD 1 0#8 = 0x2e#8 := by decide
          rw [hd]
          sym_steps 3
          sym_bind_regs rbE
          have hOut : GetLocaleOutcome pl cat (localeNormalizeName s) nodes nodes (pl.symAddr "__c_dot_utf8") := by
            simp [GetLocaleOutcome, hcUtf8_neg, hNormEq, hcz, strBytesC, strBytesPosix, strBytesCDotUtf8]
          exact Reaches.mono_pre (by sep_perm)
            (hFastEpi rbE (pl.symAddr "__c_dot_utf8") hNormFast hOut rfl rfl
              { x23_eq := hcsM.x23_eq, x24_eq := hcsM.x24_eq, x25_eq := hcsM.x25_eq,
                x26_eq := hcsM.x26_eq, x27_eq := hcsM.x27_eq, x28_eq := hcsM.x28_eq,
                d8_eq := hcsM.d8_eq, d9_eq := hcsM.d9_eq, d10_eq := hcsM.d10_eq, d11_eq := hcsM.d11_eq,
                d12_eq := hcsM.d12_eq, d13_eq := hcsM.d13_eq, d14_eq := hcsM.d14_eq, d15_eq := hcsM.d15_eq }
              Pextra)
        · have hd : (strBytesPosix ++ [0#8]).getD 1 0#8 = 0x4f#8 := by decide
          rw [hd]
          sym_steps 2
          sym_bind_regs rbE
          have hOut : GetLocaleOutcome pl cat (localeNormalizeName s) nodes nodes 0#64 := by
            simp [GetLocaleOutcome, hNormEq, strBytesC, strBytesPosix]
          exact Reaches.mono_pre (by sep_perm)
            (hFastEpi rbE 0#64 hNormFast hOut rfl rfl
              { x23_eq := hcsM.x23_eq, x24_eq := hcsM.x24_eq, x25_eq := hcsM.x25_eq,
                x26_eq := hcsM.x26_eq, x27_eq := hcsM.x27_eq, x28_eq := hcsM.x28_eq,
                d8_eq := hcsM.d8_eq, d9_eq := hcsM.d9_eq, d10_eq := hcsM.d10_eq, d11_eq := hcsM.d11_eq,
                d12_eq := hcsM.d12_eq, d13_eq := hcsM.d13_eq, d14_eq := hcsM.d14_eq, d15_eq := hcsM.d15_eq }
              Pextra)
  -- Helper: `+0100` fallback to `"C.UTF-8"`
  have hFallUtf8 : ∀ (rbF : MachineRegs)
      (hNormUtf8 : localeNormalizeName s = strBytesCDotUtf8)
      (hspF : rbF.sp = rb0.sp - 0x170#64) (hx22F : rbF.x22 = cat.zeroExtend 64)
      (hcsF : CalleeSavedPreserved rb0 { rbF with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x29 := rb0.x29, sp := rb0.sp }),
      Reaches onExit (pl.atomAddr get_localeAtom.id + 0x100#64)
        (CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl ∗ ctxDeps ∗ regsOwn rbF ∗
          StackBelow (rb0.sp - 0x170#64) cap ∗
          ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsToUninit (rb0.sp - 0x140#64) 16 ∗
          ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
          ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ envRest ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
          localeCachePtsTo head nodes ∗ Pmal)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
            (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              ⌜GetLocaleOutcome pl cat (localeNormalizeName s) nodes newNodes rb'.x0⌝ ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              (if localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
                  localeNormalizeName s = strBytesCDotUtf8 ∨
                  (localeCacheFind (localeNormalizeName s) nodes).isSome
                then Pmal
                else sepExists fun mRes : BitVec 64 =>
                  ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName s) :: nodes)⌝ ∗
                  Qmal mRes)) ∗
            cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] := fun rbF hNormUtf8 hspF hx22F hcsF => by
    have hrbF : rbF = { rbF with sp := rb0.sp - 0x170#64, x22 := cat.zeroExtend 64 } := by
      cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22F, hspF⟩
    rw [hrbF]
    sep_apply hrepackSrc
    sep_apply hUnfocus
    sep_apply (rodata_c_dot_utf8_cstr pl)
    sep_apply (rodata_c_dot_utf8_cstr pl)
    sym_steps
    have hpage0 : Add.add (Obj.pageOf (pl.atomAddr get_locale_str1_8_off0AtomId))
        (Obj.lo12Of (pl.atomAddr get_locale_str1_8_off0AtomId)) =
        pl.atomAddr get_locale_str1_8_off0Atom.id := Pure.pageOf_add_lo12Of _
    rw [hpage0]
    sym_call (hStrcmp (pl.atomAddr get_locale_str1_8_off0Atom.id)
      (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded .discarded strBytesCDotUtf8 strBytesCDotUtf8 [] [])
    sym_open_inv as ⟨hcmp⟩
    have hcsCmp : CalleeSavedPreserved _ rb_ret := hcs
    have hcmp0 : rb_ret.x0 = 0#64 := by rw [hcmp]; decide
    rw [hcmp0]
    sym_steps 1
    sym_bind_regs rbM
    refine Reaches.mono_pre (by dsimp only [envBundle]; sep_perm)
      (hMatchStd rbM (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 []
        (Or.inl rfl) hNormUtf8 rfl rfl rfl
        { x23_eq := hcsF.x23_eq, x24_eq := hcsF.x24_eq, x25_eq := hcsF.x25_eq,
          x26_eq := hcsF.x26_eq, x27_eq := hcsF.x27_eq, x28_eq := hcsF.x28_eq,
          d8_eq := hcsCmp.d8_eq.trans hcsF.d8_eq, d9_eq := hcsCmp.d9_eq.trans hcsF.d9_eq,
          d10_eq := hcsCmp.d10_eq.trans hcsF.d10_eq, d11_eq := hcsCmp.d11_eq.trans hcsF.d11_eq,
          d12_eq := hcsCmp.d12_eq.trans hcsF.d12_eq, d13_eq := hcsCmp.d13_eq.trans hcsF.d13_eq,
          d14_eq := hcsCmp.d14_eq.trans hcsF.d14_eq, d15_eq := hcsCmp.d15_eq.trans hcsF.d15_eq }
        (localeGetRodataCtx pl ∗ ctxDeps ∗
          cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [] ∗
          cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [])
        (envBundle ∗ localeGetRodataCtx pl ∗ ctxDeps ∗
          cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [])
        (by sep_perm) (by sep_perm))
  -- Now run the scanner loop at `+0028..+0044`
  refine Reaches.mono_pre (by sep_perm)
    (get_locale_scan_loop_ok onExit pl srcPtr dqSrc s sTail h0 (by omega) 0 (by omega) (by omega)
      rbScan rfl rfl (by dsimp only [rbScan]; exact mov32_zext8 _)
      (R := localeGetRodataCtx pl ∗ ctxDeps ∗ StackBelow (rb0.sp - 0x170#64) cap ∗
        ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (rb0.sp - 0x140#64) 16 ∗
        ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
        envRest ∗ ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
        localeCachePtsTo head nodes ∗ Pmal)
      (fun rb1 hx19_1 hx20_1 hx3_1 hx22_1 hsp1 hcs1 => by
        have hx19' : rb1.x19 = BitVec.ofNat 64 (localeScanLen s) := hx19_1
        have hx3' : rb1.x3 = BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8) := hx3_1
        have hx22' : rb1.x22 = cat.zeroExtend 64 := hx22_1
        have hsp1' : rb1.sp = rb0.sp - 0x170#64 := hsp1
        have hrb1 : rb1 = { rb1 with
            x3 := BitVec.zeroExtend 64 ((s ++ [0#8]).getD 0 0#8),
            x19 := BitVec.ofNat 64 (localeScanLen s), x20 := srcPtr,
            x22 := cat.zeroExtend 64, sp := rb0.sp - 0x170#64 } := by
          cases rb1; simp only [MachineRegs.mk.injEq, true_and, and_true]
          exact ⟨hx3', hx19', hx20_1, hx22', hsp1'⟩
        rw [hrb1]
        have hcsBase : CalleeSavedPreserved rb0 { rb1 with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x29 := rb0.x29, sp := rb0.sp } :=
          { x23_eq := hcs1.x23_eq.trans hcs0.x23_eq, x24_eq := hcs1.x24_eq.trans hcs0.x24_eq,
            x25_eq := hcs1.x25_eq.trans hcs0.x25_eq, x26_eq := hcs1.x26_eq.trans hcs0.x26_eq,
            x27_eq := hcs1.x27_eq.trans hcs0.x27_eq, x28_eq := hcs1.x28_eq.trans hcs0.x28_eq,
            d8_eq := hcs1.d8_eq.trans hcs0.d8_eq, d9_eq := hcs1.d9_eq.trans hcs0.d9_eq,
            d10_eq := hcs1.d10_eq.trans hcs0.d10_eq, d11_eq := hcs1.d11_eq.trans hcs0.d11_eq,
            d12_eq := hcs1.d12_eq.trans hcs0.d12_eq, d13_eq := hcs1.d13_eq.trans hcs0.d13_eq,
            d14_eq := hcs1.d14_eq.trans hcs0.d14_eq, d15_eq := hcs1.d15_eq.trans hcs0.d15_eq }
        sym_steps 1
        sym_branch hDot
        · -- s[0] == '.' -> fallback to "C.UTF-8" at +0100
          have hdot8 : s.getD 0 0#8 = 0x2e#8 := by
            have h1 := of_decide_eq_true hDot
            rw [← cstr_head_append hne]; bv_omega
          have hNormUtf8 : localeNormalizeName s = strBytesCDotUtf8 := by
            rw [localeNormalizeName, hdot8]; simp
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFallUtf8 rbF hNormUtf8 rfl rfl
              { x23_eq := hcsBase.x23_eq, x24_eq := hcsBase.x24_eq, x25_eq := hcsBase.x25_eq,
                x26_eq := hcsBase.x26_eq, x27_eq := hcsBase.x27_eq, x28_eq := hcsBase.x28_eq,
                d8_eq := hcsBase.d8_eq, d9_eq := hcsBase.d9_eq, d10_eq := hcsBase.d10_eq,
                d11_eq := hcsBase.d11_eq, d12_eq := hcsBase.d12_eq, d13_eq := hcsBase.d13_eq,
                d14_eq := hcsBase.d14_eq, d15_eq := hcsBase.d15_eq })
        · -- s[0] ≠ '.': read [x20, x19]
          have hndot8 : s.getD 0 0#8 ≠ 0x2e#8 := by
            intro h; apply of_decide_eq_false hDot
            rw [cstr_head_append hne, h]; decide
          have ⟨hle23, hleS⟩ := localeScanFrom_le s 0 (by omega) (by omega) h0
          have hlenScan : localeScanLen s < (s ++ [0#8] ++ sTail).length := by
            unfold localeScanLen; simp; omega
          sep_rw [ptsTo_read_byte_at (p := srcPtr) (dq := dqSrc) (bs := s ++ [0#8] ++ sTail) hlenScan]
          sym_steps 1
          refine reaches_unfocus_ro_byte (base := srcPtr) (dq := dqSrc) (fullBs := s ++ [0#8] ++ sTail)
            (off := localeScanLen s) rfl (readSlice_byte_eq_getD hlenScan) (by sep_perm) ?_
          rw [read_cstr_byte (by unfold localeScanLen; exact hleS)]
          sym_branch hNonNul
          · -- [x20, x19] ≠ 0 -> fallback to "C.UTF-8" at +0100
            have hne0 : (s ++ [0#8]).getD (localeScanLen s) 0#8 ≠ 0#8 := by
              intro h; apply bne_iff_ne.mp hNonNul; rw [h]; decide
            have hNormUtf8 : localeNormalizeName s = strBytesCDotUtf8 := by
              rw [localeNormalizeName, bne_iff_ne.mpr hne0]; simp
            sym_bind_regs rbF
            exact Reaches.mono_pre (by sep_perm)
              (hFallUtf8 rbF hNormUtf8 rfl rfl
                { x23_eq := hcsBase.x23_eq, x24_eq := hcsBase.x24_eq, x25_eq := hcsBase.x25_eq,
                  x26_eq := hcsBase.x26_eq, x27_eq := hcsBase.x27_eq, x28_eq := hcsBase.x28_eq,
                  d8_eq := hcsBase.d8_eq, d9_eq := hcsBase.d9_eq, d10_eq := hcsBase.d10_eq,
                  d11_eq := hcsBase.d11_eq, d12_eq := hcsBase.d12_eq, d13_eq := hcsBase.d13_eq,
                  d14_eq := hcsBase.d14_eq, d15_eq := hcsBase.d15_eq })
          · -- [x20, x19] = 0 -> localeScanLen s = s.length ≤ 23, localeNormalizeName s = s!
            have hnul : (s ++ [0#8]).getD (localeScanLen s) 0#8 = 0#8 := by
              have h1 := bne_eq_false_iff_eq.mp hNonNul; bv_omega
            have ⟨hlenEq, hlen23⟩ := localeScanLen_eq_len_of_nul h0 hnul
            have hNormS : localeNormalizeName s = s := by
              rw [localeNormalizeName, beq_eq_false_iff_ne.mpr hndot8, hnul]; rfl
            -- Local continuation at +0108 (s ≠ "C", x1 = pageOf off0Atom)
            have hCmpNonC : ∀ (rbC : MachineRegs) (hneC : s ≠ strBytesC)
                (hx1C : rbC.x1 = Obj.pageOf (pl.atomAddr get_locale_str1_8_off0AtomId))
                (hx19C : rbC.x19 = BitVec.ofNat 64 s.length)
                (hx20C : rbC.x20 = srcPtr) (hx22C : rbC.x22 = cat.zeroExtend 64)
                (hspC : rbC.sp = rb0.sp - 0x170#64)
                (hcsC : CalleeSavedPreserved rb0 { rbC with
                  x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                  x29 := rb0.x29, sp := rb0.sp }),
                Reaches onExit (pl.atomAddr get_localeAtom.id + 0x108#64)
                  (CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl ∗ ctxDeps ∗ regsOwn rbC ∗
                    StackBelow (rb0.sp - 0x170#64) cap ∗
                    ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                    ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                    ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
                    ptsToUninit (rb0.sp - 0x140#64) 16 ∗
                    ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
                    ptsTo srcPtr dqSrc (s ++ [0#8] ++ sTail) ∗ envRest ∗
                    ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                    ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
                    localeCachePtsTo head nodes ∗ Pmal)
                  fun pc' =>
                    ⌜pc' = rb0.x30⌝ ∗
                    sepExists fun rb' =>
                      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                      regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
                      (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                        ⌜GetLocaleOutcome pl cat (localeNormalizeName s) nodes newNodes rb'.x0⌝ ∗
                        ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                        localeCachePtsTo newHead newNodes ∗
                        (if localeNormalizeName s = strBytesC ∨ localeNormalizeName s = strBytesPosix ∨
                            localeNormalizeName s = strBytesCDotUtf8 ∨
                            (localeCacheFind (localeNormalizeName s) nodes).isSome
                          then Pmal
                          else sepExists fun mRes : BitVec 64 =>
                            ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName s) :: nodes)⌝ ∗
                            Qmal mRes)) ∗
                      cstrPtsTo valPtr dqVal val valTail ∗
                      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] :=
              fun rbC hneC hx1C hx19C hx20C hx22C hspC hcsC => by
                have hrbC : rbC = { rbC with
                    x1 := Obj.pageOf (pl.atomAddr get_locale_str1_8_off0AtomId),
                    x19 := BitVec.ofNat 64 s.length, x20 := srcPtr,
                    x22 := cat.zeroExtend 64, sp := rb0.sp - 0x170#64 } := by
                  cases rbC; simp only [MachineRegs.mk.injEq, true_and, and_true]
                  exact ⟨hx1C, hx19C, hx20C, hx22C, hspC⟩
                rw [hrbC]
                sep_apply hrepackSrc
                sep_apply (rodata_c_dot_utf8_cstr pl)
                sym_steps
                have hpage0 : Add.add (Obj.pageOf (pl.atomAddr get_locale_str1_8_off0AtomId))
                    (Obj.lo12Of (pl.atomAddr get_locale_str1_8_off0AtomId)) =
                    pl.atomAddr get_locale_str1_8_off0Atom.id := Pure.pageOf_add_lo12Of _
                rw [hpage0]
                sym_call (hStrcmp srcPtr (pl.atomAddr get_locale_str1_8_off0Atom.id)
                  dqSrc .discarded s strBytesCDotUtf8 sTail [])
                sym_open_inv as ⟨hcmp1⟩
                have hcs1' : CalleeSavedPreserved _ rb_ret := hcs
                sym_branch hNeUtf8
                · -- s ≠ "C.UTF-8": compare with "POSIX" at +0134
                  have hneUtf8 : s ≠ strBytesCDotUtf8 := by
                    intro heq; subst heq
                    have h0c : bytesCmp strBytesCDotUtf8 strBytesCDotUtf8 = 0#32 := by decide
                    apply bne_iff_ne.mp hNeUtf8; rw [hcmp1, h0c]; decide
                  sep_apply (rodata_posix_cstr pl)
                  sym_steps
                  have hpage18 : Add.add (Obj.pageOf (pl.atomAddr get_locale_str1_8_off18AtomId))
                      (Obj.lo12Of (pl.atomAddr get_locale_str1_8_off18AtomId)) =
                      pl.atomAddr get_locale_str1_8_off18Atom.id := Pure.pageOf_add_lo12Of _
                  rw [hpage18]
                  sym_call (hStrcmp srcPtr (pl.atomAddr get_locale_str1_8_off18Atom.id)
                    dqSrc .discarded s strBytesPosix sTail [])
                  sym_open_inv as ⟨hcmp2⟩
                  have hcs2' : CalleeSavedPreserved _ rb_ret := hcs
                  sym_branch hEqPosix
                  · -- s == "POSIX": jump to +0118
                    have hzero : bytesCmp s strBytesPosix = 0#32 := by
                      have h1 := of_decide_eq_true hEqPosix; rw [hcmp2] at h1
                      have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (bytesCmp s strBytesPosix)) = 0#32 := h1
                      simpa [BitVec.truncate, BitVec.zeroExtend] using h2
                    have hsPosix : s = strBytesPosix := (bytesCmp_eq_zero_iff h0 (by decide)).mp hzero
                    sep_apply hUnfocus
                    sym_bind_regs rbM
                    exact Reaches.mono_pre (by dsimp only [envBundle]; sep_perm)
                      (hMatchStd rbM srcPtr dqSrc s sTail (Or.inr hsPosix) hNormS rfl rfl rfl
                        { x23_eq := hcsC.x23_eq, x24_eq := hcsC.x24_eq, x25_eq := hcsC.x25_eq,
                          x26_eq := hcsC.x26_eq, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
                          d8_eq := hcs2'.d8_eq.trans (hcs1'.d8_eq.trans hcsC.d8_eq),
                          d9_eq := hcs2'.d9_eq.trans (hcs1'.d9_eq.trans hcsC.d9_eq),
                          d10_eq := hcs2'.d10_eq.trans (hcs1'.d10_eq.trans hcsC.d10_eq),
                          d11_eq := hcs2'.d11_eq.trans (hcs1'.d11_eq.trans hcsC.d11_eq),
                          d12_eq := hcs2'.d12_eq.trans (hcs1'.d12_eq.trans hcsC.d12_eq),
                          d13_eq := hcs2'.d13_eq.trans (hcs1'.d13_eq.trans hcsC.d13_eq),
                          d14_eq := hcs2'.d14_eq.trans (hcs1'.d14_eq.trans hcsC.d14_eq),
                          d15_eq := hcs2'.d15_eq.trans (hcs1'.d15_eq.trans hcsC.d15_eq) }
                        (localeGetRodataCtx pl ∗ ctxDeps ∗
                          cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [] ∗
                          cstrPtsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded strBytesPosix [])
                        (envRest ∗ (localeGetRodataCtx pl ∗ ctxDeps ∗
                          cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [] ∗
                          cstrPtsTo (pl.atomAddr get_locale_str1_8_off18Atom.id) .discarded strBytesPosix []))
                        (Entails.trans (sepConj_mono hFocus (Entails.refl _)) (by sep_perm))
                        (Entails.trans (by sep_perm) (sepConj_mono hUnfocus (Entails.refl _))))
                  · -- s ≠ "POSIX": fall through to custom path +0148!
                    have hnePosix : s ≠ strBytesPosix := by
                      intro heq; subst heq
                      have h0c : bytesCmp strBytesPosix strBytesPosix = 0#32 := by decide
                      apply of_decide_eq_false hEqPosix; rw [hcmp2, h0c]; decide
                    sep_apply hUnfocus
                    sym_bind_regs rbCust
                    rw [hNormS]
                    exact Reaches.mono_pre (by unfold localeGetCodeCtx; sep_frame)
                      (get_locale_custom_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat hcat
                        hcUtf8_0 hcUtf8_neg dqVal dqEnvPtr dqArr dqStr dqSec valPtr val valTail
                        envp entries hNoLocpath secByte head nodes srcPtr dqSrc s sTail h0 hlen23
                        hneC hnePosix hneUtf8 malStk Pmal Qmal
                        (fun hMiss => hMalloc48 (by rw [hNormS]; exact ⟨hneC, hnePosix, hneUtf8, hMiss⟩))
                        rb0 rbCust hsp0 rfl hsp_bd
                        { x23_eq := hcsC.x23_eq, x24_eq := hcsC.x24_eq, x25_eq := hcsC.x25_eq,
                          x26_eq := hcsC.x26_eq, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
                          d8_eq := hcs2'.d8_eq.trans (hcs1'.d8_eq.trans hcsC.d8_eq),
                          d9_eq := hcs2'.d9_eq.trans (hcs1'.d9_eq.trans hcsC.d9_eq),
                          d10_eq := hcs2'.d10_eq.trans (hcs1'.d10_eq.trans hcsC.d10_eq),
                          d11_eq := hcs2'.d11_eq.trans (hcs1'.d11_eq.trans hcsC.d11_eq),
                          d12_eq := hcs2'.d12_eq.trans (hcs1'.d12_eq.trans hcsC.d12_eq),
                          d13_eq := hcs2'.d13_eq.trans (hcs1'.d13_eq.trans hcsC.d13_eq),
                          d14_eq := hcs2'.d14_eq.trans (hcs1'.d14_eq.trans hcsC.d14_eq),
                          d15_eq := hcs2'.d15_eq.trans (hcs1'.d15_eq.trans hcsC.d15_eq) }
                        rfl rfl rfl cap hcap envRest hFocus hUnfocus)
                · -- s == "C.UTF-8": fall into +0118
                  have hzero : bytesCmp s strBytesCDotUtf8 = 0#32 := by
                    have h1 := bne_eq_false_iff_eq.mp hNeUtf8; rw [hcmp1] at h1
                    have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (bytesCmp s strBytesCDotUtf8)) = 0#32 := h1
                    simpa [BitVec.truncate, BitVec.zeroExtend] using h2
                  have hsUtf8 : s = strBytesCDotUtf8 := (bytesCmp_eq_zero_iff h0 (by decide)).mp hzero
                  sep_apply hUnfocus
                  sym_bind_regs rbM
                  exact Reaches.mono_pre (by dsimp only [envBundle]; sep_perm)
                    (hMatchStd rbM srcPtr dqSrc s sTail (Or.inl hsUtf8) hNormS rfl rfl rfl
                      { x23_eq := hcsC.x23_eq, x24_eq := hcsC.x24_eq, x25_eq := hcsC.x25_eq,
                        x26_eq := hcsC.x26_eq, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
                        d8_eq := hcs1'.d8_eq.trans hcsC.d8_eq, d9_eq := hcs1'.d9_eq.trans hcsC.d9_eq,
                        d10_eq := hcs1'.d10_eq.trans hcsC.d10_eq, d11_eq := hcs1'.d11_eq.trans hcsC.d11_eq,
                        d12_eq := hcs1'.d12_eq.trans hcsC.d12_eq, d13_eq := hcs1'.d13_eq.trans hcsC.d13_eq,
                        d14_eq := hcs1'.d14_eq.trans hcsC.d14_eq, d15_eq := hcs1'.d15_eq.trans hcsC.d15_eq }
                      (localeGetRodataCtx pl ∗ ctxDeps ∗
                        cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 [])
                      (envRest ∗ (localeGetRodataCtx pl ∗ ctxDeps ∗
                        cstrPtsTo (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded strBytesCDotUtf8 []))
                      (Entails.trans (sepConj_mono hFocus (Entails.refl _)) (by sep_perm))
                      (Entails.trans (by sep_perm) (sepConj_mono hUnfocus (Entails.refl _))))
            -- Back at +00d4: cmp w3, #'C'; adrp x1, off0; b.ne 0x108
            sym_steps 2
            sym_branch hNeC0
            · have hneC0 : (s ++ [0#8]).getD 0 0#8 ≠ 0x43#8 := by
                intro h; apply bne_iff_ne.mp hNeC0; rw [h]; decide
              sym_bind_regs rbC
              exact Reaches.mono_pre (by sep_perm)
                (hCmpNonC rbC (cstr_ne_C_of_head_ne hneC0) rfl (by rw [← hlenEq]) rfl rfl rfl
                  { x23_eq := hcsBase.x23_eq, x24_eq := hcsBase.x24_eq, x25_eq := hcsBase.x25_eq,
                    x26_eq := hcsBase.x26_eq, x27_eq := hcsBase.x27_eq, x28_eq := hcsBase.x28_eq,
                    d8_eq := hcsBase.d8_eq, d9_eq := hcsBase.d9_eq, d10_eq := hcsBase.d10_eq,
                    d11_eq := hcsBase.d11_eq, d12_eq := hcsBase.d12_eq, d13_eq := hcsBase.d13_eq,
                    d14_eq := hcsBase.d14_eq, d15_eq := hcsBase.d15_eq })
            · have heqC0 : (s ++ [0#8]).getD 0 0#8 = 0x43#8 := by
                have h1 := bne_eq_false_iff_eq.mp hNeC0; bv_omega
              have hlen1 : 1 < (s ++ [0#8] ++ sTail).length := by
                cases s with
                | nil => exact absurd rfl hne
                | cons _ _ => simp; omega
              sep_rw [ptsTo_read_byte_at (p := srcPtr) (dq := dqSrc) (bs := s ++ [0#8] ++ sTail) hlen1]
              sym_steps 1
              refine reaches_unfocus_ro_byte (base := srcPtr) (dq := dqSrc) (fullBs := s ++ [0#8] ++ sTail)
                (off := 1) rfl (readSlice_byte_eq_getD hlen1) (by sep_perm) ?_
              rw [read_cstr_byte (by cases s with | nil => exact absurd rfl hne | cons _ _ => simp)]
              sym_branch hNeC1
              · have hneC1 : (s ++ [0#8]).getD 1 0#8 ≠ 0#8 := by
                  intro h; apply bne_iff_ne.mp hNeC1; rw [h]; decide
                have hneC : s ≠ strBytesC := fun h => hneC1 ((cstr_eq_C_iff h0 heqC0).mpr h)
                sym_bind_regs rbC
                exact Reaches.mono_pre (by sep_perm)
                  (hCmpNonC rbC hneC rfl (by rw [← hlenEq]) rfl rfl rfl
                    { x23_eq := hcsBase.x23_eq, x24_eq := hcsBase.x24_eq, x25_eq := hcsBase.x25_eq,
                      x26_eq := hcsBase.x26_eq, x27_eq := hcsBase.x27_eq, x28_eq := hcsBase.x28_eq,
                      d8_eq := hcsBase.d8_eq, d9_eq := hcsBase.d9_eq, d10_eq := hcsBase.d10_eq,
                      d11_eq := hcsBase.d11_eq, d12_eq := hcsBase.d12_eq, d13_eq := hcsBase.d13_eq,
                      d14_eq := hcsBase.d14_eq, d15_eq := hcsBase.d15_eq })
              · have heqC1 : (s ++ [0#8]).getD 1 0#8 = 0#8 := by
                  have h1 := bne_eq_false_iff_eq.mp hNeC1; bv_omega
                have hsC : s = strBytesC := (cstr_eq_C_iff h0 heqC0).mp heqC1
                sep_apply hrepackSrc
                sep_apply hUnfocus
                sym_steps 1
                sym_bind_regs rbE
                have hOut : GetLocaleOutcome pl cat (localeNormalizeName s) nodes nodes 0#64 := by
                  rw [hNormS, hsC]; simp [GetLocaleOutcome]
                exact Reaches.mono_pre (by dsimp only [envBundle]; sep_perm)
                  (hFastEpi rbE 0#64 (Or.inl (by rw [hNormS, hsC])) hOut rfl rfl
                    { x23_eq := hcsBase.x23_eq, x24_eq := hcsBase.x24_eq, x25_eq := hcsBase.x25_eq,
                      x26_eq := hcsBase.x26_eq, x27_eq := hcsBase.x27_eq, x28_eq := hcsBase.x28_eq,
                      d8_eq := hcsBase.d8_eq, d9_eq := hcsBase.d9_eq, d10_eq := hcsBase.d10_eq,
                      d11_eq := hcsBase.d11_eq, d12_eq := hcsBase.d12_eq, d13_eq := hcsBase.d13_eq,
                      d14_eq := hcsBase.d14_eq, d15_eq := hcsBase.d15_eq }
                    (localeGetRodataCtx pl ∗ ctxDeps)) ))

/-- Top-level `AbiCallOk` proof for `__get_locale(cat, val)`. -/
private theorem get_locale_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 :
      let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm nodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal)) :
    AbiCallOk onExit (pl.symAddr "__get_locale") (localeGetCodeCtx pl ∗ ctxDeps)
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal) := by
  have hSym := hPl.1
  have hVenEnv1 := hPl.2.1
  have hVenEnv2 := hPl.2.2.1
  have hVenEnv3 := hPl.2.2.2.1
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  rw [hSym]
  dsimp only [getLocaleSpec]
  sym_open_inv as ⟨hcat0, hcat, hx1, hNoLocpath, hcUtf8_0, hcUtf8_neg⟩
  let cap := max 80 malStk
  have hcap' : max 80 malStk ≤ cap := Nat.le_refl _
  have hrb0 : rb0 = { rb0 with x1 := valPtr } := by cases rb0; simp_all
  have hcat_ext : BitVec.zeroExtend 64 (rb0.x0.truncate 32) = cat.zeroExtend 64 := by rw [hcat0]
  unfold localeGetCodeCtx
  sym_stack_alloc 0x170
  have hstkComm : 0x170 + max 80 malStk = cap + 0x170 := Nat.add_comm _ _
  rw [hstkComm]
  have hsp_bd : 0x170 ≤ rb0.sp.toNat := hsp_bound
  have hsp16 : (rb0.sp - 0x170#64).toNat % 16 = 0 := sp_sub_170_mod16 hsp0 hsp_bd
  -- Split frame: [0..16), [16..32), [32..48), [48..64), [64..368)
  stack_frame split (rb0.sp - 0x170#64) [16, 16, 16, 16, 0x130]
  sym_steps 6
  rw [hcat0, mov32_zext32, hx1]
  -- Check byte 0 of valPtr
  sep_apply (open_cstrPtsTo valPtr dqVal val valTail)
  sym_open_inv as ⟨hval0, hvalBd⟩
  have hlenVal : 0 < (val ++ [0#8] ++ valTail).length := by simp; omega
  sep_rw [ptsTo_read_byte_at (p := valPtr) (dq := dqVal) (bs := val ++ [0#8] ++ valTail) hlenVal]
  sym_steps 1
  refine reaches_unfocus_ro_byte (base := valPtr) (dq := dqVal) (fullBs := val ++ [0#8] ++ valTail)
    (off := 0) rfl (readSlice_byte_eq_getD hlenVal) (by sep_perm) ?_
  have hrepackVal : ptsTo valPtr dqVal (val ++ [0#8] ++ valTail) ⊢ cstrPtsTo valPtr dqVal val valTail := by
    unfold cstrPtsTo; sep_frame
  sep_apply hrepackVal
  rw [read_cstr_byte (by omega : 0 ≤ val.length)]
  sym_branch hValZ
  · -- val = "": fall into +0048 getenv cascade
    have hvalNil : val = [] := (cstr_head_eq_zero_iff hval0).mp (by
      have h1 := of_decide_eq_true hValZ; bv_omega)
    -- Helper: dispatch fallback `"C.UTF-8"` at `+0020` when `localeSelectRaw = strBytesCDotUtf8`
    have hJumpUtf8 : ∀ (rbU : MachineRegs)
        (hSel : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8)
        (hspU : rbU.sp = rb0.sp - 0x170#64)
        (hx3U : rbU.x3 = 0x43#64)
        (hx20U : rbU.x20 = pl.atomAddr get_locale_str1_8_off0Atom.id)
        (hx22U : rbU.x22 = cat.zeroExtend 64)
        (hcsU : CalleeSavedPreserved rb0 { rbU with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp })
        (Pextra : SepProp) [SepPersistent Pextra],
        Reaches onExit (pl.atomAddr get_localeAtom.id + 0x20#64)
          (CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl ∗ ctxDeps ∗ regsOwn rbU ∗
            StackBelow (rb0.sp - 0x170#64) cap ∗
            ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x140#64) 16 ∗
            ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
            cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
            localeCachePtsTo head nodes ∗ Pmal ∗ Pextra)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
              (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                ⌜GetLocaleOutcome pl cat (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
                  nodes newNodes rb'.x0⌝ ∗
                cstrPtsTo valPtr dqVal val valTail ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                localeCachePtsTo newHead newNodes ∗
                (if localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesC ∨
                    localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesPosix ∨
                    localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesCDotUtf8 ∨
                    (localeCacheFind (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes).isSome
                  then Pmal
                  else sepExists fun mRes : BitVec 64 =>
                    ⌜(mRes = 0#64 → newNodes = nodes) ∧
                      (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) :: nodes)⌝ ∗
                    Qmal mRes)) :=
      fun rbU hSel hspU hx3U hx20U hx22U hcsU Pextra _ => by
        rw [hSel]
        refine Reaches.mono_pre (by unfold localeGetCodeCtx; sep_frame)
          (Reaches.mono_post (fun pc' => by
            refine pure_sepConj_elim_left fun hpc => ?_
            refine sepExists_elim fun rb' => ?_
            refine pure_sepConj_elim_left fun hcs' => ?_
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
            refine Entails.trans ?_ (sepExists_intro _ rb')
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
            exact repack_dispatch_post (regsOwn rb') (StackBelow rb0.sp (cap + 0x170))
              (cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte]) _ _ (fun _ _ => by sep_perm)
            )
            (get_locale_dispatch_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat hcat hcUtf8_0 hcUtf8_neg
              dqVal dqEnvPtr dqArr dqStr dqSec valPtr val valTail envp entries hNoLocpath
              secByte head nodes (pl.atomAddr get_locale_str1_8_off0Atom.id) .discarded
              strBytesCDotUtf8 [] (by decide) (by decide) malStk Pmal Qmal
              (fun h => hMalloc48 (by rw [hSel]; exact h))
              rb0 rbU hsp0 hspU hsp_bd hcsU (by rw [hx3U]; decide) hx20U hx22U cap hcap'
              (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries))
              (Entails.trans (sepConj_mono (rodata_c_dot_utf8_cstr pl) (Entails.refl _)) (by sep_perm))
              (by sep_frame)))
    -- Step 1: getenv("LC_ALL") at +0048
    have hExtAll : localeGetRodataCtx pl ⊢
        localeGetRodataCtx pl ∗
        sepExists fun padAll : List (BitVec 8) =>
          cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll := by
      refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
      refine sepConj_mono (Entails.refl _) ?_
      unfold localeGetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
    have hExtLang : localeGetRodataCtx pl ⊢
        localeGetRodataCtx pl ∗
        sepExists fun padLang : List (BitVec 8) =>
          cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded strBytesLang padLang := by
      refine Entails.trans (by sep_perm : _ ⊢ localeGetRodataCtx pl ∗ localeGetRodataCtx pl) ?_
      refine sepConj_mono (Entails.refl _) ?_
      unfold localeGetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
    -- Helper for dispatching an extracted env string `(vp, vb)` at `+0020`
    have hDispatchEnv : ∀ (rbD : MachineRegs) (envName : List (BitVec 8)) (vp : BitVec 64) (vb : List (BitVec 8))
        (henvNZ : envp ≠ 0#64) (hLook : envLookupVal envName entries = some (vp, vb))
        (hvbNe : vb ≠ []) (hvb0 : 0#8 ∉ vb)
        (hSel : localeSelectRaw cat.toNat val envp entries = vb)
        (hspD : rbD.sp = rb0.sp - 0x170#64)
        (hx3D : rbD.x3 = BitVec.zeroExtend 64 ((vb ++ [0#8]).getD 0 0#8))
        (hx20D : rbD.x20 = vp) (hx22D : rbD.x22 = cat.zeroExtend 64)
        (hcsD : CalleeSavedPreserved rb0 { rbD with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp })
        (Pextra : SepProp) [SepPersistent Pextra],
        Reaches onExit (pl.atomAddr get_localeAtom.id + 0x20#64)
          (CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl ∗ ctxDeps ∗ regsOwn rbD ∗
            StackBelow (rb0.sp - 0x170#64) cap ∗
            ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x140#64) 16 ∗
            ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
            cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
            localeCachePtsTo head nodes ∗ Pmal ∗ Pextra)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
              (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                ⌜GetLocaleOutcome pl cat (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
                  nodes newNodes rb'.x0⌝ ∗
                cstrPtsTo valPtr dqVal val valTail ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                localeCachePtsTo newHead newNodes ∗
                (if localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesC ∨
                    localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesPosix ∨
                    localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesCDotUtf8 ∨
                    (localeCacheFind (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes).isSome
                  then Pmal
                  else sepExists fun mRes : BitVec 64 =>
                    ⌜(mRes = 0#64 → newNodes = nodes) ∧
                      (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) :: nodes)⌝ ∗
                    Qmal mRes)) :=
      fun rbD envName vp vb henvNZ hLook hvbNe hvb0 hSel hspD hx3D hx20D hx22D hcsD Pextra _ => by
        rcases envStringsPtsTo_extract dqStr envName entries hLook with ⟨Rstr, hExF, hExU⟩
        rw [hSel]
        have hF : (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) ⊢
            cstrPtsTo vp dqStr vb [] ∗
            (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
              ptsTo envp dqArr (envPtrsBytes entries) ∗ Rstr) := by
          simp only [henvNZ, ↓reduceIte, envArrayPtsTo]
          refine Entails.trans (by sep_perm : _ ⊢ envStringsPtsTo dqStr entries ∗
            (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
              ptsTo envp dqArr (envPtrsBytes entries))) ?_
          refine Entails.trans (sepConj_mono hExF (Entails.refl _)) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜vp ≠ 0#64⌝ ∗ _) (pure_sepConj_elim_left fun _ => by sep_perm)
        have hU : (cstrPtsTo vp dqStr vb [] ∗
            (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
              ptsTo envp dqArr (envPtrsBytes entries) ∗ Rstr)) ⊢
            (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗
              ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) := by
          simp only [henvNZ, ↓reduceIte, envArrayPtsTo]
          refine Entails.trans (by sep_perm : _ ⊢ (cstrPtsTo vp dqStr vb [] ∗ Rstr) ∗
            (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
              ptsTo envp dqArr (envPtrsBytes entries))) ?_
          exact Entails.trans (sepConj_mono hExU (Entails.refl _)) (by sep_perm)
        refine Reaches.mono_pre (by unfold localeGetCodeCtx; sep_frame)
          (Reaches.mono_post (fun pc' => by
            refine pure_sepConj_elim_left fun hpc => ?_
            refine sepExists_elim fun rb' => ?_
            refine pure_sepConj_elim_left fun hcs' => ?_
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
            refine Entails.trans ?_ (sepExists_intro _ rb')
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
            exact repack_dispatch_post (regsOwn rb') (StackBelow rb0.sp (cap + 0x170))
              (cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte]) _ _ (fun _ _ => by sep_perm))
            (get_locale_dispatch_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat hcat hcUtf8_0 hcUtf8_neg
              dqVal dqEnvPtr dqArr dqStr dqSec valPtr val valTail envp entries hNoLocpath
              secByte head nodes vp dqStr vb [] hvb0 hvbNe malStk Pmal Qmal
              (fun h => hMalloc48 (by rw [hSel]; exact h))
              rb0 rbD hsp0 hspD hsp_bd hcsD hx3D hx20D hx22D cap hcap'
              (localeGetRodataCtx pl ∗ cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                ⌜envp.toNat + 8 * (entries.length + 1) ≤ 2 ^ 64⌝ ∗
                ptsTo envp dqArr (envPtrsBytes entries) ∗ Rstr)
              hF hU))
    -- Continue from +0064 (after LC_ALL missed/empty)
    have hAt64 : ∀ (rb64 : MachineRegs)
        (hMissAll : envp = 0#64 ∨ match envLookupVal strBytesLCAll entries with | none => True | some (_, v) => v = [])
        (hsp64 : rb64.sp = rb0.sp - 0x170#64) (hx22_64 : rb64.x22 = cat.zeroExtend 64)
        (hcs64 : CalleeSavedPreserved rb0 { rb64 with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp })
        (Pextra : SepProp) [SepPersistent Pextra],
        Reaches onExit (pl.atomAddr get_localeAtom.id + 0x64#64)
          (CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl ∗ ctxDeps ∗ regsOwn rb64 ∗
            StackBelow (rb0.sp - 0x170#64) cap ∗
            ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x140#64) 16 ∗
            ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
            cstrPtsTo valPtr dqVal val valTail ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
            localeCachePtsTo head nodes ∗ Pmal ∗ Pextra)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
              (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                ⌜GetLocaleOutcome pl cat (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
                  nodes newNodes rb'.x0⌝ ∗
                cstrPtsTo valPtr dqVal val valTail ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                localeCachePtsTo newHead newNodes ∗
                (if localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesC ∨
                    localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesPosix ∨
                    localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesCDotUtf8 ∨
                    (localeCacheFind (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes).isSome
                  then Pmal
                  else sepExists fun mRes : BitVec 64 =>
                    ⌜(mRes = 0#64 → newNodes = nodes) ∧
                      (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) :: nodes)⌝ ∗
                    Qmal mRes)) :=
      fun rb64 hMissAll hsp64 hx22_64 hcs64 Pextra _ => by
        -- Continue from +0088 (after LC_ALL and envvars[cat] both missed/empty)
        have hAt88 : ∀ (rb88 : MachineRegs)
            (hMissCat : envp = 0#64 ∨ match envLookupVal (localeEnvVarName cat.toNat) entries with
              | none => True | some (_, v) => v = [])
            (hsp88 : rb88.sp = rb0.sp - 0x170#64) (hx22_88 : rb88.x22 = cat.zeroExtend 64)
            (hcs88 : CalleeSavedPreserved rb0 { rb88 with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
              x29 := rb0.x29, sp := rb0.sp })
            (Pextra2 : SepProp) [SepPersistent Pextra2],
            Reaches onExit (pl.atomAddr get_localeAtom.id + 0x88#64)
              (CodeAtomLoaded get_localeAtom pl ∗ localeGetRodataCtx pl ∗ ctxDeps ∗ regsOwn rb88 ∗
                StackBelow (rb0.sp - 0x170#64) cap ∗
                ptsTo (rb0.sp - 0x170#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsTo (rb0.sp - 0x160#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                ptsTo (rb0.sp - 0x150#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
                ptsToUninit (rb0.sp - 0x140#64) 16 ∗
                ptsToUninit (rb0.sp - 0x130#64) 0x130 ∗
                cstrPtsTo valPtr dqVal val valTail ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
                localeCachePtsTo head nodes ∗ Pmal ∗ Pextra2)
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x170) ∗
                  (sepExists fun newHead : BitVec 64 => sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                    ⌜GetLocaleOutcome pl cat (localeNormalizeName (localeSelectRaw cat.toNat val envp entries))
                      nodes newNodes rb'.x0⌝ ∗
                    cstrPtsTo valPtr dqVal val valTail ∗
                    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                    ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                    ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                    localeCachePtsTo newHead newNodes ∗
                    (if localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesC ∨
                        localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesPosix ∨
                        localeNormalizeName (localeSelectRaw cat.toNat val envp entries) = strBytesCDotUtf8 ∨
                        (localeCacheFind (localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) nodes).isSome
                      then Pmal
                      else sepExists fun mRes : BitVec 64 =>
                        ⌜(mRes = 0#64 → newNodes = nodes) ∧
                          (mRes ≠ 0#64 → newNodes = (mRes, localeNormalizeName (localeSelectRaw cat.toNat val envp entries)) :: nodes)⌝ ∗
                        Qmal mRes)) :=
          fun rb88 hMissCat hsp88 hx22_88 hcs88 Pextra2 _ => by
            have hrb88 : rb88 = { rb88 with sp := rb0.sp - 0x170#64, x22 := cat.zeroExtend 64 } := by
              cases rb88; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_88, hsp88⟩
            rw [hrb88]
            sep_apply hExtLang
            sym_open_inv as ⟨padLang⟩
            sym_steps
            sym_call (hGetenv (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded
              dqEnvPtr dqArr dqStr strBytesLang padLang envp entries)
            sym_open_inv as ⟨hResLang⟩
            have hcsL : CalleeSavedPreserved _ rb_ret := hcs
            by_cases henv0 : envp = 0#64
            · have hr0 : rb_ret.x0 = 0#64 := by rw [hResLang]; simp [henv0]
              rw [hr0]
              sym_steps 6
              sym_bind_regs rbU
              have hSel : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 := by
                simp [localeSelectRaw, hvalNil, henv0]
              exact Reaches.mono_pre (by sep_perm)
                (hJumpUtf8 rbU hSel rfl rfl (Pure.pageOf_add_lo12Of _) rfl
                  { x23_eq := hcs88.x23_eq, x24_eq := hcs88.x24_eq, x25_eq := hcs88.x25_eq,
                    x26_eq := hcs88.x26_eq, x27_eq := hcs88.x27_eq, x28_eq := hcs88.x28_eq,
                    d8_eq := hcsL.d8_eq.trans hcs88.d8_eq, d9_eq := hcsL.d9_eq.trans hcs88.d9_eq,
                    d10_eq := hcsL.d10_eq.trans hcs88.d10_eq, d11_eq := hcsL.d11_eq.trans hcs88.d11_eq,
                    d12_eq := hcsL.d12_eq.trans hcs88.d12_eq, d13_eq := hcsL.d13_eq.trans hcs88.d13_eq,
                    d14_eq := hcsL.d14_eq.trans hcs88.d14_eq, d15_eq := hcsL.d15_eq.trans hcs88.d15_eq }
                  (Pextra2 ∗ cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded
                    strBytesLang padLang))
            · have hLangOk : ¬ (strBytesLang = [] ∨ 0x3d#8 ∈ strBytesLang) := by decide
              have hrEq : rb_ret.x0 = envLookup strBytesLang entries := by
                rw [hResLang]; simp [hLangOk, henv0]
              cases hLookL : envLookupVal strBytesLang entries with
              | none =>
                have hr0 : rb_ret.x0 = 0#64 := by rw [hrEq, envLookupVal_eq_none_iff _ _ hLookL]
                rw [hr0]
                sym_steps 6
                sym_bind_regs rbU
                have hSel : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 := by
                  simp only [localeSelectRaw, hvalNil, ne_eq, not_true_eq_false, ↓reduceIte, henv0, hLookL]
                  rcases hMissAll with h0' | hA
                  · exact absurd h0' henv0
                  · rcases hMissCat with h0' | hC
                    · exact absurd h0' henv0
                    · cases h1 : envLookupVal strBytesLCAll entries <;>
                      cases h2 : envLookupVal (localeEnvVarName cat.toNat) entries <;>
                      simp only [h1, h2] at hA hC ⊢ <;> simp [hA, hC]
                exact Reaches.mono_pre (by sep_perm)
                  (hJumpUtf8 rbU hSel rfl rfl (Pure.pageOf_add_lo12Of _) rfl
                    { x23_eq := hcs88.x23_eq, x24_eq := hcs88.x24_eq, x25_eq := hcs88.x25_eq,
                      x26_eq := hcs88.x26_eq, x27_eq := hcs88.x27_eq, x28_eq := hcs88.x28_eq,
                      d8_eq := hcsL.d8_eq.trans hcs88.d8_eq, d9_eq := hcsL.d9_eq.trans hcs88.d9_eq,
                      d10_eq := hcsL.d10_eq.trans hcs88.d10_eq, d11_eq := hcsL.d11_eq.trans hcs88.d11_eq,
                      d12_eq := hcsL.d12_eq.trans hcs88.d12_eq, d13_eq := hcsL.d13_eq.trans hcs88.d13_eq,
                      d14_eq := hcsL.d14_eq.trans hcs88.d14_eq, d15_eq := hcsL.d15_eq.trans hcs88.d15_eq }
                    (Pextra2 ∗ cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded
                      strBytesLang padLang))
              | some pair =>
                rcases pair with ⟨vp, vb⟩
                have hrVp : rb_ret.x0 = vp := by rw [hrEq, envLookupVal_some_addr _ _ hLookL]
                rw [hrVp]
                rcases envStringsPtsTo_extract dqStr strBytesLang entries hLookL with ⟨Rstr, hExF, hExU⟩
                sep_apply (open_envArray envp dqArr dqStr entries henv0)
                sym_open_inv as ⟨henvBd⟩
                sep_apply hExF
                sym_open_inv as ⟨hvpNZ⟩
                sep_apply (open_cstrPtsTo vp dqStr vb [])
                sym_open_inv as ⟨hvb0, hvbBd⟩
                have hlenVb : 0 < (vb ++ [0#8] ++ ([] : List (BitVec 8))).length := by simp
                sym_steps 1
                sym_branch hVpZ
                · exfalso; exact hvpNZ (of_decide_eq_true hVpZ)
                · sep_rw [ptsTo_read_byte_at (p := vp) (dq := dqStr) (bs := vb ++ [0#8] ++ []) hlenVb]
                  sym_steps 1
                  refine reaches_unfocus_ro_byte (base := vp) (dq := dqStr) (fullBs := vb ++ [0#8] ++ [])
                    (off := 0) rfl (readSlice_byte_eq_getD hlenVb) (by sep_perm) ?_
                  have hrepackVb : ptsTo vp dqStr (vb ++ [0#8] ++ []) ⊢ cstrPtsTo vp dqStr vb [] := by
                    unfold cstrPtsTo; sep_frame
                  sep_apply hrepackVb
                  sep_apply hExU
                  sep_apply (close_envArray envp dqArr dqStr entries henv0 henvBd)
                  sym_branch hVbNZ
                  · have hvbNe : vb ≠ [] := fun h => by
                      apply bne_iff_ne.mp hVbNZ; subst h; decide
                    have hSel : localeSelectRaw cat.toNat val envp entries = vb := by
                      simp only [localeSelectRaw, hvalNil, ne_eq, not_true_eq_false, ↓reduceIte, henv0, hLookL, hvbNe]
                      rcases hMissAll with h0' | hA
                      · exact absurd h0' henv0
                      · rcases hMissCat with h0' | hC
                        · exact absurd h0' henv0
                        · cases h1 : envLookupVal strBytesLCAll entries <;>
                          cases h2 : envLookupVal (localeEnvVarName cat.toNat) entries <;>
                          simp only [h1, h2] at hA hC ⊢ <;> simp [hA, hC]
                    sym_bind_regs rbD
                    exact Reaches.mono_pre (by sep_perm)
                      (hDispatchEnv rbD strBytesLang vp vb henv0 hLookL hvbNe hvb0 hSel rfl rfl rfl rfl
                        { x23_eq := hcs88.x23_eq, x24_eq := hcs88.x24_eq, x25_eq := hcs88.x25_eq,
                          x26_eq := hcs88.x26_eq, x27_eq := hcs88.x27_eq, x28_eq := hcs88.x28_eq,
                          d8_eq := hcsL.d8_eq.trans hcs88.d8_eq, d9_eq := hcsL.d9_eq.trans hcs88.d9_eq,
                          d10_eq := hcsL.d10_eq.trans hcs88.d10_eq, d11_eq := hcsL.d11_eq.trans hcs88.d11_eq,
                          d12_eq := hcsL.d12_eq.trans hcs88.d12_eq, d13_eq := hcsL.d13_eq.trans hcs88.d13_eq,
                          d14_eq := hcsL.d14_eq.trans hcs88.d14_eq, d15_eq := hcsL.d15_eq.trans hcs88.d15_eq }
                        (Pextra2 ∗ cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded
                          strBytesLang padLang))
                  · have hvbNil : vb = [] := (cstr_head_eq_zero_iff hvb0).mp (by
                      have h1 := bne_eq_false_iff_eq.mp hVbNZ; bv_omega)
                    sym_steps 4
                    sym_bind_regs rbU
                    have hSel : localeSelectRaw cat.toNat val envp entries = strBytesCDotUtf8 := by
                      simp only [localeSelectRaw, hvalNil, ne_eq, not_true_eq_false, ↓reduceIte, henv0, hLookL, hvbNil]
                      rcases hMissAll with h0' | hA
                      · exact absurd h0' henv0
                      · rcases hMissCat with h0' | hC
                        · exact absurd h0' henv0
                        · cases h1 : envLookupVal strBytesLCAll entries <;>
                          cases h2 : envLookupVal (localeEnvVarName cat.toNat) entries <;>
                          simp only [h1, h2] at hA hC ⊢ <;> simp [hA, hC]
                    exact Reaches.mono_pre (by sep_perm)
                      (hJumpUtf8 rbU hSel rfl rfl (Pure.pageOf_add_lo12Of _) rfl
                        { x23_eq := hcs88.x23_eq, x24_eq := hcs88.x24_eq, x25_eq := hcs88.x25_eq,
                          x26_eq := hcs88.x26_eq, x27_eq := hcs88.x27_eq, x28_eq := hcs88.x28_eq,
                          d8_eq := hcsL.d8_eq.trans hcs88.d8_eq, d9_eq := hcsL.d9_eq.trans hcs88.d9_eq,
                          d10_eq := hcsL.d10_eq.trans hcs88.d10_eq, d11_eq := hcsL.d11_eq.trans hcs88.d11_eq,
                          d12_eq := hcsL.d12_eq.trans hcs88.d12_eq, d13_eq := hcsL.d13_eq.trans hcs88.d13_eq,
                          d14_eq := hcsL.d14_eq.trans hcs88.d14_eq, d15_eq := hcsL.d15_eq.trans hcs88.d15_eq }
                        (Pextra2 ∗ cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off10Atom.id) .discarded
                          strBytesLang padLang))
        -- Body of hAt64: call getenv(envvars[cat])
        have hrb64 : rb64 = { rb64 with sp := rb0.sp - 0x170#64, x22 := cat.zeroExtend 64 } := by
          cases rb64; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_64, hsp64⟩
        rw [hrb64]
        sep_apply (rodata_envvar_extract pl cat hcat)
        sym_open_inv as ⟨padCat⟩
        sym_steps
        rw [smaddl_envvars_signext (pl.atomAddr envvarsAtomId) cat hcat]
        sym_call (hGetenv (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat)) .discarded
          dqEnvPtr dqArr dqStr (localeEnvVarName cat.toNat) padCat envp entries)
        sym_open_inv as ⟨hResCat⟩
        have hcsC : CalleeSavedPreserved _ rb_ret := hcs
        by_cases henv0 : envp = 0#64
        · have hr0 : rb_ret.x0 = 0#64 := by rw [hResCat]; simp [henv0]
          rw [hr0]
          sym_steps 2
          sym_bind_regs rb88
          exact Reaches.mono_pre (by sep_perm)
            (hAt88 rb88 (Or.inl henv0) rfl rfl
              { x23_eq := hcs64.x23_eq, x24_eq := hcs64.x24_eq, x25_eq := hcs64.x25_eq,
                x26_eq := hcs64.x26_eq, x27_eq := hcs64.x27_eq, x28_eq := hcs64.x28_eq,
                d8_eq := hcsC.d8_eq.trans hcs64.d8_eq, d9_eq := hcsC.d9_eq.trans hcs64.d9_eq,
                d10_eq := hcsC.d10_eq.trans hcs64.d10_eq, d11_eq := hcsC.d11_eq.trans hcs64.d11_eq,
                d12_eq := hcsC.d12_eq.trans hcs64.d12_eq, d13_eq := hcsC.d13_eq.trans hcs64.d13_eq,
                d14_eq := hcsC.d14_eq.trans hcs64.d14_eq, d15_eq := hcsC.d15_eq.trans hcs64.d15_eq }
              (Pextra ∗ cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat))
                .discarded (localeEnvVarName cat.toNat) padCat))
        · have hCatOk := envvar_nonempty_no_eq cat.toNat hcat
          have hrEq : rb_ret.x0 = envLookup (localeEnvVarName cat.toNat) entries := by
            rw [hResCat]; simp [hCatOk, henv0]
          cases hLookC : envLookupVal (localeEnvVarName cat.toNat) entries with
          | none =>
            have hr0 : rb_ret.x0 = 0#64 := by rw [hrEq, envLookupVal_eq_none_iff _ _ hLookC]
            rw [hr0]
            sym_steps 2
            sym_bind_regs rb88
            exact Reaches.mono_pre (by sep_perm)
              (hAt88 rb88 (Or.inr (by simp [hLookC])) rfl rfl
                { x23_eq := hcs64.x23_eq, x24_eq := hcs64.x24_eq, x25_eq := hcs64.x25_eq,
                  x26_eq := hcs64.x26_eq, x27_eq := hcs64.x27_eq, x28_eq := hcs64.x28_eq,
                  d8_eq := hcsC.d8_eq.trans hcs64.d8_eq, d9_eq := hcsC.d9_eq.trans hcs64.d9_eq,
                  d10_eq := hcsC.d10_eq.trans hcs64.d10_eq, d11_eq := hcsC.d11_eq.trans hcs64.d11_eq,
                  d12_eq := hcsC.d12_eq.trans hcs64.d12_eq, d13_eq := hcsC.d13_eq.trans hcs64.d13_eq,
                  d14_eq := hcsC.d14_eq.trans hcs64.d14_eq, d15_eq := hcsC.d15_eq.trans hcs64.d15_eq }
                (Pextra ∗ cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat))
                  .discarded (localeEnvVarName cat.toNat) padCat))
          | some pair =>
            rcases pair with ⟨vp, vb⟩
            have hrVp : rb_ret.x0 = vp := by rw [hrEq, envLookupVal_some_addr _ _ hLookC]
            rw [hrVp]
            rcases envStringsPtsTo_extract dqStr (localeEnvVarName cat.toNat) entries hLookC with ⟨Rstr, hExF, hExU⟩
            sep_apply (open_envArray envp dqArr dqStr entries henv0)
            sym_open_inv as ⟨henvBd⟩
            sep_apply hExF
            sym_open_inv as ⟨hvpNZ⟩
            sep_apply (open_cstrPtsTo vp dqStr vb [])
            sym_open_inv as ⟨hvb0, hvbBd⟩
            have hlenVb : 0 < (vb ++ [0#8] ++ ([] : List (BitVec 8))).length := by simp
            sym_steps 1
            sym_branch hVpZ
            · exfalso; exact hvpNZ (of_decide_eq_true hVpZ)
            · sep_rw [ptsTo_read_byte_at (p := vp) (dq := dqStr) (bs := vb ++ [0#8] ++ []) hlenVb]
              sym_steps 1
              refine reaches_unfocus_ro_byte (base := vp) (dq := dqStr) (fullBs := vb ++ [0#8] ++ [])
                (off := 0) rfl (readSlice_byte_eq_getD hlenVb) (by sep_perm) ?_
              have hrepackVb : ptsTo vp dqStr (vb ++ [0#8] ++ []) ⊢ cstrPtsTo vp dqStr vb [] := by
                unfold cstrPtsTo; sep_frame
              sep_apply hrepackVb
              sep_apply hExU
              sep_apply (close_envArray envp dqArr dqStr entries henv0 henvBd)
              sym_branch hVbNZ
              · have hvbNe : vb ≠ [] := fun h => by apply bne_iff_ne.mp hVbNZ; subst h; decide
                have hSel : localeSelectRaw cat.toNat val envp entries = vb := by
                  simp only [localeSelectRaw, hvalNil, ne_eq, not_true_eq_false, ↓reduceIte, henv0, hLookC, hvbNe]
                  rcases hMissAll with h0' | hA
                  · exact absurd h0' henv0
                  · cases h1 : envLookupVal strBytesLCAll entries <;> simp only [h1] at hA ⊢ <;> simp [hA]
                sym_bind_regs rbD
                exact Reaches.mono_pre (by sep_perm)
                  (hDispatchEnv rbD (localeEnvVarName cat.toNat) vp vb henv0 hLookC hvbNe hvb0 hSel rfl rfl rfl rfl
                    { x23_eq := hcs64.x23_eq, x24_eq := hcs64.x24_eq, x25_eq := hcs64.x25_eq,
                      x26_eq := hcs64.x26_eq, x27_eq := hcs64.x27_eq, x28_eq := hcs64.x28_eq,
                      d8_eq := hcsC.d8_eq.trans hcs64.d8_eq, d9_eq := hcsC.d9_eq.trans hcs64.d9_eq,
                      d10_eq := hcsC.d10_eq.trans hcs64.d10_eq, d11_eq := hcsC.d11_eq.trans hcs64.d11_eq,
                      d12_eq := hcsC.d12_eq.trans hcs64.d12_eq, d13_eq := hcsC.d13_eq.trans hcs64.d13_eq,
                      d14_eq := hcsC.d14_eq.trans hcs64.d14_eq, d15_eq := hcsC.d15_eq.trans hcs64.d15_eq }
                    (Pextra ∗ cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat))
                      .discarded (localeEnvVarName cat.toNat) padCat))
              · have hvbNil : vb = [] := (cstr_head_eq_zero_iff hvb0).mp (by
                  have h1 := bne_eq_false_iff_eq.mp hVbNZ; bv_omega)
                sym_bind_regs rb88
                exact Reaches.mono_pre (by sep_perm)
                  (hAt88 rb88 (Or.inr (by simp [hLookC, hvbNil])) rfl rfl
                    { x23_eq := hcs64.x23_eq, x24_eq := hcs64.x24_eq, x25_eq := hcs64.x25_eq,
                      x26_eq := hcs64.x26_eq, x27_eq := hcs64.x27_eq, x28_eq := hcs64.x28_eq,
                      d8_eq := hcsC.d8_eq.trans hcs64.d8_eq, d9_eq := hcsC.d9_eq.trans hcs64.d9_eq,
                      d10_eq := hcsC.d10_eq.trans hcs64.d10_eq, d11_eq := hcsC.d11_eq.trans hcs64.d11_eq,
                      d12_eq := hcsC.d12_eq.trans hcs64.d12_eq, d13_eq := hcsC.d13_eq.trans hcs64.d13_eq,
                      d14_eq := hcsC.d14_eq.trans hcs64.d14_eq, d15_eq := hcsC.d15_eq.trans hcs64.d15_eq }
                    (Pextra ∗ cstrPaddedPtsTo (pl.atomAddr envvarsAtom.id + BitVec.ofNat 64 (12 * cat.toNat))
                      .discarded (localeEnvVarName cat.toNat) padCat))
    -- Now call getenv("LC_ALL") at +0048
    sep_apply hExtAll
    sym_open_inv as ⟨padAll⟩
    sym_steps
    sym_call (hGetenv (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded
      dqEnvPtr dqArr dqStr strBytesLCAll padAll envp entries)
    sym_open_inv as ⟨hResAll⟩
    have hcsA : CalleeSavedPreserved _ rb_ret := hcs
    by_cases henv0 : envp = 0#64
    · have hr0 : rb_ret.x0 = 0#64 := by rw [hResAll]; simp [henv0]
      rw [hr0]
      sym_steps 2
      sym_bind_regs rb64
      exact Reaches.mono_pre (by sep_perm)
        (hAt64 rb64 (Or.inl henv0) rfl rfl
          { d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
            d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
          (cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll))
    · have hAllOk : ¬ (strBytesLCAll = [] ∨ 0x3d#8 ∈ strBytesLCAll) := by decide
      have hrEq : rb_ret.x0 = envLookup strBytesLCAll entries := by
        rw [hResAll]; simp [hAllOk, henv0]
      cases hLookA : envLookupVal strBytesLCAll entries with
      | none =>
        have hr0 : rb_ret.x0 = 0#64 := by rw [hrEq, envLookupVal_eq_none_iff _ _ hLookA]
        rw [hr0]
        sym_steps 2
        sym_bind_regs rb64
        exact Reaches.mono_pre (by sep_perm)
          (hAt64 rb64 (Or.inr (by simp [hLookA])) rfl rfl
            { d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
              d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
            (cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll))
      | some pair =>
        rcases pair with ⟨vp, vb⟩
        have hrVp : rb_ret.x0 = vp := by rw [hrEq, envLookupVal_some_addr _ _ hLookA]
        rw [hrVp]
        rcases envStringsPtsTo_extract dqStr strBytesLCAll entries hLookA with ⟨Rstr, hExF, hExU⟩
        sep_apply (open_envArray envp dqArr dqStr entries henv0)
        sym_open_inv as ⟨henvBd⟩
        sep_apply hExF
        sym_open_inv as ⟨hvpNZ⟩
        sep_apply (open_cstrPtsTo vp dqStr vb [])
        sym_open_inv as ⟨hvb0, hvbBd⟩
        have hlenVb : 0 < (vb ++ [0#8] ++ ([] : List (BitVec 8))).length := by simp
        sym_steps 1
        sym_branch hVpZ
        · exfalso; exact hvpNZ (of_decide_eq_true hVpZ)
        · sep_rw [ptsTo_read_byte_at (p := vp) (dq := dqStr) (bs := vb ++ [0#8] ++ []) hlenVb]
          sym_steps 1
          refine reaches_unfocus_ro_byte (base := vp) (dq := dqStr) (fullBs := vb ++ [0#8] ++ [])
            (off := 0) rfl (readSlice_byte_eq_getD hlenVb) (by sep_perm) ?_
          have hrepackVb : ptsTo vp dqStr (vb ++ [0#8] ++ []) ⊢ cstrPtsTo vp dqStr vb [] := by
            unfold cstrPtsTo; sep_frame
          sep_apply hrepackVb
          sep_apply hExU
          sep_apply (close_envArray envp dqArr dqStr entries henv0 henvBd)
          sym_branch hVbNZ
          · have hvbNe : vb ≠ [] := fun h => by apply bne_iff_ne.mp hVbNZ; subst h; decide
            have hSel : localeSelectRaw cat.toNat val envp entries = vb := by
              simp [localeSelectRaw, hvalNil, henv0, hLookA, hvbNe]
            sym_bind_regs rbD
            exact Reaches.mono_pre (by sep_perm)
              (hDispatchEnv rbD strBytesLCAll vp vb henv0 hLookA hvbNe hvb0 hSel rfl rfl rfl rfl
                { d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                  d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
                (cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll))
          · have hvbNil : vb = [] := (cstr_head_eq_zero_iff hvb0).mp (by
              have h1 := bne_eq_false_iff_eq.mp hVbNZ; bv_omega)
            sym_bind_regs rb64
            exact Reaches.mono_pre (by sep_perm)
              (hAt64 rb64 (Or.inr (by simp [hLookA, hvbNil])) rfl rfl
                { d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                  d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
                (cstrPaddedPtsTo (pl.atomAddr get_locale_str1_8_off8Atom.id) .discarded strBytesLCAll padAll))
  · -- val ≠ "": dispatch directly at +0020!
    have hvalNe : val ≠ [] := fun h => by apply of_decide_eq_false hValZ; subst h; decide
    have hSel : localeSelectRaw cat.toNat val envp entries = val := by simp [localeSelectRaw, hvalNe]
    rw [hSel]
    sym_bind_regs rbD
    refine Reaches.mono_pre (by unfold localeGetCodeCtx; sep_frame)
      (Reaches.mono_post (fun pc' => by
        refine pure_sepConj_elim_left fun hpc => ?_
        refine sepExists_elim fun rb' => ?_
        refine pure_sepConj_elim_left fun hcs' => ?_
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
        exact repack_dispatch_post (regsOwn rb') (StackBelow rb0.sp (cap + 0x170))
          (cstrPtsTo valPtr dqVal val valTail ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte]) _ _ (fun _ _ => by sep_perm))
        (get_locale_dispatch_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat hcat hcUtf8_0 hcUtf8_neg
          dqVal dqEnvPtr dqArr dqStr dqSec valPtr val valTail envp entries hNoLocpath
          secByte head nodes valPtr dqVal val valTail hval0 hvalNe malStk Pmal Qmal
          (fun h => hMalloc48 (by rw [hSel]; exact h))
          rb0 rbD hsp0 rfl hsp_bd {} rfl rfl rfl cap hcap'
          (localeGetRodataCtx pl ∗ ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries))
          (by sep_perm) (by sep_perm)))

/-! ## 6. Public Interface Constructor -/

public def mkLocaleGetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs)) :
    LocaleGetIface onExit pl where
  ctx := localeGetCodeCtx pl ∗ ctxDeps
  ctx_persistent := inferInstance
  get_locale := fun cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries
      secByte head nodes malStk Pmal Qmal hMalloc48 =>
    get_locale_atom_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat valPtr dqVal dqEnvPtr dqArr dqStr
      dqSec val valTail envp entries secByte head nodes malStk Pmal Qmal hMalloc48

public theorem mkLocaleGetIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs)) :
    (mkLocaleGetIface onExit pl hPl hStrcmp hGetenv hMemcpy).ctx =
      localeGetCodeCtx pl ∗ ctxDeps := by rfl

/-! ## 7. Standalone `getenv` Atom Proof (Zero `strerror` Dependency) -/

private theorem bytesFindIdx_go_spec (c : BitVec 8) :
    ∀ (s : List (BitVec 8)) (i : Nat),
      match bytesFindIdx.go c i s with
      | some idx => i ≤ idx ∧ idx - i < s.length ∧ s.getD (idx - i) 0#8 = c ∧ c ∈ s
      | none => c ∉ s
  | [], _ => by simp [bytesFindIdx.go]
  | b :: rest, i => by
    unfold bytesFindIdx.go
    by_cases hbc : b == c
    · simp only [hbc, ↓reduceIte, Nat.sub_self, List.length_cons, List.getD_cons_zero, List.mem_cons]
      have hEq : b = c := beq_iff_eq.mp hbc
      exact ⟨Nat.le_refl _, Nat.zero_lt_succ _, hEq, Or.inl hEq.symm⟩
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
      have ih := bytesFindIdx_go_spec c rest (i + 1)
      cases hgo : bytesFindIdx.go c (i + 1) rest with
      | none =>
        rw [hgo] at ih
        intro hmem; rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hbc (beq_self_eq_true _)
        · exact ih hrest
      | some idx =>
        rw [hgo] at ih
        rcases ih with ⟨hle, hlt, hget, hmem⟩
        have hsub : idx - i = (idx - (i + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_, List.mem_cons_of_mem b hmem⟩
        rw [hsub]; simpa [List.getD] using hget

private theorem bytesFindIdx_spec (s : List (BitVec 8)) (c : BitVec 8) :
    match bytesFindIdx s c with
    | some idx => idx < s.length ∧ s.getD idx 0#8 = c ∧ c ∈ s
    | none => c ∉ s := by
  have h := bytesFindIdx_go_spec c s 0
  unfold bytesFindIdx
  cases hgo : bytesFindIdx.go c 0 s with
  | none => rw [hgo] at h; exact h
  | some idx => rw [hgo] at h; simpa using h

private theorem bytesNCmp_eq_zero_le_len :
    ∀ (k : Nat) (a b : List (BitVec 8)),
      0#8 ∉ a → k ≤ a.length → bytesNCmp k a b = 0#32 → k ≤ b.length
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k + 1, [], _, _, hlen, _ => by simp at hlen
  | k + 1, x :: xs, [], h0, _, hcmp => by
    exfalso
    have hx : x ≠ 0#8 := fun h => h0 (by simp [h])
    simp only [bytesNCmp] at hcmp
    exact hx (by bv_omega)
  | k + 1, x :: xs, y :: ys, h0, hlen, hcmp => by
    simp only [bytesNCmp] at hcmp
    by_cases hxy : x == y
    · simp only [hxy, ↓reduceIte] at hcmp
      have h0' : 0#8 ∉ xs := fun h => h0 (List.mem_cons_of_mem x h)
      have ih := bytesNCmp_eq_zero_le_len k xs ys h0' (by simpa using hlen) hcmp
      simp; omega
    · exfalso
      simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hcmp
      have hne : x ≠ y := fun h => hxy (beq_iff_eq.mpr h)
      exact hne (by bv_omega)

private theorem ptsTo_read_byte_idx (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr dq bs ⊢
      sepExists fun R : SepProp =>
        ⌜(ptsTo (ptr + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗ R) ⊢ ptsTo ptr dq bs⌝ ∗
        ptsTo (ptr + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗ R := by
  have htake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hdrop : bs.drop i = bs.getD i 0#8 :: bs.drop (i + 1) := by
    have hget : bs[i]'hi = bs.getD i 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [← hget, List.drop_eq_getElem_cons hi]
  have heq : bs = bs.take i ++ ([bs.getD i 0#8] ++ bs.drop (i + 1)) := by
    have hcons : [bs.getD i 0#8] ++ bs.drop (i + 1) = bs.drop i := by simp [hdrop]
    rw [hcons, List.take_append_drop]
  have hbd1 : (bs.take i).length + ([bs.getD i 0#8] ++ bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    have : (bs.take i ++ ([bs.getD i 0#8] ++ bs.drop (i + 1))).length = bs.length := by
      rw [← heq]
    rw [List.length_append] at this; omega
  have hbd2 : ([bs.getD i 0#8] : List (BitVec 8)).length + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp; omega
  have h1 := ptsTo_append (addr := ptr) (dq := dq) (bs1 := bs.take i)
    (bs2 := [bs.getD i 0#8] ++ bs.drop (i + 1)) hbd1
  have h2 := ptsTo_append (addr := ptr + BitVec.ofNat 64 i) (dq := dq)
    (bs1 := [bs.getD i 0#8]) (bs2 := bs.drop (i + 1)) hbd2
  rw [htake] at h1
  have hsplit : ptsTo ptr dq bs =
      (ptsTo ptr dq (bs.take i) ∗ ptsTo (ptr + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗
        ptsTo (ptr + BitVec.ofNat 64 i + BitVec.ofNat 64 1) dq (bs.drop (i + 1))) := by
    calc ptsTo ptr dq bs
        = ptsTo ptr dq (bs.take i ++ ([bs.getD i 0#8] ++ bs.drop (i + 1))) := congrArg (ptsTo ptr dq) heq
      _ = ptsTo ptr dq (bs.take i) ∗ ptsTo (ptr + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗
            ptsTo (ptr + BitVec.ofNat 64 i + BitVec.ofNat 64 1) dq (bs.drop (i + 1)) := by
          rw [h1, h2]; rfl
  let R := ptsTo ptr dq (bs.take i) ∗
    ptsTo (ptr + BitVec.ofNat 64 i + BitVec.ofNat 64 1) dq (bs.drop (i + 1))
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine Entails.trans (by rw [hsplit]; dsimp only [R]; sep_perm)
    (pure_sepConj_intro_left (by rw [hsplit]; dsimp only [R]; sep_perm) Entails.rfl)

private theorem cstr_read_byte_at (ptr : BitVec 64) (dq : Dfrac) (s t : List (BitVec 8))
    (i : Nat) (hi : i ≤ s.length) :
    cstrPtsTo ptr dq s t ⊢
      sepExists fun R : SepProp =>
        ⌜(ptsTo (ptr + BitVec.ofNat 64 i) dq [(s ++ [0#8]).getD i 0#8] ∗ R) ⊢ cstrPtsTo ptr dq s t⌝ ∗
        ptsTo (ptr + BitVec.ofNat 64 i) dq [(s ++ [0#8]).getD i 0#8] ∗ R := by
  unfold cstrPtsTo
  refine pure_sepConj_elim_left fun ⟨h0, hbd⟩ => ?_
  have hi' : i < (s ++ [0#8] ++ t).length := by simp; omega
  have hbd' : ptr.toNat + (s ++ [0#8] ++ t).length ≤ 2 ^ 64 := by simp; omega
  have hget : (s ++ [0#8] ++ t).getD i 0#8 = (s ++ [0#8]).getD i 0#8 := by
    have hlt : i < (s ++ [0#8]).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  refine Entails.trans (ptsTo_read_byte_idx ptr dq (s ++ [0#8] ++ t) i hi' hbd') ?_
  refine sepExists_elim fun R => pure_sepConj_elim_left fun hback => ?_
  rw [hget] at hback ⊢
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  exact Entails.trans hback (pure_sepConj_intro_left ⟨h0, hbd⟩ Entails.rfl)

/-- Standalone placement-generic `AbiCallOk` proof for `getenv(const char *name)` using only
    `CodeAtomLoaded getenvAtom pl`, `GotSlotFrozen pl (TargetRef.sym "__environ" false)`,
    `__strchrnul`, and `strncmp` — with no `strerror` dependency. -/
public theorem getenv_standalone_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hSym : pl.symAddr "getenv" = pl.atomAddr getenvAtom.id)
    (hVenChrnul : pl.veneerAt getenvAtom.id 24 = none)
    (hVenStrncmp : pl.veneerAt getenvAtom.id 100 = none)
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hStrncmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2 n,
      AbiCallOk onExit (pl.symAddr "strncmp") ctxDeps (strncmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n))
    (namePtr : BitVec 64) (dqName dqEnvPtr dqArr dqStr : Dfrac)
    (name pad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) :
    AbiCallOk onExit (pl.symAddr "getenv")
      ((CodeAtomLoaded getenvAtom pl ∗ GotSlotFrozen pl (TargetRef.sym "__environ" false)) ∗ ctxDeps)
      (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries) := by
  rw [hSym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [getenvSpec]
  sym_open_inv
  have hx0 : rb0.x0 = namePtr := hinv
  sym_stack_alloc 0x30
  have hsp_bd : 0x30 ≤ rb0.sp.toNat := hsp_bound
  have hsp16 : (rb0.sp - 0x30#64).toNat % 16 = 0 := by
    have hsub : (rb0.sp - 0x30#64).toNat = rb0.sp.toNat - 48 := by
      rw [BitVec.toNat_sub_of_le (by show 48 ≤ rb0.sp.toNat; omega)]; rfl
    rw [hsub]; omega
  stack_frame split (rb0.sp - 0x30#64) [16, 16, 8, 8]
  -- Shared epilogue at `+0040`: restore x19..x21, x29, x30, sp and `ret` with `x0 = retVal`
  have hEpilogue : ∀ (rbE : MachineRegs) (retVal : BitVec 64) (P : SepProp),
      rbE.sp = rb0.sp - 0x30#64 →
      rbE.x0 = retVal →
      CalleeSavedPreserved rb0 { rbE with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } →
      (P ⊢ cstrPaddedPtsTo namePtr dqName name pad ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) →
      retVal = (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) →
      Reaches onExit (pl.atomAddr getenvAtom.id + 0x40#64)
        (CodeAtomLoaded getenvAtom pl ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 0x30#64) 32 ∗
          ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (rb0.sp - 8#64) 8 ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (32 + 0x30) ∗
            ⌜rb'.x0 = if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64
              else envLookup name entries⌝ ∗
            cstrPaddedPtsTo namePtr dqName name pad ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) := by
    intro rbE retVal P hspE hx0E hcsE hP hRetEq
    have hrbE : rbE = { rbE with sp := rb0.sp - 0x30#64, x0 := retVal } := by
      cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0E, hspE⟩
    rw [hrbE]
    sym_steps 3
    simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
      (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
      (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x10#64)
      (bs := leBytes64 rb0.x21) (len := 8) (by simp [AtomSep.Pure.leBytes64_length]))
    stack_frame join (rb0.sp - 0x30#64)
    sym_stack_free
    sym_steps 1
    rw [← hRetEq]
    sym_ret
    exact Entails.trans (Entails.trans (by sep_cancel) hP) (bupd_intro _)
  -- Shared zero-return at `+003c`: `mov x0, #0` then `hEpilogue`
  have hRetZero : ∀ (rbZ : MachineRegs) (P : SepProp),
      rbZ.sp = rb0.sp - 0x30#64 →
      CalleeSavedPreserved rb0 { rbZ with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } →
      (P ⊢ cstrPaddedPtsTo namePtr dqName name pad ∗
        ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
        (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)) →
      (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) = 0#64 →
      Reaches onExit (pl.atomAddr getenvAtom.id + 0x3c#64)
        (CodeAtomLoaded getenvAtom pl ∗ regsOwn rbZ ∗ StackBelow (rb0.sp - 0x30#64) 32 ∗
          ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (rb0.sp - 8#64) 8 ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (32 + 0x30) ∗
            ⌜rb'.x0 = if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64
              else envLookup name entries⌝ ∗
            cstrPaddedPtsTo namePtr dqName name pad ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) := by
    intro rbZ P hspZ hcsZ hP hZeroEq
    sym_steps 1
    exact hEpilogue _ 0#64 P hspZ rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := hcsZ.x22_eq, x23_eq := hcsZ.x23_eq,
        x24_eq := hcsZ.x24_eq, x25_eq := hcsZ.x25_eq, x26_eq := hcsZ.x26_eq, x27_eq := hcsZ.x27_eq,
        x28_eq := hcsZ.x28_eq, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcsZ.d8_eq, d9_eq := hcsZ.d9_eq, d10_eq := hcsZ.d10_eq, d11_eq := hcsZ.d11_eq,
        d12_eq := hcsZ.d12_eq, d13_eq := hcsZ.d13_eq, d14_eq := hcsZ.d14_eq, d15_eq := hcsZ.d15_eq }
      hP hZeroEq.symm
  -- Entry `+0000..+0014`
  have ha1 : (rb0.sp - 0x30#64) + 16#64 = rb0.sp - 0x20#64 := by bv_omega
  have ha2 : (rb0.sp - 0x30#64) + 32#64 = rb0.sp - 0x10#64 := by bv_omega
  have ha3 : (rb0.sp - 0x30#64) + 40#64 = rb0.sp - 8#64 := by bv_omega
  rw [ha1, ha2, ha3]
  sym_steps 6
  rw [hx0]
  -- Extract `cstrPaddedPtsTo` invariants before `__strchrnul`
  refine Reaches.mono_pre (by sep_perm : _ ⊢ cstrPaddedPtsTo namePtr dqName name pad ∗ _) ?_
  unfold cstrPaddedPtsTo
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hnp0, h0name, hpad7, hnameBd⟩ => ?_
  have hReCstr : ptsTo namePtr dqName (name ++ [0#8] ++ pad) ⊢ cstrPaddedPtsTo namePtr dqName name pad := by
    unfold cstrPaddedPtsTo; exact pure_sepConj_intro_left ⟨hnp0, h0name, hpad7, hnameBd⟩ Entails.rfl
  sep_apply hReCstr
  -- `+0018`: `bl __strchrnul`
  sym_call (hChrnul namePtr dqName name pad)
  sym_open_inv
  have hcs1 : CalleeSavedPreserved rb0 { rb_ret with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq,
      x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq,
      x28_eq := hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
      d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
      d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  have hret1 : rb_ret.x0 = match bytesFindIdx name 0x3d#8 with
      | some idx => namePtr + BitVec.ofNat 64 idx
      | none => namePtr + BitVec.ofNat 64 name.length := by
    have h61 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 61#64)) = 0x3d#8 := by decide
    rw [h61] at hinv_1; exact hinv_1
  have hfindSpec := bytesFindIdx_spec name 0x3d#8
  let Pbase := cstrPaddedPtsTo namePtr dqName name pad ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries)
  sym_steps 1
  rw [hret1]
  cases hfind : bytesFindIdx name 0x3d#8 with
  | some idx =>
    rw [hfind] at hfindSpec
    rcases hfindSpec with ⟨hidxLt, hidxByte, hEqMem⟩
    have hSubEq : (namePtr + BitVec.ofNat 64 idx) - namePtr = BitVec.ofNat 64 idx := by bv_omega
    have hZeroOut : (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) = 0#64 := by
      simp [hEqMem]
    sym_branch hEq0
    · -- `idx = 0`: branch to `+003c`, return `0`
      sym_bind_regs rbZ
      exact Reaches.mono_pre (by dsimp only [Pbase]; sep_frame)
        (hRetZero rbZ Pbase rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
            d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }
          Entails.rfl hZeroOut)
    · -- `idx > 0`: `+0024 ldrb w0, [x0]` reads `0x3d ≠ 0`, `cbnz` taken to `+003c`
      have hCstrOpen : cstrPaddedPtsTo namePtr dqName name pad ⊢ cstrPtsTo namePtr dqName name pad := by
        unfold cstrPaddedPtsTo cstrPtsTo
        exact pure_sepConj_elim_left fun ⟨_, h0, _, hbd⟩ =>
          pure_sepConj_intro_left ⟨h0, hbd⟩ Entails.rfl
      sep_apply hCstrOpen
      sep_apply (cstr_read_byte_at namePtr dqName name pad idx (Nat.le_of_lt hidxLt))
      sym_open_inv as ⟨Rbyte, hByteBack⟩
      have hByteEq : (name ++ [0#8]).getD idx 0#8 = 0x3d#8 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidxLt, ← List.getD_eq_getElem?_getD]
        exact hidxByte
      rw [hByteEq] at hByteBack ⊢
      sym_steps 1
      sep_apply hByteBack
      have hCstrClose : cstrPtsTo namePtr dqName name pad ⊢ cstrPaddedPtsTo namePtr dqName name pad := by
        unfold cstrPaddedPtsTo cstrPtsTo
        exact pure_sepConj_elim_left fun ⟨h0, hbd⟩ =>
          pure_sepConj_intro_left ⟨hnp0, h0, hpad7, hbd⟩ Entails.rfl
      sep_apply hCstrClose
      sym_branch
      sym_bind_regs rbZ
      exact Reaches.mono_pre (by dsimp only [Pbase]; sep_frame)
        (hRetZero rbZ Pbase rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
            d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }
          Entails.rfl hZeroOut)
  | none =>
    rw [hfind] at hfindSpec
    have hNotMemEq : 0x3d#8 ∉ name := hfindSpec
    have hSubEq : (namePtr + BitVec.ofNat 64 name.length) - namePtr = BitVec.ofNat 64 name.length := by bv_omega
    sym_branch hEq0
    · -- `name.length = 0`: `name = []`, jump to `+003c`
      have hLen0 : name.length = 0 := by
        have hEqPtr : namePtr + BitVec.ofNat 64 name.length = namePtr := beq_iff_eq.mp hEq0
        have h0bv : BitVec.ofNat 64 name.length = 0#64 := by bv_omega
        have h1 := congrArg BitVec.toNat h0bv
        simp only [BitVec.toNat_ofNat] at h1
        omega
      have hNil : name = [] := List.eq_nil_of_length_eq_zero hLen0
      have hZeroOut : (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) = 0#64 := by
        simp [hNil]
      sym_bind_regs rbZ
      exact Reaches.mono_pre (by dsimp only [Pbase]; sep_frame)
        (hRetZero rbZ Pbase rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
            d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }
          Entails.rfl hZeroOut)
    · -- `name ≠ []`: `+0024 ldrb w0, [x0]` reads NUL `0#8`, `cbnz` not taken
      have hNameNeNil : name ≠ [] := by
        intro hnil; subst hnil; simp at hEq0
      have hCstrOpen : cstrPaddedPtsTo namePtr dqName name pad ⊢ cstrPtsTo namePtr dqName name pad := by
        unfold cstrPaddedPtsTo cstrPtsTo
        exact pure_sepConj_elim_left fun ⟨_, h0, _, hbd⟩ =>
          pure_sepConj_intro_left ⟨h0, hbd⟩ Entails.rfl
      sep_apply hCstrOpen
      sep_apply (cstr_read_byte_at namePtr dqName name pad name.length (Nat.le_refl _))
      sym_open_inv as ⟨Rbyte, hByteBack⟩
      have hByteEq : (name ++ [0#8]).getD name.length 0#8 = 0#8 := by
        simp [List.getD]
      rw [hByteEq] at hByteBack ⊢
      sym_steps 1
      sep_apply hByteBack
      sym_branch
      -- `+002c..+0038`: load `envp` via GOT pair `"__environ"` + `ldr x19, [x0]`
      sym_steps 2
      sym_branch hEnvNz
      · -- `envp ≠ 0#64`: enter loop at `+0054`
        have hEnvNe0 : envp ≠ 0#64 := bne_iff_ne.mp hEnvNz
        have hOpenEnv : (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ⊢
            envArrayPtsTo envp dqArr dqStr entries := by
          simp [hEnvNe0]; exact Entails.refl _
        sep_apply hOpenEnv
        have hIfEq : (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) =
            envLookup name entries := by
          simp [hNameNeNil, hNotMemEq, hEnvNe0]
        have hCstrClose : cstrPtsTo namePtr dqName name pad ⊢ cstrPaddedPtsTo namePtr dqName name pad := by
          unfold cstrPaddedPtsTo cstrPtsTo
          exact pure_sepConj_elim_left fun ⟨h0, hbd⟩ =>
            pure_sepConj_intro_left ⟨hnp0, h0, hpad7, hbd⟩ Entails.rfl
        -- Inductive loop over `rem : List (BitVec 64 × List (BitVec 8))` at `+0054`
        have hLoop : ∀ (rem : List (BitVec 64 × List (BitVec 8))) (cur : BitVec 64)
            (rbL : MachineRegs) (Rpre : SepProp),
            rbL.sp = rb0.sp - 0x30#64 →
            rbL.x19 = cur →
            rbL.x20 = namePtr →
            rbL.x21 = BitVec.ofNat 64 name.length →
            CalleeSavedPreserved rb0 { rbL with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } →
            (envArrayPtsTo cur dqArr dqStr rem ∗ Rpre ⊢ envArrayPtsTo envp dqArr dqStr entries) →
            envLookup name rem = envLookup name entries →
            Reaches onExit (pl.atomAddr getenvAtom.id + 0x54#64)
              (CodeAtomLoaded getenvAtom pl ∗ ctxDeps ∗ regsOwn rbL ∗ StackBelow (rb0.sp - 0x30#64) 32 ∗
                ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21) ∗
                ptsToUninit (rb0.sp - 8#64) 8 ∗
                cstrPtsTo namePtr dqName name pad ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                envArrayPtsTo cur dqArr dqStr rem ∗ Rpre)
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp (32 + 0x30) ∗
                  ⌜rb'.x0 = if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64
                    else envLookup name entries⌝ ∗
                  cstrPaddedPtsTo namePtr dqName name pad ∗
                  ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                  (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) := by
          intro rem
          induction rem with
          | nil =>
            intro cur rbL Rpre hspL hx19L hx20L hx21L hcsL hBack hLookEq
            have hrbL : rbL = { rbL with
                sp := rb0.sp - 0x30#64, x19 := cur, x20 := namePtr,
                x21 := BitVec.ofNat 64 name.length } := by
              cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
              exact ⟨hx19L, hx20L, hx21L, hspL⟩
            rw [hrbL]
            have hNilOpen : envArrayPtsTo cur dqArr dqStr [] ⊢
                ⌜cur.toNat + 8 * (([] : List (BitVec 64 × List (BitVec 8))).length + 1) ≤ 2 ^ 64⌝ ∗
                ptsTo cur dqArr (leBytes64 0#64) := by
              dsimp only [envArrayPtsTo, envPtrsBytes, envStringsPtsTo]
              simp only [List.map_nil, List.flatten_nil, List.nil_append]; sep_perm
            sep_apply hNilOpen
            sym_open_inv
            have hcurBd : cur.toNat + 8 * (([] : List (BitVec 64 × List (BitVec 8))).length + 1) ≤ 2 ^ 64 := by assumption
            sym_steps 3
            sym_branch
            have hZeroOut : (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) = 0#64 := by
              rw [hIfEq, ← hLookEq]; rfl
            let Pnil := cstrPtsTo namePtr dqName name pad ∗
              ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              ptsTo cur dqArr (leBytes64 0#64) ∗ Rpre
            have hPack : Pnil ⊢ Pbase := by
              dsimp only [Pnil, Pbase]; simp only [hEnvNe0, ↓reduceIte]
              have hArr : (ptsTo cur dqArr (leBytes64 0#64) ∗ Rpre) ⊢ envArrayPtsTo envp dqArr dqStr entries := by
                refine Entails.trans ?_ hBack
                dsimp only [envArrayPtsTo, envPtrsBytes, envStringsPtsTo]
                simp only [List.map_nil, List.flatten_nil, List.nil_append]
                exact Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left hcurBd Entails.rfl) Entails.rfl)
              exact Entails.trans (by sep_perm) (sepConj_mono hCstrClose (sepConj_mono Entails.rfl hArr))
            sym_bind_regs rbZ
            refine Reaches.mono_pre ?_
              (hRetZero rbZ Pnil rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := hcsL.x22_eq, x23_eq := hcsL.x23_eq,
                  x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq,
                  x28_eq := hcsL.x28_eq, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }
                hPack hZeroOut)
            dsimp only [Pnil]; sep_frame
          | cons hd rest ih =>
            rcases hd with ⟨p, s⟩
            intro cur rbL Rpre hspL hx19L hx20L hx21L hcsL hBack hLookEq
            have hrbL : rbL = { rbL with
                sp := rb0.sp - 0x30#64, x19 := cur, x20 := namePtr,
                x21 := BitVec.ofNat 64 name.length } := by
              cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
              exact ⟨hx19L, hx20L, hx21L, hspL⟩
            rw [hrbL]
            -- Split head slot `ptsTo cur dqArr (leBytes64 p)` and `envArrayPtsTo (cur + 8) dqArr dqStr rest`
            have hArrSplit : envArrayPtsTo cur dqArr dqStr ((p, s) :: rest) ⊢
                ⌜cur.toNat + 8 * (rest.length + 2) ≤ 2 ^ 64 ∧ p ≠ 0#64⌝ ∗
                ptsTo cur dqArr (leBytes64 p) ∗ cstrPtsTo p dqStr s [] ∗
                envArrayPtsTo (cur + 8#64) dqArr dqStr rest := by
              dsimp only [envArrayPtsTo, envPtrsBytes, envStringsPtsTo]
              refine pure_sepConj_elim_left fun hbd => ?_
              simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc] at hbd ⊢
              have hLenRest : (envPtrsBytes rest).length = 8 * (rest.length + 1) := by
                have hgo : ∀ es : List (BitVec 64 × List (BitVec 8)), (envPtrsBytes es).length = 8 * (es.length + 1) := by
                  intro es; induction es with
                  | nil => simp [envPtrsBytes, AtomSep.Pure.leBytes64_length]
                  | cons e es ihL =>
                    have hstep : envPtrsBytes (e :: es) = leBytes64 e.1 ++ envPtrsBytes es := rfl
                    rw [hstep, List.length_append, AtomSep.Pure.leBytes64_length, ihL, List.length_cons]
                    omega
                exact hgo rest
              have hbd8 : (leBytes64 p).length + (envPtrsBytes rest).length ≤ 2 ^ 64 := by
                rw [AtomSep.Pure.leBytes64_length, hLenRest]; omega
              have hSpl := ptsTo_append (addr := cur) (dq := dqArr) (bs1 := leBytes64 p) (bs2 := envPtrsBytes rest) hbd8
              rw [AtomSep.Pure.leBytes64_length] at hSpl
              have hNextBd : (cur + 8#64).toNat + 8 * (rest.length + 1) ≤ 2 ^ 64 := by
                have hcur8 : (cur + 8#64).toNat = cur.toNat + 8 := by
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                rw [hcur8]; omega
              refine Entails.trans (by sep_perm : _ ⊢ ⌜p ≠ 0#64⌝ ∗ _) (pure_sepConj_elim_left fun hp0 => ?_)
              refine pure_sepConj_intro_left ⟨hbd, hp0⟩ ?_
              have hEqRest : envPtrsBytes rest = (rest.map (fun e => leBytes64 e.1)).flatten ++ leBytes64 0#64 := rfl
              rw [← hEqRest, hSpl]
              exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (pure_sepConj_intro_left hNextBd Entails.rfl)))
            sep_apply hArrSplit
            sym_open_inv as ⟨hcurBd, hp0⟩
            have hArrJoin : (ptsTo cur dqArr (leBytes64 p) ∗ cstrPtsTo p dqStr s [] ∗
                envArrayPtsTo (cur + 8#64) dqArr dqStr rest) ⊢ envArrayPtsTo cur dqArr dqStr ((p, s) :: rest) := by
              dsimp only [envArrayPtsTo, envPtrsBytes, envStringsPtsTo]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜(cur + 8#64).toNat + 8 * (rest.length + 1) ≤ 2 ^ 64⌝ ∗ _)
                (pure_sepConj_elim_left fun _ => ?_)
              simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
              have hLenRest : (envPtrsBytes rest).length = 8 * (rest.length + 1) := by
                have hgo : ∀ es : List (BitVec 64 × List (BitVec 8)), (envPtrsBytes es).length = 8 * (es.length + 1) := by
                  intro es; induction es with
                  | nil => simp [envPtrsBytes, AtomSep.Pure.leBytes64_length]
                  | cons e es ihL =>
                    have hstep : envPtrsBytes (e :: es) = leBytes64 e.1 ++ envPtrsBytes es := rfl
                    rw [hstep, List.length_append, AtomSep.Pure.leBytes64_length, ihL, List.length_cons]
                    omega
                exact hgo rest
              have hbd8 : (leBytes64 p).length + (envPtrsBytes rest).length ≤ 2 ^ 64 := by
                rw [AtomSep.Pure.leBytes64_length, hLenRest]; omega
              have hSpl := ptsTo_append (addr := cur) (dq := dqArr) (bs1 := leBytes64 p) (bs2 := envPtrsBytes rest) hbd8
              rw [AtomSep.Pure.leBytes64_length] at hSpl
              have hEqRest : envPtrsBytes rest = (rest.map (fun e => leBytes64 e.1)).flatten ++ leBytes64 0#64 := rfl
              rw [← hEqRest, hSpl]
              exact pure_sepConj_intro_left hcurBd (Entails.trans (by sep_perm)
                (sepConj_mono Entails.rfl (pure_sepConj_intro_left hp0 Entails.rfl)))
            -- `+0054..+0060`: `ldr x1, [x19]; mov x2, x21; mov x0, x20; cbz x1, 0x3c`
            sym_steps 3
            sym_branch hNull
            · exfalso; exact hp0 (of_decide_eq_true hNull)
            · -- `+0064`: `bl strncmp`
              have hLenLt : name.length < 2 ^ 64 := by omega
              have hToNat : (BitVec.ofNat 64 name.length).toNat = name.length := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hLenLt
              sym_call (hStrncmp namePtr p dqName dqStr name s pad [] name.length)
              sym_open_inv
              have hcs2 : CalleeSavedPreserved _ rb_ret := hcs
              have hcmpEq : rb_ret.x0 = (bytesNCmp name.length name s).zeroExtend 64 := by assumption
              -- `+0068`: `cbnz w0, 0x50`
              sym_branch hCmpNz
              · -- `bytesNCmp name.length name s ≠ 0#32`: jump `+0050`, advance `x19 += 8`, recurse
                have hCmpNe0 : bytesNCmp name.length name s ≠ 0#32 := by
                  intro h0
                  have hne := bne_iff_ne.mp hCmpNz
                  apply hne; rw [hcmpEq, h0]; rfl
                have hLookRest : envLookup name rest = envLookup name entries := by
                  rw [← hLookEq]; simp only [envLookup, hCmpNe0, false_and, ↓reduceIte]
                sym_steps 1
                sym_bind_regs rbN
                exact Reaches.mono_pre (by sep_frame)
                  (ih (cur + 8#64) rbN (ptsTo cur dqArr (leBytes64 p) ∗ cstrPtsTo p dqStr s [] ∗ Rpre)
                    rfl rfl rfl rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
                      x22_eq := hcsL.x22_eq, x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq,
                      x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq,
                      x28_eq := hcsL.x28_eq, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcs2.d8_eq.trans hcsL.d8_eq, d9_eq := hcs2.d9_eq.trans hcsL.d9_eq,
                      d10_eq := hcs2.d10_eq.trans hcsL.d10_eq, d11_eq := hcs2.d11_eq.trans hcsL.d11_eq,
                      d12_eq := hcs2.d12_eq.trans hcsL.d12_eq, d13_eq := hcs2.d13_eq.trans hcsL.d13_eq,
                      d14_eq := hcs2.d14_eq.trans hcsL.d14_eq, d15_eq := hcs2.d15_eq.trans hcsL.d15_eq }
                    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hArrJoin Entails.rfl) hBack))
                    hLookRest)
              · -- `bytesNCmp name.length name s = 0#32`: check `(s ++ [0#8]).getD name.length 0#8 == 0x3d#8`
                have hCmpZero : bytesNCmp name.length name s = 0#32 := by
                  have htrunc : rb_ret.x0.truncate 32 = 0#32 := by simpa using hCmpNz
                  rw [hcmpEq] at htrunc
                  bv_omega
                have hLeS : name.length ≤ s.length :=
                  bytesNCmp_eq_zero_le_len name.length name s h0name (Nat.le_refl _) hCmpZero
                -- `+006c`: `ldr x0, [x19]` -> `p`; `+0070`: `ldrb w1, [x0, x21]`
                sym_steps 1
                sep_apply (cstr_read_byte_at p dqStr s [] name.length hLeS)
                sym_open_inv as ⟨RsByte, hSByteBack⟩
                sym_steps 2
                sep_apply hSByteBack
                -- `+0078`: `b.ne 0x50` (cmp w1, #0x3d)
                sym_branch hEqNe
                · -- byte ≠ `'='` (`0x3d`): jump `+0050`, advance `x19 += 8`, recurse
                  have hByteNe : (s ++ [0#8]).getD name.length 0#8 ≠ 0x3d#8 := by
                    intro heq; rw [heq] at hEqNe; exact absurd hEqNe (by decide)
                  have hLookRest : envLookup name rest = envLookup name entries := by
                    rw [← hLookEq]; simp only [envLookup, hByteNe, and_false, ↓reduceIte]
                  sym_steps 1
                  sym_bind_regs rbN
                  exact Reaches.mono_pre (by sep_frame)
                    (ih (cur + 8#64) rbN (ptsTo cur dqArr (leBytes64 p) ∗ cstrPtsTo p dqStr s [] ∗ Rpre)
                      rfl rfl rfl rfl
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
                        x22_eq := hcsL.x22_eq, x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq,
                        x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq,
                        x28_eq := hcsL.x28_eq, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcs2.d8_eq.trans hcsL.d8_eq, d9_eq := hcs2.d9_eq.trans hcsL.d9_eq,
                        d10_eq := hcs2.d10_eq.trans hcsL.d10_eq, d11_eq := hcs2.d11_eq.trans hcsL.d11_eq,
                        d12_eq := hcs2.d12_eq.trans hcsL.d12_eq, d13_eq := hcs2.d13_eq.trans hcsL.d13_eq,
                        d14_eq := hcs2.d14_eq.trans hcsL.d14_eq, d15_eq := hcs2.d15_eq.trans hcsL.d15_eq }
                      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hArrJoin Entails.rfl) hBack))
                      hLookRest)
                · -- byte = `'='` (`0x3d`): `+007c..+0084` -> `+0040`, return `p + (name.length + 1)`
                  have hByteEq : (s ++ [0#8]).getD name.length 0#8 = 0x3d#8 := by
                    rw [List.getD_eq_getElem?_getD]
                    have h32 : BitVec.setWidth 32 ((s ++ [0#8])[name.length]?.getD 0#8) = 61#32 := by
                      simpa using hEqNe
                    bv_omega
                  sym_steps 3
                  have hRetVal : p + (BitVec.ofNat 64 name.length + 1#64) =
                      if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries := by
                    rw [hIfEq, ← hLookEq]; simp only [envLookup, hCmpZero, hByteEq, and_self, ↓reduceIte]; bv_omega
                  let Phit := cstrPtsTo namePtr dqName name pad ∗
                    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                    ptsTo cur dqArr (leBytes64 p) ∗ cstrPtsTo p dqStr s [] ∗
                    envArrayPtsTo (cur + 8#64) dqArr dqStr rest ∗ Rpre
                  have hPack : Phit ⊢ Pbase := by
                    dsimp only [Phit, Pbase]; simp only [hEnvNe0, ↓reduceIte]
                    exact Entails.trans (by sep_perm)
                      (sepConj_mono hCstrClose (sepConj_mono Entails.rfl
                        (Entails.trans (sepConj_mono hArrJoin Entails.rfl) hBack)))
                  sym_bind_regs rbE
                  refine Reaches.mono_pre ?_
                    (hEpilogue rbE (p + (BitVec.ofNat 64 name.length + 1#64)) Phit rfl rfl
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
                        x22_eq := hcsL.x22_eq, x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq,
                        x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq,
                        x28_eq := hcsL.x28_eq, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcs2.d8_eq.trans hcsL.d8_eq, d9_eq := hcs2.d9_eq.trans hcsL.d9_eq,
                        d10_eq := hcs2.d10_eq.trans hcsL.d10_eq, d11_eq := hcs2.d11_eq.trans hcsL.d11_eq,
                        d12_eq := hcs2.d12_eq.trans hcsL.d12_eq, d13_eq := hcs2.d13_eq.trans hcsL.d13_eq,
                        d14_eq := hcs2.d14_eq.trans hcsL.d14_eq, d15_eq := hcs2.d15_eq.trans hcsL.d15_eq }
                      hPack hRetVal)
                  dsimp only [Phit]; sep_frame
        sym_bind_regs rbZ
        exact Reaches.mono_pre (by sep_frame)
          (hLoop entries envp rbZ emp rfl rfl rfl (by dsimp only [rbZ]; exact hSubEq)
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
              x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
              d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }
            (by sep_perm) rfl)
      · -- `envp = 0#64`: fall through to `+003c`, return `0`
        have hEnv0 : envp = 0#64 := by simpa using hEnvNz
        have hZeroOut : (if name = [] ∨ 0x3d#8 ∈ name ∨ envp = 0#64 then 0#64 else envLookup name entries) = 0#64 := by
          simp [hEnv0]
        have hCstrClose : cstrPtsTo namePtr dqName name pad ⊢ cstrPaddedPtsTo namePtr dqName name pad := by
          unfold cstrPaddedPtsTo cstrPtsTo
          exact pure_sepConj_elim_left fun ⟨h0, hbd⟩ =>
            pure_sepConj_intro_left ⟨hnp0, h0, hpad7, hbd⟩ Entails.rfl
        sep_apply hCstrClose
        sym_bind_regs rbZ
        exact Reaches.mono_pre (by dsimp only [Pbase]; sep_frame)
          (hRetZero rbZ Pbase rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
              x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
              d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }
            Entails.rfl hZeroOut)

@[fn_spec "__get_locale"]
public theorem get_locale_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleGetPlacement pl)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxDeps (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (hGetenv : ∀ namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries,
      AbiCallOk onExit (pl.symAddr "getenv") ctxDeps
        (getenvSpec pl namePtr dqName dqEnvPtr dqArr dqStr name pad envp entries))
    (hMemcpy : ∀ dq dstBs srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (cat : BitVec 32) (valPtr : BitVec 64) (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp)
    (hMalloc48 :
      let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm nodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeGetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk Pmal Qmal)) :
    AbiCallOk onExit (pl.symAddr "__get_locale") (localeGetCodeCtx pl ∗ ctxDeps)
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal) :=
  get_locale_atom_ok onExit pl hPl hStrcmp hGetenv hMemcpy cat valPtr dqVal dqEnvPtr dqArr dqStr
    dqSec val valTail envp entries secByte head nodes malStk Pmal Qmal hMalloc48

end VerifiedLibraries.MuslRust
