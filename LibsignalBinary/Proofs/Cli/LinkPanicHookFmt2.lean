/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
import ProofLib.ABI.FrameAuto

/-!
# Byte-Tracking Formatting Callback & `<u32 as Display>::fmt` (`Cli.LinkPanicHookFmt2`)

Verifies `fmtBytesArgSpec`, `div_10000_u32_magic`, and `<u32 as core::fmt::Display>::fmt`
(`u32_display_core_ok`, `u32_display_bytes_sym_ok`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp_sepConj ptsTo ptsToU32 ptsToUninit ptsTo_append ptsTo_nil
  ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_mono_right sepExists_mono)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (FmtWriteVtable defaultFmtFlags fmtArgSpec fmtWriteStrSpec_frameX16
  fmtWriteStrSpec_frameX30 formatterBytes lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  padIntegralSpec padIntegralSpec_frameX16 padIntegralSpec_frameX30 pad_integral_sym_ok
  rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom
  rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom)
open VerifiedLibraries.RustStd.Pure (decDigitsLut decDigitsLut_length decDigitsLut_odd
  decDigitsLut_pair digitAscii div_100_magic formatDecimalNat_100_to_999
  formatDecimalNat_10_to_99 formatDecimalNat_ge_1000 formatDecimalNat_lt_10
  fourDigitsAscii twoDigitsAscii)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement
  PanicHookChunk4 PanicHookChunk5)
open LibsignalBinary.Generated.Runtime (
  rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_uninit_full)

attribute [local simp] fmtWriteStrSpec_frameX16 fmtWriteStrSpec_frameX30
  padIntegralSpec_frameX16 padIntegralSpec_frameX30

private abbrev u32DispAtom := rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
private abbrev lutAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

/-! ## 1. Byte-Tracking Callback Bundle & Pure Reciprocal Helpers -/

/-- Append-only `core::fmt::Arguments` callback contract on byte-stream state `List (BitVec 8)`. -/
@[expose] def fmtBytesArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (valPtr fmtPtr dataPtr : BitVec 64)
    (s : List (BitVec 8)) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false → s' = s ++ argBytes) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtBytesArgSpec

/-- Any `fmtArgSpec` contract on an append-only byte-stream `FmtWriteVtable` entails `fmtBytesArgSpec`. -/
theorem fmtBytesArgSpec_of_fmtArgSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (valPtr fmtPtr dataPtr : BitVec 64) (s : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx
      (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit entry ctx
      (fmtBytesArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s) :=
  AbiCallOk.conseq
    (spec := fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => by
    dsimp only [fmtArgSpec, fmtBytesArgSpec]; sep_cancel
    exact sepExists_mono fun failed => sepExists_mono fun s' =>
      pure_sepConj_elim_left fun ⟨hw, htr⟩ =>
        pure_sepConj_intro_left ⟨fun hf => happend s argBytes s' (hf ▸ hw), htr⟩ Entails.rfl) hok

/-- Reciprocal-multiplication identity for `u32 / 10000` (`0xd1b71759`, shift `45`). -/
theorem div_10000_u32_magic {n : Nat} (hn : n < 2 ^ 32) :
    (n * 0xd1b71759) / 2 ^ 45 = n / 10000 := by
  have h1 := (Nat.div_add_mod n 10000).symm
  have h2 : n % 10000 < 10000 := Nat.mod_lt n (by decide)
  have h3 : n / 10000 ≤ 429496 := by omega
  have hm : n * 3518437209 = (n / 10000) * 35184372088832 +
      (1168 * (n / 10000) + (n % 10000) * 3518437209) := by omega
  rw [show (2 ^ 45 : Nat) = 35184372088832 by decide, hm, Nat.add_comm ((n / 10000) * _),
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]

set_option maxRecDepth 4000 in
private theorem lut_bytes_eq : lutAtom.bytes = decDigitsLut := by decide

private theorem drop_take1_getD :
    ∀ (l : List (BitVec 8)) (i : Nat), i < l.length → (l.drop i).take 1 = [l.getD i 0#8]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => drop_take1_getD xs i (by simp at hi; omega)

set_option maxRecDepth 4000 in
private theorem lut_extract_pair {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lutAtom pl ⊢
      ptsTo (pl.atomAddr lutAtom.id + BitVec.ofNat 64 (2 * k)) .discarded (twoDigitsAscii k) := by
  have hex := roDataAtomLoaded_extract_slice (atom := lutAtom) (pl := pl) (off := 2 * k) (len := 2)
    (by change 2 * k + 2 ≤ 200; omega) rfl (by decide)
  rwa [lut_bytes_eq, decDigitsLut_pair hk] at hex

set_option maxRecDepth 4000 in
private theorem lut_extract_odd {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lutAtom pl ⊢
      ptsTo (pl.atomAddr lutAtom.id + BitVec.ofNat 64 (2 * k + 1)) .discarded
        [digitAscii (k % 10)] := by
  have hex := roDataAtomLoaded_extract_slice (atom := lutAtom) (pl := pl) (off := 2 * k + 1)
    (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide)
  have hlen : 2 * k + 1 < decDigitsLut.length := by rw [decDigitsLut_length]; omega
  rwa [lut_bytes_eq, drop_take1_getD _ _ hlen, decDigitsLut_odd hk] at hex

private theorem trunc32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_mod]

private theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)])

private theorem umull_lsr45_div10000 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n * 0xd1b71759#64) >>> 45 = BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (0xd1b71759#64 : BitVec 64).toNat = 0xd1b71759 from rfl,
    Nat.mod_eq_of_lt (by omega : n * 0xd1b71759 < 2 ^ 64), Nat.shiftRight_eq_div_pow,
    div_10000_u32_magic hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem div100_chain_w32 {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 = BitVec.ofNat 32 (r / 100) := by
  have h1 : ((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) = BitVec.ofNat 32 (r / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 32)]
    change (r >>> 2) &&& (2 ^ 14 - 1) = (r / 4) % 2 ^ 32
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r / 4 < 2 ^ 32), show (5243#32 : BitVec 32).toNat = 5243 from rfl,
    Nat.mod_eq_of_lt (by omega : (r / 4) * 5243 < 2 ^ 32), Nat.shiftRight_eq_div_pow,
    show 2 ^ 17 = 131072 from rfl, div_100_magic hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem mod_msub_w32 (d n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / d) * BitVec.ofNat 32 d = BitVec.ofNat 32 (n % d) := by
  conv => lhs; arg 1; rw [show n = (n / d) * d + n % d from (Nat.div_add_mod' n d).symm]
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) :
    BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) :=
  BitVec.eq_of_toNat_eq (by simp [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)])

private theorem and_ffff_ofNat64 {k : Nat} (hk : k < 100) :
    BitVec.ofNat 64 k &&& 0xffff#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change k &&& (2 ^ 16 - 1) = k
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem ubfiz_digit_eq {q : Nat} (hq : q < 10) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.ofNat 64 q)) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) =
      BitVec.ofNat 64 (2 * q) :=
  (by decide : ∀ j : Fin 10, BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) &&&
    BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) = BitVec.ofNat 64 (2 * j.val)) ⟨q, hq⟩

private theorem leBytes16_twoDigits {k : Nat} (hk : k < 100) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii k) 0 2) 0))) =
    twoDigitsAscii k :=
  (by decide +kernel : ∀ j : Fin 100,
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii j.val) 0 2) 0))) =
    twoDigitsAscii j.val) ⟨k, hk⟩

private theorem buf_split_uninit (bufPtr : BitVec 64) {pos k : Nat} (hk : k ≤ pos) (hp : pos ≤ 10) :
    ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - k) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - k)) k) := by
  rw [← ptsToUninit_add (by omega), Nat.sub_add_cancel hk]

private theorem buf_sub_nat {pos k : Nat} (hk : k ≤ pos) :
    BitVec.ofNat 64 pos - BitVec.ofNat 64 k = BitVec.ofNat 64 (pos - k) := by
  conv => lhs; arg 1; rw [show pos = (pos - k) + k by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem buf_merge_ptsTo (bufPtr : BitVec 64) {pos k : Nat} {pre suf : List (BitVec 8)}
    (hk : pre.length = k) (hlo : k ≤ pos) (hlen : pos + suf.length = 10) :
    (ptsTo (bufPtr + BitVec.ofNat 64 (pos - k)) .full pre ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suf) =
    ptsTo (bufPtr + BitVec.ofNat 64 (pos - k)) .full (pre ++ suf) := by
  have hstep : (bufPtr + BitVec.ofNat 64 (pos - k)) + BitVec.ofNat 64 pre.length =
      bufPtr + BitVec.ofNat 64 pos := by
    rw [hk, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel hlo]
  rw [← hstep]; exact (ptsTo_append (by omega)).symm

private theorem bv64_slot_off (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) :
    ((base + (BitVec.ofNat 64 pos - 10#64)) + 6#64 = base + BitVec.ofNat 64 (pos - 4)) ∧
    ((base + (BitVec.ofNat 64 pos - 10#64)) + 8#64 = (base + BitVec.ofNat 64 (pos - 4)) + 2#64) ∧
    ((BitVec.ofNat 64 pos - 10#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 10#64) := by
  have h4 : BitVec.ofNat 64 pos = BitVec.ofNat 64 (pos - 4) + 4#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hlo]
  rw [h4]; refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-! ## 2. Callback-Parameterized `<u32 as Display>::fmt` Machine-Code Verification -/

/-- Callback contract for `Formatter::pad_integral` invoked at the end of `<u32 as Display>::fmt`. -/
@[expose] def u32PadCallSpec (extraStack : Nat) (fmtPtr digitsPtr : BitVec 64)
    (digits : List (BitVec 8)) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := extraStack
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗ ptsTo digitsPtr .full digits ∗ fmtPre
  post := fun _ rb' => ptsTo digitsPtr .full digits ∗ fmtPost rb'.x0

#derive_abi_frames u32PadCallSpec

/-- Generic `<u32 as Display>::fmt` contract parameterized by `Formatter` pre/post resources. -/
@[expose] def u32DisplayCoreSpec (extraStack : Nat) (valPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 32) (fmtPtr : BitVec 64) (fmtPre : SepProp)
    (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 32 + extraStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ fmtPre
  post := fun _ rb' => ptsToU32 valPtr vdq v ∗ fmtPost rb'.x0

#derive_abi_frames u32DisplayCoreSpec

attribute [local simp] u32PadCallSpec_frameX16 u32PadCallSpec_frameX30

private def U32DispSaved (rb rb_mid : MachineRegs) (fmtPtr : BitVec 64) : Prop :=
  rb_mid.sp = rb.sp - 32#64 ∧ rb_mid.x1 = fmtPtr ∧ rb_mid.simd = rb.simd ∧
  CalleeSavedPreserved rb { rb_mid with x29 := rb.x29, sp := rb.sp }

private theorem u32Saved_step {rb r1 r2 : MachineRegs} {fmtPtr : BitVec 64}
    (h : U32DispSaved rb r1 fmtPtr) (hsp : r2.sp = rb.sp - 32#64 := by rfl)
    (hx1 : r2.x1 = r1.x1 := by rfl) (hsimd : r2.simd = r1.simd := by rfl)
    (hcs : CalleeSavedPreserved { r1 with x29 := rb.x29, sp := rb.sp }
      { r2 with x29 := rb.x29, sp := rb.sp } := by exact {}) :
    U32DispSaved rb r2 fmtPtr :=
  ⟨hsp, hx1.trans h.2.1, hsimd.trans h.2.2.1, CalleeSavedPreserved.trans h.2.2.2 hcs⟩

private def U32LoopRegs (pl : LinkPlacement) (bufPtr : BitVec 64) (v : BitVec 32)
    (rb_m : MachineRegs) : Prop :=
  rb_m.x8 = pl.atomAddr lutAtom.id ∧ rb_m.x9.truncate 32 = v ∧
  rb_m.x12.truncate 32 = 0xd1b71759#32 ∧ rb_m.x13.truncate 32 = 10000#32 ∧
  rb_m.x14.truncate 32 = 5243#32 ∧ rb_m.x15.truncate 32 = 100#32 ∧
  rb_m.x16 = bufPtr ∧ rb_m.x17.truncate 32 = 9999999#32

private structure U32DispEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (bufPtr valPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 32) (fmtPtr : BitVec 64) (extraStack : Nat) (fmtPre : SepProp)
    (fmtPost : BitVec 64 → SepProp) (rb : MachineRegs) : Prop where
  hsp : rb.sp.toNat % 16 = 0
  hsp_bound : 32 ≤ rb.sp.toNat
  hbuf_eq : (rb.sp - 32#64) + 6#64 = bufPtr
  hbuf_bnd : bufPtr.toNat + 10 ≤ 2 ^ 64
  hcap_pad : extraStack ≤ (32 + extraStack) - 32
  hplPh : PanicHookPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded u32DispAtom pl
  hctxPh : ctx ⊢ PanicHookLoadedCtx pl
  hpad : ∀ (digitsPtr : BitVec 64) (digits : List (BitVec 8)),
    digits = formatDecimalNat v.toNat → digits.length ≤ 10 →
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (u32PadCallSpec extraStack fmtPtr digitsPtr digits fmtPre fmtPost)

section U32Helpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {bufPtr valPtr : BitVec 64} {vdq : Dfrac} {v : BitVec 32} {fmtPtr : BitVec 64}
  {extraStack : Nat} {fmtPre : SepProp} {fmtPost : BitVec 64 → SepProp} {rb : MachineRegs}

private abbrev U32DispEnv.frame
    (_E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (pos : Nat) (suffixBs : List (BitVec 8)) : SepProp :=
  StackBelow (rb.sp - 32#64) ((32 + extraStack) - 32) ∗ ptsToUninit (rb.sp - 32#64) 6 ∗
  ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs ∗
  ptsTo ((rb.sp - 32#64) + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU32 valPtr vdq v ∗ fmtPre

private abbrev U32DispEnv.post
    (_E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (32 + extraStack) ∗
    (u32DisplayCoreSpec extraStack valPtr vdq v fmtPtr fmtPre fmtPost).post rb rb'

private abbrev U32DispEnv.reaches
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (off : BitVec 64) (rb_m : MachineRegs) (pos : Nat) (suffixBs : List (BitVec 8)) : Prop :=
  Reaches onExit (pl.atomAddr u32DispAtom.id + off) (ctx ∗ regsOwn rb_m ∗ E.frame pos suffixBs) E.post

private theorem U32DispEnv.hlut
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb) :
    ctx ⊢ RODataAtomLoaded lutAtom pl :=
  Entails.trans E.hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)

private theorem hubfx_w32 (w : BitVec 32) : BitVec.truncate 32
    (BitVec.zeroExtend 64 w >>> 2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) =
    (w >>> 2) &&& 0x3fff#32 := by
  rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1) = 0x3fff#64 by decide]; bv_solve

private theorem hlsr17_w32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 17) = w >>> 17 := by bv_solve

private theorem htz_w32 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_solve

private theorem u32_disp_at_fc
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (pos : Nat) (digits : List (BitVec 8)) (rb_mid : MachineRegs)
    (hpos_le : pos ≤ 9) (hpos_len : pos + digits.length = 10)
    (hdigits_eq : digits = formatDecimalNat v.toNat)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    E.reaches 0xfc#64 rb_mid pos digits := by
  have _hsp := E.hsp; have _hspb := E.hsp_bound; have _hcap := E.hcap_pad; have _hcode := E.hcode
  have hbuf_eq := E.hbuf_eq; have hven_call := E.hplPh.no_veneers u32DispAtom.id 0x11c
  have hdig_bnd : (bufPtr + BitVec.ofNat 64 pos).toNat + digits.length ≤ 2 ^ 64 := by
    have := E.hbuf_bnd; bv_omega
  have hsub10 : BitVec.zeroExtend 64 (BitVec.truncate 32 10#64) - BitVec.ofNat 64 pos =
      BitVec.ofNat 64 digits.length := by
    change 10#64 - BitVec.ofNat 64 pos = _
    rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 pos + BitVec.ofNat 64 digits.length by
      rw [← BitVec.ofNat_add, hpos_len], BitVec.add_comm, BitVec.add_sub_cancel]
  have hpad := E.hpad (bufPtr + BitVec.ofNat 64 pos) digits hdigits_eq (by omega)
  dsimp only [U32DispEnv.reaches, U32DispEnv.frame]; sym_steps 8
  rw [hsaved.1, hbuf_eq, hsaved.2.1, hx10, hsub10]
  sym_call hpad
  refine reaches_uninit_full (bufPtr + BitVec.ofNat 64 pos) digits (by sep_cancel; exact Entails.rfl) ?_
  have hu16 : (ptsToUninit (rb.sp - 32#64) 6 ∗ ptsToUninit bufPtr pos ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 pos) digits.length) = ptsToUninit (rb.sp - 32#64) 16 := by
    have h0 := (ptsToUninit_add (addr := bufPtr) (m := pos) (n := digits.length) (by omega)).symm
    rw [hpos_len] at h0; rw [h0, ← hbuf_eq]
    exact (ptsToUninit_add (addr := rb.sp - 32#64) (m := 6) (n := 10) (by decide)).symm
  sym_bind_regs rb_ret0
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_ret0 ∗ StackBelow (rb.sp - 32#64) (32 + extraStack - 32) ∗
      ptsToUninit (rb.sp - 32#64) 16 ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsToU32 valPtr vdq v ∗ fmtPost rb_ret.x0)
    (by rw [← hu16]; sep_perm) ?_
  have hcs_s := hsaved.2.2.2
  have hsimd := hsaved.2.2.1
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  rw [hsimd] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  dsimp only [rb_ret0]
  sym_steps 2; sym_stack_free
  rw [hcs_s.x19_eq, hcs_s.x20_eq, hcs_s.x21_eq, hcs_s.x22_eq, hcs_s.x23_eq,
    hcs_s.x24_eq, hcs_s.x25_eq, hcs_s.x26_eq, hcs_s.x27_eq, hcs_s.x28_eq]
  unfold U32DispEnv.post; dsimp only [u32DisplayCoreSpec]
  sym_bind_regs rb_end
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp (32 + extraStack) ∗
      (ptsToU32 valPtr vdq v ∗ fmtPost rb_ret.x0)) (by dsimp only [ptsToU32]; sep_perm) ?_
  dsimp only [rb_end]; norm_regs; sym_ret

private theorem u32_disp_at_e4
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hq : q < 10) (hpos_lo : 1 ≤ pos) (hpos_len : pos + suffixBs.length = 10)
    (hinv : [digitAscii q] ++ suffixBs = formatDecimalNat v.toNat)
    (hx8 : rb_mid.x8 = pl.atomAddr lutAtom.id)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    E.reaches 0xe4#64 rb_mid pos suffixBs := by
  have _hcode := E.hcode
  dsimp only [U32DispEnv.reaches, U32DispEnv.frame]
  rw [buf_split_uninit bufPtr hpos_lo (by omega)]
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans E.hlut (lut_extract_odd (k := q) (by omega)))
  sym_steps 4; rw [hx8, hx10, hx11, hsaved.1, E.hbuf_eq, buf_sub_nat hpos_lo, ubfiz_digit_eq hq]
  sym_steps 2; rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (digitAscii (q % 10))) = digitAscii (q % 10) by bv_solve]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (u32_disp_at_fc E (pos - 1) ([digitAscii (q % 10)] ++ suffixBs) _
      (by omega) (by simp; omega) (by rwa [Nat.mod_eq_of_lt hq]) rfl (u32Saved_step hsaved))
  dsimp only [U32DispEnv.frame]
  rw [← buf_merge_ptsTo bufPtr (k := 1) (pre := [digitAscii (q % 10)]) rfl hpos_lo hpos_len]; sep_cancel

private theorem u32_disp_at_dc
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hq : q < 10) (hpos_len : pos + suffixBs.length = 10)
    (hcases : (v = 0#32 ∧ q = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
      (v ≠ 0#32 ∧ q = 0 ∧ pos ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ q ∧ 1 ≤ pos))
    (hinv : (if q = 0 ∧ v ≠ 0#32 then [] else formatDecimalNat q) ++ suffixBs =
      formatDecimalNat v.toNat)
    (hx8 : rb_mid.x8 = pl.atomAddr lutAtom.id) (hx9 : rb_mid.x9.truncate 32 = v)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    E.reaches 0xdc#64 rb_mid pos suffixBs := by
  have _hcode := E.hcode; dsimp only [U32DispEnv.reaches]; sym_branch hcbz9
  · rw [hx9] at hcbz9; have hv0 : v = 0#32 := beq_iff_eq.mp hcbz9
    rcases hcases with ⟨_, rfl, rfl, rfl⟩ | ⟨hvne, _, _⟩ | ⟨hvne, _, _⟩
    · exact u32_disp_at_e4 E 0 10 [] _ hq (by decide) hpos_len
        (by simp [hv0, formatDecimalNat_lt_10 (by decide : 0 < 10)]) hx8 hx10 hx11 hsaved
    · exact absurd hv0 hvne
    · exact absurd hv0 hvne
  · rw [hx9] at hcbz9; have hvne : v ≠ 0#32 := fun h0 => by subst h0; simp at hcbz9
    sym_branch hcbz11
    · rw [hx11] at hcbz11
      have hq0 : q = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz11)
        rwa [trunc32_ofNat64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      rcases hcases with ⟨hv0, _, _, _⟩ | ⟨_, _, hpos_le⟩ | ⟨_, hq1, _⟩
      · exact absurd hv0 hvne
      · exact u32_disp_at_fc E pos suffixBs _ hpos_le hpos_len (by simpa [hq0, hvne] using hinv) hx10 hsaved
      · omega
    · rw [hx11] at hcbz11; have hq_ne : q ≠ 0 := fun hq0 => by subst hq0; simp at hcbz11
      rcases hcases with ⟨hv0, _, _, _⟩ | ⟨_, hq0, _⟩ | ⟨_, _, hpos_lo⟩
      · exact absurd hv0 hvne
      · exact absurd hq0 hq_ne
      · exact u32_disp_at_e4 E q pos suffixBs _ hq hpos_lo hpos_len
          (by simpa [hq_ne, formatDecimalNat_lt_10 hq] using hinv) hx8 hx10 hx11 hsaved

private theorem u32_disp_at_ac
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hvne : v ≠ 0#32) (hq_lo : 10 ≤ q) (hq_pos : (q < 100 ∧ 2 ≤ pos) ∨ (q < 1000 ∧ 3 ≤ pos))
    (hpos_len : pos + suffixBs.length = 10)
    (hinv : formatDecimalNat q ++ suffixBs = formatDecimalNat v.toNat)
    (hx8 : rb_mid.x8 = pl.atomAddr lutAtom.id) (hx9 : rb_mid.x9.truncate 32 = v)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    E.reaches 0xac#64 rb_mid pos suffixBs := by
  have _hcode := E.hcode; have hr_lt : q % 100 < 100 := Nat.mod_lt q (by decide)
  have hlut_pair : ctx ⊢ ptsTo (pl.atomAddr lutAtom.id + (BitVec.ofNat 64 (q % 100) <<< 1))
      .discarded (twoDigitsAscii (q % 100)) := by
    rw [shl1_ofNat64 hr_lt]; exact Entails.trans E.hlut (lut_extract_pair hr_lt)
  dsimp only [U32DispEnv.reaches, U32DispEnv.frame]
  rw [buf_split_uninit bufPtr (k := 2) (by omega) (by omega)]
  apply Reaches.with_ctx_ptsTo_discarded hlut_pair
  sym_steps 9; rw [hx8, hx10, hx11, hsaved.1, E.hbuf_eq, buf_sub_nat (k := 2) (by omega)]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
    trunc32_ofNat64, hubfx_w32, show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
    show BitVec.truncate 32 5243#64 = 5243#32 from rfl, show BitVec.truncate 32 100#64 = 100#32 from rfl,
    hlsr17_w32, div100_chain_w32 (by omega : q < 10000), mod_msub_w32 100,
    zext64_ofNat32 (by omega : q / 100 < 2 ^ 32), zext64_ofNat32 (by omega : q % 100 < 2 ^ 32),
    and_ffff_ofNat64 hr_lt]
  sym_steps 3
  let twoBs := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
    (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii (q % 100)) 0 2) 0)))
  have htwo_eq : twoBs = twoDigitsAscii (q % 100) := leBytes16_twoDigits hr_lt
  have hq1_eq : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (q / 100))))) =
      BitVec.ofNat 64 (q / 100) := by
    simp only [show BitVec.truncate 32 0#64 = 0#32 from rfl, show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
      BitVec.zero_or, trunc32_ofNat64, zext64_ofNat32 (by omega : q / 100 < 2 ^ 32)]
  have hcases_next :
      (v = 0#32 ∧ q / 100 = 0 ∧ pos - 2 = 10 ∧ twoBs ++ suffixBs = []) ∨
        (v ≠ 0#32 ∧ q / 100 = 0 ∧ pos - 2 ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ q / 100 ∧ 1 ≤ pos - 2) := by
    by_cases hq0 : q / 100 = 0
    · exact Or.inr (Or.inl ⟨hvne, hq0, by omega⟩)
    · exact Or.inr (Or.inr ⟨hvne, by omega, by omega⟩)
  have hinv_next :
      (if q / 100 = 0 ∧ v ≠ 0#32 then [] else formatDecimalNat (q / 100)) ++ (twoBs ++ suffixBs) =
        formatDecimalNat v.toNat := by
    rw [htwo_eq]
    by_cases hq0 : q / 100 = 0
    · simp only [hq0, hvne, ne_eq, not_false_eq_true, and_self, ↓reduceIte, List.nil_append]
      rwa [Nat.mod_eq_of_lt (by omega : q < 100), ← formatDecimalNat_10_to_99 hq_lo (by omega)]
    · simp only [hq0, false_and, ↓reduceIte, ← List.append_assoc]
      rwa [formatDecimalNat_lt_10 (by omega : q / 100 < 10), List.singleton_append,
        ← formatDecimalNat_100_to_999 (by omega) (by rcases hq_pos with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega)]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (u32_disp_at_dc E (q / 100) (pos - 2) (twoBs ++ suffixBs) _ (by omega)
      (by rw [List.length_append, show twoBs.length = 2 from rfl]; omega)
      hcases_next hinv_next rfl hx9 rfl hq1_eq (u32Saved_step hsaved))
  dsimp only [U32DispEnv.frame]
  rw [← buf_merge_ptsTo bufPtr (k := 2) (pre := twoBs) rfl (by omega) hpos_len]; sep_cancel

private theorem u32_disp_step_48
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (n pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hn_lo : 1000 ≤ n) (hn_hi : n < 2 ^ 32) (hpos_lo : 4 ≤ pos) (hpos_len : pos + suffixBs.length = 10)
    (hloop : U32LoopRegs pl bufPtr v rb_mid)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos - 10#64)
    (hx11 : rb_mid.x11.truncate 32 = BitVec.ofNat 32 n)
    (hsaved : U32DispSaved rb rb_mid fmtPtr)
    (hk : ∀ (fourBs : List (BitVec 8)) (rb_next : MachineRegs),
      fourBs.length = 4 → fourBs = fourDigitsAscii (n % 10000) →
      U32LoopRegs pl bufPtr v rb_next →
      rb_next.x10 = BitVec.ofNat 64 (pos - 4) - 10#64 →
      rb_next.x11 = BitVec.ofNat 64 (n / 10000) →
      rb_next.pstate = AtomSep.subPState (BitVec.ofNat 32 n) 9999999#32 →
      U32DispSaved rb rb_next fmtPtr →
      E.reaches 0x88#64 rb_next (pos - 4) (fourBs ++ suffixBs)) :
    E.reaches 0x48#64 rb_mid pos suffixBs := by
  have _hcode := E.hcode; have _ := hn_lo
  have hsplit4 : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 4)) 2 ∗
        ptsToUninit ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 2#64) 2) := by
    rw [buf_split_uninit bufPtr hpos_lo (by omega), ptsToUninit_add (m := 2) (n := 2) (by decide)]
  have hr : n % 10000 < 10000 := Nat.mod_lt n (by decide)
  have hhi_lt : (n % 10000) / 100 < 100 := by omega
  have hlo_lt : (n % 10000) % 100 < 100 := Nat.mod_lt (n % 10000) (by decide)
  have hlut_hi : ctx ⊢ ptsTo
      (pl.atomAddr lutAtom.id + (((BitVec.ofNat 64 ((n % 10000) / 100)).truncate 32).zeroExtend 64 <<< 1))
      .discarded (twoDigitsAscii ((n % 10000) / 100)) := by
    rw [trunc32_ofNat64, zext64_ofNat32 (by omega), shl1_ofNat64 hhi_lt]
    exact Entails.trans E.hlut (lut_extract_pair hhi_lt)
  have hlut_lo : ctx ⊢ ptsTo (pl.atomAddr lutAtom.id + (BitVec.ofNat 64 ((n % 10000) % 100) <<< 1))
      .discarded (twoDigitsAscii ((n % 10000) % 100)) := by
    rw [shl1_ofNat64 hlo_lt]; exact Entails.trans E.hlut (lut_extract_pair hlo_lt)
  rcases hloop with ⟨hx8, hx9, hx12, hx13, hx14, hx15, hx16, hx17⟩
  rcases bv64_slot_off bufPtr hpos_lo with ⟨hsl6, hsl8, hsub4⟩
  dsimp only [U32DispEnv.reaches, U32DispEnv.frame]; rw [hsplit4]; sym_steps 11
  rw [hx8, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17]
  have hx11_mul : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * BitVec.zeroExtend 64 0xd1b71759#32) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
    rw [zext64_ofNat32 hn_hi, show BitVec.zeroExtend 64 0xd1b71759#32 = 0xd1b71759#64 from rfl,
      umull_lsr45_div10000 hn_hi]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
    show BitVec.truncate 32 0#64 = 0#32 from rfl, show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
    BitVec.zero_or, htz_w32, hx11_mul, trunc32_ofNat64, mod_msub_w32 10000, hubfx_w32, BitVec.zero_add,
    hlsr17_w32, div100_chain_w32 hr, mod_msub_w32 100,
    zext64_ofNat32 (by omega : (n % 10000) / 100 < 2 ^ 32),
    zext64_ofNat32 (by omega : (n % 10000) % 100 < 2 ^ 32)]
  apply Reaches.with_ctx_ptsTo_discarded hlut_hi
  apply Reaches.with_ctx_ptsTo_discarded hlut_lo
  sym_step; rw [← hsl6]; sym_step; rw [hsl6]
  sym_step; rw [and_ffff_ofNat64 hlo_lt]
  sym_step; rw [← hsl8]; sym_step; rw [hsl8]
  let hiBs := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
    (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii ((n % 10000) / 100)) 0 2) 0)))
  let loBs := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
    (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii ((n % 10000) % 100)) 0 2) 0)))
  have hmerge4 : (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full hiBs ∗
      ptsTo ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 2#64) .full loBs ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full ((hiBs ++ loBs) ++ suffixBs) := by
    have hm1 := (ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (pos - 4)) (dq := .full)
      (bs1 := hiBs) (bs2 := loBs) (by simp [hiBs, loBs])).symm
    rw [show hiBs.length = 2 from rfl] at hm1; rw [← sepConj_assoc, hm1]
    exact buf_merge_ptsTo bufPtr (k := 4) (pre := hiBs ++ loBs) rfl hpos_lo hpos_len
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (hk (hiBs ++ loBs) _ rfl (by dsimp only [hiBs, loBs]; rw [leBytes16_twoDigits hhi_lt, leBytes16_twoDigits hlo_lt]; rfl)
      ⟨rfl, hx9, hx12, hx13, hx14, hx15, rfl, hx17⟩ hsub4 rfl rfl (u32Saved_step hsaved hsaved.1))
  dsimp only [U32DispEnv.frame]; rw [← hmerge4]; sep_cancel

private theorem u32_disp_at_8c
    (E : U32DispEnv onExit pl ctx bufPtr valPtr vdq v fmtPtr extraStack fmtPre fmtPost rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hvne : v ≠ 0#32) (hq_pos : (q < 100 ∧ 2 ≤ pos) ∨ (q < 1000 ∧ 3 ≤ pos)) (hpos9 : pos ≤ 9)
    (hpos_len : pos + suffixBs.length = 10)
    (hinv : (if q = 0 then [] else formatDecimalNat q) ++ suffixBs = formatDecimalNat v.toNat)
    (hx8 : rb_mid.x8 = pl.atomAddr lutAtom.id) (hx9 : rb_mid.x9.truncate 32 = v)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos - 10#64) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    E.reaches 0x8c#64 rb_mid pos suffixBs := by
  have _hcode := E.hcode; dsimp only [U32DispEnv.reaches]
  sym_steps 2; rw [hx10, BitVec.sub_add_cancel]; sym_branch hhi9
  · rw [hx11] at hhi9
    have hq_gt9 : 9 < q := by
      simp only [decide_eq_true_eq, BitVec.lt_def, trunc32_ofNat64, BitVec.toNat_ofNat] at hhi9; omega
    exact u32_disp_at_ac E q pos suffixBs _ hvne (by omega) hq_pos hpos_len
      (by simpa [show q ≠ 0 by omega] using hinv) hx8 hx9 rfl hx11 (u32Saved_step hsaved hsaved.1)
  · rw [hx11] at hhi9
    have hq_le9 : q ≤ 9 := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, trunc32_ofNat64, BitVec.toNat_ofNat] at hhi9; omega
    sym_step
    have hdc : (v = 0#32 ∧ q = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
        (v ≠ 0#32 ∧ q = 0 ∧ pos ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ q ∧ 1 ≤ pos) := by
      by_cases hq0 : q = 0
      · exact Or.inr (Or.inl ⟨hvne, hq0, hpos9⟩)
      · exact Or.inr (Or.inr ⟨hvne, by omega, by omega⟩)
    exact u32_disp_at_dc E q pos suffixBs _ (by omega) hpos_len hdc (by simpa [hvne] using hinv)
      hx8 hx9 rfl hx11 (u32Saved_step hsaved hsaved.1)

end U32Helpers

/-- Generic symbol-level `AbiCallOk` for `<u32 as core::fmt::Display>::fmt`. -/
theorem u32_display_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32) (fmtPtr : BitVec 64)
    (extraStack : Nat) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (hpad : ∀ (digitsPtr : BitVec 64) (digits : List (BitVec 8)),
      digits = formatDecimalNat v.toNat → digits.length ≤ 10 →
      AbiCallOk onExit
        (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (u32PadCallSpec extraStack fmtPtr digitsPtr digits fmtPre fmtPost)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt")
      ctx (u32DisplayCoreSpec extraStack valPtr vdq v fmtPtr fmtPre fmtPost) := by
  rw [hplEx.sym_u32_display]
  have hcode : ctx ⊢ CodeAtomLoaded u32DispAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [u32DisplayCoreSpec, ptsToU32]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + extraStack) ∗ ptsTo valPtr vdq (leBytes32 v) ∗ fmtPre))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  subst hx0; sym_stack_alloc 32
  let bufPtr := (rb.sp - 32#64) + 6#64
  have hbuf_bnd : bufPtr.toNat + 10 ≤ 2 ^ 64 := by dsimp only [bufPtr]; bv_omega
  have E : U32DispEnv onExit pl ctx bufPtr rb.x0 vdq v fmtPtr extraStack fmtPre fmtPost rb :=
    ⟨hsp, hsp_bound, rfl, hbuf_bnd, by omega, hplPh, hcode, hctxPh, hpad⟩
  have hv_lt : v.toNat < 2 ^ 32 := v.isLt
  have hv_zext : BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)])
  have htz : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by bv_solve
  have hw11_eq : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) =
      BitVec.zeroExtend 64 v := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, htz]
  sym_steps 7
  rw [show LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId =
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id from rfl,
    hplEx.alias_lanon_203, ptsToUninit_add (addr := rb.sp - 32#64) (m := 6) (n := 10) (by decide)]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (Q2 := E.frame 10 [])
    (by dsimp only [U32DispEnv.frame]; rw [show BitVec.ofNat 64 10 = 10#64 from rfl, ptsTo_nil, emp_sepConj]; sep_perm))) ?_
  have hc9999999 : (9999999#32 : BitVec 32).toNat = 9999999 := by decide
  sym_branch hlo1000
  · have hv1000 : v.toNat < 1000 := by
      simp only [decide_eq_true_eq, BitVec.lt_def, show (BitVec.truncate 32 1000#64).toNat = 1000 by decide] at hlo1000; omega
    sym_steps 2; rw [hw11_eq]; sym_step; sym_branch hbls
    · have hv9 : v.toNat < 10 := by
        simp only [decide_eq_true_eq, BitVec.le_def, show (BitVec.truncate 32 9#64).toNat = 9 by decide] at hbls; omega
      have hcases : (v = 0#32 ∧ v.toNat = 0 ∧ 10 = 10 ∧ ([] : List (BitVec 8)) = []) ∨
          (v ≠ 0#32 ∧ v.toNat = 0 ∧ 10 ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ v.toNat ∧ 1 ≤ 10) := by
        by_cases hv0 : v = 0#32
        · exact Or.inl ⟨hv0, by subst hv0; rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨hv0, Nat.pos_of_ne_zero (fun hz => hv0 (BitVec.eq_of_toNat_eq hz)), by decide⟩)
      have hnot : ¬ (v.toNat = 0 ∧ v ≠ 0#32) := fun ⟨hz, hne⟩ => hne (BitVec.eq_of_toNat_eq hz)
      exact u32_disp_at_dc E v.toNat 10 [] _ hv9 (by decide) hcases (by simp [hnot])
        rfl htz rfl hv_zext ⟨rfl, hx1, rfl, {}⟩
    · have hv10 : 10 ≤ v.toNat := by
        simp only [decide_eq_false_iff_not, BitVec.le_def, show (BitVec.truncate 32 9#64).toNat = 9 by decide] at hbls; omega
      exact u32_disp_at_ac E v.toNat 10 [] _ (fun h0 => by subst h0; simp at hv10) hv10
        (Or.inr ⟨hv1000, by decide⟩) (by decide) (List.append_nil _) rfl htz rfl hv_zext ⟨rfl, hx1, rfl, {}⟩
  · have hv1000 : 1000 ≤ v.toNat := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, show (BitVec.truncate 32 1000#64).toNat = 1000 by decide] at hlo1000; omega
    have hvne : v ≠ 0#32 := fun h0 => by subst h0; simp at hv1000
    sym_steps 10; rw [hw11_eq]
    refine u32_disp_step_48 E v.toNat 10 [] _ hv1000 hv_lt (by decide) (by decide)
      ⟨rfl, htz, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
        by dsimp only; decide, rfl, by dsimp only; decide⟩ (by dsimp only; decide)
      (by dsimp only; rw [htz, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ⟨rfl, hx1, rfl, {}⟩
      fun fourBs1 rb1 hlen1 hfour1 hloop1 hx10_1 hx11_1 hpst1 hsaved1 => ?_
    dsimp only [U32DispEnv.reaches]; simp only [List.append_nil]
    have hinv1 : (if v.toNat / 10000 = 0 then [] else formatDecimalNat (v.toNat / 10000)) ++ fourBs1 =
        formatDecimalNat v.toNat := by rw [hfour1, ← formatDecimalNat_ge_1000 hv1000]
    rw [show rb1 = { rb1 with pstate := AtomSep.subPState (BitVec.ofNat 32 v.toNat) 9999999#32 } by
      cases rb1; dsimp only at hpst1; subst hpst1; rfl]
    sym_branch hhi1
    · have hv_gt : 9999999 < v.toNat := by
        simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, hc9999999] at hhi1; omega
      refine u32_disp_step_48 E (v.toNat / 10000) 6 fourBs1 _ (by omega) (by omega) (by decide) (by omega)
        hloop1 hx10_1 (by dsimp only; rw [hx11_1, trunc32_ofNat64]) (u32Saved_step hsaved1 hsaved1.1)
        fun fourBs2 rb2 hlen2 hfour2 hloop2 hx10_2 hx11_2 hpst2 hsaved2 => ?_
      dsimp only [U32DispEnv.reaches]
      rw [show rb2 = { rb2 with pstate := AtomSep.subPState (BitVec.ofNat 32 (v.toNat / 10000)) 9999999#32 } by
        cases rb2; dsimp only at hpst2; subst hpst2; rfl]
      sym_branch hhi2
      · exfalso
        simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 32), hc9999999] at hhi2; omega
      · have hinv2 : (if (v.toNat / 10000) / 10000 = 0 then [] else formatDecimalNat ((v.toNat / 10000) / 10000)) ++
            (fourBs2 ++ fourBs1) = formatDecimalNat v.toNat := by
          rw [← List.append_assoc, hfour2, ← formatDecimalNat_ge_1000 (by omega : 1000 ≤ v.toNat / 10000)]
          simpa [show v.toNat / 10000 ≠ 0 by omega] using hinv1
        exact u32_disp_at_8c E ((v.toNat / 10000) / 10000) 2 (fourBs2 ++ fourBs1) _
          hvne (Or.inl ⟨by omega, by decide⟩) (by decide) (by simp [hlen1, hlen2]) hinv2
          hloop2.1 hloop2.2.1 hx10_2 hx11_2 (u32Saved_step hsaved2 hsaved2.1)
    · have hv_le : v.toNat ≤ 9999999 := by
        simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, hc9999999] at hhi1; omega
      exact u32_disp_at_8c E (v.toNat / 10000) 6 fourBs1 _ hvne (Or.inr ⟨by omega, by decide⟩)
        (by decide) (by omega) hinv1 hloop1.1 hloop1.2.1 hx10_1 hx11_1 (u32Saved_step hsaved1 hsaved1.1)

/-- Symbol-level `AbiCallOk` for `<u32 as core::fmt::Display>::fmt` on an append-only byte-stream
`FmtWriteVtable`, emitting exact decimal ASCII bytes `Arm64.formatDecimalNat v.toNat`. -/
theorem u32_display_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32) (fmtPtr dataPtr : BitVec 64)
    (s : List (BitVec 8)) (_hval_align : valPtr.toNat % 4 = 0)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt")
      ctx (fmtBytesArgSpec vt (32 + Nat.max 160 vt.stackNeed) (ptsToU32 valPtr vdq v)
        (formatDecimalNat v.toNat) valPtr fmtPtr dataPtr s) := by
  have hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_wp := hplPh.no_veneers rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88
  let fmtPre := ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr s false
  let fmtPost : BitVec 64 → SepProp := fun x0 =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false → s' = s ++ formatDecimalNat v.toNat) ∧
        x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
  refine AbiCallOk.conseq
    (spec := u32DisplayCoreSpec (Nat.max 160 vt.stackNeed) valPtr vdq v fmtPtr fmtPre fmtPost)
    (Nat.le_refl _)
    (fun _ => by dsimp only [fmtBytesArgSpec, u32DisplayCoreSpec, fmtPre]; sep_perm)
    (fun _ _ => by dsimp only [fmtBytesArgSpec, u32DisplayCoreSpec, fmtPost]; sep_perm)
    (u32_display_core_ok valPtr vdq v fmtPtr (Nat.max 160 vt.stackNeed) fmtPre fmtPost
      hplPh hplEx hctxPh hctxEx
      (fun digitsPtr digits hdig _ =>
        AbiCallOk.conseq
          (spec := padIntegralSpec vt fmtPtr dataPtr .full defaultFmtFlags 0#16 digitsPtr .full digits s)
          (Nat.le_refl _)
          (fun _ => by
            dsimp only [u32PadCallSpec, padIntegralSpec, fmtPre]
            exact pure_sepConj_elim_left fun ⟨h0, h1, h3, h4, h5, hb⟩ =>
              pure_sepConj_intro_left
                ⟨h0, h1, h3, h4, h5, hfmt_align, hfmt_bnd, hb, by decide, by decide⟩ (by sep_perm))
          (fun _ _ => by
            dsimp only [u32PadCallSpec, padIntegralSpec, fmtPost]
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo digitsPtr .full digits ∗
              ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗ _) ?_
            exact sepConj_mono_right _ (sepConj_mono_right _ (sepExists_mono fun failed =>
              sepExists_mono fun s' => pure_sepConj_elim_left fun h =>
                pure_sepConj_intro_left ⟨fun hf => hdig ▸ happend s digits s' (hf ▸ h.1), h.2⟩ Entails.rfl)))
          (pad_integral_sym_ok onExit pl ctx vt fmtPtr dataPtr .full defaultFmtFlags 0#16
            digitsPtr .full digits s hplPh.sym_pad_integral hcode_pad hcode_wp hven_wp)))

end LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2
