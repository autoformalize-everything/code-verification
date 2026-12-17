/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLock
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtPad
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtWriteV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# `core::fmt::write` Instantiation on `Adapter<StdoutLock>` for `u64` / `usize` (`Io.StdoutFmtWrite`)

Composes `Io.StdoutFmtPad` (`display_u64_stdout_atom_ok`) with `Io.StdoutLock`
(`adapter_stdout_lock_write_str_atom_ok`) inside `core::fmt::write` on template
`[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`, discharging `coreFmtWriteTargetSpec` whenever
`bufBytes.length + 21 < cap.toNat`:
1. First `write_str` (`formatDecimalNat v.toNat`, length `≤ 20`): buffers the decimal ASCII digits
   into `stdoutRefCellWriter` without flushing (`Pure.lineWriterStep_formatDecimalNat`).
2. Second `write_str` (`[0x0a#8]`, length `1`): flushes `(bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]`
   to `stdoutStream` and resets `stdoutRefCellWriter` to `[]` (`Pure.lineWriterStep_singleton_newline`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `core::fmt::write` on `Adapter<StdoutLock>` for `u64` / `usize` + `"\n"` -/

private theorem ptsTo_split4_template (t : BitVec 64) (dq : Dfrac) :
    ptsTo t dq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo t dq [0xc0#8] ∗ ptsTo (t + 1#64) dq [0x01#8] ∗
       ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
  have h1 := ptsTo_append (addr := t) (dq := dq) (bs1 := [0xc0#8]) (bs2 := [0x01#8, 0x0a#8, 0x00#8]) (by decide)
  dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h1
  have h2 : ptsTo (t + 1#64) dq [0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo (t + 1#64) dq [0x01#8] ∗ ptsTo (t + 2#64) dq [0x0a#8, 0x00#8]) := by
    have h := ptsTo_append (addr := t + 1#64) (dq := dq) (bs1 := [0x01#8]) (bs2 := [0x0a#8, 0x00#8]) (by decide)
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
    rwa [BitVec.add_assoc t 1#64 1#64] at h
  have h3 : ptsTo (t + 2#64) dq [0x0a#8, 0x00#8] =
      (ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
    have h := ptsTo_append (addr := t + 2#64) (dq := dq) (bs1 := [0x0a#8]) (bs2 := [0x00#8]) (by decide)
    dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
    rwa [BitVec.add_assoc t 2#64 1#64] at h
  rw [h1, h2, h3]

private theorem merge_stack_formatter3 (s dataPtr vtablePtr : BitVec 64) :
    (ptsTo (s + 8#64) .full (leBytes64 dataPtr) ∗
      ptsTo (s + 16#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (s + 24#64) .full (leBytes64 0x60000020#64)) =
    ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) := by
  have htail : leBytes64 0x60000020#64 = leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16) := by decide
  have h16 : (s + 16#64) + 8#64 = s + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h8 : (s + 8#64) + 8#64 = s + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [htail, ← h16]
  have hp1 := (ptsTo_append (addr := s + 16#64) (dq := .full) (bs1 := leBytes64 vtablePtr)
    (bs2 := leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16))
    (by simp only [List.length_append, length_leBytes64, length_leBytes32, length_leBytes16]; decide)).symm
  rw [length_leBytes64] at hp1
  rw [hp1, ← h8]
  have hp2 := (ptsTo_append (addr := s + 8#64) (dq := .full) (bs1 := leBytes64 dataPtr)
    (bs2 := leBytes64 vtablePtr ++ (leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16)))
    (by simp only [List.length_append, length_leBytes64, length_leBytes32, length_leBytes16]; decide)).symm
  rw [length_leBytes64] at hp2
  exact hp2

private theorem split_uninit32_4x8 (s : BitVec 64) :
    ptsToUninit s 32 =
      (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 8 ∗
       ptsToUninit (s + 16#64) 8 ∗ ptsToUninit (s + 24#64) 8) := by
  have h1 : ptsToUninit s 32 = (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 24) :=
    ptsToUninit_add (addr := s) (m := 8) (n := 24) (by decide)
  have h2 : ptsToUninit (s + 8#64) 24 = (ptsToUninit (s + 8#64) 8 ∗ ptsToUninit (s + 16#64) 16) := by
    have h := ptsToUninit_add (addr := s + 8#64) (m := 8) (n := 16) (by decide)
    rwa [show (s + 8#64) + 8#64 = s + 16#64 by rw [BitVec.add_assoc]; rfl] at h
  have h3 : ptsToUninit (s + 16#64) 16 = (ptsToUninit (s + 16#64) 8 ∗ ptsToUninit (s + 24#64) 8) := by
    have h := ptsToUninit_add (addr := s + 16#64) (m := 8) (n := 8) (by decide)
    rwa [show (s + 16#64) + 8#64 = s + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  rw [h1, h2, h3]

private theorem reclaim_formatter32 (s dataPtr vtablePtr : BitVec 64) :
    (ptsToUninit s 8 ∗
      ptsTo (s + 8#64) .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16)) ⊢
    |==> ptsToUninit s 32 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) ?_)
  rw [formatterBytes_length, ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64)]
  exact bupd_mono Entails.rfl

private theorem args_and_one_eq_zero {p : BitVec 64} (h : p.toNat % 8 = 0) :
    p &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
  omega

private theorem coreFmtWrite_ab0_align8 {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hLayout : ProofLib.Arm64.V4.FrameChunksAbLayout 112 coreFmtWriteChunks ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hLayout with ⟨sp0, hsp0_al, rfl⟩
  change (sp0 + ProofLib.V4.L1.intToBv64 (-112)).toNat % 8 = 0
  rw [show ProofLib.V4.L1.intToBv64 (-112) = BitVec.ofNat 64 (2 ^ 64 - 112) by decide,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Precondition payload for `core::fmt::write` on `Adapter<StdoutLock>` with `u64`/`usize` + `"\n"`. -/
def coreFmtWriteU64StdoutPre (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : SepProp :=
  ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧
    argsPtr.toNat % 8 = 0 ∧
    valPtr.toNat % 8 = 0 ∧
    StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
    bufBytes.length + 21 < cap.toNat⌝ ∗
  ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
  ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
  ptsToU64 valPtr valDq v ∗
  stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes

/-- Postcondition payload for `core::fmt::write` on `Adapter<StdoutLock>` with `u64`/`usize` + `"\n"`. -/
def coreFmtWriteU64StdoutPost (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : SepProp :=
  ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
  ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
  ptsToU64 valPtr valDq v ∗
  stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
    [] (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]))

theorem core_fmt_write_u64_stdout_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8))
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hws_digits : ∀ (digitsPtr : BitVec 64),
      bufBytes.length + (formatDecimalNat v.toNat).length < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          digitsPtr .full (formatDecimalNat v.toNat) bufBytes outBytes))
    (hws_nl :
      (bufBytes ++ formatDecimalNat v.toNat).length + 1 < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          (templatePtr + 2#64) tdq [0x0a#8] (bufBytes ++ formatDecimalNat v.toNat) outBytes)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr 448
        (coreFmtWriteU64StdoutPre templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        (coreFmtWriteU64StdoutPost templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        0#32) := by
  rw [hsym_fw]
  let digits := formatDecimalNat v.toNat
  let vtabPtr := adapterStdoutLockVtableAddr pl
  let writeStrFn := pl.atomAddr adapterStdoutLockWriteStrAtom.id
  let vtabSlot : SepProp := ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn)
  have hvtab_slot : ctx ⊢ vtabSlot :=
    Entails.trans hvtab (adapterStdoutLockVtable_write_str_slot pl)
  let dispSpec (fmtPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          defaultFmtFlags &&& 2097152#32 = 0#32 ∧ defaultFmtFlags &&& 8388608#32 = 0#32 ∧
          StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
          bufBytes.length + 20 < cap.toNat⌝ ∗
        ptsToU64 valPtr valDq v ∗
        ptsTo fmtPtr .full (formatterBytes adapterPtr vtabPtr defaultFmtFlags 0#16 0#16) ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 valPtr valDq v ∗
        ptsTo fmtPtr .full (formatterBytes adapterPtr vtabPtr defaultFmtFlags 0#16 0#16) ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr (bufBytes ++ digits) outBytes }
  let wsNlSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 (templatePtr + 2#64), .int .w64 1#64] ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
          reentrantPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
          (templatePtr + 2#64).toNat + 1 ≤ 2 ^ 64 ∧
          cap.toNat < syscallErrThreshold.toNat ∧
          (bufBytes ++ digits).length + 1 < cap.toNat⌝ ∗
        ptsTo adapterPtr adq (leBytes64 lockPtr) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr (bufBytes ++ digits) ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
        stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo adapterPtr adq (leBytes64 lockPtr) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr
          (Pure.lineWriterStep outBytes (bufBytes ++ digits) [0x0a#8]).2 ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
        stdoutStream (Pure.lineWriterStep outBytes (bufBytes ++ digits) [0x0a#8]).1 }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec =>
        (fnPtr = fmtFn ∧ cc = ccId_gpr 2 1 ∧ ∃ fmtPtr, spec = dispSpec fmtPtr) ∨
        (fnPtr = writeStrFn ∧ cc = ccId_gpr 3 1 ∧
          (bufBytes ++ digits).length + 1 < cap.toNat ∧ spec = wsNlSpec) }
  have hLower := coreFmtWrite_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode_fw
    (by
      intro fnPtr spec hcall
      rcases hcall with ⟨rfl, _, fmtPtr, rfl⟩ | ⟨_, hcc, _, _⟩
      · have hdisp_ok := display_u64_stdout_atom_ok valPtr valDq v fmtPtr adapterPtr .full adq
          lockPtr ldq reentrantPtr cap bufPtr defaultFmtFlags 0#16 bufBytes outBytes
          hvtab hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
          hven_inner hven_pad hven_wp hws_digits
        rw [hfmt_fn_eq]
        exact ABI.V2.fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl 336)
          (fun rb => by
            dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, ABI.V2.CallSpec.toAbiSpec,
              ABI.V2.CallSig.c, displayU64StdoutSpec, dispSpec]
            apply pure_sepConj_elim_left; rintro ⟨hargs, hrest⟩
            change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _ at hargs
            simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
            exact pure_sepConj_intro_left ⟨hargs.1, hargs.2, hrest⟩ Entails.rfl)
          (fun rb rb' => by
            dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, ABI.V2.CallSpec.toAbiSpec,
              ABI.V2.CallSig.c, displayU64StdoutSpec, dispSpec]
            apply pure_sepConj_elim_left; intro hx0
            change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = _⌝ ∗ _
            exact pure_sepConj_intro_left (by simp [hx0]) Entails.rfl)
          hdisp_ok)
      · exact absurd hcc (by decide))
    (by
      intro fnPtr spec hcall
      rcases hcall with ⟨_, hcc, _, _⟩ | ⟨rfl, _, hfit_nl, rfl⟩
      · exact absurd hcc (by decide)
      · exact ABI.V2.fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl 256)
          (fun rb => by
            dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, ABI.V2.CallSpec.toAbiSpec,
              ABI.V2.CallSig.c, adapterStdoutLockWriteStrSpec, wsNlSpec, List.length_cons, List.length_nil]
            apply pure_sepConj_elim_left; rintro ⟨hargs, hrest⟩
            change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
              ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
            simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
            refine pure_sepConj_intro_left ⟨hargs.1, hargs.2.1, hargs.2.2, hrest⟩ ?_
            dsimp only [ptsToU64]; sep_perm)
          (fun rb rb' => by
            dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, ABI.V2.CallSpec.toAbiSpec,
              ABI.V2.CallSig.c, adapterStdoutLockWriteStrSpec, wsNlSpec]
            apply pure_sepConj_elim_left; intro hx0
            change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = _⌝ ∗ _
            refine pure_sepConj_intro_left (by simp [hx0]) ?_
            dsimp only [ptsToU64]; sep_perm)
          (hws_nl hfit_nl)))
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 vtabPtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
          templatePtr.toNat + 4 ≤ 2 ^ 64 ∧
          argsPtr.toNat % 8 = 0 ∧
          valPtr.toNat % 8 = 0 ∧
          StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
          bufBytes.length + 21 < cap.toNat⌝ ∗
        vtabSlot ∗
        ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          [] (outBytes ++ ((bufBytes ++ digits) ++ [0x0a#8])) }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower (by
    intro args ab hLayout
    dsimp only [v4Spec, ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux, coreFmtWrite_l2]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨hargs, htpl_bnd, hargs_align, hval_align, hab, hfit21⟩
    subst hargs
    refine Entails.trans (by sep_cancel : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 32 ∗ vtabSlot ∗
        ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)) ?_
    apply pure_sepConj_elim_left; intro hab_lt
    have hab0_al : (ab 0).toNat % 8 = 0 := coreFmtWrite_ab0_align8 hLayout
    have hfmt_al : (ab 0 + 8#64).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
    have hfmt_bnd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hfit20 : bufBytes.length + 20 < cap.toNat := by omega
    have hlen20 : digits.length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
    have hfit_nl : (bufBytes ++ digits).length + 1 < cap.toNat := by
      rw [List.length_append]; omega
    have hnl_bnd : (templatePtr + 2#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hargs_split : ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) =
        (ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn)) := by
      have h := ptsTo_append (addr := argsPtr) (dq := argsDq)
        (bs1 := leBytes64 valPtr) (bs2 := leBytes64 fmtFn) (by simp)
      simpa [length_leBytes64] using h
    refine Entails.trans (by
      rw [ptsTo_split4_template templatePtr tdq, hargs_split, split_uninit32_4x8 (ab 0)]
      exact Entails.rfl) ?_
    -- Block 0: entry
    apply StdoutV4.wpFnTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_and rfl rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
      (by simp [ProofLib.V4.evalCmpPred, args_and_one_eq_zero hargs_align]) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 1: load template[0] = 0xc0
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine StdoutV4.wp_load_step (addr := templatePtr) (dq := tdq) (bs := [0xc0#8])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ vtabSlot ∗
        ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗ ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
        ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      rfl rfl (StdoutV4.decodeLE_w8_singleton 0xc0#8) (by sep_perm) ?_
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 2: load writeStrFn from vtab+24, compute defaultFmtFlags
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_load_step (addr := vtabPtr + 24#64) (dq := .discarded) (bs := leBytes64 writeStrFn)
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 writeStrFn) (by dsimp only [vtabSlot]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_insertBits rfl rfl (res := 0x60000020#32) (by decide) ?_
    apply StdoutV4.wp_pure_zext rfl
    refine StdoutV4.wp_br_step rfl ?_
    -- Block 6 (iter 1: byte = 0xc0): bit 7 set → Block 9
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_and rfl rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 9: byte != 0x80 → Block 10
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_trunc rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 10: byte == 0xc0 → Block 3
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_trunc rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 3: build Formatter on stack alloca, call Display::fmt via callInd
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
    apply StdoutV4.wp_pure_add rfl rfl
    apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
    apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 16#64) rfl
    refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 16#64) (newBs := leBytes64 vtabPtr)
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      rfl rfl (by dsimp only [vtabSlot]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 24#64) (newBs := leBytes64 0x60000020#64)
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 vtabPtr) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      (by simp [ProofLib.V4.envGet, BitVec.add_assoc])
      (by simp [ProofLib.V4.envGet]; rfl)
      (by sep_perm) ?_
    apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
    refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 8#64) (newBs := leBytes64 adapterPtr)
      (F := ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 vtabPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 0x60000020#64) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      rfl rfl (by sep_perm) ?_
    refine StdoutV4.wp_load_step (addr := argsPtr) (dq := argsDq) (bs := leBytes64 valPtr)
      (F := ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 adapterPtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 vtabPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 0x60000020#64) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      (by simp [ProofLib.V4.envGet, BitVec.add_zero]) (by simp)
      (StdoutV4.decodeLE_w64_leBytes64 valPtr) (by sep_perm) ?_
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_load_step (addr := argsPtr + 8#64) (dq := argsDq) (bs := leBytes64 fmtFn)
      (F := ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 adapterPtr) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 vtabPtr) ∗
        ptsTo (ab 0 + 24#64) .full (leBytes64 0x60000020#64) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      (by simp [ProofLib.V4.envGet, BitVec.add_zero]) (by simp)
      (StdoutV4.decodeLE_w64_leBytes64 fmtFn) (by sep_perm) ?_
    refine StdoutV4.wp_callInd_step (fnPtr := fmtFn) (spec := dispSpec (ab 0 + 8#64))
      (argVals := [.int .w64 valPtr, .int .w64 (ab 0 + 8#64)])
      (F := ptsToUninit (ab 0) 8 ∗ vtabSlot ∗
        ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn))
      rfl rfl (Or.inl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩)
      (by
        dsimp only [dispSpec]
        refine StdoutV4.sepConj_pure_intro_l
          ⟨rfl, hval_align, hfmt_al, hfmt_bnd, by decide, by decide, hab, hfit20⟩ ?_
        rw [← merge_stack_formatter3 (ab 0) adapterPtr vtabPtr]
        sep_perm)
      (fun rets1 => ?_)
    refine Entails.trans (by dsimp only [dispSpec]; exact Entails.rfl) ?_
    apply StdoutV4.sepConj_pure_elim_l; intro hrets1; subst hrets1
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_and rfl rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 4: argIdx := 0 + 1
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_br_step rfl ?_
    -- Block 5 (iter 2): load template[1] = 0x01
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine StdoutV4.wp_load_step (addr := templatePtr + 1#64) (dq := tdq) (bs := [0x01#8])
      (F := ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 8#64) .full (formatterBytes adapterPtr vtabPtr defaultFmtFlags 0#16 0#16) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr (bufBytes ++ digits) outBytes)
      rfl rfl (StdoutV4.decodeLE_w8_singleton 0x01#8) (by sep_perm) ?_
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 6 (iter 2: byte = 0x01): bit 7 clear → Block 7
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_and rfl rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 7: call writeStrFn on [0x0a#8] via callInd
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_trunc rfl
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    have htpl2 : templatePtr + 1#64 + 1#64 = templatePtr + 2#64 := by rw [BitVec.add_assoc]; rfl
    refine StdoutV4.wp_callInd_step (fnPtr := writeStrFn) (spec := wsNlSpec)
      (argVals := [.int .w64 adapterPtr, .int .w64 (templatePtr + 2#64), .int .w64 1#64])
      (F := ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 8#64) .full (formatterBytes adapterPtr vtabPtr defaultFmtFlags 0#16 0#16) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v)
      rfl
      (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, htpl2]; rfl)
      (Or.inr ⟨rfl, rfl, hfit_nl, rfl⟩)
      (by
        dsimp only [wsNlSpec, stdoutAdapterRecv]
        rcases hab with ⟨hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err⟩
        refine StdoutV4.sepConj_pure_intro_l
          ⟨rfl, hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hnl_bnd, hcap_err, hfit_nl⟩ ?_
        sep_perm)
      (fun rets2 => ?_)
    refine Entails.trans (by dsimp only [wsNlSpec]; exact Entails.rfl) ?_
    apply StdoutV4.sepConj_pure_elim_l; intro hrets2; subst hrets2
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_and rfl rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 8: advance templatePtr + 2 + 1 = templatePtr + 3
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_br_step rfl ?_
    -- Block 5 (iter 3): load template[3] = 0x00 → Block 14
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine StdoutV4.wp_load_step (addr := templatePtr + 3#64) (dq := tdq) (bs := [0x00#8])
      (F := ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 8#64) .full (formatterBytes adapterPtr vtabPtr defaultFmtFlags 0#16 0#16) ∗
        vtabSlot ∗ ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
        ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
        ptsTo argsPtr argsDq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) argsDq (leBytes64 fmtFn) ∗
        ptsToU64 valPtr valDq v ∗
        ptsTo adapterPtr adq (leBytes64 lockPtr) ∗ ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr
          (Pure.lineWriterStep outBytes (bufBytes ++ digits) [0x0a#8]).2 ∗
        stdoutStream (Pure.lineWriterStep outBytes (bufBytes ++ digits) [0x0a#8]).1)
      (by
        simp [ProofLib.V4.envGet]
        rw [show BitVec.setWidth ProofLib.V4.W.w64.bits 1#32 = 1#64 by decide, BitVec.add_assoc]; rfl)
      rfl (StdoutV4.decodeLE_w8_singleton 0x00#8)
      (by sep_perm) ?_
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_zext rfl
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 14 → Block 16 → ret [0#64]
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_nil]
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_br_step rfl ?_
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
    have hnl_step : Pure.lineWriterStep outBytes (bufBytes ++ digits) [0x0a#8] =
        (outBytes ++ ((bufBytes ++ digits) ++ [0x0a#8]), []) :=
      Pure.lineWriterStep_singleton_newline outBytes (bufBytes ++ digits)
    have hrec := reclaim_formatter32 (ab 0) adapterPtr vtabPtr
    refine Entails.trans ?_ (bupd_mono (by
      rw [sepConj_emp]
      refine sepConj_mono (pure_sepConj_intro_left hab_lt Entails.rfl)
        (pure_sepConj_intro_left rfl Entails.rfl)))
    refine Entails.trans ?_ (bupd_frame_r _ _)
    refine Entails.trans ?_ (sepConj_mono_left _ hrec)
    rw [hnl_step, ptsTo_split4_template templatePtr tdq, hargs_split]
    dsimp only [stdoutAdapterRecv]
    sep_cancel)
  refine StdoutV4.abiCallOk_absorb_ctx hvtab_slot ?_
  exact AbiCallOk.conseq (Nat.le_refl 448)
    (fun rb => by
      dsimp only [coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPre, v4Spec]
      refine Entails.trans (by sep_perm : vtabSlot ∗ _ ⊢
        ⌜rb.x0 = adapterPtr ∧ rb.x1 = vtabPtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr⌝ ∗
        ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧
          StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
          bufBytes.length + 21 < cap.toNat⌝ ∗
        (vtabSlot ∗
          ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
          ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
          ptsToU64 valPtr valDq v ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)) ?_
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, hx3⟩
      apply pure_sepConj_elim_left; intro hrest
      change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
        ProofLib.V4.Val.int .w64 rb.x2, ProofLib.V4.Val.int .w64 rb.x3] = _ ∧ _⌝ ∗ _
      exact pure_sepConj_intro_left ⟨by simp [hx0, hx1, hx2, hx3], hrest⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPost, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left (by simp [hrets]) Entails.rfl)
    hOk

/-! ## 2. Bundled Dependency Assembly (`StdoutFmtWriteDeps`) -/

/-- Persistent code, `.rodata` / `.data.rel.ro`, GOT, veneer, and Musl leaf obligations required to
    execute `core::fmt::write` on `Adapter<StdoutLock>` for `u64` / `usize` decimal + newline. -/
structure StdoutFmtWriteDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (outBytes : List (BitVec 8)) : Prop where
  hvtab_adapt : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl
  hcode_astr  : ctx ⊢ CodeAtomLoaded adapterStdoutLockWriteStrAtom pl
  hcode_lwa   : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl
  hcode_mr    : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl
  hcode_fl    : ctx ⊢ CodeAtomLoaded
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl
  hcode_uw    : ctx ⊢ CodeAtomLoaded
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl
  hgot_os     : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false)
  hsym_lwa    : pl.symAddr stdoutLockWriteAllSym = pl.atomAddr lockWriteAllAtom.id
  hsym_mr     : pl.symAddr memrchrSym =
    pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id
  hven_astr   : pl.veneerAt adapterStdoutLockWriteStrAtom.id 0x18 = none
  hven_mr     : pl.veneerAt lockWriteAllAtom.id 0x34 = none
  hven_mc1    : pl.veneerAt lockWriteAllAtom.id 0x74 = none
  hven_fl     : pl.veneerAt lockWriteAllAtom.id 0x84 = none
  hven_mc2    : pl.veneerAt lockWriteAllAtom.id 0xdc = none
  hven_uw     : pl.veneerAt lockWriteAllAtom.id 0xf0 = none
  hven_mc3    : pl.veneerAt lockWriteAllAtom.id 0x13c = none
  hven_fl_wr  : pl.veneerAt
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
    0x64 = none
  hven_fl_mm  : pl.veneerAt
    rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
    0xfc = none
  hven_uw_wr  : pl.veneerAt
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
    0x64 = none
  hwrite      : ∀ (dq : Dfrac) (bs out : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq bs out)
  hmemcpy     : ∀ (dq : Dfrac) (s : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s)
  hmemmove    : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])
  hsym_fw     : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
    pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id
  hcode_fw    : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl
  hcode_disp  : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl
  hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl
  hlut        : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl
  hsym_pad    : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
    pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id
  hcode_pad   : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl
  hcode_wp    : ctx ⊢ CodeAtomLoaded
    rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl
  hven_inner  : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none
  hven_pad    : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none
  hven_wp     : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none

theorem adapter_stdout_lock_write_str_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        strPtr dq bs bufBytes outBytes) := by
  have hmr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs) :=
    AbiCallOk.mono_ctx hdeps.hcode_mr (memrchr_sym_ok strPtr dq bs hdeps.hsym_mr)
  have hfl : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
        ctx (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes) :=
    fun b => buf_writer_flush_buf_gen_atom_ok (reentrantPtr + 0x18#64) cap bufPtr b outBytes
      hdeps.hcode_fl hdeps.hven_fl_wr hdeps.hven_fl_mm (hdeps.hwrite .full) hdeps.hmemmove
  have huw : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
        ctx (unixStdoutWriteAllSpec strPtr dq s outBytes) :=
    fun s => unix_stdout_write_all_atom_ok strPtr dq s outBytes
      hdeps.hcode_uw hdeps.hgot_os hdeps.hven_uw_wr (hdeps.hwrite dq)
  have hlwa := stdout_lock_write_all_sym_ok lockPtr ldq reentrantPtr cap bufPtr strPtr dq
    bs bufBytes outBytes hinv hdeps.hsym_lwa hdeps.hcode_lwa
    hdeps.hven_mr hdeps.hven_mc1 hdeps.hven_fl hdeps.hven_mc2 hdeps.hven_uw hdeps.hven_mc3
    hmr (hdeps.hmemcpy dq) hfl huw
  exact adapter_stdout_lock_write_str_atom_ok adapterPtr adq lockPtr ldq
    reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes
    hdeps.hcode_astr hdeps.hven_astr hlwa

/-- End-to-end `core::fmt::write` contract on `Adapter<StdoutLock>` for `<usize/u64 as Display>::fmt`
    assembled from `StdoutFmtWriteDeps`. -/
theorem core_fmt_write_u64_stdout_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr 448
        (coreFmtWriteU64StdoutPre templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        (coreFmtWriteU64StdoutPost templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
          adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        0#32) := by
  refine core_fmt_write_u64_stdout_sym_ok templatePtr tdq argsPtr valPtr fmtFn argsDq valDq v
    adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
    hfmt_fn_eq hdeps.hvtab_adapt hdeps.hsym_fw hdeps.hcode_fw hdeps.hcode_disp
    hdeps.hcode_inner hdeps.hlut hdeps.hsym_pad hdeps.hcode_pad hdeps.hcode_wp
    hdeps.hven_inner hdeps.hven_pad hdeps.hven_wp
    (fun digPtr _hfit =>
      adapter_stdout_lock_write_str_of_deps adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        digPtr .full (formatDecimalNat v.toNat) bufBytes outBytes hinv hdeps)
    (fun hfit_nl => ?_)
  have hinv1 : Pure.LineWriterBufInv cap.toNat (bufBytes ++ formatDecimalNat v.toNat) := by
    have hstep := Pure.lineWriterStep_preserves_inv (outBytes := outBytes)
      (bs := formatDecimalNat v.toNat) hinv
      (by rw [List.length_append] at hfit_nl; omega)
    rwa [Pure.lineWriterStep_formatDecimalNat] at hstep
  exact adapter_stdout_lock_write_str_of_deps adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
    (templatePtr + 2#64) tdq [0x0a#8] (bufBytes ++ formatDecimalNat v.toNat) outBytes hinv1 hdeps

end VerifiedLibraries.RustStd

end
