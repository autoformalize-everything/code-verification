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
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLock
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtPadV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtPadWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# `Formatter::pad_integral` & `<usize/u64 as Display>::fmt` on `Adapter<StdoutLock>` (`Io.StdoutFmtPad`)

Specializes `Formatter::pad_integral` and `<usize/u64 as Display>::fmt` directly to the concrete
`Adapter<StdoutLock>` receiver (`stdoutAdapterRecv`), threading the bounded capacity invariant
`bufBytes.length + digits.length < cap.toNat` required by `adapterStdoutLockWriteStrSpec`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

attribute [local simp]
  writePrefixSpec_frameX16 writePrefixSpec_frameX30
  fmtInnerU64Spec_frameX16 fmtInnerU64Spec_frameX30

abbrev adapterStdoutLockVtableAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId

abbrev adapterStdoutLockWriteStrAtom : CodeAtom :=
  rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom

#derive_abi_frames adapterStdoutLockWriteStrSpec

attribute [local simp]
  adapterStdoutLockWriteStrSpec_frameX16 adapterStdoutLockWriteStrSpec_frameX30

/-- Receiver resources threaded through `Adapter<StdoutLock>` formatting calls. -/
def stdoutAdapterRecv (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : SepProp :=
  ptsToU64 adapterPtr adq lockPtr ∗
  ptsToU64 lockPtr ldq reentrantPtr ∗
  stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
  stdoutStream outBytes

/-- Pure layout invariants on `Adapter<StdoutLock>` pointers and `cap`. -/
def StdoutAdapterBounds (adapterPtr lockPtr reentrantPtr cap bufPtr : BitVec 64) : Prop :=
  adapterPtr.toNat % 8 = 0 ∧
  lockPtr.toNat % 8 = 0 ∧
  reentrantPtr.toNat % 8 = 0 ∧
  reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
  bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
  cap.toNat < syscallErrThreshold.toNat

theorem adapterVtable_slot24_align (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ⌜(adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0⌝ := by
  refine Entails.trans
    (roDataAtomLoaded_bounds lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl) ?_
  rw [← sepConj_emp ⌜_ ∧ _⌝, ← sepConj_emp ⌜(adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0⌝]
  apply pure_sepConj_elim_left; rintro ⟨hal, hbnd⟩
  have hal8 : (adapterStdoutLockVtableAddr pl).toNat % 8 = 0 := hal
  have hb48 : (adapterStdoutLockVtableAddr pl).toNat + 48 ≤ 2 ^ 48 := hbnd
  have hadd : (adapterStdoutLockVtableAddr pl + 24#64).toNat =
      (adapterStdoutLockVtableAddr pl).toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl]
    exact Nat.mod_eq_of_lt (by change (adapterStdoutLockVtableAddr pl).toNat + 24 < 2 ^ 64; omega)
  sep_cancel
  omega

/-! ## 1. `Formatter::pad_integral` Specialized to `Adapter<StdoutLock>` -/

/-- Pure pointer, flag, and capacity invariants for `padIntegralStdoutSpec`. -/
def PadIntegralStdoutInvs (fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (digitsPtr : BitVec 64) (digits bufBytes : List (BitVec 8)) : Prop :=
  fmtPtr.toNat % 8 = 0 ∧
  fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
  digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
  flags &&& 0x200000#32 = 0#32 ∧
  flags &&& 0x800000#32 = 0#32 ∧
  StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
  bufBytes.length + digits.length < cap.toNat

def padIntegralStdoutSpec (pl : LinkPlacement)
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      PadIntegralStdoutInvs fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr
        flags digitsPtr digits bufBytes⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes digits
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr res.2 res.1

#derive_abi_frames padIntegralStdoutSpec

attribute [local simp] padIntegralStdoutSpec_frameX16 padIntegralStdoutSpec_frameX30

theorem pad_integral_stdout_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac)
    (digits bufBytes outBytes : List (BitVec 8))
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hws_ok : AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
        digitsPtr ddq digits bufBytes outBytes)) :
    AbiCallOk onExit (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id) ctx
      (padIntegralStdoutSpec pl fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
        flags prec digitsPtr ddq digits bufBytes outBytes) := by
  let vtabPtr := adapterStdoutLockVtableAddr pl
  let writeStrFn := pl.atomAddr adapterStdoutLockWriteStrAtom.id
  let vtabSlot : SepProp := ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn)
  have hvtab_slot : ctx ⊢ vtabSlot :=
    Entails.trans hvtab (adapterStdoutLockVtable_write_str_slot pl)
  let wpSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 5 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 vtabPtr,
          .int .w64 0xffffffff#64, .int .w64 0#64, .int .w64 0#64]⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }
  let wsSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
          StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
          bufBytes.length + digits.length < cap.toNat⌝ ∗
        ptsTo digitsPtr ddq digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
      post := fun _ rets =>
        let res := Pure.lineWriterStep outBytes bufBytes digits
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo digitsPtr ddq digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr res.2 res.1 }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 5 1 ∧ spec = wpSpec
      callsInd := fun fnPtr cc spec => fnPtr = writeStrFn ∧ cc = ccId_gpr 3 1 ∧ spec = wsSpec }
  have hLower := stdoutFmtPadIntegral_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode_pad hven_wp
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩
      have hwp_ok := write_prefix_atom_ok onExit pl ctx hcode_wp
      exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc5_1) (stackNeed := 144)
        (flavor := .sysv) (callConvToCallSig?_cc5_1 144 .sysv)
        (by dsimp only [writePrefixSpec]; decide)
        (fun rb => by
          dsimp only [wpSpec, writePrefixSpec]
          rw [← sepConj_emp ⌜_⌝]
          apply pure_sepConj_elim_left; intro hargs
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2, ProofLib.V4.Val.int .w64 rb.x3,
            ProofLib.V4.Val.int .w64 rb.x4] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rcases hargs with ⟨_, _, hx2, hx3, _⟩
          rw [← sepConj_emp ⌜_⌝]
          exact pure_sepConj_intro_left ⟨by rw [hx2]; rfl, hx3⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [wpSpec, writePrefixSpec]
          rw [← sepConj_emp ⌜_⌝]
          apply pure_sepConj_elim_left; intro hx0
          change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = _⌝
          rw [← sepConj_emp ⌜_⌝]
          exact pure_sepConj_intro_left (by simp [hx0]) Entails.rfl)
        hwp_ok)
    (by
      intro fnPtr spec hcall
      rcases hcall with ⟨rfl, _, rfl⟩
      exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 256)
        (flavor := .sysv) (callConvToCallSig?_cc3_1 256 .sysv) (Nat.le_refl 256)
        (fun rb => by
          dsimp only [wsSpec, adapterStdoutLockWriteStrSpec, stdoutAdapterRecv, StdoutAdapterBounds]
          apply pure_sepConj_elim_left; rintro ⟨hargs, ⟨ha, hl, hr, hrb, hbb, hce⟩, hdb, hfit⟩
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rcases hargs with ⟨hx0, hx1, hx2⟩
          refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, ha, hl, hr, hrb, hbb, hdb, hce, hfit⟩ ?_
          sep_perm)
        (fun _ rb' => by
          dsimp only [wsSpec, adapterStdoutLockWriteStrSpec, stdoutAdapterRecv]
          apply pure_sepConj_elim_left; intro hx0
          change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = _⌝ ∗ _
          refine pure_sepConj_intro_left (by simp [hx0]) ?_
          sep_perm)
        hws_ok)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 6 1
      pre := fun args =>
        ⌜∃ x1 x2 : BitVec 64,
          args = [.int .w64 fmtPtr, .int .w64 x1, .int .w64 x2, .int .w64 0#64,
            .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
          x1.truncate 32 = 1#32 ∧
          PadIntegralStdoutInvs fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr
            flags digitsPtr digits bufBytes⌝ ∗
        vtabSlot ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr vtabPtr flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
      post := fun _ rets =>
        let res := Pure.lineWriterStep outBytes bufBytes digits
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr vtabPtr flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr res.2 res.1 }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
    intro args ab
    change (v4Spec.pre args ∗ emp) ⊢ _
    dsimp only [v4Spec]
    rw [sepConj_emp]
    apply pure_sepConj_elim_left
    rintro ⟨x1, x2, rfl, hx1, _, _, hdig_bnd, hf21, hf23, hab, hfit⟩
    let res := Pure.lineWriterStep outBytes bufBytes digits
    have hwp := padIntegral_stdout_wp (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
      fmtPtr adapterPtr vtabPtr writeStrFn fdq flags prec x1 x2 digitsPtr (BitVec.ofNat 64 digits.length)
      (ptsTo digitsPtr ddq digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
      (ptsTo digitsPtr ddq digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr res.2 res.1)
      hx1 hf21 hf23 ⟨rfl, rfl, rfl⟩
      (by dsimp only [wpSpec]; rw [← sepConj_emp ⌜_⌝]; exact pure_sepConj_intro_left rfl Entails.rfl)
      (fun rets => by dsimp only [wpSpec]; exact Entails.rfl)
      ⟨rfl, rfl, rfl⟩
      (by dsimp only [wsSpec]; exact pure_sepConj_intro_left ⟨rfl, hab, hdig_bnd, hfit⟩ Entails.rfl)
      (fun rets => by dsimp only [wsSpec]; exact Entails.rfl)
    refine Entails.trans (by sep_perm) (Entails.trans hwp ?_)
    refine ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      stdoutFmtPadIntegral_l2 ab ?_ ?_ (fun _ _ h => h) _
    · intro _
      change ⌜False⌝ ⊢ _
      rw [← sepConj_emp ⌜False⌝]
      exact pure_sepConj_elim_left (fun h => h.elim)
    · intro rets
      exact bupd_mono (by change _ ⊢ emp ∗ _; rw [emp_sepConj]; exact Entails.rfl))
  refine StdoutV4.abiCallOk_absorb_ctx hvtab_slot ?_
  exact AbiCallOk.conseq (Nat.le_refl 256)
    (fun rb => by
      dsimp only [padIntegralStdoutSpec, v4Spec]
      refine Entails.trans (by sep_perm : vtabSlot ∗ _ ⊢
        ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧ rb.x4 = digitsPtr ∧
          rb.x5 = BitVec.ofNat 64 digits.length ∧
          PadIntegralStdoutInvs fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr
            flags digitsPtr digits bufBytes⌝ ∗
        (vtabSlot ∗
          ptsTo fmtPtr fdq (formatterBytes adapterPtr vtabPtr flags 0#16 prec) ∗
          ptsTo digitsPtr ddq digits ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)) ?_
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx3, hx4, hx5, hinvs⟩
      change _ ⊢ ⌜∃ x1 x2, [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
        ProofLib.V4.Val.int .w64 rb.x2, ProofLib.V4.Val.int .w64 rb.x3,
        ProofLib.V4.Val.int .w64 rb.x4, ProofLib.V4.Val.int .w64 rb.x5] = _ ∧ _⌝ ∗ _
      exact pure_sepConj_intro_left ⟨rb.x1, rb.x2, by simp [hx0, hx3, hx4, hx5], hx1, hinvs⟩ Entails.rfl)
    (fun _ rb' => by
      dsimp only [padIntegralStdoutSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

/-! ## 2. `<usize / u64 as Display>::fmt` Specialized to `Adapter<StdoutLock>` -/

def displayU64StdoutSpec (pl : LinkPlacement)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 336
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32 ∧
      StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
      bufBytes.length + 20 < cap.toNat⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
    stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
      (bufBytes ++ formatDecimalNat v.toNat) outBytes

#derive_abi_frames displayU64StdoutSpec

private theorem sepNoTpidr_stdoutAdapterRecv (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac) (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) :
    SepNoTpidr (stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes) := by
  unfold stdoutAdapterRecv stdoutRefCellWriter bufWriterStdoutFields bufWriterStdoutBuf
  infer_instance

private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem reclaim_scratch32 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 20) :
    (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) off ∗
      ptsTo (s + BitVec.ofNat 64 (12 + off)) .full bs) ⊢ |==> ptsToUninit s 32 := by
  rw [← sepConj_assoc, ← ptsToUninit_add (by omega : 12 + off ≤ 2 ^ 64)]
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : (12 + off) + bs.length ≤ 2 ^ 64),
      show (12 + off) + bs.length = 32 by omega]
  exact Entails.refl _

theorem display_u64_stdout_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr adapterPtr : BitVec 64) (fdq adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64)
    (flags : BitVec 32) (prec : BitVec 16)
    (bufBytes outBytes : List (BitVec 8))
    (hvtab : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl)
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
    (hws_ok : ∀ (digitsPtr : BitVec 64),
      bufBytes.length + (formatDecimalNat v.toNat).length < cap.toNat →
      AbiCallOk onExit (pl.atomAddr adapterStdoutLockWriteStrAtom.id) ctx
        (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          digitsPtr .full (formatDecimalNat v.toNat) bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx
      (displayU64StdoutSpec pl valPtr vdq v fmtPtr adapterPtr fdq adq lockPtr ldq
        reentrantPtr cap bufPtr flags prec bufBytes outBytes) := by
  let digits := formatDecimalNat v.toNat
  have hlen20 : digits.length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
  let innerSpec (dst : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 v, .int .w64 dst, .int .w64 20#64] ∧ dst.toNat + 20 ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst 20
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (20 - digits.length))]⌝ ∗
        ptsToUninit dst (20 - digits.length) ∗
        ptsTo (dst + BitVec.ofNat 64 (20 - digits.length)) .full digits }
  let padSpec (digPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 6 1
      pre := fun args =>
        ⌜args = [.int .w64 fmtPtr, .int .w64 1#64, .int .w64 1#64, .int .w64 0#64,
          .int .w64 digPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
          PadIntegralStdoutInvs fmtPtr adapterPtr lockPtr reentrantPtr cap bufPtr
            flags digPtr digits bufBytes⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
        ptsTo digPtr .full digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
        ptsTo digPtr .full digits ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          (bufBytes ++ digits) outBytes }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccId_gpr 3 1 ∧ ∃ dst, spec = innerSpec dst) ∨
        (sym = 1 ∧ cc = ccId_gpr 6 1 ∧ ∃ digPtr,
          bufBytes.length + digits.length < cap.toNat ∧ spec = padSpec digPtr)
      callsInd := fun _ _ _ => False }
  have hLower := displayU64_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode_disp hven_inner hven_pad
    (by
      rintro spec (⟨_, _, dst, rfl⟩ | ⟨h01, _⟩)
      · exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 64)
          (flavor := .sysv) (callConvToCallSig?_cc3_1 64 .sysv)
          (by dsimp only [fmtInnerU64Spec]; decide)
          (fun rb => by
            dsimp only [innerSpec, fmtInnerU64Spec]
            apply pure_sepConj_elim_left; rintro ⟨hargs, hbnd⟩
            change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
              ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
            simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
            rcases hargs with ⟨hx0, hx1, hx2⟩
            exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hbnd⟩ Entails.rfl)
          (fun rb rb' => by
            dsimp only [innerSpec, fmtInnerU64Spec]
            apply pure_sepConj_elim_left; intro hx0
            change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = _⌝ ∗ _
            exact pure_sepConj_intro_left (by simp [hx0, digits]) Entails.rfl)
          (fmt_inner_atom_ok onExit pl ctx v dst hcode_inner hlut)
      · cases h01)
    (by
      rintro spec (⟨h10, _⟩ | ⟨_, _, digPtr, hfit, rfl⟩)
      · cases h10
      · refine ⟨rfl, ?_⟩
        have hpad_ok : AbiCallOk onExit
            (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
            (padIntegralStdoutSpec pl fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
              flags prec digPtr .full digits bufBytes outBytes) := by
          rw [hsym_pad]
          exact pad_integral_stdout_atom_ok fmtPtr adapterPtr fdq adq lockPtr ldq reentrantPtr cap bufPtr
            flags prec digPtr .full digits bufBytes outBytes
            hvtab hcode_pad hcode_wp hven_wp (hws_ok digPtr hfit)
        exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := 256)
          (flavor := .sysv) (callConvToCallSig?_cc6_1 256 .sysv) (Nat.le_refl 256)
          (fun rb => by
            dsimp only [padSpec, padIntegralStdoutSpec]
            apply pure_sepConj_elim_left; rintro ⟨hargs, hinvs⟩
            change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
              ProofLib.V4.Val.int .w64 rb.x2, ProofLib.V4.Val.int .w64 rb.x3,
              ProofLib.V4.Val.int .w64 rb.x4, ProofLib.V4.Val.int .w64 rb.x5] = _ at hargs
            simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
            rcases hargs with ⟨hx0, hx1, _, hx3, hx4, hx5⟩
            exact pure_sepConj_intro_left ⟨hx0, by rw [hx1]; rfl, hx3, hx4, hx5, hinvs⟩ Entails.rfl)
          (fun rb rb' => by
            dsimp only [padSpec, padIntegralStdoutSpec]
            simp only [digits, Pure.lineWriterStep_formatDecimalNat]
            apply pure_sepConj_elim_left; intro hx0
            change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = _⌝ ∗ _
            exact pure_sepConj_intro_left (by simp [hx0]) Entails.rfl)
          hpad_ok)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32 ∧
          StdoutAdapterBounds adapterPtr lockPtr reentrantPtr cap bufPtr ∧
          bufBytes.length + 20 < cap.toNat⌝ ∗
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
        stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr
          (bufBytes ++ digits) outBytes }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower
    (fun args ab _hLayout => by
      dsimp only [v4Spec, ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux,
        displayU64_l2, ptsToU64]
      rw [sepConj_emp, sepConj_assoc]
      apply pure_sepConj_elim_left
      rintro ⟨rfl, _hval_al, hfmt_al, hfmt_bnd, hf21, hf23, hab, hfit20⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit (ab 0) 32 ∗ ptsTo valPtr vdq (leBytes64 v) ∗
          ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)) ?_
      apply pure_sepConj_elim_left; intro hab_lt
      have hab12_bnd : (ab 0 + 12#64).toNat + 20 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (12#64 : BitVec 64).toNat = 12 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      apply StdoutV4.wpFnTerm_unfold_blk rfl
      dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      -- Op 0: allocaAddr 0 32
      apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 32#64) rfl
      -- Op 1: load w64 valPtr
      refine StdoutV4.wp_load_step (addr := valPtr) (dq := vdq) (bs := leBytes64 v)
        (F := ptsToUninit (ab 0) 32 ∗
          ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 v) (by sep_perm) ?_
      -- Ops 2..9: pure setup for _fmt_inner
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_or_zero_l rfl rfl
      apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 12#64) rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 12#64) rfl
      -- Op 10: call _fmt_inner
      refine StdoutV4.wp_call_step (spec := innerSpec (ab 0 + 12#64))
        (argVals := [.int .w64 v, .int .w64 (ab 0 + 12#64), .int .w64 20#64])
        (F := ptsToUninit (ab 0) 12 ∗ ptsTo valPtr vdq (leBytes64 v) ∗
          ptsTo fmtPtr fdq (formatterBytes adapterPtr (adapterStdoutLockVtableAddr pl) flags 0#16 prec) ∗
          stdoutAdapterRecv adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr bufBytes outBytes)
        rfl (Or.inl ⟨rfl, rfl, ab 0 + 12#64, rfl⟩)
        (by
          dsimp only [innerSpec]
          refine StdoutV4.sepConj_pure_intro_l ⟨rfl, hab12_bnd⟩ ?_
          rw [show (32 : Nat) = 12 + 20 from rfl, ptsToUninit_add (by decide)]
          sep_perm)
        (fun rets => ?_)
      refine Entails.trans (by dsimp only [innerSpec]; exact Entails.rfl) ?_
      apply StdoutV4.sepConj_pure_elim_l; intro hrets; subst hrets
      -- Ops 11..21: pure setup for pad_integral
      apply StdoutV4.wp_pure_sub rfl rfl
      apply StdoutV4.wp_pure_add rfl rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_or_zero_l rfl rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_const
      have hlen_pos : 1 ≤ digits.length := (Pure.formatDecimalNat_u64_length v.isLt).1
      have hfit_dig : bufBytes.length + digits.length < cap.toNat := by omega
      have hdig_addr : (ab 0 + 12#64) + BitVec.ofNat 64 (20 - digits.length) =
          ab 0 + BitVec.ofNat 64 (12 + (20 - digits.length)) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      have hdig_bnd : (ab 0 + 12#64 + BitVec.ofNat 64 (20 - digits.length)).toNat + digits.length ≤ 2 ^ 64 := by
        rw [hdig_addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 12 + (20 - digits.length) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]; omega
      have hsub20 : 20#64 - BitVec.ofNat 64 (20 - digits.length) = BitVec.ofNat 64 digits.length :=
        sub_twenty_sub_len hlen20
      -- Op 22: call pad_integral
      refine StdoutV4.wp_call_step (spec := padSpec (ab 0 + 12#64 + BitVec.ofNat 64 (20 - digits.length)))
        (argVals := [.int .w64 fmtPtr, .int .w64 1#64, .int .w64 1#64, .int .w64 0#64,
          .int .w64 (ab 0 + 12#64 + BitVec.ofNat 64 (20 - digits.length)),
          .int .w64 (BitVec.ofNat 64 digits.length)])
        (F := ptsToUninit (ab 0 + 12#64) (20 - digits.length) ∗ ptsToUninit (ab 0) 12 ∗
          ptsTo valPtr vdq (leBytes64 v))
        (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hsub20])
        (Or.inr ⟨rfl, rfl, _, hfit_dig, rfl⟩)
        (by
          dsimp only [padSpec]
          refine StdoutV4.sepConj_pure_intro_l ⟨rfl, hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23, hab, hfit_dig⟩ ?_
          sep_perm)
        (fun rets2 => ?_)
      refine Entails.trans (by dsimp only [padSpec]; exact Entails.rfl) ?_
      apply StdoutV4.sepConj_pure_elim_l; intro hrets2; subst hrets2
      -- Term: ret [0]
      refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
      -- Reclaim 32-byte stack alloca into |==>
      have hrec := reclaim_scratch32 (ab 0) digits (off := 20 - digits.length) (by omega)
      rw [← hdig_addr] at hrec
      refine Entails.trans ?_ (bupd_mono (by
        refine sepConj_mono (pure_sepConj_intro_left hab_lt Entails.rfl)
          (pure_sepConj_intro_left rfl Entails.rfl)))
      refine Entails.trans ?_ (bupd_frame_r _ _)
      refine Entails.trans ?_ (sepConj_mono_left _ hrec)
      sep_cancel)
  exact AbiCallOk.conseq (Nat.le_refl 336)
    (fun rb => by
      dsimp only [displayU64StdoutSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hrest⟩
      change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _ ∧ _⌝ ∗ _
      exact pure_sepConj_intro_left ⟨by simp [hx0, hx1], hrest⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [displayU64StdoutSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

end VerifiedLibraries.RustStd

end
