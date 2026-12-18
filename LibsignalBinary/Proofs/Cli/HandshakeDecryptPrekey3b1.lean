/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import GeneratedLean.CliAtoms

/-!
# `message_decrypt_prekey` Stage B Store Tail Part 1 (`Cli.HandshakeDecryptPrekey3b1`)

Defines sub-atom windows (`0x0060`, `0x025c`, `0x0538`, `0x076c`), `MdpPkoValid`, the shared
boxed-future drop epilogue (`mdp_fut_drop_025c`), error plaintext cleanup (`mdp_store_err_free_pt_0544`),
and `save_identity` (`mdp_save_id_from_3508`: `+0x3508 -> +0x0060 -> +0x02b0 -> +0x02fc`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_elim_right)
open AtomSep.ObjLink (CodeAtom ObjDataAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own
  ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  saveIdentityFutVtAtom storeSessionFutVtAtom removePreKeyFutVtAtom
  markKyberPreKeyUsedFutVtAtom saveIdentityPollAtom storeSessionPollAtom removePreKeyPollAtom
  markKyberPreKeyUsedPollAtom cliDropGlueGetIdentityClosureAtom DynFutureVtableLoaded
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq
  simdV10To15Eq_step BoxedFutRawOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  reaches_bupd_sub reaches_with_fut_vt split_ptsTo_word32
  split_tail40_for_exit liftMdpSymOk reaches_with_mdpSub forget_ptsTo_len
  mdp_drop_record_and_err_at_3558)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge
  reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (MdpPkoValid reaches_forget_argsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Sub-Atom Windows (`0x0060`, `0x025c`, `0x0538`, `0x076c`) & `MdpPkoValid` -/

@[expose] def mdpWin0060Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x0060 }, align := 4
    bytes := [0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x540011c1#32, 0x92800048#32, 0xf9000288#32, 0x528000a8#32, 0x14000d55#32, 0x7100091f#32, 0x910b2278#32, 0x540002ad#32, 0x71000d1f#32, 0x540007e1#32, 0xf9416660#32, 0xf9416a61#32, 0x14000020#32, 0x71001d1f#32, 0x540006e1#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x54000c41#32, 0x92800048#32, 0xf9000288#32, 0x528000e8#32, 0x14000d3e#32, 0x3501b1a8#32, 0xad400660#32, 0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32, 0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32, 0xf9400d08#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0x910fc3f5#32, 0xd63f0120#32, 0xf941fbf9#32, 0xb1000f3f#32, 0x54000521#32, 0x92800048#32, 0xf9000288#32, 0x52800068#32, 0x14000d22#32, 0xf9416660#32, 0xf9416a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x54000ec1#32, 0x92800048#32].flatMap leBytes32
    relocs := [] }

@[expose] def mdpWin025cAtom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x025c }, align := 4
    bytes := [0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32, 0xb943fbf6#32, 0xf9416675#32, 0xf9400308#32, 0xad080760#32, 0xb90343e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x540008e0#32, 0x910c83e8#32, 0x140000a6#32, 0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32, 0xb943fbf6#32, 0xf9416675#32, 0xf9400308#32, 0xad050760#32, 0xb902e3e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54001201#32, 0xb9429a68#32, 0x7100091f#32, 0x540005e0#32, 0x910a6268#32, 0x910ab269#32, 0x3dc00100#32, 0xb9401108#32, 0x3d800120#32, 0xb942b669#32, 0xb902be68#32, 0x360003c9#32, 0xa94ca260#32, 0xf9403a69#32, 0xb942ba61#32, 0xb942be62#32, 0x9102a123#32, 0xf9401508#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17ffff85#32, 0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32, 0xb943fbf6#32, 0xf9416675#32, 0xf9400308#32, 0xad068760#32, 0xb90313e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000d41#32, 0xb942ae68#32, 0x36000108#32, 0xa94aa260#32, 0xb942b261#32, 0xf9401508#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17ffff40#32, 0xa948a260#32, 0x91038262#32, 0xf9403e61#32, 0xf9401108#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0xf9400c29#32, 0x910fc3e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf941fbf7#32, 0xb1000eff#32, 0x540000a1#32, 0x92800048#32, 0xf9000288#32, 0x52800108#32, 0x14000c76#32, 0xf9416a78#32, 0x3cc7c340#32, 0x3cc8c341#32, 0xb9441fe9#32, 0xb943fbf6#32, 0xf9416675#32, 0xf9400308#32, 0xad098760#32, 0xb90373e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000501#32, 0xaa1303e0#32, 0xf84f8c08#32, 0x91063009#32, 0xb9419c0a#32, 0x3dc00120#32, 0xb9418816#32, 0xb100051f#32, 0xb90393ea#32, 0x3d800340#32, 0x54000040#32, 0x94000000#32, 0xa94ede75#32, 0xb40003b7#32, 0x910022b8#32, 0x14000004#32, 0xf10006f7#32, 0x91006318#32, 0x54000300#32, 0xf85f8301#32, 0xb4ffff81#32, 0xf9400300#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32, 0xb100073f#32, 0x91038275#32, 0x54000580#32, 0xad400760#32, 0x9103d269#32, 0xb94243e8#32, 0x91046260#32, 0x9103a3e1#32, 0x52802702#32, 0xb900f276#32, 0x3c8f4260#32, 0xb9011668#32, 0x3d800521#32, 0x94000000#32, 0x14000025#32, 0x910d43e8#32, 0x14000014#32, 0xf9407268#32, 0xb4001388#32, 0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x92800037#32, 0x14000c29#32].flatMap leBytes32
    relocs := [
      { offset := 0x40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x134, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1ec, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x220, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x250, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x28c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x2b4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }] }
#derive_code_word_tree mdpWin025cAtom

@[expose] def mdpWin0538Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x0538 }, align := 4
    bytes := [0x910b03e8#32, 0x14000002#32, 0x910bc3e8#32, 0xad400500#32, 0xb9402108#32, 0xf9414261#32, 0xb903a3e8#32, 0xad000740#32, 0xb4018001#32, 0xf9414660#32, 0x52800022#32, 0x94000000#32, 0x14000bfc#32].flatMap leBytes32
    relocs := [
      { offset := 0x2c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }] }

@[expose] def mdpWin076cAtom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x076c }, align := 4
    bytes := [0x92800037#32, 0x14000b93#32].flatMap leBytes32
    relocs := [] }

set_option maxRecDepth 200000 in
theorem mdpWin0060Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0060Atom 0x0060 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin025cAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin025cAtom 0x025c = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin0538Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0538Atom 0x0538 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin076cAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin076cAtom 0x076c = true := by decide

/-! ## 2. Register, Bitwise, & Shared Future-Drop Helpers (`mdp_fut_drop_025c`) -/

theorem regs_eq_of_fields (r r' : MachineRegs)
    (h0 : r.x0 = r'.x0 := by rfl) (h1 : r.x1 = r'.x1 := by rfl) (h2 : r.x2 = r'.x2 := by rfl)
    (h3 : r.x3 = r'.x3 := by rfl) (h4 : r.x4 = r'.x4 := by rfl) (h5 : r.x5 = r'.x5 := by rfl)
    (h6 : r.x6 = r'.x6 := by rfl) (h7 : r.x7 = r'.x7 := by rfl) (h8 : r.x8 = r'.x8 := by rfl)
    (h9 : r.x9 = r'.x9 := by rfl) (h10 : r.x10 = r'.x10 := by rfl) (h11 : r.x11 = r'.x11 := by rfl)
    (h12 : r.x12 = r'.x12 := by rfl) (h13 : r.x13 = r'.x13 := by rfl) (h14 : r.x14 = r'.x14 := by rfl)
    (h15 : r.x15 = r'.x15 := by rfl) (h16 : r.x16 = r'.x16 := by rfl) (h17 : r.x17 = r'.x17 := by rfl)
    (h18 : r.x18 = r'.x18 := by rfl) (h19 : r.x19 = r'.x19 := by rfl) (h20 : r.x20 = r'.x20 := by rfl)
    (h21 : r.x21 = r'.x21 := by rfl) (h22 : r.x22 = r'.x22 := by rfl) (h23 : r.x23 = r'.x23 := by rfl)
    (h24 : r.x24 = r'.x24 := by rfl) (h25 : r.x25 = r'.x25 := by rfl) (h26 : r.x26 = r'.x26 := by rfl)
    (h27 : r.x27 = r'.x27 := by rfl) (h28 : r.x28 = r'.x28 := by rfl) (h29 : r.x29 = r'.x29 := by rfl)
    (h30 : r.x30 = r'.x30 := by rfl) (hsp : r.sp = r'.sp := by rfl) (hp : r.pstate = r'.pstate := by rfl)
    (hf : r.fpsr = r'.fpsr := by rfl) (hs : r.simd = r'.simd := by rfl) : regsOwn r = regsOwn r' := by
  cases r; cases r'; dsimp only at *; subst_vars; rfl

theorem cs_of_fields {r r' : MachineRegs}
    (h19 : r'.x19 = r.x19 := by rfl) (h20 : r'.x20 = r.x20 := by rfl) (h21 : r'.x21 = r.x21 := by rfl)
    (h22 : r'.x22 = r.x22 := by rfl) (h23 : r'.x23 = r.x23 := by rfl) (h24 : r'.x24 = r.x24 := by rfl)
    (h25 : r'.x25 = r.x25 := by rfl) (h26 : r'.x26 = r.x26 := by rfl) (h27 : r'.x27 = r.x27 := by rfl)
    (h28 : r'.x28 = r.x28 := by rfl) (h29 : r'.x29 = r.x29 := by rfl) (hsp : r'.sp = r.sp := by rfl)
    (hd8 : r'.simd.v8.truncate 64 = r.simd.v8.truncate 64 := by rfl)
    (hd9 : r'.simd.v9.truncate 64 = r.simd.v9.truncate 64 := by rfl)
    (hd10 : r'.simd.v10.truncate 64 = r.simd.v10.truncate 64 := by rfl)
    (hd11 : r'.simd.v11.truncate 64 = r.simd.v11.truncate 64 := by rfl)
    (hd12 : r'.simd.v12.truncate 64 = r.simd.v12.truncate 64 := by rfl)
    (hd13 : r'.simd.v13.truncate 64 = r.simd.v13.truncate 64 := by rfl)
    (hd14 : r'.simd.v14.truncate 64 = r.simd.v14.truncate 64 := by rfl)
    (hd15 : r'.simd.v15.truncate 64 = r.simd.v15.truncate 64 := by rfl) : CalleeSavedPreserved r r' :=
  { x19_eq := h19, x20_eq := h20, x21_eq := h21, x22_eq := h22, x23_eq := h23, x24_eq := h24,
    x25_eq := h25, x26_eq := h26, x27_eq := h27, x28_eq := h28, x29_eq := h29, sp_eq := hsp,
    d8_eq := hd8, d9_eq := hd9, d10_eq := hd10, d11_eq := hd11, d12_eq := hd12, d13_eq := hd13,
    d14_eq := hd14, d15_eq := hd15 }

theorem neg3_add3_ne_zero {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 := by
  intro h; apply hne; bv_omega

theorem neg2_add2_ne_zero {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 := by
  intro h; apply hne; dsimp only [resultOkNeg2Word]; bv_omega

theorem split_vec24_4_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) h, split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- Identifies the 4 structurally identical `dyn Future` drop blocks inside `mdpWin025cAtom`. -/
inductive MdpFutDropSite where
  | removeOpk
  | saveId
  | markKpk
  | storeSess

@[expose] def MdpFutDropSite.entryOff : MdpFutDropSite → BitVec 64
  | .removeOpk => 0x025c#64
  | .saveId => 0x02b0#64
  | .markKpk => 0x0350#64
  | .storeSess => 0x0408#64

@[expose] def MdpFutDropSite.exitOff : MdpFutDropSite → BitVec 64
  | .removeOpk => 0x02a0#64
  | .saveId => 0x02f4#64
  | .markKpk => 0x0394#64
  | .storeSess => 0x044c#64

@[expose] def MdpFutDropSite.dstOff : MdpFutDropSite → BitVec 64
  | .removeOpk => 0x320#64
  | .saveId => 0x2c0#64
  | .markKpk => 0x2f0#64
  | .storeSess => 0x350#64

@[expose] def MdpFutDropSite.futSz : MdpFutDropSite → Nat
  | .removeOpk => 16
  | .saveId => 32
  | .markKpk => 32
  | .storeSess => 32

@[expose] def MdpFutDropSite.vtAtom : MdpFutDropSite → ObjDataAtom
  | .removeOpk => removePreKeyFutVtAtom
  | .saveId => saveIdentityFutVtAtom
  | .markKpk => markKyberPreKeyUsedFutVtAtom
  | .storeSess => storeSessionFutVtAtom

@[expose] def MdpFutDropSite.pollAtom : MdpFutDropSite → CodeAtom
  | .removeOpk => removePreKeyPollAtom
  | .saveId => saveIdentityPollAtom
  | .markKpk => markKyberPreKeyUsedPollAtom
  | .storeSess => storeSessionPollAtom

theorem MdpFutDropSite.vtLoaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    (site : MdpFutDropSite) → ctx ⊢ DynFutureVtableLoaded pl site.vtAtom site.pollAtom site.futSz
  | .removeOpk => hs.vt_remove_opk
  | .saveId => hs.vt_save_identity
  | .markKpk => hs.vt_mark_kpk
  | .storeSess => hs.vt_store_session

set_option maxHeartbeats 400000 in
/-- Steps any of the 4 `mdpWin025cAtom` `dyn Future` drop blocks (`0x025c`, `0x02b0`, `0x0350`,
`0x0408`), copying the `40`-byte `sret` payload from `spF + 0x3f8` to `w22` + `spF + site.dstOff`,
invoking `fut_drop_noop_ok` if non-null, and freeing `BoxedFutRawOwn m.Block futPtr site.futSz`. -/
theorem mdp_fut_drop_025c (site : MdpFutDropSite) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Rest : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {futPtr w23 : BitVec 64} {tail40 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 32 + m.freeStackNeed ≤ rem) (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx23 : rb.x23 = w23) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hx28 : rb.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x22.truncate 32 = word32OfBytesLE tail40 0 → rOut.x23 = w23 →
      rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 →
      rOut.x28 = a.cxPtr → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + site.exitOff)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
          ptsTo (spF + site.dstOff) .full
            (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
          ptsToU32 ((spF + site.dstOff) + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
          ptsToUninit (spF + 0x3f0#64) 48 ∗ m.Heap pa sa ∗ Rest) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + site.entryOff)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
        ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr site.vtAtom.id) ∗
        BoxedFutRawOwn m.Block futPtr site.futSz ∗
        ptsToUninit (spF + site.dstOff) 32 ∗ ptsToUninit ((spF + site.dstOff) + 32#64) 4 ∗
        ptsToU64 (spF + 0x3f0#64) .full w23 ∗ ptsTo (spF + 0x3f8#64) .full tail40 ∗
        m.Heap pa sa ∗ Rest) post := by
  intro spF
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_ne, hfp_al, hfp_bnd⟩
  have _ := hfp_ne; have _ := hfp_al; have _ := hfp_bnd
  have hsplit40 := split_tail40_for_exit (spF + 0x3f8#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit40
  refine reaches_with_fut_vt (site.vtLoaded hs) ?_
  dsimp only
  sep_rw [hsplit40]
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := w23,
                           x26 := spF + 0x380#64, x27 := spF + 0x220#64, x28 := a.cxPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx23 hx26 hx27 hx28 ⊢
    rw [hsp, hx19, hx20, hx23, hx26, hx27, hx28]
  rw [hr]
  cases site with
  | removeOpk =>
    dsimp only [MdpFutDropSite.entryOff, MdpFutDropSite.exitOff, MdpFutDropSite.dstOff,
      MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, MdpFutDropSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x00 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin025cAtom.id 0x40
    dsimp only [spF]; sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hw22_pre : rPre.x22.truncate 32 = word32OfBytesLE tail40 0 := by dsimp only [rPre]; simp
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x30#64)
          ((CodeAtomLoaded mdpWin025cAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c) ∗ ctx) ∗
            regsOwn rD ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToU64 (pl.atomAddr removePreKeyFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr removePreKeyFutVtAtom.id + 0x08#64) .discarded 16#64 ∗
            ptsToU64 (pl.atomAddr removePreKeyFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr removePreKeyFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr removePreKeyPollAtom.id) ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr removePreKeyFutVtAtom.id) ∗
            ptsToUninit futPtr 16 ∗ m.Block futPtr 16 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x320#64) .full
              (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
            ptsToU32 ((rb0.sp - 0xcf0#64) + 0x340#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
            ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full w23 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full tail40 ∗
            m.Heap pa sa ∗ Rest) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                  x21 := futPtr, x22 := rPre.x22, x23 := w23, x24 := pl.atomAddr removePreKeyFutVtAtom.id,
                  x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
        (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)]
      sym_steps 4
      sym_call (liftMdpSymOk mdpWin025cAtom 0x25c (dealloc_no_refund_in_hrm_ctx m futPtr 16 pa sa hpl hs.runtimeCtx hm))
      have hcsF := ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x02a0#64 ?_
      refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
      refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
      sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) tail40 40 ht40,
        uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 8 40 0x3f8 48]
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (hk rOut rfl rfl rfl hw22_pre rfl rfl rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)))
    dsimp only [spF] at hsplit40
    sym_branch hdz
    · sym_bind_regs rD0; sep_rw [hsplit40.symm]
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD0 cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCall
      have hcsPre : CalleeSavedPreserved rPre rCall := cs_of_fields
      exact reaches_blr_call (rb := rCall) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x30#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl
        (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
        fun rD1 hcsD1 => by
          sep_rw [hsplit40.symm]
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))
  | saveId =>
    dsimp only [MdpFutDropSite.entryOff, MdpFutDropSite.exitOff, MdpFutDropSite.dstOff,
      MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, MdpFutDropSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x54 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin025cAtom.id 0x94
    dsimp only [spF]; sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hw22_pre : rPre.x22.truncate 32 = word32OfBytesLE tail40 0 := by dsimp only [rPre]; simp
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x84#64)
          ((CodeAtomLoaded mdpWin025cAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c) ∗ ctx) ∗
            regsOwn rD ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr saveIdentityPollAtom.id) ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
            ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x2c0#64) .full
              (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
            ptsToU32 ((rb0.sp - 0xcf0#64) + 0x2e0#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
            ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full w23 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full tail40 ∗
            m.Heap pa sa ∗ Rest) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                  x21 := futPtr, x22 := rPre.x22, x23 := w23, x24 := pl.atomAddr saveIdentityFutVtAtom.id,
                  x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
        (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)]
      sym_steps 4
      sym_call (liftMdpSymOk mdpWin025cAtom 0x25c (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
      have hcsF := ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x02f4#64 ?_
      refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
      refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
      sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) tail40 40 ht40,
        uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 8 40 0x3f8 48]
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (hk rOut rfl rfl rfl hw22_pre rfl rfl rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)))
    dsimp only [spF] at hsplit40
    sym_branch hdz
    · sym_bind_regs rD0; sep_rw [hsplit40.symm]
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD0 cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCall
      have hcsPre : CalleeSavedPreserved rPre rCall := cs_of_fields
      exact reaches_blr_call (rb := rCall) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x84#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl
        (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
        fun rD1 hcsD1 => by
          sep_rw [hsplit40.symm]
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))
  | markKpk =>
    dsimp only [MdpFutDropSite.entryOff, MdpFutDropSite.exitOff, MdpFutDropSite.dstOff,
      MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, MdpFutDropSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0xf4 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin025cAtom.id 0x134
    dsimp only [spF]; sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hw22_pre : rPre.x22.truncate 32 = word32OfBytesLE tail40 0 := by dsimp only [rPre]; simp
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x124#64)
          ((CodeAtomLoaded mdpWin025cAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c) ∗ ctx) ∗
            regsOwn rD ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
            ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x2f0#64) .full
              (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
            ptsToU32 ((rb0.sp - 0xcf0#64) + 0x310#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
            ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full w23 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full tail40 ∗
            m.Heap pa sa ∗ Rest) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                  x21 := futPtr, x22 := rPre.x22, x23 := w23, x24 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
                  x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
        (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)]
      sym_steps 4
      sym_call (liftMdpSymOk mdpWin025cAtom 0x25c (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
      have hcsF := ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x0394#64 ?_
      refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
      refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
      sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) tail40 40 ht40,
        uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 8 40 0x3f8 48]
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (hk rOut rfl rfl rfl hw22_pre rfl rfl rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)))
    dsimp only [spF] at hsplit40
    sym_branch hdz
    · sym_bind_regs rD0; sep_rw [hsplit40.symm]
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD0 cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCall
      have hcsPre : CalleeSavedPreserved rPre rCall := cs_of_fields
      exact reaches_blr_call (rb := rCall) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x124#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl
        (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
        fun rD1 hcsD1 => by
          sep_rw [hsplit40.symm]
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))
  | storeSess =>
    dsimp only [MdpFutDropSite.entryOff, MdpFutDropSite.exitOff, MdpFutDropSite.dstOff,
      MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, MdpFutDropSite.pollAtom] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x1ac hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin025cAtom.id 0x1ec
    dsimp only [spF]; sym_steps 9; sym_bind_regs rPre
    have hsimdPre : SimdV10To15Eq rb0 rPre := simdV10To15Eq_upd hsimd
    have hw22_pre : rPre.x22.truncate 32 = word32OfBytesLE tail40 0 := by dsimp only [rPre]; simp
    have hjoin : ∀ rD : MachineRegs, CalleeSavedPreserved rPre rD →
        Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x1dc#64)
          ((CodeAtomLoaded mdpWin025cAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c) ∗ ctx) ∗
            regsOwn rD ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr storeSessionPollAtom.id) ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
            ptsToUninit futPtr 32 ∗ m.Block futPtr 32 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x350#64) .full
              (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
            ptsToU32 ((rb0.sp - 0xcf0#64) + 0x370#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
            ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full w23 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full tail40 ∗
            m.Heap pa sa ∗ Rest) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
      rw [regs_eq_of_fields rD
        { rD with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                  x21 := futPtr, x22 := rPre.x22, x23 := w23, x24 := pl.atomAddr storeSessionFutVtAtom.id,
                  x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
        (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h26 := hcsD.x26_eq)
        (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)]
      sym_steps 4
      sym_call (liftMdpSymOk mdpWin025cAtom 0x25c (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
      have hcsF := ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x044c#64 ?_
      refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
      refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
      sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) tail40 40 ht40,
        uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 8 40 0x3f8 48]
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (hk rOut rfl rfl rfl hw22_pre rfl rfl rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)))
    dsimp only [spF] at hsplit40
    sym_branch hdz
    · sym_bind_regs rD0; sep_rw [hsplit40.symm]
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD0 cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCall
      have hcsPre : CalleeSavedPreserved rPre rCall := cs_of_fields
      exact reaches_blr_call (rb := rCall) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x1dc#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl
        (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
        fun rD1 hcsD1 => by
          sep_rw [hsplit40.symm]
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoin rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 3. Error Plaintext Drop (`+0x0544 -> +0x3558`) & `save_identity` (`+0x3508 -> +0x02fc`) -/

set_option maxHeartbeats 400000 in
/-- Steps `+0x0544..+0x0568 -> +0x3558`, copying the `36`-byte error tail from `errScratchPtr` to
`spF + 0x380..0x3a4`, freeing `RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt`, and invoking
`mdp_drop_record_and_err_at_3558`. -/
theorem mdp_store_err_free_pt_0544 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre StackRest Frame Out : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {errScratchPtr w0 : BitVec 64}
    {pt tail40 : List (BitVec 8)} {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.freeStackNeed ≤ rem) (ht40 : tail40.length = 40)
    (herr_bnd : errScratchPtr.toNat + 36 ≤ 2 ^ 64)
    (hstack_repack : (ptsToUninit errScratchPtr 36 ∗ StackRest) ⊢
      (ptsToUninit (rb0.sp - 0xcf0#64) 0x380 ∗ ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc))
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx8 : rb.x8 = errScratchPtr)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE tail40 0) (hx23 : rb.x23 = w0)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa sa) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0544#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
        ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsTo errScratchPtr .full
          (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
        ptsToU32 (errScratchPtr + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        ptsToUninit (spF + 0x380#64) 32 ∗ ptsToUninit (spF + 0x3a0#64) 4 ∗
        StackRest ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  dsimp only [RustVecU8Own]
  rw [show (a.futPtr + 0x280#64) + 8#64 = a.futPtr + 0x288#64 by bv_omega,
      show (a.futPtr + 0x280#64) + 16#64 = a.futPtr + 0x290#64 by bv_omega]
  sym_open_inv as ⟨ptCap, ptBuf, _, hpt_le, hpt_c63, hpt_nz, hpt_bnd⟩
  refine reaches_with_mdpSub mdpWin0538Atom 0x0538 0x0c hpl hctx mdpWin0538Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven mdpWin0538Atom.id 0x2c; have _ := hspF_al; have _ := hrem; have _ := herr_bnd
  have hr : rb = { rb with sp := spF, x8 := errScratchPtr, x19 := a.futPtr, x20 := a.pollSretPtr,
                           x23 := w0, x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx8 hx19 hx20 hx23 hx26 hx27 ⊢
    rw [hsp, hx8, hx19, hx20, hx23, hx26, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 5; sym_branch hcbz_cap
  · have hc0 : ptCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_cap
    subst hc0; simp only [↓reduceIte]
    sym_bind_regs r3558; refine reaches_exit_sub pl ctx 0x3558#64 ?_
    refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (a.futPtr + 0x280#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x288#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x290#64) 8 ?_
    refine reaches_forget_at (errScratchPtr + 32#64) 4 ?_
    sep_rw [forget_ptsTo_len errScratchPtr (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 32 rfl,
      uninit_merge errScratchPtr 32 4 36,
      uninit_merge a.futPtr 0x70 0x70 0xe0,
      uninit_merge_off a.futPtr 0x250 0x30 8 0x280 0x38,
      uninit_merge_off a.futPtr 0x250 0x38 8 0x288 0x40,
      uninit_merge_off a.futPtr 0x250 0x40 8 0x290 0x48,
      uninit_merge_off a.futPtr 0x250 0x48 0x28 0x298 0x70]
    refine reaches_apply_sub hstack_repack (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (mdp_drop_record_and_err_at_3558 m a (rb := r3558) (rem := rem) (pa := pa) (sa := sa)
        (w0 := w0) (tail40 := tail40) (prev := prev) (curr := curr) (Frame := Frame)
        hpl hctx hs.runtimeCtx hm ha hsp0 hf_le hrem ht40
        rfl rfl rfl rfl rfl hw22 (simdV10To15Eq_upd hsimd) hwand)
    dsimp only [ptsToU32, ptsToU64]; sep_perm
  · have hc_ne : ptCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_cap
    simp only [hc_ne, ↓reduceIte]
    have hpt_u : (ptsTo ptBuf .full pt ∗ ptsToUninit (ptBuf + BitVec.ofNat 64 pt.length) (ptCap - pt.length)) ⊢
        |==> ptsToUninit ptBuf ptCap := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo_len ptBuf pt pt.length rfl)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      rw [uninit_merge ptBuf pt.length (ptCap - pt.length) ptCap (by omega) (by omega)]
      exact Entails.rfl
    refine reaches_bupd_sub hpt_u (by sep_frame; exact Entails.rfl) ?_
    have _ := hpt_nz
    sym_steps 2
    sym_call (liftMdpSymOk mdpWin0538Atom 0x0538 (dealloc_no_refund_in_hrm_ctx m ptBuf ptCap pa sa hpl hs.runtimeCtx hm))
    have hcsD := ‹CalleeSavedPreserved _ _›
    sym_steps 1; sym_bind_regs r3558; refine reaches_exit_sub pl ctx 0x3558#64 ?_
    refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (a.futPtr + 0x280#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x288#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x290#64) 8 ?_
    refine reaches_forget_at (errScratchPtr + 32#64) 4 ?_
    sep_rw [forget_ptsTo_len errScratchPtr (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 32 rfl,
      uninit_merge errScratchPtr 32 4 36,
      uninit_merge a.futPtr 0x70 0x70 0xe0,
      uninit_merge_off a.futPtr 0x250 0x30 8 0x280 0x38,
      uninit_merge_off a.futPtr 0x250 0x38 8 0x288 0x40,
      uninit_merge_off a.futPtr 0x250 0x40 8 0x290 0x48,
      uninit_merge_off a.futPtr 0x250 0x48 0x28 0x298 0x70]
    refine reaches_apply_sub hstack_repack (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (mdp_drop_record_and_err_at_3558 m a (rb := r3558) (rem := rem) (pa := pa) (sa := sa)
        (w0 := w0) (tail40 := tail40) (prev := prev) (curr := curr) (Frame := Frame)
        hpl hctx hs.runtimeCtx hm ha hsp0 hf_le hrem ht40
        rfl rfl rfl rfl rfl hw22 (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsD)) hwand)
    dsimp only [ptsToU32, ptsToU64]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
