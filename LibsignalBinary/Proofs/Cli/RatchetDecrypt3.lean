/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module


public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4

/-!
# `libsignal_cli_ratchet::decrypt_signal` Store, Trust, & Save Tail (`Cli.RatchetDecrypt3`)

Sub-atoms (`0x07bc`, `0x1fa8`, `0x2128`), `set_session_state`, `Vec<SPE>` drop, `remote_identity_key`,
`is_trusted_identity`, `save_identity`, `store_session`, and `dec_store_tail_from_07bc`
(`+0x07bc -> +0x250c`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk Dfrac CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append fdCredit fsEntries)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn IdentityKeyAt PublicKeyAt ProtoSessionData
  SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliRatchetDecryptLoadedCtx cliRatchetDecryptLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey RemoteIkResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionStateRemoteIkSpec_frameX16
  sessionStateRemoteIkSpec_frameX30 setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  isTrustedIdentitySym isTrustedIdentityFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  StoresTraitVtablesLoaded stores_trait_vtables_of_mainCore_ctx noopRetSpec noopRetSpec_frameX16
  noopRetSpec_frameX30 DynFutureVtableLoaded dirUpsert DirValidRead identitiesDirBytes
  evalPeerIdentity PollReadyBoolResultOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (isTrustedIdentitySpec isTrustedIdentityPollSpec
  saveIdentitySpec saveIdentityPollSpec storeSessionSpec storeSessionPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat
  ofNat64_eq_zero_iff reloc_vecU8 reloc_sessionStructure memcpy_in_rd)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30 drop_glue_session_structure_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 reaches_materialize_uninit
  reaches_blr_call relocAt_of_relocHead relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64
  reaches_forget_u8 reaches_forget_boxed32Ptr3 reaches_forget_boxed32Trust)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq
  reaches_apply_sub ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_clean_ctx
  pollReadyUnit_true pollReadyUnit_false pollReadyBool_some)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self
  shiftAtomPl_symAddr_apply checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd
  simdV10To15Eq_step DecArgSlots DecWakerCtx DecClosureEnv reaches_pers_extract sepImp_mp_swap
  split_ptsTo_word32 readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  liftDecSymOk liftDecAtomOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (decSub_ret_eq Words36At ptsTo_eq_words36
  words36_of_16_4_16 ptsTo_40_eq_u32_words36 reaches_forget_words36 evalBfiW32
  evalBfiW32_ubfm_lsr8 dec_ubfm_lsr8_word32 evalBitfield_bfi8_bytes decWin2288Atom
  decWin2288Atom_ok decWin1e08Atom decWin1e08Atom_ok DecExitPost DecSpillSlots DecSpeVecOwn
  reaches_forget_decSpillSlots reaches_forget_decClosureEnv dec_exit_at_250c
  dec_drop_pt_and_record_err_at_22cc dec_untrusted_err_at_2288 dec_vec_spe_drop_at_1ec4)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_))

local macro "def_opt_drop" name:ident subAtom:term:max startOff:term:max locOff:term:max nextLoc:term:max fullOff:term:max nextFull:term:max hok:term:max : command =>
  `(private theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx P Frame : SepProp} [SepPersistent ctx] (rb : MachineRegs) {dropFn : BitVec 64} (rem : Nat)
      {post : BitVec 64 → SepProp}
      (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
      (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
      (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
        Reaches onExit (pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 $nextFull) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 $fullOff) P post := by
    refine Reaches.mono_pre hpre ?_
    refine reaches_with_decSub $subAtom $startOff $locOff hpl hctx $hok rfl fun hsub _ => ?_
    have _ := hsub
    have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
    rw [hr]; sym_branch _hdz
    · exit_dec_sub pl ctx (BitVec.ofNat 64 $nextFull); sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
    · sym_steps 1; sym_step; sym_bind_regs rC
      refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
        (nextPc := pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 $nextFull) hdrop hsp
        (by dsimp only [rC]; exact decSub_ret_eq pl $subAtom $startOff $nextLoc $nextFull) (Nat.zero_le rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
        fun rb' hcs => Reaches.mono_pre
          (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
          (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs)))

/-! ## 1. Sub-Atom Windows (`0x07bc`, `0x1fa8`, `0x2128`) & Vtable/Splitter Helpers -/

@[expose] def decWin07bcAtom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x07bc }, align := 4,
    bytes := [
      0x911843e0#32, 0x913303e1#32, 0x52802b02#32, 0x94000000#32, 0x91020380#32, 0x911843e1#32, 0x94000000#32, 0x92800039#32, 0x140005ba#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x18, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false, addend := 0 }
    ] }

@[expose] def decWin1fa8Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1fa8 }, align := 4,
    bytes := [
      0x910303e8#32, 0xf940afe9#32, 0x3dc12fe0#32, 0x9107d116#32, 0xb944c3e8#32, 0xb902b3f5#32, 0xb100053f#32, 0x3d8002c0#32, 0xb902c7e8#32, 0x54002c20#32, 0x911843e8#32, 0x91026380#32,
      0x94000000#32, 0x395843e8#32, 0x7100051f#32, 0x54002c20#32, 0x911843e9#32, 0x395847e8#32, 0x3cc02120#32, 0x3cc12121#32, 0x3d8333e0#32, 0x3d8337e1#32, 0x36002ce8#32, 0x910303e8#32,
      0x3dc333e0#32, 0x3dc337e1#32, 0x91082113#32, 0xa952a3e0#32, 0xad000660#32, 0xf94087e1#32, 0xaa1303e2#32, 0x52800023#32, 0xf9401908#32, 0xd63f0100#32, 0xf9017be0#32, 0x911843e8#32,
      0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32, 0xf9430bf9#32, 0xb1000f3f#32, 0x540006c1#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x30, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }
    ] }

@[expose] def decWin2128Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x2128 }, align := 4,
    bytes := [
      0xf9417ffa#32, 0x911843ea#32, 0x395863f5#32, 0x3cc0c140#32, 0x39586ff7#32, 0x3cc1c141#32, 0xb9463fe9#32, 0xf9400348#32, 0x78409158#32, 0xf9417bf4#32, 0x3d8147e0#32, 0x3d814be1#32,
      0xb90533e9#32, 0xb4000068#32, 0xaa1403e0#32, 0xd63f0100#32, 0xf9400741#32, 0xb4000081#32, 0xf9400b42#32, 0xaa1403e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000241#32, 0x36000335#32,
      0xa952a3e0#32, 0xaa1303e2#32, 0xf94087e1#32, 0xf9401508#32, 0xd63f0100#32, 0xf9017be0#32, 0x911843e8#32, 0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32, 0xf9430bf9#32,
      0xb1000f3f#32, 0x54000d81#32, 0x528000a8#32, 0x17ffffa5#32, 0x3dc147e0#32, 0x3dc14be1#32, 0x2a174314#32, 0xb94533e8#32, 0x3d816be0#32, 0x3d816fe1#32, 0xb905c3e8#32, 0x1400003a#32,
      0x90000008#32, 0xf9400108#32, 0xf100051f#32, 0x540004a9#32, 0x910303e8#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x50, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc0, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xc4, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin07bcAtom_ok : checkSubCodeAtom decryptSignalAtom decWin07bcAtom 0x07bc = true := by decide
set_option maxRecDepth 200000 in
theorem decWin1fa8Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1fa8Atom 0x1fa8 = true := by decide
set_option maxRecDepth 200000 in
theorem decWin2128Atom_ok : checkSubCodeAtom decryptSignalAtom decWin2128Atom 0x2128 = true := by decide

private theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem vt_slot_store_session_rd {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded
        (pl.symAddr ExtDepsStoresLayout.storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem vt_slot_save_identity_rd {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded
        (pl.symAddr ExtDepsStoresLayout.saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]
        exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem decArgSlots_u64 (spF : BitVec 64) (pl : LinkPlacement)
    (smPtr remotePtr localPtr sessPtr idPtr : BitVec 64) :
    DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr =
      (ptsTo (spF + 0xc0#64) .full (leBytes64 smPtr ++ leBytes64 remotePtr) ∗
        ptsTo (spF + 0xd0#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
        ptsTo (spF + 0xe0#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
        ptsTo (spF + 0xf0#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 (spF + 0xe8f#64)) ∗
        ptsToU64 (spF + 0x100#64) .full smPtr ∗ ptsToU64 (spF + 0x108#64) .full remotePtr ∗
        ptsToU64 (spF + 0x110#64) .full localPtr ∗ ptsToU64 (spF + 0x118#64) .full sessPtr ∗
        ptsToU64 (spF + 0x120#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsToU64 (spF + 0x128#64) .full idPtr ∗
        ptsToU64 (spF + 0x130#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (spF + 0x138#64) .full (spF + 0xe8f#64)) := by
  dsimp only [DecArgSlots]
  rw [← ptsToU64_pair_eq (spF + 0x100#64), ← ptsToU64_pair_eq (spF + 0x110#64),
      ← ptsToU64_pair_eq (spF + 0x120#64), ← ptsToU64_pair_eq (spF + 0x130#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem split_ptsTo_24_u32_u128_u32 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) hl, split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

def_opt_drop opt_drop_at_215c decWin2128Atom 0x2128 0x034 0x040 0x215c 0x2168 decWin2128Atom_ok
def_opt_drop opt_drop_at_2398 decWin2288Atom 0x2288 0x110 0x11c 0x2398 0x23a4 decWin2288Atom_ok
def_opt_drop opt_drop_at_2440 decWin2288Atom 0x2288 0x1b8 0x1c4 0x2440 0x244c decWin2288Atom_ok

/-! ## 2. `set_session_state`, `Vec<SPE>` Drop, & `remote_identity_key` (`+0x07bc -> +0x201c`) -/

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

set_option maxHeartbeats 400000 in
private theorem dec_set_state_and_remote_ik_from_07bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : max (160 + m.freeStackNeed) pops.callStack ≤ rem)
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hset : pops.allowSetSessionState)
    (hsp : rb.sp = spF) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = spF + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x0 = idPtr →
      rOut.x8 = pl.atomAddr identityStoreVtAtom.id → rOut.x19 = spF + 0x2c8#64 →
      rOut.x22 = spF + 0x2b4#64 → rOut.x27 = sretPtr → rOut.x28 = spF + 0xc0#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x201c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
          RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
          IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
          ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd) ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd'' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ : 160 + m.freeStackNeed ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  have _ : m.freeStackNeed ≤ rem := by omega
  refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32 (by sep_frame; exact Entails.rfl)
    (reaches_forget_decClosureEnv spF smPtr remotePtr (by sep_frame; exact Entails.rfl) ?_)
  merge_seg (spF + 0x500#64) [0xd0, 0x28]
  split_seg (spF + 0x610#64) [344, 0x558]
  sep_rw [reloc_sessionStructure m.Block .full sd'' (spF + 0xcc0#64) (spF + 0x610#64) (by bv_omega)]
  sym_open_inv as ⟨raw344, hraw344⟩
  have hrec_in : (RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
      OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd)) ⊢
      SessionRecordRawOwn m.Block (spF + 0x140#64) .full [] (some sd) := by
    dsimp only [SessionRecordRawOwn]
    rw [pure_eq_emp (by bv_omega : (spF + 0x140#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj,
        show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hrec_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_decSub decWin07bcAtom 0x07bc 0x000 hpl hctx decWin07bcAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin07bcAtom.id 0x0c; have _ := hven decWin07bcAtom.id 0x18; have _ := hsp_al
  have hr0 : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr0]; sym_steps 3
  have _ : raw344.length < 2 ^ 63 := by omega
  have _ : (spF + 0x610#64).toNat + raw344.length ≤ 2 ^ 64 := by rw [hraw344]; bv_omega
  have _ : (spF + 0xcc0#64).toNat + raw344.length ≤ 2 ^ 64 := by rw [hraw344]; bv_omega
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 344#64) = BitVec.ofNat 64 raw344.length by rw [hraw344]; decide]
  sym_call (liftDecSymOk decWin07bcAtom 0x07bc (memcpy_in_rd .full raw344 hpl hctx))
  have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
  sep_rw [sepImp_mp_swap (ptsTo (spF + 0x610#64) .full raw344) (SessionStructureOwn m.Block (spF + 0x610#64) .full sd'')]
  refine reaches_forget_ptsTo_len (spF + 0xcc0#64) 344 hraw344 (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2; rw [show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega]
  sym_call (liftDecSymOk decWin07bcAtom 0x07bc (hproto.session_record_set_state_ok hset (spF + 0x140#64) (spF + 0x610#64) [] (some sd) sd'' pa sa))
  have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
  sym_steps 2; exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs _r1ec4
  dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega,
      show OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') = SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' by delta OptSessionStructureOwn; rfl]
  merge_seg (spF + 0x610#64) [344, 0x558, 344, 0x88]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_vec_spe_drop_at_1ec4 m hpl hctx hrt hm hsp_al (by omega) rfl (simdV10To15Eq_upd hs2)
      fun r1f88 f_sp f_25 f_27 f_28 hs3 => ?_)
  have hx25_1f88 : r1f88.x25 = resultOkNeg2Word := f_25
  have hx27_1f88 : r1f88.x27 = sretPtr := by rw [f_27]
  have hx28_1f88 : r1f88.x28 = spF + 0xc0#64 := by rw [f_28]
  dsimp only [PollReadyVecResultOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x4d8#64) (spF + 0x2b0#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp := split_ptsTo_24_u32_u128_u32 (spF + 0x4d8#64) hbsPt24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt_sp
  split_seg (spF + 0x320#64) [0x190, 16, 4, 12]
  split_seg (spF + 0x2b0#64) [4, 16, 4, 32, 0x18]
  split_seg (spF + 0x610#64) [56, 0x678, 16, 16, 0x1c0]
  rw [hpt_sp]
  refine reaches_with_decSub decWin1e08Atom 0x1e08 0x180 hpl hctx decWin1e08Atom_ok rfl fun hsubE _ => ?_
  have _ := hsubE
  have hr1 : r1f88 = { r1f88 with sp := spF, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r1f88; dsimp only at f_sp hx25_1f88 hx27_1f88 hx28_1f88 ⊢; rw [f_sp, hx25_1f88, hx27_1f88, hx28_1f88]
  rw [hr1]; sym_steps 7; sym_branch _hneg2; exit_dec_sub pl ctx 0x1fa8#64
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x000 hpl hctx decWin1fa8Atom_ok rfl fun hsubF hvenF => ?_
  have _ := hsubF; have _ := hvenF decWin1fa8Atom.id 0x30
  sym_steps 9; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd'')]
    sym_steps 2; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    have _ : (spF + 0x610#64).toNat % 8 = 0 := by bv_omega
    have _ : (spF + 0x610#64).toNat + 56 ≤ 2 ^ 64 := by bv_omega
    have _ := hrik_63
    sym_call (liftDecSymOk decWin1fa8Atom 0x1fa8 (hproto.session_state_remote_ik_ok (spF + 0x610#64) (spF + 0x158#64) .full sd''))
    have hs4 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hs3)) ‹CalleeSavedPreserved _ _›
    rw [hrik_dec]; change _ ∧ _ at *; dsimp only [Except.map, RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨pad22, _, hpad22, _⟩
    have h612_sp : ptsTo (spF + 0x612#64) .full remoteIk.publicKey.bytes.toList =
        (ptsToU128 (spF + 0x612#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x622#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) := by
      rw [split_ptsTo_word128 (spF + 0x612#64) (n := 16) (by simp),
          split_ptsTo_word128 ((spF + 0x612#64) + 16#64) (n := 0) (by simp),
          show (remoteIk.publicKey.bytes.toList.drop 16).drop 16 = [] by simp, AtomSep.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show (spF + 0x610#64) + 1#64 = spF + 0x611#64 by bv_omega,
        show (spF + 0x610#64) + 2#64 = spF + 0x612#64 by bv_omega,
        show (spF + 0x610#64) + 0x22#64 = spF + 0x632#64 by bv_omega, h612_sp,
        decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
    sym_steps 2; sym_branch _herr0; sym_steps 6; sym_branch _htbz1; sym_steps 6
    exit_dec_sub pl ctx 0x201c#64; sym_bind_regs rOut
    rw [← ptsToU128_pair_eq (spF + 0x2c8#64), ← ptsToU64_pair_eq (spF + 0x128#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpt_pack : (ptsTo (spF + 0x2b0#64) .full (leBytes32 (word32OfBytesLE bsPt24 0)) ∗
        ptsTo (spF + 0x2b4#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
        ptsTo (spF + 0x2c4#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
        (ptsTo (spF + 0x2b0#64) .full bsPt24 -∗ RustVecU8Own m.Block (spF + 0x2b0#64) .full pt)) ⊢
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt := by
      have hp := split_ptsTo_24_u32_u128_u32 (spF + 0x2b0#64) hbsPt24
      dsimp only [ptsToU32, ptsToU128] at hp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo (spF + 0x2b0#64) _ _), ← hp]
      exact sepImp_mp_swap _ _
    have hrik_pack : (ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x2d8#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.toList.drop 16) 0)) ⊢
        IdentityKeyAt (spF + 0x2c8#64) .full remoteIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [pure_eq_emp (by bv_omega : (spF + 0x2c8#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj,
          split_ptsTo_word128 (spF + 0x2c8#64) (n := 16) (by simp),
          split_ptsTo_word128 ((spF + 0x2c8#64) + 16#64) (n := 0) (by simp),
          show (remoteIk.publicKey.bytes.toList.drop 16).drop 16 = [] by simp, AtomSep.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hpt_pack (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub hrik_pack (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_forget_ptsTo_len (spF + 0x4b0#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x4c0#64) 4 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x4d0#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x4d8#64) 4 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x4dc#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0x4ec#64) 4 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 htail16 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_u8 (spF + 0x610#64) 0#8 (by sep_frame; exact Entails.rfl)
                    (reaches_forget_u8 (spF + 0x611#64) 1#8 (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (spF + 0x612#64) 16 rfl (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (spF + 0x622#64) 16 rfl (by sep_frame; exact Entails.rfl)
                          (reaches_forget_ptsTo_len (spF + 0x632#64) 22 hpad22 (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (spF + 0xcc0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                              (reaches_forget_ptsTo_len (spF + 0xcd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))))))))))
    merge_seg (spF + 0x320#64) [0x190, 16, 4, 12, 8, 4, 16, 4, 16, 0xf8, 24, 1, 1, 16, 16, 22, 0x678, 16, 16, 0x1c0]
    refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
      (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_cancel) (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs4))

/-! ## 3. `store_session` Ok Epilogue (`+0x2468 -> +0x250c`) & `save_identity + store_session` (`+0x2188`) -/

set_option maxHeartbeats 400000 in
private theorem dec_store_ok_from_2468 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx22 : rb.x22 = (rb0.sp - 3856#64) + 0x2b4#64)
    (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2468#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        ptsToUninit (spF + 0x2c8#64) 0x38 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  split_seg (spF + 0x320#64) [32, 4, 0x25c, 16, 4, 16, 0x8dc]
  refine reaches_materialize_uninit (spF + 0x5b4#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x2b0#64) (sretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp := split_ptsTo_24_u32_u128_u32 (spF + 0x2b0#64) hbsPt24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt_sp; rw [hpt_sp]
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  unfold RustVecVecU8Own RustVecU8SliceOwn
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, hpv24, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  rw [show (spF + 0x140#64) + 16#64 = (spF + 0x140#64) + 8#64 + 8#64 by bv_omega]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq ((spF + 0x140#64) + 8#64) prevBuf 0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let bs40 := bsPt24 ++ pad16
  have hl40 : bs40.length = 40 := by simp [bs40, hbsPt24, hpad16]
  have hw0_32 : word32OfBytesLE bs40 0 = word32OfBytesLE bsPt24 0 := by
    have hle : leBytes32 (word32OfBytesLE bs40 0) = leBytes32 (word32OfBytesLE bsPt24 0) := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hl40]), AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24])]
      simp [bs40, List.take_append_of_le_length (by simp [hbsPt24] : 4 ≤ bsPt24.length)]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  have h24f0 : ∀ rF : MachineRegs, rF.sp = spF → rF.x21 = (word32OfBytesLE bsPt24 0).zeroExtend 64 →
      rF.x27 = sretPtr → SimdV10To15Eq rb0 rF →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x24f0#64)
        (ctx ∗ regsOwn rF ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x340#64) 4 ∗
          ptsToUninit (spF + 0x344#64) 0x25c ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
          ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro rF s_sp s_21 s_27 hsF; dsimp only [Words36At]
    refine reaches_with_decSub decWin2288Atom 0x2288 0x268 hpl hctx decWin2288Atom_ok rfl fun hsubF _ => ?_
    have _ := hsubF
    have hrF : rF = { rF with sp := spF, x21 := (word32OfBytesLE bsPt24 0).zeroExtend 64, x27 := sretPtr } := by
      cases rF; dsimp only at s_sp s_21 s_27 ⊢; rw [s_sp, s_21, s_27]
    rw [hrF]; sym_steps 7; exit_dec_sub pl ctx 0x250c#64; sym_bind_regs rEnd
    rw [← ptsToU128_pair_eq (spF + 0x320#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_words36 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
      (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    merge_seg (spF + 0x344#64) [0x25c, 36, 0x8dc]
    have hbfi : evalBfiW32 rEnd.x21 rEnd.x20 = word32OfBytesLE bs40 0 := by
      rw [hw0_32]; refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bsPt24 0) rfl ?_
      dsimp only [rEnd]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
      exact dec_ubfm_lsr8_word32 (word32OfBytesLE bsPt24 0)
    have hpack_ok : (ptsToU64 sretPtr .full rEnd.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗ m.Heap pa sa ∗ Frame) ⊢ Out := by
      refine Entails.trans ?_ hwand
      have hx25 : rEnd.x25 = resultOkNeg2Word := rfl
      have hs40 : ptsTo (sretPtr + 8#64) .full bs40 =
          (ptsTo (sretPtr + 8#64) .full bsPt24 ∗ ptsTo (sretPtr + 32#64) .full pad16) := by
        dsimp only [bs40]; rw [ptsTo_append (dq := .full) (by simp [hbsPt24, hpad16]), show BitVec.ofNat 64 bsPt24.length = 24#64 by simp [hbsPt24]]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hx25, hs40]
      have hpr : (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full bsPt24 ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ⊢ PollReadyVecResultOwn m.Block sretPtr (some pt) := by
        dsimp only [PollReadyVecResultOwn]; refine Entails.trans ?_ (sepExists_intro _ pad16)
        rw [pure_eq_emp ⟨hsret_48, hpad16⟩, emp_sepConj]
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full resultOkNeg2Word ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 ∗ (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt)) ∗
          ptsTo (sretPtr + 32#64) .full pad16)
          (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap (ptsTo (sretPtr + 8#64) .full bsPt24) (RustVecU8Own m.Block (sretPtr + 8#64) .full pt))))
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full bsPt24 ∗
        (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
        ptsTo (sretPtr + 32#64) .full pad16) ∗ (m.Heap pa sa ∗ Frame)) (Entails.trans (sepConj_mono_left _ hpr) (by sep_perm))
    exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (dec_exit_at_250c (rb := rEnd) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (Frame := (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗ m.Heap pa sa ∗ Frame)
        hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hbfi (simdV10To15Eq_upd hsF) hpack_ok)
  refine reaches_with_decSub decWin2288Atom 0x2288 0x1e0 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin2288Atom.id 0x204; have _ := hven decWin2288Atom.id 0x264
  have hr : rb = { rb with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx22 hx27 hx28 ⊢; rw [hsp, hx22, hx27, hx28]
  rw [hr]; sym_steps 7; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd'')]
    sym_steps 1; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    sym_call (liftDecAtomOk decWin2288Atom 0x2288 (drop_glue_session_structure_rd_ok m (spF + 0x158#64) sd'' pa sa hpl hctx hrt hm))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    have hw36_5a0 : (ptsTo (spF + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
        ptsTo (spF + 0x5b0#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
        ptsTo (spF + 0x5b4#64) .full pad16) = Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
      have hd4 : bs40.drop 4 = bsPt24.drop 4 ++ pad16 := by dsimp only [bs40]; exact List.drop_append_of_le_length (by simp [hbsPt24])
      have hp16 : ptsTo (spF + 0x5b4#64) .full pad16 = ptsToU128 (spF + 0x5b4#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0) := by
        have hd20 : (bs40.drop 4).drop 20 = pad16 := by rw [hd4, List.drop_append_of_le_length (by simp [hbsPt24])]; simp [hbsPt24]
        dsimp only [ptsToU128]; rw [hd20, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hpad16]), List.drop_zero, List.take_of_length_le (by simp [hpad16])]
      have hw0 : word128OfBytesLE (bsPt24.drop 4) 0 = word128OfBytesLE (bs40.drop 4) 0 := by
        have hle : leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0) = leBytes128 (word128OfBytesLE (bs40.drop 4) 0) := by
          rw [hd4, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbsPt24]), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbsPt24, hpad16])]
          simp [List.take_append_of_le_length (by simp [hbsPt24] : 16 ≤ (bsPt24.drop 4).length)]
        simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) hle
      have hw16 : word32OfBytesLE (bsPt24.drop 20) 0 = word32OfBytesLE ((bs40.drop 4).drop 16) 0 := by
        have hle : leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0) = leBytes32 (word32OfBytesLE ((bs40.drop 4).drop 16) 0) := by
          rw [hd4, List.drop_append_of_le_length (by simp [hbsPt24]), List.drop_drop]; simp only [Nat.reduceAdd]
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24]), AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24, hpad16])]
          simp [List.take_append_of_le_length (by simp [hbsPt24] : 4 ≤ (bsPt24.drop 20).length)]
        simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
      dsimp only [ptsToU128] at hp16; rw [hp16, hw0, hw16]
      simpa only [ptsToU32, ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] using words36_of_16_4_16 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
    refine reaches_apply_sub (Entails.of_eq hw36_5a0) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x2b4#64) (bs := leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) 16 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x2b0#64) (bs := leBytes32 (word32OfBytesLE bsPt24 0)) 4 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU32]; sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x2c4#64) (bs := leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))
    sym_steps 1; sym_branch _hpv_len0; sym_steps 1; sym_branch hpv0
    · exit_dec_sub pl ctx 0x24f0#64; sym_bind_regs rF
      have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (n := prevCap) (by omega)).mp hpv0
      subst hc0; simp only [↓reduceIte]
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      merge_seg (spF + 0x140#64) [24, 344, 4, 16, 4, 0x38]
      exact Reaches.mono_pre (by sep_cancel) (h24f0 rF rfl rfl rfl (simdV10To15Eq_upd hs1))
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
      simp only [hc_ne, ↓reduceIte, emp_sepConj]; have _ := hpvNe
      have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * prevCap) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := prevCap) (by omega), ofNat64_toNat (n := 24 * prevCap) (by omega)]; omega
      sym_steps 4; rw [hmul24]
      sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm))
      have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd hs1) ‹CalleeSavedPreserved _ _›
      exit_dec_sub pl ctx 0x24f0#64; sym_bind_regs rF
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      merge_seg (spF + 0x140#64) [24, 344, 4, 16, 4, 0x38]
      exact Reaches.mono_pre (by sep_cancel) (h24f0 rF rfl rfl rfl (simdV10To15Eq_upd hs2))

private theorem drop_poll32_at_2414 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr sessPtr remotePtr w25 : BitVec 64} {rem pa sa : Nat}
    {bs40 : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) (hl40 : bs40.length = 40)
    (hsp : rb.sp = spF) (hx25 : rb.x25 = w25) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x21 = (word32OfBytesLE bs40 0).zeroExtend 64 →
      rOut.x22 = rb.x22 → rOut.x25 = w25 → rOut.x27 = rb.x27 → rOut.x28 = rb.x28 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2460#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          Words36At (spF + 0x570#64) (bs40.drop 4) ∗ ptsToUninit (spF + 0x610#64) 48 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2414#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x570#64) 36 ∗ ptsToU64 (spF + 0x610#64) .full w25 ∗
        ptsTo (spF + 0x618#64) .full bs40 ∗
        BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (spF + 0x140#64) 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hrem
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  split_seg (spF + 0x570#64) [16, 16, 4]
  have h618_sp := ptsTo_40_eq_u32_words36 (spF + 0x618#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h618_sp
  rw [h618_sp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin2288Atom 0x2288 0x18c hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x25 := w25 } := by cases rb; dsimp only at hsp hx25 ⊢; rw [hsp, hx25]
  rw [hr]; sym_steps 11; exit_dec_sub pl ctx 0x2440#64; sym_bind_regs rPreD
  refine opt_drop_at_2440 rPreD rem hpl hctx hs.fut_drop_noop_ok hsp_al rfl
    (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
  rw [show rPreD.sp = spF from rfl]
  refine reaches_forget_boxed32Ptr3 futPtr sessPtr remotePtr (spF + 0x140#64) 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  refine reaches_with_decSub decWin2288Atom 0x2288 0x1c4 hpl hctx decWin2288Atom_ok rfl fun hsub2 hven2 => ?_
  have _ := hsub2; have _ := hven2 decWin2288Atom.id 0x1d4
  have hrD : rD = { rD with
      sp := spF, x19 := futPtr, x20 := pl.atomAddr storeSessionFutVtAtom.id,
      x21 := (word32OfBytesLE bs40 0).zeroExtend 64, x22 := rb.x22, x25 := w25, x27 := rb.x27, x28 := rb.x28 } := by
    have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq; have p21 := hcsD.x21_eq
    have p22 := hcsD.x22_eq; have p25 := hcsD.x25_eq; have p27 := hcsD.x27_eq; have p28 := hcsD.x28_eq
    cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p25 p27 p28 ⊢; rw [p0, p19, p20, p21, p22, p25, p27, p28]
  rw [hrD]; sym_steps 1; sym_branch _hsz32; sym_steps 2
  sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
  have hs2 := simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsD) ‹CalleeSavedPreserved _ _›
  exit_dec_sub pl ctx 0x2460#64; sym_bind_regs rOut
  refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x610#64) w25 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE bs40 0)) rfl
          (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
          (reaches_forget_words36 (spF + 0x61c#64) (bs := bs40.drop 4) (by simp [hl40])
            (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))))
  merge_seg (spF + 0x2f0#64) [8, 8]
  merge_seg (spF + 0x610#64) [8, 4, 36]
  exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (hk rOut rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))

set_option maxHeartbeats 400000 in
private theorem dec_save_and_store_from_2188 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {peerOpt : Option IdentityKey}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa : 2 * 2165000 + sops.pollPhys + sops.sessPollPhys ≤ pa)
    (hsa : 2 * 128 + sops.pollSlots + sops.sessPollSlots ≤ sa)
    (hpa_orig : paOrig ≤ pa - (2 * 2165000 + sops.pollPhys + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa - (2 * 128 + sops.pollSlots + sops.sessPollSlots))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx19 : rb.x19 = (rb0.sp - 3856#64) + 0x2c8#64)
    (hx22 : rb.x22 = (rb0.sp - 3856#64) + 0x2b4#64) (hx27 : rb.x27 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some sd'') = some serBs →
      paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c2 c3 : DirChanges), sops.sessEnc [] (some sd'') = none →
      paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2188#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
        ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_48 : (spF + 0x610#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  split_seg (spF + 0x2e8#64) [8, 8, 8]
  split_seg (spF + 0x320#64) [0x220, 16, 16, 4, 12, 36, 0x7c, 48, 0x860]
  rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  refine reaches_pers_extract (vt_slot_save_identity_rd hctx) ?_; sym_open_inv as ⟨_⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
  refine reaches_with_decSub decWin2128Atom 0x2128 0x060 hpl hctx decWin2128Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx19 hx22 hx27 hx28 ⊢; rw [hsp, hx19, hx22, hx27, hx28]
  rw [hr]; sym_steps 4; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x219c#64)
    (hs.save_identity_ok idPtr remotePtr (spF + 0x2c8#64) pa sa) hspF_al
    (by dsimp only [rCall1]; exact decSub_ret_eq pl decWin2128Atom 0x2128 0x074 0x219c)
    (by dsimp only [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet1 hcs1 => ?_
  rw [show rCall1.sp = spF from rfl]; dsimp only [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin2128Atom 0x2128 0x074 hpl hctx decWin2128Atom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2; have h1_sp := hcs1.sp_eq; have h1_22 := hcs1.x22_eq; have h1_27 := hcs1.x27_eq; have h1_28 := hcs1.x28_eq
  have hr1 : rRet1 = { rRet1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id } := by
    cases rRet1; dsimp only [rCall1] at h1_sp hvt1 ⊢; rw [h1_sp, hvt1]
  rw [hr1]; sym_steps 5; sym_step; sym_bind_regs rPoll1
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rPoll1) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x21b4#64)
    (hs.poll_save_identity_ok (spF + 0x610#64) rRet1.x0 idPtr remotePtr (spF + 0x2c8#64) dqR .full dqFs
      entries chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPoll1]; exact decSub_ret_eq pl decWin2128Atom 0x2128 0x08c 0x21b4)
    (by dsimp only [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rPoll1.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hid_80, hrName_le, hch_peers, hdvr_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet2 hcs2 => ?_
  rw [show rPoll1.sp = spF from rfl]; dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩; rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, htail39⟩
  let bRep : BitVec 8 := if (match peerOpt with | some known => known != remoteIk | none => false) then 1#8 else 0#8
  have h618_rep : (ptsToU8 ((spF + 0x610#64) + 8#64) .full bRep ∗ ptsTo ((spF + 0x610#64) + 9#64) .full tail39) =
      (ptsToU32 (spF + 0x618#64) .full (word32OfBytesLE (bRep :: tail39) 0) ∗
        ptsToU128 (spF + 0x61c#64) .full (word128OfBytesLE ((bRep :: tail39).drop 4) 0) ∗
        ptsToU128 (spF + 0x62c#64) .full (word128OfBytesLE ((bRep :: tail39).drop 20) 0) ∗
        ptsToU32 (spF + 0x63c#64) .full (word32OfBytesLE ((bRep :: tail39).drop 36) 0)) := by
    have ha := (ptsTo_append (addr := spF + 0x618#64) (dq := .full) (bs1 := [bRep]) (bs2 := tail39) (by simp [htail39])).symm
    dsimp only [ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd, List.singleton_append, List.length_singleton] at ha ⊢
    rw [ha, ptsTo_40_eq_u32_words36 (spF + 0x618#64) (by simp [htail39])]
    dsimp only [Words36At]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  change _ ∧ _ at *
  refine reaches_apply_sub (Entails.of_eq h618_rep) (by dsimp only [bRep]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin2128Atom 0x2128 0x08c hpl hctx decWin2128Atom_ok rfl fun hsub3 _ => ?_
  have _ := hsub3; have h2_sp := hcs2.sp_eq; have h2_22 := hcs2.x22_eq; have h2_27 := hcs2.x27_eq; have h2_28 := hcs2.x28_eq
  dsimp only [rPoll1, rCall1] at h1_22 h1_27 h1_28 h2_sp h2_22 h2_27 h2_28
  have hr2 : rRet2 = { rRet2 with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rRet2; dsimp only at h2_sp h2_22 h2_27 h2_28 ⊢; rw [h2_sp, h2_22, h1_22, h2_27, h1_27, h2_28, h1_28]
  rw [hr2]; sym_steps 2; sym_branch _hne3; exit_dec_sub pl ctx 0x236c#64
  refine reaches_with_decSub decWin2288Atom 0x2288 0x0e4 hpl hctx decWin2288Atom_ok rfl fun hsub4 _ => ?_
  have _ := hsub4; sym_steps 11; exit_dec_sub pl ctx 0x2398#64; sym_bind_regs rPreD1
  have hs_chain1 := simdV10To15Eq_upd (simdV10To15Eq_upd
    (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1)) hcs2))
  refine opt_drop_at_2398 rPreD1 rem hpl hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rPreD1.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rPreD1.sp = spF from rfl]
  refine reaches_forget_boxed32Ptr3 rRet1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8 (by sep_frame; exact Entails.rfl) fun hfut1_ne => ?_
  have _ := hfut1_ne
  refine reaches_with_decSub decWin2288Atom 0x2288 0x11c hpl hctx decWin2288Atom_ok rfl fun hsub5 hven5 => ?_
  have _ := hsub5; have _ := hven5 decWin2288Atom.id 0x12c; have _ : m.freeStackNeed ≤ rem := by omega
  have hrD1 : rD1 = { rD1 with
      sp := spF, x19 := rRet1.x0, x20 := pl.atomAddr saveIdentityFutVtAtom.id,
      x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    have p0 := hcsD1.sp_eq; have p19 := hcsD1.x19_eq; have p20 := hcsD1.x20_eq
    have p22 := hcsD1.x22_eq; have p25 := hcsD1.x25_eq; have p27 := hcsD1.x27_eq; have p28 := hcsD1.x28_eq
    cases rD1; dsimp only [rPreD1] at p0 p19 p20 p22 p25 p27 p28 ⊢; rw [p0, p19, p20, p22, p25, p27, p28]
  rw [hrD1]; sym_steps 1; sym_branch _hsz32; sym_steps 2
  sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m rRet1.x0 32 pa1 sa1 hpl hs.runtimeCtx hm))
  have hs_afterD1 := simdV10To15Eq_step (simdV10To15Eq_step hs_chain1 hcsD1) ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch _hneg2_ok
  rw [← ptsToU64_pair_eq (spF + 0x128#64)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x118#64) sessPtr (pl.atomAddr sessionStoreVtAtom.id))]
  dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x540#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 4) 0)) rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x550#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 20) 0)) rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x560#64) 4 (bs := leBytes32 (word32OfBytesLE ((bRep :: tail39).drop 36) 0)) rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x610#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE (bRep :: tail39) 0)) rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (spF + 0x61c#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 4) 0)) rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (spF + 0x62c#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 20) 0)) rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (spF + 0x63c#64) 4 (bs := leBytes32 (word32OfBytesLE ((bRep :: tail39).drop 36) 0)) rfl (by sep_frame; exact Entails.rfl) ?_))))))))))
  merge_seg (spF + 0x610#64) [8, 4, 16, 16, 4]
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract (vt_slot_store_session_rd hctx) ?_; sym_open_inv as ⟨_⟩
  sym_steps 4; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x23d4#64)
    (hs.store_session_ok sessPtr remotePtr (spF + 0x140#64) pa1 sa1) hspF_al
    (by dsimp only [rCall2]; exact decSub_ret_eq pl decWin2288Atom 0x2288 0x14c 0x23d4)
    (by dsimp only [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall2.sp = spF from rfl, show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega,
            pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet3 hcs3 => ?_
  rw [show rCall2.sp = spF from rfl, show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega]
  dsimp only [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt2⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin2288Atom 0x2288 0x14c hpl hctx decWin2288Atom_ok rfl fun hsub6 _ => ?_
  have _ := hsub6; have h3_sp := hcs3.sp_eq; have h3_22 := hcs3.x22_eq; have h3_27 := hcs3.x27_eq; have h3_28 := hcs3.x28_eq
  have hr3 : rRet3 = { rRet3 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id } := by
    cases rRet3; dsimp only [rCall2] at h3_sp hvt2 ⊢; rw [h3_sp, hvt2]
  rw [hr3]; sym_steps 5; sym_step; sym_bind_regs rPoll2
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  have hrec_in : (RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
      SessionStructureOwn m.Block (spF + 0x158#64) .full sd'') ⊢
      SessionRecordRawOwn m.Block (spF + 0x140#64) .full [] (some sd'') := by
    dsimp only [SessionRecordRawOwn]; delta OptSessionStructureOwn
    rw [pure_eq_emp (by dsimp only [spF]; bv_omega : (spF + 0x140#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj,
        show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hrec_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPoll2) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x23ec#64)
    (hs.poll_store_session_ok (spF + 0x610#64) rRet3.x0 sessPtr remotePtr (spF + 0x140#64) dqR .full
      chSess rName rDev [] (some sd'') (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPoll2]; exact decSub_ret_eq pl decWin2288Atom 0x2288 0x164 0x23ec)
    (by dsimp only [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rPoll2.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hrName_le, hch_sess, hser_bnd, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet4 hcs4 => ?_
  rw [show rPoll2.sp = spF from rfl, ← ptsToU64_pair_eq (spF + 0x118#64)]
  refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
    (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  dsimp only [storeSessionPollSpec, SessionRecordRawOwn]
  rw [show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, _⟩
  rw [show OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') = SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' by delta OptSessionStructureOwn; rfl]
  merge_seg (spF + 0x2c8#64) [32, 8]
  merge_seg (spF + 0x320#64) [0x220, 16, 16, 4, 12]
  have h4_sp := hcs4.sp_eq; have h4_22 := hcs4.x22_eq; have h4_27 := hcs4.x27_eq; have h4_28 := hcs4.x28_eq
  dsimp only [rPoll2, rCall2] at h3_22 h3_27 h3_28 h4_sp h4_22 h4_27 h4_28
  have hr4 : rRet4 = { rRet4 with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rRet4; dsimp only at h4_sp h4_22 h4_27 h4_28 ⊢; rw [h4_sp, h4_22, h3_22, h4_27, h3_27, h4_28, h3_28]
  have hs_chain2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hs_afterD1) hcs3)) hcs4
  cases hsess : sops.sessEnc [] (some sd'') with
  | some serBs =>
    dsimp only; rw [pollReadyUnit_true]; sym_open_inv as ⟨tail40, _, htail40⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x164 hpl hctx decWin2288Atom_ok rfl fun hsub7 _ => ?_
    have _ := hsub7; rw [hr4]; sym_steps 2; sym_branch _hne3; exit_dec_sub pl ctx 0x2414#64; sym_bind_regs r2414
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (drop_poll32_at_2414 m hs hpl hctx hm hspF_al (by omega) htail40 rfl rfl (simdV10To15Eq_upd hs_chain2)
        fun r2460 q_sp _ q_22 q_25 q_27 q_28 hsF => ?_)
    refine reaches_with_decSub decWin2288Atom 0x2288 0x1d8 hpl hctx decWin2288Atom_ok rfl fun hsub8 _ => ?_
    have _ := hsub8
    have hrF : r2460 = { r2460 with sp := spF, x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases r2460; dsimp only [r2414] at q_sp q_22 q_25 q_27 q_28 ⊢; rw [q_sp, q_22, q_25, q_27, q_28]
    rw [hrF]; sym_steps 1; sym_branch _hok; exit_dec_sub pl ctx 0x2468#64; sym_bind_regs rOk
    refine reaches_forget_words36 (spF + 0x570#64) (bs := tail40.drop 4) (by simp [htail40]) (by sep_frame; exact Entails.rfl) ?_
    merge_seg (spF + 0x2c8#64) [40, 16]
    merge_seg (spF + 0x320#64) [0x250, 36, 0x7c, 48, 0x860]
    exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (dec_store_ok_from_2468 m (rb := rOk) (pa := pa2) (sa := sa2)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (sd'' := sd'') (pt := pt)
        (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          openatCap ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 rfl rfl rfl rfl (simdV10To15Eq_upd hsF)
        (by refine Entails.trans (by sep_perm) (hwandOk pa2 sa2 serBs hsess (by omega) (by omega))))
  | none =>
    dsimp only; rw [pollReadyUnit_false]
    sep_rw [relocHead_speAny m.Block (spF + 0x610#64) sretPtr hsret_48]
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x164 hpl hctx decWin2288Atom_ok rfl fun hsub7 _ => ?_
    have _ := hsub7; rw [hr4]; sym_steps 2; sym_branch hne3
    · exit_dec_sub pl ctx 0x2414#64; sym_bind_regs r2414
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (drop_poll32_at_2414 m hs hpl hctx hm hspF_al (by omega) hl40 rfl rfl (simdV10To15Eq_upd hs_chain2)
          fun r2460 q_sp q_21 _ q_25 q_27 q_28 hsF => ?_)
      split_seg (spF + 0x594#64) [12, 16, 16, 4, 0x4c]; dsimp only [Words36At]
      refine reaches_with_decSub decWin2288Atom 0x2288 0x1d8 hpl hctx decWin2288Atom_ok rfl fun hsub8 _ => ?_
      have _ := hsub8
      have hrF : r2460 = { r2460 with sp := spF, x21 := (word32OfBytesLE bs40 0).zeroExtend 64, x25 := wSpe, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
        cases r2460; dsimp only [r2414] at q_sp q_21 q_25 q_27 q_28 ⊢; rw [q_sp, q_21, q_25, q_27, q_28]
      rw [hrF]; sym_steps 1; sym_branch hne2
      · sym_steps 6; exit_dec_sub pl ctx 0x21d8#64
        refine reaches_with_decSub decWin2128Atom 0x2128 0x0b0 hpl hctx decWin2128Atom_ok rfl fun hsub9 _ => ?_
        have _ := hsub9; sym_steps 4; exit_dec_sub pl ctx 0x22cc#64; sym_bind_regs rErr
        refine reaches_forget_words36 (spF + 0x570#64) (bs := bs40.drop 4) (by simp [hl40])
          (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        merge_seg (spF + 0x2c8#64) [40, 16]
        merge_seg (spF + 0x320#64) [0x250, 36, 12]
        merge_seg (spF + 0x5c4#64) [0x4c, 48, 0x860]
        have hbfi : evalBfiW32 rErr.x21 rErr.x20 = word32OfBytesLE bs40 0 := by
          refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bs40 0) rfl ?_
          dsimp only [rErr]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
          exact dec_ubfm_lsr8_word32 (word32OfBytesLE bs40 0)
        rw [show SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' = OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') by delta OptSessionStructureOwn; rfl]
        exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (dec_drop_pt_and_record_err_at_22cc (rb := rErr) (pa := pa2) (sa := sa2)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (pt := pt) (curr := some sd'') (bs40 := bs40)
            (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
              CliAddressRef m.Block remotePtr dqR rName rDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              openatCap ∗ fsEntries dqFs entries ∗ Frame)
            hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 rfl rfl rfl hwSpe.2 hbfi
            (simdV10To15Eq_upd hsF)
            (by rw [show rErr.x25 = wSpe from rfl]
                have hwE := hwandErr pa2 sa2 (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) chSess hsess (by omega) (by omega)
                dsimp only [PollReadyVecResultOwn] at hwE
                let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗
                  DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                    (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
                  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                  openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame
                refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                  ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
                    ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ rest) ?_
                exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _)) (Entails.trans (by dsimp only [rest]; sep_perm) hwE)))
      · exfalso; apply hwSpe.1; have heq : wSpe + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne2; dsimp only [resultOkNeg2Word]; bv_omega
    · exfalso; apply hwSpe.2; have heq : wSpe + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hne3; bv_omega

/-! ## 4. Full Store & Trust Pipeline (`dec_store_tail_from_07bc`: `+0x07bc -> +0x250c`) -/

private theorem drop_trust32_at_2128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr idPtr remotePtr w25 : BitVec 64} {rem pa sa : Nat}
    {b0 b1 b2 b3 : BitVec 8} {rest36 : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) (hl36 : rest36.length = 36)
    (hsp : rb.sp = spF) (hx25 : rb.x25 = w25) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x19 = rb.x19 → rOut.x21 = b0.zeroExtend 64 →
      rOut.x22 = rb.x22 → rOut.x23 = b3.zeroExtend 64 →
      rOut.x24 = (word16OfBytesLE [b1, b2] 0).zeroExtend 64 →
      rOut.x25 = w25 → rOut.x27 = rb.x27 → rOut.x28 = rb.x28 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x217c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          Words36At (spF + 0x510#64) rest36 ∗ ptsToUninit (spF + 0x610#64) 48 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2128#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
        ptsToUninit (spF + 0x510#64) 36 ∗ ptsToU64 (spF + 0x610#64) .full w25 ∗
        ptsTo (spF + 0x618#64) .full (b0 :: b1 :: b2 :: b3 :: rest36) ∗
        BoxedFuture32TrustOwn m.Block futPtr idPtr remotePtr (spF + 0x2c8#64) 1#8 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hrem
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  split_seg (spF + 0x510#64) [16, 16, 4]
  have h618_sp : ptsTo (spF + 0x618#64) .full (b0 :: b1 :: b2 :: b3 :: rest36) =
      (ptsTo (spF + 0x618#64) .full [b0] ∗ ptsTo (spF + 0x619#64) .full [b1, b2] ∗
        ptsTo (spF + 0x61b#64) .full [b3] ∗ Words36At (spF + 0x61c#64) rest36) := by
    change ptsTo (spF + 0x618#64) .full ([b0] ++ ([b1, b2] ++ ([b3] ++ rest36))) = _
    rw [ptsTo_append (dq := .full) (by simp [hl36]), ptsTo_append (dq := .full) (by simp [hl36]), ptsTo_append (dq := .full) (by simp [hl36])]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsTo_eq_words36 (spF + 1564#64) hl36]
  rw [h618_sp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin2128Atom 0x2128 0x000 hpl hctx decWin2128Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x25 := w25 } := by cases rb; dsimp only at hsp hx25 ⊢; rw [hsp, hx25]
  rw [hr]; sym_steps 13; exit_dec_sub pl ctx 0x215c#64; sym_bind_regs rPreD
  refine opt_drop_at_215c rPreD rem hpl hctx hs.fut_drop_noop_ok hsp_al rfl
    (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
  rw [show rPreD.sp = spF from rfl]
  refine reaches_forget_boxed32Trust futPtr idPtr remotePtr (spF + 0x2c8#64) 1#8 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  refine reaches_with_decSub decWin2128Atom 0x2128 0x040 hpl hctx decWin2128Atom_ok rfl fun hsub2 hven2 => ?_
  have _ := hsub2; have _ := hven2 decWin2128Atom.id 0x50
  have hrD : rD = { rD with
      sp := spF, x19 := rb.x19, x20 := futPtr, x21 := b0.zeroExtend 64, x22 := rb.x22,
      x23 := b3.zeroExtend 64, x24 := (word16OfBytesLE [b1, b2] 0).zeroExtend 64,
      x25 := w25, x26 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x27 := rb.x27, x28 := rb.x28 } := by
    have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq; have p21 := hcsD.x21_eq
    have p22 := hcsD.x22_eq; have p23 := hcsD.x23_eq; have p24 := hcsD.x24_eq; have p25 := hcsD.x25_eq
    have p26 := hcsD.x26_eq; have p27 := hcsD.x27_eq; have p28 := hcsD.x28_eq
    cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 ⊢
    rw [p0, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28]
  rw [hrD]; sym_steps 1; sym_branch _hsz32; sym_steps 2
  sym_call (liftDecSymOk decWin2128Atom 0x2128 (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
  have hs2 := simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsD) ‹CalleeSavedPreserved _ _›
  exit_dec_sub pl ctx 0x217c#64; sym_bind_regs rOut
  refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x610#64) w25 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x618#64) 1 (bs := [b0]) rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x619#64) 2 (bs := [b1, b2]) rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x61b#64) 1 (bs := [b3]) rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x61c#64) (bs := rest36) hl36
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))))))
  merge_seg (spF + 0x2f0#64) [8, 8]
  merge_seg (spF + 0x610#64) [8, 1, 2, 1, 36]
  exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))

set_option maxHeartbeats 400000 in
theorem dec_store_tail_from_07bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (160 + m.freeStackNeed) (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack)) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hset : pops.allowSetSessionState)
    (hpa : 3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa)
    (hsa : 3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa)
    (hpa_orig : paOrig ≤ pa - (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa - (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : match evalPeerIdentity entries chIdPeers rName with
      | none =>
        ∀ (pa' sa' : Nat), paOrig ≤ pa' → saOrig ≤ sa' →
          PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
      | some peerOpt =>
        let trusted := match peerOpt with | none => true | some known => known == remoteIk
        if !trusted then
          ∀ (pa' sa' : Nat), paOrig ≤ pa' → saOrig ≤ sa' →
            PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
        else
          match sops.sessEnc [] (some sd'') with
          | none =>
            ∀ (pa' sa' : Nat) (c2 c3 : DirChanges), paOrig ≤ pa' → saOrig ≤ sa' →
              PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
                openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
          | some serBs =>
            ∀ (pa' sa' : Nat), paOrig ≤ pa' → saOrig ≤ sa' →
              PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                  (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd) ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd'' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_48 : (spF + 0x610#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have hpcNm := mallocPhysCost_le_linear rName.length; have hscNm := mallocSlotsCost_le_const rName.length
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_set_state_and_remote_ik_from_07bc m hproto hpl hctx hs.runtimeCtx hm hspF_al
      (by dsimp only [spF]; bv_omega) (by omega) hrik_ne hrik_dec hrik_63 hset hsp hx27 hx28 hsimd
      fun r0 s_sp s_0 s_8 s_19 s_22 s_27 s_28 hs0 => ?_)
  split_seg (spF + 0x2e8#64) [8, 8, 8]
  split_seg (spF + 0x320#64) [0x1f0, 36, 0xdc, 48, 0x860]
  rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  refine reaches_pers_extract (vt_slot_is_trusted_id hctx) ?_; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x074 hpl hctx decWin1fa8Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr0 : r0 = { r0 with
      sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id,
      x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r0; dsimp only at s_sp s_0 s_8 s_19 s_22 s_27 s_28 ⊢; rw [s_sp, s_0, s_8, s_19, s_22, s_27, s_28]
  rw [hr0]; sym_steps 4; sym_step; sym_bind_regs rCallT
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCallT) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x2030#64)
    (hs.is_trusted_id_ok idPtr remotePtr (spF + 0x2c8#64) 1#8 pa sa) hspF_al
    (by dsimp only [rCallT]; exact decSub_ret_eq pl decWin1fa8Atom 0x1fa8 0x088 0x2030)
    (by dsimp only [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [show rCallT.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRetT1 hcsT1 => ?_
  rw [show rCallT.sp = spF from rfl]; dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvtT⟩
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x088 hpl hctx decWin1fa8Atom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2; have t1_sp := hcsT1.sp_eq; have t1_19 := hcsT1.x19_eq; have t1_22 := hcsT1.x22_eq
  have t1_27 := hcsT1.x27_eq; have t1_28 := hcsT1.x28_eq
  have hrT1 : rRetT1 = { rRetT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id } := by
    cases rRetT1; dsimp only [rCallT] at t1_sp hvtT ⊢; rw [t1_sp, hvtT]
  rw [hrT1]; sym_steps 5; sym_step; sym_bind_regs rPollT
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rPollT) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x2048#64)
    (hs.poll_is_trusted_id_ok (spF + 0x610#64) rRetT1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8
      .full dqR .full dqFs entries chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPollT]; exact decSub_ret_eq pl decWin1fa8Atom 0x1fa8 0x0a0 0x2048)
    (by dsimp only [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [show rPollT.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hid_80, hrName_le, hdvr_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetT2 hcsT2 => ?_
  rw [show rPollT.sp = spF from rfl]
  refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
    (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have t2_sp := hcsT2.sp_eq; have t2_19 := hcsT2.x19_eq; have t2_22 := hcsT2.x22_eq
  have t2_27 := hcsT2.x27_eq; have t2_28 := hcsT2.x28_eq
  dsimp only [rPollT, rCallT] at t1_19 t1_22 t1_27 t1_28 t2_sp t2_19 t2_22 t2_27 t2_28
  have hrT2 : rRetT2 = { rRetT2 with sp := spF, x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rRetT2; dsimp only at t2_sp t2_19 t2_22 t2_27 t2_28 ⊢
    rw [t2_sp, t2_19, t1_19, t2_22, t1_22, t2_27, t1_27, t2_28, t1_28]
  have hs_t2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hs0) hcsT1)) hcsT2
  cases hpeer : evalPeerIdentity entries chIdPeers rName with
  | none =>
    rw [hpeer] at hwand; dsimp only at hwand; dsimp only [Option.map, PollReadyBoolResultOwn]
    sep_rw [relocHead_speAny m.Block (spF + 0x610#64) sretPtr hsret_48]
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    rcases bs40 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest36⟩⟩⟩⟩
    · simp at hl40
    · simp at hl40
    · simp at hl40
    · simp at hl40
    · have hl36 : rest36.length = 36 := by simp at hl40; omega
      refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x0a0 hpl hctx decWin1fa8Atom_ok rfl fun hsub3 _ => ?_
      have _ := hsub3; rw [hrT2]; sym_steps 2; sym_branch hne3
      · exit_dec_sub pl ctx 0x2128#64; sym_bind_regs r2128
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (drop_trust32_at_2128 m hs hpl hctx hm hspF_al (by omega) hl36 rfl rfl (simdV10To15Eq_upd hs_t2)
            fun r217c q_sp _ q_21 _ q_23 q_24 q_25 q_27 q_28 hsD => ?_)
        split_seg (spF + 0x534#64) [0x6c, 16, 16, 4, 0x4c]
        dsimp only [Words36At, IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
        refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl) ?_
        refine reaches_with_decSub decWin2128Atom 0x2128 0x054 hpl hctx decWin2128Atom_ok rfl fun hsub4 _ => ?_
        have _ := hsub4
        have hrD : r217c = { r217c with
            sp := spF, x21 := b0.zeroExtend 64, x23 := b3.zeroExtend 64,
            x24 := (word16OfBytesLE [b1, b2] 0).zeroExtend 64, x25 := wSpe, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
          cases r217c; dsimp only [r2128] at q_sp q_21 q_23 q_24 q_25 q_27 q_28 ⊢; rw [q_sp, q_21, q_23, q_24, q_25, q_27, q_28]
        rw [hrD]; sym_steps 1; sym_branch hne2
        · sym_steps 8; exit_dec_sub pl ctx 0x22cc#64; sym_bind_regs rErr
          refine reaches_forget_words36 (spF + 0x510#64) (bs := rest36) hl36
            (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          merge_seg (spF + 0x2c8#64) [32, 8, 16]
          merge_seg (spF + 0x320#64) [0x1f0, 36, 0x6c]
          merge_seg (spF + 0x5c4#64) [0x4c, 48, 0x860]
          have hbfi : evalBfiW32 rErr.x21 rErr.x20 = word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest36) 0 := by
            let h16 := word16OfBytesLE [b1, b2] 0
            have hle16 : leBytes16 h16 = [b1, b2] := by
              simpa using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b1, b2]) (off := 0) (by simp)
            have hb1 : h16.truncate 8 = b1 := by
              have hh : (leBytes16 h16).head? = some b1 := by rw [hle16]; rfl
              unfold leBytes16 at hh; simp only [List.head?_cons, Option.some.injEq] at hh
              exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hh)
            have hb2 : (h16 >>> 8).truncate 8 = b2 := by
              have hh : (leBytes16 h16).tail.head? = some b2 := by rw [hle16]; rfl
              unfold leBytes16 at hh; simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hh
              exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hh)
            have hx20 : rErr.x20.truncate 32 = (((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16)).truncate 32) := by
              dsimp only [rErr, h16]; apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, decide_true, Bool.true_and]
              by_cases h16i : i < 16
              · simp [h16i, show i - 16 < 32 by omega]
              · simp [h16i, show i - 16 < 32 by omega, show i - 16 < 64 by omega]
            have hw4 : word32OfBytesLE [b0, b1, b2, b3] 0 = word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest36) 0 := by
              have hle : leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0) = leBytes32 (word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest36) 0) := by
                rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hl36])]; rfl
              simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
            rw [show evalBfiW32 rErr.x21 rErr.x20 = evalBfiW32 (b0.zeroExtend 64) ((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16)) by unfold evalBfiW32; rw [hx20],
                evalBitfield_bfi8_bytes b0 h16 b3, hb1, hb2, hw4]
          rw [show SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' = OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') by delta OptSessionStructureOwn; rfl]
          exact Reaches.mono_pre
            (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]
                simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_succ_cons, List.drop_zero]; sep_perm)
            (dec_drop_pt_and_record_err_at_22cc (rb := rErr) (pa := paT) (sa := saT)
              (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
              (pt := pt) (curr := some sd'') (bs40 := b0 :: b1 :: b2 :: b3 :: rest36)
              (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full (b0 :: b1 :: b2 :: b3 :: rest36)) -∗
                  SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
                CliAddressRef m.Block remotePtr dqR rName rDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                openatCap ∗ fsEntries dqFs entries ∗ Frame)
              hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 rfl rfl rfl hwSpe.2 hbfi
              (simdV10To15Eq_upd hsD)
              (by rw [show rErr.x25 = wSpe from rfl]; have hwE := hwand paT saT (by omega) (by omega)
                  dsimp only [PollReadyVecResultOwn] at hwE
                  let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗
                    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                    openatCap ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame
                  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                    ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full (b0 :: b1 :: b2 :: b3 :: rest36)) ∗
                      ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full (b0 :: b1 :: b2 :: b3 :: rest36)) -∗
                        SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ rest) ?_
                  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _)) (Entails.trans (by dsimp only [rest]; sep_perm) hwE)))
        · exfalso; apply hwSpe.1; have heq : wSpe + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne2; dsimp only [resultOkNeg2Word]; bv_omega
      · exfalso; apply hwSpe.2; have heq : wSpe + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hne3; bv_omega
  | some peerOpt =>
    dsimp only [Option.map]; rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, htail39⟩
    rcases tail39 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest36⟩⟩⟩
    · simp at htail39
    · simp at htail39
    · simp at htail39
    · have hl36 : rest36.length = 36 := by simp at htail39; omega
      let trusted := match peerOpt with | none => true | some known => known == remoteIk
      rw [hpeer] at hwand; change (if (!trusted) = true then _ else _) at hwand
      let b0 : BitVec 8 := if trusted then 1#8 else 0#8
      have h618_pack : (ptsToU8 ((spF + 0x610#64) + 8#64) .full b0 ∗
          ptsTo ((spF + 0x610#64) + 9#64) .full (b1 :: b2 :: b3 :: rest36)) =
          ptsTo (spF + 0x618#64) .full (b0 :: b1 :: b2 :: b3 :: rest36) := by
        dsimp only [ptsToU8]
        simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsTo_append (addr := spF + 0x618#64) (dq := .full) (bs1 := [b0]) (bs2 := b1 :: b2 :: b3 :: rest36) (by simp [hl36])).symm
      change _ ∧ _ at *
      refine reaches_apply_sub (Entails.of_eq h618_pack) (by dsimp only [b0, trusted]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x0a0 hpl hctx decWin1fa8Atom_ok rfl fun hsub3 _ => ?_
      have _ := hsub3; rw [hrT2]; sym_steps 2; sym_branch _hne3; exit_dec_sub pl ctx 0x2128#64; sym_bind_regs r2128
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (drop_trust32_at_2128 m hs hpl hctx hm hspF_al (by omega) hl36 rfl rfl (simdV10To15Eq_upd hs_t2)
          fun r217c q_sp q_19 q_21 q_22 _ _ q_25 q_27 q_28 hsD => ?_)
      refine reaches_forget_words36 (spF + 0x510#64) (bs := rest36) hl36 (by sep_frame; exact Entails.rfl) ?_
      merge_seg (spF + 0x320#64) [0x1f0, 36, 0xdc, 48, 0x860]
      cases htr : trusted with
      | false =>
        have hb0 : b0 = 0#8 := by dsimp only [b0]; rw [htr]; rfl
        have hnot_tr : (!trusted) = true := by rw [htr]; rfl
        rw [hnot_tr] at hwand; simp only [↓reduceIte] at hwand
        (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
        refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
        dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
        refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl) ?_
        merge_seg (spF + 0x2c8#64) [32, 8, 16]
        refine reaches_with_decSub decWin2128Atom 0x2128 0x054 hpl hctx decWin2128Atom_ok rfl fun hsub4 _ => ?_
        have _ := hsub4
        have hrD : r217c = { r217c with sp := spF, x21 := 0#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
          rw [hb0] at q_21; cases r217c; dsimp only [r2128] at q_sp q_21 q_25 q_27 q_28 ⊢; rw [q_sp, q_21, q_25, q_27, q_28]; rfl
        rw [hrD, ← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin2128Atom.id) (startOff := 0x2128) (sym := maxLogLevelFilterSym)]
        dsimp only [maxLogLevelFilterSym]; sym_steps 1; sym_branch _hneg2; sym_branch _htbz0; sym_steps 3; sym_branch _hlog_ls
        exit_dec_sub pl ctx 0x2288#64; sym_bind_regs rUntr
        (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
        rw [show SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' = OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') by delta OptSessionStructureOwn; rfl]
        exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (dec_untrusted_err_at_2288 (rb := rUntr) (pa := paT) (sa := saT)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (dqR := dqR) (rName := rName) (rDev := rDev) (pt := pt) (curr := some sd'')
            (Frame := DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              openatCap ∗ fsEntries dqFs entries ∗ Frame)
            hpl hctx hs.runtime hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48
            hrem_ne hrem_al hrName_le (by omega) (by omega) rfl rfl rfl (simdV10To15Eq_upd hsD)
            fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (hwand pa' sa' (by omega) (by omega)))
      | true =>
        have hb0 : b0 = 1#8 := by dsimp only [b0]; rw [htr]; rfl
        have hnot_tr : (!trusted) = false := by rw [htr]; rfl
        rw [hnot_tr] at hwand; simp only [Bool.false_eq_true, ↓reduceIte] at hwand
        merge_seg (spF + 0x2e8#64) [8, 16]
        refine reaches_with_decSub decWin2128Atom 0x2128 0x054 hpl hctx decWin2128Atom_ok rfl fun hsub4 _ => ?_
        have _ := hsub4
        have hrD : r217c = { r217c with
            sp := spF, x19 := spF + 0x2c8#64, x21 := 1#64, x22 := spF + 0x2b4#64,
            x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
          rw [hb0] at q_21; cases r217c; dsimp only [r2128] at q_sp q_19 q_21 q_22 q_25 q_27 q_28 ⊢
          rw [q_sp, q_19, q_21, q_22, q_25, q_27, q_28]; rfl
        rw [hrD]; sym_steps 1; sym_branch _hneg2; sym_branch _htbz1
        exit_dec_sub pl ctx 0x2188#64; sym_bind_regs rSave
        exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (dec_save_and_store_from_2188 m hs (rb := rSave) (pa := paT) (sa := saT) (paOrig := paOrig) (saOrig := saOrig)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (dqR := dqR) (dqFs := dqFs) (rDev := rDev) (chIdOwn := chIdOwn)
            (peerOpt := peerOpt) (sd'' := sd'') (pt := pt) (remoteIk := remoteIk) (Frame := Frame)
            hpl hctx hm hsp0 hf_le (by omega) hsret_al hsret_48 hid_80 hrName_le hdvr_id hch_peers hch_sess hser_bnd hpeer
            (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsD)
            (fun pa' sa' serBs hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' hpa' hsa')
            (fun pa' sa' c2 c3 hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' c2 c3 hpa' hsa'))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3
