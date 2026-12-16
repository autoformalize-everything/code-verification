/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit3
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunSend
import LibsignalBinary.Proofs.Cli.MainRunRecv
import GeneratedLean.CliAtoms

/-!
# Top-Level `libsignal_cli::run` Proof (`Cli.MainRun`)

Assembles the entry prologue (`+0x0000..+0x01f8`), `s.identity.address()?`
(`Dir::get` + `core::str::from_utf8` + `libsignal_cli::address`), and the live/error
`Call::{Init,Send,Recv}` dispatch (`MainRun1`, `MainRunSend`, `MainRunRecv`) into
`cli_run_ok` and `cli_run_sym_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add fdCredit fsEntries emp_sepConj sepConj_assoc
  sepConj_mono_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (
  Utf8ErrorInfo utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS dirGetOpt dirGetSpec_frameX16 dirGetSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn StoresState StoresOwn
  CliCallVal CliCallOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx CliHrmModelOps CliHrmContracts cliRunSpec cliRunAtom
  ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes resolveOwnAddress? cliRunDom cliRunEval cliRunDomWith cliRunEvalWith
  cliRunDom_to_with cliRunEvalWith_eq cliRunEvalWith_of_me_none
  CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS
  cliRunInitPhys cliRunInitSlots cliRunSendPhys cliRunRecvPhys cliRunMsgSlots
  cliRunPhys cliRunSlots cliRunStack optAllocSlotsCost_le_32 optAllocPhysCost_le_bound
  cliAddressAllocLen cliAddressSpec_frameX16 cliAddressSpec_frameX30
  CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  pers_pair reaches_drop_ro readSlice_leBytes64_pair reaches_prep_overlap14 extract_malformed_words
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_refl runSimdSaved_step RunSavedRegs AbiRetPost RunSpecPost
  RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  sp_off_props hrm_to_cli_run extract_ro_pts_bnd hrm_ro_54 hrm_ro_67
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair le128_w128_le128)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (INIT_READ5_PHYS INIT_READ5_SLOTS)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (INIT_TAIL_PHYS INIT_TAIL_SLOTS reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliRunSub0000Atom cliRunSub0000Atom_ok cliRunSub04b0Atom cliRunSub04b0Atom_ok
  cliRunSub064cAtom cliRunSub064cAtom_ok cliAddressAllocLen_le_40 cap_msb_false
  cliRunEval_of_me_none reaches_pack_spe14 run_finish_2c84
  repack_call_init repack_call_send repack_call_recv
  run_early_err_0104 run_dispatch_01f8_none run_init_some_0654_at
)
open LibsignalBinary.Proofs.Cli.MainRunSend (run_send_some_04b8_at run_send_some_04b8_of_enc_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv (run_recv_some_07a4_at)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_54Atom lanon_003f00a79e91920624d59726495b7b90_67Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  readSlice_leBytes64_pair le128_w128_le128

private theorem reaches_exit_cliRunSub_any {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {pc : BitVec 64} (targetOff : BitVec 64)
    (hpc : pc = pl.atomAddr cliRunAtom.id + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit pc P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries = LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp) (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed = LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0 <;> simp [hc, dirEntrySliceOwn_to_drop]

/-- `cliRunDom` together with the `2 MiB` wire/stdin input cap (`body.length ≤ 2097152`). -/
@[expose] def cliRunBoundedDom (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧ cliRunDom hops entries call st input tape

/-- `cliRunDomWith ops hops` together with the `2 MiB` wire/stdin input cap. -/
@[expose] def cliRunBoundedDomWith (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧ cliRunDomWith ops hops entries call st input tape

private theorem init_fixed_phys_le : INIT_READ5_PHYS + (mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568) + DIR_GET_PHYS + 1200040 ≤ CLI_RUN_FIXED_PHYS := by decide
private theorem init_fixed_slots_le : INIT_READ5_SLOTS + (mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568) + DIR_GET_SLOTS + 32 ≤ CLI_RUN_FIXED_SLOTS := by decide
private theorem msg_fixed_phys_le : 1200040 + 1200000 ≤ 6 * 1200000 := by decide
private theorem msg_fixed_slots_le : 32 + 32 ≤ 6 * 32 := by decide

attribute [local irreducible] DIR_GET_PHYS DIR_GET_SLOTS CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS CliHwStorageInv

private theorem dg_phys_le_cliRun (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n : Nat) :
    DIR_GET_PHYS ≤ cliRunPhys ops hops n :=
  Nat.le_trans (by dsimp only [cliRunSendPhys]; omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

private theorem dg_slots_le_cliRun (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n : Nat) :
    DIR_GET_SLOTS ≤ cliRunSlots ops hops n :=
  Nat.le_trans (by dsimp only [cliRunMsgSlots]; omega) (Nat.le_max_right _ _)

private theorem cliRun_sub_dg_phys (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n p : Nat) : p - cliRunPhys ops hops n ≤ p - DIR_GET_PHYS :=
  Nat.sub_le_sub_left (dg_phys_le_cliRun ops hops n) p

private theorem cliRun_sub_dg_slots (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n s : Nat) : s - cliRunSlots ops hops n ≤ s - DIR_GET_SLOTS :=
  Nat.sub_le_sub_left (dg_slots_le_cliRun ops hops n) s

private theorem send_phys_in (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n p cur : Nat)
    (hreq : cliRunPhys ops hops n ≤ p) (hsp : p - DIR_GET_PHYS - 1200040 ≤ cur) :
    hops.hrmPhys n + (1200000 + (n + 65537)) ≤ cur := by
  have hle : cliRunSendPhys hops n ≤ p :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hreq
  dsimp only [cliRunSendPhys] at hle
  clear * - hle hsp; generalize DIR_GET_PHYS = dgp at *; omega

private theorem cliRun_dg_extra_phys {e : Nat} (he : e ≤ 1200040) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n p : Nat) (hreq : cliRunPhys ops hops n ≤ p) : e ≤ p - DIR_GET_PHYS ∧ p - cliRunPhys ops hops n ≤ p - DIR_GET_PHYS - e := by
  have h1 : DIR_GET_PHYS + e ≤ cliRunPhys ops hops n :=
    Nat.le_trans (by dsimp only [cliRunSendPhys]; have := msg_fixed_phys_le; omega)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  exact ⟨Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_comm _ _ ▸ h1) hreq), Nat.sub_sub p DIR_GET_PHYS e ▸ Nat.sub_le_sub_left h1 p⟩

private theorem cliRun_dg_extra_slots {e : Nat} (he : e ≤ 32) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n s : Nat) (hreq : cliRunSlots ops hops n ≤ s) : e ≤ s - DIR_GET_SLOTS ∧ s - cliRunSlots ops hops n ≤ s - DIR_GET_SLOTS - e := by
  have h1 : DIR_GET_SLOTS + e ≤ cliRunSlots ops hops n :=
    Nat.le_trans (by dsimp only [cliRunMsgSlots]; have := msg_fixed_slots_le; omega) (Nat.le_max_right _ _)
  exact ⟨Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_comm _ _ ▸ h1) hreq), Nat.sub_sub s DIR_GET_SLOTS e ▸ Nat.sub_le_sub_left h1 s⟩

private theorem reaches_reclaim_u8_err {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF aPtr : BitVec 64) (len : Nat) (errInfo : Utf8ErrorInfo)
    (hperm : P ⊢ FromUtf8ResultOwn (spF + 0x4d0#64) aPtr len (some errInfo) ∗ R)
    (hk : Reaches onExit pc (ptsToU32 (spF + 0x4d0#64) .full 1#32 ∗ ptsToUninit (spF + 0x4d4#64) 20 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hcore : ∀ (idx : Nat) (b0 b1 : BitVec 8), Reaches onExit pc
      ((ptsToU64 (spF + 0x4d0#64) .full 1#64 ∗ ptsToU64 ((spF + 0x4d0#64) + 8#64) .full (BitVec.ofNat 64 idx) ∗
        ptsToU8 ((spF + 0x4d0#64) + 16#64) .full b0 ∗ ptsToU8 ((spF + 0x4d0#64) + 17#64) .full b1 ∗
        ptsToUninit ((spF + 0x4d0#64) + 18#64) 6) ∗ R) post := fun idx b0 b1 => by
    rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 1#64]; dsimp only [ptsToU8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show (1#64 : BitVec 64).truncate 32 = 1#32 from rfl, show (1#64 >>> 32 : BitVec 64).truncate 32 = 0#32 from rfl]
    refine reaches_forget_u32 (spF + 0x4d4#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x4d8#64) (BitVec.ofNat 64 idx) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x4e0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 0x4e1#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (spF + 0x4e0#64) 1 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4e0#64) 2 6 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4d8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x4d4#64) 4 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_cancel) hk
  rcases errInfo with ⟨idx, _ | k⟩ <;> dsimp only [FromUtf8ResultOwn]
  · sym_open_inv as ⟨junk17⟩; exact Reaches.mono_pre (by sep_cancel) (hcore idx 0#8 junk17)
  · exact hcore idx 1#8 (BitVec.ofNat 8 k)

private theorem run_dispatch_01f8_send {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (henc : ∀ sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          ent pt rn rd ln ld c1 c2 c3 tp pa sa))
    (rb0 rb : MachineRegs) (sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat)
    (hspF_nz : (rb0.sp - 96#64) - 10736#64 ≠ 0#64)
    (hspF_al : ((rb0.sp - 96#64) - 10736#64).toNat % 16 = 0)
    (hspF_bnd : ((rb0.sp - 96#64) - 10736#64).toNat + 10736 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length < 2 ^ 30)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDom hops entries (.send rName rDev) st input tape)
    (hdqFs : (cliRunEval hops entries (.send rName rDev) st input tape).isPanic = true → dqFs = .full)
    (hphys_req : cliRunPhys ops hops input.length ≤ physAvail)
    (hslots_req : cliRunSlots ops hops input.length ≤ slotsAvail)
    (hpa_spent : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa_spent : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur)
    (hsp : rb.sp = (rb0.sp - 96#64) - 10736#64)
    (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 input.length)
    (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    let spF := (rb0.sp - 96#64) - 10736#64
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01f8#64)
      (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        RunSavedRegs (rb0.sp - 96#64) rb0 ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.send rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEval hops entries (.send rName rDev) st input tape).isPanic then abortEnv else emp))
      (AbiRetPost rb0 ((remCap + 10736) + 96)
        (RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.send rName rDev) st input tape))) := by
  intro spF
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := inputPtr, x24 := BitVec.ofNat 64 input.length, x25 := callPtr, x28 := lPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx28]
  rw [hrb]
  have hfp := msg_fixed_phys_le; have hfs := msg_fixed_slots_le
  have hsp_le : cliRunSendPhys hops input.length ≤ cliRunPhys ops hops input.length :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hms_le : cliRunMsgSlots ops hops input.length ≤ cliRunSlots ops hops input.length := Nat.le_max_right _ _
  have hmax_s : hops.hrmSlots input.length ≤ Nat.max (hops.hrmSlots (input.length - 1)) (hops.hrmSlots input.length) :=
    Nat.le_max_right _ _
  have hpa_in := send_phys_in ops hops input.length physAvail paCur hphys_req hpa_spent
  have hsa_in : hops.hrmSlots input.length + 32 ≤ saCur := by
    dsimp only [cliRunMsgSlots] at hms_le; clear * - hfs hms_le hmax_s hslots_req hsa_spent
    generalize DIR_GET_SLOTS = dgs, cliRunSlots ops hops input.length = crs at *; omega
  have hpa_fl : physAvail - cliRunPhys ops hops input.length ≤
      paCur - hops.hrmPhys input.length - (1200000 + (input.length + 65537)) := by
    dsimp only [cliRunSendPhys] at hsp_le; clear * - hfp hsp_le hphys_req hpa_spent
    generalize DIR_GET_PHYS = dgp, cliRunPhys ops hops input.length = crp at *; omega
  have hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - hops.hrmSlots input.length - 32 := by
    dsimp only [cliRunMsgSlots] at hms_le; clear * - hfs hms_le hmax_s hslots_req hsa_spent
    generalize DIR_GET_SLOTS = dgs, cliRunSlots ops hops input.length = crs at *; omega
  dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, hcall56, htail16⟩
  simp only [show speTagBaseWord + 2#64 = 0x8000000000000002#64 from rfl]
  sym_steps to 0x0218; sym_branch _hgt
  refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x004; sym_branch _hne
  refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x008#64 0x04b8#64 rfl (by sep_frame; exact Entails.rfl) ?_
  rw [show (0x8000000000000002#64 : BitVec 64) = speTagBaseWord + 2#64 from rfl]
  sep_rw [repack_call_send m.Block hcall56 htail16]; sym_bind_regs rbD
  refine Reaches.mono_pre (by sep_perm)
    (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
      (run_send_some_04b8_of_enc_at m ops hops henc rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
        lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st input tape
        paCur saCur physAvail slotsAvail remCap hpl hctx hrt hm hspF_nz hspF_al hspF_bnd
        hsret_nz hsret_al hsret hstores_nz hstores_al hstores hin_bnd hin_lt hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
        (by clear * - hstack; omega) hme hdom hdqFs hpa_in hsa_in hpa_fl hsa_fl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl hsimd))

set_option maxHeartbeats 400000 in
private theorem run_dispatch_01f8_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat)
    (hspF_nz : (rb0.sp - 96#64) - 10736#64 ≠ 0#64)
    (hspF_al : ((rb0.sp - 96#64) - 10736#64).toNat % 16 = 0)
    (hspF_bnd : ((rb0.sp - 96#64) - 10736#64).toNat + 10736 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length < 2 ^ 30) (hin_cap : input.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDomWith ops hops entries call st input tape)
    (hdqFs : (cliRunEvalWith ops hops entries call st input tape).isPanic = true → dqFs = .full)
    (hphys_req : cliRunPhys ops hops input.length ≤ physAvail)
    (hslots_req : cliRunSlots ops hops input.length ≤ slotsAvail)
    (hpa_spent : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa_spent : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur)
    (hsp : rb.sp = (rb0.sp - 96#64) - 10736#64)
    (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 input.length)
    (hx25 : rb.x25 = callPtr) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    let spF := (rb0.sp - 96#64) - 10736#64
    Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01f8#64)
      (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        RunSavedRegs (rb0.sp - 96#64) rb0 ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEvalWith ops hops entries call st input tape).isPanic then abortEnv else emp))
      (AbiRetPost rb0 ((remCap + 10736) + 96)
        (RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEvalWith ops hops entries call st input tape))) := by
  intro spF
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := inputPtr, x24 := BitVec.ofNat 64 input.length, x25 := callPtr, x28 := lPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx28]
  rw [hrb]
  cases call with
  | keygen a b c => exfalso; exact hdom.2
  | init rName rDev bundleDir =>
    have hfp := init_fixed_phys_le; have hfs := init_fixed_slots_le
    have hip : cliRunInitPhys hops ≤ cliRunPhys ops hops input.length := Nat.le_max_left _ _
    have his : cliRunInitSlots hops ≤ cliRunSlots ops hops input.length := Nat.le_max_left _ _
    have hpa_in : INIT_READ5_PHYS + INIT_TAIL_PHYS hops ≤ paCur := by
      dsimp only [INIT_TAIL_PHYS, cliRunInitPhys] at *; clear * - hfp hip hphys_req hpa_spent
      generalize INIT_READ5_PHYS = irp, (mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568) = tcp,
        DIR_GET_PHYS = dgp, CLI_RUN_FIXED_PHYS = cfp, cliRunPhys ops hops input.length = crp at *; omega
    have hsa_in : INIT_READ5_SLOTS + INIT_TAIL_SLOTS hops ≤ saCur := by
      dsimp only [INIT_TAIL_SLOTS, cliRunInitSlots] at *; clear * - hfs his hslots_req hsa_spent
      generalize INIT_READ5_SLOTS = irs, (mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568) = tcs,
        DIR_GET_SLOTS = dgs, CLI_RUN_FIXED_SLOTS = cfs, cliRunSlots ops hops input.length = crs at *; omega
    have hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - INIT_READ5_PHYS - INIT_TAIL_PHYS hops := by
      dsimp only [INIT_TAIL_PHYS, cliRunInitPhys] at *; clear * - hfp hip hphys_req hpa_spent
      generalize INIT_READ5_PHYS = irp, (mallocPhysCost 14 + 2 * mallocPhysCost 64 + mallocPhysCost 1568) = tcp,
        DIR_GET_PHYS = dgp, CLI_RUN_FIXED_PHYS = cfp, cliRunPhys ops hops input.length = crp at *; omega
    have hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - INIT_READ5_SLOTS - INIT_TAIL_SLOTS hops := by
      dsimp only [INIT_TAIL_SLOTS, cliRunInitSlots] at *; clear * - hfs his hslots_req hsa_spent
      generalize INIT_READ5_SLOTS = irs, (mallocSlotsCost 14 + 2 * mallocSlotsCost 64 + mallocSlotsCost 1568) = tcs,
        DIR_GET_SLOTS = dgs, CLI_RUN_FIXED_SLOTS = cfs, cliRunSlots ops hops input.length = crs at *; omega
    dsimp only [CliCallOwn, CliAddressOwn]; sym_open_inv as ⟨pad7, hcall56, _, hpad7⟩
    sep_rw [rustVecU8Own_open_slice m.Block callPtr .full rName]
    sym_open_inv as ⟨rCap, rPtr, _, hr_le, hr63, hr_ne, hr_bnd, _⟩
    sym_steps to 0x0214; simp only [cap_msb_false hr63, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x0218; sym_branch _hgt; sym_branch _hcbnz
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x0654#64 0x0654#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sep_rw [repack_call_init m.Block hcall56 hpad7 hr_le hr63 hr_ne hr_bnd]; sym_bind_regs rbD
    refine Reaches.mono_pre (by sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (run_init_some_0654_at m ops hops ext deps hrm rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
          lCap qTail padMe7 dqIn dqFs dqTape entries rName bundleDir rDev lName lDev st input tape
          paCur saCur physAvail slotsAvail remCap hpl hctx hrt hm hspF_nz hspF_al hspF_bnd
          hsret_nz hsret_al hsret hstores_nz hstores_al hstores hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
          (by clear * - hstack; omega) hme hdom hpa_in hsa_in hpa_fl hsa_fl rfl rfl rfl rfl rfl rfl hsimd))
  | send rName rDev =>
    have hfp := msg_fixed_phys_le; have hfs := msg_fixed_slots_le
    have hsp_le : cliRunSendPhys hops input.length ≤ cliRunPhys ops hops input.length :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hms_le : cliRunMsgSlots ops hops input.length ≤ cliRunSlots ops hops input.length := Nat.le_max_right _ _
    have hmax_s : hops.hrmSlots input.length ≤ Nat.max (hops.hrmSlots (input.length - 1)) (hops.hrmSlots input.length) :=
      Nat.le_max_right _ _
    have hpa_in := send_phys_in ops hops input.length physAvail paCur hphys_req hpa_spent
    have hsa_in : hops.hrmSlots input.length + 32 ≤ saCur := by
      dsimp only [cliRunMsgSlots] at hms_le; clear * - hfs hms_le hmax_s hslots_req hsa_spent
      generalize DIR_GET_SLOTS = dgs, cliRunSlots ops hops input.length = crs at *; omega
    have hpa_fl : physAvail - cliRunPhys ops hops input.length ≤
        paCur - hops.hrmPhys input.length - (1200000 + (input.length + 65537)) := by
      dsimp only [cliRunSendPhys] at hsp_le; clear * - hfp hsp_le hphys_req hpa_spent
      generalize DIR_GET_PHYS = dgp, cliRunPhys ops hops input.length = crp at *; omega
    have hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - hops.hrmSlots input.length - 32 := by
      dsimp only [cliRunMsgSlots] at hms_le; clear * - hfs hms_le hmax_s hslots_req hsa_spent
      generalize DIR_GET_SLOTS = dgs, cliRunSlots ops hops input.length = crs at *; omega
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, hcall56, htail16⟩
    simp only [show speTagBaseWord + 2#64 = 0x8000000000000002#64 from rfl]
    sym_steps to 0x0218; sym_branch _hgt
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x004; sym_branch _hne
    refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x008#64 0x04b8#64 rfl (by sep_frame; exact Entails.rfl) ?_
    rw [show (0x8000000000000002#64 : BitVec 64) = speTagBaseWord + 2#64 from rfl]
    sep_rw [repack_call_send m.Block hcall56 htail16]; sym_bind_regs rbD
    refine Reaches.mono_pre (by sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (run_send_some_04b8_at m ops hops hrm rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
          lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st input tape
          paCur saCur physAvail slotsAvail remCap hpl hctx hrt hm hspF_nz hspF_al hspF_bnd
          hsret_nz hsret_al hsret hstores_nz hstores_al hstores hin_bnd hin_lt hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
          (by clear * - hstack; omega) hme hdom hdqFs hpa_in hsa_in hpa_fl hsa_fl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl hsimd))
  | recv rName rDev =>
    have hfp := msg_fixed_phys_le; have hfs := msg_fixed_slots_le
    have hrp_le : cliRunRecvPhys ops hops input.length ≤ cliRunPhys ops hops input.length :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hms_le : cliRunMsgSlots ops hops input.length ≤ cliRunSlots ops hops input.length := Nat.le_max_right _ _
    have hmax_s : hops.hrmSlots (input.length - 1) ≤ Nat.max (hops.hrmSlots (input.length - 1)) (hops.hrmSlots input.length) :=
      Nat.le_max_left _ _
    have hpa_in : ops.tryFromPhys + hops.hrmPhys (input.length - 1) ≤ paCur := by
      dsimp only [cliRunRecvPhys] at hrp_le; clear * - hfp hrp_le hphys_req hpa_spent
      generalize DIR_GET_PHYS = dgp, cliRunPhys ops hops input.length = crp at *; omega
    have hsa_in : ops.tryFromSlots + hops.hrmSlots (input.length - 1) ≤ saCur := by
      dsimp only [cliRunMsgSlots] at hms_le; clear * - hfs hms_le hmax_s hslots_req hsa_spent
      generalize DIR_GET_SLOTS = dgs, cliRunSlots ops hops input.length = crs at *; omega
    have hpa_fl : physAvail - cliRunPhys ops hops input.length ≤
        paCur - ops.tryFromPhys - hops.hrmPhys (input.length - 1) := by
      dsimp only [cliRunRecvPhys] at hrp_le; clear * - hfp hrp_le hphys_req hpa_spent
      generalize DIR_GET_PHYS = dgp, cliRunPhys ops hops input.length = crp at *; omega
    have hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - ops.tryFromSlots - hops.hrmSlots (input.length - 1) := by
      dsimp only [cliRunMsgSlots] at hms_le; clear * - hfs hms_le hmax_s hslots_req hsa_spent
      generalize DIR_GET_SLOTS = dgs, cliRunSlots ops hops input.length = crs at *; omega
    dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, hcall56, htail16⟩
    simp only [show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
    sym_steps to 0x0218; sym_branch _hgt
    refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x004; sym_branch _hne
    refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x2f4#64 0x07a4#64 rfl (by sep_frame; exact Entails.rfl) ?_
    rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + 3#64 from rfl]
    sep_rw [repack_call_recv m.Block hcall56 htail16]; sym_bind_regs rbD
    refine Reaches.mono_pre (by sep_perm)
      (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
        (run_recv_some_07a4_at m ops hops ext hrm rb0 rbD spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
          lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st input tape
          paCur saCur physAvail slotsAvail remCap hpl hctx hrt hm hspF_nz hspF_al hspF_bnd
          hsret_nz hsret_al hsret hstores_nz hstores_al hstores hin_bnd hin_lt hin_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
          (by clear * - hstack; omega) hme hdom hdqFs hpa_in hsa_in hpa_fl hsa_fl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl hsimd))

/-! ## 4. Top-Level `libsignal_cli::run` Contracts (`cli_run_ok` & `cli_run_sym_ok`) -/

set_option maxHeartbeats 400000 in
private theorem cli_run_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (hdom_to : ∀ ent c st inp tp, runDom ent c st inp tp → cliRunBoundedDomWith ops hops ent c st inp tp)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hdisp : ∀ (rb0 rb : MachineRegs) (lPtr : BitVec 64) (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
      (lName : List (BitVec 8)) (lDev : BitVec 8) (paCur saCur : Nat),
      let remCap := cliRunStack m ops hops - 10832
      let spF := (rb0.sp - 96#64) - 10736#64
      rb0.sp.toNat % 16 = 0 → 96 ≤ rb0.sp.toNat → 10736 ≤ (rb0.sp - 96#64).toNat →
      spF ≠ 0#64 → spF.toNat % 16 = 0 → spF.toNat + 10736 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 344 ≤ 2 ^ 64 →
      storesPtr ≠ 0#64 → storesPtr.toNat % 8 = 0 → storesPtr.toNat + 320 ≤ 2 ^ 64 →
      inputPtr.toNat + input.length ≤ 2 ^ 64 → input.length < 2 ^ 30 → input.length ≤ 2097152 →
      padMe7.length = 7 → lName.length ≤ lCap → lCap < 2 ^ 63 →
      lPtr ≠ 0#64 → lPtr.toNat + lCap ≤ 2 ^ 64 →
      leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7) →
      16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap →
      resolveOwnAddress? entries st.identityOwn = some (lName, lDev) →
      runDom entries call st input tape →
      ((cliRunEvalWith ops hops entries call st input tape).isPanic = true → dqFs = .full) →
      cliRunPhys ops hops input.length ≤ physAvail → cliRunSlots ops hops input.length ≤ slotsAvail →
      physAvail - DIR_GET_PHYS - 1200040 ≤ paCur → slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur →
      rb.sp = spF → rb.x19 = storesPtr → rb.x20 = sretPtr → rb.x21 = BitVec.ofNat 64 lCap →
      rb.x23 = inputPtr → rb.x24 = BitVec.ofNat 64 input.length →
      rb.x25 = callPtr → rb.x28 = lPtr → RunSimdSaved rb0 rb →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr cliRunSub0000Atom.id + 0x01f8#64)
        (ctx ∗ CodeAtomLoaded cliRunSub0000Atom (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
          RunSavedRegs (rb0.sp - 96#64) rb0 ∗
          ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
          ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
          StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
          (if (cliRunEvalWith ops hops entries call st input tape).isPanic then abortEnv else emp))
        (AbiRetPost rb0 ((remCap + 10736) + 96)
          (RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
            (physAvail - cliRunPhys ops hops input.length)
            (slotsAvail - cliRunSlots ops hops input.length)
            (cliRunEvalWith ops hops entries call st input tape)))) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m runDom (cliRunEvalWith ops hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) := by
  have hcode := hrm_to_cli_run hctx
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0000Atom.id) (startOff := 0x0000) hpl.hrm.no_veneers
  have v05c := vSub cliRunSub0000Atom.id 0x005c; have v084 := vSub cliRunSub0000Atom.id 0x0084
  have v098 := vSub cliRunSub0000Atom.id 0x0098; have v0a4 := vSub cliRunSub0000Atom.id 0x00a4
  have v0d8 := vSub cliRunSub0000Atom.id 0x00d8; have v1c8 := vSub cliRunSub0000Atom.id 0x01c8
  have v1f4 := vSub cliRunSub0000Atom.id 0x01f4
  have h54_eq : (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0000
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [cliRunSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hsret_nz, hsret_al, hsret, _, _, _, hstores_nz, hstores_al, hstores, hin_bnd, hin_lt, hdqFs, hdom_raw, hphys_req, hslots_req⟩
  rcases hdom_to entries call st input tape hdom_raw with ⟨hin_cap, hdom⟩
  have hnot_kg : ∀ a b c, call ≠ .keygen a b c := by rintro a b c rfl; exact hdom.2
  set remCap := cliRunStack m ops hops - 10832
  have hrem_lb : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap := by
    dsimp only [remCap, cliRunStack]; omega
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by generalize (remCap : Nat) = rc at hrem_lb ⊢; clear * - hrem_lb; omega
  have hstk_ca : 1200 + m.mallocStackNeed ≤ remCap := by generalize (remCap : Nat) = rc at hrem_lb ⊢; clear * - hrem_lb; omega
  have hstk_eq : cliRunStack m ops hops = (remCap + 10736) + 96 := by dsimp only [remCap, cliRunStack]; omega
  rw [hstk_eq, show pl.atomAddr cliRunAtom.id = pl.atomAddr cliRunAtom.id + 0#64 from (BitVec.add_zero _).symm]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hcode))) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x000 cliRunSub0000Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hrb0 : rb0 = { rb0 with x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr, x4 := BitVec.ofNat 64 input.length } := by
    cases rb0; dsimp only at *; rw [hx0, hx1, hx2, hx3, hx4]
  conv_lhs => rw [show regsOwn rb0 = regsOwn { rb0 with x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr, x4 := BitVec.ofNat 64 input.length } from congrArg regsOwn hrb0]
  have hstk_split : (remCap + 10736) + 96 = 96 + (4096 + (4096 + (2544 + remCap))) := by
    generalize (remCap : Nat) = rc; clear * -; omega
  sep_rw [Entails.of_eq (congrArg (StackBelow rb0.sp) hstk_split)]
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x001c
  sep_rw [show (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    RunSavedRegs (rb0.sp - 96#64) rb0 from Entails.rfl]
  sym_stack_alloc 4096; have ha1 : 4096 ≤ (rb0.sp - 96#64).toNat := by omega
  sym_steps to 0x0024
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ((rb0.sp - 96#64) - 4096#64) 8 4088 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 4096; have ha2 : 4096 ≤ ((rb0.sp - 96#64) - 4096#64).toNat := by omega
  sym_steps to 0x002c
  refine reaches_forget_ptsTo (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 4088 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 4096 4096 (by decide)
    (by rw [show (((rb0.sp - 96#64) - 4096#64) - 4096#64) + 4096#64 = (rb0.sp - 96#64) - 4096#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 2544; have ha3 : 2544 ≤ (((rb0.sp - 96#64) - 4096#64) - 4096#64).toNat := by omega
  sym_step
  set spF := (rb0.sp - 96#64) - 10736#64
  have hspF_eq : (((rb0.sp - 96#64) - 4096#64) - 4096#64) - 2544#64 = spF := by dsimp only [spF]; bv_omega
  have hstk_cap : 96 + (4096 + (4096 + (2544 + remCap))) - 96 - 4096 - 4096 - 2544 = remCap := by
    generalize (remCap : Nat) = rc; clear * -; omega
  rw [hspF_eq, hstk_cap]
  refine reaches_merge_uninit spF 2544 8192 (by decide)
    (by rw [show spF + 2544#64 = ((rb0.sp - 96#64) - 4096#64) - 4096#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  apply Reaches.assert_pure (φ := remCap ≤ spF.toNat) (by dsimp only [StackBelow]; sep_frame); intro hspF_rem
  have hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat := by clear * - ha1 ha2 ha3; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hsp96 hsp10736; bv_omega
  have hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hsp10736; bv_omega
  have hspF_nz : spF ≠ 0#64 := fun h0 => by rw [h0] at hspF_rem; clear * - hspF_rem hrem_lb; simp at hspF_rem; omega
  rcases sp_off_props 0x4d0 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_bnd⟩
  rcases sp_off_props 0x1750 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro54))) ?_
  sym_open_inv as ⟨h54_bnd⟩; rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  rw [ptsToUninit_add (addr := spF) (m := 0x4d0) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 10736 - 0x500) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x005c
  refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 8 (0x4d0 - 8) (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd, StoresOwn]; sym_open_inv as ⟨_⟩
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn,
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn),
      ← ptsTo_nil 1#64 .discarded]
  have hpure_path : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  have hvr_id := hdom.1
  have hpure_dg : DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail :=
    ⟨Nat.le_trans (dg_phys_le_cliRun ops hops input.length) hphys_req,
      Nat.le_trans (dg_slots_le_cliRun ops hops input.length) hslots_req⟩
  have hstk_dg : (StoresDefs.dirGetSpec m (spF + 0x4d0#64) storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .full .discarded .discarded dqFs entries [] st.identityOwn addressFileBytes physAvail slotsAvail).stackNeed ≤ remCap := by
    dsimp only [StoresDefs.dirGetSpec]; clear * - hrem_lb
    generalize (remCap : Nat) = rc at hrem_lb ⊢
    simp only [Nat.max_def]; split_ifs <;> omega
  simp only [h54_eq]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.dir_get_ok (spF + 0x4d0#64) storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs entries [] st.identityOwn addressFileBytes physAvail slotsAvail))
  have hcs_dg := ‹CalleeSavedPreserved _ _›; have hsimd_dg := runSimdSaved_step hcs_dg (runSimdSaved_refl rb0)
  rw [ptsTo_nil 1#64 .discarded, ← dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes) (by sep_frame; exact Entails.rfl) ?_
  have hfold_st : (DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
      DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
      DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
      DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
      DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full st.sessions ∗
      DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
      StoresOwn pl m.Block storesPtr .full st := pure_sepConj_intro_left hstores (by sep_cancel)
  sep_rw [hfold_st]
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  cases hdg : dirGetOpt entries [] st.identityOwn addressFileBytes with
  | none =>
    have hme : resolveOwnAddress? entries st.identityOwn = none := by simp [resolveOwnAddress?, hdg]
    have hev_eq : cliRunEvalWith ops hops entries call st input tape = cliRunEval hops entries call st input tape :=
      (cliRunEvalWith_of_me_none ops hops entries call st input tape hme).trans
        (cliRunEval_of_me_none hops entries call st input tape hme).symm
    have hnp : (cliRunEvalWith ops hops entries call st input tape).isPanic = false := by
      rw [cliRunEvalWith_of_me_none ops hops entries call st input tape hme]; rfl
    simp only [hnp, Bool.false_eq_true, ↓reduceIte]; rw [hev_eq]; dsimp only [ResultNeg2AnyErrOwn]
    sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d0#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, hne2, _⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0074; sym_branch hbr_dg
    · sym_steps to 0x0104
      refine reaches_forget_u64_3 (spF + 0x4d0#64) w0 w1 w2 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_3 (spF + 0x4e8#64) w3 w4 w5 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbErr
      exact Reaches.mono_pre (by sep_cancel)
        (run_early_err_0104 m ops hops rb0 rbErr sretPtr callPtr storesPtr inputPtr nextPtr w0 w1 w2 w3 w4 w5
          dqIn dqFs dqTape entries call st input tape pa1 sa1 physAvail slotsAvail remCap
          hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_al hspF_bnd hsret hstk_free hnot_kg hme
          (cliRun_sub_dg_phys ops hops input.length physAvail)
          (cliRun_sub_dg_slots ops hops input.length slotsAvail)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_dg)
    · exfalso
      have heq : w0 + 2#64 = 0#64 := by simp [bne_eq_false_iff_eq] at hbr_dg; exact hbr_dg
      exact hne2 (by dsimp only [resultOkNeg2Word]; bv_omega)
  | some addrBs =>
    dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨tail16, _, _, htail16⟩
    sep_rw [rustVecU8Own_open_slice m.Block ((spF + 0x4d0#64) + 8#64) .full addrBs]
    sym_open_inv as ⟨aCap, aPtr, _, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩
    have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
    sym_steps to 0x0074; sym_branch _hbr_ok; sym_steps to 0x0084
    refine reaches_forget_u64 (spF + 0x4d0#64) 0xfffffffffffffffe#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_3 (spF + 0x4d8#64) (BitVec.ofNat 64 aCap) aPtr (BitVec.ofNat 64 addrBs.length)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 8 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 8) (by decide)]
    refine reaches_merge_uninit ((spF + 0x4d0#64) + 24#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
      (from_utf8_sym_ok aPtr (spF + 0x4d0#64) .full addrBs hpl.hrm.runtime hrt))
    have hcs_u8 := ‹CalleeSavedPreserved _ _›; have hsimd_u8 := runSimdSaved_step hcs_u8 hsimd_dg
    cases hutf : utf8Validate addrBs with
    | some errInfo =>
      have hme : resolveOwnAddress? entries st.identityOwn = none := by simp [resolveOwnAddress?, hdg, hutf]
      have hev_eq : cliRunEvalWith ops hops entries call st input tape = cliRunEval hops entries call st input tape :=
        (cliRunEvalWith_of_me_none ops hops entries call st input tape hme).trans
          (cliRunEval_of_me_none hops entries call st input tape hme).symm
      have hnp : (cliRunEvalWith ops hops entries call st input tape).isPanic = false := by
        rw [cliRunEvalWith_of_me_none ops hops entries call st input tape hme]; rfl
      simp only [hnp, Bool.false_eq_true, ↓reduceIte]; rw [hev_eq]
      refine reaches_reclaim_u8_err spF aPtr addrBs.length errInfo (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x008c; sym_branch _htbz
      sym_steps to 0x0094; sym_branch hcmn_a
      · exfalso; have : BitVec.ofNat 64 aCap + 1#64 ≠ 0#64 := by bv_omega
        exact this (beq_iff_eq.mp hcmn_a)
      · refine reaches_forget_u32 (spF + 0x4d0#64) 1#32 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x4d0#64) 4 20 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne ha_bnd (by sep_frame; exact Entails.rfl) ?_
        sym_call (liftRunSymOk cliRunSub0000Atom 0x0000 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
        have hcs_s1 := ‹CalleeSavedPreserved _ _›; sym_steps to 0x00a4
        have ha14_p := cliRun_dg_extra_phys (e := mallocPhysCost 14) (by decide) ops hops input.length physAvail hphys_req
        have ha14_s := cliRun_dg_extra_slots (e := mallocSlotsCost 14) (by decide) ops hops input.length slotsAvail hslots_req
        have hpure_a14 : 1 ≤ (14#64 : BitVec 64).toNat ∧ (14#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (14#64 : BitVec 64).toNat ∧ mallocPhysCost (14#64 : BitVec 64).toNat ≤ pa1 ∧ mallocSlotsCost (14#64 : BitVec 64).toNat ≤ sa1 :=
          ⟨by decide, by decide, by decide, by decide, ha14_p.1, ha14_s.1⟩
        sym_call (liftRunSymOk cliRunSub0000Atom 0x0000 (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.hrm.runtime hrt hm))
        have hcs_s2 := ‹CalleeSavedPreserved _ _›; have hsimd_s2 := runSimdSaved_step hcs_s2 (runSimdSaved_step hcs_s1 hsimd_u8)
        sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
        rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl] at hbuf_bnd ⊢
        sym_bind_regs rbAlloc; have hbuf_eq : rb_ret.x0 = rbAlloc.x0 := rfl; rw [hbuf_eq] at hbuf_ne hbuf_bnd ⊢
        sym_branch hoom
        · exfalso; exact hbuf_ne (beq_iff_eq.mp hoom)
        · have h67_eq : (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id =
              pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id :=
            shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id lanon_003f00a79e91920624d59726495b7b90_67Atom.id 0x0000
          have hro67 := Entails.trans (hrm_ro_67 hctx) (extract_malformed_words pl)
          rw [← h67_eq] at hro67
          refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) (sepConj_mono_left _ (pers_pair Entails.rfl hro67))) ?_
          rw [ptsToUninit_add (addr := rbAlloc.x0) (m := 8) (n := 6) (by decide)]; sym_steps to 0x00c4
          refine reaches_prep_overlap14 rbAlloc.x0 hbuf_bnd (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
          sym_step; rw [h67_eq]
          refine reaches_drop_ro (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_drop_ro (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64) (by sep_frame; exact Entails.rfl) ?_
          sym_branch hcbzA
          · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp hcbzA
            subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_steps to 0x00f8; sym_step
            refine reaches_pack_spe14 m.Block rbAlloc.x0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) 7#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) rfl rfl ?_
            sym_bind_regs rbErr
            exact Reaches.mono_pre (by sep_cancel)
              (run_early_err_0104 m ops hops rb0 rbErr sretPtr callPtr storesPtr inputPtr nextPtr
                (speTagBaseWord + 1#64) 14#64 rbAlloc.x0 14#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) 7#64
                dqIn dqFs dqTape entries call st input tape (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14) physAvail slotsAvail remCap
                hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_al hspF_bnd hsret hstk_free hnot_kg hme ha14_p.2 ha14_s.2
                rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rbErr]; exact h54_eq) rfl hsimd_s2)
          · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbzA
            refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
            sym_steps to 0x00d8
            sym_call (liftRunSymOk cliRunSub0000Atom 0x0000 (dealloc_no_refund_in_runtime_ctx m aPtr aCap (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14) hpl.storesDrop hrt hm))
            have hcs_da := ‹CalleeSavedPreserved _ _›; sym_steps to 0x00f8; sym_step
            refine reaches_pack_spe14 m.Block rbAlloc.x0 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) 7#64 hbuf_ne hbuf_bnd (by sep_frame; exact Entails.rfl) rfl rfl ?_
            sym_bind_regs rbErr
            exact Reaches.mono_pre (by sep_cancel)
              (run_early_err_0104 m ops hops rb0 rbErr sretPtr callPtr storesPtr inputPtr nextPtr
                (speTagBaseWord + 1#64) 14#64 rbAlloc.x0 14#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) 7#64
                dqIn dqFs dqTape entries call st input tape (pa1 - mallocPhysCost 14) (sa1 - mallocSlotsCost 14) physAvail slotsAvail remCap
                hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_al hspF_bnd hsret hstk_free hnot_kg hme ha14_p.2 ha14_s.2
                rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rbErr]; exact h54_eq) rfl (runSimdSaved_step hcs_da hsimd_s2))
    | none =>
      dsimp only [FromUtf8ResultOwn]
      rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
      sym_steps to 0x008c; sym_branch _htbz
      refine reaches_forget_u32 (spF + 0x4d0#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x4d4#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64_2 (spF + 0x4d8#64) aPtr (BitVec.ofNat 64 addrBs.length)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4d0#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4d0#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x4d0#64) 48 (10736 - 0x500) (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 0x4d0 (10736 - 0x4d0) (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [ptsToUninit_add (addr := spF) (m := 0x1750) (n := 10736 - 0x1750) (by decide),
          ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 10736 - 0x1770) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x01c8; try dsimp only [Nat.reduceAdd]
      have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
      have hal_s := optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
      have hca_p := cliRun_dg_extra_phys hal_p ops hops input.length physAvail hphys_req
      have hca_s := cliRun_dg_extra_slots hal_s ops hops input.length slotsAvail hslots_req
      have hpure_ca : addrBs.length < 2 ^ 63 ∧ (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 ∧ aPtr.toNat + addrBs.length ≤ 2 ^ 64 ∧
          optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 ∧ optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 :=
        ⟨Nat.lt_of_le_of_lt ha_le ha63, h1750_bnd, ha_sl_bnd, hca_p.1, hca_s.1⟩
      sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
        (deps.cli_address_ok (spF + 0x1750#64) aPtr .full addrBs pa1 sa1))
      have hcs_ca := ‹CalleeSavedPreserved _ _›; have hsimd_ca := runSimdSaved_step hcs_ca hsimd_u8
      set pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen addrBs)
      set sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs)
      refine reaches_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne ha_bnd (by sep_frame; exact Entails.rfl) ?_
      cases haddr : parseCliAddress uuidTryParse addrBs with
      | none =>
        have hme : resolveOwnAddress? entries st.identityOwn = none := by simp [resolveOwnAddress?, hdg, hutf, haddr]
        have hev_eq : cliRunEvalWith ops hops entries call st input tape = cliRunEval hops entries call st input tape :=
          (cliRunEvalWith_of_me_none ops hops entries call st input tape hme).trans
            (cliRunEval_of_me_none hops entries call st input tape hme).symm
        have hnp : (cliRunEvalWith ops hops entries call st input tape).isPanic = false := by
          rw [cliRunEvalWith_of_me_none ops hops entries call st input tape hme]; rfl
        simp only [hnp, Bool.false_eq_true, ↓reduceIte]; rw [hev_eq]; dsimp only [CliOptAddressOwn]
        sym_open_inv as ⟨tail24, _, htail24⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd, show vecNoneNicheWord = 0xffffffffffffffff#64 from rfl]
        sym_steps to 0x01d4; sym_branch _hcmn_none
        refine reaches_forget_u64 (spF + 0x1750#64) 0xffffffffffffffff#64 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x1758#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
        refine reaches_merge_uninit (spF + 0x1750#64) 8 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x1750#64) 32 (10736 - 0x1770) (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit spF 0x1750 (10736 - 0x1750) (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x064c#64 0x064c#64 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_enter_cliRunSub cliRunSub064cAtom 0x064c 0x000 cliRunSub064cAtom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_branch hcbnzA
        · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbnzA
          refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
          refine reaches_exit_cliRunSub_any pl cliRunSub064cAtom 0x064c 0x01e8#64 (by rw [shiftAtomPl_atomAddr_self]; bv_omega) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x01e8 cliRunSub0000Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x01f4
          sym_call (liftRunSymOk cliRunSub0000Atom 0x0000 (dealloc_no_refund_in_runtime_ctx m aPtr aCap pa2 sa2 hpl.storesDrop hrt hm))
          have hcs_da := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDisp
          exact Reaches.mono_pre (by sep_cancel)
            (run_dispatch_01f8_none m ops hops rb0 rbDisp sretPtr callPtr storesPtr inputPtr nextPtr
              dqIn dqFs dqTape entries call st input tape pa2 sa2 physAvail slotsAvail remCap
              hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_al hspF_bnd hsret hstk_free hnot_kg hme hca_p.2 hca_s.2
              rfl rfl rfl rfl rfl (runSimdSaved_step hcs_da hsimd_ca))
        · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hcbnzA))
          subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_step
          refine reaches_exit_cliRunSub_any pl cliRunSub064cAtom 0x064c 0x01f8#64 (by rw [shiftAtomPl_atomAddr_self]; bv_omega) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x01f8 cliRunSub0000Atom_ok (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbDisp
          exact Reaches.mono_pre (by sep_cancel)
            (run_dispatch_01f8_none m ops hops rb0 rbDisp sretPtr callPtr storesPtr inputPtr nextPtr
              dqIn dqFs dqTape entries call st input tape pa2 sa2 physAvail slotsAvail remCap
              hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_al hspF_bnd hsret hstk_free hnot_kg hme hca_p.2 hca_s.2
              rfl rfl rfl rfl rfl hsimd_ca)
      | some mePair =>
        rcases mePair with ⟨lName, lDev⟩
        have hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev) := by simp [resolveOwnAddress?, hdg, hutf, haddr]
        dsimp only [CliOptAddressOwn, CliAddressOwn]; sym_open_inv as ⟨padMe7, _, hpadMe7⟩
        sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full lName]
        sym_open_inv as ⟨lCap, lPtr, _, hl_le, hl63, hl_ne, hl_bnd, _⟩
        have hl16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)).length = 16 := by simp [hpadMe7]
        have hqTail : leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0) =
            leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7) := by
          rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hl16]), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl16)]
        generalize word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0 = qTail at hqTail
        have h1760_eq : ptsToU64 ((spF + 0x1750#64) + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
            ptsToU8 ((spF + 0x1750#64) + 24#64) .full lDev ∗ ptsTo ((spF + 0x1750#64) + 25#64) .full padMe7 =
            ptsTo (spF + 0x1760#64) .full (leBytes128 qTail) := by
          rw [hqTail]; dsimp only [ptsToU64, ptsToU8]; have hcat : [lDev] ++ padMe7 = lDev :: padMe7 := rfl; symm
          rw [← hcat, ptsTo_append (addr := spF + 0x1760#64) (by simp [hpadMe7]),
              ptsTo_append (addr := (spF + 0x1760#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lName.length)).length) (by simp [hpadMe7])]
          simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [Entails.of_eq h1760_eq]
        rw [ptsToUninit_add (addr := spF) (m := 0x1d0) (n := 0x1750 - 0x1d0) (by decide),
            ptsToUninit_add (addr := spF + 0x1d0#64) (m := 16) (n := 0x1750 - 0x1e0) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x01d4; sym_branch hcmn_l
        · exfalso; have : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
          exact this (beq_iff_eq.mp hcmn_l)
        · sym_steps to 0x01e4
          refine reaches_forget_u64_2 (spF + 0x1750#64) (BitVec.ofNat 64 lCap) lPtr
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo (spF + 0x1760#64) 16 (by sep_frame; exact Entails.rfl) (AtomSep.length_leBytes128 qTail) ?_
          refine reaches_merge_uninit (spF + 0x1750#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x1750#64) 32 (10736 - 0x1770) (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x1e0#64) (0x1750 - 0x1e0) (10736 - 0x1750) (by decide)
            (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
          sym_branch hcbzA
          · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp hcbzA
            subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_bind_regs rbDisp
            exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
              (hdisp rb0 rbDisp lPtr lCap qTail padMe7 lName lDev pa2 sa2
                hsp0 hsp96 hsp10736 hspF_nz hspF_al hspF_bnd hsret_nz hsret_al hsret
                hstores_nz hstores_al hstores hin_bnd hin_lt hin_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
                hrem_lb hme hdom_raw hdqFs hphys_req hslots_req (Nat.sub_le_sub_left hal_p _) (Nat.sub_le_sub_left hal_s _)
                rfl rfl rfl rfl rfl rfl rfl rfl hsimd_ca)
          · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbzA
            refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
            sym_steps to 0x01f4
            sym_call (liftRunSymOk cliRunSub0000Atom 0x0000 (dealloc_no_refund_in_runtime_ctx m aPtr aCap pa2 sa2 hpl.storesDrop hrt hm))
            have hcs_da := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDisp
            exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
              (hdisp rb0 rbDisp lPtr lCap qTail padMe7 lName lDev pa2 sa2
                hsp0 hsp96 hsp10736 hspF_nz hspF_al hspF_bnd hsret_nz hsret_al hsret
                hstores_nz hstores_al hstores hin_bnd hin_lt hin_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
                hrem_lb hme hdom_raw hdqFs hphys_req hslots_req (Nat.sub_le_sub_left hal_p _) (Nat.sub_le_sub_left hal_s _)
                rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_da hsimd_ca))

/-- `libsignal_cli::run` (`0-sorry`, layout-independent over `CliAllPlacement`, parameterized by
`ops.signalMsgTryFromDom` / `ops.signalMsgTryFromEval` / `ops.allowPksmTryFrom`). -/
theorem cli_run_with_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (cliRunBoundedDomWith ops hops) (cliRunEvalWith ops hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) :=
  cli_run_entry_ok m ops hops deps hpl hctx hrt hm (cliRunBoundedDomWith ops hops)
    (fun _ _ _ _ _ h => h) sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
    entries call st input tape physAvail slotsAvail
    fun rb0 rb lPtr lCap qTail padMe7 lName lDev paCur saCur
      hsp0 hsp96 hsp10736 hspF_nz hspF_al hspF_bnd hsret_nz hsret_al hsret
      hstores_nz hstores_al hstores hin_bnd hin_lt hin_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
      hrem_lb hme hdom_b hdqFs hphys_req hslots_req hpa_sp hsa_sp
      hsp hx19 hx20 hx21 hx23 hx24 hx25 hx28 hsimd =>
      run_dispatch_01f8_some m ops hops ext deps hrm rb0 rb sretPtr callPtr storesPtr inputPtr nextPtr lPtr
        lCap qTail padMe7 dqIn dqFs dqTape entries call lName lDev st input tape paCur saCur physAvail slotsAvail
        (cliRunStack m ops hops - 10832) hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_nz hspF_al hspF_bnd
        hsret_nz hsret_al hsret hstores_nz hstores_al hstores hin_bnd hin_lt hin_cap hpadMe7 hl_le hl63
        hl_ne hl_bnd hqTail hrem_lb hme hdom_b.2 hdqFs hphys_req hslots_req hpa_sp hsa_sp
        hsp hx19 hx20 hx21 hx23 hx24 hx25 hx28 hsimd

/-- Send-only domain for `libsignal_cli::run` (`call = .send rName rDev`). -/
@[expose] def cliRunSendBoundedDom (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  (∃ rName rDev, call = .send rName rDev) ∧ cliRunBoundedDom hops entries call st input tape

/-- Send-only `libsignal_cli::run` (`0-sorry`, no `CliExtProtocol`, no `Handshake*`, no
`RatchetDecrypt*`, no `mainAtom`, no ML-KEM). -/
theorem cli_run_send_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (henc : ∀ sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          ent pt rn rd ln ld c1 c2 c3 tp pa sa))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (cliRunSendBoundedDom hops) (cliRunEval hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) := by
  cases call with
  | send rName rDev =>
    exact cli_run_entry_ok m ops hops deps hpl hctx hrt hm (cliRunSendBoundedDom hops)
      (fun _ _ _ _ _ h => by
        rcases h with ⟨⟨_, _, rfl⟩, hcap, hdom⟩
        exact ⟨hcap, hdom⟩)
      sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
      entries (.send rName rDev) st input tape physAvail slotsAvail
      fun rb0 rb lPtr lCap qTail padMe7 lName lDev paCur saCur
        hsp0 hsp96 hsp10736 hspF_nz hspF_al hspF_bnd hsret_nz hsret_al hsret
        hstores_nz hstores_al hstores hin_bnd hin_lt _ hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
        hrem_lb hme hdom_s hdqFs hphys_req hslots_req hpa_sp hsa_sp
        hsp hx19 hx20 hx21 hx23 hx24 hx25 hx28 hsimd =>
        run_dispatch_01f8_send m ops hops henc rb0 rb sretPtr callPtr storesPtr inputPtr nextPtr lPtr
          lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st input tape paCur saCur physAvail slotsAvail
          (cliRunStack m ops hops - 10832) hpl hctx hrt hm hsp0 hsp96 hsp10736 hspF_nz hspF_al hspF_bnd
          hsret_nz hsret_al hsret hstores_nz hstores_al hstores hin_bnd hin_lt hpadMe7 hl_le hl63
          hl_ne hl_bnd hqTail hrem_lb hme hdom_s.2.2 hdqFs hphys_req hslots_req hpa_sp hsa_sp
          hsp hx19 hx20 hx21 hx23 hx24 hx25 hx28 hsimd
  | keygen _ _ _ | init _ _ _ | recv _ _ =>
    apply AbiCallOk.of_exact_stack; intro _ _
    dsimp only [cliRunSpec, cliRunSendBoundedDom]
    refine AtomSep.Reaches.assert_pure (φ := False) ?_ False.elim
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
      (AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
          (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _)
            (AtomSep.pure_elim fun h => AtomSep.pure_intro (by
              rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 with ⟨_, _, hc⟩; cases hc)))))

/-- `libsignal_cli::run` (`0-sorry`, layout-independent over `CliAllPlacement`) specialized to
clean `SignalMessage::try_from` / `PreKeySignalMessage::try_from`. -/
theorem cli_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (htfDom : ∀ bs, ops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : ops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : ops.allowPksmTryFrom := by trivial) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (cliRunBoundedDom hops) (cliRunEval hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) := by
  have hev := cliRunEvalWith_eq (ops := ops) (hops := hops) htfEval
  rw [← hev]
  refine AbiCallOk.conseq
    (spec := cliRunSpec m (cliRunBoundedDomWith ops hops) (cliRunEvalWith ops hops)
      (cliRunPhys ops hops) (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
      sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
      entries call st input tape physAvail slotsAvail)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (cli_run_with_ok m ops hops ext deps hrm hpl hctx hrt hm
      sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape entries call st input tape physAvail slotsAvail)
  dsimp only [cliRunSpec]
  exact AtomSep.sepConj_mono_left _ (AtomSep.pure_elim fun
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ⟨hcap, hdom⟩, h19, h20⟩ =>
    AtomSep.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      ⟨hcap, cliRunDom_to_with htfDom htfEval hpksm hdom⟩, h19, h20⟩)

/-- Symbol-addressed `libsignal_cli::run` wrapper (parametric `try_from` hooks). -/
theorem cli_run_with_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr cliRunAtom.id)
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (cliRunSpec m (cliRunBoundedDomWith ops hops) (cliRunEvalWith ops hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) := by
  rw [hsym]
  exact cli_run_with_ok m ops hops ext deps hrm hpl hctx hrt hm
    sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape entries call st input tape physAvail slotsAvail

/-- Symbol-addressed `libsignal_cli::run` wrapper. -/
theorem cli_run_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr cliRunAtom.id)
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (htfDom : ∀ bs, ops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : ops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : ops.allowPksmTryFrom := by trivial) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (cliRunSpec m (cliRunBoundedDom hops) (cliRunEval hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries call st input tape physAvail slotsAvail) := by
  rw [hsym]
  exact cli_run_ok m ops hops ext deps hrm hpl hctx hrt hm
    sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape entries call st input tape physAvail slotsAvail
    htfDom htfEval hpksm

end LibsignalBinary.Proofs.Cli.MainRun
