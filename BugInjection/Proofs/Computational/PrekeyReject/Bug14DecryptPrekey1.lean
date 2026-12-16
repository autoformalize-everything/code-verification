/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.MdpKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1

/-!
# `Synthetic/Bug14` Drop Helpers & Stage 1 (`PrekeyReject.Bug14DecryptPrekey1`)

Stage 1 (`+0x0000 -> +0x09c0`, version check removed) and drop-glue wrappers for
`Synthetic/Bug14` (`synthetic-prekey-start-v3-accept`, `3328 = 0xd00` B frame).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey1

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow stackBelow_free_uninit Reaches
  regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_assoc sepConj_elim_right pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word PublicKeyAt IdentityKeyAt SessionRecordRawOwn SpeRuntimeVal
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom checkTwinDataAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes PreKeySignalMessageOwn CliAddressOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (PromoteMatchingResultOwn BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead dirGetOpt sessionsDirBytes identitiesDirBytes
  evalLoadSession evalPeerIdentity LoadSessionPollResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec isTrustedIdentitySpec loadSessionPollSpec isTrustedIdentityPollSpec
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_rt_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeValSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom dropGlueProcessPrekeyImplNoopSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock reaches_forget_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpFutureInitOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  split_tail40_words5 split_u64_1_4_2_1 ptsToU32_pair_u64
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  MdpArgsValid80 MdpPpiEnv MdpFutAtSpk mdp_vt_load_session mdp_vt_is_trusted
  bv8_le2_cases mdp_drop_spe_val_ok mdp_with_rodata mdp_simd_after_call
  cliAddressOwn_split_ref cliAddressOwn_of_ref publicKey_serialize_len
  split_bs360 fold_mdpArgsBlock_q mdp_args70_pairs pack_empty_sessionRecordRaw
  leBytes128_append leBytes128_quad64_hi word128_quad64_0 readSlice32_quad64
  ptsTo32_pair16_split word64_cons_trunc8 join_bool_tail40 repack_pksm_own
  UninitSegments listNatSum ptsToUninit_eq_segments U64Run reaches_forget_u64Run
  reaches_forget_poll48_words5 reaches_step_sub
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms (
  bug14MdpAtom bug14DropSpeAtom bug14DropSpeId bug14DropSpeJtAtom bug14DropPpiAtom
  bug14Cst16Off20Atom bug14Cst16Off30Atom bug14Lanon88Atom
  b14Win0000Atom b14Win0000Atom_ok b14Win01e4Atom b14Win01e4Atom_ok
  b14Win04b0Atom b14Win04b0Atom_ok b14Win0568Atom b14Win0568Atom_ok
  b14Win0800Atom b14Win0800Atom_ok b14Win08a8Atom b14Win08a8Atom_ok
  b14Win09a8Atom b14Win09a8Atom_ok
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  leBytes128_append leBytes128_quad64_hi word128_quad64_0 readSlice32_quad64

/-! ## 1. `Bug14` Drop-Glue & `.rodata` Lemmas -/

@[expose] def bug14DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug14DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug14DropSpeJtAtom.id 0)
    ] }

theorem bug14DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug14DropSpeRemap bug14DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug14DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug14DropSpeRemap bug14DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

theorem b14_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (futPtr : BitVec 64) (dq : Dfrac) (state : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded bug14DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug14DropPpiAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec futPtr dq state) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]; sym_open_inv as ⟨hx0, hst⟩; subst hx0
  rcases bv8_le2_cases hst with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

theorem b14_drop_spe_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded bug14DropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded bug14DropSpeJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug14DropSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed) :=
  mdp_drop_spe_val_ok m bug14DropSpeAtom bug14DropSpeJtAtom bug14DropSpeRemap
    (by decide) rfl (by decide) bug14DropSpeAtom_twin_ok bug14DropSpeJtAtom_twin_ok
    selfPtr rv pa sa hplR hno_ven hrt hm hcode hjt

theorem b14_cst16_off20_bytes_eq :
    bug14Cst16Off20Atom.bytes = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide

theorem b14_cst16_off30_bytes_eq :
    bug14Cst16Off30Atom.bytes = leBytes64 0x8000000000000018#64 ++ leBytes64 21#64 := by decide

theorem b14_lanon88_bytes_len : bug14Lanon88Atom.bytes.length = 21 := by decide

/-! ## 2. Stage 1 (`+0x0000 -> +0x09c0`): `load_session`, `is_trusted`, `promote_matching` -/

/-- Stage 1a (`+0x0000 -> +0x0568`): prologue (`3328 = 0xd00` B), `load_session = none`,
drop/dealloc `load_session` future, and branch to `+0x0568`. -/
private theorem b14_stage1a_load_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) {abortEnv Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3328 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser_b : ∀ bs,
      dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots ≤ sa0)
    (hcont : 3328 ≤ rb0.sp.toNat → ∀ (r568 : MachineRegs) (pa1 sa1 : Nat),
      r568.sp = rb0.sp - 0xd00#64 → r568.x19 = a.futPtr → r568.x20 = a.pollSretPtr →
      r568.x21 = a.futPtr + 0xe0#64 → r568.x26 = a.cxPtr →
      r568.x28 = a.futPtr + 0x2c8#64 → r568.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r568 →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys) ≤ pa1 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots) ≤ sa1 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x0568#64)
        (ctx ∗ regsOwn r568 ∗ StackBelow spF (rem - 3328) ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0xc88 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug14MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  apply Reaches.assert_pure (φ := rem ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hrem_le_sp
  have hf_le : 3328 ≤ rb0.sp.toNat := by omega
  have hstack_sp :
      StackBelow rb0.sp rem ⊢
      StackBelow (rb0.sp - 0xd00#64) (rem - 3328) ∗ ptsToUninit (rb0.sp - 0xd00#64) 3328 := by
    conv_lhs =>
      rw [show rem = (rem - 3328) + 3328 by omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 3328) (frame := 3328) hf_le]
    exact Entails.rfl
  refine reaches_apply_sub hstack_sp (by sep_frame; exact Entails.rfl) ?_
  let spF := rb0.sp - 0xd00#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h400_368 : (spF + 0x400#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  dsimp only [MdpFutureInitOwn]
  have hinit_q := (fold_mdpArgsBlock_q pl a.futPtr a).symm
  dsimp only [MdpArgsBlock] at hinit_q
  sep_rw [Entails.of_eq hinit_q]
  mdp_split_uninit (a.futPtr + 0x70#64) [32, 32, 32, 16, 0x170, 0x70]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_split_uninit spF [8, 0x3f8, 368, 0x720, 112]
  rw [show spF + 0xc90#64 = rb0.sp - 0x70#64 by dsimp only [spF]; bv_omega]
  mdp_split_uninit (rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16]
  refine reaches_pers_extract (mdp_vt_load_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  rw [show pl.atomAddr bug14MdpAtom.id = pl.atomAddr bug14MdpAtom.id + 0#64 by bv_omega]
  refine reaches_with_sub bug14MdpAtom b14Win0000Atom 0x0000 0 hmdp hno_ven b14Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2)]
  sym_steps to 0x24
  rw [show (rb0.sp - 112#64) - 0xc90#64 = spF by dsimp only [spF]; bv_omega]
  have hq00 := (ptsTo32_pair16_split a.futPtr a.ctPtr a.remoteAddrPtr
    a.localAddrPtr a.sessionStorePtr).symm
  have hq20 := (ptsTo32_pair16_split (a.futPtr + 0x20#64)
    (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr).symm
  have hq40 := (ptsTo32_pair16_split (a.futPtr + 0x40#64)
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq00 hq20 hq40
  sep_rw [Entails.of_eq hq00]; sym_steps to 0xf4
  sep_rw [Entails.of_eq hq00.symm, Entails.of_eq hq20, Entails.of_eq hq40]
  have hp00 := (ptsToU64_pair_eq a.futPtr a.ctPtr a.remoteAddrPtr).symm
  have hp10 := (ptsToU64_pair_eq (a.futPtr + 0x10#64) a.localAddrPtr a.sessionStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp00 hp10
  sep_rw [Entails.of_eq hp00, Entails.of_eq hp10]; sym_steps to 0x114
  rw [show BitVec.truncate 64 (a.identityStorePtr ++ pl.atomAddr sessionStoreVtAtom.id) =
      pl.atomAddr sessionStoreVtAtom.id from BitVec.setWidth_append_eq_right]
  sym_steps to 0x11c; sym_step; sym_bind_regs rL0
  have hsimd0 : SimdV10To15Eq rb0 rL0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  sep_rw [Entails.of_eq hq20.symm, Entails.of_eq hq40.symm,
    Entails.of_eq hp00.symm, Entails.of_eq hp10.symm]
  refine reaches_blr_call (rb := rL0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0000Atom.id 0x0000).atomAddr
      b14Win0000Atom.id + 0x120#64)
    (liftSubSymOk bug14MdpAtom.id b14Win0000Atom 0x0000
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [rL0, loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hlVt⟩
  have hsimd1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x25 := spF + 0x390#64, x26 := a.cxPtr,
               x27 := spF + 0x230#64, x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL1.sp_eq) (h1 := hlVt) (h19 := hcsL1.x19_eq) (h20 := hcsL1.x20_eq)
    (h25 := hcsL1.x25_eq) (h26 := hcsL1.x26_eq) (h27 := hcsL1.x27_eq) (h28 := hcsL1.x28_eq)
    (h29 := by rw [hcsL1.x29_eq]; dsimp only [rL0]; bv_omega)]
  sym_steps to 0x138; sym_step; sym_bind_regs rP0
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_blr_call (rb := rP0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0000Atom.id 0x0000).atomAddr
      b14Win0000Atom.id + 0x13c#64)
    (liftSubAtomOk bug14MdpAtom.id b14Win0000Atom 0x0000
      (sdeps.poll_load_session_ok (spF + 0x400#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [rP0, loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_368, hrn, hdvr_s, hdeser_b, by omega, by omega⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl) fun rP1 hcsP1 => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have hsimd2 : SimdV10To15Eq rb0 rP1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd1) hcsP1
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  rw [hload]; dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
  sep_rw [Entails.of_eq (split_bs360 ((spF + 0x400#64) + 8#64) htl360)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have htl40 : ((tail360.drop 8).take 40).length = 40 := by simp [htl360]
  have htl312 : (tail360.drop 48).length = 312 := by simp [htl360]
  sep_rw [Entails.of_eq (split_tail40_for_exit (spF + 0x410#64) htl40)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rP1
    { rP1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := spF + 0x400#64,
               x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64,
               x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsP1.sp_eq) (h19 := hcsP1.x19_eq) (h20 := hcsP1.x20_eq) (h21 := hcsP1.x21_eq)
    (h25 := hcsP1.x25_eq) (h26 := hcsP1.x26_eq) (h27 := hcsP1.x27_eq) (h28 := hcsP1.x28_eq)
    (h29 := hcsP1.x29_eq)]
  dsimp only [vecNoneNicheWord]
  sym_steps 3; sym_bind_regs r1e4
  have hsimd3 : SimdV10To15Eq rb0 r1e4 := simdV10To15Eq_upd hsimd2
  mdp_exit_to bug14MdpAtom.id ctx 0x01e4#64
  -- Step `b14Win01e4Atom` (`+0x01e4 -> +0x04b0`)
  mdp_split_uninit (spF + 8#64) [0xf0, 312, 32, 4, 0x1ac]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_nz, hfp_al, hfp_24⟩
  refine reaches_with_sub bug14MdpAtom b14Win01e4Atom 0x01e4 0 hmdp hno_ven b14Win01e4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1e4 hven1e4 => ?_
  have _ := hcode1e4; have _ := hven1e4 b14Win01e4Atom.id 0x28; have _ := hven1e4 b14Win01e4Atom.id 0x54
  sym_steps to 0x28
  have hmc_len : (tail360.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
    htl312
  have hmc_dst : (spF + 0xf8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : ((spF + 0x400#64) + 0x38#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win01e4Atom 0x01e4 (hmem_ok .full (tail360.drop 48)))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_bind_regs rPreD
  have hsimdPreD : SimdV10To15Eq rb0 rPreD := mdp_simd_after_call hsimd3 hcsMc
  mdp_drop_noop pl bug14MdpAtom.id ctx b14Win01e4Atom 0x01e4 rPreD spF (rem - 3328) 0x44#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPreD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rL1.x0,
              x24 := (-1#64 : BitVec 64), x25 := pl.atomAddr loadSessionFutVtAtom.id,
              x26 := a.cxPtr, x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h28 := hcsD.x28_eq)
    (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win01e4Atom 0x01e4 (hdealloc_ok rL1.x0 24 pa1 sa1))
  have hcsDe := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r4b0
  have hsimd4 : SimdV10To15Eq rb0 r4b0 := mdp_simd_after_call hsimdD hcsDe
  mdp_exit_to bug14MdpAtom.id ctx 0x04b0#64
  refine reaches_with_sub bug14MdpAtom b14Win04b0Atom 0x04b0 0 hmdp hno_ven b14Win04b0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode4b0 _ => ?_
  have _ := hcode4b0; sym_steps 3; sym_bind_regs r568
  have hsimd5 : SimdV10To15Eq rb0 r568 := simdV10To15Eq_upd hsimd4
  mdp_exit_to bug14MdpAtom.id ctx 0x0568#64
  have hfold_70 := fold_mdpArgsBlock_q pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_70
  simp only [leBytes128_append, leBytes128_quad64_hi, ptsTo32_pair16_split,
    BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hfold_70]
  mdp_forget [
    (a.futPtr, 16), (a.futPtr + 0x10#64, 16), (a.futPtr + 0x20#64, 16),
    (a.futPtr + 0x30#64, 16), (a.futPtr + 0x40#64, 16), (a.futPtr + 0x50#64, 16),
    (a.futPtr + 0x60#64, 16), (a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8),
    (spF + 0x230#64, 32), (spF + 0x250#64, 4), (spF + 0x400#64, 8),
    (spF + 0x408#64, 8), (spF + 0x410#64, 4), (spF + 0x414#64, 16),
    (spF + 0x424#64, 16), (spF + 0x434#64, 4)]
  refine reaches_forget_at (spF + 0xf8#64) 312 ?_ (hlen := htl312)
  refine reaches_forget_at (spF + 0x438#64) 312 ?_ (hlen := htl312)
  mdp_merge_uninit a.futPtr [16, 16, 16, 16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_merge_uninit (spF + 8#64) [0xf0, 312, 32, 4, 0x1ac, 8, 8, 4, 16, 16, 4, 312, 0x720]
  exact Reaches.mono_pre (by dsimp only [MdpSavedRegs]; sep_perm)
    (hcont hf_le r568 pa1 sa1 rfl rfl rfl rfl rfl rfl rfl hsimd5 (by omega) (by omega))

/-- Stage 1 (`+0x0000 -> +0x09c0`): `load_session = none` -> empty `SessionRecord` ->
`is_trusted_identity = true` -> `promote_matching_session = false` -> `dealloc(33)` ->
direct fallthrough to `+0x09c0` (version check removed in `Synthetic/Bug14`). -/
theorem b14_stage1_load_trust_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) {abortEnv Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug14Cst16Off20Atom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3328 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdeser_b : ∀ bs,
      dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false :
      synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
        some (false, [], none))
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots ≤ sa0)
    (hcont : 3328 ≤ rb0.sp.toNat → ∀ (r9c0 : MachineRegs) (pa2 sa2 : Nat),
      r9c0.sp = rb0.sp - 0xd00#64 → r9c0.x19 = a.futPtr → r9c0.x20 = a.pollSretPtr →
      r9c0.x22 = pl.atomAddr signedPreKeyStoreVtAtom.id → r9c0.x26 = a.cxPtr →
      r9c0.x27 = a.futPtr + 0x390#64 → r9c0.x28 = a.signedPreKeyStorePtr →
      r9c0.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r9c0 →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) ≤ pa2 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) ≤ sa2 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x09c0#64)
        (ctx ∗ regsOwn r9c0 ∗ StackBelow spF (rem - 3328) ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          MdpFutAtSpk pl a ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x398#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 0xbc8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug14MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage1a_load_ok m a sdeps hplR hno_ven hmc_sym hmc_code hmdp hrt hm hvt ha hsp0
      hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdeser_b hload (by omega) (by omega)
      fun hf_le r568 pa1 sa1 hr_sp hr_19 hr_20 hr_21 hr_26 hr_28 hr_29 hsimd1 hpa1 hsa1 => ?_)
  dsimp only; set spF := rb0.sp - 0xd00#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.1
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h400_48 : (spF + 0x400#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.2.2.2.2.2.2.1
  mdp_split_uninit (a.futPtr + 0xe0#64) [16, 16, 336]
  mdp_split_uninit (a.futPtr + 0x2c1#64)
    [7, 16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 7, 8, 8, 0x50,
     8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
     0x41, 1, 1, 0x2e5]
  mdp_split_uninit (spF + 8#64) [0x98, 8, 0x10, 8, 8, 8, 16, 8, 0x318, 48, 0x860]
  have hargs70_q := mdp_args70_pairs pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hargs70_q
  sep_rw [Entails.of_eq hargs70_q]
  refine reaches_mat_uninit (a.futPtr + 0x100#64) 336 (by sep_frame; exact Entails.rfl)
    fun tail336 htl336 => ?_
  refine mdp_with_rodata bug14MdpAtom.id b14Win0568Atom 0x0568 bug14Cst16Off20Atom (by decide) hcst20
    (by sep_frame; exact Entails.rfl) ?_
  rw [b14_cst16_off20_bytes_eq]
  refine reaches_pers_extract (mdp_vt_is_trusted hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_is_trusted_id (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug14MdpAtom b14Win0568Atom 0x0568 0 hmdp hno_ven b14Win0568Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode568 hven568 => ?_
  have _ := hcode568; have _ := hven568 b14Win0568Atom.id 0x124
  rw [regs_eq_of_fields r568
    { r568 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0xe0#64,
                x26 := a.cxPtr, x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21) (h26 := hr_26)
    (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x4c
  have hp2c8 := (ptsToU64_pair_eq (a.futPtr + 0x2c8#64) a.ctPtr a.remoteAddrPtr).symm
  have hq2e8 := ptsTo32_pair16_split (a.futPtr + 0x2e8#64)
    a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
    a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)
  have hq308 := ptsTo32_pair16_split (a.futPtr + 0x308#64)
    a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)
    a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  have hp2e8 := (ptsToU64_pair_eq (a.futPtr + 0x2e8#64)
    a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)).symm
  have hp2f8 := (ptsToU64_pair_eq (a.futPtr + 0x2f8#64)
    a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)).symm
  have hp308 := (ptsToU64_pair_eq (a.futPtr + 0x308#64)
    a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
  have hp318 := (ptsToU64_pair_eq (a.futPtr + 0x318#64)
    a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2e8 hq308 hp2c8 hp2e8 hp2f8 hp308 hp318
  simp only [leBytes128_append]
  sep_rw [Entails.of_eq hp2c8, Entails.of_eq hq2e8, Entails.of_eq hq308,
    Entails.of_eq hp2e8, Entails.of_eq hp2f8, Entails.of_eq hp308, Entails.of_eq hp318]
  have hl2d0 :
      (ptsToU64 (a.futPtr + 0x2d0#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (a.futPtr + 0x2e8#64) .full a.identityStorePtr) =
      ptsTo (a.futPtr + 0x2d0#64) .full
        (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) := by
    rw [ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hl2f0 :
      (ptsToU64 (a.futPtr + 0x2f0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x2f8#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x300#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x308#64) .full a.signedPreKeyStorePtr) =
      ptsTo (a.futPtr + 0x2f0#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) := by
    rw [ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hl310 := ptsToU64_pair_eq (a.futPtr + 0x310#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl310
  sep_rw [Entails.of_eq hl2d0]; sym_steps to 0x5c; sep_rw [Entails.of_eq hl2d0.symm]
  sym_steps to 0x64; sep_rw [Entails.of_eq hl2f0]; sym_steps to 0x68
  sep_rw [Entails.of_eq hl2f0.symm]; sym_steps to 0x74
  rw [show BitVec.truncate 64 (a.localAddrPtr ++ a.remoteAddrPtr) = a.remoteAddrPtr from BitVec.setWidth_append_eq_right]
  sym_steps to 0x7c; sep_rw [Entails.of_eq hl310]; sym_steps to 0x84
  rw [show BitVec.truncate 64 (a.preKeyStorePtr ++ pl.atomAddr identityStoreVtAtom.id) =
      pl.atomAddr identityStoreVtAtom.id from BitVec.setWidth_append_eq_right]
  sym_steps to 0x90; sep_rw [Entails.of_eq hl310.symm]
  sym_step; sym_bind_regs rT0
  have hsimdT0 : SimdV10To15Eq rb0 rT0 := simdV10To15Eq_upd hsimd1
  refine reaches_blr_call (rb := rT0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568).atomAddr
      b14Win0568Atom.id + 0x94#64)
    (liftSubSymOk bug14MdpAtom.id b14Win0568Atom 0x0568
      (sdeps.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 pa1 sa1))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [rT0, isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨htVt⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdT0 hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x26 := a.cxPtr, x27 := a.futPtr + 0x390#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := htVt) (h19 := hcsT1.x19_eq) (h20 := hcsT1.x20_eq)
    (h26 := hcsT1.x26_eq) (h27 := hcsT1.x27_eq) (h29 := hcsT1.x29_eq)]
  sym_steps to 0xa8; sym_step; sym_bind_regs rPT0
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R2, hpad7R2⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  refine reaches_blr_call (rb := rPT0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568).atomAddr
      b14Win0568Atom.id + 0xac#64)
    (liftSubAtomOk bug14MdpAtom.id b14Win0568Atom 0x0568
      (sdeps.poll_is_trusted_id_ok (spF + 0x400#64) rT1.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 .full dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [rPT0, isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_48, hid80, hrn, hdvr_p, by omega, by omega⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdT1) hcsT2
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R2]
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
  simp only [↓reduceIte, resultOkNeg2Word]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40T : List (BitVec 8) := 1#8 :: tail39
  have hbs40T : bs40T.length = 40 := by simp [bs40T, hl39]
  rw [show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega,
      show (spF + 0x400#64) + 9#64 = (spF + 0x408#64) + 1#64 by bv_omega]
  sep_rw [Entails.of_eq (join_bool_tail40 (spF + 0x408#64) 1#8 hl39)]
  have hsp40T := split_tail40_words5 (spF + 0x408#64) hbs40T
  rw [split_u64_1_4_2_1 (spF + 0x408#64) (word64OfBytesLE bs40T 0),
    ← ptsToU32_pair_u64 ((spF + 0x408#64) + 16#64) (word64OfBytesLE (bs40T.drop 16) 0)] at hsp40T
  have htrunc1 : (word64OfBytesLE bs40T 0).truncate 8 = 1#8 :=
    word64_cons_trunc8 1#8 (by omega : 7 ≤ tail39.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, htrunc1] at hsp40T
  sep_rw [Entails.of_eq hsp40T]
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpT_nz, hfpT_al, hfpT_32⟩
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x26 := a.cxPtr,
               x27 := a.futPtr + 0x390#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq)
    (h26 := hcsT2.x26_eq) (h27 := hcsT2.x27_eq) (h29 := hcsT2.x29_eq)]
  sym_steps to 0x108; sym_bind_regs rPreT
  have hsimdPreT : SimdV10To15Eq rb0 rPreT := simdV10To15Eq_upd hsimdT2
  mdp_drop_noop pl bug14MdpAtom.id ctx b14Win0568Atom 0x0568 rPreT spF (rem - 3328) 0x114#64
    hspF_al sdeps.fut_drop_noop_ok rDT hcsDT
  have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreT hcsDT
  rw [regs_eq_of_fields rDT
    { rDT with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := (-2#64 : BitVec 64),
               x26 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x28 := 1#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h21 := hcsDT.x21_eq) (h22 := hcsDT.x22_eq)
    (h26 := hcsDT.x26_eq) (h28 := by rw [hcsDT.x28_eq]; dsimp only [rPreT]; bv_omega)
    (h29 := hcsDT.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win0568Atom 0x0568 (hdealloc_ok rT1.x0 32 paT saT))
  have hcsDeT := ‹CalleeSavedPreserved _ _›
  have hs330 :
      ptsTo (a.futPtr + 0x330#64) .full
        (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) =
      (ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x338#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x340#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (a.futPtr + 0x348#64) .full a.identityStorePtr) := by
    rw [ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hs350 :
      ptsTo (a.futPtr + 0x350#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) =
      (ptsToU64 (a.futPtr + 0x350#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x358#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x368#64) .full a.signedPreKeyStorePtr) := by
    rw [ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hs370 := (ptsToU64_pair_eq (a.futPtr + 0x370#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  have hsp_d0 := (ptsToU64_pair_eq (spF + 0xd0#64) (a.futPtr + 0x390#64) a.pollSretPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs370 hsp_d0
  simp only [leBytes128_append, leBytes128_quad64_hi, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  sep_rw [Entails.of_eq hs330, Entails.of_eq hs350, Entails.of_eq hs370, Entails.of_eq hsp_d0]
  sym_steps 34; sym_bind_regs r800
  have hsimd800 : SimdV10To15Eq rb0 r800 := mdp_simd_after_call hsimdDT hcsDeT
  mdp_exit_to bug14MdpAtom.id ctx 0x0800#64
  refine reaches_apply_sub
    (pack_empty_sessionRecordRaw m.Block (a.futPtr + 0xe0#64)
      (by clear * - hfut_bnd; bv_omega) htl336)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_words5 (spF + 0x400#64)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0xc8#64, 8), (spF + 0xd8#64, 8), (spF + 0xe0#64, 8)]
  mdp_forget_u64s (a.futPtr + 0x2c8#64) [_, _, _, _, _, _, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x338#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x398#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x428#64) [_, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x490#64) [_, _, _, _]
  mdp_split_uninit (spF + 0x400#64) [16, 32]
  mdp_merge_uninit (spF + 0xd8#64) [8, 8, 0x318]
  mdp_merge_uninit (spF + 0x410#64) [32, 0x860]
  mdp_merge_uninit (a.futPtr + 0x398#64) [16, 0x50]
  mdp_merge_uninit (a.futPtr + 0x488#64) [8, 32, 0x41]
  -- Step `b14Win0800Atom` (`+0x0800 -> +0x08a8`), `b14Win08a8Atom`, `b14Win09a8Atom` (`-> +0x09c0`)
  refine reaches_with_sub bug14MdpAtom b14Win0800Atom 0x0800 0 hmdp hno_ven b14Win0800Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode800 hven800 => ?_
  have _ := hcode800
  have _ := hven800 b14Win0800Atom.id 0x34; have _ := hven800 b14Win0800Atom.id 0x54
  sym_steps to 0x34
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win0800Atom 0x0800
    (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paT saT))
  have hcsSer := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rSer
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨_, hser_ne, hser_bnd, hser_len⟩
  have hbk_len : pm.baseKey.serialize.length = 33 := publicKey_serialize_len pm.baseKey
  simp only [hbk_len, Nat.reduceEqDiff, ↓reduceIte]
  sym_steps 7
  have hpm_ver : pm.messageVersion.toNat < 2 ^ 63 := by
    have hv := pm.messageVersion.isLt; clear * - hv; omega
  have hpm_bk : pm.baseKey.serialize.length < 2 ^ 63 := by clear * - hbk_len; omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by clear * - hfut_bnd; bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have h16 := ha.1.2.2.2.2.1; clear * - h16 hfut_bnd; bv_omega
  have h400_16 : (spF + 0x400#64).toNat + 16 ≤ 2 ^ 64 := by clear * - h400_48; omega
  have hcall_p : synOpkProtocolOps.callPhys = 5500000 := rfl
  have hcall_s : synOpkProtocolOps.callSlots = 896 := rfl
  have hcall_stk : synOpkProtocolOps.callStack = 262144 := rfl
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win0800Atom 0x0800
    (pext.session_record_promote_matching_ok (spF + 0x400#64) (a.futPtr + 0xe0#64) rSer.x0 .full
      [] none pm.messageVersion.toNat pm.baseKey.serialize
      (paT - mallocPhysCost 33) (saT - mallocSlotsCost 33)))
  have hcsProm := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hprom_f : LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatch [] none
      pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], none) := hprom_false
  rw [hprom_f]; dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨pad7P, _, hpad7P⟩
  sym_steps 2; sym_bind_regs r8a8
  have hsimd8a8 : SimdV10To15Eq rb0 r8a8 :=
    mdp_simd_after_call (mdp_simd_after_call hsimd800 hcsSer) hcsProm
  mdp_exit_to bug14MdpAtom.id ctx 0x08a8#64
  refine reaches_with_sub bug14MdpAtom b14Win08a8Atom 0x08a8 0 hmdp hno_ven b14Win08a8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode8a8 _ => ?_
  have _ := hcode8a8; sym_steps 3; sym_bind_regs r9a8
  have hsimd9a8 : SimdV10To15Eq rb0 r9a8 := simdV10To15Eq_upd hsimd8a8
  mdp_exit_to bug14MdpAtom.id ctx 0x09a8#64
  refine reaches_with_sub bug14MdpAtom b14Win09a8Atom 0x09a8 0 hmdp hno_ven b14Win09a8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode9a8 hven9a8 => ?_
  have _ := hcode9a8; have _ := hven9a8 b14Win09a8Atom.id 0x14
  dsimp only [r9a8, r8a8]; rw [hser_len, hbk_len]
  refine reaches_forget_at rSer.x0 33 ?_ (hlen := hbk_len)
  sym_steps 5
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win09a8Atom 0x09a8 (hdealloc_ok rSer.x0 33 pa2 sa2))
  have hcsDe33 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs r9c0
  have hsimd9c0 : SimdV10To15Eq rb0 r9c0 := mdp_simd_after_call hsimd9a8 hcsDe33
  mdp_exit_to bug14MdpAtom.id ctx 0x09c0#64
  mdp_forget [(spF + 0xd0#64, 8), (spF + 0x400#64, 8), (spF + 0x408#64, 1)]
  refine reaches_forget_at (spF + 0x409#64) 7 ?_ (hlen := hpad7P)
  mdp_merge_uninit (spF + 0xc8#64) [8, 8, 0x328, 8, 1, 7, 0x880]
  sep_rw [Entails.of_eq hargs70_q.symm]
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm)
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [MdpFutAtSpk, MdpPpiEnv, ptsToU64, ptsToU8]
        rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]; sep_perm)
    (hcont hf_le r9c0 pa2 sa2 rfl rfl rfl rfl rfl rfl rfl rfl hsimd9c0
      (by clear * - hpa1 hpaT hpa2 hcall_p; omega)
      (by clear * - hsa1 hsaT hsa2 hcall_s; omega))

end BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey1
