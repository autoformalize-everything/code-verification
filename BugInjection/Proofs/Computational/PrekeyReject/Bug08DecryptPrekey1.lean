/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.MdpKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms -- proof-setup: allow-public-import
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
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1

/-!
# `Natural/Bug08` Drop Helpers & Stage 1 (`PrekeyReject.Bug08DecryptPrekey1`)

Stage 1 (`+0x0000 -> +0x0ec0`) and drop-glue wrappers for `Natural/Bug08`
(`natural-08-prekey-version-lt-bound`, `3312 = 0xcf0` B frame).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey1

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
  MdpArgs simdV10To15Eq_upd split_tail40_for_exit forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock reaches_forget_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpFutureInitOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  split_tail40_words5 split_u64_1_4_2_1 ptsToU32_pair_u64
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  MdpArgsValid80 MdpPpiEnv MdpFutAtSpk bv8_le2_cases mdp_drop_spe_val_ok mdp_with_rodata
  mdp_simd_after_call mdp_vt_load_session mdp_vt_is_trusted cliAddressOwn_split_ref
  cliAddressOwn_of_ref publicKey_serialize_len split_bs360 fold_mdpArgsBlock_q leBytes128_append
  leBytes128_quad64_hi word128_quad64_0 readSlice32_quad64 ptsTo32_pair16_split word64_cons_trunc8
  join_bool_tail40 repack_pksm_own mdp_args70_pairs pack_empty_sessionRecordRaw
  reaches_forget_poll48_words5
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms (
  bug08MdpAtom bug08DropSpeAtom bug08DropSpeId bug08DropSpeJtAtom bug08DropPpiAtom
  bug08Cst16Off20Atom bug08Cst16Off30Atom bug08Lanon89Atom
  b08Win0000Atom b08Win0000Atom_ok b08Win01e8Atom b08Win01e8Atom_ok
  b08Win04b4Atom b08Win04b4Atom_ok b08Win056cAtom b08Win056cAtom_ok
  b08Win0800Atom b08Win0800Atom_ok b08Win08bcAtom b08Win08bcAtom_ok
  b08Win0994Atom b08Win0994Atom_ok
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

/-! ## 1. `Bug08` Drop-Glue & `.rodata` Lemmas -/

@[expose] def bug08DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug08DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug08DropSpeJtAtom.id 0)
    ] }

theorem bug08DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug08DropSpeRemap bug08DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug08DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug08DropSpeRemap bug08DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

theorem b08_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (futPtr : BitVec 64) (dq : Dfrac) (state : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded bug08DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug08DropPpiAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec futPtr dq state) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]; sym_open_inv as ⟨hx0, hst⟩; subst hx0
  rcases bv8_le2_cases hst with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

theorem b08_drop_spe_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded bug08DropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded bug08DropSpeJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug08DropSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed) :=
  mdp_drop_spe_val_ok m bug08DropSpeAtom bug08DropSpeJtAtom bug08DropSpeRemap
    (by decide) rfl (by decide) bug08DropSpeAtom_twin_ok bug08DropSpeJtAtom_twin_ok
    selfPtr rv pa sa hplR hno_ven hrt hm hcode hjt

theorem b08_cst16_off20_bytes_eq :
    bug08Cst16Off20Atom.bytes = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide

theorem b08_cst16_off30_bytes_eq :
    bug08Cst16Off30Atom.bytes = leBytes64 0x8000000000000018#64 ++ leBytes64 21#64 := by decide

theorem b08_lanon89_bytes_len : bug08Lanon89Atom.bytes.length = 21 := by decide

/-! ## 2. Stage 1 (`+0x0000 -> +0x0ec0`): `load_session`, `is_trusted`, `promote_matching`, v3 -/

/-- Stage 1a (`+0x0000 -> +0x056c`): prologue (`3312 = 0xcf0` B), `load_session = none`,
drop/dealloc `load_session` future, and branch to `+0x056c`. -/
private theorem b08_stage1a_load_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3312 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser_b : ∀ bs,
      dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots ≤ sa0)
    (hcont : 3312 ≤ rb0.sp.toNat → ∀ (r56c : MachineRegs) (pa1 sa1 : Nat),
      r56c.sp = rb0.sp - 0xcf0#64 → r56c.x19 = a.futPtr → r56c.x20 = a.pollSretPtr →
      r56c.x21 = a.futPtr + 0xe0#64 → r56c.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r56c.x28 = a.cxPtr → r56c.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r56c →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys) ≤ pa1 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots) ≤ sa1 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x056c#64)
        (ctx ∗ regsOwn r56c ∗ StackBelow spF (rem - 3312) ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0xc78 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug08MdpAtom.id)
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
  have hf_le : 3312 ≤ rb0.sp.toNat := by omega
  have hstack_sp : StackBelow rb0.sp rem ⊢
      StackBelow (rb0.sp - 0xcf0#64) (rem - 3312) ∗ ptsToUninit (rb0.sp - 0xcf0#64) 3312 := by
    conv_lhs =>
      rw [show rem = (rem - 3312) + 3312 by omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 3312) (frame := 3312) hf_le]
    exact Entails.rfl
  refine reaches_apply_sub hstack_sp (by sep_frame; exact Entails.rfl) ?_
  let spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_368 : (spF + 0x3f0#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  dsimp only [MdpFutureInitOwn]
  have hinit_q := (fold_mdpArgsBlock_q pl a.futPtr a).symm
  dsimp only [MdpArgsBlock] at hinit_q
  sep_rw [Entails.of_eq hinit_q]
  mdp_split_uninit (a.futPtr + 0x70#64) [32, 32, 32, 16, 0x170, 0x70]
  mdp_split_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_split_uninit spF [8, 0x3e8, 368, 0x720, 112]
  rw [show spF + 0xc80#64 = rb0.sp - 0x70#64 by dsimp only [spF]; bv_omega]
  mdp_split_uninit (rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16]
  refine reaches_pers_extract (mdp_vt_load_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  rw [show pl.atomAddr bug08MdpAtom.id = pl.atomAddr bug08MdpAtom.id + 0#64 by bv_omega]
  refine reaches_with_sub bug08MdpAtom b08Win0000Atom 0x0000 0 hmdp hno_ven b08Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2)]
  sym_steps to 0x24
  rw [show (rb0.sp - 112#64) - 0xc80#64 = spF by dsimp only [spF]; bv_omega]
  have hq00 := (ptsTo32_pair16_split a.futPtr a.ctPtr a.remoteAddrPtr
    a.localAddrPtr a.sessionStorePtr).symm
  have hq20 := (ptsTo32_pair16_split (a.futPtr + 0x20#64)
    (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr).symm
  have hq40 := (ptsTo32_pair16_split (a.futPtr + 0x40#64)
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq00 hq20 hq40
  sep_rw [Entails.of_eq hq00]
  sym_steps to 0xf4
  sep_rw [Entails.of_eq hq00.symm, Entails.of_eq hq20, Entails.of_eq hq40]
  have hp00 := (ptsToU64_pair_eq a.futPtr a.ctPtr a.remoteAddrPtr).symm
  have hp10 := (ptsToU64_pair_eq (a.futPtr + 0x10#64) a.localAddrPtr a.sessionStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp00 hp10
  sep_rw [Entails.of_eq hp00, Entails.of_eq hp10]
  sym_steps to 0x114
  rw [show BitVec.truncate 64 (a.identityStorePtr ++ pl.atomAddr sessionStoreVtAtom.id) =
      pl.atomAddr sessionStoreVtAtom.id from BitVec.setWidth_append_eq_right]
  sym_steps to 0x11c
  sym_step; sym_bind_regs rL0
  have hsimd0 : SimdV10To15Eq rb0 rL0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  sep_rw [Entails.of_eq hq20.symm, Entails.of_eq hq40.symm,
    Entails.of_eq hp00.symm, Entails.of_eq hp10.symm]
  refine reaches_blr_call (rb := rL0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0000Atom.id 0x0000).atomAddr
      b08Win0000Atom.id + 0x120#64)
    (liftSubSymOk bug08MdpAtom.id b08Win0000Atom 0x0000
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [rL0, loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hlVt⟩
  have hsimd1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x26 := spF + 0x380#64, x27 := spF + 0x220#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL1.sp_eq) (h1 := hlVt) (h19 := hcsL1.x19_eq) (h20 := hcsL1.x20_eq)
    (h26 := hcsL1.x26_eq) (h27 := hcsL1.x27_eq) (h28 := hcsL1.x28_eq)
    (h29 := by rw [hcsL1.x29_eq]; dsimp only [rL0]; bv_omega)]
  sym_steps to 0x138; sym_step; sym_bind_regs rP0
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_blr_call (rb := rP0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win0000Atom.id 0x0000).atomAddr
      b08Win0000Atom.id + 0x13c#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win0000Atom 0x0000
      (sdeps.poll_load_session_ok (spF + 0x3f0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [rP0, loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_368, hrn, hdvr_s, hdeser_b, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP1 hcsP1 => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have hsimd2 : SimdV10To15Eq rb0 rP1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd1) hcsP1
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  rw [hload]; dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
  sep_rw [Entails.of_eq (split_bs360 ((spF + 0x3f0#64) + 8#64) htl360)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have htl40 : ((tail360.drop 8).take 40).length = 40 := by simp [htl360]
  have htl312 : (tail360.drop 48).length = 312 := by simp [htl360]
  sep_rw [Entails.of_eq (split_tail40_for_exit (spF + 0x400#64) htl40)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rP1
    { rP1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := spF + 0x3f0#64,
               x26 := spF + 0x380#64, x27 := spF + 0x220#64, x28 := a.cxPtr,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsP1.sp_eq) (h19 := hcsP1.x19_eq) (h20 := hcsP1.x20_eq) (h21 := hcsP1.x21_eq)
    (h26 := hcsP1.x26_eq) (h27 := hcsP1.x27_eq) (h28 := hcsP1.x28_eq) (h29 := hcsP1.x29_eq)]
  dsimp only [vecNoneNicheWord]
  sym_steps 3; sym_bind_regs r1e8
  have hsimd3 : SimdV10To15Eq rb0 r1e8 := simdV10To15Eq_upd hsimd2
  mdp_exit_to bug08MdpAtom.id ctx 0x01e8#64
  mdp_split_uninit (spF + 8#64) [0xe0, 312, 32, 4, 0x1ac]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_nz, hfp_al, hfp_24⟩
  refine reaches_with_sub bug08MdpAtom b08Win01e8Atom 0x01e8 0 hmdp hno_ven b08Win01e8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1e8 hven1e8 => ?_
  have _ := hcode1e8
  have _ := hven1e8 b08Win01e8Atom.id 0x28; have _ := hven1e8 b08Win01e8Atom.id 0x54
  sym_steps to 0x28
  have hmc_len : (tail360.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
    htl312
  have hmc_dst : (spF + 0xe8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤
      2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc_src : ((spF + 0x3f0#64) + 0x38#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win01e8Atom 0x01e8 (hmem_ok .full (tail360.drop 48)))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_bind_regs rPreD
  have hsimdPreD : SimdV10To15Eq rb0 rPreD := mdp_simd_after_call hsimd3 hcsMc
  have hfold_70 := fold_mdpArgsBlock_q pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_70
  have hfold_saved :
      (ptsTo (rb0.sp - 0x70#64) .full
          (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x10#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x20#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x30#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x40#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x50#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x60#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 := rfl
  mdp_drop_noop pl bug08MdpAtom.id ctx b08Win01e8Atom 0x01e8 rPreD spF (rem - 3312) 0x44#64
    hspF_al sdeps.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPreD hcsD
  rw [regs_eq_of_fields rD
    { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rL1.x0,
              x24 := pl.atomAddr loadSessionFutVtAtom.id, x25 := (-1#64 : BitVec 64),
              x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h28 := hcsD.x28_eq)
    (h29 := hcsD.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win01e8Atom 0x01e8 (hdealloc_ok rL1.x0 24 pa1 sa1))
  have hcsDe := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r4b4
  have hsimd4 : SimdV10To15Eq rb0 r4b4 := mdp_simd_after_call hsimdD hcsDe
  mdp_exit_to bug08MdpAtom.id ctx 0x04b4#64
  refine reaches_with_sub bug08MdpAtom b08Win04b4Atom 0x04b4 0 hmdp hno_ven b08Win04b4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode4b4 _ => ?_
  have _ := hcode4b4
  sym_steps 3; sym_bind_regs r56c
  have hsimd5 : SimdV10To15Eq rb0 r56c := simdV10To15Eq_upd hsimd4
  mdp_exit_to bug08MdpAtom.id ctx 0x056c#64
  simp only [leBytes128_append, leBytes128_quad64_hi, ptsTo32_pair16_split,
    BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hfold_70, Entails.of_eq hfold_saved]
  mdp_forget [
    (a.futPtr, 16), (a.futPtr + 0x10#64, 16), (a.futPtr + 0x20#64, 16), (a.futPtr + 0x30#64, 16),
    (a.futPtr + 0x40#64, 16), (a.futPtr + 0x50#64, 16), (a.futPtr + 0x60#64, 16),
    (a.futPtr + 0x2c8#64, 8), (a.futPtr + 0x2d0#64, 8),
    (spF + 0x220#64, 32), (spF + 0x240#64, 4), (spF + 0x3f0#64, 8), (spF + 0x3f8#64, 8),
    (spF + 0x400#64, 4), (spF + 0x404#64, 16), (spF + 0x414#64, 16), (spF + 0x424#64, 4)
  ]
  refine reaches_forget_at (spF + 0xe8#64) 312 ?_ (hlen := htl312)
  refine reaches_forget_at (spF + 0x428#64) 312 ?_ (hlen := htl312)
  mdp_merge_uninit a.futPtr [16, 16, 16, 16, 16, 16, 16]
  mdp_merge_uninit (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  mdp_merge_uninit (spF + 8#64) [0xe0, 312, 32, 4, 0x1ac, 8, 8, 4, 16, 16, 4, 312, 0x720]
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU8]; sep_perm)
    (hcont hf_le r56c pa1 sa1 rfl rfl rfl rfl rfl rfl rfl hsimd5 (by omega) (by omega))

/-- Stage 1c (`+0x0800 -> +0x0ec0`): `PublicKey::serialize`, `promote_matching = false`,
`dealloc(33)`, and mutated `cmp w9, #3; b.hs +0x0ec0` taken for `pm.messageVersion = 3#8`. -/
private theorem b08_stage1c_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    {rb0 r800 : MachineRegs} {rem paT saT : Nat} {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + synOpkProtocolOps.callStack ≤ rem)
    (hver_eq3 : pm.messageVersion = 3#8)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false :
      synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
        some (false, [], none))
    (hpaT : mallocPhysCost 33 + synOpkProtocolOps.callPhys ≤ paT)
    (hsaT : mallocSlotsCost 33 + synOpkProtocolOps.callSlots ≤ saT)
    (hr_sp : r800.sp = rb0.sp - 0xcf0#64) (hr_8 : r800.x8 = a.kyberPreKeyStorePtr)
    (hr_9 : r800.x9 = a.ctPtr) (hr_10 : r800.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id)
    (hr_11 : r800.x11 = a.preKeyStorePtr) (hr_12 : r800.x12 = a.remoteAddrPtr)
    (hr_13 : r800.x13 = pl.atomAddr preKeyStoreVtAtom.id) (hr_14 : r800.x14 = a.localAddrPtr)
    (hr_15 : r800.x15 = a.identityStorePtr)
    (hr_16 : r800.x16 = pl.atomAddr identityStoreVtAtom.id) (hr_19 : r800.x19 = a.futPtr)
    (hr_20 : r800.x20 = a.pollSretPtr) (hr_22 : r800.x22 = a.signedPreKeyStorePtr)
    (hr_23 : r800.x23 = a.futPtr + 0xe0#64)
    (hr_24 : r800.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hr_27 : r800.x27 = a.futPtr + 0x398#64) (hr_28 : r800.x28 = a.cxPtr)
    (hr_29 : r800.x29 = rb0.sp - 0x60#64) (hsimd800 : SimdV10To15Eq rb0 r800)
    (hcont : ∀ (rEc0 : MachineRegs) (pa2 sa2 : Nat),
      rEc0.sp = rb0.sp - 0xcf0#64 → rEc0.x8 = a.ctPtr → rEc0.x19 = a.futPtr →
      rEc0.x20 = a.pollSretPtr → rEc0.x22 = a.signedPreKeyStorePtr →
      rEc0.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      rEc0.x25 = a.futPtr + 0x4f2#64 → rEc0.x27 = a.futPtr + 0x398#64 →
      rEc0.x28 = a.cxPtr → rEc0.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rEc0 →
      paT - (mallocPhysCost 33 + synOpkProtocolOps.callPhys) ≤ pa2 →
      saT - (mallocSlotsCost 33 + synOpkProtocolOps.callSlots) ≤ sa2 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0ec0#64)
        (ctx ∗ regsOwn rEc0 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToU64 (a.futPtr + 0x3f8#64) .full a.kyberPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0x400#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0x408#64) .full a.preKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0x410#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0x418#64) .full a.identityStorePtr ∗
          ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
          ptsToU64 (a.futPtr + 0x470#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 0x478#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x480#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0x3f0#64) 16 ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0800#64)
      (ctx ∗ regsOwn r800 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x3f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x400#64) 8 ∗
        ptsToUninit (a.futPtr + 0x408#64) 8 ∗ ptsToUninit (a.futPtr + 0x410#64) 8 ∗
        ptsToUninit (a.futPtr + 0x418#64) 8 ∗ ptsToUninit (a.futPtr + 0x420#64) 8 ∗
        ptsToUninit (a.futPtr + 0x468#64) 8 ∗ ptsToUninit (a.futPtr + 0x470#64) 8 ∗
        ptsToUninit (a.futPtr + 0x478#64) 8 ∗ ptsToUninit (a.futPtr + 0x480#64) 8 ∗
        ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗
        ptsToUninit (spF + 0x90#64) 8 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToUninit (spF + 0x3f0#64) 16 ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        m.Heap paT saT ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  refine reaches_with_sub bug08MdpAtom b08Win0800Atom 0x0800 0 hmdp hno_ven b08Win0800Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode800 hven800 => ?_
  have _ := hcode800
  have _ := hven800 b08Win0800Atom.id 0x34; have _ := hven800 b08Win0800Atom.id 0x54
  rw [regs_eq_of_fields r800
    { r800 with sp := spF, x8 := a.kyberPreKeyStorePtr, x9 := a.ctPtr,
                x10 := pl.atomAddr kyberPreKeyStoreVtAtom.id, x11 := a.preKeyStorePtr,
                x12 := a.remoteAddrPtr, x13 := pl.atomAddr preKeyStoreVtAtom.id,
                x14 := a.localAddrPtr, x15 := a.identityStorePtr,
                x16 := pl.atomAddr identityStoreVtAtom.id, x19 := a.futPtr,
                x20 := a.pollSretPtr, x22 := a.signedPreKeyStorePtr,
                x23 := a.futPtr + 0xe0#64, x24 := pl.atomAddr signedPreKeyStoreVtAtom.id,
                x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h8 := hr_8) (h9 := hr_9) (h10 := hr_10) (h11 := hr_11) (h12 := hr_12)
    (h13 := hr_13) (h14 := hr_14) (h15 := hr_15) (h16 := hr_16) (h19 := hr_19) (h20 := hr_20)
    (h22 := hr_22) (h23 := hr_23) (h24 := hr_24) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x34
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0800Atom 0x0800
    (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paT saT))
  have hcsSer := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rSer
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨_, hser_ne, hser_bnd, hser_len⟩
  have hbk_len : pm.baseKey.serialize.length = 33 := publicKey_serialize_len pm.baseKey
  simp only [hbk_len, Nat.reduceEqDiff, ↓reduceIte]
  sym_steps 7
  have hpm_ver : pm.messageVersion.toNat < 2 ^ 63 := by have := pm.messageVersion.isLt; omega
  have hpm_bk : pm.baseKey.serialize.length < 2 ^ 63 := by omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.1.2.2.2.2.1; bv_omega
  have h3f0_16 : (spF + 0x3f0#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hcall_p : synOpkProtocolOps.callPhys = 5500000 := rfl
  have hcall_s : synOpkProtocolOps.callSlots = 896 := rfl
  have hcall_stk : synOpkProtocolOps.callStack = 262144 := rfl
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0800Atom 0x0800
    (pext.session_record_promote_matching_ok (spF + 0x3f0#64) (a.futPtr + 0xe0#64) rSer.x0 .full
      [] none pm.messageVersion.toNat pm.baseKey.serialize
      (paT - mallocPhysCost 33) (saT - mallocSlotsCost 33)))
  have hcsProm := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hprom_f : LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatch [] none
      pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], none) := hprom_false
  rw [hprom_f]; dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨pad7P, _, hpad7P⟩
  sym_steps 3; sym_bind_regs r8bc
  have hsimd8bc : SimdV10To15Eq rb0 r8bc :=
    mdp_simd_after_call (mdp_simd_after_call hsimd800 hcsSer) hcsProm
  mdp_exit_to bug08MdpAtom.id ctx 0x08bc#64
  refine reaches_with_sub bug08MdpAtom b08Win08bcAtom 0x08bc 0 hmdp hno_ven b08Win08bcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode8bc _ => ?_
  have _ := hcode8bc; sym_steps 2; sym_bind_regs r9b8
  have hsimd9b8 : SimdV10To15Eq rb0 r9b8 := simdV10To15Eq_upd hsimd8bc
  mdp_exit_to bug08MdpAtom.id ctx 0x09b8#64
  refine reaches_with_sub bug08MdpAtom b08Win0994Atom 0x0994 0x24 hmdp hno_ven b08Win0994Atom_ok
    rfl (by sep_frame; exact Entails.rfl) fun hcode994 hven994 => ?_
  have _ := hcode994; have _ := hven994 b08Win0994Atom.id 0x38
  dsimp only [r9b8, r8bc]; rw [hser_len, hbk_len]
  refine reaches_forget_at rSer.x0 33 ?_ (hlen := hbk_len)
  sym_steps 5
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win0994Atom 0x0994 (hdealloc_ok rSer.x0 33 pa2 sa2))
  have hcsDe33 := ‹CalleeSavedPreserved _ _›
  rw [hver_eq3]; sym_steps 4; sym_bind_regs rEc0
  have hsimdEc0 : SimdV10To15Eq rb0 rEc0 := mdp_simd_after_call hsimd9b8 hcsDe33
  mdp_exit_to bug08MdpAtom.id ctx 0x0ec0#64
  mdp_forget [(spF + 0x3f0#64, 8), (spF + 0x3f8#64, 1)]
  refine reaches_forget_at (spF + 0x3f9#64) 7 ?_ (hlen := hpad7P)
  mdp_merge_uninit (spF + 0x3f0#64) [8, 1, 7]
  exact Reaches.mono_pre
    (by rw [hver_eq3]; dsimp only [ptsToU64, ptsToU8]
        rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]; sep_perm)
    (hcont rEc0 pa2 sa2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdEc0 (by omega) (by omega))

/-- Stage 1 (`+0x0000 -> +0x0ec0`): `load_session = none` -> empty `SessionRecord` ->
`is_trusted_identity = true` -> `promote_matching_session = false` -> `dealloc(33)` ->
mutated `cmp w9, #3; b.hs +0x0ec0` TAKEN for `pm.messageVersion = 3#8`. -/
theorem b08_stage1_load_trust_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hmdp : ctx ⊢ CodeAtomLoaded bug08MdpAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug08Cst16Off20Atom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : MdpArgsValid80 a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3312 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdeser_b : ∀ bs,
      dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hver_eq3 : pm.messageVersion = 3#8)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false :
      synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
        some (false, [], none))
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots ≤ sa0)
    (hcont : 3312 ≤ rb0.sp.toNat → ∀ (rEc0 : MachineRegs) (pa2 sa2 : Nat) (wB0 wD0 : BitVec 64),
      rEc0.sp = rb0.sp - 0xcf0#64 → rEc0.x8 = a.ctPtr → rEc0.x19 = a.futPtr →
      rEc0.x20 = a.pollSretPtr → rEc0.x22 = a.signedPreKeyStorePtr →
      rEc0.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      rEc0.x25 = a.futPtr + 0x4f2#64 → rEc0.x27 = a.futPtr + 0x398#64 →
      rEc0.x28 = a.cxPtr → rEc0.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rEc0 →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) ≤ pa2 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) ≤ sa2 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug08MdpAtom.id + 0x0ec0#64)
        (ctx ∗ regsOwn rEc0 ∗ StackBelow spF (rem - 3312) ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          MdpFutAtSpk pl a ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x88 ∗
          ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToU64 (spF + 0xb0#64) .full wB0 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug08MdpAtom.id)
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
    (b08_stage1a_load_ok m a sdeps hplR hno_ven hmc_sym hmc_code hmdp hrt hm hvt ha hsp0
      hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdeser_b hload (by omega) (by omega)
      fun hf_le r56c pa1 sa1 hr_sp hr_19 hr_20 hr_21 hr_26 hr_28 hr_29 hsimd1 hpa1 hsa1 => ?_)
  dsimp only
  let spF := rb0.sp - 0xcf0#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.1
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.2.2.2.2.2.2.1
  mdp_split_uninit (a.futPtr + 0xe0#64) [16, 16, 0x150]
  mdp_split_uninit (a.futPtr + 0x2c1#64)
    [7, 16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 7, 8, 8, 0x50,
     8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0x41, 1, 1, 0x2e5]
  mdp_split_uninit (spF + 8#64) [0x88, 8, 0x10, 16, 16, 16, 0x318, 48, 0x860]
  have hargs70_q := mdp_args70_pairs pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hargs70_q
  sep_rw [Entails.of_eq hargs70_q]
  refine reaches_mat_uninit (a.futPtr + 0x100#64) 336 (by sep_frame; exact Entails.rfl)
    fun tail336 htl336 => ?_
  refine mdp_with_rodata bug08MdpAtom.id b08Win056cAtom 0x056c bug08Cst16Off20Atom (by decide)
    hcst20 (by sep_frame; exact Entails.rfl) ?_
  rw [b08_cst16_off20_bytes_eq]
  refine reaches_pers_extract (mdp_vt_is_trusted hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_is_trusted_id (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug08MdpAtom b08Win056cAtom 0x056c 0 hmdp hno_ven b08Win056cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode56c hven56c => ?_
  have _ := hcode56c; have _ := hven56c b08Win056cAtom.id 0x120
  rw [regs_eq_of_fields r56c
    { r56c with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0xe0#64,
                x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21) (h26 := hr_26)
    (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x50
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
  sep_rw [Entails.of_eq hl2d0]; sym_steps to 0x60; sep_rw [Entails.of_eq hl2d0.symm]
  sym_steps to 0x68; sep_rw [Entails.of_eq hl2f0]; sym_steps to 0x6c
  sep_rw [Entails.of_eq hl2f0.symm]; sym_steps to 0x7c
  rw [show BitVec.truncate 64 (a.localAddrPtr ++ a.remoteAddrPtr) = a.remoteAddrPtr from BitVec.setWidth_append_eq_right]
  sym_steps to 0x80; sep_rw [Entails.of_eq hl310]; sym_steps to 0x88
  rw [show BitVec.truncate 64 (a.preKeyStorePtr ++ pl.atomAddr identityStoreVtAtom.id) =
      pl.atomAddr identityStoreVtAtom.id from BitVec.setWidth_append_eq_right]
  sym_steps to 0x94; sep_rw [Entails.of_eq hl310.symm]
  sym_step; sym_bind_regs rT0
  have hsimdT0 : SimdV10To15Eq rb0 rT0 := simdV10To15Eq_upd hsimd1
  refine reaches_blr_call (rb := rT0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win056cAtom.id 0x056c).atomAddr
      b08Win056cAtom.id + 0x98#64)
    (liftSubSymOk bug08MdpAtom.id b08Win056cAtom 0x056c
      (sdeps.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 pa1 sa1))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [rT0, isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨htVt⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdT0 hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x26 := spF + 0x380#64,
               x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := htVt) (h19 := hcsT1.x19_eq) (h20 := hcsT1.x20_eq)
    (h21 := hcsT1.x21_eq) (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq) (h29 := hcsT1.x29_eq)]
  sym_steps to 0xac; sym_step; sym_bind_regs rPT0
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R2, hpad7R2⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  refine reaches_blr_call (rb := rPT0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug08MdpAtom.id b08Win056cAtom.id 0x056c).atomAddr
      b08Win056cAtom.id + 0xb0#64)
    (liftSubAtomOk bug08MdpAtom.id b08Win056cAtom 0x056c
      (sdeps.poll_is_trusted_id_ok (spF + 0x3f0#64) rT1.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 .full dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [rPT0, isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hid80, hrn, hdvr_p, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdT1) hcsT2
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R2]
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
  simp only [↓reduceIte, resultOkNeg2Word]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40T : List (BitVec 8) := 1#8 :: tail39
  have hbs40T : bs40T.length = 40 := by simp [bs40T, hl39]
  rw [show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega,
    show (spF + 0x3f0#64) + 9#64 = (spF + 0x3f8#64) + 1#64 by bv_omega]
  sep_rw [Entails.of_eq (join_bool_tail40 (spF + 0x3f8#64) 1#8 hl39)]
  have hsp40T := split_tail40_words5 (spF + 0x3f8#64) hbs40T
  rw [split_u64_1_4_2_1 (spF + 0x3f8#64) (word64OfBytesLE bs40T 0),
    ← ptsToU32_pair_u64 ((spF + 0x3f8#64) + 16#64) (word64OfBytesLE (bs40T.drop 16) 0)] at hsp40T
  have htrunc1 : (word64OfBytesLE bs40T 0).truncate 8 = 1#8 :=
    word64_cons_trunc8 1#8 (by omega : 7 ≤ tail39.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, htrunc1] at hsp40T
  sep_rw [Entails.of_eq hsp40T]
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpT_nz, hfpT_al, hfpT_32⟩
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64,
               x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq) (h21 := hcsT2.x21_eq)
    (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq) (h29 := hcsT2.x29_eq)]
  sym_steps to 0x104; sym_bind_regs rPreT
  have hsimdPreT : SimdV10To15Eq rb0 rPreT := simdV10To15Eq_upd hsimdT2
  let wA8_t : BitVec 64 := ((word64OfBytesLE (bs40T.drop 16) 0 >>> 32).truncate 32).zeroExtend 64
  let wB0_t : BitVec 64 := word64OfBytesLE (bs40T.drop 32) 0
  let wD0_t : BitVec 64 := ((word64OfBytesLE (bs40T.drop 16) 0).truncate 32).zeroExtend 64
  mdp_drop_noop pl bug08MdpAtom.id ctx b08Win056cAtom 0x056c rPreT spF (rem - 3312) 0x110#64
    hspF_al sdeps.fut_drop_noop_ok rDT hcsDT
  have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreT hcsDT
  rw [regs_eq_of_fields rDT
    { rDT with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := (-2#64 : BitVec 64),
               x23 := 1#64, x24 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h21 := hcsDT.x21_eq) (h22 := hcsDT.x22_eq)
    (h23 := by rw [hcsDT.x23_eq]; dsimp only [rPreT]; bv_omega) (h24 := hcsDT.x24_eq)
    (h29 := hcsDT.x29_eq)]
  sym_steps 4
  sym_call (liftSubSymOk bug08MdpAtom.id b08Win056cAtom 0x056c (hdealloc_ok rT1.x0 32 paT saT))
  have hcsDeT := ‹CalleeSavedPreserved _ _›
  simp only [leBytes128_append, leBytes128_quad64_hi,
    show BitVec.truncate 8 0#64 = 0#8 from rfl]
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
  have hsp_a8 := (ptsToU64_pair_eq (spF + 0xa8#64) wA8_t wB0_t).symm
  have hsp_b8 := (ptsToU64_pair_eq (spF + 0xb8#64) (a.futPtr + 0x390#64) a.cxPtr).symm
  have hsp_c8 := (ptsToU64_pair_eq (spF + 0xc8#64) a.pollSretPtr wD0_t).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs370 hsp_a8 hsp_b8 hsp_c8
  sep_rw [Entails.of_eq hs330, Entails.of_eq hs350, Entails.of_eq hs370,
    Entails.of_eq hsp_a8, Entails.of_eq hsp_b8, Entails.of_eq hsp_c8]
  sym_steps 33; sym_bind_regs r800
  have hsimd800 : SimdV10To15Eq rb0 r800 := mdp_simd_after_call hsimdDT hcsDeT
  mdp_exit_to bug08MdpAtom.id ctx 0x0800#64
  have hpack_sr := pack_empty_sessionRecordRaw m.Block (a.futPtr + 0xe0#64) (by bv_omega) htl336
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_sr
  refine reaches_apply_sub hpack_sr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_words5 (spF + 0x3f0#64)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (a.futPtr + 0x2c8#64) [_, _, _, _, _, _, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x338#64) [_, _, _, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x398#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x428#64) [_, _, _, _, _, _, _, _]
  mdp_forget_u64s (a.futPtr + 0x490#64) [_, _, _, _]
  mdp_split_uninit (spF + 0x3f0#64) [16, 32]
  mdp_merge_uninit (spF + 0x400#64) [32, 0x860]
  mdp_merge_uninit (a.futPtr + 0x398#64) [16, 0x50]
  mdp_merge_uninit (a.futPtr + 0x488#64) [8, 32, 0x41]
  refine Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
    (b08_stage1c_promote_ok m a pext (rb0 := rb0) (r800 := r800) (rem := rem - 3312)
      (paT := paT) (saT := saT) (dqCt := dqCt) (pm := pm)
      hplR hno_ven hmdp hrt hm ha hsp0 hf_le (by omega) hver_eq3 hprom_bnd hprom_false
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsimd800
      fun rEc0 pa2 sa2 hspE hx8E hx19E hx20E hx22E hx24E hx25E hx27E hx28E hx29E hsimdE hpa2 hsa2 => ?_)
  dsimp only
  sep_rw [Entails.of_eq hargs70_q.symm]
  mdp_merge_uninit (spF + 0xd8#64) [0x318, 16, 0x880]
  refine reaches_apply_sub (repack_pksm_own hct_248 hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [MdpFutAtSpk, MdpPpiEnv, ptsToU64, ptsToU8]
        rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]; sep_perm)
    (hcont hf_le rEc0 pa2 sa2 wB0_t wD0_t hspE hx8E hx19E hx20E hx22E hx24E hx25E hx27E hx28E hx29E
      hsimdE (by omega) (by omega))

end BugInjection.Proofs.Computational.PrekeyReject.Bug08DecryptPrekey1
