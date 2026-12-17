/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool2
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import ProofLib.ABI.FrameAuto

/-!
# `Natural/Bug35` Mutated `decrypt_prekey` Context, Domain, & Leaf Contracts

Defines `Bug35DecPrekeyPlacement`, `Bug35DecPrekeyCtx` (100% `CliHrmLoadedCtx`-free), the
existing-session fast-path domain/evaluator (`bug35DecPrekeyDom` / `bug35DecPrekeyEval`, which
skips `is_trusted_identity`), sub-atom stepping combinators, and leaf contracts for:
- `bug35DropProcessPrekeyAtom` (`state = 1` no-op),
- `bug35DropSsAtomId` (`drop_glue<SessionStructure>`),
- `bug35ChainCloneAtomId` (`Chain::clone` on `SmallClonePoolHeap`),
- `bug35TryDecryptAtomId` (`try_decrypt_with_state` via narrow `TryDecryptLoadedCtx`),
- `bug35DecryptPrekeyAtom` (`decrypt_prekey` outer wrapper, `512` B).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow stackBelow_free_uninit Reaches regsOwn emp pers_dup
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepExists_mono sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngIface MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoGames.LibsignalSession (ShaCompress MessageType)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom codeAtomLoaded_of_checkTwin
  ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  handshakeDecryptPrekeySym CliHrmPlacement
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressOwn PreKeySignalMessageOwn PollReadyVecResultOwn
  DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk SpqrRecvPanicOk)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom StoresTraitVtablesLoaded
  DirValidRead dirGetOpt dirUpsert identitiesDirBytes sessionsDirBytes
  evalLoadSession evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges HrmEval CliHrmModelOps handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom handshakeDropGlueSessionStructureAtom
  handshakeChainCloneAtom reaches_contradict_false reaches_pure_4th ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_merge_uninit reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalTryDecryptWithState tryDecryptWithStateSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx td_ctx_drop_chain td_ctx_memcpy)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_narrow_ctx)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpWakerCtxOwn MdpEnvOwn messageDecryptPrekeyClosureStack DecryptOuterSavedRegs
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom dropSessionStructureAtom chainCloneAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word128 reaches_ptsTo_lt_pow64 RelocHead reloc_ptsTo_len relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortized_chain_clone_raw_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap smallClonePoolHeap_mono rust_alloc_amortized_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers checkSubCodeAtom codeAtomLoaded_subAtom
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms (
  bug35DecryptPrekeyAtom bug35MdpClosureAtom bug35DropProcessPrekeyAtom
  bug35DropProcessPrekeyAtomId bug35DropSsAtomId bug35TryDecryptAtomId
  bug35ChainCloneAtomId bug35WakerVtAtomId
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Narrow Placement & `CliHrmLoadedCtx`-Free Loaded Context -/

/-- Static placement invariants for `Natural/Bug35` `decrypt_prekey`. -/
structure Bug35DecPrekeyPlacement (pl : LinkPlacement) : Prop where
  hrm : CliHrmPlacement pl
  sym_decrypt_prekey :
    pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug35DecryptPrekeyAtom.id
  atom_try_decrypt :
    pl.atomAddr bug35TryDecryptAtomId = pl.atomAddr tryDecryptWithStateAtom.id
  atom_chain_clone :
    pl.atomAddr bug35ChainCloneAtomId = pl.atomAddr handshakeChainCloneAtom.id
  atom_drop_ss :
    pl.atomAddr bug35DropSsAtomId = pl.atomAddr handshakeDropGlueSessionStructureAtom.id
  atom_waker_vt :
    pl.atomAddr bug35WakerVtAtomId = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id

/-- Minimal `CliHrmLoadedCtx`-free persistent loaded context for `Natural/Bug35`
`decrypt_prekey`: the 3 mutated atoms, clean 6-atom `TryDecryptLoadedCtx`, unchanged
`handshakeChainCloneAtom` and `handshakeDropGlueSessionStructureAtom`, and store vtables. -/
@[expose] def Bug35DecPrekeyCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bug35DecryptPrekeyAtom pl ∗
  CodeAtomLoaded bug35MdpClosureAtom pl ∗
  CodeAtomLoaded bug35DropProcessPrekeyAtom pl ∗
  TryDecryptLoadedCtx pl ∗
  CodeAtomLoaded handshakeChainCloneAtom pl ∗
  CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl ∗
  StoresTraitVtablesLoaded pl

instance instSepPersistentBug35DecPrekeyCtx (pl : LinkPlacement) :
    SepPersistent (Bug35DecPrekeyCtx pl) := by
  unfold Bug35DecPrekeyCtx StoresTraitVtablesLoaded; infer_instance

theorem b35_ctx_decrypt_prekey {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ CodeAtomLoaded bug35DecryptPrekeyAtom pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_ctx_mdp_closure {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ CodeAtomLoaded bug35MdpClosureAtom pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_ctx_drop_ppi {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ CodeAtomLoaded bug35DropProcessPrekeyAtom pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_ctx_try_decrypt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ TryDecryptLoadedCtx pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_ctx_chain_clone {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_ctx_drop_ss {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_ctx_stores_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ StoresTraitVtablesLoaded pl :=
  Entails.trans h (by unfold Bug35DecPrekeyCtx; sep_cancel)

theorem b35_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (td_ctx_memcpy (b35_ctx_try_decrypt hctx))
    (memcpy_uninit_sym_ok dq srcBs hpl.hrm.sym_memcpy)

/-! ## 2. Pure Existing-Session Fast-Path Domain & Evaluator (Skips Trust Check) -/

/-- Pure mutated `Bug35` evaluator on the existing-session fast path (skips `is_trusted_identity`
completely whenever `promoteMatch` finds a matching session whose remote identity matches
`pm.identityKey`). -/
@[expose] def bug35DecPrekeyEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers _chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
      DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | some (some ([], some sd)) =>
    match pops.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize with
    | some (true, [], some sd') =>
      if sd'.remoteIdentityPublic.isEmpty then .err
      else
        match decodeIdentityKey sd'.remoteIdentityPublic with
        | .error _ => .err
        | .ok remIk =>
          if pm.identityKey.publicKey != remIk.publicKey then .err
          else
            let sessVer : BitVec 32 :=
              if sd'.sessionVersion == 0#32 then 2#32 else sd'.sessionVersion
            if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
            else
              match evalTryDecryptWithState F K pops sd' pm.message .preKey
                rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
              | .ok (pt, sd'') =>
                match sops.sessEnc [] (some sd'') with
                | none => .err
                | some serBs =>
                  let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
                  let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
                  .ok (pt, chIdOwn, chPeers', chKpkOt, chKpkLr, chOpk, chSess')
              | _ => .err
    | _ => .err
  | _ => .err

/-- Domain predicate restricting `bug35DecPrekeyEval` strictly to our straight-line
existing-session fast path (all optional fields of `sd` populated, single receiver chain,
`evalTryDecryptWithState` succeeds, `sessEnc` succeeds). -/
@[expose] def bug35DecPrekeyDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (_chIdOwn chIdPeers _chSpk _chKpkOt _chKpkLr _chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  (serviceIdParse uuidTryParse rName).isSome = true ∧
  (serviceIdParse uuidTryParse lName).isSome = true ∧
  8 ≤ pm.message.serialized.length ∧
  pm.message.serialized.length < 2 ^ 58 ∧
  pm.serialized.length < 2 ^ 58 ∧
  pm.serialized.length ≤ MAX_MALLOC_REQ ∧
  pm.message.pqRatchet.length ≤ 2097152 ∧
  pm.message.ciphertext.length ≤ MAX_MALLOC_REQ ∧
  pm.message.ciphertext.length ≤ pm.serialized.length + 4096 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  (∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt) ∧
  ∃ sd remIk pt sd'' serBs sc rc0 ppk pkp,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some ([], some sd)) ∧
    pops.promoteMatchingBounded [] (some sd) ∧
    pops.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some sd) ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remIk ∧
    pm.identityKey.publicKey = remIk.publicKey ∧
    sd.sessionVersion = 4#32 ∧
    pm.message.messageVersion = 4#8 ∧
    sd.localIdentityPublic ≠ [] ∧
    sd.rootKey ≠ [] ∧
    sd.aliceBaseKey ≠ [] ∧
    sd.pqRatchetState ≠ [] ∧
    sd.senderChain = some sc ∧
    sd.receiverChains = [rc0] ∧
    sd.pendingPreKey = some ppk ∧
    ppk.baseKey ≠ [] ∧
    sd.pendingKyberPreKey = some pkp ∧
    pkp.ciphertext ≠ [] ∧
    SessionTargetReady F K pops sd pm rName rDev lName lDev tape ∧
    evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') ∧
    sops.sessSerBounded [] (some sd'') ∧
    sops.sessEnc [] (some sd'') = some serBs

/-- Inside `bug35DecPrekeyDom`, `bug35DecPrekeyEval` always returns `.ok`. -/
theorem bug35DecPrekeyEval_eq_ok
    {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {remIk : CryptoGames.LibsignalSession.IdentityKey}
    {pt : List (BitVec 8)} {sd'' : ProtoSessionData} {serBs : List (BitVec 8)}
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some (some ([], some sd)))
    (hpm : pops.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some sd))
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remIk)
    (hpk_eq : pm.identityKey.publicKey = remIk.publicKey)
    (hsv4 : sd.sessionVersion = 4#32)
    (hmv4 : pm.message.messageVersion = 4#8)
    (htd : evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (henc : sops.sessEnc [] (some sd'') = some serBs) :
    bug35DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
      chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
  unfold bug35DecPrekeyEval
  simp only [hload, hpm, hrem_ne, hrem_dec, hpk_eq, hsv4, hmv4, htd, henc,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  rfl

/-! ## 3. Leaf Contracts (`drop_glue<process_prekey_impl>`, `drop_glue<SessionStructure>`,
`Chain::clone`, `try_decrypt_with_state`) -/

/-- No-op spec for Bug35's `drop_glue<process_prekey_impl>` when state byte `[self + 0x16a] = 1`. -/
@[expose] def bug35DropPpiState1Spec (selfPtr : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ ptsToU8 (selfPtr + 0x16a#64) dq 1#8
  post := fun _ _ =>
    ptsToU8 (selfPtr + 0x16a#64) dq 1#8

#derive_abi_frames bug35DropPpiState1Spec

theorem bug35_drop_process_prekey_state1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) :
    AbiCallOk onExit (pl.atomAddr bug35DropProcessPrekeyAtomId) ctx
      (bug35DropPpiState1Spec selfPtr dq) := by
  have hcode : ctx ⊢ CodeAtomLoaded bug35DropProcessPrekeyAtom pl := b35_ctx_drop_ppi hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [bug35DropPpiState1Spec]
  refine reaches_pure_4th fun hx0 => ?_
  subst hx0
  sym_stack_alloc 48
  sym_steps
  sym_stack_free
  sym_ret

private def b35DropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id, .atom handshakeDropGlueSessionStructureAtom.id 0),
      (dropChainAtom.id, .atom handshakeDropGlueChainAtom.id 0)
    ] }

private theorem b35DropSs_twin_ok :
    checkTwinCodeAtom b35DropSsRemap handshakeDropGlueSessionStructureAtom
      dropSessionStructureAtom = true := by
  rfl_kernel

private theorem b35DropChain_twin_ok :
    checkTwinCodeAtom b35DropSsRemap handshakeDropGlueChainAtom dropChainAtom = true := by
  rfl_kernel

/-- Narrow `drop_glue<SessionStructure>` contract at `pl.atomAddr bug35DropSsAtomId`. -/
theorem bug35_drop_session_structure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat) (hpl : Bug35DecPrekeyPlacement pl)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr bug35DropSsAtomId) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  rw [hpl.atom_drop_ss]
  have hok := drop_glue_session_structure_code_ok (b35DropSsRemap.liftMallocng m) selfPtr sd pa sa
    ⟨b35DropSsRemap.apply_no_veneers hpl.hrm.no_veneers,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl.hrm.runtime hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin (b35_ctx_drop_ss hctx) b35DropSs_twin_ok)
    (ctx_codeAtomLoaded_of_checkTwin (td_ctx_drop_chain (b35_ctx_try_decrypt hctx))
      b35DropChain_twin_ok)
  have hok' := abiCallOk_of_twin_entry (m := b35DropSsRemap)
    (aSrc := handshakeDropGlueSessionStructureAtom) (aDst := dropSessionStructureAtom)
    (by decide) hok
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
      dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

private def b35ChainCloneRemap : PlRemap :=
  { atoms := [(chainCloneAtom.id, .atom handshakeChainCloneAtom.id 0)] }

/-- Narrow `Chain::clone` contract on `SmallClonePoolHeap` at `pl.atomAddr bug35ChainCloneAtomId`. -/
theorem bug35_chain_clone_small_pool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : AtomSep.GName)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr bug35ChainCloneAtomId) ctx
      (amortizedProtoChainCloneSpec (SmallClonePoolHeap γ pl) m.Block srcBlock sretPtr srcPtr
        dq ch physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.atom_chain_clone]
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt
  have hmem := fun bs => b35_memcpy_uninit_ok (onExit := onExit) (pl := pl) dq bs hpl hctx
  have halloc := fun pa sa => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hpl.hrm.runtime hrt hm pa sa
  have hraw := amortized_chain_clone_raw_ok (pl := b35ChainCloneRemap.apply pl)
    (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880 srcBlock sretPtr srcPtr dq ch
    physAvail slotsAvail
    (Entails.trans (b35_ctx_chain_clone hctx)
      (codeAtomLoaded_of_checkTwin (m := b35ChainCloneRemap) (aSrc := handshakeChainCloneAtom)
        (aDst := chainCloneAtom) (by rfl_kernel)))
    (b35ChainCloneRemap.apply_no_veneers hpl.hrm.no_veneers chainCloneAtom.id)
    hshim hmem smallClonePoolHeap_mono halloc
  have haddr : (b35ChainCloneRemap.apply pl).atomAddr chainCloneAtom.id =
      pl.atomAddr handshakeChainCloneAtom.id := by
    rw [b35ChainCloneRemap.apply_atomAddr_of_lookup pl _
      (t := .atom handshakeChainCloneAtom.id 0) (by rfl_kernel)]
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
  rw [haddr] at hraw
  exact hraw

/-- Narrow `try_decrypt_with_state<Coins>` contract at `pl.atomAddr bug35TryDecryptAtomId`. -/
theorem bug35_try_decrypt_with_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hpl : Bug35DecPrekeyPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : CryptoGames.LibsignalSession.SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr bug35TryDecryptAtomId) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
        nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  rw [hpl.atom_try_decrypt]
  exact try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl.hrm hndef_mc
    (b35_ctx_try_decrypt hctx) hrt hm pext hfmt_ok hspqr_panic
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
    tape physAvail slotsAvail hevict hcommit hmlkem

/-! ## 4. Bug35 `message_decrypt_prekey` Future Layout, Closure `AbiSpec`, & Outer `decrypt_prekey` -/

/-- Initial `0x790`-byte (`1936` B) state-`0` stack layout of Bug35's
`message_decrypt_prekey::{closure#0}` prepared at `[sp + 0x8 .. sp + 0x798)` by
`bug35DecryptPrekeyAtom` (`+0x000..+0x064`). -/
@[expose] def Bug35MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr : BitVec 64) :
    SepProp :=
  ptsToU64 futPtr .full ctPtr ∗ ptsToU64 (futPtr + 0x08#64) .full remotePtr ∗
  ptsToU64 (futPtr + 0x10#64) .full localPtr ∗ ptsToU64 (futPtr + 0x18#64) .full sessPtr ∗
  ptsToU64 (futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x28#64) .full idPtr ∗
  ptsToU64 (futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x38#64) .full opkPtr ∗
  ptsToU64 (futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x48#64) .full spkPtr ∗
  ptsToU64 (futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x58#64) .full kpkPtr ∗
  ptsToU64 (futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x68#64) .full csprngPtr ∗ ptsToUninit (futPtr + 0x70#64) 0x250 ∗
  ptsToU8 (futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (futPtr + 0x2c1#64) 0x4cf

/-- Post-poll spatial bundle for Bug35's `message_decrypt_prekey::{closure#0}` (`state = 1`). -/
@[expose] def Bug35MdpClosureReadyPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr
      idPtr opkPtr spkPtr kpkPtr wakerVt nextPtr' : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) (pt : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 chSpk c4 c5 c6 c7 : DirChanges) (tape' : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  PollReadyVecResultOwn m.Block pollSretPtr (some pt) ∗
  ptsToUninit futPtr 0x2c0 ∗ ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
  ptsToUninit (futPtr + 0x2c1#64) 0x4cf ∗ MdpWakerCtxOwn cxPtr wakerVt ∗
  MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr'
    dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
    c1 c2 chSpk c4 c5 c6 c7 tape' pa sa

/-- `AbiSpec` for Bug35's `bug35MdpClosureAtom` (`x0 = pollSretPtr`, `x1 = futPtr`, `x2 = cxPtr`)
on `bug35DecPrekeyDom` / `bug35DecPrekeyEval`. -/
@[expose] def bug35MdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := messageDecryptPrekeyClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
      pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧ pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 0x790 ≤ 2 ^ 64 ∧
      cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧
      idPtr.toNat + 80 ≤ 2 ^ 64 ∧ opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧
      spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧ kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧
      kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧ csprngPtr ≠ 0#64 ∧
      wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
      innerAddrs = pm.message.addresses ∧
      bug35DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    Bug35MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
  post := fun _ _ =>
    match bug35DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        Bug35MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr
          opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs pt
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | _ => ⌜False⌝

#derive_abi_frames bug35MdpClosureSpec

private theorem regs_eq_of_fields (r r' : MachineRegs) (h0 : r.x0 = r'.x0 := by rfl)
    (h1 : r.x1 = r'.x1 := by rfl) (h2 : r.x2 = r'.x2 := by rfl) (h3 : r.x3 = r'.x3 := by rfl)
    (h4 : r.x4 = r'.x4 := by rfl) (h5 : r.x5 = r'.x5 := by rfl) (h6 : r.x6 = r'.x6 := by rfl)
    (h7 : r.x7 = r'.x7 := by rfl) (h8 : r.x8 = r'.x8 := by rfl) (h9 : r.x9 = r'.x9 := by rfl)
    (h10 : r.x10 = r'.x10 := by rfl) (h11 : r.x11 = r'.x11 := by rfl)
    (h12 : r.x12 = r'.x12 := by rfl) (h13 : r.x13 = r'.x13 := by rfl)
    (h14 : r.x14 = r'.x14 := by rfl) (h15 : r.x15 = r'.x15 := by rfl)
    (h16 : r.x16 = r'.x16 := by rfl) (h17 : r.x17 = r'.x17 := by rfl)
    (h18 : r.x18 = r'.x18 := by rfl) (h19 : r.x19 = r'.x19 := by rfl)
    (h20 : r.x20 = r'.x20 := by rfl) (h21 : r.x21 = r'.x21 := by rfl)
    (h22 : r.x22 = r'.x22 := by rfl) (h23 : r.x23 = r'.x23 := by rfl)
    (h24 : r.x24 = r'.x24 := by rfl) (h25 : r.x25 = r'.x25 := by rfl)
    (h26 : r.x26 = r'.x26 := by rfl) (h27 : r.x27 = r'.x27 := by rfl)
    (h28 : r.x28 = r'.x28 := by rfl) (h29 : r.x29 = r'.x29 := by rfl)
    (h30 : r.x30 = r'.x30 := by rfl) (hsp : r.sp = r'.sp := by rfl)
    (hp : r.pstate = r'.pstate := by rfl) (hf : r.fpsr = r'.fpsr := by rfl)
    (hs : r.simd = r'.simd := by rfl) : regsOwn r = regsOwn r' := by
  cases r; cases r'; dsimp only at *; subst_vars; rfl

private theorem reaches_pksm_bound_248 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ctPtr : BitVec 64} {dq : Dfrac}
    {pm : PreKeySignalMessage} {ia : Option (List (BitVec 8))} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R)
    (hk : ctPtr.toNat + 248 ≤ 2 ^ 64 →
      Reaches onExit pc (PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R) post) :
    Reaches onExit pc P post := by
  have hextract : PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn block ctPtr dq pm ia := by
    unfold PreKeySignalMessageOwn
    refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
    refine pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
    exact pure_sepConj_intro_left hp Entails.rfl
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R hextract)) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

private theorem relocHead_pollReadyVecResult_some (block : BitVec 64 → Nat → SepProp)
    (pt : List (BitVec 8)) :
    RelocHead (fun p => PollReadyVecResultOwn block p (some pt)) 40
      (fun w => w ≠ (-3#64 : BitVec 64)) := by
  intro src dst hdst
  unfold PollReadyVecResultOwn
  refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
  have hdst40 : (dst + 8#64).toNat + (24 + 16) ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hrel40 := reloc_pair (reloc_vecU8 block .full pt)
    (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) hdst40
  dsimp only at hrel40 ⊢
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl,
      show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
      show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
  refine Entails.trans (sepConj_mono_right _ hrel40) ?_
  rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
  refine sepExists_mono fun bs40 => ?_
  let W := ptsTo (dst + 8#64) .full bs40 -∗
    (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full tail16)
  have hp : (ptsToU64 src .full resultOkNeg2Word ∗
      (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
      (⌜bs40.length = 40⌝ ∗ ptsToU64 src .full resultOkNeg2Word ∗
        ptsTo (src + 8#64) .full bs40 ∗ W) := by
    simp only [Nat.reduceAdd]; sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun hl40 => pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : (W ∗ (ptsToU64 dst .full resultOkNeg2Word ∗ ptsTo (dst + 8#64) .full bs40)) =
      (ptsToU64 dst .full resultOkNeg2Word ∗ (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
  rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

private theorem ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0)
    (bs2 := bs40) (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl,
      show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48,
      split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
      show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = [] by simp [hl48],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem fold_b35MdpFutureInit_stk (pl : LinkPlacement) (rb0 : MachineRegs)
    (spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt : BitVec 64) :
    (ptsToU64 spF .full 0#64 ∗
      ptsTo (spF + 8#64) .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
      ptsTo (spF + 24#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
      ptsTo (spF + 40#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
        leBytes64 idPtr) ∗
      ptsTo (spF + 56#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        leBytes64 opkPtr) ∗
      ptsTo (spF + 72#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id)) ∗
      ptsTo (spF + 88#64) .full
        (leBytes128 (word128OfBytesLE (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
            leBytes64 kpkPtr))) 16)) ∗
      ptsTo (spF + 104#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++
        leBytes64 (spF + 0x7ef#64)) ∗
      ptsToUninit (spF + 0x78#64) 0x250 ∗
      ptsTo (spF + 0x2c8#64) .full [BitVec.truncate 8 0#64] ∗
      ptsToUninit (spF + 0x2c9#64) 0x4cf ∗
      ptsTo (spF + 0x798#64) .full (leBytes64 wakerVt ++ leBytes64 wakerVt) ∗
      ptsTo (spF + 0x7a8#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x7f0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x800#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x810#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    (ptsToU64 spF .full 0#64 ∗
      Bug35MdpFutureInitOwn pl (spF + 8#64) ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr
        kpkPtr (spF + 0x7ef#64) ∗
      MdpWakerCtxOwn (spF + 0x798#64) wakerVt ∗
      DecryptOuterSavedRegs (spF + 0x7f0#64) rb0) := by
  have hq0 (a b : BitVec 64) : leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
    rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]
  have hq1 (a b c d : BitVec 64) :
      leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++
        (leBytes64 c ++ leBytes64 d))) 16) = leBytes64 c ++ leBytes64 d := by
    rw [← List.append_assoc, ← hq0 a b, ← hq0 c d, word128OfBytesLE_leBytes128_pair_16, hq0]
  dsimp only [Bug35MdpFutureInitOwn, MdpWakerCtxOwn, DecryptOuterSavedRegs, ptsToU8]
  rw [hq0, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [ptsToU64]; sep_perm

private theorem reaches_free_b35OuterFrame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (rem : Nat) (wakerVt : BitVec 64) (q0 q1 q2 : BitVec 128)
    (hf_le : 2080 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 2080#64) rem ∗ ptsToU64 (rb0.sp - 2080#64) .full 0#64 ∗
      ptsToUninit ((rb0.sp - 2080#64) + 8#64) 0x2c0 ∗
      ptsTo ((rb0.sp - 2080#64) + 0x2c8#64) .full [1#8] ∗
      ptsToUninit ((rb0.sp - 2080#64) + 0x2c9#64) 0x4cf ∗
      ptsToU64 ((rb0.sp - 2080#64) + 0x798#64) .full wakerVt ∗
      ptsToU64 ((rb0.sp - 2080#64) + 0x7a0#64) .full wakerVt ∗
      ptsToU64 ((rb0.sp - 2080#64) + 0x7a8#64) .full 0#64 ∗
      ptsToUninit ((rb0.sp - 2080#64) + 0x7b0#64) 8 ∗
      ptsTo ((rb0.sp - 2080#64) + 0x7b8#64) .full (leBytes128 q0) ∗
      ptsTo ((rb0.sp - 2080#64) + 0x7c8#64) .full (leBytes128 q1) ∗
      ptsTo ((rb0.sp - 2080#64) + 0x7d8#64) .full (leBytes128 q2) ∗
      ptsToUninit ((rb0.sp - 2080#64) + 0x7e8#64) 8 ∗
      ptsTo ((rb0.sp - 2080#64) + 0x7f0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 2080#64) + 0x800#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo ((rb0.sp - 2080#64) + 0x810#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 2080) ∗ R) post) :
    Reaches onExit pc P post := by
  let spF := rb0.sp - 2080#64
  refine Reaches.mono_pre hperm ?_; simp only [sepConj_assoc]
  refine reaches_forget_u64 spF 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (bs := [1#8]) (spF + 0x2c8#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x798#64) wakerVt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7a0#64) wakerVt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7a8#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q0) (spF + 0x7b8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q1) (spF + 0x7c8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q2) (spF + 0x7d8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (spF + 0x7f0#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x28 ++ leBytes64 rb0.x21) (spF + 0x800#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x20 ++ leBytes64 rb0.x19) (spF + 0x810#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 8 0x2c0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2c8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2c9 0x4cf (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x798 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7a0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7a8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7b0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7b8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7c8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7d8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7e8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7f0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x800 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x810 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2080) hf_le
  exact Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ (StackBelow spF rem ∗ ptsToUninit spF 2080) ∗ R)
      (sepConj_mono_left R (Entails.of_eq hfree))) hk

set_option maxHeartbeats 400000 in
/-- Verifies Bug35's outer `libsignal_cli_handshake::decrypt_prekey` (`512` B,
`bug35DecryptPrekeyAtom`) against `HrmSpecs.handshakeDecryptPrekeySpec` given `hclosure`. -/
theorem bug35_decrypt_prekey_of_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hclosure : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr bug35MdpClosureAtom.id) ctx
        (bug35MdpClosureSpec m F K pops sops
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (hdom : hops.decPrekeyDom = bug35DecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = bug35DecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤
      hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_prekey]
  have hcode : ctx ⊢ CodeAtomLoaded bug35DecryptPrekeyAtom pl := b35_ctx_decrypt_prekey hctx
  have hv_64 := hpl.hrm.no_veneers bug35DecryptPrekeyAtom.id 0x64
  have _ := hcode; have _ := hv_64
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne, hloc_al,
    hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
    hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, _, hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hsret_al; have _ := hinner_addrs
  refine reaches_pksm_bound_248 (by sep_frame; exact Entails.rfl) fun hct_248 => ?_
  let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  refine reaches_ptsTo_lt_pow64 (ptr := rb0.sp) (dq := dqSp) (bs := stackArgs)
    (by sep_frame; exact Entails.rfl) fun hsp_args_lt => ?_
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have _ : 16384 ≤ hops.hrmStack := by dsimp only [handshakeDecPrekeyStack] at hstack; omega
  have hf_le : 2080 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 2080
  have hrem_eq : hops.hrmStack = 2080 + rem := by omega
  have hrem_need : messageDecryptPrekeyClosureStack m pops sops ≤ rem := by
    dsimp only [handshakeDecPrekeyStack] at hstack
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  have hstackArgs_split : ptsTo rb0.sp dqSp stackArgs =
      (ptsTo rb0.sp dqSp (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr) ∗
        ptsTo (rb0.sp + 16#64) dqSp (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
          leBytes64 kpkPtr) ∗
        ptsToU64 (rb0.sp + 32#64) dqSp (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    have ha1 := ptsTo_append (addr := rb0.sp) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr)
      (bs2 := (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    have ha2 := ptsTo_append (addr := rb0.sp + 16#64) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)
      (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    dsimp only [stackArgs, ptsToU64]; simp only [List.append_assoc] at ha1 ha2 ⊢
    rw [show (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr).length = 16 from rfl,
        show rb0.sp + BitVec.ofNat 64 16 = rb0.sp + 16#64 from rfl] at ha1
    rw [show (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr).length = 16
          from rfl,
        show (rb0.sp + 16#64) + BitVec.ofNat 64 16 = rb0.sp + 32#64 by bv_omega] at ha2
    rw [ha1, ha2]
  sep_rw [Entails.of_eq hstackArgs_split]
  rw [regs_eq_of_fields rb0 ({ rb0 with
        x0 := ctPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
        x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
        x6 := pl.atomAddr identityStoreVtAtom.id, x7 := opkPtr, x8 := sretPtr })
        (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)
        (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8), hrem_eq]
  have hsp_outer : (rb0.sp - 48#64) - 2032#64 = rb0.sp - 2080#64 := by bv_omega
  have hx29_outer : rb0.sp - 48#64 = (rb0.sp - 2080#64) + 0x7f0#64 := by bv_omega
  sym_stack_alloc 2080
  sym_steps to 0x64; sym_bind_regs rCall
  sep_rw [Entails.of_eq hstackArgs_split.symm]
  rw [hpl.atom_waker_vt]
  rw [hsp_outer,
      show (rb0.sp - 48#64) - 88#64 = (rb0.sp - 2080#64) + 0x798#64 by bv_omega,
      show (rb0.sp - 48#64) - 1#64 = (rb0.sp - 2080#64) + 0x7ef#64 by bv_omega,
      hx29_outer]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.add_sub_cancel_left]
  have htail64 : ptsToUninit ((rb0.sp - 2080#64) + 0x7b0#64) 64 =
      (ptsToUninit ((rb0.sp - 2080#64) + 0x7b0#64) 8 ∗
        ptsToUninit ((rb0.sp - 2080#64) + 0x7b8#64) 48 ∗
        ptsToUninit ((rb0.sp - 2080#64) + 0x7e8#64) 8) := by
    rw [ptsToUninit_add (addr := (rb0.sp - 2080#64) + 0x7b0#64) (m := 8) (n := 56) (by decide),
        show ((rb0.sp - 2080#64) + 0x7b0#64) + 8#64 = (rb0.sp - 2080#64) + 0x7b8#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 2080#64) + 0x7b8#64) (m := 48) (n := 8) (by decide),
        show ((rb0.sp - 2080#64) + 0x7b8#64) + 48#64 = (rb0.sp - 2080#64) + 0x7e8#64 by bv_omega]
  sep_rw [Entails.of_eq htail64]
  refine reaches_apply_sub
    (fold_b35MdpFutureInit_stk pl rb0 (rb0.sp - 2080#64) ctPtr remotePtr localPtr sessPtr idPtr
      opkPtr spkPtr kpkPtr (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (B := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr
      kpkPtr nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
    Entails.rfl (by dsimp only [MdpEnvOwn]; sep_frame; exact Entails.rfl) ?_
  have ⟨hrC_x0, hrC_x1, hrC_x2, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd,
      hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩ :
      rCall.x0 = (rb0.sp - 2080#64) + 0x7b8#64 ∧ rCall.x1 = (rb0.sp - 2080#64) + 8#64 ∧
      rCall.x2 = (rb0.sp - 2080#64) + 0x798#64 ∧ (rb0.sp - 2080#64) + 0x7b8#64 ≠ 0#64 ∧
      ((rb0.sp - 2080#64) + 0x7b8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2080#64) + 0x7b8#64).toNat + 48 ≤ 2 ^ 64 ∧
      (rb0.sp - 2080#64) + 8#64 ≠ 0#64 ∧ ((rb0.sp - 2080#64) + 8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2080#64) + 8#64).toNat + 0x790 ≤ 2 ^ 64 ∧
      (rb0.sp - 2080#64) + 0x798#64 ≠ 0#64 ∧ ((rb0.sp - 2080#64) + 0x798#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2080#64) + 0x798#64).toNat + 24 ≤ 2 ^ 64 ∧
      (rb0.sp - 2080#64) + 0x7ef#64 ≠ 0#64 := by
    dsimp only [rCall]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
  have hpa_cl : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail :=
    Nat.le_trans hphys hpa_in
  have hsa_cl : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail :=
    Nat.le_trans hslots hsa_in
  sym_call (hclosure ((rb0.sp - 2080#64) + 0x7b8#64) ((rb0.sp - 2080#64) + 8#64)
    ((rb0.sp - 2080#64) + 0x798#64) ((rb0.sp - 2080#64) + 0x7ef#64))
  sym_bind_regs rRet; have hcsRet : CalleeSavedPreserved rCall _ := ‹_›
  rw [show 2080 + rem = rem + 2080 by omega]
  cases hres : bug35DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic => dsimp only; exact reaches_contradict_false (by sep_cancel)
  | err => dsimp only; exact reaches_contradict_false (by sep_cancel)
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
    dsimp only [Bug35MdpClosureReadyPost, MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    refine reaches_apply_sub
      (relocHead_pollReadyVecResult_some m.Block pt ((rb0.sp - 2080#64) + 0x7b8#64) sretPtr hsret_48)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
    rw [show ((rb0.sp - 2080#64) + 0x7b8#64) + 8#64 = (rb0.sp - 2080#64) + 0x7c0#64 by bv_omega]
    rw [regs_eq_of_fields rRet ({ rRet with
        sp := rb0.sp - 2080#64, x19 := sretPtr, x29 := (rb0.sp - 2080#64) + 0x7f0#64 })
      (hsp := hsp_outer) (h19 := rfl) (h29 := hx29_outer)]
    sym_steps to 0x70; sym_branch hpend; swap
    · exact False.elim ((by intro heq; apply hw0_ne; bv_omega : w0 + 3#64 ≠ 0#64)
        (by simpa using hpend))
    have hpack_src : (ptsToU64 ((rb0.sp - 2080#64) + 0x7b8#64) .full w0 ∗
          ptsTo ((rb0.sp - 2080#64) + 0x7c0#64) .full bs40) =
        (ptsToU128 ((rb0.sp - 2080#64) + 0x7b8#64) .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
          ptsToU128 ((rb0.sp - 2080#64) + 0x7c8#64) .full
            (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
          ptsToU128 ((rb0.sp - 2080#64) + 0x7d8#64) .full
            (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_u64_tail40_eq_u128x3 ((rb0.sp - 2080#64) + 0x7b8#64) w0 hl40
    sep_rw [Entails.of_eq hpack_src]
    sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16) (by decide))]
    sym_steps to 0xc4
    repeat rw [← ptsToU128_pair_eq]
    dsimp only [MdpWakerCtxOwn, DecryptOuterSavedRegs]
    rw [show ((rb0.sp - 2080#64) + 8#64) + 0x2c0#64 = (rb0.sp - 2080#64) + 0x2c8#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 2080#64) + 8#64) + 0x2c1#64 = (rb0.sp - 2080#64) + 0x2c9#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 2080#64) + 0x798#64) + 8#64 = (rb0.sp - 2080#64) + 0x7a0#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 2080#64) + 0x798#64) + 16#64 = (rb0.sp - 2080#64) + 0x7a8#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 2080#64) + 0x7f0#64) + 16#64 = (rb0.sp - 2080#64) + 0x800#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 2080#64) + 0x7f0#64) + 32#64 = (rb0.sp - 2080#64) + 0x810#64 by
          rw [BitVec.add_assoc]; rfl]
    sym_steps to 0xac
    refine reaches_free_b35OuterFrame rb0 rem
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
      (word128OfBytesLE (leBytes64 w0 ++ bs40) 0)
      (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0)
      (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0) hf_le
      (by dsimp only [ptsToU8, ptsToU128]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
    have hwand : (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
          PollReadyVecResultOwn m.Block sretPtr (some pt)) ⊢
        PollReadyVecResultOwn m.Block sretPtr (some pt) :=
      Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
    refine reaches_apply_sub hwand (by sep_frame; exact Entails.rfl) ?_
    sym_steps 1; sym_bind_regs rbFin
    have hcs : CalleeSavedPreserved rb0 rbFin :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
        x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
        x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcsRet.d8_eq, d9_eq := hcsRet.d9_eq, d10_eq := hcsRet.d10_eq,
        d11_eq := hcsRet.d11_eq, d12_eq := hcsRet.d12_eq, d13_eq := hcsRet.d13_eq,
        d14_eq := hcsRet.d14_eq, d15_eq := hcsRet.d15_eq }
    refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
    refine Entails.trans ?_ (sepExists_intro _ rbFin)
    refine pure_sepConj_intro_left hcs ?_
    dsimp only [HrmEval.isPanic, stackArgs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_cancel : _ ⊢
      regsOwn rbFin ∗ StackBelow rb0.sp (rem + 2080) ∗
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        ptsTo rb0.sp dqSp (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
          leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
          leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
        PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block spkPtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block kpkPtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
        DirOwn m.Block (kpkPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
        DirOwn m.Block opkPtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap pa' sa')) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; exact Entails.rfl

/-! ## 5. Sub-Atom Stepping Combinators for `bug35MdpClosureAtom` -/

theorem liftB35SymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftB35AtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl bug35MdpClosureAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_b35Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hok : checkSubCodeAtom bug35MdpClosureAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans (b35_ctx_mdp_closure hctx) (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr bug35MdpClosureAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := bug35MdpClosureAtom.id) (subId := subAtom.id)
      (startOff := startOff) hpl.hrm.no_veneers
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hven)

end BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1
