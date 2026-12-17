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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops2
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp
import LibsignalBinary.Proofs.Cli.VDecIpmBase
import LibsignalBinary.Proofs.Cli.VDecIpmTactics

/-!
# `try_decrypt_with_state<Coins>` VDec V2 End-to-End Proof (`Cli.HandshakeTryDecrypt`)

Verifies `libsignal_protocol::session_management::try_decrypt_with_state::<Coins>`
(`tryDecryptWithStateAtom`) directly on its sharded V2 decompiled `LowIR`
(`GeneratedLean.VDec.CliHandshakeTryDecryptDecomp`) via `ProofLib.VDec.V2` + `IPM` + `ABI.V2`,
exposing `try_decrypt_with_state_of_narrow_ctx`, `try_decrypt_with_state_hrm_ok`, and
`try_decrypt_with_state_of_sdeps` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  Reaches regsOwn StackBelow
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_mp ptsTo_append ptsTo_nil ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers pers_dup affine_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig RegLoc AbiVal AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.IPM (ptsToUninit_merge ptsTo_reclaim ptsTo_reclaim_len)
open VerifiedLibraries.MuslRust (
  memmoveAtom memcpyUninitSpec memmoveInBufSpec memmove_in_buf_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator SignalProtocolError
  aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv Error spqrDeps spqrHkdfWith recv recvKeyToSalt? recv_key_valid
)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
  lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_f338034f43cf1bed19add95adef97012_54Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  str1_1_off3d5Atom str1_1_off2faAtom str1_1_off89Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  AesCbcDecResultOwn aes256CbcDecryptSpec aesDecFailedErrAtom aesDecBadLenErrAtom
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte speTagBaseWord vecNoneNicheWord isSpeCopyTag isSpeStringTag
  ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  ProtoMessageKeyData VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsFillUninitSpec coins_fill_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliTryDecryptCodeCtx SampleNttExcuseCtx reaches_of_sampleNttStuck
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses spqrRecvSym spqrErrorFmtSym BoxSliceRegsOwn
  LocalIkResultOwn RemoteIkResultOwn FindRecvChainKeyResultOwn CreateChainResultOwn
  MessageKeysAt MessageKeyGenValOwn ConsumeMessageKeyResultOwn SpqrErrorOwn SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool publicKeySerializeSpec privateKeyDerivePubBytesSpec identityKeyIsSameAccountSpec
  signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto
  rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec ratchetConsumeMessageKeySpec
  trFromSessionStateSpec trApplyToSessionStateSpec rawVecGrowOneSpec
  allocFmtFormatInnerErrSpec allocFmtFormatInnerStrSpec x25519Drop32CallSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom pers_pair
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8 reloc_vecMk reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  dropGlueChainSpec handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed TryDecryptWithStateBounded
  tryDecryptWithStateSpec serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx hrm_ctx_try_decrypt_loaded
  td_ctx_code td_ctx_drop_chain td_ctx_memcpy td_ctx_memmove td_ctx_coins td_ctx_rodata5
  td_memcpy_uninit_ok speOwn_word0_ne_neg2 leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (
  ProtocolAddrFmtOk SpqrRecvPanicOk
)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (
  spqrRecv_not_invalidParams serviceIdParse_length_le_1048576
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok allocasUninit)
open VDec.Lift (FrameLayout)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp (
  cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints
  cliHandshakeTryDecryptIR cliHandshakeTryDecrypt_decompiled cliHandshakeTryDecrypt_all64
)
open LibsignalBinary.Proofs.Cli.VDecIpmBase (
  cLocs v1Sig v1SigSret v1CallSpec v1CallSpecSret ab_add hide_hyp
  u_merge u_reclaim1 u_reclaim4 u_reclaim8 u_reclaim16
  sepAnd_fst sepAnd_snd sepAnd3_mid sepAnd3_thd ptsTo_split2 ptsTo_join_step
)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp (
  cliHandshakeTryDecrypt_ir_10 cliHandshakeTryDecrypt_ir_11 cliHandshakeTryDecrypt_ir_12
  cliHandshakeTryDecrypt_ir_14 cliHandshakeTryDecrypt_ir_17 cliHandshakeTryDecrypt_ir_19
  cliHandshakeTryDecrypt_ir_2 cliHandshakeTryDecrypt_ir_20 cliHandshakeTryDecrypt_ir_23
  cliHandshakeTryDecrypt_ir_27 cliHandshakeTryDecrypt_ir_29 cliHandshakeTryDecrypt_ir_34
  cliHandshakeTryDecrypt_ir_36 cliHandshakeTryDecrypt_ir_42 cliHandshakeTryDecrypt_ir_43
  cliHandshakeTryDecrypt_ir_44 cliHandshakeTryDecrypt_ir_45 cliHandshakeTryDecrypt_ir_5
  cliHandshakeTryDecrypt_ir_50 cliHandshakeTryDecrypt_ir_58 cliHandshakeTryDecrypt_ir_59
  cliHandshakeTryDecrypt_ir_62 cliHandshakeTryDecrypt_ir_63 cliHandshakeTryDecrypt_ir_66
  cliHandshakeTryDecrypt_ir_69 cliHandshakeTryDecrypt_ir_7 cliHandshakeTryDecrypt_ir_72
  cliHandshakeTryDecrypt_ir_74 cliHandshakeTryDecrypt_ir_76 cliHandshakeTryDecrypt_ir_79
  cliHandshakeTryDecrypt_ir_83 cliHandshakeTryDecrypt_ir_9
)

/-! ## 1. V2 Infrastructure: `CallCfg`, O(1) V1→V2 `FnSpecAt` Bridge, & Mod-16 Soundness Wrapper -/

private def tdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

private abbrev tdCfg {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints (tdMcs m pops)

private abbrev tdCfg0 : VDec.V2.CallCfg where
  symAddr        := fun _ => 0#64
  symSig?        := VDec.V2.symSigOfSigs cliHandshakeTryDecryptMachCFG.symSigs
  maxCalleeStack := 0
  sretSyms       := cliHandshakeTryDecryptMachCFG.sretSyms
  flavor         := .sysv
  retCount       := cliHandshakeTryDecryptHints.retRegs.length
  symSimdSig     := VDec.Lift.symSimdSigOf cliHandshakeTryDecryptMachCFG.symSimdSigs
  vretCount      := cliHandshakeTryDecryptHints.retVRegs.length

private theorem td_checkCall {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sym : VDec.IR.SymId) (nArgs nRets : Nat) (abi : AbiSpec)
    (h0 : VDec.V2.CallCfg.checkCall tdCfg0 (some sym) nArgs nRets (v1Sig nArgs nRets 0)
        false (tdCfg0.symSimdSig sym).1 0 = true) :
    VDec.V2.CallCfg.checkCall (tdCfg pl m pops) (some sym) nArgs nRets
        (v1CallSpec nArgs nRets (tdMcs m pops) abi).sig
        false ((tdCfg pl m pops).symSimdSig sym).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.checkCall, tdCfg, tdCfg0, VDec.V2.CallCfg.ofFn, CallSig.fitsCall,
    v1CallSpec, v1Sig] at h0 ⊢
  simpa using h0

private theorem td_checkCallSret {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sym : VDec.IR.SymId) (nArgs nRets : Nat) (abi : AbiSpec)
    (h0 : VDec.V2.CallCfg.checkCall tdCfg0 (some sym) (nArgs + 1) nRets (v1SigSret nArgs nRets 0)
        false (tdCfg0.symSimdSig sym).1 0 = true) :
    VDec.V2.CallCfg.checkCall (tdCfg pl m pops) (some sym) (nArgs + 1) nRets
        (v1CallSpecSret nArgs nRets (tdMcs m pops) abi).sig
        false ((tdCfg pl m pops).symSimdSig sym).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.checkCall, tdCfg, tdCfg0, VDec.V2.CallCfg.ofFn, CallSig.fitsCall,
    v1CallSpecSret, v1SigSret] at h0 ⊢
  simpa using h0

local macro "td_call_dsimp" spec:ident : tactic =>
  `(tactic| dsimp only [v1CallSpec, v1CallSpecSret, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128, List.getD,
    List.map, Option.getD, CallSig.regsOfVals, cLocs, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64, $spec:ident])

set_option hygiene false in
local macro "td_exec" sym:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| VDecIpmBase.v2_wp_abi_0)
    | 1 => `(term| VDecIpmBase.v2_wp_abi_1)
    | 2 => `(term| VDecIpmBase.v2_wp_abi_2)
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    iKeep [$preHs*] in
      iApply ($lem (mcs := tdMcs m pops) $sym $nA
        (by dsimp [$spec:ident, tdMcs]; first | omega | (simp only [Nat.max_def]; split <;> split <;> split <;> omega))
        ($hok) (td_checkCall pl m pops $sym $nA $nR _ (by decide +kernel)))
      iSplitL []; · iExact #hctx
      iSplitL [$preHs*]
      · td_call_dsimp $spec
        ($preTac)
      td_call_dsimp $spec))

set_option hygiene false in
local macro "td_sret" sym:num "," nA:num "," hok:term "," spec:ident ","
    "[" preHs:ident* "]" " by " preTac:tacticSeq : tactic =>
  `(tactic| (
    iKeep [$preHs*] in
      iApply (VDecIpmBase.v2_wp_abi_sret (mcs := tdMcs m pops) $sym $nA
        (by dsimp [$spec:ident, tdMcs]; first | omega | (simp only [Nat.max_def]; split <;> split <;> split <;> omega))
        ($hok) (td_checkCallSret pl m pops $sym $nA 0 _ (by decide +kernel)))
      iSplitL []; · iExact #hctx
      iSplitL [$preHs*]
      · td_call_dsimp $spec
        ($preTac)
      td_call_dsimp $spec))

set_option hygiene false in
local macro "td_sret_div" sym:num "," nA:num "," hok:term "," spec:ident ","
    "[" preHs:ident* "]" " by " preTac:tacticSeq : tactic =>
  `(tactic| (
    td_sret $sym, $nA, $hok, $spec, [$preHs*] by
      ($preTac)
    iIntros %__hf; exact False.elim __hf))

set_option hygiene false in
local macro "td_free" ptr:term "," cap:term "," pa:term "," sa:term ","
    "[" preHs:ident* "]" "," hnz:term : tactic =>
  `(tactic| (
    td_exec 1, 3, 0, (E.deallocOk $ptr $cap $pa $sa), freeBlockNoRefundSpec, [$preHs*] by
      (iSplitL []; · iPureIntro; exact ⟨rfl, $hnz⟩); iFrame
    iIntros hheap))

set_option hygiene false in
local macro "td_noalloc" : tactic =>
  `(tactic| (
    td_exec 2, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      iPureIntro
    iIntros _))

local macro "td_jump" irBlk:ident : tactic =>
  `(tactic| (unfold $irBlk; wp_jump))

private abbrev TdHab (ab : AllocaId → BitVec 64) : Prop :=
  AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
    cliHandshakeTryDecryptHints.layout.allocaOffs ab

/-- V2 soundness lift for `tryDecryptWithStateAtom` supplying `AllocaBaseBoundsMod16Ok` (needed for
    its `28:1380` alloca whose base is `12 mod 16`) directly into `AbiCallOk`. -/
private theorem td_lift_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (abi : AbiSpec)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl)
    (hstack : abi.stackNeed = cliHandshakeTryDecryptHints.layout.frameSize + tdMcs m pops)
    (hpre_eq : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs 7) ((cLocs 7).map (RegLoc.read rb))) = abi.pre rb)
    (hpost_eq : ∀ rb rb', abi.post (CallSig.regsOfVals (cLocs 7) ((cLocs 7).map (RegLoc.read rb))) {} = abi.post rb rb')
    (hok : ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      TdHab ab →
      (ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) ∗
        ptsToUninit (ab 0) 1380) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab
        (fun _ =>
          abi.post (CallSig.regsOfVals (cLocs 7)
            [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {} ∗
          ptsToUninit (ab 0) 1380)
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {})) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx abi := by
  let mcs := tdMcs m pops
  let hints' : VDec.Lift.FnHints :=
    { cliHandshakeTryDecryptHints with
      layout := { cliHandshakeTryDecryptHints.layout with maxCalleeStack := mcs } }
  let cfg := tdCfg pl m pops
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let entryBin : VDec.Lift.FnBlockInHint :=
    { spOff := 0
      symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
                  (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
                  (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
                  (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
                  (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
                  (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64),
                  (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)]
      hasFlags := false }
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre  := fun args =>
        ⌜∃ a0 a1 a2 a3 a4 a5 a6, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]⌝ ∗
        ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7) (VDec.V2.abiValsOfVals args))
      post := fun args rv =>
        if rv = [] then abi.post (CallSig.regsOfVals (cLocs 7) (VDec.V2.abiValsOfVals args)) {}
        else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := abi.stackNeed
      pre  := fun rb => ctx ∗ abi.pre rb
      post := fun rb rb' => abi.post rb rb' }
  have hdec' : VDec.Lift.checkFnDecompiledGotAt tryDecryptWithStateAtom
      cliHandshakeTryDecryptMachCFG hints' cliHandshakeTryDecryptIR .sysv = true :=
    VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs cliHandshakeTryDecrypt_decompiled) rfl
  have hweak : ∀ p ∈ cliHandshakeTryDecryptMachCFG.symSigs, pl.isUndefWeakTarget p.1 = false :=
    VDec.V2.allSigsStrong_ok (by decide)
  have hnoGot : cliHandshakeTryDecryptMachCFG.gotTargets = [] := by decide
  have hgotOk : VDec.Lift.GotSlotsOk cliHandshakeTryDecryptMachCFG pl ctx := by
    intro t ht; rw [hnoGot] at ht; cases ht
  have hcallees : ∀ sp0 : BitVec 64,
      VDec.Lift.CalleeAbiEnvTailSpOn onExit tryDecryptWithStateAtom pl ctx mcs
        (hints'.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
        cliHandshakeTryDecryptMachCFG.symSigs callees
        (· ∈ cliHandshakeTryDecryptMachCFG.liveCallOffsets)
        cliHandshakeTryDecryptMachCFG.sretSyms .sysv
        cliHandshakeTryDecryptMachCFG.symSimdSigs :=
    VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn hven hweak
  have hentry' : hints'.blockIns[cliHandshakeTryDecryptMachCFG.entry]? = some entryBin := by
    change cliHandshakeTryDecryptHints.blockIns[0]? = some entryBin
    decide
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv := by
    refine { stackEq := hstack, pre_ok := fun rb0 => ?_, post_ok := fun rb0 rb' args retVals _ hvm hret => ?_ }
    · let args : List VDec.IR.Val :=
        [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5, .i64 rb0.x6]
      refine Entails.trans ?_
        (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) args)
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
      dsimp only [irSpec, bridgeAbi]
      refine pure_sepConj_intro_left ⟨rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rfl⟩ ?_
      rw [show VDec.V2.abiValsOfVals args = (cLocs 7).map (RegLoc.read rb0) from rfl, hpre_eq rb0]; exact Entails.rfl
    · have harg_eq : ∀ {idxs : List (BitVec 5)} {vs : List VDec.IR.Val},
          VDec.Lift.valsMatchEntryLocs rb0 (idxs.map fun i => (.gpr i, .i64)) vs →
          vs = idxs.map fun i => .i64 (rb0.readReg64 (.gpr i)) := by
        intro idxs; induction idxs with
        | nil => intro vs h; cases vs <;> simp_all [VDec.Lift.valsMatchEntryLocs]
        | cons i rest ih =>
          intro vs h; rcases vs with _ | ⟨v, vr⟩
          · exact False.elim h
          · cases v <;> try exact False.elim h
            rcases h with ⟨rfl, hr⟩; rw [ih hr]; rfl
      have hvs := harg_eq (idxs := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5]) hvm; subst hvs
      rcases retVals with _ | ⟨_, _⟩
      · dsimp only [irSpec, bridgeAbi, ↓reduceIte]
        rw [show VDec.V2.abiValsOfVals ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5].map fun i => .i64 (rb0.readReg64 (.gpr i))) =
            (cLocs 7).map (RegLoc.read rb0) from rfl, hpost_eq rb0 rb']
        exact Entails.rfl
      · exact False.elim hret
  have hnonnull : hints'.layout.allAllocasNonNull = true :=
    FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs, tdMcs]; omega)
  have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat → sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
        (VDec.Lift.allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs
        (VDec.Lift.allocaBaseOf hints'.layout sp0) := fun sp0 hvalid hcap halign hva =>
    ⟨fun i sz hi => ⟨(VDec.Lift.allocaBaseOf_nonNull hvalid hnonnull hcap hi).2, hva i sz hi⟩,
     VDec.Lift.allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) halign⟩
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith
        (AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs)
        cliHandshakeTryDecryptIR callees (irSpec sp0) := by
    intro sp0 ab args hab
    dsimp only [irSpec, VDec.IR.IRReaches]; rw [sepConj_assoc]
    refine VDec.IR.IRReaches.pure_left fun ⟨a0, a1, a2, a3, a4, a5, a6, hargs⟩ => ?_
    subst hargs
    rw [show allocasUninit ab cliHandshakeTryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1380 by
      simp [cliHandshakeTryDecryptIR, allocasUninit, sepConj_emp]]
    have hir := VDec.V2.wpBlock_sound (hok ab a0 a1 a2 a3 a4 a5 a6 hab)
    dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, cliHandshakeTryDecryptIR] at hir ⊢
    rw [sepConj_assoc]
    refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hrv : rv = []
      · subst hrv; exact Entails.rfl
      · simp only [hrv, ↓reduceIte]; exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
    · by_cases hrv : rv = []
      · subst hrv; exact Entails.rfl
      · simp only [hrv, ↓reduceIte]; exact sepExists_intro (fun R : SepProp => R) _
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs)
    tryDecryptWithStateAtom cliHandshakeTryDecryptMachCFG hints' cliHandshakeTryDecryptIR
    (fun _ => callees) irSpec bridgeAbi entryBin
    hcode hgotOk hdec' cliHandshakeTryDecrypt_all64 hentry' hcallees hbridge hinv hirOk
    (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show BitVec.ofNat 64 cliHandshakeTryDecryptMachCFG.entryOff = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  dsimp only [bridgeAbi]; sep_perm

/-! ## 2. Diverging `spqr::recv` / Allocator Specs & `TdEnv` Callee Accessors -/

private def spqrRecvCommonPure (pops : CliProtocolModelOps)
    (stPtr msgPtr sretPtr : BitVec 64) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : Prop :=
  stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
  msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
  sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
  stBs.length ≤ 300000 ∧ pops.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
  pops.spqrRecvPhys ≤ pa ∧ pops.spqrRecvSlots ≤ sa

private abbrev spqrRecvCommonSep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
  RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa

private def spqrRecvPanicSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := pops.callStack
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
      (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true ∧
      pops.spqrRecvTerminates stBs msgBs⌝ ∗
    spqrRecvCommonSep m stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

private def spqrRecvStuckSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := pops.callStack
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
      pops.allowSampleNttExcuse ∧ ¬ pops.spqrRecvTerminates stBs msgBs⌝ ∗
    spqrRecvCommonSep m stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa
  post := fun _ _ => ⌜False⌝

private theorem spqr_recv_panic_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec m F K pops abortPre stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvPanicSpec, spqrRecvCommonSep]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
        (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true ∧
        pops.spqrRecvTerminates stBs msgBs⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)) ?_
  refine Reaches.pure_left fun ⟨h0, h1, h8, hcom, hp, ht⟩ => ?_
  rcases hcom with ⟨hs1, hs2, hs3, hm1, hm2, hm3, hr1, hr2, hr3, hsl, hsv, hml, hpa, hsa⟩
  exact Reaches.mono_post (fun _ => AtomSep.pure_elim False.elim)
    (hspqr_panic rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap h0 h1 h8
      hs1 hs2 hs3 hm1 hm2 hm3 hr1 hr2 hr3 hsl hsv hml hp ht hpa hsa)

private theorem spqr_recv_stuck_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvStuckSpec m pops stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvStuckSpec, spqrRecvCommonSep]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        spqrRecvCommonPure pops stPtr msgPtr sretPtr stBs msgBs pa sa ∧
        pops.allowSampleNttExcuse ∧ ¬ pops.spqrRecvTerminates stBs msgBs⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨h0, h1, h8, hcom, hexc, hnt⟩ => ?_
  rcases hcom with ⟨hs1, hs2, hs3, hm1, hm2, hm3, hr1, hr2, hr3, hsl, hsv, hml, hpa, hsa⟩
  have hdup : ctx ⊢ ctx ∗ SampleNttExcuseCtx onExit pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (pext.excuseCtx hexc))
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup) (by sep_perm))
    (Reaches.bind (Reaches.frame (R := SampleNttExcuseCtx onExit pl)
      (pext.spqr_recv_stuck hexc rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap h0 h1 h8
        hs1 hs2 hs3 hm1 hm2 hm3 hr1 hr2 hr3 hsl hsv hml hnt hpa hsa))
      fun pc' => reaches_of_sampleNttStuck (pl := pl) (R := emp) (by sep_perm))

private def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

private theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [tdAllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
        mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

private theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private theorem td_memmove_in_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx (pers_pair (td_ctx_memmove hctx) (td_ctx_memcpy hctx))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff hpl.sym_memmove hpl.sym_memcpy
      hndef_mc (hpl.no_veneers memmoveAtom.id 0x68))

/-- Bundled external proof context for `try_decrypt_with_state<Coins>` V2 helpers. -/
private structure TdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) where
  hpl         : CliHrmPlacement pl
  hndef_mc    : pl.undefWeak "memcpy" = false
  hctx        : ctx ⊢ TryDecryptLoadedCtx pl
  hrt         : ctx ⊢ RuntimeLoadedCtx pl
  hm          : ctx ⊢ m.Ctx
  pext        : CliExtProtocol onExit pl ctx m F K pops abortPre
  hfmt_ok     : ProtocolAddrFmtOk onExit pl ctx m pops
  hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre
  hmlkem      : pops.allowMlKem

section TdEnvAccessors

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
include E

private theorem TdEnv.maxLogOff :
    ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := E.pext.maxLogOff

private theorem TdEnv.rodata5 :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
  Entails.trans (td_ctx_rodata5 E.hctx)
    (roDataAtomLoaded_noRelocs (atom := lanon_f338034f43cf1bed19add95adef97012_5Atom) (pl := pl) (by decide))

private theorem TdEnv.aesBadLen :
    ctx ⊢ ptsTo (pl.atomAddr aesDecBadLenErrAtom.id) .discarded aesDecBadLenErrAtom.bytes :=
  Entails.trans E.pext.aesDecBadLenErr
    (roDataAtomLoaded_noRelocs (atom := aesDecBadLenErrAtom) (pl := pl) (by decide))

private theorem TdEnv.aesFailed :
    ctx ⊢ ptsTo (pl.atomAddr aesDecFailedErrAtom.id) .discarded aesDecFailedErrAtom.bytes :=
  Entails.trans E.pext.aesDecFailedErr
    (roDataAtomLoaded_noRelocs (atom := aesDecFailedErrAtom) (pl := pl) (by decide))

private abbrev TdEnv.deallocOk (ptr : BitVec 64) (req pa sa : Nat) :=
  td_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm

private abbrev TdEnv.allocOk (req align pa sa : Nat) :=
  td_alloc_ok m req align pa sa E.hpl E.hrt E.hm

private abbrev TdEnv.noAllocShimOk :=
  rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) E.hpl.runtime E.hrt

private abbrev TdEnv.memcpyOk (dq : Dfrac) (srcBs : List (BitVec 8)) :=
  td_memcpy_uninit_ok (onExit := onExit) dq srcBs E.hpl E.hctx

private abbrev TdEnv.memmoveOk (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :=
  td_memmove_in_buf_ok (onExit := onExit) base bufBs dstOff srcOff E.hpl E.hndef_mc E.hctx

private theorem TdEnv.dropChainOk (ptr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat) :
    AbiCallOk onExit ((tdCfg pl m pops).symAddr 27) ctx
      (dropGlueChainSpec m.Heap m.Block ptr ch pa sa m.freeStackNeed) := by
  have h : (tdCfg pl m pops).symAddr 27 = pl.atomAddr handshakeDropGlueChainAtom.id := by
    change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _
  rw [h]
  exact handshake_drop_glue_chain_of_code m ptr ch pa sa E.hpl (td_ctx_drop_chain E.hctx) E.hrt E.hm

private abbrev TdEnv.coinsFillOk (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :=
  AbiCallOk.mono_ctx (td_ctx_coins E.hctx)
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape E.hpl.coins Entails.rfl)

private abbrev TdEnv.spqrPanicOk (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :=
  spqr_recv_panic_abi_ok m F K pops abortPre E.hspqr_panic stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

private abbrev TdEnv.spqrStuckOk (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :=
  spqr_recv_stuck_abi_ok m F K pops abortPre E.pext stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

end TdEnvAccessors

/-! ## 3. Pure, Alloca-Bounds, Relocation, & Reclaim Helpers -/

private theorem ptsTo_of_w128 {p : BitVec 64} {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (congrArg (ptsTo p .full) (leBytes128_word128_exact h16))

local macro "iW128" h:ident hl:term : tactic =>
  `(tactic| iDestruct (ptsTo_of_w128 $hl) with [$h:ident] as $h:ident)

local macro "iEq" h:ident "," pf:term : tactic =>
  `(tactic| iDestruct (Entails.of_eq ($pf)) with [$h:ident] as $h:ident)

local macro "iHave" h:ident ":" ty:term "with" "[" hs:ident* "]" "by" tac:tacticSeq : tactic =>
  `(tactic| (
    iApply (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp $ty _))
    iSplitL [$hs*]
    · ($tac)
    iIntros $h:ident))

local macro "wp_spq_w" h1:ident h2:ident hl1:term "," hl2:term : tactic =>
  `(tactic| (wp_spq_raw $h1 $h2; iW128 $h1 $hl1; iW128 $h2 $hl2; wp_steps))

private theorem ptsTo_split_16_16 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split2 (p := p) (bs := bs) (n := 16) (by omega) (by omega)

private theorem ptsTo_split3 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 : Nat)
    (h : n1 + n2 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n1) ∗
        ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full (bs.drop (n1 + n2))) := by
  rw [ptsTo_split2 (bs := bs) (n := n1) (by omega) hb,
      ptsTo_split2 (bs := bs.drop n1) (n := n2) (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc, BitVec.ofNat_add]

private theorem ptsTo_join3 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 : Nat)
    (h : n1 + n2 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ((ptsTo p .full (bs.take n1) ∗
      ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2)) ∗
      ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full (bs.drop (n1 + n2))) =
    ptsTo p .full bs := by
  rw [sepConj_assoc, ← ptsTo_split3 n1 n2 h hb]

private theorem ptsTo_split4 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 n3 : Nat)
    (h : n1 + n2 + n3 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n1) ∗
        ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full ((bs.drop (n1 + n2)).take n3) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3)) .full (bs.drop (n1 + n2 + n3))) := by
  rw [ptsTo_split3 n1 n2 (by omega) hb,
      ptsTo_split2 (bs := bs.drop (n1 + n2)) (n := n3) (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join4 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 n3 : Nat)
    (h : n1 + n2 + n3 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    (((ptsTo p .full (bs.take n1) ∗
      ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2)) ∗
      ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full ((bs.drop (n1 + n2)).take n3)) ∗
      ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3)) .full (bs.drop (n1 + n2 + n3))) =
    ptsTo p .full bs := by
  simp only [sepConj_assoc]; exact (ptsTo_split4 n1 n2 n3 h hb).symm

private theorem ptsTo_split5 {p : BitVec 64} {bs : List (BitVec 8)} (n1 n2 n3 n4 : Nat)
    (h : n1 + n2 + n3 + n4 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n1) ∗
        ptsTo (p + BitVec.ofNat 64 n1) .full ((bs.drop n1).take n2) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2)) .full ((bs.drop (n1 + n2)).take n3) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3)) .full ((bs.drop (n1 + n2 + n3)).take n4) ∗
        ptsTo (p + BitVec.ofNat 64 (n1 + n2 + n3 + n4)) .full (bs.drop (n1 + n2 + n3 + n4))) := by
  rw [ptsTo_split4 n1 n2 n3 (by omega) hb,
      ptsTo_split2 (bs := bs.drop (n1 + n2 + n3)) (n := n4) (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_split_6x16 (p : BitVec 64) (bs : List (BitVec 8)) (h96 : bs.length = 96) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) .full (bs.drop 80)) := by
  rw [ptsTo_split4 16 16 16 (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 48) (n := 16) (by simp [h96]) (by simp [h96]),
      ptsTo_split2 (bs := (bs.drop 48).drop 16) (n := 16) (by simp [h96]) (by simp [h96])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private abbrev VecBack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private structure VecBackOk (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : Prop where
  le  : bs.length ≤ cap
  c63 : cap < 2 ^ 63
  nz  : ptr ≠ 0#64
  bnd : cap ≠ 0 → ptr.toNat + cap ≤ 2 ^ 64

private theorem VecBackOk.c64 {ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (h : VecBackOk ptr cap bs) : cap < 2 ^ 64 := by have := h.c63; omega

private theorem vecBack_of_full {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {cap : Nat}
    {bs : List (BitVec 8)} :
    (if cap = 0 then emp else ptsTo ptr .full bs ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap else emp)) =
    VecBack block ptr cap bs := by simp only [↓reduceIte, VecBack]

private theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem expose_spqrErrorOwn_to (p q : BitVec 64) (err : Error) (hq24 : q.toNat + 0x18 ≤ 2 ^ 64) :
    SpqrErrorOwn p .full err ⊢ ∃ₛ (bs16 hi8 : List (BitVec 8)), ⌜bs16.length = 16 ∧ hi8.length = 8⌝ ∗
      ptsTo p .full bs16 ∗ ptsTo (p + 16#64) .full hi8 ∗
      ((ptsTo q .full bs16 ∗ ptsTo (q + 16#64) .full hi8) -∗ SpqrErrorOwn q .full err) := by
  dsimp only [SpqrErrorOwn]
  iStart as ⟨%bs, [%hp [hbs herr]]⟩
  have hlen : bs.length = 24 := hp.2.1
  rw [ptsTo_split2 (p := p) (bs := bs) (n := 16) (by omega) (by omega)]
  iDestruct hbs as [h16 h8]
  iExists (bs.take 16), (bs.drop 16)
  iSplit; · exact ⟨by simp [hlen], by simp [hlen]⟩
  iFrame
  iIntros [hq16 hq8]; iExists bs; iSplit; · exact ⟨hq24, hp.2⟩
  rw [ptsTo_split2 (p := q) (bs := bs) (n := 16) (by omega) (by omega)]; iFrame

private theorem spe_copy_wand (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (tail40 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true) (ht40 : tail40.length = 40) :
    emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) := by
  iStart; iIntros [hw ht]
  dsimp only [SignalProtocolErrorAnyOwn]
  iExists (.copy tag tail40); dsimp only [SignalProtocolErrorValOwn]; iFrame!

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : TdHab ab) :
    (ab 0).toNat + 1380 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1380 rfl).2 (by decide)

private theorem ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hab : TdHab ab) :
    ab 0 ≠ 0#64 :=
  (hab.toBoundsOk 0 1380 rfl).1

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : TdHab ab)
    {off len : Nat} (hle : off + len ≤ 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1380 := ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : TdHab ab)
    {off : Nat} (hle : off < 1380) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1380 := ab0_bound hab
  have hnz := ab0_ne_zero hab
  have hpos : 0 < (ab 0).toNat := by
    by_contra h0; exact hnz (BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega))
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)] at hto; omega

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : TdHab ab)
    {off : Nat} (hmod : off % 8 = 4) (hle : off < 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1380 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 28 % 16 := hab.toMod16Ok.mod16 (i := 0) (off := 28) rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]; omega

private theorem reclaim_vec_backing
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  iStart as [hbs hun]
  iMod (ptsTo_reclaim (addr := buf) (bs := bs)) with [hbs] as hu1
  iDestruct (ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)) with [hu1 hun] as hall
  rw [Nat.add_sub_of_le hle]; iModIntro; iExact hall

private theorem reclaim_optSenderChain (p : BitVec 64) (sc : Option SenderChain) :
    OptSenderChainAt p .full sc ⊢ |==> ptsToUninit p 104 := by
  cases sc with
  | none =>
    dsimp only [OptSenderChainAt]
    iStart as ⟨%pad100, [%hp [htag hpad]]⟩
    rcases hp with ⟨_, h100⟩
    iReclaimMerge [htag hpad] as hall
    iModIntro; iExact hall
  | some s =>
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
    iStart as [%_h0 [htag [[%_h1 [[%_h2 hpk] [%_h3 hsk]]] [%_h4 [hck hidx]]]]]
    iReclaimMerge [htag hpk hsk hck hidx] as hall
    iModIntro; iExact hall

private theorem reclaim_tr_to_err_slots (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block (ab 0 + 28#64) .full tr ⊢
      |==> (VecProtoChainOwn block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 152 ∗
        RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 228#64) 64) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, IdentityKeyAt, PublicKeyAt]
  iStart as [%_h0 [⟨%pad, [%hp [hrcs [hosc [hrk [hmfj [hpc hpadP]]]]]]⟩ [hpqr [[%_h2 hlik] [%_h3 hrik]]]]]
  rcases hp with ⟨_, hpad⟩
  iMod (reclaim_optSenderChain (ab 0 + 28#64 + 24#64) tr.ratchet.senderChain) with [hosc] as huSc
  iReclaimMerge [huSc hrk hmfj hpc hpadP] as hu152
  iReclaimMerge [hlik hrik] as hu64
  rw [show ab 0 + 28#64 + 176#64 = ab 0 + 204#64 by bv_omega]
  iModIntro; iFrame

private theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

private theorem ptsTo_join_16_16 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs :=
  (ptsTo_split_16_16 h32).symm

private theorem ptsTo_split_16_16_ab0 (b : BitVec 64) {a c : Nat} (bs : List (BitVec 8))
    (h32 : bs.length = 32) (hac : a + 16 = c) :
    ptsTo (b + BitVec.ofNat 64 a) .full bs =
      (ptsTo (b + BitVec.ofNat 64 a) .full (bs.take 16) ∗
        ptsTo (b + BitVec.ofNat 64 c) .full (bs.drop 16)) := by
  rw [ptsTo_split_16_16 h32, ab_add b (a := a) (b := 16) (c := c) (congrArg (BitVec.ofNat 64) hac)]

private theorem ptsTo_split_4_2_8_8_1_8_1 (p : BitVec 64) (bs : List (BitVec 8))
    (h32 : 32 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 4) ∗ ptsTo (p + 4#64) .full ((bs.drop 4).take 2) ∗
        ptsTo (p + 6#64) .full ((bs.drop 6).take 8) ∗ ptsTo (p + 14#64) .full ((bs.drop 14).take 8) ∗
        ptsTo (p + 22#64) .full [bs.getD 22 0#8] ∗ ptsTo (p + 23#64) .full ((bs.drop 23).take 8) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8] ∗ ptsTo (p + 32#64) .full (bs.drop 32)) := by
  rw [ptsTo_split5 4 2 8 8 (by omega) hb,
      ptsTo_split4 1 8 1 (p := p + 22#64) (bs := bs.drop 22) (by simp; omega) (by simp; omega),
      show (bs.drop 22).take 1 = [bs.getD 22 0#8] from list_take1_drop bs 22 0#8 (by omega),
      show (bs.drop 22).drop (1 + 8) = bs.drop 31 by simp [List.drop_drop],
      show (bs.drop 31).take 1 = [bs.getD 31 0#8] from list_take1_drop bs 31 0#8 (by omega)]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

private theorem pack_ik_ab0 {ab : AllocaId → BitVec 64} (hab : TdHab ab) {off : Nat} (hle : off + 32 ≤ 1380)
    (ik : IdentityKey) :
    ptsTo (ab 0 + BitVec.ofNat 64 off) .full ik.publicKey.bytes.toList ⊢ IdentityKeyAt (ab 0 + BitVec.ofNat 64 off) .full ik :=
  pure_sepConj_intro_left (ab0_off_bound hab (off := off) (len := 32) hle) Entails.rfl

private theorem pack_priv_ab0 {ab : AllocaId → BitVec 64} (hab : TdHab ab) {off : Nat} (hle : off + 32 ≤ 1380)
    (sk : PrivateKey) :
    ptsTo (ab 0 + BitVec.ofNat 64 off) .full sk.bytes.toList ⊢ PrivateKeyAt (ab 0 + BitVec.ofNat 64 off) .full sk :=
  pure_sepConj_intro_left (ab0_off_bound hab (off := off) (len := 32) hle) Entails.rfl

private theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
private theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

private theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  simp only [word32OfBytesLE, leBytes32, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and]
    split_ifs <;> try omega
    all_goals try rfl
    all_goals try (congr 1; omega)

private theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++ word64OfBytesLE r3 0) >>> 8) =
      word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega, show i - 32 - 8 - 8 - 8 < 32 by omega])

private abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

private theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗ TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, VecProtoChainOwn]
  iStart as [%_hsrc [hrs [hpqr [hlik hrik]]]]
  iDestruct hrs as ⟨%pad, [%hpadP [hvec [hsc [hrk [hmfj [hpc hpad]]]]]]⟩
  iDestruct hvec as ⟨%cap, %bp, [%hvecP [hcap [hbp [hlen hback]]]]⟩
  rcases hpadP with ⟨_, hpad⟩
  rcases hvecP with ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have hr16 := reloc_ptsTo .full hdr16
  rw [show hdr16.length = 16 from rfl] at hr16
  have hr_rk := reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hr_rk
  have hr_mfj := reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] at hr_mfj
  have hr_pc := reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] at hr_pc
  have hr_pad := reloc_ptsTo .full pad
  rw [hpad] at hr_pad
  have hr256 := reloc_pair hr16
    (reloc_pair (HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr256
  have heq_f : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (OptSenderChainAt ((p + 8#64) + 16#64) .full tr.ratchet.senderChain ∗
          (ptsTo (((p + 8#64) + 16#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            (ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                    (PublicKeyAt ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey)))))))) =
      (ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        OptSenderChainAt (p + 24#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 168#64) .full tr.ratchet.previousCounter ∗
        ptsTo (p + 172#64) .full pad ∗
        RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) := by
    intro p; dsimp only [IdentityKeyAt, ptsToU64, ptsToU32, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bp).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq_f src, heq_f dst] at hr256
  simp only [Nat.reduceAdd] at hr256
  have hr256L := Entails.trans
    (by simp only [sepConj_assoc]; exact Entails.rfl :
      (((((((((ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length)) ∗
        OptSenderChainAt (src + 24#64) .full tr.ratchet.senderChain) ∗
        ptsTo (src + 128#64) .full (keyToBytes32 tr.ratchet.rootKey)) ∗
        ptsToU64 (src + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
        ptsToU32 (src + 168#64) .full tr.ratchet.previousCounter) ∗
        ptsTo (src + 172#64) .full pad) ∗
        RustVecU8Own block (src + 176#64) .full tr.pqrState) ∗
        IdentityKeyAt (src + 200#64) .full tr.localIdentityKey) ∗
        IdentityKeyAt (src + 232#64) .full tr.remoteIdentityKey) ⊢ _) hr256
  iCombine hbp hlen hsc hrk hmfj hpc hpad hpqr hlik hrik as htail
  iDestruct (hr256L) with [htail] as ⟨%raw, [%hraw [hsrc256 hwand256]]⟩
  iExists (BitVec.ofNat 64 cap), raw
  iSplitL []; · iPureIntro; exact ⟨hw0_ne, hraw⟩
  iSplitL [hcap]; · iExact hcap
  iSplitL [hsrc256]; · iExact hsrc256
  iIntros [hdst0 hdst256]
  iApplyWand hwand256 hdst256 as hd256
  iDestruct hd256 as [hdbp [hdlen [hdsc [hdrk [hdmfj [hdpc [hdpad [hdpqr [hdlik hdrik]]]]]]]]]
  iSplitL []; · iPureIntro; exact hdst
  iSplitR [hdpqr hdlik hdrik]
  · iExists pad; iSplitL []; · iPureIntro; exact ⟨by omega, hpad⟩
    iSplitL [hdst0 hdbp hdlen hback]
    · iExists cap, bp; iSplitL []; · iPureIntro; exact ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
      iFrame
    · iFrame
  · iFrame

private theorem unfold_tr_someSc_ab0 (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (hsc : tr.ratchet.senderChain = some oldSc) :
    TripleRatchetOwn block (b + 28#64) .full tr ⊢
      ∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗
        VecProtoChainOwn block (b + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsTo (b + 52#64) .full (leBytes32 1#32) ∗
        PublicKeyAt (b + 56#64) .full oldSc.ratchetKey.publicKey ∗
        ptsTo (b + 88#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo (b + 104#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ChainKeyAt (b + 120#64) .full oldSc.chainKey ∗
        ptsTo (b + 156#64) .full ((keyToBytes32 tr.ratchet.rootKey).take 16) ∗
        ptsTo (b + 172#64) .full ((keyToBytes32 tr.ratchet.rootKey).drop 16) ∗
        ptsToU64 (b + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (b + 196#64) .full tr.ratchet.previousCounter ∗
        ptsTo (b + 200#64) .full pad ∗
        RustVecU8Own block (b + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (b + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (b + 260#64) .full tr.remoteIdentityKey := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  iStart as [%_hb264 [hrs [hpqr [hlik hrik]]]]
  iDestruct hrs as ⟨%pad, [%hpadP [hrcs [hosc [hrk [hmfj [hpc hpad]]]]]]⟩
  rcases hpadP with ⟨_, hpad⟩
  rw [hsc]; dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
  iDestruct hosc as [%_hb104 [htag [[%_hb64 [hpk [%_hb32 hsk]]] hck]]]
  rw [ab_add b (a := 28) (b := 24) (c := 52), ab_add b (a := 52) (b := 4) (c := 56),
      ab_add b (a := 56) (b := 32) (c := 88), ab_add b (a := 52) (b := 68) (c := 120),
      ab_add b (a := 28) (b := 128) (c := 156), ab_add b (a := 28) (b := 160) (c := 188),
      ab_add b (a := 28) (b := 168) (c := 196), ab_add b (a := 28) (b := 172) (c := 200),
      ab_add b (a := 28) (b := 176) (c := 204), ab_add b (a := 28) (b := 200) (c := 228),
      ab_add b (a := 28) (b := 232) (c := 260)]
  have hsk32 : oldSc.ratchetKey.privateKey.bytes.toList.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  rw [ptsTo_split2 (p := b + 88#64) (bs := oldSc.ratchetKey.privateKey.bytes.toList) (n := 16) (by omega) (by omega),
      ptsTo_split2 (p := b + 156#64) (bs := keyToBytes32 tr.ratchet.rootKey) (n := 16) (by omega) (by omega),
      ab_add b (a := 88) (b := 16) (c := 104), ab_add b (a := 156) (b := 16) (c := 172)]
  iExists pad
  iSplitL []; · iPureIntro; exact hpad
  iFrame

private theorem ptsTo_split16_step {p : BitVec 64} {bs : List (BitVec 8)} {k : Nat}
    (hk : k + 16 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p .full (bs.drop k) =
      (ptsTo p .full ((bs.drop k).take 16) ∗ ptsTo (p + 16#64) .full (bs.drop (k + 16))) := by
  rw [ptsTo_split2 (bs := bs.drop k) (n := 16) (by simp; omega) (by simp; omega), List.drop_drop]

private theorem ptsTo_split_208_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo (b + 428#64) .full (bs.drop 48) ⊢
      ptsTo (b + 428#64) .full ((bs.drop 48).take 16) ∗ ptsTo (b + 444#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (b + 460#64) .full ((bs.drop 80).take 16) ∗ ptsTo (b + 476#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (b + 492#64) .full ((bs.drop 112).take 16) ∗ ptsTo (b + 508#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (b + 524#64) .full ((bs.drop 144).take 16) ∗ ptsTo (b + 540#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (b + 556#64) .full ((bs.drop 176).take 16) ∗ ptsTo (b + 572#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (b + 588#64) .full ((bs.drop 208).take 16) ∗ ptsTo (b + 604#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (b + 620#64) .full (bs.drop 240) :=
  Entails.of_eq (by iterate 12 (rw [ptsTo_split16_step (by omega) (by omega)]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]))

private theorem ptsTo_join_256_16L_w128_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (((((((((((((((ptsTo (b + 36#64) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (b + 52#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0))) ∗
      ptsTo (b + 68#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0))) ∗
      ptsTo (b + 84#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0))) ∗
      ptsTo (b + 100#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0))) ∗
      ptsTo (b + 116#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0))) ∗
      ptsTo (b + 132#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0))) ∗
      ptsTo (b + 148#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0))) ∗
      ptsTo (b + 164#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0))) ∗
      ptsTo (b + 180#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0))) ∗
      ptsTo (b + 196#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0))) ∗
      ptsTo (b + 212#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0))) ∗
      ptsTo (b + 228#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0))) ∗
      ptsTo (b + 244#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 208).take 16) 0))) ∗
      ptsTo (b + 260#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 224).take 16) 0))) ∗
      ptsTo (b + 276#64) .full (leBytes128 (word128OfBytesLE (bs.drop 240) 0))) ⊢
      ptsTo (b + 36#64) .full bs :=
  Entails.of_eq (by
    have hcl : ∀ k, k + 16 ≤ 256 → ((bs.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
    repeat rw [leBytes128_word128_exact (by first | exact hcl _ (by decide) | simp [h256])]
    simp only [sepConj_assoc]; symm
    rw [show bs = bs.drop 0 from rfl]
    iterate 15 (rw [ptsTo_split16_step (by omega) (by omega)]; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
    simp only [List.drop_zero])

private theorem td_wpOps_append {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} (ops1 ops2 : List VDec.IR.Op) {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} :
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops1 env
      (fun env' => VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env' K) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (ops1 ++ ops2) env K := by
  induction ops1 generalizing env with
  | nil =>
    dsimp only [List.nil_append, VDec.V2.wpOpsG, VDec.V2.wpModalG]
    iStart as h
    iSpecialize h with (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env K)
    iApply h
    iSplit
    · exact ⟨AtomSep.IPM.ElimBupd.elim_bupd, fun addr len P hP => AtomSep.IPM.ElimUninit.elim_uninit addr len P hP⟩
    · iIntros x; iExact x
  | cons op rest ih =>
    dsimp only [List.cons_append, VDec.V2.wpOpsG]
    exact VDec.V2.wpOpG_mono (A := VDec.V2.arm64V2Arch) (fun env' => ih)

private def blk9_ops_a : List VDec.IR.Op :=
  cliHandshakeTryDecrypt_ir_9.ops.take 40

private def blk9_ops_b : List VDec.IR.Op :=
  (cliHandshakeTryDecrypt_ir_9.ops.drop 40).take 50

private def blk9_ops_c : List VDec.IR.Op :=
  cliHandshakeTryDecrypt_ir_9.ops.drop 90

private abbrev blk9_env2 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (c3 c4 c5 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 128) (smCnt : BitVec 32) : List VDec.IR.Val :=
  [.i64 (ab0 + 100#64), .i32 smCnt, .i64 (smPtr + 104#64), .i64 104#64, .i64 (ab0 + 644#64),
   .v128 c5, .i64 (ab0 + BitVec.ofNat 64 (372 + 88)), .i64 88#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 184)), .i64 184#64, .i64 (ab0 + 28#64),
   .v128 c4, .i64 (ab0 + BitVec.ofNat 64 (372 + 72)), .i64 72#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 168)), .i64 168#64, .i64 (ab0 + 28#64),
   .v128 c11, .i64 (ab0 + BitVec.ofNat 64 (372 + 184)), .i64 184#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 152)), .i64 152#64, .i64 (ab0 + 28#64),
   .v128 c10, .i64 (ab0 + BitVec.ofNat 64 (372 + 168)), .i64 168#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 136)), .i64 136#64, .i64 (ab0 + 28#64),
   .v128 c9, .i64 (ab0 + BitVec.ofNat 64 (372 + 152)), .i64 152#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 248)), .i64 248#64, .i64 (ab0 + 28#64),
   .v128 c8, .i64 (ab0 + BitVec.ofNat 64 (372 + 136)), .i64 136#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 232)), .i64 232#64, .i64 (ab0 + 28#64), .v128 c15,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 248)), .i64 248#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 216)), .i64 216#64, .i64 (ab0 + 28#64),
   .i64 (smPtr + 56#64), .i64 56#64, .v128 c14,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 232)), .i64 232#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 200)), .i64 200#64, .i64 (ab0 + 28#64),
   .i64 smPtr, .i64 0#64, .v128 c3,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 56)), .i64 56#64, .i64 (ab0 + 372#64),
   .i64 senderPtr, .i64 (ab0 + 20#64), .v128 c13,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 216)), .i64 216#64, .i64 (ab0 + 372#64),
   .v128 c12, .i64 (ab0 + BitVec.ofNat 64 (372 + 200)), .i64 200#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + 28#64), .i64 statePtr, .i64 sretPtr, .i64 msgType32, .i64 receiverPtr,
   .i64 sessType32, .i64 smPtr, .i64 w0]

private theorem blk9_ops_split :
    cliHandshakeTryDecrypt_ir_9.ops =
      (blk9_ops_a ++ blk9_ops_b) ++ blk9_ops_c := by decide +kernel

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full [bs.getD 0 0#8] ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8]) := by
  rw [ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

private theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bfm32_0_5_clamp (b : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

private theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    ((ptsTo p .full [raw.getD 0 0#8 &&& 0xf8#8] ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30)) ∗
      ptsTo (p + 31#64) .full [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  rw [ptsTo_join_step (by simp) (by simp [h32]),
      ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take,
        List.getElem_drop, show 1 + (i - 1) = i by omega, List.Vector.set, List.Vector.toList,
        List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 0#32 + 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

private theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

private theorem writeSlice_shift_left (headBs tailBs : List (BitVec 8)) :
    AtomSep.Pure.writeSlice (headBs ++ tailBs) 0
      (AtomSep.Pure.readSlice (headBs ++ tailBs) headBs.length tailBs.length) =
    tailBs ++ (headBs ++ tailBs).drop tailBs.length := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  simp [List.drop_append_of_le_length (Nat.le_refl headBs.length)]

private theorem split_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    ptsTo p .full rk ⊢
      ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk])]
    exact ptsTo_split4 4 8 16 (by omega) (by omega))

private theorem join_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    (((ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
       ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0))) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16)) ∗
     ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0))) ⊢
    ptsTo p .full rk :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk])]
    exact ptsTo_join4 4 8 16 (by omega) (by omega))

private theorem split_ck36_at (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsTo (p + 32#64) .full (leBytes32 ck.index)) ⊢
      ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) :=
  Entails.of_eq (by
    have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    rw [leBytes32_word32_exact (by simp [hk32]), ptsTo_split3 16 4 (by omega) (by omega),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])

private theorem pack_ck36_at (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    ((ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0))) ∗
     ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index)) ⊢
    ChainKeyAt p .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  dsimp only [ChainKeyAt, ptsToU32]
  refine pure_sepConj_intro_left hb (Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32],
        show (p + 20#64) + 12#64 = p + 32#64 by bv_omega,
        ← sepConj_assoc, ptsTo_join3 16 4 (by omega) (by omega)]))

private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; iStart as h; iExists bs, emp
  iSplit; · exact ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩
  iFrame

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  iStart as hp; iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => heq dst ▸ hP.2 dst hd⟩
  iFrame

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only; iStart as [%_h hp]
  iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => pure_sepConj_intro_left hd (hP.2 dst hd)⟩
  iFrame

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only; iStart as ⟨%x, hx⟩
  iDestruct (h x src) with [hx] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => Entails.trans (hP.2 dst hd) (sepExists_intro (fun y => F y dst) x)⟩
  iFrame

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only; iStart as [hp1 hp2]
  iDestruct (h1 src) with [hp1] as ⟨%bs1, %B1, [%hP1 [hs1 hB1]]⟩
  iDestruct (h2 (src + BitVec.ofNat 64 n1)) with [hp2] as ⟨%bs2, %B2, [%hP2 [hs2 hB2]]⟩
  rcases hP1 with ⟨hl1, hr1⟩; rcases hP2 with ⟨hl2, hr2⟩
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
    intro p; have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  iCombine hs1 hs2 as hs12
  iDestruct (Entails.of_eq (hsum_eq src)) with [hs12] as hs12
  iExists (bs1 ++ bs2), (B1 ∗ B2)
  iSplit
  · refine ⟨by simp [hl1, hl2], fun dst hd => ?_⟩
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]
    iStart as [[hd1 hd2] [hb1 hb2]]
    iCombine hd1 hb1 as h1in; iDestruct (hr1 dst (by omega)) with [h1in] as h1out
    iCombine hd2 hb2 as h2in; iDestruct (hr2 _ hdst2) with [h2in] as h2out
    iFrame
  · iFrame

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp) (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1))) (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vec_hdr (w0 w1 w2 : BitVec 64) (H : SepProp) (P : Prop) :
    IndepReloc (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ P⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ H) 24 := by
  intro src; dsimp only; iStart as [%hP [h0 [h1 [h2 hh]]]]
  rcases hP with ⟨_, hP⟩
  iCombine h1 h2 as h12; iCombine h0 h12 as hhdr
  iDestruct (ireloc_hdr24 w0 w1 w2 src) with [hhdr] as ⟨%raw, %B, [%hR [hsrc hB]]⟩
  iExists raw, (B ∗ H)
  iSplit
  · refine ⟨hR.1, fun dst hd => ?_⟩
    iStart as [hdst [hb hh]]
    have hR2 := hR.2 dst hd; dsimp only at hR2
    iCombine hdst hb as hin; iDestruct (hR2) with [hin] as [h0 [h1 h2]]
    iSplit; · exact ⟨hd, hP⟩
    iFrame
  · iFrame

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]
  exact ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_vec_hdr (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length) _ _

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]
  exact ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_vec_hdr (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length) _ _

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; iStart as [%hP [hw ht]]
    rcases hP with ⟨_, hlen⟩
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    iCombine hw ht as hpair
    iDestruct (h) with [hpair] as ⟨%raw, %B, [%hR [hsrc hB]]⟩
    iExists raw, B
    iSplit; · exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hlen⟩ (hR.2 dst hd)⟩
    iFrame
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; iStart as [%hP [hv [hi hp]]]
    rcases hP with ⟨_, hpad⟩
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index)) (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗ ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗ ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    iCombine hi hp as hip; iCombine hv hip as hin
    iDestruct (Entails.of_eq (heq src)) with [hin] as hin
    iDestruct (h32) with [hin] as ⟨%raw, %B, [%hR [hsrc hB]]⟩
    iExists raw, B
    iSplit; · exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hpad⟩ (Entails.trans (hR.2 dst hd) (Entails.of_eq (heq dst).symm))⟩
    iFrame

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide) (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey) (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys)) (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

private theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    iStart; iExists [], emp
    iSplit; · exact ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
    rw [ptsTo_nil]; iFrame
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

private theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (ch : ProtoChainData)
    (hlen : 104 * (chs.length + 1) < 2 ^ 64) :
    (ProtoChainSliceOwn block basePtr .full chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) .full ch) ⊢
    ProtoChainSliceOwn block basePtr .full (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, List.nil_append]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]; exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

private theorem protoChainOwn_word0_and_tail96 (block : BitVec 64 → Nat → SepProp)
    (ch : ProtoChainData) (src dst : BitVec 64) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    ProtoChainOwn block src .full ch ⊢
      ∃ₛ (w0 : BitVec 64) (tail96 : List (BitVec 8)),
        ⌜tail96.length = 96 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail96 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail96) -∗ ProtoChainOwn block dst .full ch) := by
  dsimp only [ProtoChainOwn]
  iStart as [%_h [hsrk [hpriv [hmks hck]]]]
  dsimp only [RustVecU8Own]
  iDestruct hsrk as ⟨%cap, %bufPtr, [%hP [hcap [hbuf [hlen hback]]]]⟩
  rcases hP with ⟨_, hle, hcap63, hbnz, hbbnd⟩
  have hw_ne : BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64 := by bv_omega
  let hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)
  have hr16 := reloc_ptsTo .full hdr16; rw [show hdr16.length = 16 from rfl] at hr16
  have hr96 := reloc_pair hr16
    (reloc_pair (reloc_vecU8 block .full ch.senderRatchetKeyPrivate)
      (reloc_pair (reloc_vecMk block .full ch.messageKeys) (reloc_optChainKey block .full ch.chainKey)))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr96
  have heq80 : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (RustVecU8Own block ((p + 8#64) + 16#64) .full ch.senderRatchetKeyPrivate ∗
          (VecProtoMessageKeyOwn block (((p + 8#64) + 16#64) + 24#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn block ((((p + 8#64) + 16#64) + 24#64) + 24#64) .full ch.chainKey))) =
      (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey) := by
    intro p; dsimp only [ptsToU64, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bufPtr).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq80 src, heq80 dst] at hr96
  dsimp only [RustVecU8Own] at hr96
  iCombine hmks hck as hmc; iCombine hpriv hmc as hpmc; iCombine hlen hpmc as hlpmc; iCombine hbuf hlpmc as htailIn
  iDestruct (hr96) with [htailIn] as ⟨%tail96, [%ht96 [ht96p hwand96]]⟩
  iExists (BitVec.ofNat 64 cap), tail96
  iSplit; · exact ⟨ht96, hw_ne⟩
  iSplitL [hcap]; · iExact hcap
  iSplitL [ht96p]; · iExact ht96p
  iIntros [hd0 hd96]
  iApplyWand hwand96 hd96 as hdOut
  iDestruct hdOut as [hdBuf [hdLen [hdPriv [hdMks hdCk]]]]
  iSplit; · exact hdst
  iSplitR [hdPriv hdMks hdCk]
  · iExists cap, bufPtr
    iSplit; · exact ⟨by omega, hle, hcap63, hbnz, hbbnd⟩
    iFrame
  · iFrame

private def spqrErrLenOk : Error → Prop
  | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
  | _ => True

private theorem ptsTo_ab_pair64 (p : BitVec 64) {a b : Nat} (v0 v1 : BitVec 64) (hab : a + 8 = b) :
    (ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0) ∗ ptsTo (p + BitVec.ofNat 64 b) .full (leBytes64 v1)) =
      ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0 ++ leBytes64 v1) := by
  rw [← ab_add p (a := a) (b := 8) (c := b) (congrArg (BitVec.ofNat 64) hab)]
  exact ptsToU64_pair_eq (p + BitVec.ofNat 64 a) v0 v1

private theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | some bs => exact reloc_vecU8 block .full bs
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own, ptsToU64]
    iStart as ⟨%t16, [%hp [hw ht]]⟩
    rcases hp with ⟨_, ht16⟩
    iCombine hw ht as hall
    iEq hall, ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, ht16])
    iExists (leBytes64 vecNoneNicheWord ++ t16)
    iSplit; · simp [leBytes64, ht16]
    iFrame
    iIntros hdst24; iExists t16; iSplit; · exact ⟨hdst, ht16⟩
    rw [ptsTo_append (by simp [leBytes64, ht16]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at *
    iExact hdst24

private theorem spe_withString_wand (block : BitVec 64 → Nat → SepProp)
    (src sretPtr : BitVec 64) (tag : Nat) (strBs tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBs ∗ ptsTo (src + 24#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block sretPtr .full) := by
  iStart as [hvec ht16p]
  iDestruct (reloc_vecU8 block .full strBs src (sretPtr + 8#64) (by bv_omega)) with [hvec] as ⟨%v24, [%hv24 [hv24p hwand]]⟩
  iCombine hv24p ht16p as hsrc40
  iEq hsrc40, ptsTo_join_step (by rw [hv24]) (by omega)
  iExists (v24 ++ tail16); iSplit; · simp [hv24, ht16]
  iFrame
  iIntros [hw0 hdst40]
  iEq hdst40, (ptsTo_join_step (q := sretPtr + 32#64) (by rw [hv24]; bv_omega) (by omega)).symm
  iDestruct hdst40 as [hd24 hd16]
  iApplyWand hwand hd24 as hstrDst
  dsimp only [SignalProtocolErrorAnyOwn]; iExists (.withString tag strBs tail16)
  dsimp only [SignalProtocolErrorValOwn]; iSplit; · exact ⟨hsret48, htag, ht16⟩
  iFrame

private theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64, ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs) -∗
          RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  iStart as ⟨%ctPtr, [%hp [h0 [h1 hback]]]⟩
  rcases hp with ⟨h16, h63, hnz, hbnd⟩
  have hct0 : (if bs.length = 0 then emp else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗ (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  iEq hback, hct0; iDestruct hback as [hct hblk]
  have hlt : ptsTo ctPtr dq bs ⊢ ⌜ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq bs := by
    by_cases h0 : bs = []
    · subst h0; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  iDestruct (hlt) with [hct] as [%hstrict hct]
  iExists ctPtr; iSplit; · exact ⟨h63, hnz, hstrict⟩
  iFrame
  iIntros [h0 [h1 hct]]; iExists ctPtr; iSplit; · exact ⟨h16, h63, hnz, hbnd⟩
  rw [hct0]; iFrame

private theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
      ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  iStart as [hpt hun]
  iPure hun with (ptsToUninit_va_bound (by omega)) as %hu
  cases pt with
  | nil =>
    iSplit; · simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega
    iFrame
  | cons b bs =>
    iPure hpt with (ptsTo_va_bound (List.cons_ne_nil b bs)) as %hp
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu
    iSplit; · omega
    iFrame

private def evalStage34 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) :
    HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let (mkRes, rs2) := pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet
  match mkRes with
  | .error .panic => .panic
  | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic
    | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic
      | some salt =>
        let mks := evalMkgGenerateKeys F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
        if !pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
            (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err
          | some pt =>
            let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
            .ok (pt, { applyTrProto tr' sd1 with pendingPreKey := none, pendingKyberPreKey := none })

private theorem pack_tripleRatchet_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (tr : TripleRatchet (List (BitVec 8))) :
    (((RatchetStateOwn block (ab 0 + 28#64) .full tr.ratchet ∗
       RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState) ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey) ∗
     IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn block (ab 0 + 28#64) .full tr := by
  dsimp only [TripleRatchetOwn]
  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_createChainOk_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (rk : List (BitVec 8)) (ck : ChainKey) (hrk : rk.length = 32) :
    ((ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 372#64 + 4#64) .full rk) ∗
     ChainKeyAt (ab 0 + 372#64 + 36#64) .full ck) ⊢
      CreateChainResultOwn block (ab 0 + 372#64) .full (.ok (rk, ck)) := by
  dsimp only [CreateChainResultOwn, ptsToU32]
  iStart as [[ht hrkP] hck]
  iSplit; · exact ⟨ab0_off_bound hab (off := 372) (len := 72) (by omega), hrk⟩
  iFrame

private theorem unfold_cc_ok_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (rk : List (BitVec 8)) (ck : ChainKey) :
    CreateChainResultOwn block (ab 0 + 372#64) .full (.ok (rk, ck)) ⊢
      ⌜rk.length = 32⌝ ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 376#64) .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (ab 0 + 380#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (ab 0 + 388#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) ∗
      ptsTo (ab 0 + 408#64) .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (ab 0 + 428#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) := by
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iStart as [%hccP [hcct [hrkP [%_hckB [hckK hckI]]]]]
  rcases hccP with ⟨_, hrk⟩
  iNormAb [hrkP hckK]
  iEq hckI, congrArg (fun p => ptsTo p .full (leBytes32 ck.index)) (by bv_omega : ab 0 + 372#64 + 36#64 + 32#64 = ab 0 + 408#64 + 32#64)
  iDestruct (split_rk32_at (ab 0 + 376#64) rk hrk) with [hrkP] as [hr0 [hr1 [hr2 hr3]]]
  iCombine hckK hckI as hckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) ck) with [hckIn] as [hc0 [hc1 hc2]]
  iNormAb [hr1 hr2 hr3 hc1 hc2]
  iSplit; · exact hrk
  iFrame

private theorem reclaim_tr_from_parts (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) :
    (((RatchetStateOwn block (ab 0 + 28#64) .full rs2 ∗
       RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState) ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey) ∗
     IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      |==> (VecProtoChainOwn block (ab 0 + 28#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 152 ∗ RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 228#64) 64) := by
  refine Entails.trans ?_ (reclaim_tr_to_err_slots block ab { tr with ratchet := rs2 })
  dsimp only [TripleRatchetOwn]
  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_rustVecU8_at (block : BitVec 64 → Nat → SepProp)
    (p bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hvb : VecBackOk bp cap bs) :
    (((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo (p + 8#64) .full (leBytes64 bp)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
     VecBack block bp cap bs) ⊢
      RustVecU8Own block p .full bs := by
  iStart as [[[h0 h1] h2] hback]
  dsimp only [RustVecU8Own, ptsToU64, VecBack]
  iExists cap, bp
  iSplit; · exact ⟨hp24, hvb.le, hvb.c63, hvb.nz, if hc : cap = 0 then hc ▸ Nat.le_of_lt bp.isLt else hvb.bnd hc⟩
  iFrame

/-- Bundled call-invariant message/address context threaded across Stage 3 & 4 blocks. -/
private structure TdCallCtx where
  smPtr : BitVec 64
  sretPtr : BitVec 64
  statePtr : BitVec 64
  receiverPtr : BitVec 64
  senderPtr : BitVec 64
  dqS : Dfrac
  dqR : Dfrac
  dqSm : Dfrac
  sd1 : ProtoSessionData
  sm : SignalMessage
  smAddrs : Option (List (BitVec 8))
  smPad : List (BitVec 8)
  senderName : List (BitVec 8)
  senderDev32 : BitVec 32
  recipientName : List (BitVec 8)
  recipientDev32 : BitVec 32

private abbrev TdCallCtx.serAddrs (c : TdCallCtx) : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse c.senderName c.senderDev32 c.recipientName c.recipientDev32

private structure TdCallCtx.Ok (c : TdCallCtx) (pops : CliProtocolModelOps) : Prop where
  hsret48    : c.sretPtr.toNat + 48 ≤ 2 ^ 64
  hsender_nz : c.senderPtr ≠ 0#64
  hsm_nz     : c.smPtr ≠ 0#64
  hsm_al     : c.smPtr.toNat % 8 = 0
  hsm120     : c.smPtr.toNat + 120 ≤ 2 ^ 64
  hsmPad     : c.smPad.length = 7
  hsm_ser_lo : 8 ≤ c.sm.serialized.length
  hsm_ser_hi : c.sm.serialized.length < 2 ^ 58
  hsm_addrs  : c.smAddrs = c.sm.addresses
  hsm_pqr    : c.sm.pqRatchet.length ≤ 2097152
  hsm_ct     : c.sm.ciphertext.length ≤ MAX_MALLOC_REQ
  hsnd_sid   : (serviceIdParse uuidTryParse c.senderName).isSome = true
  hrcp_sid   : (serviceIdParse uuidTryParse c.recipientName).isSome = true
  hvm        : pops.allowSignalMsgVerifyMac
  hfmt       : pops.allowAllocFormat

/-- Bundled `MessageKeyGenerator` spilled stack quads and backing proofs for blks 35→37→38. -/
private structure TdMkgPack (ab : AllocaId → BitVec 64) (mkg : MessageKeyGenerator) where
  ptr : BitVec 64
  cap : Nat
  pad4 : List (BitVec 8)
  tail52 : List (BitVec 8)
  q0 : List (BitVec 8)
  q1 : List (BitVec 8)
  q2 : List (BitVec 8)
  q3 : List (BitVec 8)
  seed_lt : mkg.seed.length < 2 ^ 61
  hp4 : pad4.length = 4
  ht52 : tail52.length = 52
  vb : VecBackOk ptr cap mkg.seed
  hq0 : q0.length = 16
  hq1 : q1.length = 16
  hq2 : q2.length = 16
  hq3 : q3.length = 16
  hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0)
  hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
    (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
     ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3)

/-! ## 4. Epilogue & Stage Block Proofs -/

private theorem td_blk20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr : BitVec 64) (bs48 : List (BitVec 8)) (hbs48 : bs48.length = 48) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 1252 ∗
      ptsTo (ab 0 + 1252#64) .full bs48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      ((ptsTo sretPtr .full bs48 ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 20 [.i64 sretPtr] tailPost := by
  have hb0 : (bs48.take 16).length = 16 := by simp [hbs48]
  have hb1 : ((bs48.drop 16).take 16).length = 16 := by simp [hbs48]
  have hb2 : (bs48.drop 32).length = 16 := by simp [hbs48]
  iStart as [#hctx [hsret [hu0 [hsrc [hu1 hret]]]]]
  iEq hsrc, ptsTo_split3 16 16 (by omega) (by omega)
  iDestruct hsrc as [h0 [h1 h2]]; iNormAb [h1 h2]
  iSplitU hsret [16, 16, 16] as [hs0 hs1 hs2]
  wp_steps; wp_lpq h0 h1
  iW128 hs0 hb0; iW128 hs1 hb1; iW128 hs2 hb2
  iCombine hs0 hs1 hs2 as hsAll
  iEq hsAll, ptsTo_join3 16 16 (by omega) (by omega)
  iReclaimMerge [hu0 h0 h1 h2 hu1] as hall
  td_jump cliHandshakeTryDecrypt_ir_20; wp_ret; iApply hret; iFrame

section TdBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
  (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
include E

set_option hygiene false in
local macro:60 "TdTrTail," rest:term:60 : term =>
  `(RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
    IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
    IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗ $rest)

set_option hygiene false in
local macro:60 "TdAddrs," rest:term:60 : term =>
  `(ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ $rest)

set_option hygiene false in
local macro:60 "TdHdr0," rest:term:60 : term =>
  `(ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
    ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
    ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ $rest)

set_option hygiene false in
local macro:60 "TdCk660" ck:term:max "," rest:term:60 : term =>
  `(ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ($ck).key).drop 20 ++ leBytes32 ($ck).index) ∗
    ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ($ck).key).take 16) ∗ $rest)

set_option hygiene false in
local macro:60 "TdMkgQ" mp:term:max "," rest:term:60 : term =>
  `(ptsTo (ab 0 + 1076#64) .full ($mp).q0 ∗ ptsTo (ab 0 + 1092#64) .full ($mp).q1 ∗
    ptsTo (ab 0 + 1108#64) .full ($mp).q2 ∗ ptsTo (ab 0 + 1124#64) .full ($mp).q3 ∗ $rest)

set_option hygiene false in
local macro:60 "TdSmHead," rest:term:60 : term =>
  `(PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
    ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ $rest)

set_option hygiene false in
local macro:60 "TdErrSret" sret:term:max w0:term:max t40:term:max "," rest:term:60 : term =>
  `(ptsToUninit $sret 48 ∗
    ((ptsToU64 $sret .full $w0 ∗ ptsTo ($sret + 8#64) .full $t40) -∗
      SignalProtocolErrorAnyOwn m.Block $sret .full) ∗ $rest)

set_option hygiene false in
local macro:60 "TdErrSlots" chs:term:max pqrBs:term:max "," rest:term:60 : term =>
  `(VecProtoChainOwn m.Block (ab 0 + 28#64) .full $chs ∗
    ptsToUninit (ab 0 + 52#64) 152 ∗
    RustVecU8Own m.Block (ab 0 + 204#64) .full $pqrBs ∗ $rest)

set_option hygiene false in
local macro "TdErrPost" sret:term:max pa:term:max sa:term:max : term =>
  `((PollReadyVecResultOwn m.Block $sret none ∗ m.Heap $pa $sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])

set_option hygiene false in
local macro:60 "TdDhState" rk:term:max prevCtr:term:max "," rest:term:60 : term =>
  `(ptsToUninit (ab 0 + 52#64) 104 ∗ ptsTo (ab 0 + 156#64) .full $rk ∗
    ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
    ptsToU32 (ab 0 + 196#64) .full $prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
    TdTrTail, $rest)

set_option hygiene false in
local macro:60 "TdDhKeys" np:term:max ns:term:max rck:term:max sck:term:max "," rest:term:60 : term =>
  `(ptsTo (ab 0 + 996#64) .full ($np).bytes.toList ∗ ptsTo (ab 0 + 1028#64) .full ($ns).bytes.toList ∗
    ptsToUninit (ab 0 + 1060#64) 128 ∗
    ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 ($rck).key).drop 20 ++ leBytes32 ($rck).index) ∗
    ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 ($rck).key).take 16) ∗
    ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 ($sck).key).drop 20 ++ leBytes32 ($sck).index) ∗
    ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 ($sck).key).take 16) ∗
    ptsToUninit (ab 0 + 1252#64) 128 ∗ $rest)

set_option hygiene false in
local macro:60 "TdBlk24Core" tr:term:max ck:term:max "," rest:term:60 : term =>
  `(TripleRatchetOwn m.Block (ab 0 + 28#64) .full $tr ∗
    ptsToUninit (ab 0 + 292#64) 368 ∗
    TdCk660 $ck, ptsToUninit (ab 0 + 692#64) 688 ∗ $rest)

set_option hygiene false in
local macro:60 "TdBlk45Core" tr:term:max oldSc:term:max rk1:term:max recvCk:term:max "," rest:term:60 : term =>
  `(VecProtoChainOwn m.Block (ab 0 + 28#64) .full (($tr).ratchet.receiverChains.map .ofReceiverChain) ∗
    OptSenderChainAt (ab 0 + 52#64) .full (some $oldSc) ∗
    ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
    ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 ($tr).ratchet.maxForwardJumps) ∗
    ptsToU32 (ab 0 + 196#64) .full ($tr).ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
    RustVecU8Own m.Block (ab 0 + 204#64) .full ($tr).pqrState ∗
    IdentityKeyAt (ab 0 + 228#64) .full ($tr).localIdentityKey ∗
    IdentityKeyAt (ab 0 + 260#64) .full ($tr).remoteIdentityKey ∗
    ptsToUninit (ab 0 + 292#64) 80 ∗
    CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok ($rk1, $recvCk)) ∗
    ptsToUninit (ab 0 + 444#64) 936 ∗ $rest)

set_option hygiene false in
local macro:60 "TdAddrsC" c:term:max "," rest:term:60 : term =>
  `(ProtocolAddressOwn m.Block ($c).senderPtr ($c).dqS ($c).senderName ($c).senderDev32 ∗
    ProtocolAddressOwn m.Block ($c).receiverPtr ($c).dqR ($c).recipientName ($c).recipientDev32 ∗ $rest)

set_option hygiene false in
local macro:60 "TdHdr0C" c:term:max "," rest:term:60 : term =>
  `(ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full ($c).receiverPtr ∗
    ptsToU32 (ab 0 + 12#64) .full ($c).sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
    ptsToU64 (ab 0 + 20#64) .full ($c).senderPtr ∗ $rest)

set_option hygiene false in
local macro "tdWP " bid:term:max args:term:max : term =>
  `(VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost $bid $args tailPost)

set_option hygiene false in
local macro "TdBlk24WP" smP:term:max mt:term:max sret:term:max st:term:max ck:term:max : term =>
  `(tdWP 24 [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ($ck).key).drop 16).take 4) 0)),
    .i64 $smP, .i64 $mt, .i64 $sret, .i64 $st])

set_option hygiene false in
local macro "TdBlk9Cont" : term =>
  `((∀ₛ (pa' sa' : Nat),
      ⌜((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
        ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
         (tr.ratchet.senderChain = none ∨
          ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
            (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none))) ∧
        pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
      (PollReadyVecResultOwn m.Block sretPtr none ∗ TdSmHead, m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
   (∀ₛ (ck : ChainKey),
      ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck)⌝ -∗
      (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk24Core tr ck, TdSmHead, m.Heap pa sa) -∗
      TdBlk24WP smPtr msgType32 sretPtr statePtr ck) ∧ₛ
   (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
      ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
        tr.ratchet.senderChain = some oldSc ∧
        pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
        pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
      (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk, TdSmHead, m.Heap pa1 sa1) -∗
      tdWP 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]))

omit E in
private abbrev TdRetC (c : TdCallCtx) (res : Option (List (BitVec 8)))
    (sd : ProtoSessionData) (pa sa : Nat) : SepProp :=
  PollReadyVecResultOwn m.Block c.sretPtr res ∗
  SessionStructureOwn m.Block c.statePtr .full sd ∗
  ProtocolAddressOwn m.Block c.senderPtr c.dqS c.senderName c.senderDev32 ∗
  ProtocolAddressOwn m.Block c.receiverPtr c.dqR c.recipientName c.recipientDev32 ∗
  SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs ∗
  CliHwStorageInv pl ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380

omit E in
private def TdStage34Post (c : TdCallCtx) (tr : TripleRatchet (List (BitVec 8)))
    (ck : ChainKey) (msgType : MessageType) (pa sa costP costS : Nat) : SepProp :=
  (∀ₛ pa' sa' : Nat,
    ⌜evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32 = .err ∧
      pa - costP ≤ pa' ∧ sa - costS ≤ sa'⌝ -∗
    TdRetC (m := m) ab c none c.sd1 pa' sa' -∗ retPost []) ∧ₛ
  (∀ₛ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
    ⌜evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32 = .ok (pt, sd'') ∧
      pa - costP ≤ pa' ∧ sa - costS ≤ sa'⌝ -∗
    TdRetC (m := m) ab c (some pt) sd'' pa' sa' -∗ retPost [])

omit E in
private theorem td_stage34_post_weaken (c : TdCallCtx) (tr : TripleRatchet (List (BitVec 8)))
    (ck : ChainKey) (msgType : MessageType) {pa1 sa1 cP1 cS1 : Nat} (pa2 sa2 cP2 cS2 : Nat)
    (hpa : pa1 - cP1 ≤ pa2 - cP2) (hsa : sa1 - cS1 ≤ sa2 - cS2) :
    TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa1 sa1 cP1 cS1 ⊢
    TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa2 sa2 cP2 cS2 := by
  iStart as hk
  dsimp only [TdStage34Post]
  iSplit
  · iIntros %pa' %sa' %h; iDestruct (sepAnd_fst) with [hk] as hk
    iSpecialize hk with pa' sa'; iApply hk; iPureIntro; exact ⟨h.1, by omega, by omega⟩
  · iIntros %pt %sd'' %pa' %sa' %h; iDestruct (sepAnd_snd) with [hk] as hk
    iSpecialize hk with pt sd'' pa' sa'; iApply hk; iPureIntro; exact ⟨h.1, by omega, by omega⟩

private theorem td_blk18_ok
    (pqrBs : List (BitVec 8)) (pa sa : Nat) :
    (ctx ∗ ptsToUninit (ab 0) 204 ∗ RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWP 18 [] := by
  iStart as [#hctx [hu0 [hpqr [hu1 [hheap hret]]]]]
  dsimp only [RustVecU8Own]
  iDestruct hpqr as ⟨%pqrCap, %pqrBuf, [%hp [hcap [hbuf [hlen hback]]]]⟩
  rcases hp with ⟨_, hle, hc63, hbnz, _⟩
  dsimp only [ptsToU64]
  wp_steps; wp_branch hz
  · have hc0 : pqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]
    iClear hback
    iReclaimMerge [hu0 hcap hbuf hlen hu1] as hall
    wp_ret; iApply hret; iFrame
  · have hcnz : pqrCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hcnz, ↓reduceIte]
    iDestruct hback as [hbp [hbu hblk]]
    wp_steps
    iMod (reclaim_vec_backing hle) with [hbp hbu] as hbuAll
    td_free pqrBuf, pqrCap, pa, sa, [hbuAll hblk hheap], hbnz
    wp_steps
    iReclaimMerge [hu0 hcap hbuf hlen hu1] as hall
    td_jump cliHandshakeTryDecrypt_ir_19
    wp_ret; iApply hret; iFrame

private theorem td_blk16_ok
    (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit (ab 0 + 36#64) 168 ∗
      (if rcCap = 0 then emp else ptsToUninit rcBuf (104 * rcCap) ∗ m.Block rcBuf (104 * rcCap)) ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWP 16 [.i64 rcBuf] := by
  iStart as [#hctx [hu0 [hcap [hu1 [hback [hpqr [hu2 [hheap hret]]]]]]]]
  dsimp only [ptsToU64]
  wp_steps; wp_branch hz
  · have hc0 : rcCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]; iClear hback
    iReclaimMerge [hu0 hcap hu1] as hu204
    iApply (td_blk18_ok E ab retPost tailPost pqrBs pa sa); iFrame!
  · have hcnz : rcCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hcnz, ↓reduceIte]
    iDestruct hback as [hbu hblk]
    wp_steps
    have hmul : BitVec.ofNat 64 rcCap * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * rcCap) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (BitVec.zeroExtend 64 104#32).toNat = 104 from rfl,
          ofNat64_toNat (by omega), ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmul]
    td_free rcBuf, (104 * rcCap), pa, sa, [hbu hblk hheap], hbnz
    wp_steps
    td_jump cliHandshakeTryDecrypt_ir_17
    iReclaimMerge [hu0 hcap hu1] as hu204
    iApply (td_blk18_ok E ab retPost tailPost pqrBs pa sa); iFrame!

private theorem td_blk15_loop_ok
    (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64)
    (chs : List ProtoChainData) (doneN : Nat) (hsum : doneN + chs.length ≤ rcCap)
    (hcnz : chs ≠ []) (hcap_nz : rcCap ≠ 0) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit (ab 0 + 36#64) 168 ∗
      ptsToUninit rcBuf (104 * doneN) ∗
      ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * doneN)) .full chs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (doneN + chs.length))) (104 * (rcCap - (doneN + chs.length))) ∗
      m.Block rcBuf (104 * rcCap) ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWP 15
      [.i64 (rcBuf + BitVec.ofNat 64 (104 * doneN)), .i64 (BitVec.ofNat 64 chs.length), .i64 rcBuf] := by
  induction chs generalizing doneN with
  | nil => exact absurd rfl hcnz
  | cons ch rest ih =>
    simp only [List.length_cons, ProtoChainSliceOwn] at hsum ⊢
    iStart as [#hctx [hu0 [hcap [hu1 [hdone [[hch hrest] [hrem [hblk [hpqr [hu2 [hheap hret]]]]]]]]]]]
    wp_steps
    td_exec 27, 1, 0, (E.dropChainOk (rcBuf + BitVec.ofNat 64 (104 * doneN)) ch pa sa), dropGlueChainSpec, [hch hheap] by
      iSplitL []; · iPureIntro; rfl
      iFrame
    iIntros [hchu hheap]
    wp_steps
    iDestruct (u_merge (m := 104 * doneN) (n := 104) (k := 104 * (doneN + 1)) (by omega) rfl) with [hdone hchu] as hdone'
    have hsub : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    wp_branch hne
    · cases rest with
      | nil => simp at hne
      | cons ch2 rest2 =>
        rw [hsub, show 104 * doneN + 104 = 104 * (doneN + 1) by omega]
        have hsum' : doneN + 1 + (ch2 :: rest2).length = doneN + ((ch2 :: rest2).length + 1) := by simp; omega
        rw [← hsum']
        iApply (ih (doneN + 1) (by simp at hsum ⊢; omega) (by simp))
        iFrame!
    · have hnil : rest = [] := by
        have h1 : BitVec.ofNat 64 (rest.length + 1) = 1#64 := by simpa [bne_eq_false_iff_eq] using hne
        have hlen1 := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat] at hlen1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.zero_add]; iClear hrest
      iDestruct (u_merge (m := 104 * (doneN + 1)) (n := 104 * (rcCap - (doneN + 1)))
        (k := 104 * rcCap) (by omega) rfl) with [hdone' hrem] as hfull
      iApply (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
      simp only [hcap_nz, ↓reduceIte]; iFrame!

private theorem td_blk13_ok
    (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) :
    (ctx ∗ TdErrSret sretPtr w0 tail40,
      ptsToUninit (ab 0) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 228#64) 104 ∗ ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 13 [.i64 sretPtr, .i64 w0] := by
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hb1 : ((tail40.drop 16).take 8).length = 8 := by simp [ht40]
  have hb2 : (tail40.drop 24).length = 16 := by simp [ht40]
  iStart as [#hctx [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [ht40p [hu372 [hheap hret]]]]]]]]]]]
  dsimp only [VecProtoChainOwn]
  iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hp [hcap [hbuf [hlen hback]]]]⟩
  rcases hp with ⟨_, hrc_le, hrc63, h104, hbnz, _, _⟩
  iEq ht40p, ptsTo_split3 16 8 (by omega) (by omega)
  iDestruct ht40p as [hb0p [hb1p hb2p]]; iNormAb [hb1p hb2p]
  iEq hb1p, by rw [← leBytes64_word64_exact hb1]
  dsimp only [ptsToU64]
  iSplitU hsret [8, 16, 8, 16] as [hs0 hs1 hs2 hs3]
  iSplitU hu228 [64, 16, 8, 16] as [hu228a hu292 hu308 hu316]
  iNormAb [hbuf hlen]
  wp_steps; wp_lp64 hbuf hlen
  iW128 hs1 hb0; iW128 hs3 hb2
  iEq hs2, by rw [leBytes64_word64_exact hb1, show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 by bv_omega]
  iEq hs3, by rw [show sretPtr + 32#64 = (sretPtr + 8#64) + 24#64 by bv_omega]
  iCombine hs1 hs2 hs3 as hsTail
  iEq hsTail, ptsTo_join3 16 8 (by omega) (by omega)
  iCombine hs0 hsTail as hsErrIn; iApplyWand hwand hsErrIn as herr
  iReclaimMerge [hbuf hlen hu52] as hu36
  iReclaimMerge [hu228a hu292 hu308 hu316 hb0p hb1p hb2p hu372] as hu228All
  wp_branch hlen0
  · have hnil : chs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hlen0))
    subst hnil; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    iApply (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
    dsimp only [ptsToU64]; iFrame
    iSplitL [hback]; · by_cases h0 : rcCap = 0 <;> simp [h0] <;> iExact hback
    iIntros [hh hall]; iApply hret; dsimp only [PollReadyVecResultOwn]; iFrame
  · have hcnz : chs ≠ [] := by intro h0; subst h0; simp at hlen0
    have hcap_nz : rcCap ≠ 0 := by cases chs with | nil => exact absurd rfl hcnz | cons _ _ => simp at hrc_le; omega
    simp only [hcap_nz, ↓reduceIte]
    iDestruct hback as [hsl [hrem hblk]]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_14
    have hloop := td_blk15_loop_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz
      chs 0 (by omega) hcnz hcap_nz
    rw [show rcBuf + BitVec.ofNat 64 (104 * 0) = rcBuf by simp,
        show ptsToUninit rcBuf (104 * 0) = emp by rw [Nat.mul_zero]; exact AtomSep.ptsToUninit_zero rcBuf,
        Nat.zero_add] at hloop
    iApply (hloop); dsimp only [ptsToU64]; iFrame
    iIntros [hh hall]; iApply hret; dsimp only [PollReadyVecResultOwn]; iFrame

private theorem td_blk12_ok
    (sretPtr w0 w28 w8 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40)
    (hw28 : leBytes32 (w28.truncate 32) = (tail40.drop 16).take 4)
    (hw8 : leBytes32 (w8.truncate 32) = tail40.drop 36) :
    (ctx ∗ TdErrSret sretPtr w0 tail40,
      ptsToUninit (ab 0) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 228#64) 432 ∗
      ptsTo (ab 0 + 660#64) .full ((tail40.drop 20).take 16) ∗
      ptsTo (ab 0 + 676#64) .full (tail40.take 16) ∗
      ptsToUninit (ab 0 + 692#64) 688 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 12 [.i64 w28, .i64 w8, .i64 sretPtr, .i64 w0] := by
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hc16 : ((tail40.drop 20).take 16).length = 16 := by simp [ht40]
  iStart as [#hctx [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [hc16p [hb0p [hu692 [hheap hret]]]]]]]]]]]]
  iSplitU hu228 [104, 16, 4, 16, 4, 288] as [hu228a hu332a hu348 hu352 hu368a hu372a]
  iSplitU hu692 [112, 16, 16, 544] as [hu692a hu804 hu820 hu836]
  wp_steps
  iReclaimMerge [hu804 hu820] as hu804_32
  wp_spq32 hu804_32 as [hu804 hu820]
  td_jump cliHandshakeTryDecrypt_ir_12
  iEq hu332a, by rw [show BitVec.ofNat 64 (292 + 40) = 332#64 from rfl, leBytes128_word128_exact hb0]
  iEq hu348, by rw [hw28, ← ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl]
  iEq hu352, by rw [show BitVec.ofNat 64 (292 + 60) = 352#64 from rfl, leBytes128_word128_exact hc16, ← ab_add (ab 0) (a := 332) (b := 20) (c := 352) rfl]
  iEq hu368a, by rw [hw8, ← ab_add (ab 0) (a := 332) (b := 36) (c := 368) rfl]
  iCombine hu332a hu348 hu352 hu368a as ht40p
  iEq ht40p, ptsTo_join4 16 4 16 (by omega) (by omega)
  iReclaimMerge [hu372a hc16p hb0p hu692a hu804 hu820 hu836] as hu372All
  iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40); iFrame!

private theorem td_blk11_ok
    (x2 sretPtr : BitVec 64) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 11 [.i64 x2, .i64 sretPtr] := by
  iStart as [#hctx [hsret [hu0 [hrcs [hu52 [hpqr [hu228 [hheap hret]]]]]]]]
  wp_steps; td_jump cliHandshakeTryDecrypt_ir_11
  iSplitU hu228 [432, 16, 16, 688] as [hu228a hu660 hu676 hu692]
  iMaterialize hu660 as ⟨%c16, %hc16, hc16p⟩
  iMaterialize hu676 as ⟨%b0, %hb0, hb0p⟩
  let w0 : BitVec 64 := (0x18#64 &&& 0x0000ffffffffffff#64 ||| 0x8000000000000000#64) - 0x4#64
  let w8 : BitVec 64 := 0x18#64 &&& 0x0000ffffffffffff#64 ||| 0x8000000000000000#64
  let tail40 := b0 ++ leBytes32 (x2.truncate 32) ++ c16 ++ leBytes32 (w8.truncate 32)
  have ht40 : tail40.length = 40 := by simp [tail40, hb0, hc16, leBytes32]
  have hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 20 := by decide
  have hb0_eq : tail40.take 16 = b0 := by dsimp only [tail40]; rw [List.append_assoc, List.append_assoc, List.take_left' hb0]
  have hm4_eq : (tail40.drop 16).take 4 = leBytes32 (x2.truncate 32) := by
    dsimp only [tail40]; rw [List.append_assoc, List.append_assoc, List.drop_left' hb0, List.take_left' (by rfl)]
  have hc16_eq : (tail40.drop 20).take 16 = c16 := by
    dsimp only [tail40]; rw [List.append_assoc, List.drop_left' (by simp [hb0, leBytes32]), List.take_left' hc16]
  have he4_eq : tail40.drop 36 = leBytes32 (w8.truncate 32) := by
    dsimp only [tail40]; rw [List.drop_left' (by simp [hb0, hc16, leBytes32])]
  iDestruct (spe_copy_wand m.Block sretPtr 20 tail40 hsret48 (by decide) ht40) as hwand
  rw [← hw0]
  iApply (td_blk12_ok E ab retPost tailPost sretPtr w0 x2 w8 tail40 chs pqrBs pa sa ht40 hm4_eq.symm he4_eq.symm)
  rw [hb0_eq, hc16_eq]; iFrame!

private theorem td_blk63_ok
    (sretPtr w0 bufPtr : BitVec 64) (bufCap : Nat) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) (hbuf_nz : bufPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit bufPtr bufCap ∗ m.Block bufPtr bufCap ∗
      TdErrSret sretPtr w0 tail40, ptsToUninit (ab 0) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 228#64) 104 ∗ ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 63 [.i64 bufPtr, .i64 (BitVec.ofNat 64 bufCap), .i64 sretPtr, .i64 w0] := by
  iStart as [#hctx [hbu [hblk [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [ht40p [hu372 [hheap hret]]]]]]]]]]]]]
  wp_steps; td_free bufPtr, bufCap, pa, sa, [hbu hblk hheap], hbuf_nz
  wp_steps; td_jump cliHandshakeTryDecrypt_ir_63
  iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40); iFrame!

private theorem td_blk29_ok
    (sretPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pt : List (BitVec 8)) (pa sa : Nat)
    (hab : TdHab ab) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
      ptsToUninit (ab 0) 28 ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 40 ∗ RustVecU8Own m.Block (ab 0 + 332#64) .full pt ∗
      ptsToUninit (ab 0 + 356#64) 1024 ∗ m.Heap pa sa ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWP 29 [.i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hstate [hu0 [htr [hu292 [hpt [hu356 [hheap hret]]]]]]]]]
  iDestruct (reloc_vecU8 m.Block .full pt (ab 0 + 332#64) (sretPtr + 8#64) (by bv_omega)) with [hpt] as ⟨%pt24, [%hpt24 [hpt24p hptWand]]⟩
  have hpt16 : (pt24.take 16).length = 16 := by simp [hpt24]
  have hpt8 : (pt24.drop 16).length = 8 := by simp [hpt24]
  iEq hpt24p, ptsTo_split2 (bs := pt24) (n := 16) (by omega) (by omega)
  iDestruct hpt24p as [hpt16p hpt8p]; iNormAb [hpt8p]
  iEq hpt8p, by rw [← leBytes64_word64_exact hpt8]
  iDestruct (HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr (ab 0 + 28#64) (ab 0 + 372#64)
    (ab0_off_bound hab (off := 372) (len := 264) (by omega))) with [htr] as ⟨%tr264, [%htr264 [htr264p htrWand]]⟩
  iSplitU hsret [8, 16, 8, 16] as [hs0 hs1 hs2 hs3]
  iSplitU hu292 [16, 8, 16] as [hu292a hu308 hu316]
  iSplitU hu356 [16, 264, 744] as [hu356a hu372 hu636]
  wp_steps; iW128 hs1 hpt16
  td_exec 24, 3, 1, (E.memcpyOk .full tr264), memcpyUninitSpec, [hu372 htr264p] by
    iSplitL []; · iPureIntro; exact ⟨by rw [htr264]; rfl, ab0_off_bound hab (off := 372) (len := 264) (by omega),
      ab0_off_bound hab (off := 28) (len := 264) (by omega)⟩
    iFrame
  iIntros %_mc [htrDst [htrSrc %_hmc]]
  iEq htrSrc, (rfl : _ = ptsTo (ab 0 + 28#64) .full tr264)
  iApplyWand htrWand htrDst as htrAt372
  wp_steps
  td_exec 16, 2, 0, (E.pext.tr_apply_to_session_ok (ab 0 + 372#64) statePtr tr sd pa sa), trApplyToSessionStateSpec, [htrAt372 hstate hheap] by
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hpa, hsa⟩
    iFrame
  iIntros ⟨%pa1, %sa1, [%hp1 [htrU [hstate' hheap']]]⟩
  rcases hp1 with ⟨hpa1, hsa1⟩
  wp_steps
  td_exec 11, 1, 1, (E.pext.session_state_clear_unack_ok statePtr (applyTrProto tr sd) pa1 sa1), clearUnackPreKeyMsgSpec, [hstate' hheap'] by
    iSplitL []; · iPureIntro; rfl
    iFrame
  iIntros %_cu [hstate'' hheap'']
  iMaterialize hs3 as ⟨%pad16, %hpad16, hpad16p⟩
  iReclaimMerge [hu0 htrSrc hu292a hu308 hu316 hpt16p hpt8p hu356a htrU hu636] as hall
  wp_steps; td_jump cliHandshakeTryDecrypt_ir_29; wp_ret
  iEq hs2, by rw [leBytes64_word64_exact hpt8, show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 by bv_omega]
  iCombine hs1 hs2 as hsPt24
  iEq hsPt24, (ptsTo_split2 (bs := pt24) (n := 16) (by omega) (by omega)).symm
  iApplyWand hptWand hsPt24 as hptVec
  iApply hret; iExists pa1, sa1; iSplit; · exact ⟨hpa1, hsa1⟩
  iSplitL [hs0 hptVec hpad16p]
  · dsimp only [PollReadyVecResultOwn, ptsToU64, Protocol.DefsLayout.resultOkNeg2Word]
    iExists pad16; iSplit; · exact ⟨hsret48, hpad16⟩
    iFrame
  · iFrame

/-! ## 5. Stage 1 (`is_self_send`: blks 0–7, 34) -/

private theorem td_blk3_ok
    (w0 w1 statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 1352 ∗
      ((ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ ptsToUninit (ab 0 + 28#64) 1352) -∗
        tdWP 8
          [.i64 statePtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32])) ⊢
    tdWP 3
      [.i64 w0, .i64 w1, .i64 statePtr, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32] := by
  iStart as [#hctx [hu0 [hsender [hu28 hk8]]]]
  iDestruct (E.maxLogOff) with [#hctx] as #hlog
  dsimp only [ptsToU64, maxLogLevelFilterSym]
  iSplitU hu28 [968, 8, 8, 240, 8, 120] as [hu28a hu996 hu1004 hu1012a hu1252 hu1260]
  wp_steps
  rw [show BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64 from rfl]
  wp_steps
  rw [show (tdCfg pl m pops).symAddr 29 = pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" from rfl]
  wp_steps; wp_branch hlt
  · wp_steps
    td_jump cliHandshakeTryDecrypt_ir_5
    iReclaimMerge [hu28a hu996 hu1004 hu1012a hu1252 hu1260] as hu28All
    iApply hk8; iFrame
  · exfalso; exact absurd (by decide : (0#64 : BitVec 64) < 2#64) (by simp at hlt)

private theorem td_blk2_ok
    (w0 w1 statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 352 ∗
      ptsToU64 (ab 0 + 380#64) .full w0 ∗ ptsToU64 (ab 0 + 388#64) .full w1 ∗
      ptsToUninit (ab 0 + 396#64) 984 ∗
      ((ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ ptsToUninit (ab 0 + 28#64) 1352) -∗
        tdWP 8
          [.i64 statePtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32])) ⊢
    tdWP 2
      [.i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32] := by
  iStart as [#hctx [hu0 [hsender [hu28 [hw0 [hw1 [hu396 hk8]]]]]]]
  dsimp only [ptsToU64]
  wp_steps
  wp_lp64 hw0 hw1
  td_jump cliHandshakeTryDecrypt_ir_2
  iReclaimMerge [hu28 hw0 hw1 hu396] as hu28All
  iApply (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr)
  iFrame!

private theorem td_blk6_none_ok
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (localIk : IdentityKey) (pad54 : List (BitVec 8)) (h54 : pad54.length = 54) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗
      ptsToU8 (ab 0 + 372#64) .full 0#8 ∗ ptsToU8 (ab 0 + 373#64) .full 0#8 ∗
      ptsTo (ab 0 + 374#64) .full pad54 ∗ ptsToUninit (ab 0 + 428#64) 824 ∗
      IdentityKeyAt (ab 0 + 1252#64) .full localIk ∗ ptsToUninit (ab 0 + 1284#64) 96 ∗
      ((ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352) -∗
        tdWP 8
          [.i64 statePtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32])) ⊢
    tdWP 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32] := by
  iStart as [#hctx [hu0 [hsender [hu28 [ht0 [ht1 [hpad54 [hu428 [hlik [hu1284 hk8]]]]]]]]]]
  have hp0l : (pad54.take 4).length = 4 := by simp [h54]
  have hp1l : ((pad54.drop 4).take 2).length = 2 := by simp [h54]
  have hp2l : ((pad54.drop 6).take 8).length = 8 := by simp [h54]
  have hp3l : ((pad54.drop 14).take 8).length = 8 := by simp [h54]
  have hp5l : ((pad54.drop 23).take 8).length = 8 := by simp [h54]
  have hp7l : (pad54.drop 32).length = 22 := by simp [h54]
  iEq hpad54, ptsTo_split_4_2_8_8_1_8_1 (ab 0 + 374#64) pad54 (by omega) (by omega)
  iDestruct hpad54 as [hp0 [hp1 [hp2 [hp3 [hp4 [hp5 [hp6 hp7]]]]]]]
  iNormAb [hp1 hp2 hp3 hp4 hp5 hp6 hp7]
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]
  iDestruct hlik as [%_hlikB hlikP]
  iSplitU hu28 [296, 8, 1, 39] as [hu28a hu324 hu332 hu333]
  iSplitU hu428 [520, 4, 2, 298] as [hu428a hu948 hu952 hu954]
  wp_steps; wp_lp64 hp2 hp3; wp_branch hbit
  · wp_steps; td_jump cliHandshakeTryDecrypt_ir_34
    iReclaimMerge [hu28a hu324 hu332 hu333 ht0 ht1 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hu428a hu948
      hu952 hu954 hlikP hu1284] as hu28All
    iApply (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr)
    iFrame!
  · exfalso; revert hbit; decide

private theorem td_blk6_some_ok
    (hab : TdHab ab)
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR : Dfrac) (localIk remoteIk : IdentityKey) (pad22 : List (BitVec 8)) (h22 : pad22.length = 22)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗
      ptsToU8 (ab 0 + 372#64) .full 0#8 ∗ ptsToU8 (ab 0 + 373#64) .full 1#8 ∗
      IdentityKeyAt (ab 0 + 374#64) .full remoteIk ∗ ptsTo (ab 0 + 406#64) .full pad22 ∗
      ptsToUninit (ab 0 + 428#64) 824 ∗
      IdentityKeyAt (ab 0 + 1252#64) .full localIk ∗ ptsToUninit (ab 0 + 1284#64) 96 ∗
      TdAddrs,
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName⌝ -∗
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗ TdAddrs, emp) -∗
        tdWP 8
          [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32])) ⊢
    tdWP 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32] := by
  iStart as [#hctx [hu0 [hsender [hu28 [ht0 [ht1 [hrik [hpad22 [hu428 [hlik [hu1284 [hsAddr [hrAddr hk8]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk8] as ⟨%K8, [%hK8 hk8]⟩
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]
  iDestruct hrik as [%_hrikB hrikP]
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
  let r6 := rb.getD 31 0#8
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  iEq hrikP, ptsTo_split_4_2_8_8_1_8_1 (ab 0 + 374#64) rb (by omega) (by omega)
  iDestruct hrikP as [hr0p [hr1p [hr2p [hr3p [hr4p [hr5p [hr6p hr7p]]]]]]]
  iNormAb [hr1p hr2p hr3p hr4p hr5p hr6p]; iClear hr7p
  iSplitU hu28 [296, 8, 1, 39] as [hu28a hu324 hu332 hu333]
  iSplitU hu428 [520, 4, 2, 298] as [hu428a hu948 hu952 hu954]
  wp_steps; wp_lp64 hr2p hr3p; wp_branch hbit
  · exfalso; revert hbit; decide
  · iMod (u_reclaim1 _ _) with [ht0] as hm372
    iReclaimMerge [hm372 ht1 hr0p hr1p hr2p hr3p hr4p hr5p hr6p hpad22] as hu372All
    iSplitU hu372All [8, 1, 47] as [hu372a hu380 hu381]
    iSplitU hu28a [4, 2, 1, 8, 8, 8, 1, 264] as [hu28_4 hu32 hu34 hu35_8 hu43 hu51 hu59_1 hu60]
    dsimp only [ptsToU64]; wp_steps
    iCombine hu372a hu380 as h372_9
    iEq h372_9, ((by
      rw [leBytes64_word64_exact hr2, word64_trunc8 hr3, leBytes64_word64_exact (by simp [hr2]),
          ptsTo_join_step (by rw [hr2]; bv_omega) (by simp [hr2]),
          show r2 ++ [r3.getD 0 0#8] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) by
            conv_lhs => rw [← List.take_append_drop 1 r2]
            rw [show r2.take 1 = [r2.getD 0 0#8] from by simpa using list_take1_drop r2 0 0#8 (by omega), List.append_assoc],
          ptsTo_append (by simp [hr2])]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]) :
      _ = (ptsTo (ab 0 + 372#64) .full [r2.getD 0 0#8] ∗
        ptsTo (ab 0 + 373#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0))))
    iDestruct h372_9 as [h372_1 h373_8]
    wp_steps
    iEq hu28_4, by rw [leBytes32_word32_exact hr0]
    iEq hu32, by rw [trunc16_zext32, trunc16_zext32, leBytes16_word16_exact hr1]
    iEq hu34, by rw [word64_trunc8 hr2]
    iEq hu35_8, by rw [leBytes64_word64_exact (by simp [hr2])]
    iEq hu43, by rw [extr64_8_bytes hr3, leBytes64_word64_exact (by simp [hr3])]
    iEq hu51, by rw [leBytes64_word64_exact hr5]
    iCombine hu28_4 hu32 hu34 hu35_8 hu43 hu51 hu59_1 as hrikParts
    iEq hrikParts, ((by
      have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3[0]?.getD 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
        have h1 : [r2.getD 0 0#8] ++ r2.drop 1 = r2 := by
          conv_rhs => rw [← List.take_append_drop 1 r2]
          congr 1; simpa using (list_take1_drop r2 0 0#8 (by omega)).symm
        have h2 : [r3[0]?.getD 0#8] ++ r3.drop 1 = r3 := by
          conv_rhs => rw [← List.take_append_drop 1 r3]
          congr 1; simpa using (list_take1_drop r3 0 0#8 (by omega)).symm
        have h3 : [r4] = (rb.drop 22).take 1 := (list_take1_drop rb 22 0#8 (by omega)).symm
        have h4 : [r6] = rb.drop 31 := by
          rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
          exact (list_take1_drop rb 31 0#8 (by omega)).symm
        simp only [List.append_assoc]; rw [← List.append_assoc [r2.getD 0 0#8], h1, ← List.append_assoc [r3[0]?.getD 0#8], h2, h3, h4]
        dsimp only [r0, r1, r2, r3, r5]
        rw [show rb.drop 31 = (rb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 23 = (rb.drop 22).drop 1 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 22 = (rb.drop 14).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 14 = (rb.drop 6).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 6 = (rb.drop 4).drop 2 by simp [List.drop_drop], List.take_append_drop,
            List.take_append_drop]
      rw [ptsTo_join_step (by rw [hr0]; bv_omega) (by simp [hr0, hr1]),
          ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1]),
          ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
          ptsTo_join_step (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
          ptsTo_join_step (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
          ptsTo_join_step (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5])]
      exact congrArg (ptsTo (ab 0 + 28#64) .full) hcat) :
      _ = ptsTo (ab 0 + 28#64) .full rb)
    iDestruct (pack_ik_ab0 hab (off := 28) (by omega) remoteIk) with [hrikParts] as hrikAt28
    iKeep [hlik hrAddr hrikAt28 hsAddr] in
      td_exec 4, 4, 1, (E.pext.identity_key_same_account_ok (ab 0 + 1252#64) receiverPtr (ab 0 + 28#64) senderPtr .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32), identityKeyIsSameAccountSpec, [hlik hrAddr hrikAt28 hsAddr] by
        iSplit; · exact ⟨rfl, rfl, rfl, rfl⟩
        dsimp only [IdentityKeyAt, PublicKeyAt]; iFrame
      iIntros %resW [%hresW [hlik [hrAddr [hrikAt28 hsAddr]]]]
      change resW = _ at hresW
      wp_steps; td_jump cliHandshakeTryDecrypt_ir_7
    dsimp only [IdentityKeyAt, PublicKeyAt]
    iDestruct hlik as [%_h1 hlikP]; iDestruct hrikAt28 as [%_h2 hrikP]
    iReclaimMerge [hrikP hu60 hu324 hu332 hu333 h372_1 h373_8 hu381 hu428a hu948 hu952 hu954 hlikP hu1284] as hu28All
    have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
        isSameAccountBool localIk recipientName remoteIk senderName := by
      rw [zext64_trunc32, hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
    iDestruct (hK8) with [hk8] as hk8
    iSpecialize hk8 with (BitVec.zeroExtend 64 (resW.truncate 32)) %hres_bool
    iApply hk8; iFrame

private theorem td_blk0_to_8_ok
    (hab : TdHab ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63) :
    (ctx ∗ ptsToUninit (ab 0) 1380 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ TdAddrs,
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName⌝ -∗
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        tdWP 8
          [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
           .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
           .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32))])) ⊢
    tdWP 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType] := by
  iStart as [#hctx [huAll [hstate [hsAddr [hrAddr hk8]]]]]
  iSplitU huAll [20, 8, 344, 56, 952] as [hu0 hu20 hu28 hu372_56 hu428]
  wp_steps
  td_sret 9, 1, (E.pext.session_state_local_ik_ok (ab 0 + 372#64) statePtr .full sd), sessionStateLocalIkSpec, [hu372_56 hstate] by
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩
    iFrame
  iIntros [hlikRes hstate]
  cases hlik : decodeIdentityKey sd.localIdentityPublic with
  | error err =>
    dsimp only [LocalIkResultOwn, ptsToU8]
    iDestruct hlikRes as ⟨%pad7, %tail32, %w0, %w1, [%hp [htag [hpad7 [hw0 [hw1 htail32]]]]]⟩
    rcases hp with ⟨_, h7, h32⟩
    wp_steps; wp_branch heq
    · iMod (u_reclaim1 _ _) with [htag] as hr372
      iMod (ptsTo_reclaim_len 32 h32) with [htail32] as hr396
      iReclaimMerge [hu28 hr372 hpad7] as hu28_352
      iNormAb [hw0 hw1 hr396]
      iReclaimMerge [hr396 hu428] as hu396_984
      have hf : evalIsSelfSend sd recipientName senderName = false := by simp [evalIsSelfSend, hlik]
      iApply (td_blk2_ok E ab retPost tailPost w0 w1 statePtr sretPtr smPtr
        (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
        (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr)
      dsimp only [ptsToU64]; iFrame
      iIntros [hu0 [hsender hu28All]]
      iSpecialize hk8 with (BitVec.zeroExtend 64 0#32); iApply hk8
      iSplit; · rw [hf]; decide
      iFrame
    · exfalso; revert heq; decide
  | ok localIk =>
    dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
    iDestruct hlikRes as ⟨%pad23, [%hp23 [htag [[%_hlikB hlikP] hpad23]]]⟩
    rcases hp23 with ⟨_, h23⟩
    wp_steps; wp_branch heq
    · exfalso; revert heq; decide
    · let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      have hl0 : (lb.take 4).length = 4 := by simp [hlb32]
      have hl1 : ((lb.drop 4).take 3).length = 3 := by simp [hlb32]
      have hl2 : ((lb.drop 7).take 8).length = 8 := by simp [hlb32]
      have hl3 : ((lb.drop 15).take 8).length = 8 := by simp [hlb32]
      have hl4 : ((lb.drop 23).take 8).length = 8 := by simp [hlb32]
      iNormAb [hlikP hpad23]
      iEq hlikP, ((by
        rw [ptsTo_split5 4 3 8 8 (bs := lb) (by omega) (by omega),
            ptsTo_split2 (bs := lb.drop 23) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
            show (lb.drop 23).drop 8 = [lb.getD 31 0#8] by
              rw [List.drop_drop, ← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
              exact list_take1_drop lb 31 0#8 (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]) :
        ptsTo (ab 0 + 373#64) .full lb =
          (ptsTo (ab 0 + 373#64) .full (lb.take 4) ∗ ptsTo (ab 0 + 377#64) .full ((lb.drop 4).take 3) ∗
           ptsTo (ab 0 + 380#64) .full ((lb.drop 7).take 8) ∗ ptsTo (ab 0 + 388#64) .full ((lb.drop 15).take 8) ∗
           ptsTo (ab 0 + 396#64) .full ((lb.drop 23).take 8) ∗ ptsTo (ab 0 + 404#64) .full [lb.getD 31 0#8]))
      iDestruct hlikP as [hl0p [hl1p [hl2p [hl3p [hl4p hl5p]]]]]
      iSplitU hu428 [648, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96] as
        [hu428a hu1076 hu1084 hu1085a hu1252 hu1256 hu1259_8 hu1267 hu1275 hu1283_1 hu1284]
      wp_steps
      iCombine hl0p hl1p as h373_7
      iEq h373_7, ((by
        rw [ptsTo_join_step (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
            show lb.take 4 ++ (lb.drop 4).take 3 = lb.take 3 ++ (lb.drop 3).take 4 by
              have h7a : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
                rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              have h7b : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
                rw [← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              rw [← h7a, h7b],
            ptsTo_append (by simp [hlb32])]; simp [hlb32]) :
        _ = (ptsTo (ab 0 + 373#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 376#64) .full ((lb.drop 3).take 4)))
      iDestruct h373_7 as [h373_3 h376_4]
      wp_steps; wp_lp64 hl3p hl4p
      rw [show BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64 from rfl]
      wp_steps
      iEq hu1252, ((by
        rw [leBytes32_word32_exact hl0, ptsTo_split2 (bs := lb.take 4) (n := 3) (by omega) (by omega),
            List.take_take, Nat.min_eq_left (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]) :
        _ = (ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 1255#64) .full ((lb.take 4).drop 3)))
      iDestruct hu1252 as [h1252_3 h1255_1]
      have hl0d : ((lb.take 4).drop 3).length = 1 := by simp [hl0]
      iReclaimMerge [h1255_1 hu1256] as hu1255_4
      wp_steps
      rw [show BitVec.ofNat 64 (1380 + 18446744073709551519) = 1283#64 from rfl]
      wp_steps
      have hlb_t3 : (lb.take 3).length = 3 := by simp [hlb32]
      have hlb_m4 : ((lb.drop 3).take 4).length = 4 := by simp [hlb32]
      iReclaimMerge [htag h373_3 h376_4 hl2p hl3p hl4p hl5p hpad23] as hu372_56
      iReclaimMerge [hu428a hu1076 hu1084 hu1085a] as hu428_824
      iNormAb [hu1255_4 hu1259_8 hu1267 hu1275]
      iEq hu1255_4, by rw [leBytes32_word32_exact hlb_m4]
      iEq hu1259_8, by rw [leBytes64_word64_exact hl2]
      iEq hu1267, by rw [leBytes64_word64_exact hl3]
      iEq hu1275, by rw [leBytes64_word64_exact hl4]
      iEq hu1283_1, (congrArg (ptsTo (ab 0 + 1283#64) .full) (by
        show [lb[31]?.getD 0#8] = lb.drop 31
        rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
        simpa [List.getD] using (list_take1_drop lb 31 0#8 (by omega)).symm))
      iCombine h1252_3 hu1255_4 hu1259_8 hu1267 as hlikL
      iEq hlikL, ((by
        rw [show ab 0 + 1255#64 = (ab 0 + 1252#64) + 3#64 by bv_omega,
            show ab 0 + 1259#64 = (ab 0 + 1252#64) + 7#64 by bv_omega,
            show ab 0 + 1267#64 = (ab 0 + 1252#64) + 15#64 by bv_omega,
            ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
            ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3])]
        congr 1; simp only [List.append_assoc]
        rw [show lb.take 3 ++ ((lb.drop 3).take 4 ++ ((lb.drop 7).take 8 ++ (lb.drop 15).take 8)) = lb.take 23 by
          rw [← List.take_append_drop 3 (lb.take 23), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          congr 1; rw [← List.take_append_drop 4 ((lb.drop 3).take 20), List.take_take, Nat.min_eq_left (by omega),
            List.drop_take, List.drop_drop]
          congr 1; rw [← List.take_append_drop 8 ((lb.drop 7).take 16), List.take_take, Nat.min_eq_left (by omega),
            List.drop_take, List.drop_drop]]) :
        _ = ptsTo (ab 0 + 1252#64) .full (lb.take 23))
      iCombine hlikL hu1275 hu1283_1 as hlikAll
      iEq hlikAll, ((by
        rw [show ab 0 + 1275#64 = (ab 0 + 1252#64) + 23#64 by bv_omega,
            show ab 0 + 1283#64 = (ab 0 + 1252#64) + 31#64 by bv_omega,
            ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl4]),
            ptsTo_join_step (by simp [hlb32, hl4]) (by simp [hlb32, hl4])]
        congr 1; rw [List.append_assoc, show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop],
          List.take_append_drop, List.take_append_drop]) :
        _ = ptsTo (ab 0 + 1252#64) .full lb)
      iDestruct (pack_ik_ab0 hab (off := 1252) (by omega) localIk) with [hlikAll] as hlikAt1252
      td_sret 10, 1, (E.pext.session_state_remote_ik_ok (ab 0 + 372#64) statePtr .full sd), sessionStateRemoteIkSpec, [hu372_56 hstate] by
        iSplitL []; · iPureIntro; exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
        iFrame
      iIntros [hremRes hstate]
      cases hrem : (if sd.remoteIdentityPublic.isEmpty then Except.ok none
            else (decodeIdentityKey sd.remoteIdentityPublic).map some) with
      | error err =>
        dsimp only [RemoteIkResultOwn, ptsToU8]
        iDestruct hremRes as ⟨%pad7, %tail32, %w0, %w1, [%hp [htag [hpad7 [hw0 [hw1 htail32]]]]]⟩
        rcases hp with ⟨_, h7, h32⟩
        wp_steps; wp_branch hne
        · exfalso; revert hne; decide
        · dsimp only [IdentityKeyAt, PublicKeyAt]
          iDestruct hlikAt1252 as [%_h1 hlikP]
          iMod (ptsTo_reclaim_len 32 h32) with [htail32] as hr396
          iMod (ptsTo_reclaim_len 32 localIk.publicKey.bytes.toList_length) with [hlikP] as hr1252
          iReclaimMerge [hu28 htag hpad7] as hu28_352
          iNormAb [hw0 hw1 hr396]
          iReclaimMerge [hr396 hu428_824 hr1252 hu1284] as hu396_984
          have hf : evalIsSelfSend sd recipientName senderName = false := by
            unfold evalIsSelfSend; rw [hlik]; dsimp only
            split at hrem
            · simp at hrem
            · rename_i hne_emp; simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
              cases hd : decodeIdentityKey sd.remoteIdentityPublic with
              | error _ => rfl
              | ok _ => simp [hd, Except.map] at hrem
          iApply (td_blk2_ok E ab retPost tailPost w0 w1 statePtr sretPtr smPtr
            (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
            (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr)
          dsimp only [ptsToU64]; iFrame
          iIntros [hu0 [hsender hu28All]]
          iSpecialize hk8 with (BitVec.zeroExtend 64 0#32); iApply hk8
          iSplit; · rw [hf]; decide
          iFrame
      | ok optRemote =>
        cases optRemote with
        | none =>
          have heval_eq : evalIsSelfSend sd recipientName senderName = false := by
            unfold evalIsSelfSend; rw [hlik]; dsimp only
            by_cases hemp : sd.remoteIdentityPublic.isEmpty = true
            · simp [hemp]
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
              cases hd : decodeIdentityKey sd.remoteIdentityPublic <;> simp [hd, Except.map] at hrem
          dsimp only [RemoteIkResultOwn, ptsToU8]
          iDestruct hremRes as ⟨%pad54, [%hp54 [ht0 [ht1 hpad54]]]⟩
          rcases hp54 with ⟨_, h54⟩
          iNormAb [ht1 hpad54]
          wp_steps; wp_branch hne
          · iApply (td_blk6_none_ok E ab retPost tailPost statePtr sretPtr smPtr
              (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
              (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr localIk pad54 h54)
            dsimp only [ptsToU64, ptsToU8]; iFrame
            iIntros [hu0 [hsender hu28All]]
            iSpecialize hk8 with (BitVec.zeroExtend 64 0#32); iApply hk8
            iSplit; · rw [heval_eq]; decide
            iFrame
          · exfalso; revert hne; decide
        | some rik =>
          have heval_eq : evalIsSelfSend sd recipientName senderName =
              isSameAccountBool localIk recipientName rik senderName := by
            unfold evalIsSelfSend; rw [hlik]; dsimp only
            by_cases hemp : sd.remoteIdentityPublic.isEmpty = true
            · simp [hemp] at hrem
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
              cases hd : decodeIdentityKey sd.remoteIdentityPublic with
              | error _ => simp [hd, Except.map] at hrem
              | ok r => simp [hd, Except.map] at hrem; subst hrem; rfl
          dsimp only [RemoteIkResultOwn, ptsToU8]
          iDestruct hremRes as ⟨%pad22, [%hp22 [ht0 [ht1 [hrik hpad22]]]]⟩
          rcases hp22 with ⟨_, h22⟩
          iNormAb [ht1 hrik hpad22]
          wp_steps; wp_branch hne
          · iApply (td_blk6_some_ok E ab retPost tailPost hab statePtr sretPtr smPtr
              (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
              (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr dqS dqR localIk rik pad22 h22
              senderName senderDev32 recipientName recipientDev32)
            dsimp only [ptsToU64, ptsToU8]; iFrame
            iIntros %sw %hsw [hu0 [hsender [hu28All [hsAddr [hrAddr _]]]]]
            iSpecialize hk8 with sw; iApply hk8
            iSplit; · rw [heval_eq]; exact hsw
            iFrame
          · exfalso; revert hne; decide

/-! ## 6. Stage 2a: `from_session_state`, `find_receiver_chain_key`, `create_chain` (blks 8–9, 22–23, 30–32) -/

private theorem td_blk32_ok
    (sretPtr smPtr msgType32 statePtr : BitVec 64)
    (err : SignalProtocolError) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 28 ∗ TdErrSlots chs pqrBs,
      ptsToUninit (ab 0 + 228#64) 152 ∗ SignalProtocolErrorOwn m.Block (ab 0 + 380#64) .full err ∗
      ptsToUninit (ab 0 + 428#64) 952 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 32 [.i64 sretPtr, .i64 smPtr, .i64 msgType32, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0 [hrcs [hu52 [hpqr [hu228 [herr [hu428 [hheap hret]]]]]]]]]]
  iDestruct (speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 380#64) (dst := sretPtr) (err := err) hsret48)
    with [herr] as ⟨%w0, %tail40, [%hp [hw0 [ht40p hwand]]]⟩
  rcases hp with ⟨ht40, hw0_ne⟩
  have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
  have hm4 : ((tail40.drop 16).take 4).length = 4 := by simp [ht40]
  have hc16 : ((tail40.drop 20).take 16).length = 16 := by simp [ht40]
  have he4 : (tail40.drop 36).length = 4 := by simp [ht40]
  iNormAb [ht40p]
  iEq ht40p, ptsTo_split4 16 4 16 (by omega) (by omega)
  iDestruct ht40p as [hb0p [hm4p [hc16p he4p]]]; iNormAb [hm4p hc16p he4p]
  dsimp only [ptsToU64]
  iSplitU hu428 [232, 16, 16, 688] as [hu428a hu660 hu676 hu692]
  wp_steps; iW128 hu660 hc16; iW128 hu676 hb0; wp_branch hne
  · iMod (u_reclaim8 _ _) with [hw0] as hr380
    iReclaimMerge [hu228 hr380 hb0p hm4p hc16p he4p hu428a] as hu228All
    iApply (td_blk12_ok E ab retPost tailPost sretPtr w0
      (BitVec.zeroExtend 64 (word32OfBytesLE ((tail40.drop 16).take 4) 0))
      (BitVec.zeroExtend 64 (word32OfBytesLE (tail40.drop 36) 0))
      tail40 chs pqrBs pa sa ht40
      (by rw [zext64_trunc32, leBytes32_word32_exact hm4])
      (by rw [zext64_trunc32, leBytes32_word32_exact he4]))
    iFrame!
  · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne; exact hw0_ne (by bv_omega)

private theorem td_blk30_none_ok
    (sretPtr statePtr smPtr msgType32 ckMid4 receiverPtr senderPtr : BitVec 64)
    (smCounter : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = none) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full smCounter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 1088 ∗ m.Heap pa sa ∗ TdErrPost sretPtr pa sa) ⊢
    tdWP 30 [.i64 smPtr, .i64 msgType32, .i64 ckMid4, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hheap hret]]]]]]]]]]
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  iDestruct htr as [%_hb264 [hrs [hpqr [hlik hrik]]]]
  iDestruct hrs as ⟨%pad, [%hpadP [hrcs [hosc [hrk [hmfj [hpc hpad]]]]]]⟩
  rcases hpadP with ⟨_, hpad⟩
  rw [hsc]; dsimp only [OptSenderChainAt, IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64]
  iDestruct hosc as ⟨%tail100, [%ht100P [htag htail100]]⟩
  iDestruct hlik as [%_hlikB hlikP]; iDestruct hrik as [%_hrikB hrikP]
  rcases ht100P with ⟨_, ht100⟩
  iNormAb [htag htail100 hrk hmfj hpc hpad hpqr hlikP hrikP]
  wp_steps; wp_branch hne
  · iMod (u_reclaim8 _ _) with [hrecv] as hr4
    iReclaimMerge [hu0 hr4 hcnt hu16 hsender] as hu0_28
    have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
    iReclaimMerge [htag htail100 hrk hmfj hpc hpad] as hu52_152
    iReclaimMerge [hlikP hrikP hu292] as hu228_1152
    iSplitU hu228_1152 [448, 8, 8, 688] as [hu228a hu676 hu684 hu692]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_44
    iReclaimMerge [hu228a hu676 hu684 hu692] as hu228All
    iApply (td_blk11_ok E ab retPost tailPost ckMid4 sretPtr
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa sa hsret48)
    iFrame!
  · exfalso; revert hne; decide

private theorem td_blk30_some_ok
    (hab : TdHab ab)
    (sretPtr statePtr smPtr msgType32 ckMid4 receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (sm : SignalMessage) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ TdHdr0,
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 1088 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜(pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1) -∗
          tdWP 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]))) ⊢
    tdWP 30 [.i64 smPtr, .i64 msgType32, .i64 ckMid4, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hsmPk [hheap hk]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K30, [%hK30 hk]⟩
  iDestruct (unfold_tr_someSc_ab0 m.Block (ab 0) tr oldSc hsc) with [htr] as
    ⟨%pad, [%hpad [hrcs [htag [hpk [hsk0 [hsk1 [hck [hrk0 [hrk1 [hmfj [hpc [hpad [hpqr [hlik hrik]]]]]]]]]]]]]]⟩
  wp_steps; wp_branch hne
  · exfalso; revert hne; decide
  · let skBs := oldSc.ratchetKey.privateKey.bytes.toList
    let rkBs := keyToBytes32 tr.ratchet.rootKey
    have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
    have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
    have hsk_t : (skBs.take 16).length = 16 := by simp [hsk32]
    have hsk_d : (skBs.drop 16).length = 16 := by simp [hsk32]
    have hrk_t : (rkBs.take 16).length = 16 := by simp [hrk32]
    have hrk_d : (rkBs.drop 16).length = 16 := by simp [hrk32]
    iSplitU hu292 [80, 72, 440, 16, 16, 16, 16, 432] as
      [hu292a hu372_72 hu444_440 hu884 hu900 hu916 hu932 hu948]
    wp_steps; wp_spq_w hu884 hu900 hsk_t, hsk_d; wp_spq_w hu916 hu932 hrk_t, hrk_d
    iCombine hu884 hu900 as h884_32
    iEq h884_32, (by rw [← ab_add (ab 0) (a := 884) (b := 16) (c := 900) rfl, ptsTo_join_16_16 hsk32] : _ = ptsTo (ab 0 + 884#64) .full skBs)
    iDestruct (pack_priv_ab0 hab (off := 884) (by omega) oldSc.ratchetKey.privateKey) with [h884_32] as h884_priv
    iCombine hu916 hu932 as h916_32
    iEq h916_32, (by rw [← ab_add (ab 0) (a := 916) (b := 16) (c := 932) rfl, ptsTo_join_16_16 hrk32] : _ = ptsTo (ab 0 + 916#64) .full rkBs)
    td_sret 12, 3, (E.pext.root_key_create_chain_ok (ab 0 + 372#64) (ab 0 + 916#64) (smPtr + 0x38#64) (ab 0 + 884#64) .full dqSm .full rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey pa sa), rootKeyCreateChainSpec, [hu372_72 h916_32 hsmPk h884_priv hheap] by
      iSplit
      · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 916) (by omega), hrk32,
          ab0_off_bound hab (off := 916) (len := 32) (by omega),
          by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
          ab0_off_bound hab (off := 372) (len := 72) (by omega), hpa, hsa⟩
      · iFrame
    iIntros ⟨%pa1, %sa1, [%hpa1s [hccRes [h916_32 [hsmPk [h884_priv hheap]]]]]⟩
    rcases hpa1s with ⟨hpa1, hsa1⟩
    dsimp only [PrivateKeyAt]; iDestruct h884_priv as [%_h884b h884_32]
    iReclaimMerge [hu444_440 h884_32 h916_32 hu948] as hu444_936
    cases hcc : pops.createChainEval rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey with
    | ok pair =>
      rcases pair with ⟨rk1, recvCk⟩
      dsimp only [CreateChainResultOwn, ptsToU32]
      iDestruct hccRes as [%hccP [hcct [hcrk hcck]]]
      wp_steps; wp_branch hbit
      · iCombine hsk0 hsk1 as hskAll
        iEq hskAll, (by rw [← ab_add (ab 0) (a := 88) (b := 16) (c := 104) rfl, ptsTo_join_16_16 hsk32] : _ = ptsTo (ab 0 + 88#64) .full skBs)
        iCombine hrk0 hrk1 as hz32p
        iEq hz32p, (by rw [ptsTo_join_step (by simp [leBytes128, leBytes64]) (by decide)]; rfl : _ = ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8))
        iMod (ptsTo_reclaim_len 4 hpad) with [hpad] as hu200
        iEq hcrk, congrArg (fun p => ptsTo p .full rk1) (show ab 0 + BitVec.ofNat 64 (372 + 4) = ab 0 + 372#64 + 4#64 by bv_omega)
        iEq hcck, congrArg (fun p => ChainKeyAt p .full recvCk) (show ab 0 + BitVec.ofNat 64 (372 + 36) = ab 0 + 372#64 + 36#64 by bv_omega)
        iCombine hcct hcrk hcck as hccIn
        iDestruct (pack_createChainOk_ab0 m.Block ab hab rk1 recvCk hccP.2) with [hccIn] as hccOut
        iHave hoscOut : OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) with [htag hpk hskAll hck] by
          dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
          rw [ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl, ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl,
              ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl]
          iSplit; · exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
          iSplitL [htag]; · iExact htag
          iSplitR [hck]
          · iSplit; · exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
            iSplitL [hpk]; · iNormAb [hpk]; iExact hpk
            iSplit; · exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
            iExact hskAll
          · iExact hck
        iDestruct (Entails.trans hK30 sepAnd_snd) with [hk] as hk45
        iSpecialize hk45 with rk1 recvCk pa1 sa1; iApply hk45
        iSplit; · exact ⟨hcc, hpa1, hsa1⟩
        dsimp only [ptsToU32, ptsToU64]; iFrame
      · exfalso; revert hbit; decide
    | error err =>
      dsimp only [CreateChainResultOwn, ptsToU32]
      iDestruct hccRes as ⟨%pad4, %tail16, [%herrP [hcct [hpad4 [herr htail16]]]]⟩
      rcases herrP with ⟨_, hp4, ht16⟩
      wp_steps; wp_branch hbit
      · exfalso; revert hbit; decide
      · iMod (u_reclaim8 _ _) with [hrecv] as hr4
        iReclaimMerge [hu0 hr4 hcnt hu16 hsender] as hu0_28
        dsimp only [PublicKeyAt, ChainKeyAt, IdentityKeyAt, ptsToU64, ptsToU32]
        iDestruct hpk as [%_hpkB hpkP]; iDestruct hck as [%_hckB [hckK hckI]]
        iDestruct hlik as [%_hlikB hlikP]; iDestruct hrik as [%_hrikB hrikP]
        iNormAb [hckI hpad4 herr htail16]
        iMod (u_reclaim4 _ _) with [htag] as hr52
        iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length) with [hpkP] as hr56
        iMod (ptsTo_reclaim_len 16 hsk_t) with [hsk0] as hr88
        iMod (ptsTo_reclaim_len 16 hsk_d) with [hsk1] as hr104
        have hck32 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by simp [keyToBytes32]
        iReclaimMerge [hr52 hr56 hr88 hr104 hckK hckI hrk0 hrk1 hmfj hpc hpad] as hu52_152
        iReclaimMerge [hlikP hrikP hu292a hcct hpad4] as hu228_152
        iReclaimMerge [htail16 hu444_936] as hu428_952
        iDestruct (Entails.trans hK30 sepAnd_fst) with [hk] as hret_err
        iApply (td_blk32_ok E ab retPost tailPost sretPtr smPtr msgType32 statePtr err
          (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa1 sa1 hsret48)
        iFrame
        iIntros [hpoll [hheap hall]]
        iSpecialize hret_err with pa1 sa1; iApply hret_err
        iSplit; · exact ⟨by rw [hcc]; rfl, hpa1, hsa1⟩
        dsimp only [PublicKeyAt]; iFrame

omit E in
private theorem td_blk22_some_ok
    (receiverPtr smPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (smCounter : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) :
    (ctx ∗ ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full smCounter ∗
      ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗ ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToU32 (ab 0 + 372#64) .full 1#32 ∗ ChainKeyAt (ab 0 + 376#64) .full ck ∗
      ptsToUninit (ab 0 + 412#64) 968 ∗
      ((ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full smCounter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ TdBlk24Core tr ck, emp) -∗
       TdBlk24WP smPtr msgType32 sretPtr statePtr ck)) ⊢
    tdWP 22 [.i64 receiverPtr, .i64 (BitVec.zeroExtend 64 1#32), .i64 smPtr, .i64 msgType32,
       .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hu0 [hcnt [hu16 [hsender [htr [hu292 [htag [hck [hu412 hk24]]]]]]]]]]
  dsimp only [ChainKeyAt, ptsToU32]
  iDestruct hck as [%_hckB [hckK hckI]]
  let ckb := keyToBytes32 ck.key
  have hck32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hc0 : (ckb.take 4).length = 4 := by simp [hck32]
  have hc1 : ((ckb.drop 4).take 8).length = 8 := by simp [hck32]
  have hc2 : ((ckb.drop 12).take 4).length = 4 := by simp [hck32]
  have hc3 : ((ckb.drop 16).take 4).length = 4 := by simp [hck32]
  have hc4 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hck32, leBytes32]
  iNormAb [hckI]; iCombine hckK hckI as hckAll
  iEq hckAll, ((by
    rw [ptsTo_split5 4 8 4 4 (bs := ckb) (by omega) (by omega),
        ptsTo_append (addr := ab 0 + 396#64) (by simp [hck32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hck32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, sepConj_assoc]) :
    _ = (ptsTo (ab 0 + 376#64) .full (ckb.take 4) ∗ ptsTo (ab 0 + 380#64) .full ((ckb.drop 4).take 8) ∗
         ptsTo (ab 0 + 388#64) .full ((ckb.drop 12).take 4) ∗ ptsTo (ab 0 + 392#64) .full ((ckb.drop 16).take 4) ∗
         ptsTo (ab 0 + 396#64) .full (ckb.drop 20 ++ leBytes32 ck.index)))
  iDestruct hckAll as [hc0p [hc1p [hc2p [hc3p hc4p]]]]
  iSplitU hu0 [4, 8] as [hu0_4 hu4_8]
  iSplitU hu412 [248, 16, 4, 8, 4, 176, 16, 496] as [hu412a hu660 hu676 hu680 hu688 hu692a hu868 hu884]
  wp_steps; wp_branch hne1
  · exfalso; revert hne1; decide
  · wp_steps; td_jump cliHandshakeTryDecrypt_ir_23
    iNormAb [hu660]; iW128 hu660 (by simp [leBytes128]); iW128 hu660 hc4; iW128 hu868 hc4
    iEq hu676, by rw [zext64_trunc32, leBytes32_word32_exact hc0]
    iEq hu680, by rw [leBytes64_word64_exact hc1, ← ab_add (ab 0) (a := 676) (b := 4) (c := 680) rfl]
    iEq hu688, by rw [zext64_trunc32, leBytes32_word32_exact hc2, ← ab_add (ab 0) (a := 676) (b := 12) (c := 688) rfl]
    iCombine hu676 hu680 hu688 as h676_16
    iEq h676_16, ((by
      rw [show (ckb.take 4) = (ckb.take 16).take 4 by simp [List.take_take],
          show (ckb.drop 4).take 8 = ((ckb.take 16).drop 4).take 8 by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)],
          show (ckb.drop 12).take 4 = (ckb.take 16).drop 12 by rw [List.drop_take]]
      exact ptsTo_join3 4 8 (by simp [hck32]) (by simp [hck32])) : _ = ptsTo (ab 0 + 676#64) .full (ckb.take 16))
    iReclaimMerge [hu292 htag hc0p hc1p hc2p hc3p hc4p hu412a] as hu292_368
    iReclaimMerge [hu692a hu868 hu884] as hu692_688
    iApply hk24; dsimp only [ptsToU64]; iFrame

private theorem td_blk22_none_ok
    (hab : TdHab ab)
    (receiverPtr smPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (tail36 : List (BitVec 8)) (pa sa : Nat)
    (ht36 : tail36.length = 36) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
      ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗ ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToU32 (ab 0 + 372#64) .full 0#32 ∗ ptsTo (ab 0 + 376#64) .full tail36 ∗
      ptsToUninit (ab 0 + 412#64) 968 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜(tr.ratchet.senderChain = none ∨
            ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
              (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none) ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1) -∗
          tdWP 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]))) ⊢
    tdWP 22 [.i64 receiverPtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 smPtr, .i64 msgType32,
       .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0_12 [hu12 [hu16 [hsender [htr [hu292 [htag [htail36 [hu412_968 [hsmPk [hheap hk]]]]]]]]]]]]]
  dsimp only [ptsToU32]
  iSplitU hu0_12 [4, 8] as [hu0_4 hu4_8]
  iSplitU hu412_968 [456, 16, 496] as [hu412a hu868 hu884]
  have ht0 : (tail36.take 4).length = 4 := by simp [ht36]
  have ht1 : ((tail36.drop 4).take 8).length = 8 := by simp [ht36]
  have ht2 : ((tail36.drop 12).take 4).length = 4 := by simp [ht36]
  have ht3 : ((tail36.drop 16).take 4).length = 4 := by simp [ht36]
  have ht4 : (tail36.drop 20).length = 16 := by simp [ht36]
  iEq htail36, ptsTo_split5 4 8 4 4 (by omega) (by omega)
  iDestruct htail36 as [ht0p [ht1p [ht2p [ht3p ht4p]]]]; iNormAb [ht1p ht2p ht3p ht4p]
  wp_steps; wp_branch hne1
  · iMod (u_reclaim4 _ _) with [htag] as hr372
    iReclaimMerge [hu292 hr372 ht0p ht1p ht2p ht3p ht4p hu412a hu868 hu884] as hu292_1088
    cases hsc : tr.ratchet.senderChain with
    | none =>
      iDestruct (sepAnd_fst) with [hk] as hret_err
      iApply (td_blk30_none_ok E ab retPost tailPost sretPtr statePtr smPtr msgType32
        (BitVec.zeroExtend 64 (word32OfBytesLE ((tail36.drop 16).take 4) 0)) receiverPtr senderPtr sm.counter tr pa sa hsc hsret48)
      dsimp only [ptsToU64, ptsToU32]; iFrame
      iIntros [hpoll [hheap hall]]
      iSpecialize hret_err with pa sa; iApply hret_err
      iSplit; · exact ⟨Or.inl rfl, Nat.sub_le _ _, Nat.sub_le _ _⟩
      iFrame
    | some oldSc =>
      iApply (td_blk30_some_ok E ab retPost tailPost hab sretPtr statePtr smPtr msgType32
        (BitVec.zeroExtend 64 (word32OfBytesLE ((tail36.drop 16).take 4) 0)) receiverPtr senderPtr dqSm tr oldSc sm pa sa
        hsc hsret48 hpa hsa)
      dsimp only [ptsToU64, ptsToU32]; iFrame
      iSplit
      · iIntros %pa' %sa' %h30 [hpoll [hsmPk [hheap hall]]]
        iDestruct (sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa' sa'; iApply hret_err
        iSplit; · exact ⟨Or.inr ⟨oldSc, rfl, h30.1⟩, h30.2.1, h30.2.2⟩
        iFrame
      · iIntros %rk1 %recvCk %pa1 %sa1 %hcc hpre45
        iDestruct (sepAnd_snd) with [hk] as hk45
        iSpecialize hk45 with oldSc rk1 recvCk pa1 sa1; iApply hk45
        iSplit; · exact ⟨rfl, hcc.1, hcc.2.1, hcc.2.2⟩
        iExact hpre45
  · exfalso; revert hne1; decide

omit E in
private theorem td_blk9_ab_ok
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (smCnt : BitVec 32)
    (b3 b4 b5 b8 b9 b10 b11 b12 b13 b14 b15 : List (BitVec 8))
    (h3 : b3.length = 16) (h4 : b4.length = 16) (h5 : b5.length = 16) (h8 : b8.length = 16)
    (h9 : b9.length = 16) (h10 : b10.length = 16) (h11 : b11.length = 16) (h12 : b12.length = 16)
    (h13 : b13.length = 16) (h14 : b14.length = 16) (h15 : b15.length = 16)
    (K : List VDec.IR.Val → SepProp) :
    (ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
      ptsToUninit (ab 0 + 28#64) 8 ∗
      ptsToUninit (ab 0 + 164#64) 16 ∗ ptsToUninit (ab 0 + 180#64) 16 ∗
      ptsToUninit (ab 0 + 196#64) 16 ∗ ptsToUninit (ab 0 + 212#64) 16 ∗
      ptsToUninit (ab 0 + 228#64) 16 ∗ ptsToUninit (ab 0 + 244#64) 16 ∗
      ptsToUninit (ab 0 + 260#64) 16 ∗ ptsToUninit (ab 0 + 276#64) 16 ∗
      ptsTo (ab 0 + 428#64) .full b3 ∗ ptsTo (ab 0 + 444#64) .full b4 ∗ ptsTo (ab 0 + 460#64) .full b5 ∗
      ptsTo (ab 0 + 508#64) .full b8 ∗ ptsTo (ab 0 + 524#64) .full b9 ∗ ptsTo (ab 0 + 540#64) .full b10 ∗
      ptsTo (ab 0 + 556#64) .full b11 ∗ ptsTo (ab 0 + 572#64) .full b12 ∗ ptsTo (ab 0 + 588#64) .full b13 ∗
      ptsTo (ab 0 + 604#64) .full b14 ∗ ptsTo (ab 0 + 620#64) .full b15 ∗
      ptsToUninit (ab 0 + 644#64) 8 ∗ ptsTo (smPtr + 0x68#64) dqSm (leBytes32 smCnt) ∗
      ((ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗ ptsTo (ab 0 + 28#64) .full (leBytes64 w0) ∗
        ptsTo (ab 0 + 164#64) .full (leBytes128 (word128OfBytesLE b8 0)) ∗
        ptsTo (ab 0 + 180#64) .full (leBytes128 (word128OfBytesLE b9 0)) ∗
        ptsTo (ab 0 + 196#64) .full (leBytes128 (word128OfBytesLE b10 0)) ∗
        ptsTo (ab 0 + 212#64) .full (leBytes128 (word128OfBytesLE b11 0)) ∗
        ptsTo (ab 0 + 228#64) .full (leBytes128 (word128OfBytesLE b12 0)) ∗
        ptsTo (ab 0 + 244#64) .full (leBytes128 (word128OfBytesLE b13 0)) ∗
        ptsTo (ab 0 + 260#64) .full (leBytes128 (word128OfBytesLE b14 0)) ∗
        ptsTo (ab 0 + 276#64) .full (leBytes128 (word128OfBytesLE b15 0)) ∗
        ptsTo (ab 0 + 428#64) .full b3 ∗ ptsTo (ab 0 + 444#64) .full b4 ∗ ptsTo (ab 0 + 460#64) .full b5 ∗
        ptsTo (ab 0 + 508#64) .full b8 ∗ ptsTo (ab 0 + 524#64) .full b9 ∗ ptsTo (ab 0 + 540#64) .full b10 ∗
        ptsTo (ab 0 + 556#64) .full b11 ∗ ptsTo (ab 0 + 572#64) .full b12 ∗ ptsTo (ab 0 + 588#64) .full b13 ∗
        ptsTo (ab 0 + 604#64) .full b14 ∗ ptsTo (ab 0 + 620#64) .full b15 ∗
        ptsTo (ab 0 + 644#64) .full (leBytes64 senderPtr) ∗ ptsTo (smPtr + 0x68#64) dqSm (leBytes32 smCnt)) -∗
       K (blk9_env2 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
           (word128OfBytesLE b3 0) (word128OfBytesLE b4 0) (word128OfBytesLE b5 0)
           (word128OfBytesLE b8 0) (word128OfBytesLE b9 0) (word128OfBytesLE b10 0)
           (word128OfBytesLE b11 0) (word128OfBytesLE b12 0) (word128OfBytesLE b13 0)
           (word128OfBytesLE b14 0) (word128OfBytesLE b15 0) smCnt))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab (blk9_ops_a ++ blk9_ops_b)
      [.i64 statePtr, .i64 sretPtr, .i64 msgType32, .i64 receiverPtr, .i64 sessType32, .i64 smPtr, .i64 w0] K := by
  iStart as [hsender [hd28 [hd164 [hd180 [hd196 [hd212 [hd228 [hd244 [hd260 [hd276 [hc3p [hc4p [hc5p [hc8p [hc9p [hc10p [hc11p [hc12p [hc13p [hc14p [hc15p [hu644 [hsmCnt hk]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K0, [%hK0 hk]⟩
  iApply (td_wpOps_append blk9_ops_a blk9_ops_b)
  generalize hrb : blk9_ops_b = rb
  iKeep [hsender hd28 hd228 hd244 hd260 hc3p hc12p hc13p hc14p hc15p] in
    unfold blk9_ops_a; wp_steps
  subst hrb
  iKeep [hd164 hd180 hd196 hd212 hd276 hc4p hc5p hc8p hc9p hc10p hc11p hu644 hsmCnt] in
    unfold blk9_ops_b; wp_steps
  iDestruct (hK0) with [hk] as hk; iApply hk; iFrame

private theorem td_blk9_ok
    (hab : TdHab ab)
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (tr256 : List (BitVec 8))
    (sm : SignalMessage) (pa sa : Nat)
    (htr256 : tr256.length = 256) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗ ptsToUninit (ab 0 + 372#64) 56 ∗
      ptsTo (ab 0 + 428#64) .full (tr256.drop 48) ∗ ptsToUninit (ab 0 + 636#64) 616 ∗
      ptsTo (ab 0 + 1252#64) .full (tr256.take 16) ∗
      ptsTo (ab 0 + 1268#64) .full ((tr256.drop 16).take 16) ∗
      ptsTo (ab 0 + 1284#64) .full ((tr256.drop 32).take 16) ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      ((ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256) -∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr) ∗
      TdSmHead, m.Heap pa sa ∗ TdBlk9Cont) ⊢
    tdWP 9 [.i64 w0, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0 [hsender [hu28 [hu372 [h428 [hu636 [hc0p [hc1p [hc2p [hu1300 [hwandTr [hsmPk [hsmCnt [hheap hk]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K9, [%hK9 hk]⟩
  iDestruct (ptsTo_split_208_16_ab0 (ab 0) tr256 htr256) with [h428] as
    [hc3p [hc4p [hc5p [hc6p [hc7p [hc8p [hc9p [hc10p [hc11p [hc12p [hc13p [hc14p hc15p]]]]]]]]]]]]
  dsimp only [ptsToU64, ptsToU32]
  iSplitU hu0 [12, 4, 4] as [hu0_12 hu12 hu16]
  iSplitU hu28 [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 80] as
    [hd28 hd36 hd52 hd68 hd84 hd100 hd116 hd132 hd148 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 hu292]
  iSplitU hu636 [8, 8, 4, 1, 595] as [hu636a hu644 hu652 hu656 hu657]
  have hcl : ∀ k, k + 16 ≤ 256 → ((tr256.drop k).take 16).length = 16 := fun k hk => by simp [htr256]; omega
  have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
  have hc1l := hcl 16 (by decide); have hc2l := hcl 32 (by decide); have hc3l := hcl 48 (by decide)
  have hc4l := hcl 64 (by decide); have hc5l := hcl 80 (by decide); have hc6l := hcl 96 (by decide)
  have hc7l := hcl 112 (by decide); have hc8l := hcl 128 (by decide); have hc9l := hcl 144 (by decide)
  have hc10l := hcl 160 (by decide); have hc11l := hcl 176 (by decide); have hc12l := hcl 192 (by decide)
  have hc13l := hcl 208 (by decide); have hc14l := hcl 224 (by decide)
  have hc15l : (tr256.drop 240).length = 16 := by simp [htr256]
  wp_block
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (Entails.of_eq (congrArg (fun ops =>
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab ops _ _) blk9_ops_split.symm)) ?_
  iApply (td_wpOps_append (blk9_ops_a ++ blk9_ops_b) blk9_ops_c)
  iApply (td_blk9_ab_ok ab w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
    dqSm sm.counter _ _ _ _ _ _ _ _ _ _ _ hc3l hc4l hc5l hc8l hc9l hc10l hc11l hc12l hc13l hc14l hc15l _)
  iFrame
  iIntros [hsender [hd28 [hd164 [hd180 [hd196 [hd212 [hd228 [hd244 [hd260 [hd276 [hc3p [hc4p [hc5p [hc8p [hc9p [hc10p [hc11p [hc12p [hc13p [hc14p [hc15p [hu644 hsmCnt]]]]]]]]]]]]]]]]]]]]]]
  iKeep [hu12 hd36 hd52 hd68 hd84 hd100 hd116 hd132 hd148 hc0p hc1p hc2p hc6p hc7p hu656] in
    unfold blk9_ops_c
    wp_spq hd100 hd116; wp_spq hd132 hd148; wp_lpq hc0p hc1p; wp_spq hd36 hd52; wp_spq hd68 hd84
  iCombine hd36 hd52 hd68 hd84 hd100 hd116 hd132 hd148 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 as h256p
  iDestruct (ptsTo_join_256_16L_w128_ab0 (ab 0) tr256 htr256) with [h256p] as h256p
  iCombine hd28 h256p as htrIn; iApplyWand hwandTr htrIn as htr
  iSplitU hu372 [40, 16] as [hu372_40 hu412_16]
  iReclaimMerge [hu412_16 hc3p hc4p hc5p hc6p hc7p hc8p hc9p hc10p hc11p hc12p hc13p hc14p hc15p
    hu636a hu644 hu652 hu656 hu657 hc0p hc1p hc2p hu1300] as hu412_968
  dsimp only [TripleRatchetOwn]
  iDestruct htr as [%hb264 [hrs [hpqr [hlik hrik]]]]
  iNormAb [hpqr hlik hrik]
  td_sret 8, 2, (E.pext.ratchet_find_recv_ck_ok (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64) .full dqSm tr.ratchet sm.senderRatchetKey), ratchetFindRecvChainKeySpec, [hu372_40 hrs hsmPk] by
    iSplit; · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
    iFrame
  iIntros [hfindRes [hrs hsmPk]]
  iCombine hrs hpqr hlik hrik as htrParts
  iDestruct (pack_tripleRatchet_ab0 m.Block ab hab tr) with [htrParts] as htr
  cases hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
  | none =>
    dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
    iDestruct hfindRes as ⟨%pad4, %tail16, %sPtr, %sBs, [%hfP [htag [hpad4 [hsPtr [hsLen [htail16 hsDisc]]]]]]⟩
    rcases hfP with ⟨_, hp4, ht16, _, _, _⟩
    iNormAb [hpad4 hsPtr hsLen htail16]
    iKeep [htag] in (wp_steps; wp_branch hne; · exfalso; revert hne; decide)
    iMod (reclaim_tr_to_err_slots m.Block ab tr) with [htr] as [hrcs [hu52 [hpqr hu228_64]]]
    iReclaimMerge [hu0_12 hu12 hu16 hsender] as hu0_28
    iReclaimMerge [hu228_64 hu292 htag hpad4] as hu228_152
    iReclaimMerge [htail16 hu412_968] as hu396_984
    iClear hsDisc
    dsimp only [ptsToU64]
    iSplitU hu396_984 [280, 8, 8, 688] as [hu396a hu676 hu684 hu692]
    iKeep [hsPtr hsLen hu676 hu684] in (wp_steps; td_jump cliHandshakeTryDecrypt_ir_10)
    iReclaimMerge [hu228_152 hsPtr hsLen hu396a hu676 hu684 hu692] as hu228All
    iDestruct (Entails.trans hK9 sepAnd_fst) with [hk] as hret_err
    iApply (td_blk11_ok E ab retPost tailPost receiverPtr sretPtr
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa sa hsret48)
    iFrame
    iIntros [hpoll [hheap hall]]
    iSpecialize hret_err with pa sa; iApply hret_err
    iSplit; · exact ⟨Or.inl hfind, Nat.sub_le _ _, Nat.sub_le _ _⟩
    dsimp only [ptsToU32]; iFrame
  | some optCk =>
    cases optCk with
    | none =>
      dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
      iDestruct hfindRes as ⟨%tail36, [%ht36P [htag htail36]]⟩
      rcases ht36P with ⟨_, ht36⟩; iNormAb [htail36]
      iKeep [htag] in (wp_steps; wp_branch hne; on_goal 2 => (exfalso; revert hne; decide))
      iApply (td_blk22_none_ok E ab retPost tailPost hab receiverPtr smPtr msgType32 sretPtr statePtr
        senderPtr dqSm tr sm tail36 pa sa ht36 hsret48 hpa hsa)
      dsimp only [ptsToU32, ptsToU64]; iFrame
      iSplit
      · iIntros %pa' %sa' %h22 [hpoll [hsmPk [hheap hall]]]
        iDestruct (Entails.trans hK9 sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa' sa'; iApply hret_err
        iSplit; · exact ⟨Or.inr ⟨hfind, h22.1⟩, h22.2.1, h22.2.2⟩
        dsimp only [ptsToU32]; iFrame
      · iIntros %oldSc %rk1 %recvCk %pa1 %sa1 %hcc
          [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc [hu444 [hsmPk hheap]]]]]]]]]]]]]]]]]]]
        iDestruct (Entails.trans hK9 sepAnd3_thd) with [hk] as hk45
        iSpecialize hk45 with oldSc rk1 recvCk pa1 sa1; iApply hk45
        iSplit; · exact ⟨hfind, hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2⟩
        dsimp only [ptsToU32]; iFrame
    | some ck =>
      dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
      iDestruct hfindRes as [%_hfB [htag hck]]; iNormAb [hck]
      iKeep [htag] in (wp_steps; wp_branch hne; on_goal 2 => (exfalso; revert hne; decide))
      iDestruct (Entails.trans hK9 sepAnd3_mid) with [hk] as hk24
      iSpecialize hk24 with ck %hfind
      iApply (td_blk22_some_ok (ctx := ctx) ab retPost tailPost receiverPtr smPtr msgType32 sretPtr statePtr
        senderPtr sm.counter tr ck)
      dsimp only [ptsToU32, ptsToU64]; iFrame
      iIntros [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 _]]]]]]]]]]
      iApply hk24; iFrame

private theorem td_blk8_to_24_45_ok
    (hab : TdHab ab)
    (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (sm : SignalMessage) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 1352 ∗
      SessionStructureOwn m.Block statePtr .full sd ∗ TdSmHead, m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜((pops.trExtract sd selfS).toOption = none ∨
            ∃ tr, pops.trExtract sd selfS = .ok tr ∧
              ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
               ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
                (tr.ratchet.senderChain = none ∨
                 ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
                   (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none)))) ∧
            pa - 2 * pops.callPhys ≤ pa' ∧ sa - 2 * pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            TdSmHead, m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (pa1 sa1 : Nat),
          ⌜pops.trExtract sd selfS = .ok tr ∧
            (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk24Core tr ck,
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            TdSmHead, m.Heap pa1 sa1) -∗
          TdBlk24WP smPtr msgType32 sretPtr statePtr ck) ∧ₛ
       (∀ₛ (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (rk1 : List (BitVec 8))
           (recvCk : ChainKey) (pa2 sa2 : Nat),
          ⌜pops.trExtract sd selfS = .ok tr ∧
            (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
            tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - 2 * pops.callPhys ≤ pa2 ∧ sa - 2 * pops.callSlots ≤ sa2⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            TdSmHead, m.Heap pa2 sa2) -∗
          tdWP 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]))) ⊢
    tdWP 8 [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32] := by
  iStart as [#hctx [hsret [hu0 [hsender [hu28 [hstate [hsmPk [hsmCnt [hheap hk]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K8b, [%hK8b hk]⟩
  iSplitU hu28 [344, 264, 616, 16, 16, 16, 80] as [hu28_344 hu372_264 hu636 hu1252 hu1268 hu1284 hu1300]
  wp_steps
  td_sret 15, 2, (E.pext.tr_from_session_ok (ab 0 + 372#64) statePtr sd selfS pa sa hrc_ex), trFromSessionStateSpec, [hu372_264 hstate hheap] by
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 264) (by omega), by omega, by omega⟩
    iFrame
  iIntros ⟨%pa1, %sa1, [%hpa1s [htrRes [hstate hheap]]]⟩
  rcases hpa1s with ⟨hpa1, hsa1⟩
  cases htr : pops.trExtract sd selfS with
  | error err =>
    dsimp only [TripleRatchetResultOwn]
    iDestruct htrRes as ⟨%tail208, [%ht208P [htag [herr htail208]]]⟩
    rcases ht208P with ⟨_, ht208⟩; iNormAb [herr htail208]
    iDestruct (HandshakeTryDecrypt0.reloc_speOwn m.Block .full err (ab 0 + 380#64) sretPtr hsret48)
      with [herr] as ⟨%bs48, [%hbs48 [hbs48p hwandErr]]⟩
    have he0 : (bs48.take 16).length = 16 := by simp [hbs48]
    have he1 : ((bs48.drop 16).take 16).length = 16 := by simp [hbs48]
    have he2 : (bs48.drop 32).length = 16 := by simp [hbs48]
    iEq hbs48p, ptsTo_split3 16 16 (by omega) (by omega)
    iDestruct hbs48p as [he0p [he1p he2p]]; iNormAb [he1p he2p]
    dsimp only [ptsToU64]
    wp_steps; wp_spq_w hu1252 hu1268 he0, he1; iW128 hu1284 he2; wp_branch heq
    · iMod (u_reclaim8 _ _) with [hsender] as hr20
      iReclaimMerge [hu0 hr20 hu28_344 htag he0p he1p he2p htail208 hu636] as hu0_1252
      iEq hu1268, by rw [← ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl]
      iEq hu1284, by rw [← ab_add (ab 0) (a := 1252) (b := 32) (c := 1284) rfl]
      iCombine hu1252 hu1268 hu1284 as h1252_48
      iEq h1252_48, ptsTo_join3 16 16 (by omega) (by omega)
      iDestruct (Entails.trans hK8b sepAnd_fst) with [hk] as hret_err
      iApply (td_blk20_ok (ctx := ctx) m pops ab retPost tailPost sretPtr bs48 hbs48)
      iFrame
      iIntros [hsretBs hall]
      iApplyWand hwandErr hsretBs as hsretErr
      iSpecialize hret_err with pa1 sa1; iApply hret_err
      iSplit; · exact ⟨Or.inl (by rw [htr]; rfl), by omega, by omega⟩
      iSplitL [hsretErr]
      · dsimp only [PollReadyVecResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorAnyOwn]
        iDestruct hsretErr as ⟨%rv, [%_h2 hrv]⟩; iExists rv; iExact hrv
      · iFrame
    · exfalso; revert heq; decide
  | ok tr =>
    dsimp only [TripleRatchetResultOwn]
    iDestruct (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 372#64) (ab 0 + 28#64)
      (ab0_off_bound hab (off := 28) (len := 264) (by omega))) with [htrRes] as
      ⟨%w0, %tr256, [%htrP [hw0 [htr256p hwandTr]]]⟩
    rcases htrP with ⟨hw0_ne, htr256⟩
    have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
    have hc1l : ((tr256.drop 16).take 16).length = 16 := by simp [htr256]
    have hc2l : ((tr256.drop 32).take 16).length = 16 := by simp [htr256]
    iNormAb [htr256p]
    iEq htr256p, ptsTo_split4 16 16 16 (by omega) (by omega)
    iDestruct htr256p as [hc0p [hc1p [hc2p h428]]]; iNormAb [hc1p hc2p h428]
    dsimp only [ptsToU64]
    wp_steps; wp_spq_w hu1252 hu1268 hc0l, hc1l; iW128 hu1284 hc2l; wp_branch heq
    · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at heq
      exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
    · iMod (u_reclaim8 _ _) with [hw0] as hr372
      iReclaimMerge [hr372 hc0p hc1p hc2p] as hu372_56
      iApply (td_blk9_ok E ab retPost tailPost hab w0 smPtr sessType32 receiverPtr msgType32 sretPtr
        statePtr senderPtr dqSm tr tr256 sm pa1 sa1 htr256 hsret48 (by omega) (by omega))
      iEq hwandTr, congrArg (fun off =>
        (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + off) .full tr256) -∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr) (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl)
      dsimp only [ptsToU64]; iFrame
      iSplit
      · iIntros %pa' %sa' %herr9 [hpoll [hsmPk [hsmCnt [hheap hall]]]]
        iDestruct (Entails.trans hK8b sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa' sa'; iApply hret_err
        iSplit; · exact ⟨Or.inr ⟨tr, htr, herr9.1⟩, by omega, by omega⟩
        iFrame
      · iSplit
        · iIntros %ck %hfind [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk [hsmCnt hheap]]]]]]]]]]]]]
          iDestruct (Entails.trans hK8b sepAnd3_mid) with [hk] as hk24
          iSpecialize hk24 with tr ck pa1 sa1; iApply hk24
          iSplit; · exact ⟨htr, hfind, hpa1, hsa1⟩
          iFrame
        · iIntros %oldSc %rk1 %recvCk %pa2 %sa2 %h45
            [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc [hu444 [hsmPk [hsmCnt hheap]]]]]]]]]]]]]]]]]]]]
          iDestruct (Entails.trans hK8b sepAnd3_thd) with [hk] as hk45
          iSpecialize hk45 with tr oldSc rk1 recvCk pa2 sa2; iApply hk45
          iSplit; · exact ⟨htr, h45.1, h45.2.1, h45.2.2.1, by omega, by omega⟩
          iFrame

omit E in
private theorem td_blk79_ok
    (hab : TdHab ab)
    (smPtr sretPtr statePtr : BitVec 64) (msgType32 : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk recvCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (hrk2 : rk2Bs.length = 32) :
    (ctx ∗ ptsToU32 (ab 0) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
      TdDhState rk2Bs prevCtr, ptsToUninit (ab 0 + 292#64) 704 ∗
      TdDhKeys newPub newPriv recvCk sendCk,
      ((ptsToUninit (ab 0) 4 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full
          { tr with ratchet :=
            { tr.ratchet with
              rootKey := bytesToKey32 rk2Bs
              senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
              receiverChains := newRcs
              previousCounter := prevCtr } } ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗ TdCk660 recvCk, ptsToUninit (ab 0 + 692#64) 688) -∗
       TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk)) ⊢
    tdWP 79
      [.i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hmt [hrcs [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hnp [hns [hu1060 [hrck0 [hrck1 [hsck0 [hsck1 [hu1252 hk24]]]]]]]]]]]]]]]]]]]]
  let npb := newPub.bytes.toList; let nsb := newPriv.bytes.toList
  let sckb := keyToBytes32 sendCk.key; let rckb := keyToBytes32 recvCk.key
  have hnp32 : npb.length = 32 := newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hnp_t : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d : (nsb.drop 16).length = 16 := by simp [hns32]
  have hs0l : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  have hs1l : (sckb.take 16).length = 16 := by simp [hsck32]
  have hr0l : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  have hr1l : (rckb.take 16).length = 16 := by simp [hrck32]
  iEq hnp, ptsTo_split_16_16_ab0 (ab 0) npb hnp32 rfl; iDestruct hnp as [hnp0 hnp1]
  iEq hns, ptsTo_split_16_16_ab0 (ab 0) nsb hns32 rfl; iDestruct hns as [hns0 hns1]
  iSplitU hu52 [4, 16, 16, 16, 16, 16, 4, 16] as [hu52a hu56 hu72 hu88 hu104 hu120 hu136 hu140]
  iSplitU hu292 [368, 16, 16, 304] as [hu292a hu660 hu676 hu692a]
  iSplitU hu1060 [16, 16, 16, 16, 16, 16, 32] as [hu1060a hu1076 hu1092 hu1108 hu1124 hu1140 hu1156]
  iKeep [hmt hu52a hu56 hu72 hu88 hu104 hu120 hu136 hu140 hu660 hu676 hnp0 hnp1 hns0 hns1
    hu1076 hu1092 hu1108 hu1124 hu1140 hrck0 hrck1 hsck0 hsck1] in
    dsimp only [ptsToU32]
    wp_steps; wp_lpq hsck0 hsck1; wp_lpq hnp0 hnp1; wp_lpq hns0 hns1
    wp_spq hu1076 hu1092; wp_lpq hrck0 hrck1; wp_spq hu1108 hu1124
    td_jump cliHandshakeTryDecrypt_ir_79
  iW128 hu56 hnp_t; iW128 hu72 hnp_d; iW128 hu88 hns_t; iW128 hu104 hns_d
  iW128 hu120 hs1l; iW128 hu140 hs0l; iW128 hu660 hr0l; iW128 hu676 hr1l
  iMod (u_reclaim4 _ _) with [hmt] as hu0_4
  iReclaimMerge [hu692a hnp0 hnp1 hns0 hns1 hu1060a hu1076 hu1092 hu1108 hu1124 hu1140 hu1156
    hrck0 hrck1 hsck0 hsck1 hu1252] as hu692_688
  iMaterialize hu200 as ⟨%pad4, %hpad4, hpad4p⟩
  iNormAb [hu56 hu72 hu88 hu104 hu120]
  iCombine hu56 hu72 as hpkAll
  iEq hpkAll, (by rw [← ab_add (ab 0) (a := 56) (b := 16) (c := 72) rfl, ptsTo_join_16_16 hnp32] : _ = ptsTo (ab 0 + 56#64) .full npb)
  iCombine hu88 hu104 as hskAll
  iEq hskAll, (by rw [← ab_add (ab 0) (a := 88) (b := 16) (c := 104) rfl, ptsTo_join_16_16 hns32] : _ = ptsTo (ab 0 + 88#64) .full nsb)
  iCombine hu120 hu136 hu140 as hckIn
  iEq hckIn, by rw [← ab_add (ab 0) (a := 120) (b := 16) (c := 136) rfl, ← ab_add (ab 0) (a := 120) (b := 20) (c := 140) rfl]
  iDestruct (pack_ck36_at (ab 0 + 120#64) sendCk (ab0_off_bound hab (off := 120) (len := 36) (by omega))) with [hckIn] as hckAll
  iApply hk24; iFrame
  let rs' : RatchetState :=
    { tr.ratchet with
      rootKey := bytesToKey32 rk2Bs, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
      receiverChains := newRcs, previousCounter := prevCtr }
  iApply (pack_tripleRatchet_ab0 m.Block ab hab { tr with ratchet := rs' })
  iFrame
  dsimp only [RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU32, rs']
  rw [keyToBytes32_bytesToKey32 hrk2, ab_add (ab 0) (a := 28) (b := 24) (c := 52) rfl,
      ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl, ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl,
      ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl, ab_add (ab 0) (a := 28) (b := 128) (c := 156) rfl,
      ab_add (ab 0) (a := 28) (b := 160) (c := 188) rfl, ab_add (ab 0) (a := 28) (b := 168) (c := 196) rfl,
      ab_add (ab 0) (a := 28) (b := 172) (c := 200) rfl]
  iExists pad4; iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 176) (by omega), hpad4⟩
  iSplitL [hrcs]; · iExact hrcs
  iSplitR [hrk2p hmfj hpc hpad4p]
  · iSplit; · exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
    iSplitL [hu52a]; · iExact hu52a
    iSplitR [hckAll]
    · iSplit; · exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
      iSplitL [hpkAll]; · iSplit; · exact ab0_off_bound hab (off := 56) (len := 32) (by omega)
                          iExact hpkAll
      · iSplit; · exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
        iExact hskAll
    · iExact hckAll
  · iFrame

private theorem td_blk77_step
    (hab : TdHab ab)
    (sendCkMid4 : BitVec 32) (recvCkMid4 smPtr sretPtr statePtr : BitVec 64)
    (rcCap : Nat) (rcBuf : BitVec 64) (pa sa : Nat)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (_hbnz : rcBuf ≠ 0#64) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (ch0 : ProtoChainData) (rest : List ProtoChainData)
    (hge5 : 5 ≤ rest.length) (hle : (ch0 :: rest).length ≤ rcCap) :
    (ctx ∗ ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full (ch0 :: rest) ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (ch0 :: rest).length)) (104 * (rcCap - (ch0 :: rest).length)) ∗
      ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗ m.Heap pa sa ∗
      ((ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 rest.length) ∗
        ProtoChainSliceOwn m.Block rcBuf .full rest ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rest.length)) (104 * (rcCap - rest.length)) ∗
        ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗ m.Heap pa sa) -∗
       if 5 < rest.length then
         tdWP 77 [.i64 (BitVec.ofNat 64 rest.length), .i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
       else
         tdWP 79 [.i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr])) ⊢
    tdWP 77 [.i64 (BitVec.ofNat 64 (ch0 :: rest).length), .i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hbuf [hlen [hsl [hun [hu372 [hu1252 [hheap hk]]]]]]]]
  have hlen_cons : (ch0 :: rest).length = rest.length + 1 := rfl
  iDestruct (hide_hyp) with [hk] as ⟨%K77, [%hK77 hk]⟩
  dsimp only [ProtoChainSliceOwn]
  iDestruct hsl as [hch0 hrestSl]
  iDestruct (protoChainOwn_word0_and_tail96 m.Block ch0 rcBuf (ab 0 + 372#64)
    (ab0_off_bound hab (off := 372) (len := 104) (by omega))) with [hch0] as ⟨%w0, %tail96, [%hp0 [hw0 [ht96 hwand0]]]⟩
  rcases hp0 with ⟨ht96, hw0_ne⟩
  iDestruct (ireloc_protoChainSlice m.Block rest (by omega) (rcBuf + 104#64)) with [hrestSl] as
    ⟨%restBs, %B_rest, [%hrestP [hrestP_bs hB_rest]]⟩
  rcases hrestP with ⟨hrestBs, hpack_rest⟩
  have ht0l : (tail96.take 16).length = 16 := by simp [ht96]
  have ht1l : ((tail96.drop 16).take 16).length = 16 := by simp [ht96]
  have ht2l : ((tail96.drop 32).take 16).length = 16 := by simp [ht96]
  have ht3l : ((tail96.drop 48).take 16).length = 16 := by simp [ht96]
  have ht4l : ((tail96.drop 64).take 16).length = 16 := by simp [ht96]
  have ht5l : (tail96.drop 80).length = 16 := by simp [ht96]
  iEq ht96, by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_split_6x16 (rcBuf + 8#64) tail96 ht96
  iDestruct ht96 as [hs0 [hs1 [hs2 [hs3 [hs4 hs5]]]]]
  iSplitU hu1252 [16, 16, 16, 16, 16, 16] as [hu1252a hu1268 hu1284 hu1300 hu1316 hu1332]
  iKeep [hbuf hw0 hs0 hs1 hs2 hs3 hs4 hs5 hu1252a hu1268 hu1284 hu1300 hu1316 hu1332] in
    dsimp only [ptsToU64]; wp_steps
  iW128 hu1252a ht0l; iW128 hu1268 ht1l; iW128 hu1284 ht2l
  iW128 hu1300 ht3l; iW128 hu1316 ht4l; iW128 hu1332 ht5l
  iCombine hs0 hs1 hs2 hs3 hs4 hs5 as htAll
  iEq htAll, by
    have := (ptsTo_split_6x16 (rcBuf + 8#64) tail96 ht96).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at this ⊢; exact this
  iCombine hw0 htAll hrestP_bs as hbufBs
  iEq hbufBs, by
    rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, ht96]),
        ptsTo_join_step (by simp [leBytes64, ht96]) (by simp [leBytes64, ht96, hrestBs]; omega)]
  have hmadd_len : (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat =
      restBs.length := by
    have hbv : 0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32 =
        BitVec.ofNat 64 (104 * rest.length) := by
      rw [show (ch0 :: rest).length = rest.length + 1 from rfl, show BitVec.zeroExtend 64 104#32 = 104#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    rw [hbv, ofNat64_toNat (by omega), hrestBs]
  td_exec 25, 3, 1, (E.memmoveOk rcBuf ((leBytes64 w0 ++ tail96) ++ restBs) 0 104), memmoveInBufSpec, [hbufBs] by
    iSplit
    · change rcBuf = rcBuf + 0#64 ∧ rcBuf + 104#64 = rcBuf + 104#64 ∧
        0 + (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat ≤
          ((leBytes64 w0 ++ tail96) ++ restBs).length ∧
        104 + (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat ≤
          ((leBytes64 w0 ++ tail96) ++ restBs).length ∧
        (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat < 2 ^ 63 ∧
        rcBuf.toNat + ((leBytes64 w0 ++ tail96) ++ restBs).length ≤ 2 ^ 64
      exact ⟨by bv_omega, rfl, by rw [hmadd_len]; simp [leBytes64, ht96, hrestBs]; omega,
        by rw [hmadd_len]; simp [leBytes64, ht96, hrestBs]; omega, by rw [hmadd_len]; omega,
        by simp [leBytes64, ht96, hrestBs]; omega⟩
    · iExact hbufBs
  iIntros %_mmRet [hbufPost %_hretEq]
  iEq hbufPost, (congrArg (ptsTo rcBuf .full) (by
    change AtomSep.Pure.writeSlice ((leBytes64 w0 ++ tail96) ++ restBs) 0
      (AtomSep.Pure.readSlice ((leBytes64 w0 ++ tail96) ++ restBs) 104
        (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat) =
      restBs ++ ((leBytes64 w0 ++ tail96) ++ restBs).drop restBs.length
    have h := writeSlice_shift_left (leBytes64 w0 ++ tail96) restBs
    rw [show (leBytes64 w0 ++ tail96).length = 104 by simp [leBytes64, ht96]] at h
    rw [hmadd_len]; exact h))
  iEq hbufPost, by rw [ptsTo_append (addr := rcBuf) (by simp [leBytes64, ht96, hrestBs]; omega), hrestBs]
  iDestruct hbufPost as [hrestOut htailOut]
  iCombine hrestOut hB_rest as hrestIn
  iDestruct (hpack_rest rcBuf (by omega)) with [hrestIn] as hrestSl
  have htail104 : (((leBytes64 w0 ++ tail96) ++ restBs).drop (104 * rest.length)).length = 104 := by
    simp [leBytes64, ht96, hrestBs]; omega
  iMod (ptsTo_reclaim_len 104 htail104) with [htailOut] as htailUn
  iCombine htailUn hun as hunIn
  iDestruct (u_merge (k := 104 * (rcCap - rest.length)) (by simp at hle ⊢; omega) (by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
        ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)]; simp; omega)) with [hunIn] as hunNew
  iKeep [hlen] in
    dsimp only [ptsToU64]; wp_steps; wp_branch heq
    · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at heq
      exact hw0_ne (by bv_omega)
  iSplitU hu372 [8, 16, 16, 16, 16, 16, 16] as [hu372a hu380 hu396 hu412 hu428 hu444 hu460]
  iKeep [hu372a hu380 hu396 hu412 hu428 hu444 hu460 hu1252a hu1268 hu1284 hu1300 hu1316 hu1332] in
    wp_steps; wp_lpq hu1284 hu1300; wp_lpq hu1316 hu1332; wp_lpq hu1252a hu1268
  iW128 hu380 ht0l; iW128 hu396 ht1l; iW128 hu412 ht2l
  iW128 hu428 ht3l; iW128 hu444 ht4l; iW128 hu460 ht5l
  iCombine hu380 hu396 hu412 hu428 hu444 hu460 as htDst
  iEq htDst, by
    have := (ptsTo_split_6x16 (ab 0 + 380#64) tail96 ht96).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at this ⊢; exact this
  iCombine hu372a htDst as hch0In
  iEq hwand0, congrArg (fun p => (ptsTo (ab 0 + 372#64) .full (leBytes64 w0) ∗ ptsTo p .full tail96) -∗
      ProtoChainOwn m.Block (ab 0 + 372#64) .full ch0) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl)
  iApplyWand hwand0 hch0In as hch0At372
  iReclaimMerge [hu1252a hu1268 hu1284 hu1300 hu1316 hu1332] as hu1252_96
  td_exec 27, 1, 0, (E.dropChainOk (ab 0 + 372#64) ch0 pa sa), dropGlueChainSpec, [hch0At372 hheap] by
    iSplit; · exact rfl
    iFrame
  iIntros [hu372_104 hheap]
  iEq hlen, congrArg (fun w => ptsTo (ab 0 + 44#64) .full (leBytes64 w)) (by
    apply BitVec.eq_of_toNat_eq; simp [List.length_cons] at hle ⊢; omega :
    BitVec.ofNat 64 (ch0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length)
  wp_steps; wp_branch hhi
  · have hgt5 : 5 < rest.length := by
      rw [AtomSep.conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def, ofNat64_toNat (by omega)] at hhi
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at hhi; omega
    iDestruct (hK77) with [hk] as hk; simp only [hgt5, ↓reduceIte]; iApply hk; dsimp only [ptsToU64]; iFrame
  · have hle5 : ¬(5 < rest.length) := by
      rw [AtomSep.conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.lt_def, ofNat64_toNat (by omega)] at hhi
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at hhi; omega
    iDestruct (hK77) with [hk] as hk; simp only [hle5, ↓reduceIte]; iApply hk; dsimp only [ptsToU64]; iFrame

private theorem td_blk77_loop_ok
    (hab : TdHab ab)
    (sendCkMid4 : BitVec 32) (recvCkMid4 smPtr sretPtr statePtr : BitVec 64)
    (rcCap : Nat) (rcBuf : BitVec 64) (pa sa : Nat)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (k : Nat) :
    ∀ (chs : List ProtoChainData),
      chs.length = k + 6 → chs.length ≤ rcCap →
      (ctx ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 chs.length) ∗
        ProtoChainSliceOwn m.Block rcBuf .full chs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
        m.Block rcBuf (104 * rcCap) ∗
        ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗ m.Heap pa sa ∗
        ((VecProtoChainOwn m.Block (ab 0 + 28#64) .full (chs.drop (chs.length - 5)) ∗
          ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗ m.Heap pa sa) -∗
         tdWP 79 [.i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr])) ⊢
      tdWP 77 [.i64 (BitVec.ofNat 64 chs.length), .i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
  induction k with
  | zero =>
    intro chs hlen hle
    rcases chs with _ | ⟨ch0, rest⟩; · simp at hlen
    have hrest : rest.length = 5 := by simp at hlen; omega
    iStart as [#hctx [hcap [hbuf [hl [hsl [hun [hblk [hu372 [hu1252 [hheap hk79]]]]]]]]]]
    iApply (td_blk77_step E ab retPost tailPost hab sendCkMid4 recvCkMid4 smPtr sretPtr statePtr
      rcCap rcBuf pa sa hcap63 h104 hbnz hbbnd ch0 rest (by omega) hle)
    iFrame; iIntros [hbuf [hl [hsl [hun [hu372 [hu1252 hheap]]]]]]
    simp only [show ¬(5 < rest.length) by omega, ↓reduceIte]
    iApply hk79; iFrame
    rw [show (ch0 :: rest).drop ((ch0 :: rest).length - 5) = rest by simp [hlen]]
    dsimp only [VecProtoChainOwn]; iExists rcCap, rcBuf
    iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega), by omega, hcap63, h104, hbnz, hbal, hbbnd⟩
    have hcnz : rcCap ≠ 0 := by omega
    simp only [hcnz, ↓reduceIte, ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl,
      ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl]; iFrame
  | succ k' ih =>
    intro chs hlen hle
    rcases chs with _ | ⟨ch0, rest⟩; · simp at hlen
    have hrest : rest.length = k' + 6 := by simp at hlen; omega
    iStart as [#hctx [hcap [hbuf [hl [hsl [hun [hblk [hu372 [hu1252 [hheap hk79]]]]]]]]]]
    iApply (td_blk77_step E ab retPost tailPost hab sendCkMid4 recvCkMid4 smPtr sretPtr statePtr
      rcCap rcBuf pa sa hcap63 h104 hbnz hbbnd ch0 rest (by omega) hle)
    iFrame; iIntros [hbuf [hl [hsl [hun [hu372 [hu1252 hheap]]]]]]
    simp only [show 5 < rest.length by omega, ↓reduceIte]
    iApply (ih rest hrest (by simp at hle; omega))
    rw [show rest.drop (rest.length - 5) = (ch0 :: rest).drop ((ch0 :: rest).length - 5) by simp [List.length_cons, hrest]]
    iFrame

omit [SepPersistent ctx] E in
private theorem pack_protoChain_newRc (block : BitVec 64 → Nat → SepProp) (elemPtr newBuf : BitVec 64)
    (pk : PublicKey) (recvCk : ChainKey) (helem : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hser33 : pk.serialize.length = 33) (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) :
    (((((((((((ptsTo elemPtr .full (leBytes64 33#64) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 newBuf)) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 33#64)) ∗ ptsTo newBuf .full pk.serialize) ∗ block newBuf 33) ∗
      ptsTo (elemPtr + 24#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 32#64) .full (leBytes64 1#64)) ∗
      ptsTo (elemPtr + 40#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 48#64) .full (leBytes64 0#64)) ∗
      ptsTo (elemPtr + 56#64) .full (leBytes64 8#64)) ∗ ptsTo (elemPtr + 64#64) .full (leBytes64 0#64)) ∗
      OptProtoChainKeyOwn block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ⊢
    ProtoChainOwn block elemPtr .full (ProtoChainData.ofReceiverChain ⟨pk, some recvCk, []⟩) := by
  iStart as [[[[[[[[[[[he0a he0b] he16a] hnbBs] hnbBlk] he16b] he32a] he32b] he48a] he48b] he64] hckAtElem]
  dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
  iSplit; · exact helem
  iSplitL [he0a he0b he16a hnbBs hnbBlk]
  · dsimp only [RustVecU8Own, ptsToU64]; iExists 33, newBuf
    iSplit; · exact ⟨by omega, by omega, by decide, hnb_nz, by omega⟩
    rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]; iFrame
  · iSplitL [he16b he32a he32b]
    · dsimp only [RustVecU8Own, ptsToU64]; iExists 0, 1#64
      iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide⟩
      simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; iFrame
    · iSplitL [he48a he48b he64]
      · dsimp only [VecProtoMessageKeyOwn, ptsToU64]; iExists 0, 8#64
        iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩
        simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; iFrame
      · dsimp only [Option.map]; iExact hckAtElem

omit [SepPersistent ctx] E in
private theorem pack_vecProtoChain_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : TdHab ab) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hle : chs.length ≤ rcCap) (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (hcne : rcCap ≠ 0) :
    (((((ptsTo (ab 0 + 28#64) .full (leBytes64 (BitVec.ofNat 64 rcCap)) ∗
      ptsTo (ab 0 + 36#64) .full (leBytes64 rcBuf)) ∗
      ptsTo (ab 0 + 44#64) .full (leBytes64 (BitVec.ofNat 64 chs.length))) ∗
      ProtoChainSliceOwn block rcBuf .full chs) ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length))) ∗
      block rcBuf (104 * rcCap)) ⊢
    VecProtoChainOwn block (ab 0 + 28#64) .full chs := by
  iStart as [[[[[hcap hbuf] hlen] hsl] hun] hblk]
  dsimp only [VecProtoChainOwn, ptsToU64]; iExists rcCap, rcBuf
  iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega), hle, hc63, h104, hbnz, hbal, hbbnd⟩
  simp only [hcne, ↓reduceIte, ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl,
    ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl]; iFrame

private theorem td_blk73_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr newBuf serPtr rcBuf : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (prevCtr : BitVec 32) (rcCap pa4 sa4 : Nat)
    (hrk2 : rk2.length = 32) (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) (hlt_cap : tr.ratchet.receiverChains.length < rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
        receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr }
    (ctx ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 oldChs.length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
      m.Block rcBuf (104 * rcCap) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey recvCk)) ∗
      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ TdDhState rk2 prevCtr,
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 592 ∗
      TdDhKeys newPub newPriv recvCk sendCk, m.Heap pa4 sa4 ∗
      ((ptsToUninit (ab 0) 4 ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗ TdCk660 recvCk, ptsToUninit (ab 0 + 692#64) 688 ∗ m.Heap pa4 sa4) -∗
       TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk)) ⊢
    tdWP 73
      [.i64 (BitVec.ofNat 64 oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
       .i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
  intro oldChs newRc appendedRcs rs'
  iStart as [#hctx [hcap [hbuf [hlen [hsl [hun [hblk [hckPb [hnbBs [hnbBlk [hserBs [hserBlk [hmt [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu404 [hnp [hns [hu1060 [hrck0 [hrck1 [hsck0 [hsck1 [hu1252 [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk24] as ⟨%K73, [%hK73 hk24]⟩
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * oldChs.length)
  have hmadd_eq : rcBuf + BitVec.ofNat 64 oldChs.length * BitVec.zeroExtend 64 104#32 = elemPtr := by
    dsimp only [elemPtr]; congr 1; exact mul_104_bv (n := oldChs.length) (by omega)
  have hmadd_eq' : rcBuf + BitVec.ofNat 64 oldChs.length * 104#64 = elemPtr := hmadd_eq
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h1 : 104 * oldChs.length < 2 ^ 64 := by omega
    have h2 : elemPtr.toNat = rcBuf.toNat + 104 * oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat h1, Nat.mod_eq_of_lt (by omega)]
    omega
  iEq hun, ((by
    have hrem : 104 * (rcCap - oldChs.length) = 104 + 104 * (rcCap - (oldChs.length + 1)) := by omega
    rw [hrem, ptsToUninit_add (by omega)]
    congr 2; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
        ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega) :
    _ = (ptsToUninit elemPtr 104 ∗ ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap - (oldChs.length + 1)))))
  iDestruct hun as [hun104 hunRem]
  iSplitU hun104 [16, 16, 16, 16, 8, 16, 16] as [he0 he16 he32 he48 he64 he72 he88]
  iDestruct (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (ab 0 + 372#64) (elemPtr + 72#64) (by bv_omega)) with [hckPb] as
    ⟨%ckBs, [%hckBs [hckBsP hwandCk]]⟩
  iEq hckBsP, ptsTo_split_16_16_ab0 (ab 0) ckBs hckBs rfl
  iDestruct hckBsP as [hck0 hck1]
  have hck0l : (ckBs.take 16).length = 16 := by simp [hckBs]
  have hck1l : (ckBs.drop 16).length = 16 := by simp [hckBs]
  iEq he64, congrArg (fun p => ptsToUninit (p + 64#64) 8) hmadd_eq.symm
  iEq he72, congrArg (fun p => ptsToUninit (p + 72#64) 16) hmadd_eq.symm
  iEq he88, congrArg (fun p => ptsToUninit (p + 88#64) 16) hmadd_eq.symm
  iHide [hcap hsl hunRem hblk hwandCk hnbBs hnbBlk hserBs hserBlk hmt hu52 hrk2p
    hmfj hpc hu200 hpqr hlik hrik hu292 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hheap hk24] in
    dsimp only [ptsToU64]; wp_steps
    wp_sp64_16 he0 as [he0a he0b]; wp_sp64_16 he32 as [he32a he32b]
    wp_sp64_16 he16 as [he16a he16b]; wp_sp64_16 he48 as [he48a he48b]
    wp_branch hz33
    · exfalso; revert hz33; decide
  iEq he64, congrArg (fun p => ptsTo (p + 64#64) .full (leBytes64 0#64)) hmadd_eq
  iEq he72, congrArg (fun p => ptsTo (p + 72#64) .full _) hmadd_eq
  iEq he88, congrArg (fun p => ptsTo (p + 88#64) .full _) hmadd_eq
  iW128 he72 hck0l; iW128 he88 hck1l
  iCombine he72 he88 as he72All
  iEq he72All, (by rw [show elemPtr + 88#64 = (elemPtr + 72#64) + 16#64 by bv_omega, ptsTo_join_16_16 hckBs] : _ = ptsTo (elemPtr + 72#64) .full ckBs)
  iApplyWand hwandCk he72All as hckAtElem
  let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
  iCombine he0a he0b he16a hnbBs hnbBlk he16b he32a he32b he48a he48b he64 hckAtElem as hchIn
  iDestruct (pack_protoChain_newRc m.Block elemPtr newBuf sm.senderRatchetKey recvCk helem_bnd hser33 hnb_nz hnb_bnd) with [hchIn] as hchOut
  iCombine hsl hchOut as hslIn
  iDestruct (protoChainSlice_append_singleton m.Block oldChs rcBuf newCh (by omega)) with [hslIn] as hslApp
  iReclaimMerge [hck0 hck1] as hu372_32
  iMod (ptsTo_reclaim_len 33 hser33) with [hserBs] as hserUn
  iHide [hcap hbuf hlen hslApp hunRem hblk hmt hu52 hrk2p hmfj hpc hu200 hpqr
    hlik hrik hu292 hu372_32 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hk24] in
    wp_steps; td_free serPtr, 33, pa4, sa4, [hserUn hserBlk hheap], hserNz
  let appendedChs := oldChs ++ [newCh]
  have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by simp [appendedRcs, appendedChs, oldChs, newCh]
  have happ_len : appendedChs.length = oldChs.length + 1 := by simp [appendedChs]
  have hdrop_map : (appendedRcs.drop (appendedRcs.length - 5)).map ProtoChainData.ofReceiverChain =
      appendedChs.drop (appendedChs.length - 5) := by
    rw [List.map_drop, happ_map, show appendedChs.length = appendedRcs.length by simp [appendedChs, appendedRcs, oldChs]]
  iEq hlen, congrArg (fun w => ptsTo (ab 0 + 44#64) .full (leBytes64 w)) (by rw [happ_len]; bv_omega : BitVec.ofNat 64 oldChs.length + 1#64 = BitVec.ofNat 64 appendedChs.length)
  iKeep [hlen] in (wp_steps; td_jump cliHandshakeTryDecrypt_ir_74; wp_steps; wp_branch hlt6)
  on_goal 1 =>
    have hle5 : appendedChs.length ≤ 5 := by
      rw [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq, BitVec.lt_def, ofNat64_toNat (by omega)] at hlt6
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega
    iEq hunRem, congrArg (fun n => ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * n)) (104 * (rcCap - n))) happ_len.symm
    iCombine hcap hbuf hlen hslApp hunRem hblk as hvecIn
    iDestruct (pack_vecProtoChain_ab0 m.Block ab hab rcCap rcBuf appendedChs (by omega) hc63 h104 hbnz hbal hbbnd (by omega)) with [hvecIn] as hvecOut
    have hvec_eq : appendedChs = (appendedRcs.drop (appendedRcs.length - 5)).map .ofReceiverChain := by
      rw [hdrop_map, Nat.sub_eq_zero_of_le hle5, List.drop_zero]
    iEq hvecOut, congrArg (VecProtoChainOwn m.Block (ab 0 + 28#64) .full) hvec_eq
    iReclaimMerge [hu292 hu372_32 hu404] as hu292_704
  on_goal 2 =>
    have hge6 : 6 ≤ appendedChs.length := by
      rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def, ofNat64_toNat (by omega)] at hlt6
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_76
    iSplitU hu404 [72, 520] as [hu404a hu476]
    iReclaimMerge [hu372_32 hu404a] as hu372_104
    iSplitU hu1252 [96, 32] as [hu1252_96 hu1348]
    iEq hunRem, congrArg (fun n => ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * n)) (104 * (rcCap - n))) happ_len.symm
    iApply (td_blk77_loop_ok E ab retPost tailPost hab
      (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0)
      (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0))
      smPtr sretPtr statePtr rcCap rcBuf pa4 sa4 hc63 h104 hbnz hbal hbbnd
      (appendedChs.length - 6) appendedChs (by omega) (by omega))
    dsimp only [ptsToU64]; iFrame
    iIntros [hvecOut [hu372_104 [hu1252_96 hheap]]]
    iEq hvecOut, congrArg (VecProtoChainOwn m.Block (ab 0 + 28#64) .full) hdrop_map.symm
    iReclaimMerge [hu292 hu372_104 hu476] as hu292_704
    iReclaimMerge [hu1252_96 hu1348] as hu1252_128
  all_goals
    iApply (td_blk79_ok (ctx := ctx) ab retPost tailPost hab smPtr sretPtr statePtr msgType32 tr newPub newPriv
      rk2 sendCk recvCk (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2)
    dsimp only [ptsToU64]; iFrame
    iIntros [hu0 [htr [hu292 [h660 [h676 hu692]]]]]; iDestruct (hK73) with [hk24] as hk24; iApply hk24; iFrame

private theorem td_blk53_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (pa1 sa1 : Nat)
    (hrk2 : rk2.length = 32) (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1) :
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
        receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr }
    (ctx ∗ ptsToU32 (ab 0) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      TdTrTail, ptsToUninit (ab 0 + 292#64) 80 ∗
      CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk2, sendCk)) ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 964#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 968#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗ ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsTo (ab 0 + 1060#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗ ptsToUninit (ab 0 + 1156#64) 32 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1220#64) 160 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
         sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (ptsToUninit (ab 0) 4 ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗ TdCk660 recvCk, ptsToUninit (ab 0 + 692#64) 688 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
        TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk)) ⊢
    tdWP 53 [.i64 smPtr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 sretPtr, .i64 statePtr] := by
  intro newRc appendedRcs prevCtr rs'
  iStart as [#hctx [hmt [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc2 [hu444 [h948 [h964 [h968 [hu984 [hnp [hns [h1060 [hu1076 [h1156 [h1188 [h1204 [hu1220 [hsmPk [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk24] as ⟨%K53, [%hK53 hk24]⟩
  let sckb := keyToBytes32 sendCk.key
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  iDestruct (unfold_cc_ok_ab0 m.Block ab rk2 sendCk) with [hcc2] as
    [%_hrk2 [hcct [hrk2a [hrk2b [hrk2c [hrk2d [hsckT [hsckM hsckD]]]]]]]]
  dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32]
  iDestruct hosc as [%_h1 [ho52 [[%_h2 [[%_h3 ho56] [%_h4 ho88]]] [%_h5 [ho120 ho152]]]]]
  iNormAb [ho56 ho88 ho120 ho152]
  iMod (ptsTo_reclaim_len 32 (by decide : (List.replicate 32 0#8).length = 32)) with [hz32] as hu156
  iSplitU hu156 [4, 8, 16, 4] as [hu156a hu160 hu168 hu184]
  iSplitU hu1220 [16, 16, 128] as [hu1220a hu1236 hu1252]
  have hrk2cl : ((rk2.drop 12).take 16).length = 16 := by simp [hrk2]
  have hsckTl : (sckb.take 16).length = 16 := by simp [hsck32]
  have hsckDl : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  iKeep [ho152 hpc hrk2a hrk2b hrk2c hrk2d hsckT hsckM hsckD hu156a hu160 hu168 hu184 hu1220a hu1236] in
    wp_steps; wp_spq hu1220a hu1236
  iW128 hu168 hrk2cl; iW128 hu1220a hsckDl; iW128 hu1236 hsckTl
  iEq hpc, congrArg (fun w => ptsTo (ab 0 + 196#64) .full (leBytes32 w)) (prevCtr_csinc_eq oldSc.chainKey.index)
  iCombine hu156a hu160 hu168 hu184 as h156In
  iEq h156In, by rw [← ab_add (ab 0) (a := 156) (b := 4) (c := 160) rfl, ← ab_add (ab 0) (a := 156) (b := 12) (c := 168) rfl,
      ← ab_add (ab 0) (a := 156) (b := 28) (c := 184) rfl]
  iDestruct (join_rk32_at (ab 0 + 156#64) rk2 hrk2) with [h156In] as hrk2At156
  iReclaimMerge [hcct hrk2a hrk2b hrk2c] as hu372_32
  iReclaimMerge [hrk2d hsckT hsckM hsckD] as hu404_40
  iCombine h948 h964 h968 as h948In
  iEq h948In, by rw [← ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl, ← ab_add (ab 0) (a := 948) (b := 20) (c := 968) rfl]
  iDestruct (pack_ck36_at (ab 0 + 948#64) recvCk (ab0_off_bound hab (off := 948) (len := 36) (by omega))) with [h948In] as hck948
  iMod (u_reclaim4 _ _) with [ho52] as r52
  iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length) with [ho56] as r56
  iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.privateKey.bytes.toList_length) with [ho88] as r88
  have hock32 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hrck_d16 : ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [keyToBytes32, leBytes32]
  iReclaimMerge [r52 r56 r88 ho120 ho152] as hu52_104
  iReclaimMerge [h1060 hu1076 h1156] as hu1060_128
  td_exec 13, 1, 2, (E.pext.public_key_serialize_ok (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1), publicKeySerializeSpec, [hsmPk hheap] by
    iSplit; · exact ⟨rfl, by omega, by omega⟩
    dsimp only [PublicKeyAt]; iFrame
  iIntros %serPtr %serLen [hsmPk [hbox hheap]]
  iEq hbox, (rfl : BoxSliceRegsOwn m.Block _ _ _ = BoxSliceRegsOwn m.Block serPtr serLen sm.senderRatchetKey.serialize)
  dsimp only [BoxSliceRegsOwn]; iDestruct hbox as [%hserP hserBack]
  rcases hserP with ⟨_, hserNz, hserBnd, hserLen⟩; rw [hser33] at hserLen hserBnd; subst hserLen
  iKeep [hsmPk hserBack hheap] in
    wp_steps; wp_branch hbit
    on_goal 2 => (exfalso; revert hbit; decide)
    wp_steps; wp_branch hz33
    on_goal 1 => (exfalso; revert hz33; decide)
    wp_steps; td_noalloc; wp_steps
    td_exec 0, 2, 1, (E.allocOk 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)), tdAllocSpec, [hheap] by
      iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
      iExact hheap
    iIntros %newBuf [%hnbP [hnbUn [hnbBlk hheap]]]
    rcases hnbP with ⟨hnb_nz, _, hnb_bnd⟩
    wp_steps; wp_branch hnz_b
    on_goal 1 => (exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b)
    iEq hserBack, ((by rw [hser33]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]) :
      (if sm.senderRatchetKey.serialize.length = 0 then emp
        else ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr sm.senderRatchetKey.serialize.length) =
      (ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33))
    iDestruct hserBack as [hserBs hserBlk]; wp_steps
    td_exec 24, 3, 1, (E.memcpyOk .full sm.senderRatchetKey.serialize), memcpyUninitSpec, [hnbUn hserBs] by
      iSplit; · exact ⟨by rw [hser33]; rfl, by simpa using hnb_bnd, by simpa [hser33] using hserBnd⟩
      iFrame
    iIntros %_mc [hnbBs [hserBs %_h]]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_66
  iKeep [hu372_32 hck948 hheap] in
    wp_steps
    td_sret 6, 1, (E.pext.chain_key_to_pb_ok (ab 0 + 372#64) (ab 0 + 948#64) .full recvCk (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)), chainKeyToPbSpec, [hu372_32 hck948 hheap] by
      iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega), by omega, by omega⟩
      iFrame
    iIntros [hckPb [hck948 hheap]]
  dsimp only [ChainKeyAt, ptsToU32]; iDestruct hck948 as [%_h948 [hk948 hi948]]
  iReclaimMerge [hu404_40 hu444 hk948 hi948 hu984] as hu404_592
  dsimp only [VecProtoChainOwn]
  iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hrcP [hrcCap [hrcBuf [hrcLen hrcBack]]]]⟩
  rcases hrcP with ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
  iNormAb [hrcBuf hrcLen]
  let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
  let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
  have hcall73 : ∀ (capF : Nat) (bufF : BitVec 64) (paF saF : Nat),
      tr.ratchet.receiverChains.length < capF → capF < 2 ^ 63 → 104 * capF < 2 ^ 63 →
      bufF ≠ 0#64 → bufF.toNat % 8 = 0 → bufF.toNat + 104 * capF ≤ 2 ^ 64 →
      pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ paF →
      sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ saF →
      (ctx ∗ ptsTo (ab 0 + 28#64) .full (leBytes64 (BitVec.ofNat 64 capF)) ∗
        ptsTo (ab 0 + 36#64) .full (leBytes64 bufF) ∗
        ptsTo (ab 0 + 44#64) .full (leBytes64 (BitVec.ofNat 64 oldChs.length)) ∗
        ProtoChainSliceOwn m.Block bufF .full oldChs ∗
        ptsToUninit (bufF + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (capF - oldChs.length)) ∗
        m.Block bufF (104 * capF) ∗ OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey recvCk)) ∗
        ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
        ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
        ptsTo (ab 0) .full (leBytes32 msgType32) ∗ TdDhState rk2 prevCtr,
        ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 592 ∗
        TdDhKeys newPub newPriv recvCk sendCk, PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
        m.Heap paF saF ∗ K53) ⊢
      tdWP 73 [.i64 (BitVec.ofNat 64 oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
        .i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
        .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
        .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
    intro capF bufF paF saF hlt hc63' h104' hnz' hal' hbnd' hpaF hsaF
    iStart as [#hctx [hc [hb [hl [hsl [hun [hbl [hckPb [hnbBs [hnbBlk [hserBs [hserBlk [hmt [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu404 [hnp [hns [hu1060 [h1188 [h1204 [h1220 [h1236 [hu1252 [hsmPk [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
    iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr bufF
      tr sm newPub newPriv rk2 sendCk recvCk prevCtr capF paF saF hrk2 hserNz hnb_nz (by omega)
      hlt hc63' h104' hnz' hal' hbnd')
    dsimp only [ptsToU32, ptsToU64]; iFrame
    iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
    iDestruct (hK53) with [hk24] as hk24; iSpecialize hk24 with paF saF; iApply hk24
    iSplit; · exact ⟨hpaF, hsaF⟩
    iFrame
  iKeep [hrcCap hrcLen] in (dsimp only [ptsToU64]; wp_steps; wp_branch hne_cap)
  · have hlt_c : tr.ratchet.receiverChains.length < rcCap := by
      rw [AtomSep.conditionHolds_NE_subPState] at hne_cap
      have hne' : oldChs.length ≠ rcCap := fun heq => by rw [heq] at hne_cap; simp at hne_cap
      rw [List.length_map] at hne' hle_rc; omega
    have hcnz : rcCap ≠ 0 := by omega
    simp only [hcnz, ↓reduceIte]; iDestruct hrcBack as [hsl [hun hblk]]; rw [zext64_trunc32]
    iApply (hcall73 rcCap rcBuf pa3 sa3 hlt_c hcap63 h104 hbnz hbal hbbnd (by omega) (by omega))
    dsimp only [ptsToU64, PublicKeyAt]; iFrame
  · have heq_c : oldChs.length = rcCap := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne, Bool.not_eq_false', beq_iff_eq] at hne_cap
      have ht := congrArg BitVec.toNat hne_cap
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht; omega
    have hrcCap_le : rcCap ≤ 1000 := by omega
    iEq hrcBuf, congrArg (fun p => ptsTo p .full (leBytes64 rcBuf)) (ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl).symm
    iEq hrcBack, ((by simp only [↓reduceIte]; rfl) : _ = (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
        m.Block rcBuf (104 * rcCap)))
    have hgrowIn : (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
        m.Block rcBuf (104 * rcCap)) ⊢
        ∃ₛ (usedBs : List (BitVec 8)) (B_used : SepProp),
          ⌜usedBs.length = 104 * oldChs.length ∧
            ∀ dst : BitVec 64, dst.toNat + 104 * oldChs.length ≤ 2 ^ 64 →
              (ptsTo dst .full usedBs ∗ B_used ⊢ ProtoChainSliceOwn m.Block dst .full oldChs)⌝ ∗
          (if rcCap = 0 then emp else ptsTo rcBuf .full usedBs ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
            m.Block rcBuf (104 * rcCap)) ∗ B_used := by
      by_cases hcz : rcCap = 0
      · have hold_nil : oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hcz, ↓reduceIte]; iStart; iExists [], emp
        iSplit; · exact ⟨by simp [hold_nil], fun dst _ => by rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
        iFrame
      · simp only [hcz, ↓reduceIte]; iStart as [hsl [hun hblk]]
        iDestruct (ireloc_protoChainSlice m.Block oldChs (by omega) rcBuf) with [hsl] as ⟨%usedBs, %B_used, [%huP [husedBs hB_used]]⟩
        rcases huP with ⟨husedLen, hpack_used⟩
        iEq hun, by rw [← husedLen, show 104 * (rcCap - oldChs.length) = 104 * rcCap - usedBs.length by omega]
        iExists usedBs, B_used; iSplit; · exact ⟨husedLen, hpack_used⟩
        iFrame
    iDestruct (hgrowIn) with [hrcBack] as ⟨%usedBs, %B_used, [%husedP [hgrowBack hB_used]]⟩
    rcases husedP with ⟨husedLen, hpack_used⟩
    iKeep [hrcCap hrcBuf hgrowBack hheap] in
      wp_steps
      td_exec 14, 1, 0, (E.pext.grow_one_chain_ok (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 hrcCap_le), rawVecGrowOneSpec, [hrcCap hrcBuf hgrowBack hheap] by
        iSplit; · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
            by decide, by omega, by omega, by omega, by omega⟩
        dsimp only [ptsToU64]; rw [show ab 0 + 28#64 + 8#64 = ab 0 + BitVec.ofNat 64 (28 + 8) by bv_omega]; iFrame
      iIntros ⟨%newCap, %newBufG, %pa4, %sa4, [%hgp [hcapG [hbufG [husedG [hunG [hblkG hheap]]]]]]⟩
      rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
      wp_steps; td_jump cliHandshakeTryDecrypt_ir_72
    iNormAb [hbufG]
    iCombine husedG hB_used as hslIn
    iDestruct (hpack_used newBufG (by omega)) with [hslIn] as hslG
    iEq hunG, by rw [husedLen, show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega]
    rw [zext64_trunc32]
    iApply (hcall73 newCap newBufG pa4 sa4 (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' (by omega) (by omega))
    dsimp only [ptsToU64, PublicKeyAt]; iFrame

private theorem td_blk46_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage)
    (raw32 : List (BitVec 8)) (pa sa : Nat)
    (hrk1 : rk1.length = 32) (hraw32 : raw32.length = 32)
    (hrcs_le : tr.ratchet.receiverChains.length ≤ 999) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa) :
    let newPriv : PrivateKey := ⟨clampScalar ⟨raw32, hraw32⟩⟩
    let cl := newPriv.bytes.toList
    let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      TdTrTail, ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 72 ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 964#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 968#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗ ptsToUninit (ab 0 + 996#64) 64 ∗
      ptsTo (ab 0 + 1060#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗ ptsTo (ab 0 + 1156#64) .full rk1 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1220#64) 32 ∗ ptsTo (ab 0 + 1252#64) .full cl ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      ((∀ₛ (err : SignalProtocolError) (pa1 sa1 : Nat),
          ⌜pops.createChainEval rk1 sm.senderRatchetKey newPriv = .error err ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa1 sa1 ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rk2 : List (BitVec 8)) (sendCk : ChainKey) (pa4 sa4 : Nat),
          ⌜pops.createChainEval rk1 sm.senderRatchetKey newPriv = .ok (rk2, sendCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0,
            TdBlk24Core { tr with ratchet :=
              { tr.ratchet with
                rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
                receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr } } recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa4 sa4) -∗
          TdBlk24WP smPtr (BitVec.zeroExtend 64 msgType32) sretPtr statePtr recvCk))) ⊢
    tdWP 46 [.i64 smPtr, .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)), .i64 statePtr] := by
  intro newPriv cl newPub newRc appendedRcs prevCtr
  iStart as [#hctx [hsret [hmt [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu372 [hu444 [h948 [h964 [h968 [hu984 [hu996 [h1060 [hu1076 [h1156 [h1188 [h1204 [hu1220 [hcl [hu1284 [hsmPk [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K46, [%hK46 hk]⟩
  have hcl32 : cl.length = 32 := (clampScalar ⟨raw32, hraw32⟩).toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  have hrck32 : (keyToBytes32 recvCk.key).length = 32 := by simp [keyToBytes32]
  iSplitU hu996 [32, 16, 16] as [hu996_32 hu1028a hu1044]
  iKeep [hu996_32 hu1028a hu1044 hcl] in
    wp_steps
    td_sret 5, 1, (E.pext.private_key_derive_pub_ok (ab 0 + 996#64) (ab 0 + 1252#64) .full cl), privateKeyDerivePubBytesSpec, [hu996_32 hcl] by
      iSplit; · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 996) (len := 32) (by omega), ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
      iFrame
    iIntros [hpub996 hcl]
    iEq hcl, ptsTo_split_16_16_ab0 (ab 0) cl hcl32 rfl; iDestruct hcl as [hcl0 hcl1]
    wp_steps; wp_lpq hcl0 hcl1; wp_spq_w hu1028a hu1044 hcl_t, hcl_d
    iCombine hu1028a hu1044 as h1028All
    iEq h1028All, (by rw [← ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl, ptsTo_join_16_16 hcl32] : _ = ptsTo (ab 0 + 1028#64) .full cl)
    iCombine hcl0 hcl1 as hclAll
    iEq hclAll, (by rw [← ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl, ptsTo_join_16_16 hcl32] : _ = ptsTo (ab 0 + 1252#64) .full cl)
    td_exec 22, 1, 0, (E.pext.x25519_static_drop_ok (ab 0 + 1252#64) cl), x25519Drop32CallSpec, [hclAll] by
      iSplit; · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
      iExact hclAll
    iIntros hu1252_32
  iDestruct (pack_priv_ab0 hab (off := 1028) (by omega) newPriv) with [h1028All] as hpriv1028
  iKeep [hu372 h1156 hsmPk hpriv1028 hheap] in
    wp_steps
    td_sret 12, 3, (E.pext.root_key_create_chain_ok (ab 0 + 372#64) (ab 0 + 1156#64) (smPtr + 0x38#64) (ab 0 + 1028#64) .full dqSm .full rk1 sm.senderRatchetKey newPriv pa sa), rootKeyCreateChainSpec, [hu372 h1156 hsmPk hpriv1028 hheap] by
      iSplit
      · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1156) (by omega), hrk1,
          ab0_off_bound hab (off := 1156) (len := 32) (by omega),
          by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
          ab0_off_bound hab (off := 372) (len := 72) (by omega), by omega, by omega⟩
      · iFrame
    iIntros ⟨%pa1, %sa1, [%hp1 [hcc2 [h1156 [hsmPk [hpriv1028 hheap]]]]]⟩
    rcases hp1 with ⟨hpa1, hsa1⟩
    dsimp only [PrivateKeyAt]; iDestruct hpriv1028 as [%_h h1028]
  cases hcc2_eq : pops.createChainEval rk1 sm.senderRatchetKey newPriv with
  | error err =>
    dsimp only [CreateChainResultOwn, ptsToU32]
    iDestruct hcc2 as ⟨%pad4, %tail16, [%herrP [hcct [hpad4 [herr htail16]]]]⟩
    rcases herrP with ⟨_, hp4, ht16⟩
    iKeep [hcct] in (wp_steps; wp_branch hne; · exfalso; revert hne; decide)
    iMod (reclaim_optSenderChain (ab 0 + 52#64) (some oldSc)) with [hosc] as r52_104
    iMod (ptsTo_reclaim_len 32 (by decide : (List.replicate 32 0#8).length = 32)) with [hz32] as r156
    dsimp only [ptsToU64, ptsToU32, IdentityKeyAt, PublicKeyAt]
    iDestruct hlik as [%_hl hlikP]; iDestruct hrik as [%_hr hrikP]
    iReclaimMerge [r52_104 r156 hmfj hpc hu200] as hu52_152
    iMod (ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length) with [hlikP] as r228
    iMod (ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length) with [hrikP] as r260
    iMod (u_reclaim4 _ _) with [hcct] as r372
    iNormAb [hpad4 herr htail16]
    iReclaimMerge [r228 r260 hu292 r372 hpad4] as hu228_152
    have hrck_t16 : ((keyToBytes32 recvCk.key).take 16).length = 16 := by simp [keyToBytes32]
    have hrck_d16 : ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [keyToBytes32, leBytes32]
    have hpub32 : (x25519Pubkey cl).length = 32 := hs_x25519Pubkey_len cl
    iReclaimMerge [htail16 hu444 h948 h964 h968 hu984 hpub996 h1028 h1060 hu1076 h1156
      h1188 h1204 hu1220 hu1252_32 hu1284] as hu428_952
    iDestruct (speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 380#64) (dst := sretPtr) (err := err) hsret48) with [herr] as
      ⟨%w0, %tail40, [%ht40P [hw0 [ht40p hwandErr]]]⟩
    rcases ht40P with ⟨ht40, hw0_ne⟩
    have hb0 : (tail40.take 16).length = 16 := by simp [ht40]
    have hm4 : ((tail40.drop 16).take 4).length = 4 := by simp [ht40]
    have hc16 : ((tail40.drop 20).take 16).length = 16 := by simp [ht40]
    have he4 : (tail40.drop 36).length = 4 := by simp [ht40]
    iNormAb [ht40p]
    iEq ht40p, ptsTo_split4 16 4 16 (by omega) (by omega)
    iDestruct ht40p as [hb0p [hm4p [hc16p he4p]]]; iNormAb [hm4p hc16p he4p]
    iEq hm4p, by rw [← leBytes32_word32_exact hm4]
    iEq he4p, by rw [← leBytes32_word32_exact he4]
    iSplitU hu428_952 [232, 16, 16, 688] as [hu428_232 hu660 hu676 hu692]
    iKeep [hmt hw0 hb0p hm4p hc16p he4p hu660 hu676] in
      dsimp only [ptsToU64]; wp_steps; wp_branch hne2
      on_goal 2 => (exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne2; exact hw0_ne (by bv_omega))
    iW128 hu660 hc16; iW128 hu676 hb0
    iReclaimMerge [hmt hrecv hcnt hu16 hsender] as hu0_28
    iReclaimMerge [hu228_152 hw0 hb0p hm4p hc16p he4p hu428_232] as hu228_432
    iDestruct (Entails.trans hK46 sepAnd_fst) with [hk] as hret_err
    iApply (td_blk12_ok E ab retPost tailPost sretPtr w0
      (BitVec.zeroExtend 64 (word32OfBytesLE ((tail40.drop 16).take 4) 0))
      (BitVec.zeroExtend 64 (word32OfBytesLE (tail40.drop 36) 0))
      tail40 (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa1 sa1 ht40
      (by rw [zext64_trunc32, leBytes32_word32_exact hm4])
      (by rw [zext64_trunc32, leBytes32_word32_exact he4]))
    iFrame
    iIntros [hpoll [hheap hall]]
    iSpecialize hret_err with err pa1 sa1; iApply hret_err
    iSplit; · exact ⟨hcc2_eq, hpa1, hsa1⟩
    dsimp only [PublicKeyAt]; iFrame
  | ok pair2 =>
    rcases pair2 with ⟨rk2, sendCk⟩
    dsimp only [CreateChainResultOwn, ptsToU32]
    iDestruct hcc2 as [%hcc2P [hcct [hrk2 hsendCk]]]
    rcases hcc2P with ⟨_, hrk2⟩
    iKeep [hcct] in (wp_steps; wp_branch hne; on_goal 2 => (exfalso; revert hne; decide))
    iReclaimMerge [hu1220 hu1252_32 hu1284] as hu1220_160
    iCombine hcct hrk2 hsendCk as hcc2In
    iDestruct (pack_createChainOk_ab0 m.Block ab hab rk2 sendCk hrk2) with [hcc2In] as hcc2Out
    iMod (ptsTo_reclaim_len 32 hrk1) with [h1156] as r1156
    have hpubEq : ptsTo (ab 0 + 996#64) .full (x25519Pubkey cl) = ptsTo (ab 0 + 996#64) .full newPub.bytes.toList := rfl
    iEq hpub996, hpubEq
    iApply (td_blk53_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr dqSm tr oldSc sm
      newPub newPriv rk2 sendCk recvCk pa1 sa1 hrk2 hrcs_le (by omega) (by omega))
    dsimp only [ptsToU32]; iFrame
    iIntros %pa4 %sa4 %hp4 [hu0 [htr [hu292 [h660 [h676 [hu692 [hsmPk hheap]]]]]]]
    iDestruct (Entails.trans hK46 sepAnd_snd) with [hk] as hk24
    iSpecialize hk24 with rk2 sendCk pa4 sa4; iApply hk24
    iSplit; · exact ⟨hcc2_eq, by omega, by omega⟩
    iFrame

private theorem td_blk45_to_24_ok
    (hab : TdHab ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (htape32 : 32 ≤ tape.length) (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk45Core tr oldSc rk1 recvCk,
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rs' : RatchetState) (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa'⌝ -∗
          (ptsToUninit sretPtr 48 ∗ TdHdr0, TdBlk24Core { tr with ratchet := rs' } recvCk,
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ m.Heap pa' sa') -∗
          TdBlk24WP smPtr (BitVec.zeroExtend 64 (msgType32.truncate 32)) sretPtr statePtr recvCk))) ⊢
    tdWP 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc1 [hu444 [hsmPk [hcoins [hheap hk]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K45, [%hK45 hk]⟩
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  iDestruct (unfold_cc_ok_ab0 m.Block ab rk1 recvCk) with [hcc1] as
    [%hrk1 [hcct [hrk1a [hrk1b [hrk1c [hrk1d [hrckT [hrckM hrckD]]]]]]]]
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrckTl : (rckb.take 16).length = 16 := by simp [hrck32]
  have hrckDl : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  iSplitU hu444 [504, 16, 4, 16, 12, 16, 48, 16, 80, 4, 8, 16, 4, 16, 16, 32, 16, 16, 96] as
    [hu444_504 hu948 hu964 hu968 hu984 hu996 hu1012 hu1060 hu1076 hu1156 hu1160 hu1168 hu1184 hu1188 hu1204 hu1220 hu1252a hu1268 hu1284]
  iEq hu1184, congrArg (fun off => ptsToUninit (ab 0 + off) 4) (by decide : 1184#64 = BitVec.ofNat 64 (1380 + 18446744073709551420))
  iEq hu1156, congrArg (fun off => ptsToUninit (ab 0 + off) 4) (by decide : 1156#64 = BitVec.ofNat 64 (1380 + 18446744073709551392))
  iHide [hsret hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik
    hrik hu292 hcct hu444_504 hu984 hu1012 hu1076 hu1220 hu1268 hu1284 hsmPk hcoins hheap hk] in
    wp_steps; wp_spq hu1188 hu1204
  iEq hu1184, congrArg (fun off => ptsTo (ab 0 + off) .full _) (by decide : BitVec.ofNat 64 (1380 + 18446744073709551420) = 1184#64)
  iEq hu1156, congrArg (fun off => ptsTo (ab 0 + off) .full _) (by decide : BitVec.ofNat 64 (1380 + 18446744073709551392) = 1156#64)
  iNormAb [hu1160 hu1168 hu948 hu968 hu996 hu1060]
  iMod (ptsTo_reclaim_len 16 hrk1cl) with [hrk1c] as r388
  iReclaimMerge [hcct hrk1a hrk1b] as hu372_16
  iW128 hu1168 hrk1cl; iW128 hu968 hrckDl; iW128 hu1060 hrckDl
  iW128 hu1188 hrckDl; iW128 hu948 hrckTl; iW128 hu1204 hrckTl
  iCombine hu1156 hu1160 hu1168 hu1184 as h1156In
  iEq h1156In, by rw [← ab_add (ab 0) (a := 1156) (b := 4) (c := 1160) rfl, ← ab_add (ab 0) (a := 1156) (b := 12) (c := 1168) rfl,
      ← ab_add (ab 0) (a := 1156) (b := 28) (c := 1184) rfl]
  iDestruct (join_rk32_at (ab 0 + 1156#64) rk1 hrk1) with [h1156In] as hrk1At1156
  iReclaimMerge [hrk1d hrckT hrckM hrckD] as hu404_40
  iReclaimMerge [hu996 hu1012] as hu996_64
  iMod (u_reclaim16 _ _) with [hu1252a] as r1252
  iKeep [hu372_16 r388 hcoins r1252 hu1268] in
    wp_spq hu372_16 r388; iReclaimMerge [hu372_16 r388] as hu372_32; wp_steps
    td_exec 26, 2, 1, (E.coinsFillOk dqTape (ab 0 + 372#64) nextPtr 32 tape), coinsFillUninitSpec, [hu372_32 hcoins] by
      iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega)⟩
      iFrame
    iIntros %_cf [hraw [htapeCons hcoinsNext]]
    rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
    have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
    iEq hraw, congrArg (ptsTo (ab 0 + 372#64) .full) hdraw
    iEq hcoinsNext, ((by rw [hmin]) :
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) =
        CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))
    iClear htapeCons
    iEq hraw, by rw [ptsTo_split_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32,
        ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl, ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl]
    iDestruct hraw as [hb0 [hb1_30 hb31]]; wp_steps
    iEq hb0, congrArg (fun b => ptsTo (ab 0 + 372#64) .full [b]) (and32_0xf8_clamp ((tape.take 32).getD 0 0#8))
    iEq hb31, congrArg (fun b => ptsTo (ab 0 + 403#64) .full [b]) (bfm32_0_5_clamp ((tape.take 32).getD 31 0#8))
    iCombine hb0 hb1_30 hb31 as hcl372
    iEq hcl372, by rw [← ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl, ← ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl,
        clampScalar_merge_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32]
    iEq hcl372, ptsTo_split_16_16_ab0 (ab 0) cl hcl32 rfl; iDestruct hcl372 as [hcl372a hcl388]
    wp_lpq hcl372a hcl388; wp_spq r1252 hu1268
    iRename r1252 to h1252a; iRename hu1268 to h1268; td_jump cliHandshakeTryDecrypt_ir_45
    iW128 h1252a hcl_t; iW128 h1268 hcl_d
    iCombine h1252a h1268 as hcl1252
    iEq hcl1252, (by rw [← ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl, ptsTo_join_16_16 hcl32] : _ = ptsTo (ab 0 + 1252#64) .full cl)
    iReclaimMerge [hcl372a hcl388] as hu372_32
  iReclaimMerge [hu372_32 hu404_40] as hu372_72
  iW128 hu948 hrckTl; iW128 hu968 hrckDl
  iApply (td_blk46_ok E ab retPost tailPost hab (msgType32.truncate 32) smPtr sretPtr statePtr receiverPtr senderPtr
    dqSm tr oldSc rk1 recvCk sm (tape.take 32) pa sa hrk1 hraw32 hrcs_le hsret48 hpa hsa)
  dsimp only [ptsToU32, rckb, cl]; iFrame
  iSplit
  · iIntros %err %pa1 %sa1 %herr [hpoll [hsmPk [hheap hall]]]
    iDestruct (Entails.trans hK45 sepAnd_fst) with [hk] as hret_err
    iSpecialize hret_err with pa1 sa1; iApply hret_err
    iSplit
    · refine ⟨?_, herr.2.1, herr.2.2⟩
      unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
      rw [dite_eq_left hraw32]; simp [herr.1]
    · iFrame
  · iIntros %rk2 %sendCk %pa4 %sa4 %hok
      [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk hheap]]]]]]]]]]]]
    iDestruct (Entails.trans hK45 sepAnd_snd) with [hk] as hk24
    let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
    let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    iSpecialize hk24 with
      { tr.ratchet with
        rootKey := bytesToKey32 rk2, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
        receiverChains := appendedRcs.drop (appendedRcs.length - 5), previousCounter := prevCtr } pa4 sa4
    iApply hk24
    iSplit
    · refine ⟨?_, hok.2.1, hok.2.2⟩
      unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
      rw [dite_eq_left hraw32]
      have hdrop : tr.ratchet.receiverChains.length + 1 - 5 = tr.ratchet.receiverChains.length - 4 := by omega
      simp [hok.1, newPub, newPriv, prevCtr, appendedRcs, newRc, hdrop, hevict]
    · dsimp only [ptsToU32]; iFrame

private theorem td_spqr_err_finish
    (hab : TdHab ab)
    (sretPtr spqrPtr w0 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (spqrState t40 : List (BitVec 8)) (spqrCap paE saE : Nat)
    (ht40 : t40.length = 40) (hspqr : VecBackOk spqrPtr spqrCap spqrState) :
    (ctx ∗ TdErrSret sretPtr w0 t40,
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗ TdTrTail,
      ptsToUninit (ab 0 + 292#64) 40 ∗ ptsTo (ab 0 + 332#64) .full t40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗ VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap paE saE ∗ TdErrPost sretPtr paE saE) ⊢
    if spqrCap = 0 then tdWP 13 [.i64 sretPtr, .i64 w0]
    else tdWP 58 [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr, .i64 w0] := by
  iStart as [#hctx [hsret [hwand [hu0 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [ht40p [hu372 [hspBack [hheap hret]]]]]]]]]]]]]]]
  by_cases hsz : spqrCap = 0 <;> simp only [hsz, ↓reduceIte]
  all_goals
    iCombine hrs2 hpqr hlik hrik as htrP
    iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
    iReclaimMerge [hu228_64 hu292] as hu228_104
  · iReclaimMerge [hu0 hspP hu20] as hu0_28
    iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 t40 (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40)
    iFrame
  · simp only [VecBack, hsz, ↓reduceIte]
    iDestruct hspBack as [hspBs [hspUn hspBlk]]
    iCombine hspBs hspUn as hspAll
    iMod (reclaim_vec_backing hspqr.le) with [hspAll] as hspUnAll
    dsimp only [ptsToU64]; wp_steps; td_jump cliHandshakeTryDecrypt_ir_58
    iReclaimMerge [hu0 hspP hu20] as hu0_28
    iApply (td_blk63_ok E ab retPost tailPost sretPtr w0 spqrPtr spqrCap t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40 hspqr.nz)
    iFrame

private theorem td_blk41_to_43_ok
    (hab : TdHab ab)
    (sretPtr statePtr spqrPtr outPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (rs2 : RatchetState) (sd1 : ProtoSessionData) (spqrState pt : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hct63 : ctLen < 2 ^ 63)
    (hout_nz : outPtr ≠ 0#64) (hpt_lt : pt.length < ctLen)
    (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 656 ∗
      ptsToU64 (ab 0 + 948#64) .full (BitVec.ofNat 64 ctLen) ∗
      ptsToU64 (ab 0 + 956#64) .full outPtr ∗
      ptsToU64 (ab 0 + 964#64) .full (BitVec.ofNat 64 pt.length) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Block outPtr ctLen ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗ m.Heap pa6 sa6 ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWP 41
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrState.length), .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hu0 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [h948 [h956 [h964 [hu972 [hspBack [houtBlk [houtPt [houtUn [hstate [hheap hret]]]]]]]]]]]]]]]]]]]]
  iCombine houtPt houtUn as houtIn
  iDestruct (aes_out_va_bound hpt_lt hct63) with [houtIn] as [%hout_bnd [houtPt houtUn]]
  dsimp only [ptsToU64]
  iCombine h948 h956 as h948p
  iEq h948p, ptsTo_ab_pair64 (ab 0) (a := 948) (b := 956) (BitVec.ofNat 64 ctLen) outPtr rfl
  dsimp only [RustVecU8Own]
  iDestruct hpqr as ⟨%oldPqrCap, %oldPqrPtr, [%holdP [hoCap [hoPtr [hoLen hoBack]]]]⟩
  rcases holdP with ⟨_, hold_le, hold_63, hold_nz, _⟩
  dsimp only [ptsToU64]
  iNormAb [hoPtr hoLen]
  iSplitU hu292 [40, 16, 8, 384, 16, 8, 184] as [hu292a hu332 hu348 hu356 hu740 hu756 hu764]
  have h16l : (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr).length = 16 := by simp [leBytes64]
  iKeep [hoCap hoPtr hoLen hoBack h948p h964 hu740 hu756] in
    wp_steps
    iEq hu740, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 64) = 740#64 from rfl)
    iW128 hu740 h16l
    wp_branch holdz
  on_goal 1 =>
    have hc0 : oldPqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using holdz)
    iEq hoBack, by rw [hc0]
    iClear hoBack
  on_goal 2 =>
    have hcnz : oldPqrCap ≠ 0 := by intro h0; subst h0; simp at holdz
    simp only [hcnz, ↓reduceIte]
    iDestruct hoBack as [hoBs [hoUn hoBlk]]
    iCombine hoBs hoUn as hoAll
    iMod (reclaim_vec_backing hold_le) with [hoAll] as hoUnAll
    iKeep [hoPtr hoUnAll hoBlk hheap] in
      wp_steps
      td_free oldPqrPtr, oldPqrCap, pa6, sa6, [hoUnAll hoBlk hheap], hold_nz
      wp_steps
      td_jump cliHandshakeTryDecrypt_ir_42
  all_goals
    iMod (u_reclaim8 _ _) with [hoCap] as h204
    iMod (u_reclaim8 _ _) with [hoPtr] as h212
    iMod (u_reclaim8 _ _) with [hoLen] as r220
    iKeep [hspP h204 h212 r220 hu332 hu348 hu740 hu756] in
      wp_steps; wp_sp64 h204 h212; td_jump cliHandshakeTryDecrypt_ir_43
    iEq hu332, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (292 + 40) = 332#64 from rfl)
    iW128 hu332 h16l
    iDestruct (Entails.of_eq (ptsToU64_pair_eq (ab 0 + 332#64) (BitVec.ofNat 64 ctLen) outPtr).symm) with [hu332] as [h332a h340a]
    iReclaimMerge [hu0 hspP hu20] as hu0_28
    iReclaimMerge [hu356 hu740 hu756 hu764 h948p h964 hu972] as hu356_1024
    iEq h212, congrArg (fun p => ptsTo p .full (leBytes64 spqrPtr)) (ab_add (ab 0) (a := 204) (b := 8) (c := 212) rfl).symm
    iEq r220, congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 spqrState.length))) (ab_add (ab 0) (a := 204) (b := 16) (c := 220) rfl).symm
    iCombine h204 h212 r220 hspBack as hspvIn
    iDestruct (pack_rustVecU8_at m.Block (ab 0 + 204#64) spqrPtr spqrCap spqrState
      (ab0_off_bound hab (off := 204) (len := 24) (by omega)) hspqr) with [hspvIn] as hspVec
    have hct_nz : ctLen ≠ 0 := by omega
    iCombine houtPt houtUn houtBlk as houtBack
    iEq houtBack, ((by simp only [VecBack, hct_nz, ↓reduceIte, sepConj_assoc]) : _ = VecBack m.Block outPtr ctLen pt)
    iEq hu348, congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 pt.length))) (ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl).symm
    dsimp only [ptsToU64]
    iCombine h332a h340a hu348 houtBack as hptIn
    iDestruct (pack_rustVecU8_at m.Block (ab 0 + 332#64) outPtr ctLen pt
      (ab0_off_bound hab (off := 332) (len := 24) (by omega)) ⟨by omega, hct63, hout_nz, fun _ => hout_bnd⟩) with [hptIn] as hptVec
    iCombine hrs2 hspVec hlik hrik as htrIn
    iDestruct (pack_tripleRatchet_ab0 m.Block ab hab { tr with ratchet := rs2, pqrState := spqrState }) with [htrIn] as htrOut
    iApply (td_blk29_ok E ab retPost tailPost sretPtr statePtr { tr with ratchet := rs2, pqrState := spqrState } sd1 pt pa6 sa6 hab hsret48 hpa6 hsa6)
    iFrame

private theorem td_blk67_to_83_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hfmt : pops.allowAllocFormat)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6) :
    let errAtom := if ctLen = 0 ∨ ctLen % 16 ≠ 0 then aesDecBadLenErrAtom else aesDecFailedErrAtom
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 656 ∗
      ptsToU64 (ab 0 + 948#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (ab 0 + 956#64) .full (pl.atomAddr errAtom.id) ∗
      ptsToU64 (ab 0 + 964#64) .full (BitVec.ofNat 64 errAtom.bytes.length) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap pa6 sa6 ∗
      (∀ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ -∗
        TdErrPost sretPtr pa' sa')) ⊢
    tdWP 67 [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr] := by
  intro errAtom
  iStart as [#hctx [hsret [hmt [hu4 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [h948 [h956 [h964 [hu972 [hspBack [hheap hret]]]]]]]]]]]]]]]]]
  have herr_len : errAtom.bytes.length = if ctLen = 0 ∨ ctLen % 16 ≠ 0 then 51 else 17 := by
    dsimp only [errAtom]; split <;> decide
  have herr_ne_nil : errAtom.bytes ≠ [] := by
    intro h; rw [h] at herr_len; simp at herr_len; split at herr_len <;> omega
  have herr_ctx : ctx ⊢ ptsTo (pl.atomAddr errAtom.id) .discarded errAtom.bytes := by
    dsimp only [errAtom]; split; exact E.aesBadLen; exact E.aesFailed
  have hsym29 : (tdCfg pl m pops).symAddr 29 = pl.symAddr maxLogLevelFilterSym := rfl
  have hsym44 : (tdCfg pl m pops).symAddr 44 =
      pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id := BitVec.add_zero _
  have hsym45 : (tdCfg pl m pops).symAddr 45 = pl.atomAddr str1_1_off89Atom.id := BitVec.add_zero _
  have hsym51 : (tdCfg pl m pops).symAddr 51 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id := BitVec.add_zero _
  iKeep [h956] in (dsimp only [ptsToU64]; wp_steps; wp_branch herrz)
  · iDestruct (E.maxLogOff) with [#hctx] as #hlog0
    iKeep [] in (dsimp only [ptsToU64]; wp_steps; rw [hsym29]; wp_steps; wp_branch hlog)
    · iSplitU hu292 [40, 8, 8, 24, 576] as [hu292a h332a h340a hu348 hu372_576]
      iKeep [h332a h340a] in (wp_steps; wp_sp64 h332a h340a)
      iEq h332a, congrArg (fun p => ptsTo (ab 0 + 332#64) .full (leBytes64 p)) hsym51
      iCombine h332a h340a as h332_16
      iEq h332_16, ptsTo_ab_pair64 (ab 0) (a := 332) (b := 340) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) (BitVec.zeroExtend 64 35#32) rfl
      iMaterialize hu348 as ⟨%pad24, %hpad24, hpad24p⟩
      let t40 := (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) ++ leBytes64 (BitVec.zeroExtend 64 35#32)) ++ pad24
      have ht40 : t40.length = 40 := by simp [t40, leBytes64, hpad24]
      iCombine h332_16 hpad24p as ht40p
      iEq ht40p, (ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, hpad24]) : _ = ptsTo (ab 0 + 332#64) .full t40)
      iReclaimMerge [hmt hu4] as hu0_12
      iReclaimMerge [hu372_576 h948 h956 h964 hu972] as hu372_1008
      have htag20 : ((0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64) - 4#64 = speTagBaseWord + 20#64 := by decide
      iDestruct (spe_copy_wand m.Block sretPtr 20 t40 hsret48 (by decide) ht40) as hwand20
      have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 20#64)
        tr rs2 spqrState t40 spqrCap pa6 sa6 ht40 hspqr
      wp_branch hspnz
      on_goal 1 =>
        have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspnz
        simp only [hcnz, ↓reduceIte] at hf ⊢
      on_goal 2 =>
        have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by have := hspqr.c63; omega)).mp (by simpa using hspnz)
        wp_steps; td_jump cliHandshakeTryDecrypt_ir_83
        simp only [hc0, ↓reduceIte] at hf ⊢
      all_goals
        rw [htag20]; iApply (hf); dsimp only [ptsToU64]; iFrame
        iIntros [hpoll [hheap hall]]; iSpecialize hret with pa6 sa6; iApply hret
        iSplit; · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
        iFrame
    · exfalso; revert hlog; decide
  · iDestruct (herr_ctx) with [#hctx] as #herrP
    iPure herrP with (ptsTo_va_bound herr_ne_nil) as %herr_va
    have hlim_va : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    iSplitU hu292 [40, 24, 1, 15, 8, 8, 560] as [hu292a hu332 hu356 hu357 h372a h380a hu388]
    iSplitU hu972 [24, 8, 8, 368] as [hu972a hu996 hu1004 hu1012]
    iKeep [h372a h380a h964 hu996 hu1004] in
      dsimp only [ptsToU64]; wp_steps; wp_sp64 h372a h380a
    iEq h380a, congrArg (fun p => ptsTo (ab 0 + 380#64) .full (leBytes64 p)) hsym44
    iCombine h372a h380a as h372_16
    iEq h372_16, ptsTo_ab_pair64 (ab 0) (a := 372) (b := 380) (ab 0 + 996#64)
      (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id) rfl
    iCombine hu996 hu1004 as h996_16
    iEq h996_16, ptsTo_ab_pair64 (ab 0) (a := 996) (b := 1004) (pl.atomAddr errAtom.id)
      (BitVec.ofNat 64 errAtom.bytes.length) rfl
    td_sret 20, 2, (E.pext.alloc_format_inner_str_ok hfmt (pl.atomAddr str1_1_off89Atom.id) (ab 0 + 372#64) (ab 0 + 996#64) (pl.atomAddr errAtom.id) (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id) (ab 0 + 332#64) .full .discarded errAtom.bytes pa6 sa6 rfl), allocFmtFormatInnerStrSpec, [hu332 h372_16 h996_16 hheap] by
      iSplit
      · exact ⟨hsym45, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 996) (len := 16) (by omega),
          by simpa using herrz, by omega, by rw [herr_len]; split <;> omega,
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 332) (len := 24) (by omega),
          Or.inl rfl, hpa6, hsa6⟩
      · iFrame
    iIntros ⟨%fmtBs, %pa7, %sa7, [%hp7 [hfmtVec [h372_16 [h996_16 [_herrOut hheap]]]]]⟩
    rcases hp7 with ⟨hpa7, hsa7⟩
    iKeep [hmt hu356] in (dsimp only [ptsToU32]; wp_steps)
    iMaterialize hu357 as ⟨%pad15, %hpad15, hpad15p⟩
    iCombine hu356 hpad15p as h356_16
    iEq h356_16, (ptsTo_join_step (by simp) (by simp [hpad15]) : _ = ptsTo (ab 0 + 356#64) .full (msgType32.truncate 8 :: pad15))
    iCombine hfmtVec h356_16 as hspeIn
    have hspe24 := spe_withString_wand m.Block (ab 0 + 332#64) sretPtr 24 fmtBs (msgType32.truncate 8 :: pad15)
      hsret48 (by decide) (by simp [hpad15])
    rw [ab_add (ab 0) (a := 332) (b := 24) (c := 356) rfl] at hspe24
    iDestruct (hspe24) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand24]]⟩
    iReclaimMerge [hmt hu4] as hu0_12
    have h16_372 : (leBytes64 (ab 0 + 996#64) ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)).length = 16 := by simp [leBytes64]
    have h16_996 : (leBytes64 (pl.atomAddr errAtom.id) ++ leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)).length = 16 := by simp [leBytes64]
    iReclaimMerge [h372_16 hu388 h948 h956 h964 hu972a h996_16 hu1012] as hu372_1008
    have htag24 : (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + 24#64 := by decide
    have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
      tr rs2 spqrState t40 spqrCap pa7 sa7 ht40 hspqr
    wp_branch hspnz
    on_goal 1 =>
      have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspnz
      simp only [hcnz, ↓reduceIte] at hf ⊢
    on_goal 2 =>
      have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by have := hspqr.c63; omega)).mp (by simpa using hspnz)
      wp_steps; td_jump cliHandshakeTryDecrypt_ir_69
      simp only [hc0, ↓reduceIte] at hf ⊢
    all_goals
      rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame
      iIntros [hpoll [hheap hall]]; iSpecialize hret with pa7 sa7; iApply hret
      iSplit; · exact ⟨hpa7, hsa7⟩
      iFrame

private theorem td_blk40_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr spqrPtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (sd1 : ProtoSessionData)
    (sm : SignalMessage) (spqrState : List (BitVec 8)) (spqrCap : Nat) (mks : MessageKeys)
    (pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hspqr : VecBackOk spqrPtr spqrCap spqrState) (hfmt : pops.allowAllocFormat)
    (hpa5 : pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa5)
    (hsa5 : pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa5) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 960 ∗
      ptsTo (ab 0 + 1252#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsToUninit (ab 0 + 1284#64) 32 ∗
      ptsTo (ab 0 + 1316#64) .full (blockToBytesLE mks.iv) ∗
      ptsToUninit (ab 0 + 1332#64) 48 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      AesHwStorageInv pl ∗ m.Heap pa5 sa5 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none ∧
            pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt ∧
            pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    tdWP 40
      [.i64 smPtr, .i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrState.length), .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx [hsret [hmt [hu4 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [hckey [hu1284 [hiv [hu1332 [hspBack [hstate [hctBox [haesHw [hheap hk]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K40, [%hK40 hk]⟩
  iDestruct (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) with [hctBox] as
    ⟨%ctPtr, [%hctP [hctH0 [hctH1 [hctBs hctWand]]]]⟩
  rcases hctP with ⟨hct63, _, hct_lt⟩
  iSplitU hu292 [656, 24, 280] as [hu292_656 hu948 hu972_280]
  iKeep [hctH0 hctH1 hctBs hu948 hckey hiv haesHw hheap] in
    dsimp only [ptsToU64]; wp_steps; wp_lp64 hctH0 hctH1
    td_sret 19, 6, (E.pext.aes256_cbc_decrypt_ok (ab 0 + 948#64) ctPtr (ab 0 + 1252#64) (ab 0 + 1316#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa5 sa5), aes256CbcDecryptSpec, [hu948 hctBs hckey hiv haesHw hheap] by
      iSplit
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [keyToBytes32], by simp [blockToBytesLE],
          hct63, hsm_ct, hct_lt, by omega, by omega⟩
      · iFrame
    iIntros ⟨%pa6, %sa6, [%hp6 [haesRes [hctBs [hckey [hiv [haesHw hheap]]]]]]⟩
    rcases hp6 with ⟨hpa6, hsa6⟩
  iEq hctH1, congrArg (fun p => ptsTo p dqSm (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)))
    (by bv_omega : smPtr + BitVec.ofNat 64 (24 + 8) = smPtr + 0x18#64 + 8#64)
  iCombine hctH1 hctBs as hctTail; iCombine hctH0 hctTail as hctIn
  iApplyWand hctWand hctIn as hctBox
  have hckey32 : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hiv16 : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  iReclaimMerge [hu972_280 hckey hu1284 hiv hu1332] as hu972_408
  dsimp only [AesCbcDecResultOwn]
  cases haes : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
  | none =>
    dsimp only
    let errAtom := if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
      then aesDecBadLenErrAtom else aesDecFailedErrAtom
    have herr_ptr_eq : (if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
        then (pl.atomAddr aesDecBadLenErrAtom.id, 51#64)
        else (pl.atomAddr aesDecFailedErrAtom.id, 17#64)) =
        (pl.atomAddr errAtom.id, BitVec.ofNat 64 errAtom.bytes.length) := by
      dsimp only [errAtom]; split <;> rfl
    rw [herr_ptr_eq]; dsimp only
    iDestruct haesRes as [h948 [h956 h964]]
    iNormAb [h956 h964]
    iKeep [h948] in (dsimp only [ptsToU64]; wp_steps; wp_branch hneg1)
    · iApply (td_blk67_to_83_ok E ab retPost tailPost hab msgType32 sretPtr spqrPtr tr rs2 spqrState
        spqrCap sm.ciphertext.length pa6 sa6 hsret48 hspqr hfmt (by omega) (by omega))
      dsimp only [ptsToU64]; iFrame
      iIntros %pa' %sa' %hp' [hpoll [hheap hall]]
      iDestruct (Entails.trans hK40 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa' sa'; iApply hret_err
      iSplit; · exact ⟨haes, by omega, by omega⟩
      iFrame
    · exfalso; revert hneg1; decide
  | some pt =>
    dsimp only
    iDestruct haesRes as ⟨%outPtr, [%houtP [h948 [h956 [h964 [houtBlk [houtPt houtUn]]]]]]⟩
    rcases houtP with ⟨hout_nz, hpt_lt⟩
    iNormAb [h956 h964]
    iKeep [h948] in
      dsimp only [ptsToU64]; wp_steps; wp_branch hneg1
      · exfalso
        have : BitVec.ofNat 64 sm.ciphertext.length + 1#64 = 0#64 := by
          simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hneg1; bv_omega
        have hne0 := ofNat64_add_one_ne_zero hct63
        simp [this] at hne0
    iReclaimMerge [hmt hu4] as hu0_12
    iApply (td_blk41_to_43_ok E ab retPost tailPost hab sretPtr statePtr spqrPtr outPtr tr rs2 sd1
      spqrState pt spqrCap sm.ciphertext.length pa6 sa6 hsret48 hct63 hout_nz hpt_lt hspqr (by omega) (by omega))
    dsimp only [ptsToU64]; iFrame
    iIntros ⟨%pa', %sa', [%hp' [hpoll [hstate [hheap hall]]]]⟩
    iDestruct (Entails.trans hK40 sepAnd_snd) with [hk] as hret_ok
    iSpecialize hret_ok with pt pa' sa'; iApply hret_ok
    iSplit; · exact ⟨haes, by omega, by omega⟩
    iFrame

private theorem td_blk56_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hspqr : VecBackOk spqrPtr spqrCap spqrState)
    (hpa5 : mallocPhysCost 23 ≤ pa5) (hsa5 : mallocSlotsCost 23 ≤ sa5) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsTo (ab 0 + 12#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 1008 ∗
      VecBack m.Block spqrPtr spqrCap spqrState ∗
      m.Heap pa5 sa5 ∗
      TdErrPost sretPtr (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23)) ⊢
    tdWP 56 [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr] := by
  iStart as [#hctx [hsret [hmt [r4 [h12 [r20 [hrs2 [hpqr [hlik [hrik [hu292_80 [hu372_1008 [hspBack [hheap hret]]]]]]]]]]]]]]
  have hsym42 : (tdCfg pl m pops).symAddr 42 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId := BitVec.add_zero _
  iKeep [hheap] in
    wp_steps; td_noalloc; wp_steps
    td_exec 0, 2, 1, (E.allocOk 23 1 pa5 sa5), tdAllocSpec, [hheap] by
      iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa5, hsa5⟩
      iExact hheap
    iIntros %buf23 [%hbufP [hbufUn [hbufBlk hheap]]]
    iEq hbufUn, (rfl : _ = ptsToUninit buf23 23)
    rcases hbufP with ⟨hbuf_nz, _, hbuf_bnd⟩
    wp_steps; wp_branch hbufz
    · exfalso; rw [beq_iff_eq] at hbufz; exact hbuf_nz hbufz
  let bs23 := lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes
  have hbs23 : bs23.length = 23 := by decide
  have h23_16 : (bs23.take 16).length = 16 := by simp [hbs23]
  have h23_8 : (bs23.drop 15).length = 8 := by simp [hbs23]
  iDestruct (E.rodata5) with [#hctx] as #hrod5
  have hrod_lo : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
      ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded (bs23.take 16) := by
    rw [ptsTo_split2 (bs := bs23) (n := 16) (by omega) (by omega)]; iStart as [h _]; iExact h
  have hrod_hi : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
      ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId + 15#64) .discarded (bs23.drop 15) := by
    rw [ptsTo_split2 (bs := bs23) (n := 15) (by omega) (by omega)]; iStart as [_ h]; iExact h
  iDestruct (hrod_lo) with [#hrod5] as #hrodLo
  iDestruct (hrod_hi) with [#hrod5] as #hrodHi
  iSplitU hu292_80 [40, 8, 8, 8, 1, 15] as [hu292a hu332 hu340 hu348 hu356 hu357]
  iSplitU hbufUn [16, 7] as [hbuf16 hbuf7]
  iKeep [hmt hu332 hu340 hu348 hu356 hbuf16 hbuf7] in
    wp_steps; rw [hsym42]; wp_steps; wp_sp64 hu332 hu340
    iW128 hbuf16 h23_16
    iDestruct (Entails.of_eq (ptsTo_split2 (p := buf23) (bs := bs23.take 16) (n := 15) (by omega) (by omega))) with [hbuf16] as [hbuf15 hbufB15]
    iReclaimMerge [hbufB15 hbuf7] as hbuf8u
    dsimp only [ptsToU32]; wp_steps
  iCombine hbuf15 hbuf8u as hbufFull
  iEq hbufFull, by
    rw [leBytes64_word64_exact h23_8, List.take_take, Nat.min_eq_left (by decide),
        ptsTo_join_step (by simp [hbs23]) (by simp [hbs23]), List.take_append_drop]
  iEq hu340, congrArg (fun p => ptsTo p .full (leBytes64 buf23)) (ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl).symm
  iEq hu348, congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.zeroExtend 64 23#32))) (ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl).symm
  iCombine hbufFull hbufBlk as hv23Back
  iEq hv23Back, ((by
    simp only [VecBack, hbs23, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]) :
    (ptsTo buf23 .full bs23 ∗ m.Block buf23 23) = VecBack m.Block buf23 23 bs23)
  iEq hu332, by rw [show BitVec.zeroExtend 64 23#32 = 23#64 from rfl]
  iEq hu348, by rw [show BitVec.zeroExtend 64 23#32 = BitVec.ofNat 64 bs23.length from by rw [hbs23]; rfl]
  iCombine hu332 hu340 hu348 hv23Back as hv23In
  iDestruct (pack_rustVecU8_at m.Block (ab 0 + 332#64) buf23 23 bs23
    (ab0_off_bound hab (off := 332) (len := 24) (by omega)) ⟨by omega, by decide, hbuf_nz, fun _ => hbuf_bnd⟩) with [hv23In] as hv23Out
  iMaterialize hu357 as ⟨%pad15, %hpad15, hpad15p⟩
  iCombine hu356 hpad15p as h356_16
  iEq h356_16, (ptsTo_join_step (by simp) (by simp [hpad15]) : _ = ptsTo (ab 0 + 356#64) .full (msgType32.truncate 8 :: pad15))
  iCombine hv23Out h356_16 as hspeIn
  have hspe24 := spe_withString_wand m.Block (ab 0 + 332#64) sretPtr 24 bs23 (msgType32.truncate 8 :: pad15)
    hsret48 (by decide) (by simp [hpad15])
  rw [ab_add (ab 0) (a := 332) (b := 24) (c := 356) rfl] at hspe24
  iDestruct (hspe24) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand24]]⟩
  iReclaimMerge [hmt r4] as hu0_12
  have htag24 : (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + 24#64 := by decide
  have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
    tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr
  wp_branch hspz
  on_goal 1 =>
    have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by have := hspqr.c63; omega)).mp (by simpa using hspz)
    simp only [hc0, ↓reduceIte] at hf ⊢
  on_goal 2 =>
    have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
    simp only [hcnz, ↓reduceIte] at hf ⊢
  all_goals (rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame)

private theorem td_blk38_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 32) (spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkg : MessageKeyGenerator) (mp : TdMkgPack ab mkg)
    (spqrOut : Recv) (spqrCap : Nat) (hspqr : VecBackOk spqrPtr spqrCap spqrOut.state)
    (salt : CryptoGames.HKDF.Salt) (pa3 sa3 : Nat)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa3) :
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full c.receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mp.cap) ∗ ptsToU64 (ab 0 + 20#64) .full c.senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 784 ∗
      TdMkgQ mp,
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToU64 (ab 0 + 1252#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (ab 0 + 1260#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 1268#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      OptVecU8Own m.Block (ab 0 + 1276#64) .full spqrOut.key ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      VecBack m.Block spqrPtr spqrCap spqrOut.state ∗
      VecBack m.Block mp.ptr mp.cap mkg.seed ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      AesHwStorageInv pl ∗ m.Heap pa3 sa3 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜(pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
              aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = none) ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block c.sretPtr none ∗
            SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
            TdAddrsC c,
            SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = some pt ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block c.sretPtr (some pt) ∗
            SessionStructureOwn m.Block c.statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } c.sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            TdAddrsC c,
            SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    tdWP 38
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE mp.pad4 0)), .i64 mp.ptr,
       .i64 c.smPtr, .i64 c.sretPtr, .i64 c.statePtr] := by
  intro mks
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [h1252 [h1260 [h1268 [hpqOpt [hu1300 [hspBack [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [haesHw [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K38, [%hK38 hk]⟩
  have hsm_pack : SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ⊢ SignalMessageOwn m.Block c.smPtr c.dqSm c.sm c.smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    refine Entails.trans ?_ (sepExists_intro _ c.smPad)
    exact pure_sepConj_intro_left ⟨hc.hsm120, hc.hsmPad⟩ Entails.rfl
  iDestruct (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1276#64) (ab 0 + 836#64)
    (ab0_off_bound hab (off := 836) (len := 24) (by omega))) with [hpqOpt] as ⟨%pq24, [%hpq24 [hpq24p hpqWand]]⟩
  have hpq16l : (pq24.take 16).length = 16 := by simp [hpq24]
  have hpq8l : (pq24.drop 16).length = 8 := by simp [hpq24]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1276#64) (bs := pq24) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1276) (b := 16) (c := 1292) rfl, ← leBytes64_word64_exact hpq8l])) with [hpq24p] as [hpqLo hpqHi]
  iEq hpqHi, congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)))
    (by decide : 1292#64 = BitVec.ofNat 64 (1380 + 18446744073709551528))
  iSplitU hu292 [80, 4, 4, 8, 8, 16, 16, 16, 16, 376, 16, 8, 216] as
    [hu292_80 hu372 hu376 h380a h388a hu396 hu412 hu428 hu444 hu460 hu836 hu852 hu860]
  have hq0l := mp.hq0; have hq1l := mp.hq1; have hq2l := mp.hq2; have hq3l := mp.hq3
  iKeep [h12 hu372 hu376 h380a h388a hu396 hu412 hu428 hu444 hu836 hu852 hq0p hq1p hq2p hq3p h1260 h1268 hpqLo hpqHi] in
    dsimp only [ptsToU64]
    wp_steps; wp_lpq hq0p hq1p; wp_lp64 h1260 h1268; wp_lpq hq2p hq3p; wp_sp64 h380a h388a
  iEq hu836, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 160) = 836#64 from rfl)
  iW128 hu836 hpq16l
  iCombine hu836 hu852 as hpqDst
  iEq hpqDst, by rw [leBytes64_word64_exact hpq8l, ptsTo_join_step (by rw [hpq16l]; bv_omega) (by omega), List.take_append_drop]
  iApplyWand hpqWand hpqDst as hpqAt836
  iEq hu396, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 24) = 396#64 from rfl)
  iEq hu412, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 40) = 412#64 from rfl)
  iEq hu428, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 56) = 428#64 from rfl)
  iEq hu444, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 72) = 444#64 from rfl)
  iW128 hu396 mp.hq0; iW128 hu412 mp.hq1; iW128 hu428 mp.hq2; iW128 hu444 mp.hq3
  iEq hu372, congrArg (fun w => ptsTo (ab 0 + 372#64) .full (leBytes32 w)) (show (BitVec.zeroExtend 64 1#32).truncate 32 = 1#32 by decide)
  iEq hu376, congrArg (fun w => ptsTo (ab 0 + 376#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE mp.pad4 0))
  iCombine hu428 hu444 as h428444; iCombine hu412 h428444 as h412444; iCombine hu396 h412444 as h396444
  iDestruct (Entails.of_eq mp.hsp_mkg64.symm) with [h396444] as [h396L [h404C h408T]]
  iEq hu376, mp.hp4_eq.symm
  iEq h388a, congrArg (fun p => ptsTo p .full (leBytes64 mp.ptr)) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm
  iEq h396L, congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 mkg.seed.length))) (ab_add (ab 0) (a := 380) (b := 16) (c := 396) rfl).symm
  iCombine h380a h388a h396L hmkgBack as hvIn
  iDestruct (pack_rustVecU8_at m.Block (ab 0 + 380#64) mp.ptr mp.cap mkg.seed
    (ab0_off_bound hab (off := 380) (len := 24) (by omega)) mp.vb) with [hvIn] as hvOut
  iHave hmkgVal : MessageKeyGenValOwn m.Block (ab 0 + 372#64) .full (.seed mkg) with [hu372 hu376 hvOut h404C h408T] by
    dsimp only [MessageKeyGenValOwn, ptsToU32, ptsToU64]
    iExists mp.pad4, mp.tail52
    iSplit; · exact ⟨ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 88) (by omega), mp.hp4, mp.ht52⟩
    rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl,
        ab_add (ab 0) (a := 372) (b := 32) (c := 404) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl]
    iFrame
  iReclaimMerge [hu860 hq0p hq1p hq2p hq3p hu1140] as hu860_392
  iMod (u_reclaim8 _ _) with [h1252] as r1252
  iMod (u_reclaim8 _ _) with [h1260] as r1260
  iMod (u_reclaim8 _ _) with [h1268] as r1268
  iMod (ptsTo_reclaim_len 16 hpq16l) with [hpqLo] as r1276
  iEq hpqHi, congrArg (fun off => ptsTo (ab 0 + off) .full _) (by decide : BitVec.ofNat 64 (1380 + 18446744073709551528) = 1292#64)
  iReclaimMerge [r1252 r1260 r1268 r1276 hpqHi hu1300] as hu1252_128
  iSplitU hu1252_128 [84, 44] as [hu1252_84 hu1336_44]
  td_sret 18, 2, (E.pext.mkg_generate_keys_ok hc.hvm (ab 0 + 372#64) (ab 0 + 836#64) (ab 0 + 1252#64) (.seed mkg) spqrOut.key salt pa3 sa3), mkgGenerateKeysSpec, [hu1252_84 hmkgVal hpqAt836 hheap] by
    iSplit
    · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 88) (by omega),
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 836) (len := 24) (by omega),
        ab0_off_bound hab (off := 1252) (len := 84) (by omega),
        hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact mp.seed_lt)⟩
    · iFrame
  iIntros ⟨%pa4, %sa4, [%hp4 [hmksAt [hu372_88 [hu836_24 hheap]]]]⟩
  rcases hp4 with ⟨hpa4, hsa4⟩
  dsimp only [MessageKeysAt]
  iDestruct hmksAt as [%_hmkB [hckey [hmack [hiv hmctr]]]]
  iNormAb [hmack hiv hmctr]
  iSplitU hu372_88 [48, 40] as [hu372_48 hu420_40]
  iKeep [hrecv hsender] in (dsimp only [ptsToU64]; wp_steps)
  iDestruct (hsm_pack) with [hsmUnp] as hsmOwn
  have hser_some : c.serAddrs ≠ none := by
    have hs := serializeProtocolAddresses_isSome c.senderDev32 c.recipientDev32 hc.hsnd_sid hc.hrcp_sid
    intro hn; simp [hn] at hs
  td_sret 17, 7, (E.pext.signal_msg_verify_mac_ok hc.hvm (ab 0 + 372#64) c.smPtr c.senderPtr c.receiverPtr (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1284#64) c.dqSm .full .full .full c.sm c.smAddrs (ProtocolAddressOwn m.Block c.senderPtr c.dqS c.senderName c.senderDev32 ∗ ProtocolAddressOwn m.Block c.receiverPtr c.dqR c.recipientName c.recipientDev32) c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 (fun _ => ⟨c.dqS, c.dqR, c.senderName, c.recipientName, c.senderDev32, c.recipientDev32, rfl, rfl⟩)), signalMessageVerifyMacSpec, [hu372_48 hsmOwn hsAddr hrAddr hrik hlik hmack hheap] by
    iSplit
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 48) (by omega),
        ab0_off_bound hab (off := 1284) (len := 32) (by omega),
        hc.hsm_ser_lo, hc.hsm_ser_hi, hc.hsm_addrs,
        ⟨fun h0 => absurd h0 hc.hsender_nz, fun hn => absurd hn hser_some⟩,
        by omega, by omega⟩
    · iFrame
  iIntros ⟨%pa5, %sa5, [%hp5 [hvmRes [hsmOwn [[hsAddr hrAddr] [hrik [hlik [hmack hheap]]]]]]]⟩
  rcases hp5 with ⟨hpa5, hsa5⟩
  iMod (u_reclaim8 _ _) with [hrecv] as r4
  iMod (u_reclaim8 _ _) with [hsender] as r20
  iMod (ptsTo_reclaim_len 32 (by simp [keyToBytes32] : (keyToBytes32 mks.macKey).length = 32)) with [hmack] as r1284
  iReclaimMerge [hmctr hu1336_44] as hu1332_48
  have hvm_eq : (if pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true
      then some true else some false) =
      some (pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey) := by
    cases pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey <;> rfl
  iEq hvmRes, by rw [hvm_eq]
  dsimp only [ResultNeg2AnyErrOwn]
  iDestruct hvmRes as ⟨%macPad, [%hmacP [h372w [h380b h381p]]]⟩
  rcases hmacP with ⟨_, _, hmacPad⟩
  iNormAb [h380b h381p]
  iKeep [h372w h380b] in
    dsimp only [ptsToU64, ptsToU8]; wp_steps; wp_branch hne_mac
    on_goal 1 => (exfalso; simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Protocol.DefsLayout.resultOkNeg2Word] at hne_mac; exact absurd hne_mac (by decide))
    wp_steps
  cases hmac : pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_branch hbit0; on_goal 2 => (exfalso; revert hbit0; decide)
    iReclaimMerge [h372w h380b h381p hu420_40 hu460 hu836_24 hu860_392 hckey r1284 hiv hu1332_48] as hu372_1008
    iApply (td_blk56_ok E ab retPost tailPost hab msgType32 c.sretPtr spqrPtr tr rs2 spqrOut.state spqrCap pa5 sa5
      hc.hsret48 hspqr (by omega) (by omega))
    iFrame
    iIntros [hpoll [hheap hall]]
    iDestruct (Entails.trans hK38 sepAnd_fst) with [hk] as hret_err
    iSpecialize hret_err with (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23); iApply hret_err
    iSplit; · exact ⟨Or.inl hmac, by omega, by omega⟩
    iFrame
  | true =>
    simp only [↓reduceIte]
    wp_branch hbit0; on_goal 1 => (exfalso; revert hbit0; decide)
    iReclaimMerge [hu292_80 h372w h380b h381p hu420_40 hu460 hu836_24 hu860_392] as hu292_960
    dsimp only [SignalMessageOwn]
    iDestruct hsmOwn as ⟨%smP7, [%hsmP7P [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]]⟩
    iApply (td_blk40_ok E ab retPost tailPost hab msgType32 c.smPtr c.sretPtr c.statePtr spqrPtr c.dqSm
      tr rs2 c.sd1 c.sm spqrOut.state spqrCap mks pa5 sa5 hc.hsret48 hc.hsm_ct hspqr hc.hfmt (by omega) (by omega))
    dsimp only [ptsToU64]; iFrame
    iSplit
    · iIntros %pa' %sa' %haesN [hpoll [hstate [hsmCt [haesHw [hheap hall]]]]]
      iDestruct (Entails.trans hK38 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa' sa'; iApply hret_err
      iSplit; · exact ⟨Or.inr haesN.1, by omega, by omega⟩
      dsimp only [SignalMessageOwn]; iFrame; iExists smP7; iSplit; · exact hsmP7P
      iFrame
    · iIntros %pt %pa' %sa' %haesS [hpoll [hstate [hsmCt [haesHw [hheap hall]]]]]
      iDestruct (Entails.trans hK38 sepAnd_snd) with [hk] as hret_ok
      iSpecialize hret_ok with pt pa' sa'; iApply hret_ok
      iSplit; · exact ⟨hmac, haesS.1, by omega, by omega⟩
      dsimp only [SignalMessageOwn]; iFrame; iExists smP7; iSplit; · exact hsmP7P
      iFrame

private theorem td_blk60_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkgSeed fmtBs t16 : List (BitVec 8)) (tag mkgCap pa4 sa4 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : t16.length = 16)
    (hmkg : VecBackOk mkgPtr mkgCap mkgSeed) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 88 ∗
      RustVecU8Own m.Block (ab 0 + 380#64) .full fmtBs ∗
      ptsTo (ab 0 + 404#64) .full t16 ∗
      ptsToUninit (ab 0 + 420#64) 960 ∗
      VecBack m.Block mkgPtr mkgCap mkgSeed ∗
      m.Heap pa4 sa4 ∗ TdErrPost sretPtr pa4 sa4) ⊢
    tdWP 60
      [.i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr,
       .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 mkgPtr] := by
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hfmt [ht16p [hu420 [hmkgBack [hheap hret]]]]]]]]]]]]]]]]
  iCombine hfmt ht16p as hspeIn
  have hspe := spe_withString_wand m.Block (ab 0 + 380#64) sretPtr tag fmtBs t16 hsret48 htag ht16
  rw [ab_add (ab 0) (a := 380) (b := 24) (c := 404) rfl] at hspe
  iDestruct (hspe) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand]]⟩
  have ht0l : (t40.take 8).length = 8 := by simp [ht40]
  have ht1l : ((t40.drop 8).take 8).length = 8 := by simp [ht40]
  have ht2l : ((t40.drop 16).take 16).length = 16 := by simp [ht40]
  have ht3l : (t40.drop 32).length = 8 := by simp [ht40]
  iEq ht40p, ptsTo_split4 8 8 16 (p := ab 0 + 380#64) (bs := t40) (by omega) (by omega)
  iDestruct ht40p as [hb0 [hb1 [hb2 hb3]]]; iNormAb [hb1 hb2 hb3]
  iEq hb0, congrArg (ptsTo _ .full) (leBytes64_word64_exact ht0l).symm
  iEq hb1, congrArg (ptsTo _ .full) (leBytes64_word64_exact ht1l).symm
  iEq hb3, congrArg (ptsTo _ .full) (leBytes64_word64_exact ht3l).symm
  iSplitU hu292 [40, 8, 8, 16, 8, 8] as [hu292a h332a h340a hu348 hu364 hu372]
  iKeep [h12 h332a h340a hu348 hu364 hb0 hb1 hb2 hb3] in
    dsimp only [ptsToU64]
    wp_steps; wp_lp64 hb0 hb1; wp_sp64 h332a h340a
    wp_steps; wp_branch hz1
    on_goal 1 => (exfalso; revert hz1; decide)
    iEq hu348, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (292 + 56) = 348#64 from rfl)
    iW128 hu348 ht2l
    wp_steps
  iCombine h332a h340a hu348 hu364 as ht40Dst
  iEq ht40Dst, ((by
    rw [leBytes64_word64_exact ht0l, leBytes64_word64_exact ht1l, leBytes64_word64_exact ht3l]
    simpa only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_join4 8 8 16 (p := ab 0 + 332#64) (bs := t40) (by omega) (by omega)) : _ = ptsTo (ab 0 + 332#64) .full t40)
  iCombine hrs2 hpqr hlik hrik as htrP
  iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
  iReclaimMerge [hu228_64 hu292a] as hu228_104
  iReclaimMerge [hu372 hb0 hb1 hb2 hb3 hu420] as hu372_1008
  iReclaimMerge [hmt hrecv h12 hsender] as hu0_28
  wp_branch hmkgz
  · have hc0 : mkgCap = 0 := (ofNat64_eq_zero_iff (by have := hmkg.c63; omega)).mp (by simpa using hmkgz)
    subst hc0; simp only [VecBack, ↓reduceIte]; iClear hmkgBack
    iApply (td_blk13_ok E ab retPost tailPost sretPtr (speTagBaseWord + BitVec.ofNat 64 tag) t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa4 sa4 ht40)
    iFrame
  · have hcnz : mkgCap ≠ 0 := by intro h0; subst h0; simp at hmkgz
    simp only [VecBack, hcnz, ↓reduceIte]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_62
    iDestruct hmkgBack as [hmBs [hmUn hmBlk]]
    iCombine hmBs hmUn as hmAll
    iMod (reclaim_vec_backing hmkg.le) with [hmAll] as hmUnAll
    iApply (td_blk63_ok E ab retPost tailPost sretPtr (speTagBaseWord + BitVec.ofNat 64 tag) mkgPtr mkgCap t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa4 sa4 ht40 hmkg.nz)
    iFrame

private theorem td_blk49_ok
    (hab : TdHab ab)
    (msgType32 : BitVec 32) (sretPtr receiverPtr senderPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrErr : Error)
    (mkg : MessageKeyGenerator) (mp : TdMkgPack ab mkg) (tail16 : List (BitVec 8)) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (ht16 : tail16.length = 16)
    (hlen_spqr : spqrErrLenOk spqrErr) (hfmt : pops.allowAllocFormat)
    (hpa3 : pops.callPhys ≤ pa3) (hsa3 : pops.callSlots ≤ sa3) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mp.cap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 784 ∗
      TdMkgQ mp,
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToU64 (ab 0 + 1252#64) .full vecNoneNicheWord ∗
      SpqrErrorOwn (ab 0 + 1260#64) .full spqrErr ∗
      ptsTo (ab 0 + 1284#64) .full tail16 ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      VecBack m.Block mp.ptr mp.cap mkg.seed ∗
      m.Heap pa3 sa3 ∗
      (∀ₛ pa4 sa4 : Nat, ⌜pa3 - pops.callPhys ≤ pa4 ∧ sa3 - pops.callSlots ≤ sa4⌝ -∗
        TdErrPost sretPtr pa4 sa4)) ⊢
    tdWP 49
      [.i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 mp.ptr] := by
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [h1252 [herr [ht16p [hu1300 [hmkgBack [hheap hret]]]]]]]]]]]]]]]]]]]]]]
  have hsym40 : (tdCfg pl m pops).symAddr 40 = pl.symAddr spqrErrorFmtSym := rfl
  have hsym41 : (tdCfg pl m pops).symAddr 41 = pl.atomAddr str1_1_off2faAtom.id := BitVec.add_zero _
  have hsym43 : (tdCfg pl m pops).symAddr 43 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id := BitVec.add_zero _
  have h16_916 : (leBytes64 (ab 0 + 996#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)).length = 16 := by simp [leBytes64]
  have hrecl_spqr : SpqrErrorOwn (ab 0 + 996#64) .full spqrErr ⊢ |==> ptsToUninit (ab 0 + 996#64) 24 := by
    dsimp only [SpqrErrorOwn]
    refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbm⟩ => ?_
    exact Entails.trans (AtomSep.sepConj_elim_left _ _) (ptsTo_reclaim_len 24 hbm.1)
  iDestruct (expose_spqrErrorOwn_to (ab 0 + 1260#64) (ab 0 + 996#64) spqrErr
    (ab0_off_bound hab (off := 996) (len := 24) (by omega))) with [herr] as ⟨%ebs16, %ehi8, [%heP [he16 [he8 heWand]]]⟩
  rcases heP with ⟨hebs16, hehi8⟩
  iNormAb [he8]
  iEq he8, by rw [← leBytes64_word64_exact hehi8]
  iSplitU hu292 [88, 24, 16, 496, 8, 8, 64, 16, 8, 56] as
    [hu292_88 hu380 hu404 hu420_496 hu916 hu924 hu932 hu996 hu1012 hu1020]
  iKeep [he16 he8 hu996 hu1012] in
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    iEq hu996, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 48) = 996#64 from rfl)
    iW128 hu996 hebs16
    have he16_sp : ptsTo (ab 0 + 996#64) .full ebs16 = (ptsTo (ab 0 + 996#64) .full [ebs16.getD 0 0#8] ∗ ptsTo (ab 0 + 997#64) .full (ebs16.drop 1)) := by
      rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := ebs16) (n := 1) (by omega) (by omega),
          ab_add (ab 0) (a := 996) (b := 1) (c := 997) rfl]
      have h0 : ebs16.take 1 = [ebs16.getD 0 0#8] := by simpa using list_take1_drop ebs16 0 0#8 (by omega)
      rw [h0]
    iDestruct (Entails.of_eq he16_sp) with [hu996] as [h996b h997r]
    wp_steps
    iCombine h996b h997r as hu996
    iEq hu996, he16_sp.symm
    iEq hu1012, by rw [leBytes64_word64_exact hehi8, ← ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl]
  iCombine hu996 hu1012 as h996In
  iApplyWand heWand h996In as herr996
  have hq0 := mp.hq0; have hq1 := mp.hq1; have hq2 := mp.hq2; have hq3 := mp.hq3
  iReclaimMerge [hu1020 hq0p hq1p hq2p hq3p hu1140 h1252 he16 he8 ht16p hu1300] as hu1020_360
  wp_branch htag0
  all_goals
    iKeep [hu916 hu924] in wp_steps
    iEq hu924, congrArg (fun p => ptsTo (ab 0 + 924#64) .full (leBytes64 p)) hsym40
    iCombine hu916 hu924 as h916_16
    iEq h916_16, ptsTo_ab_pair64 (ab 0) (a := 916) (b := 924) (ab 0 + 996#64) (pl.symAddr spqrErrorFmtSym) rfl
    td_sret 20, 2, (E.pext.alloc_format_inner_err_ok hfmt (pl.atomAddr str1_1_off2faAtom.id) (ab 0 + 916#64) (ab 0 + 996#64) (ab 0 + 380#64) .full spqrErr pa3 sa3 (Or.inr rfl) hlen_spqr), allocFmtFormatInnerErrSpec, [hu380 h916_16 herr996 hheap] by
      iSplit
      · exact ⟨hsym41, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 916) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 380) (len := 24) (by omega), hpa3, hsa3⟩
      · iFrame
    iIntros ⟨%fmtBs, %pa4, %sa4, [%hp4 [hfmt [h916_16 [herr996 hheap]]]]⟩
    rcases hp4 with ⟨hpa4, hsa4⟩
    iMod (ptsTo_reclaim_len 16 h16_916) with [h916_16] as r916
    iMod (hrecl_spqr) with [herr996] as r996
    iReclaimMerge [hu420_496 r916 hu932 r996 hu1020_360] as hu420_960
  on_goal 1 =>
    iSplitU hu404 [8, 8] as [h404a h412a]
    iKeep [h404a h412a] in (wp_steps; wp_sp64 h404a h412a; td_jump cliHandshakeTryDecrypt_ir_59)
    iEq h404a, congrArg (fun p => ptsTo (ab 0 + 404#64) .full (leBytes64 p)) hsym43
    iCombine h404a h412a as h404_16
    iEq h404_16, ptsTo_ab_pair64 (ab 0) (a := 404) (b := 412)
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) (BitVec.zeroExtend 64 7#32) rfl
    rw [show (0x8000000000000001#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 1 by decide]
    iApply (td_blk60_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mp.ptr
      tr rs2 mkg.seed fmtBs (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) ++ leBytes64 (BitVec.zeroExtend 64 7#32))
      1 mp.cap pa4 sa4 hsret48 (by decide) (by simp [leBytes64]) mp.vb)
    iFrame
  on_goal 2 =>
    iSplitU hu404 [1, 15] as [hu404a hu405]
    iKeep [hmt hu404a] in (dsimp only [ptsToU32]; wp_steps; td_jump cliHandshakeTryDecrypt_ir_50)
    iMaterialize hu405 as ⟨%pad15, %hpad15, hpad15p⟩
    iCombine hu404a hpad15p as h404_16
    iEq h404_16, (ptsTo_join_step (by simp) (by simp [hpad15]) : _ = ptsTo (ab 0 + 404#64) .full (msgType32.truncate 8 :: pad15))
    rw [show (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + BitVec.ofNat 64 24 by decide]
    iApply (td_blk60_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mp.ptr
      tr rs2 mkg.seed fmtBs (msgType32.truncate 8 :: pad15)
      24 mp.cap pa4 sa4 hsret48 (by decide) (by simp [hpad15]) mp.vb)
    dsimp only [ptsToU32]; iFrame
  all_goals
    iIntros [hpoll [hheap hall]]; iSpecialize hret with pa4 sa4; iApply hret
    iSplit; · exact ⟨hpa4, hsa4⟩
    iFrame

private theorem td_blk37_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkg : MessageKeyGenerator) (mp : TdMkgPack ab mkg)
    (pa2 sa2 : Nat) (stage34Panic : Bool)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hpan_imp : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true → stage34Panic = true)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa2) :
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full c.receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mp.cap) ∗ ptsToU64 (ab 0 + 20#64) .full c.senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 784 ∗
      TdMkgQ mp,
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToUninit (ab 0 + 1252#64) 48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      VecBack m.Block mp.ptr mp.cap mkg.seed ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜((∃ spqrErr, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet = .error (.err spqrErr)) ∨
            ∃ spqrOut salt, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet = .ok spqrOut ∧
              recvKeyToSalt? spqrOut.key = some salt ∧
              let mks := evalMkgGenerateKeys F (.seed mkg) salt
              (pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
               aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                 (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = none)) ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          TdRetC (m := m) ab c none c.sd1 pa' sa' -∗ retPost []) ∧ₛ
       (∀ₛ (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet = .ok spqrOut ∧
            recvKeyToSalt? spqrOut.key = some salt ∧
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            pops.verifyMacEval F c.sm c.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) c.sm.ciphertext = some pt ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa'⌝ -∗
          TdRetC (m := m) ab c (some pt)
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } c.sd1 with
              pendingPreKey := none, pendingKyberPreKey := none } pa' sa' -∗ retPost []))) ⊢
    tdWP 37
      [.i64 c.smPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE mp.pad4 0)),
       .i64 mp.ptr, .i64 c.sretPtr, .i64 c.statePtr] := by
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [hu1252 [hu1300 [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K37, [%hK37 hk]⟩
  dsimp only [CliHwStorageInv, SmUnpacked]
  iDestruct hhw as [haesHw hspqrHw]
  iDestruct hsmUnp as [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]
  have hcom : spqrRecvCommonPure pops (ab 0 + 204#64) c.smPtr (ab 0 + 1252#64) tr.pqrState c.sm.pqRatchet pa2 sa2 :=
    ⟨ab0_off_ne_zero hab (off := 204) (by omega), ab0_align8 hab (by decide) (by omega),
     ab0_off_bound hab (off := 204) (len := 24) (by omega), hc.hsm_nz, hc.hsm_al, by have := hc.hsm120; omega,
     ab0_off_ne_zero hab (off := 1252) (by omega), ab0_align8 hab (by decide) (by omega),
     ab0_off_bound hab (off := 1252) (len := 48) (by omega),
     hpqr_len, hpqr_val, hc.hsm_pqr, by omega, by omega⟩
  iKeep [hu1252 hpqr hsmPqr hspqrHw hheap habort] in wp_steps
  by_cases hterm : pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet
  on_goal 2 =>
    td_sret_div 3, 2, (E.spqrStuckOk (ab 0 + 204#64) c.smPtr (ab 0 + 1252#64) .full c.dqSm tr.pqrState c.sm.pqRatchet pa2 sa2), spqrRecvStuckSpec, [hu1252 hpqr hsmPqr hspqrHw hheap] by
      iSplit; · exact ⟨rfl, rfl, rfl, hcom, hspqr_term_ok.resolve_right hterm, hterm⟩
      dsimp only [spqrRecvCommonSep]; iFrame
  by_cases hsp_pan : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true
  on_goal 1 =>
    iEq habort, ((by rw [hpan_imp hsp_pan]; simp only [↓reduceIte]) : _ = abortPre)
    td_sret_div 3, 2, (E.spqrPanicOk (ab 0 + 204#64) c.smPtr (ab 0 + 1252#64) .full c.dqSm tr.pqrState c.sm.pqRatchet pa2 sa2), spqrRecvPanicSpec, [hu1252 hpqr hsmPqr hspqrHw hheap habort] by
      iSplit; · exact ⟨rfl, rfl, rfl, hcom, hsp_pan, hterm⟩
      dsimp only [spqrRecvCommonSep]; iFrame
  have hsp_npan : !(recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true := by
    cases hb : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic
    · rfl
    · exact absurd hb hsp_pan
  td_sret 3, 2, (E.pext.spqr_recv_ok E.hmlkem (ab 0 + 204#64) c.smPtr (ab 0 + 1252#64) .full c.dqSm tr.pqrState c.sm.pqRatchet pa2 sa2), spqrRecvSpec, [hu1252 hpqr hsmPqr hheap hspqrHw] by
    iSplit
    · exact ⟨rfl, rfl, rfl, hcom.1, hcom.2.1, hcom.2.2.1, hcom.2.2.2.1, hcom.2.2.2.2.1, hcom.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.2.1,
        hcom.2.2.2.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.2.2.2.1, hsp_npan, hterm,
        hcom.2.2.2.2.2.2.2.2.2.2.2.2.1, hcom.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · iFrame
  iIntros ⟨%pa3, %sa3, [%hp3 [hspRes [hpqr [hsmPqr [hheap hspqrHw]]]]]⟩
  rcases hp3 with ⟨hpa3, hsa3⟩
  cases hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet with
  | error serr =>
    cases serr with
    | panic _ => rw [hrecv] at hsp_npan; cases hsp_npan
    | err spqrErr =>
      dsimp only [SpqrRecvResultOwn]
      iDestruct hspRes as ⟨%tail16, [%ht16P [h1252 [herr ht16p]]]⟩
      rcases ht16P with ⟨_, ht16⟩
      iNormAb [herr]; iNormAb [ht16p]
      dsimp only [ptsToU64]
      iEq h1252, congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 vecNoneNicheWord))
        (by decide : 1252#64 = BitVec.ofNat 64 (1380 + 18446744073709551488))
      iKeep [h1252] in
        wp_steps; wp_branch hneg1
        on_goal 2 => (exfalso; revert hneg1; decide)
      iEq h1252, congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 vecNoneNicheWord))
        (by decide : BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64)
      have hlen_spqr : spqrErrLenOk spqrErr := by
        revert hrecv
        cases spqrErr with
        | invalidParams msg => intro hr; exact False.elim (spqrRecv_not_invalidParams F K tr.pqrState c.sm.pqRatchet hr msg rfl)
        | _ => intro _; trivial
      iClear habort
      iApply (td_blk49_ok E ab retPost tailPost hab msgType32 c.sretPtr c.receiverPtr c.senderPtr
        tr rs2 spqrErr mkg mp tail16 pa3 sa3 hc.hsret48 ht16 hlen_spqr hc.hfmt (by omega) (by omega))
      dsimp only [ptsToU64]; iFrame
      iIntros %pa4 %sa4 %hp4 [hpoll [hheap hall]]
      iDestruct (Entails.trans hK37 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa4 sa4; iApply hret_err
      iSplit; · exact ⟨Or.inl ⟨spqrErr, hrecv⟩, by omega, by omega⟩
      dsimp only [TdRetC, CliHwStorageInv, SignalMessageOwn]; iFrame; iExists c.smPad; iSplit; · exact ⟨hc.hsm120, hc.hsmPad⟩
      iFrame
  | ok spqrOut =>
    dsimp only [SpqrRecvResultOwn, RustVecU8Own]
    iDestruct hspRes as [%_hspB [⟨%spqrCap, %spqrPtr, [%hspP [h1252 [h1260 [h1268 hspBack]]]]⟩ hpqOpt]]
    rcases hspP with ⟨_, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
    iEq hspBack, vecBack_of_full
    iNormAb [h1260 h1268]; iNormAb [hpqOpt]
    dsimp only [ptsToU64]
    iEq h1252, congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
      (by decide : 1252#64 = BitVec.ofNat 64 (1380 + 18446744073709551488))
    iKeep [h1252] in
      wp_steps; wp_branch hneg1
      · exfalso
        have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
          simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hneg1; bv_omega
        have hne0 := ofNat64_add_one_ne_zero hspqr_63
        simp [this] at hne0
    iEq h1252, congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
      (by decide : BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64)
    iClear habort
    rcases Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps F K) F tr.pqrState c.sm.pqRatchet hrecv) with ⟨salt, hsalt⟩
    iApply (td_blk38_ok E ab retPost tailPost hab c hc msgType32 spqrPtr tr rs2 mkg mp
      spqrOut spqrCap ⟨hspqr_le, hspqr_63, hspqr_nz, fun _ => hspqr_bnd⟩ salt pa3 sa3 hsalt (by omega) (by omega))
    dsimp only [ptsToU64, SmUnpacked, RustVecU8Own]; iFrame
    iSplit
    · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [haesHw [hheap hall]]]]]]]
      iDestruct (Entails.trans hK37 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa' sa'; iApply hret_err
      iSplit; · exact ⟨Or.inr ⟨spqrOut, salt, hrecv, hsalt, herrP.1⟩, by omega, by omega⟩
      dsimp only [TdRetC, CliHwStorageInv]; iFrame
    · iIntros %pt %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [haesHw [hheap hall]]]]]]]
      iDestruct (Entails.trans hK37 sepAnd_snd) with [hk] as hret_ok
      iSpecialize hret_ok with spqrOut salt pt pa' sa'; iApply hret_ok
      iSplit; · exact ⟨hrecv, hsalt, hokP.1, hokP.2.1, by omega, by omega⟩
      dsimp only [TdRetC, CliHwStorageInv]; iFrame

private theorem td_blk35_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 fmtPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (rs2 : RatchetState)
    (msgType : MessageType) (mkg : MessageKeyGenerator) (fmtBytes pad4 tail52 : List (BitVec 8))
    (fmtCap pa2 sa2 : Nat)
    (hcmk : pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa2) :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32).isPanic
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      ptsTo (ab 0) .full (leBytes32 (msgType32.truncate 32)) ∗
      ptsTo (ab 0 + 4#64) .full (leBytes64 c.receiverPtr) ∗
      ptsTo (ab 0 + 12#64) .full (leBytes32 c.sm.counter) ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsTo (ab 0 + 20#64) .full (leBytes64 c.senderPtr) ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      TdTrTail,
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 376#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 mkg.counter) ∗
      ptsTo (ab 0 + 408#64) .full tail52 ∗
      ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗
      ptsTo (ab 0 + 948#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
      ptsTo (ab 0 + 956#64) .full (leBytes64 fmtPtr) ∗
      ptsTo (ab 0 + 964#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      ptsTo fmtPtr .full fmtBytes ∗
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap) ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa2 sa2
        (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)) ⊢
    tdWP 35
      [.i64 (BitVec.ofNat 64 fmtCap), .i64 c.smPtr, .i64 fmtPtr,
       .i64 (BitVec.zeroExtend 64 1#32), .i64 c.sretPtr, .i64 c.statePtr] := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrs2 [hpqr [hlik [hrik [hu292_80 [h372t [h376p [hmkgVec [h404c [h408p [hu460_232 [hu692 [hu728 [h948 [h956 [h964 [hu972 [hfmtBs [hfmtRest [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort2 hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K35, [%hK35 hk]⟩
  dsimp only [TdStage34Post] at hK35
  iDestruct (hide_hyp) with [hpqr] as ⟨%PQR, [%hPQR hpqr]⟩
  dsimp only [RustVecU8Own]
  iDestruct hmkgVec as ⟨%mkgCap, %mkgPtr, [%hmkgP [h380 [h388 [h396 hmkgBack]]]]⟩
  iDestruct (hPQR) with [hpqr] as hpqr
  rcases hmkgP with ⟨_, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  iEq hmkgBack, vecBack_of_full
  iNormAb [h388 h396]
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16
  let q2 := (tail52.drop 20).take 16
  let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by
    dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
    rw [ptsTo_split4 4 16 16 (bs := tail52) (by omega) (by omega)]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
    rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
        ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
  have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
  let mp : TdMkgPack ab mkg :=
    ⟨mkgPtr, mkgCap, pad4, tail52, q0, q1, q2, q3, hmkg_seed_lt, hp4, ht52,
     ⟨hmkg_le, hmkg_63, hmkg_nz, fun _ => hmkg_bnd⟩, hq0, hq1, hq2, hq3, hp4_eq, hsp_mkg64⟩
  iCombine h404c h408p as h404_56; iCombine h396 h404_56 as h396_64
  iDestruct (Entails.of_eq (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full _ ∗
    ptsTo (ab 0 + 404#64) .full _ ∗ ptsTo (ab 0 + 408#64) .full _) = _)) with [h396_64] as [hq0s [hq1s [hq2s hq3s]]]
  iEq h376p, hp4_eq
  iReclaimMerge [hcnt hu16] as hu12_8
  iSplitU hu972 [104, 16, 16, 16, 16, 112, 16, 16, 96] as
    [hu972_104 hu1076 hu1092 hu1108 hu1124 hu1140 hu1252 hu1268 hu1284]
  iKeep [hu12_8 h376p h380 h388 hq0s hq1s hq2s hq3s hu1076 hu1092 hu1108 hu1124 hu1252 hu1268] in
    dsimp only [ptsToU64, ptsToU32]
    wp_steps; wp_lp64 h380 h388
    wp_spq_w hu1252 hu1268 hq0, hq1
    wp_spq hu1076 hu1092; iW128 hu1076 hq0; iW128 hu1092 hq1
    wp_spq hu1108 hu1124; iW128 hu1108 hq2; iW128 hu1124 hq3
    wp_steps
  iReclaimMerge [hu292_80 h372t h376p h380 h388 hq0s hq1s hq2s hq3s hu460_232 hu692 hu728 h948
    h956 h964 hu972_104] as hu292_784
  iReclaimMerge [hu1252 hu1268 hu1284] as hu1252_128
  iSplitU hu1252_128 [48, 80] as [hu1252_48 hu1300_80]
  have hpan_imp : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet).isPanic = true → stage34Panic = true := by
    intro hsp_pan; dsimp only [stage34Panic]; unfold evalStage34
    rw [hcmk]; dsimp only
    cases hr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState c.sm.pqRatchet with
    | ok _ => rw [hr] at hsp_pan; cases hsp_pan
    | error e =>
      cases e with
      | err _ => rw [hr] at hsp_pan; cases hsp_pan
      | panic _ => rfl
  wp_branch hfmtz
  on_goal 1 =>
    have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0; simp only [↓reduceIte]; iClear hfmtRest; iClear hfmtBs
  on_goal 2 =>
    have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]
    iDestruct hfmtRest as [hfmtUn hfmtBlk]
    iCombine hfmtBs hfmtUn as hfmtAll
    iMod (reclaim_vec_backing hfmt_le) with [hfmtAll] as hfmtUnAll
    iKeep [hfmtUnAll hfmtBlk hheap] in
      wp_steps
      td_free fmtPtr, fmtCap, pa2, sa2, [hfmtUnAll hfmtBlk hheap], hfmt_nz
      wp_steps
      td_jump cliHandshakeTryDecrypt_ir_36
  all_goals
    iApply (td_blk37_ok E ab retPost tailPost hab c hc (msgType32.truncate 32) tr rs2 mkg mp
      pa2 sa2 stage34Panic hpqr_len hpqr_val hspqr_term_ok hpan_imp hpa2 hsa2)
    dsimp only [ptsToU32, ptsToU64]; iFrame
    iSplit
    · iIntros %pa' %sa' %herrP hret
      iDestruct (Entails.trans hK35 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa' sa'; iApply hret_err
      iSplit
      · refine ⟨?_, herrP.2.1, herrP.2.2⟩
        rcases herrP.1 with ⟨spqrErr, hrecv⟩ | ⟨spqrOut, salt, hrecv, hsalt, hmac | haes⟩
        · simp [evalStage34, hcmk, hrecv]
        · simp [evalStage34, hcmk, hrecv, hsalt, hmac]
        · simp only [evalStage34, hcmk, hrecv, hsalt, haes]; split <;> rfl
      · iExact hret
    · iIntros %spqrOut %salt %pt %pa' %sa' %hokP hret
      rcases hokP with ⟨hrecv, hsalt, hmac, haes, hpa', hsa'⟩
      iDestruct (Entails.trans hK35 sepAnd_snd) with [hk] as hret_ok
      iSpecialize hret_ok with pt
        { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } c.sd1 with pendingPreKey := none, pendingKyberPreKey := none }
        pa' sa'
      iApply hret_ok
      iSplit; · exact ⟨by simp [evalStage34, hcmk, hrecv, hsalt, hmac, haes], hpa', hsa'⟩
      iExact hret

private theorem td_blk25_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (fmtBytes : List (BitVec 8)) (pa1 sa1 : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa1 : pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa1)
    (hsa1 : pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa1) :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32).isPanic
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      TdHdr0C c,
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 400 ∗
      ChainKeyAt (ab 0 + 692#64) .full ck ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗
      RustVecU8Own m.Block (ab 0 + 948#64) .full fmtBytes ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa1 sa1 ∗
      (if stage34Panic then abortPre else emp) ∗
      TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa1 sa1
        (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)) ⊢
    tdWP 25 [.i64 c.smPtr, .i64 msgType32, .i64 c.sretPtr, .i64 c.statePtr] := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hck [hu728 [hfmt [hu972 [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K25, [%hK25 hk]⟩
  dsimp only [RustVecU8Own]
  iDestruct hfmt as ⟨%fmtCap, %fmtPtr, [%hfmtP [h948 [h956 [h964 hfmtBack]]]]⟩
  rcases hfmtP with ⟨_, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
  iNormAb [h956 h964]
  iDestruct (Entails.of_eq (by
    simp only [↓reduceIte]; exact vec_backing_split_ptsTo hfmt_le :
    (if fmtCap = 0 then emp else ptsTo fmtPtr .full fmtBytes ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap
       else emp)) = _)) with [hfmtBack] as [hfmtBs hfmtRest]
  iSplitU hu292 [80, 88, 232] as [hu292_80 hu372_88 hu460_232]
  dsimp only [TripleRatchetOwn, SmUnpacked]
  iDestruct htr as [%_htrB [hrs [hpqr [hlik hrik]]]]
  iNormAb [hpqr hlik hrik]
  iDestruct hsmUnp as [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]
  have habort_split : (if stage34Panic then abortPre else emp) =
      ((if (pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet).1 = .error .panic then abortPre else emp) ∗
       (if (pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet).1 = .error .panic then emp
        else if stage34Panic then abortPre else emp)) := by
    cases hmk : pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet with
    | mk r s =>
      cases r with
      | ok _ => simp [emp_sepConj]
      | error e => cases e <;> simp [stage34Panic, evalStage34, hmk, HrmEval.isPanic, sepConj_emp]
  iDestruct (Entails.of_eq habort_split) with [habort] as [habort1 habort2]
  iKeep [hu0 hcnt h948 h956 h964 hu372_88 hrs hsmPk hck hfmtBs hheap habort1] in
    dsimp only [ptsToU64, ptsToU32]; wp_steps
  td_sret 7, 7, (E.pext.ratchet_consume_mk_ok hcmk_ok (ab 0 + 372#64) (ab 0 + 28#64) (c.smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr c.dqSm .full .full tr.ratchet c.sm.senderRatchetKey ck c.sm.counter msgType fmtBytes pa1 sa1), ratchetConsumeMessageKeySpec, [hu372_88 hrs hsmPk hck hfmtBs hheap habort1] by
    iSplit
    · exact ⟨rfl, rfl, rfl, rfl, by simp,
        by rw [← hmt]; bv_omega,
        rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 88) (by omega),
        by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
    · iFrame
  cases hcmk : pops.consumeMkEval F c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet with
  | mk mkRes rs2 =>
    simp only [hcmk]
    cases mkRes with
    | error mkErr =>
      by_cases hpan : mkErr = .panic
      · subst hpan; simp only [↓reduceIte]; iIntros %hf; exact False.elim hf
      · have hne_pan : Except.error mkErr ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) := by
          intro h; exact hpan (by injection h)
        simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn]
        iIntros ⟨%pa2, %sa2, [%hp2 [⟨%pad4, %tail32, [%hresP [h372t [h376p [herr h428p]]]]⟩ [hrs2 [hsmPk [hu692 [hfmtBs hheap]]]]]]⟩
        rcases hp2 with ⟨hpa2, hsa2⟩
        rcases hresP with ⟨_, _, hp4, ht32⟩
        iNormAb [h376p]; iNormAb [herr]; iNormAb [h428p]
        iKeep [h372t h948 h956] in
          dsimp only [ptsToU32]; wp_steps; wp_branch hne2
          on_goal 1 => (exfalso; revert hne2; decide)
        iDestruct (speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 380#64) (dst := c.sretPtr) (err := mkErr) hc.hsret48) with [herr] as ⟨%w0, %tail40, [%ht40P [h380w [h388p hwand]]]⟩
        rcases ht40P with ⟨ht40, hw0_ne⟩
        have ht0l : (tail40.take 8).length = 8 := by simp [ht40]
        have ht1l : ((tail40.drop 8).take 16).length = 16 := by simp [ht40]
        have ht2l : (tail40.drop 24).length = 16 := by simp [ht40]
        iNormAb [h388p]
        iEq h388p, ptsTo_split3 8 16 (p := ab 0 + 388#64) (bs := tail40) (by omega) (by omega)
        iDestruct h388p as [ht40a [ht40b ht40c]]; iNormAb [ht40b ht40c]
        iEq ht40a, congrArg (ptsTo _ .full) (leBytes64_word64_exact ht0l).symm
        iSplitU hu292_80 [40, 8, 16, 16] as [hu292a hu332 hu340 hu356]
        iSplitU hu972 [280, 16, 16, 96] as [hu972a hu1252 hu1268 hu1284]
        iKeep [hu332 hu340 hu356 h380w ht40a ht40b ht40c hu1252 hu1268] in
          dsimp only [ptsToU64]; wp_steps; wp_lp64 h380w ht40a
          wp_spq_raw hu1252 hu1268; iW128 hu1252 ht1l; iW128 hu1268 ht2l
          wp_step; wp_step; wp_step
          wp_spq hu340 hu356; iW128 hu340 ht1l; iW128 hu356 ht2l
          wp_steps
        iCombine hu332 hu340 hu356 as ht40Dst
        iEq ht40Dst, ((by
          rw [leBytes64_word64_exact ht0l]
          simpa only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] using
            ptsTo_join3 8 16 (p := ab 0 + 332#64) (bs := tail40) (by omega) (by omega)) : _ = ptsTo (ab 0 + 332#64) .full tail40)
        iCombine hrs2 hpqr hlik hrik as htrP
        iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
        iReclaimMerge [hu228_64 hu292a] as hu228_104
        iReclaimMerge [hu0 hrecv hcnt hu16 hsender] as hu0_28
        iReclaimMerge [h372t h376p h380w ht40a ht40b ht40c h428p hu460_232 hu692 hu728 h948
          h956 h964 hu972a hu1252 hu1268 hu1284] as hu372_1008
        iClear habort2
        dsimp only [TdStage34Post] at hK25
        have herr_ev : evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32 = .err := by
          unfold evalStage34; rw [hcmk]
          cases mkErr with
          | panic => exact absurd rfl hpan
          | _ => rfl
        have hpa2_lo : pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤ pa2 := by omega
        have hsa2_lo : sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤ sa2 := by omega
        wp_branch hfmtz
        on_goal 1 =>
          have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
          subst hc0; simp only [↓reduceIte]; iClear hfmtRest; iClear hfmtBs
        on_goal 2 =>
          have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
          simp only [hcnz, ↓reduceIte]
          iDestruct hfmtRest as [hfmtUn hfmtBlk]
          iCombine hfmtBs hfmtUn as hfmtAll
          iMod (reclaim_vec_backing hfmt_le) with [hfmtAll] as hfmtUnAll
          iKeep [hfmtUnAll hfmtBlk hheap] in
            wp_steps
            td_free fmtPtr, fmtCap, pa2, sa2, [hfmtUnAll hfmtBlk hheap], hfmt_nz
            wp_steps
            td_jump cliHandshakeTryDecrypt_ir_27
        all_goals
          wp_steps; wp_branch hne_w0
          · iApply (td_blk13_ok E ab retPost tailPost c.sretPtr w0 tail40 (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa2 sa2 ht40)
            iFrame
            iIntros [hpoll [hheap hall]]
            iDestruct (Entails.trans hK25 sepAnd_fst) with [hk] as hret_err
            iSpecialize hret_err with pa2 sa2; iApply hret_err
            iSplit; · exact ⟨herr_ev, hpa2_lo, hsa2_lo⟩
            dsimp only [TdRetC, SignalMessageOwn]; iFrame; iExists c.smPad; iSplit; · exact ⟨hc.hsm120, hc.hsmPad⟩
            iFrame
          · exfalso
            have : w0 + 2#64 = 0#64 := by simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_w0; bv_omega
            exact hw0_ne (by bv_omega)
    | ok mkg =>
      have hne_pan : Except.ok mkg ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) :=
        fun h => nomatch h
      simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
      iIntros ⟨%pa2, %sa2, [%hp2 [⟨%pad4, %tail52, [%hresP [h372t [h376p [hmkgVec [h404c h408p]]]]]⟩ [hrs2 [hsmPk [hu692 [hfmtBs hheap]]]]]]⟩
      rcases hp2 with ⟨hpa2, hsa2⟩
      rcases hresP with ⟨_, _, hp4, ht52⟩
      have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk
      dsimp only [ptsToU32]
      iNormAb [h376p]; iNormAb [hmkgVec]; iNormAb [h404c h408p]
      iKeep [h372t h948 h956] in
        wp_steps; wp_branch hne2
        on_goal 2 => (exfalso; revert hne2; decide)
      iDestruct (hK25) with [hk] as hk
      have hpa2_w : pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) ≤
          pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length) := by omega
      have hsa2_w : sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) ≤
          sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length) := by omega
      iDestruct (td_stage34_post_weaken ab retPost c tr ck msgType pa2 sa2
        (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)
        hpa2_w hsa2_w) with [hk] as hk
      iApply (td_blk35_ok E ab retPost tailPost hab c hc msgType32 fmtPtr tr ck rs2 msgType
        mkg fmtBytes pad4 tail52 fmtCap pa2 sa2 hcmk hpqr_len hpqr_val hspqr_term_ok hmkg_seed_lt
        hp4 ht52 hfmt_le hfmt_63 hfmt_nz (by omega) (by omega))
      dsimp only [ptsToU64, SmUnpacked]; iFrame

private theorem td_blk24_ok
    (hab : TdHab ab) (c : TdCallCtx) (hc : c.Ok pops)
    (msgType32 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (msgType : MessageType) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState c.sm.pqRatchet)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom c.sm.senderRatchetKey ck c.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length ≤ sa) :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck c.sd1 c.sm msgType c.senderName c.senderDev32 c.recipientName c.recipientDev32).isPanic
    (ctx ∗ ptsToUninit c.sretPtr 48 ∗
      TdHdr0C c,
      TdBlk24Core tr ck,
      SessionStructureOwn m.Block c.statePtr .full c.sd1 ∗
      TdAddrsC c,
      SmUnpacked m.Block c.smPtr c.dqSm c.sm c.smAddrs c.smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa sa ∗
      (if stage34Panic then abortPre else emp) ∗
      TdStage34Post (m := m) (F := F) (K := K) (pops := pops) ab retPost c tr ck msgType pa sa
        (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
        (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)) ⊢
    TdBlk24WP c.smPtr msgType32 c.sretPtr c.statePtr ck := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]
  have hsym37 : (tdCfg pl m pops).symAddr 37 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  iSplitU hu692 [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360] as
    [hu692a hu708 hu712 hu728 hu948 hu956 hu964 hu972 hu996 hu1004 hu1012 hu1020]
  iKeep [hsender h660 h676 hu692a hu708 hu712 hu948 hu956 hu964 hu996 hu1004 hu1012] in
    dsimp only [ptsToU64]; wp_steps
  iEq hu692a, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 16) = 692#64 from rfl)
  iEq hu712, congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 36) = 712#64 from rfl)
  iW128 hu692a hck_t16; iW128 hu712 hck_d20
  iEq hu708, congrArg (fun w => ptsTo (ab 0 + 708#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE ((ckb.drop 16).take 4) 0))
  iEq hu708, congrArg (fun p => ptsTo p .full (leBytes32 (word32OfBytesLE ((ckb.drop 16).take 4) 0)))
    (ab_add (ab 0) (a := 692) (b := 16) (c := 708) rfl).symm
  iEq hu712, congrArg (fun p => ptsTo p .full (ckb.drop 20 ++ leBytes32 ck.index))
    (ab_add (ab 0) (a := 692) (b := 20) (c := 712) rfl).symm
  iCombine hu692a hu708 hu712 as hckIn
  iDestruct (pack_ck36_at (ab 0 + 692#64) ck (ab0_off_bound hab (off := 692) (len := 36) (by omega))) with [hckIn] as hck692
  iReclaimMerge [hu292 h660 h676] as hu292_400
  iEq hu1004, congrArg (fun p => ptsTo (ab 0 + 1004#64) .full (leBytes64 p)) hsym37
  iEq hu1012, congrArg (fun w => ptsTo (ab 0 + 1012#64) .full (leBytes64 w)) (show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl)
  iEq hu956, congrArg (fun w => ptsTo (ab 0 + 956#64) .full (leBytes64 w)) (show BitVec.zeroExtend 64 1#32 = 1#64 from rfl)
  iKeep [hsAddr hu996 hu1004 hu1012 hu948 hu956 hu964 hheap] in
    td_exec 23, 2, 1, (E.hfmt_ok c.senderPtr (ab 0 + 996#64) (ab 0 + 948#64) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) c.dqS c.senderName c.senderDev32 pa sa), protocolAddressFmtSpec, [hsAddr hu996 hu1004 hu1012 hu948 hu956 hu964 hheap] by
      iSplit
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 996) (len := 24) (by omega),
          ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 948) (len := 24) (by omega),
          Or.inr rfl, serviceIdParse_length_le_1048576 hc.hsnd_sid, by omega, by omega⟩
      · dsimp only [ptsToU64]
        rw [ab_add (ab 0) (a := 996) (b := 8) (c := 1004) rfl, ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl,
            ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl, ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl]
        iFrame
    iIntros %rfmt ⟨%pa1, %sa1, %fmtBytes, [%hfmtP [hsAddr [hu996 [hfmtVec hheap]]]]⟩
    rcases hfmtP with ⟨hfmt0, hpa1, hsa1⟩
    wp_steps; wp_branch hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
  iReclaimMerge [hu972 hu996 hu1020] as hu972_408
  iDestruct (td_stage34_post_weaken ab retPost c tr ck msgType pa1 sa1
    (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost c.sm.ciphertext.length)
    (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost c.sm.ciphertext.length)
    (by omega) (by omega)) with [hk] as hk
  iApply (td_blk25_ok E ab retPost tailPost hab c hc msgType32 tr ck msgType fmtBytes pa1 sa1
    hmt hch_ok hmfj hpqr_len hpqr_val hspqr_term_ok hcmk_ok hcmk_dom hseed_lt (by omega) (by omega))
  dsimp only [ptsToU64]; iFrame

end TdBlocks

/-! ### Top-Level V2 Entry Proof & Headline `AbiCallOk` Theorems -/

private theorem td_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    let abi := tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail
    ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      TdHab ab →
      (ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) ∗
        ptsToUninit (ab 0) 1380) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab
        (fun _ =>
          abi.post (CallSig.regsOfVals (cLocs 7)
            [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {} ∗
          ptsToUninit (ab 0) 1380)
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {}) := by
  intro abi ab a0 a1 a2 a3 a4 a5 a6 hab
  dsimp only [abi, tryDecryptWithStateSpec, CallSig.regsOfVals, cLocs, RegLoc.write,
    AtomSep.ABI.V2.writeGpr8, AbiVal.as64]
  iStart as [#hctx [[%hpre [hsret [hstate [hsAddr [hrAddr [hsmOwn [hcoins [hhw [hheap habort]]]]]]]]] huAll]]
  rcases hpre with ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
    hsm_nz, hsm_al, hsm_addrs, hbd, _, hpa_tot, hsa_tot⟩
  change a0 = sretPtr at h0; change a1 = statePtr at h1; change a2 = senderPtr at h2
  change a3 = receiverPtr at h3; change a4 = smPtr at h4
  change a5.truncate 8 = messageTypeByte msgType at h5; change a6 = sessType at h6
  subst a0; subst a1; subst a2; subst a3; subst a4; subst a6
  rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
  dsimp only [SignalMessageOwn]
  iDestruct hsmOwn as ⟨%smPad, [%hsmP [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]]⟩
  rcases hsmP with ⟨hsm120, hsmPad⟩
  let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
  have hrc_ex : (∃ tr, pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain := fun ⟨tr, htr⟩ => (htr_all _ tr htr).1
  have hmt_zext : (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = messageTypeByte msgType := by
    rw [show (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = a5.truncate 8 by bv_omega]; exact h5
  let c : TdCallCtx :=
    ⟨smPtr, sretPtr, statePtr, receiverPtr, senderPtr, dqS, dqR, dqSm,
     pops.trSessionAfter sd, sm, smAddrs, smPad, senderName, senderDev32, recipientName, recipientDev32⟩
  let resPost (optPt : Option (List (BitVec 8))) (sd' : ProtoSessionData)
      (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) : SepProp :=
    ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
    PollReadyVecResultOwn m.Block sretPtr optPt ∗ SessionStructureOwn m.Block statePtr .full sd' ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa sa
  let topPost : SepProp :=
    ((let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
      match res with
      | .panic => ⌜False⌝
      | .err => ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
          resPost none sdErr pa sa np' tp'
      | .ok (pt, sd'') => ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          resPost (some pt) sd'' pa sa np' tp') ∗ ptsToUninit (ab 0) 1380)
  have hret_err_top : ∀ (pa' sa' : Nat) (sd' : ProtoSessionData) (next' : BitVec 64) (tape' : List (BitVec 8)),
      res = .err →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
      (TdRetC (m := m) ab { c with sd1 := sd' } none sd' pa' sa' ∗ CoinsState pl dqTape next' tape') ⊢
      topPost := by
    intro pa' sa' sd' next' tape' hre hpa' hsa'
    dsimp only [topPost, resPost, TdRetC, c]
    rw [show evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape = .err from hre]
    dsimp only []
    iStart as [[hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]] hcoins]
    iSplitR [hall]
    · iExists pa', sa', sd', next', tape'
      iSplit; · exact ⟨hpa', hsa'⟩
      iFrame
    · iExact hall
  have hret_ok_top : ∀ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat)
      (next' : BitVec 64) (tape' : List (BitVec 8)),
      res = .ok (pt, sd'') →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
      (TdRetC (m := m) ab c (some pt) sd'' pa' sa' ∗ CoinsState pl dqTape next' tape') ⊢
      topPost := by
    intro pt sd'' pa' sa' next' tape' hro hpa' hsa'
    dsimp only [topPost, resPost, TdRetC, c]
    rw [show evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape = .ok (pt, sd'') from hro]
    dsimp only []
    iStart as [[hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]] hcoins]
    iSplitR [hall]
    · iExists pa', sa', next', tape'
      iSplit; · exact ⟨hpa', hsa'⟩
      iFrame
    · iExact hall
  have hcall24 : ∀ (mtW next' : BitVec 64) (tape' : List (BitVec 8)) (tr' : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (pa' sa' : Nat),
      mtW.truncate 8 = messageTypeByte msgType →
      c.Ok pops →
      ChainsOk tr'.ratchet → tr'.ratchet.maxForwardJumps ≤ 25000 →
      tr'.pqrState.length ≤ 300000 → pops.trPqrValid tr'.pqrState →
      (pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr'.pqrState sm.pqRatchet) →
      pops.allowConsumeMk → pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr'.ratchet →
      (∀ rc ∈ tr'.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) →
      res = evalStage34 F K pops tr' ck c.sd1 sm msgType senderName senderDev32 recipientName recipientDev32 →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤
        pa' - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤
        sa' - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) →
      pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa' →
      pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa' →
      (ctx ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr' ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688 ∗
        SessionStructureOwn m.Block statePtr .full c.sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CoinsState pl dqTape next' tape' ∗ CliHwStorageInv pl ∗ m.Heap pa' sa' ∗
        (if res.isPanic then abortPre else emp)) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab (fun _ => topPost) 24
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 mtW, .i64 sretPtr, .i64 statePtr]
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr sretPtr, .gpr statePtr, .gpr senderPtr, .gpr receiverPtr, .gpr smPtr, .gpr a5, .gpr sessType]) {}) := by
    intro mtW next' tape' tr' ck pa' sa' hmt hc hch hmfj hpqr_l hpqr_v hterm hcmk hdom hseed hres_eq hpa_lo hsa_lo hpa' hsa'
    iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hstate [hsAddr [hrAddr [hsmUnp [hcoins [hhw [hheap habort]]]]]]]]]]]]]]]]]]]
    iEq habort, congrArg (fun b => if b then abortPre else emp) (congrArg HrmEval.isPanic hres_eq)
    iApply (td_blk24_ok E ab (fun _ => topPost) _ hab c hc mtW tr' ck msgType pa' sa'
      hmt hch hmfj hpqr_l hpqr_v hterm hcmk hdom hseed hpa' hsa')
    iFrame
    dsimp only [TdStage34Post]
    iSplit
    · iIntros %pa'' %sa'' %herrP hret
      iApply (hret_err_top pa'' sa'' c.sd1 next' tape' (by rw [hres_eq]; exact herrP.1)
        (by dsimp only [c] at herrP; omega) (by dsimp only [c] at herrP; omega))
      iFrame
    · iIntros %pt %sd'' %pa'' %sa'' %hokP hret
      iApply (hret_ok_top pt sd'' pa'' sa'' next' tape' (by rw [hres_eq]; exact hokP.1)
        (by dsimp only [c] at hokP; omega) (by dsimp only [c] at hokP; omega))
      iFrame
  iApply (td_blk0_to_8_ok E ab _ _ hab sretPtr statePtr senderPtr receiverPtr smPtr a5 sessType
    dqS dqR sd senderName senderDev32 recipientName recipientDev32 hlik_len hrik_len)
  iFrame
  iIntros %selfW %hself [hu0 [hsender [hu28 [hstate [hsAddr hrAddr]]]]]
  iApply (td_blk8_to_24_45_ok E ab _ _ hab statePtr selfW sretPtr smPtr
    (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr (BitVec.zeroExtend 64 (a5.truncate 32)) senderPtr
    dqSm sd (evalIsSelfSend sd recipientName senderName) sm physAvail slotsAvail
    hself hsret48
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hrc_ex)
  iFrame
  iSplit
  · iIntros %pa' %sa' %herrP [hpoll [hstate [hsmPk [hsmC [hheap hall]]]]]
    have hres_err : res = .err := by
      dsimp only [res, evalTryDecryptWithState]
      rcases herrP.1 with htr | ⟨tr, htr, hfind | ⟨hfind, hsc | ⟨oldSc, hsc, hcc1⟩⟩⟩
      · cases hex : pops.trExtract sd (evalIsSelfSend sd recipientName senderName) with
        | error _ => rfl
        | ok _ => rw [hex] at htr; cases htr
      · rw [htr]; dsimp only; rw [hfind]
      · rw [htr]; dsimp only; rw [hfind]; dsimp only; unfold evalDhRatchetStep; rw [hsc]
      · rw [htr]; dsimp only; rw [hfind]; dsimp only; unfold evalDhRatchetStep; rw [hsc]; dsimp only
        cases hc : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey with
        | error _ => rfl
        | ok _ => rw [hc] at hcc1; cases hcc1
    iClear habort
    iApply (hret_err_top pa' sa' c.sd1 nextPtr tape hres_err
      (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
    dsimp only [TdRetC, SignalMessageOwn, c]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
    iFrame
  · iSplit
    · iIntros %tr %ck %pa1 %sa1 %hp1 [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hstate [hsmPk [hsmC hheap]]]]]]]]]]]]]]
      rcases hp1 with ⟨htr, hfind, hpa1, hsa1⟩
      rcases htr_all _ tr htr with ⟨_, hch_ok, hmfj, _, hpqr_len, hpqr_val, _, hseed_lt, _, hspqr_term_ok, hvm, hfmt, hcmk_ok, hcmk_find, _⟩
      iApply (hcall24 (BitVec.zeroExtend 64 (a5.truncate 32)) nextPtr tape tr ck pa1 sa1 hmt_zext
        ⟨hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad, hsm_ser_lo, hsm_ser_hi, hsm_addrs, hsm_pqr, hsm_ct, hsnd_sid, hrcp_sid, hvm, hfmt⟩
        hch_ok (hmfj rfl) hpqr_len hpqr_val hspqr_term_ok hcmk_ok (hcmk_find ck msgType hfind) hseed_lt
        (by dsimp only [res, evalTryDecryptWithState, evalStage34, c]; rw [htr]; dsimp only; rw [hfind, hcommit]; rfl)
        (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega)
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
      dsimp only [SmUnpacked]; iFrame
    · iIntros %tr %oldSc %rk1 %recvCk %pa2 %sa2 %hp2 [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc1 [hu444 [hstate [hsmPk [hsmC hheap]]]]]]]]]]]]]]]]]]]]]
      rcases hp2 with ⟨htr, hfind, hsc, hcc1, hpa2, hsa2⟩
      rcases htr_all _ tr htr with ⟨_, _, hmfj, hdh_ok, hpqr_len, hpqr_val, hrcs_le, hseed_lt, htape32_fn, hspqr_term_ok, hvm, hfmt, hcmk_ok, _, hcmk_dh⟩
      have htape32 : 32 ≤ tape.length := htape32_fn hfind
      iApply (td_blk45_to_24_ok E ab _ _ hab (BitVec.zeroExtend 64 (a5.truncate 32)) smPtr sretPtr statePtr
        receiverPtr senderPtr nextPtr dqSm dqTape tr oldSc rk1 recvCk sm tape pa2 sa2 hsc hcc1 htape32 hrcs_le hsret48
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hevict)
      iFrame
      iSplit
      · iIntros %pa' %sa' %hdhN [hpoll [hsmPk [hcoins [hheap hall]]]]
        have hres_err : res = .err := by
          dsimp only [res, evalTryDecryptWithState]; rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdhN.1]
        iClear habort
        iApply (hret_err_top pa' sa' c.sd1 (nextPtr + 32#64) (tape.drop 32) hres_err
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
        dsimp only [TdRetC, SignalMessageOwn, c]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
        iFrame
      · iIntros %rs' %pa3 %sa3 %hdhP [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk [hcoins hheap]]]]]]]]]]]]]
        rcases hdhP with ⟨hdh, hpa3, hsa3⟩
        have hmfj' : rs'.maxForwardJumps ≤ 25000 := by
          have hmfj0 := hmfj rfl
          unfold evalDhRatchetStep at hdh
          rw [hsc] at hdh; dsimp only at hdh; rw [hcc1] at hdh; dsimp only at hdh
          have h32 : (tape.take 32).length = 32 := by simp [htape32]
          rw [dite_eq_left h32] at hdh
          cases hc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
          | error _ => rw [hc2] at hdh; cases hdh
          | ok p2 => rcases p2 with ⟨rk2, sck⟩; simp only [hc2, Option.some.injEq, Prod.mk.injEq] at hdh; rw [← hdh.1]; exact hmfj0
        iApply (hcall24 (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32))
          (nextPtr + 32#64) (tape.drop 32) { tr with ratchet := rs' } recvCk pa3 sa3
          (by rw [zext64_trunc32]; exact hmt_zext)
          ⟨hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad, hsm_ser_lo, hsm_ser_hi, hsm_addrs, hsm_pqr, hsm_ct, hsnd_sid, hrcp_sid, hvm, hfmt⟩
          (hdh_ok rs' recvCk hdh) hmfj' hpqr_len hpqr_val hspqr_term_ok hcmk_ok
          (hcmk_dh hfind rs' recvCk msgType hdh) (dhRatchetStep_seed_len_lt hseed_lt hdh)
          (by dsimp only [res, evalTryDecryptWithState, evalStage34, c]; rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdh, hcommit]; rfl)
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega)
          (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
        dsimp only [SmUnpacked]; iFrame

/-! ## 3. Headline `AbiCallOk` Theorems -/

public section

/-- Narrow-context `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`),
requiring only the 6-atom `TryDecryptLoadedCtx` so byte-identical monomorphizations (`RatchetTryDecrypt`)
can transfer directly via a remapped `LinkPlacement`. -/
theorem try_decrypt_with_state_of_narrow_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  let E : TdEnv (ctx := ctx) m F K pops abortPre := ⟨hpl, hndef_mc, hctx, hrt, hm, pext, hfmt_ok, hspqr_panic, hmlkem⟩
  exact td_lift_mod16 m pops
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (td_ctx_code hctx)
    (Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers tryDecryptWithStateAtom.id)))
    (by dsimp only [tryDecryptWithStateSpec, tryDecryptStackNeed, tdMcs, cliHandshakeTryDecryptHints]; omega)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (td_v2_ok E sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit)

/-- Headline `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`). -/
theorem try_decrypt_with_state_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl hndef_mc (hrm_ctx_try_decrypt_loaded hctx htry) hrt hm
    pext hfmt_ok hspqr_panic sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem

/-- Convenience wrapper instantiating `try_decrypt_with_state_hrm_ok` from `CliExtStoresSpqr`. -/
theorem try_decrypt_with_state_of_sdeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_hrm_ok m F K pops abortPre hpl hndef_mc hctx htry sdeps.runtimeCtx hm pext sdeps.protocol_addr_fmt_ok sdeps.spqr_recv_panic
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
    senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem

end

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
