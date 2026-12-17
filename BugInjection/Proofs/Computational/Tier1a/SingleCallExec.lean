/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecMain4
public import LibsignalBinary.Proofs.Cli.MainExec
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.SpqrSend
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.RatchetEncrypt
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0A
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0B
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemRow0

/-!
# Zero-Excuse Single-Call Mutant ELF Execution Driver (`SingleCallExec`)

Image-free whole-process `.gib2` execution drivers for Tier 1a computational
disproofs:
1. Zero-Keccak `Mlkem768FromSeedTerminates sendCoins0` and
   `SpqrSendSampleNttTerminates` on `aliceSt0`.
2. `MutantCliStartupPlacement` adapter and vacuous HRM/SPQR contracts.
3. General zero-excuse single-call `.gib2` driver
   `cli_mutant_single_call_runsTo_gib2` over `MutantStartup`.
4. Unified `aliceSt0` `send` `.gib2` core (`aliceSt0_send_gib2_core`) and
   turnkey `smBuild` driver `cli_mutant_send_smBuild_aliceSt0_runsTo`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SingleCallExec

open Arm64 AtomSep CryptoGames CryptoGames.HMAC CryptoGames.HKDF
  CryptoGames.MLKEM CryptoGames.SHA3 CryptoGames.LibsignalSession
  CryptoVerification.E2E CryptoVerification.LibsignalTripleRatchetRepr
  CryptoVerification.SignalSession LibsignalBinary.Proofs.LinkBase
  LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
  LibsignalBinary.Proofs.Protocol.DefsLayout
  LibsignalBinary.Proofs.Cli.Coins LibsignalBinary.Proofs.Cli.Stores1
  LibsignalBinary.Proofs.Cli.ExtDepsTypes LibsignalBinary.Proofs.Cli.ExtDepsProtocol
  LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr LibsignalBinary.Proofs.Cli.HrmSpecs
  LibsignalBinary.Proofs.Cli.RatchetDefs LibsignalBinary.Proofs.Cli.MainRunDefs
  LibsignalBinary.Proofs.Cli.MainExecDefs LibsignalBinary.Proofs.Cli.MainExecStartup1
  LibsignalBinary.Proofs.Cli.MainExecStartup2 LibsignalBinary.Proofs.Cli.MainDeps
  LibsignalBinary.Proofs.Cli.AddressParamDefs LibsignalBinary.Proofs.Cli.MainBridge3
  LibsignalBinary.Proofs.Cli.MainBridge5 LibsignalBinary.Proofs.Cli.MainBridge8
  LibsignalBinary.Proofs.Cli.LinkBudgets LibsignalBinary.Proofs.Cli.LinkExtProtocol
  LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
  LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
  BugInjection.Proofs.Computational.Tier1b.MutantStartup
  BugInjection.Proofs.Computational.Tier1a.Witnesses
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0A
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0B
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemRow0
open Arm64.Process (ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator MlKem States sendPanicsB spqrAuthApi spqrDeps spqrHkdfWith
  spqrPolyApi spqrV1 spqrV1Init toSpqrModel)
open CryptoVerification.SpqrV1Sync.TopSync (decodeState_topBytes topBytes vnOf)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  mlkem768Incremental_encaps1Total)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCryptoCtx ProtocolRatchetPqxdhCtx maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv spqrOnceStorageInv_of_init)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.Io (read_file_missing_sym_ok read_file_existing_sym_ok)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.Parse (path_stores_ok)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.Stores (cliStoresContracts_of_intra)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliMainCoreLoadedCtx handshakeDecryptPrekeySym
  handshakeInitiateSym ratchetDecryptSignalSym ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded optKyberLen)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyOtrProto initializeBobSessionSpec spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (evalLoadSession evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  SignalMessageBuilder otrEncryptPureWith signalMessageNewCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSend (cliSpqrSendContracts_mk)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (ctext_length_eq_outLen)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (decodeState_spqrDeps_eq)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom ratchet_encrypt_ok)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyPhys handshakeDecPrekeySlots)
open LibsignalBinary.Proofs.Cli.MainRun (cli_run_with_ok)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_spqr_initial_state_of_nonProtocol)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoVerification.LibsignalProtoCodec (encodeVarint protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  PqRatchetStatePB pqRatchetStateToPb sendPanicsPureB spqrDecodeState)
open CryptoVerification.SpqrV1Sync.TopSync (topPb)
open CryptoVerification.E2E.V1 (spqrV1Send_msg_len_le)
open BugInjection.Proofs.Computational.Tier1a.RefinementBridge (dummyUnreached)

/-! ## 1. Zero-Keccak `Mlkem768FromSeedTerminates` & `aliceOtr0` Facts -/

private theorem mlkem768FromSeedTerminates_sendCoins0 :
    Mlkem768FromSeedTerminates sendCoins0 := by
  have hrho : (sha3_512List (sendCoins0.toList.take 32 ++ [3#8])).take 32 =
      compMlkemRho0Lit := by
    have hrow := mlkem_row0_ok
    unfold checkMlkemRowGivenMat mlkem768KeyPairGivenMat at hrow
    simp only [forceListBV8_eq, forceMatrix_eq, forcePolyVec_eq, id_eq,
      Bool.and_eq_true] at hrow
    rw [← sha3_512Fast_eq]; exact beq_iff_eq.mp hrow.1.1.1.1.1.1.2
  change Shake128MatrixTerminates
    ((sha3_512List (sendCoins0.toList.take 32 ++ [3#8])).take 32) 3
  rw [hrho]
  rcases (Bool.and_eq_true _ _).mp mlkem_mat0_01_ok with ⟨hm0, hm1⟩
  have hrow_term : ∀ r (rowExp : Array Poly),
      checkMatrixRowFast 3 r compMlkemRho0Lit true rowExp = true →
      (List.range 3).all (fun i => (rowExp[i]?.bind (·.toList.head?)) != some 0) = true →
      ∀ i, i < 3 → Shake128SeedTerminates (compMlkemRho0Lit.take 32 ++
        [BitVec.ofNat 8 i, BitVec.ofNat 8 r]) := fun r rowExp hchk hnz i hi => by
    have hs := congrArg (·[i]?) (checkMatrixRowFast_sound hchk)
    simp only [Array.getElem?_ofFn, hi, ↓reduceDIte, ↓reduceIte] at hs
    have h0 := List.all_eq_true.mp hnz i (List.mem_range.mpr hi)
    by_contra hnt
    have hsn : sampleNtt (compMlkemRho0Lit.take 32 ++
        [BitVec.ofNat 8 i, BitVec.ofNat 8 r]) = zeroPoly := by
      unfold sampleNtt; simp [hnt]
    rw [hs, hsn] at h0; revert h0; decide
  intro i j hi hj
  rcases j with _ | _ | _ | j
  · exact hrow_term 0 _ hm0 (by decide) i hi
  · exact hrow_term 1 _ hm1 (by decide) i hi
  · exact hrow_term 2 _ mlkem_mat0_2_ok (by decide) i hi
  · omega

private theorem spqrSendSampleNttTerminates_init_a2b (k : BitVec 256) :
    SpqrSendSampleNttTerminates realCrypto.F
      (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k)
      (coinsTapePad sendCoins0.toList) := by
  let stA : States spqrPolyApi (spqrAuthApi realCrypto.F) :=
    .keysUnsampled { uc := { epoch := 1#64
                             auth := Authenticator.new realCrypto.F (keyToBytes32 k) 1#64 } }
  let vn := some (vnOf .a2b (keyToBytes32 k))
  have hbytes : spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k =
      topBytes realCrypto.F realPqxdhPrims.K stA vn none := rfl
  have hsize : (topBytes realCrypto.F realPqxdhPrims.K stA vn none).length < 2 ^ 64 := by
    have hle := topStateTight_length_le realCrypto.F realPqxdhPrims.K
      (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b k)
    rw [hbytes] at hle; omega
  have hdec := decodeState_topBytes realCrypto.F realPqxdhPrims.K stA vn none hsize
  intro stPb pb st0 hd hi hf
  rw [hbytes] at hd
  have hdt := (decodeState_spqrDeps_eq realCrypto.F realPqxdhPrims.K
    (topBytes realCrypto.F realPqxdhPrims.K stA vn none)) ▸ hdec
  change spqrDecodeState _ = _ at hd
  rw [hd] at hdt; dsimp only [Functor.map, Except.map] at hdt
  injection hdt with hpb_eq
  have hin := congrArg PqRatchetStatePB.inner hpb_eq
  simp only [pqRatchetStateToPb, hi, Option.map, topPb] at hin
  injection hin with hv1; subst hv1
  refine ⟨fun _ _ => ?_, fun s hs => ?_⟩
  · have hvec : (⟨(coinsDraw (coinsTapePad sendCoins0.toList) 64).1,
        coinsDraw_fst_length (coinsTapePad sendCoins0.toList) 64⟩ :
        List.Vector (BitVec 8) 64) = sendCoins0 := by
      apply Subtype.ext; dsimp only; unfold coinsDraw coinsTapePad
      have h64 : sendCoins0.toList.length = 64 := sendCoins0.toList_length
      have hm : min (sendCoins0.toList ++ List.replicate 64 0#8).length 64 = 64 := by
        simp [h64]
      dsimp only
      rw [hm, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), Nat.sub_self, List.replicate_zero,
        List.append_nil]; rfl
    rw [hvec]; exact mlkem768FromSeedTerminates_sendCoins0
  · subst hs
    simp only [stA, States.into_pb, States.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi] at hf
    cases hf

/-! ## 2. `MutantCliStartupPlacement` Adapter & Vacuous Callee Helpers -/

/-- Projects `MutantCliStartupPlacement` from `CliStartupPlacement`, keeping
`mutantMkMallocngGib2` definitionally equal to `cliMkMallocngGib2`. -/
theorem mutantStartupPlacement_of_startup {pl : LinkPlacement}
    {entryAddr : BitVec 64} (hpl : CliStartupPlacement pl entryAddr) :
    MutantCliStartupPlacement pl entryAddr :=
  ⟨hpl.full.startup, hpl.full.mallocng, hpl.cliAll, hpl.full.entry_eq,
   hpl.full.entry_ge_mmap_min, hpl.full.reg_frame_zero, hpl.full.cxa_fin_zero,
   hpl.full.dereg_frame_zero, hpl.full.init_arr0, hpl.full.init_arr1,
   hpl.full.init_arr2, hpl.full.fini_arr0, hpl.sym_errno, hpl.sym_getauxval,
   hpl.ven_getauxval_errno, hpl.sym_memset⟩

theorem vacuous_initiate_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e rn rd ln ld c1 c2 c3 b t,
      ¬ hops.initDom e rn rd ln ld c1 c2 c3 b t)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData)
    (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr
        idPtr bundlePtr nextPtr dqR dqL dqB dqFs dqTape dqSp entries rName rDev
        lName lDev chIdOwn chIdPeers chSess bundle tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans <| pure_elim fun h =>
      pure_intro (hfalse _ _ _ _ _ _ _ _ _ _
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem vacuous_decrypt_prekey_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 t,
      ¬ hops.decPrekeyDom e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 t)
    (sretPtr pmPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr : BitVec 64)
    (dqPm dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 c4 c5 c6 c7 : DirChanges)
    (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr pmPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqPm dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        c1 c2 c3 c4 c5 c6 c7 tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans <| pure_elim fun h =>
      pure_intro (hfalse _ _ _ _ _ _ _ _ _ _ _ _ _ _
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem vacuous_encrypt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e pt rn rd ln ld c1 c2 c3 t,
      ¬ hops.encDom e pt rn rd ln ld c1 c2 c3 t)
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr
        sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp entries ptext rName
        rDev lName lDev c1 c2 c3 tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans <| pure_elim fun h =>
      pure_intro (hfalse _ _ _ _ _ _ _ _ _ _
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem vacuous_decrypt_signal_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortEnv : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hfalse : ∀ e sm rn rd ln ld c1 c2 c3 t,
      ¬ hops.decSignalDom e sm rn rd ln ld c1 c2 c3 t)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (tape : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv sretPtr smPtr remotePtr
        localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape entries sm
        smAddrs rName rDev lName lDev c1 c2 c3 tape pa sa) :=
  abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans <| pure_elim fun h =>
      pure_intro (hfalse _ _ _ _ _ _ _ _ _ _
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-! ## 3. General Zero-Excuse Single-Call `.gib2` Mutant ELF Driver -/

section SingleCallSection

open LibsignalBinary.Proofs.Cli.MainExec (
  BoundedRunDom CliArgvCstrsOwn MAX_SEND_PLAINTEXT ValidCliArgv cliMainPost
  cliMainSpec cliMainSpec_frameX30 cli_exec_main_ok validEffInput validIsSend
  validWithinStdinCap
)

private def validArgvOfCmd : Cmd → ValidCliArgv
  | .init peer b => .init peer.text b
  | .send peer => .send peer.text
  | .recv peer => .recv peer.text
  | .keygen me _ => .send me.text

private theorem validArgvOfCmd_props (cmd : Cmd) (stdin : List (BitVec 8))
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n) :
    (validArgvOfCmd cmd).rawArgs = cmd.argv ∧
    (validArgvOfCmd cmd).addrBytes = cmdAddrBytes cmd ∧
    validEffInput (validArgvOfCmd cmd) stdin = cmdEffInput cmd stdin ∧
    validWithinStdinCap (validArgvOfCmd cmd) stdin = cmdWithinStdinCap cmd stdin ∧
    validIsSend (validArgvOfCmd cmd) = cmdIsSend cmd ∧
    (∀ pn pd, (validArgvOfCmd cmd).toCallVal pn pd = cmdToCallVal cmd pn pd) := by
  cases cmd with
  | init _ _ | send _ | recv _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | keygen me n => exact absurd rfl (hnot_kg me n)

private def cliExecTarget
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (entries0 : FsPath → Option FsEntry)
    (coins origStdin : List (BitVec 8)) :
    List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => ([], entries0, false)
  | some (pn, pd) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then
        ([], entries0, false)
      else match re entries0 (cmdToCallVal cmd pn pd) {}
          (cmdEffInput cmd origStdin) coins with
        | .panic => ([], entries0, true)
        | .err => ([], entries0, false)
        | .ok (st', out) => (out, commitStoresEntries entries0 st', false)
    else ([], entries0, false)

private theorem cliAbort_pre_align
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8))
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin))
    (abortEnv : SepProp) :
    let v := validArgvOfCmd cmd
    (if (cliExecTarget re cmd fs0.entries coins origStdin).2.2 then abortEnv
      else emp) ⊢
      (match parseCliAddress uuidTryParse v.addrBytes with
       | some (pn, pd) =>
         if coins.length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true ∧
             ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) ∧
             (re fs0.entries (v.toCallVal pn pd) {}
               (validEffInput v origStdin) coins).isPanic
           then ⌜Q .aborted⌝ ∗ abortEnv else emp
       | none => emp) := by
  dsimp only
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ :=
    validArgvOfCmd_props cmd origStdin hnot_kg
  rw [hv_addr, hv_win, hv_send, hv_eff]
  unfold cliExecTarget; unfold cliExecEval at hQ
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; rw [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · by_cases hover : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · have h2 : MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        simp only [hcap.1, hcap.2, hover.1, hover.2, h2, and_self,
          ↓reduceIte, Bool.false_eq_true, not_true_eq_false, false_and, true_and]
        exact Entails.rfl
      · have hn2 : ¬ (cmdIsSend cmd = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) := hover
        simp only [hcap.1, hcap.2, hover, hn2, and_self, ↓reduceIte,
          not_false_eq_true, true_and] at hQ ⊢
        cases hre : re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins with
        | panic =>
          rw [hre] at hQ; simp only [HrmEval.isPanic, ↓reduceIte]
          exact pure_sepConj_intro_left hQ Entails.rfl
        | err | ok _ =>
          simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl
    · simp only [show ¬ (coins.length ≤ FILE_CAP ∧
          cmdWithinStdinCap cmd origStdin = true ∧
          ¬ (cmdIsSend cmd = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) ∧
          (re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins).isPanic = true) from
          fun ⟨h1, h2, _⟩ => hcap ⟨h1, h2⟩,
        hcap, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl

set_option hygiene false in
local macro "finish_exit" code:term "," out:term "," ent:term : tactic =>
  `(tactic| exact hdone $code $out $ent _ (by decide) hQ (by
    repeat (refine sepExists_elim fun _ => ?_)
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h.2.2 (by sep_cancel)))

private theorem cliMainPost_align {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8)) (pa sa : Nat)
    (rbOut : MachineRegs) {Q : Outcome → Prop}
    (hQ : Q (cliExecEval re cmd fs0 coins origStdin)) {abortEnv : SepProp}
    (herr_stream : abortEnv ⊢ stderrStream []) :
    let v := validArgvOfCmd cmd
    let t := cliExecTarget re cmd fs0.entries coins origStdin
    (cliMainPost m re rp rs v fs0.entries (some coins) origStdin [] pa sa rbOut ∗
      emp ∗ (if t.2.2 then emp else abortEnv)) ⊢
      ∃ₛ code : Nat,
        ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
          Q (.exited code t.1 (fsView { fs0 with entries := t.2.1 }))⌝ ∗
        stdoutStream t.1 ∗ stderrStream [] ∗ fsEntries .full t.2.1 := by
  dsimp only
  have hdone : ∀ (code : Nat) (out : List (BitVec 8))
      (ent : FsPath → Option FsEntry) (P : SepProp),
      code < 256 →
      Q (.exited code out (fsView { fs0 with entries := ent })) →
      (P ⊢ ⌜rbOut.x0 = BitVec.ofNat 64 code⌝ ∗
        stdoutStream out ∗ fsEntries .full ent) →
      (P ∗ emp ∗ abortEnv) ⊢
        ∃ₛ c : Nat,
          ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
            Q (.exited c out (fsView { fs0 with entries := ent }))⌝ ∗
          stdoutStream out ∗ stderrStream [] ∗ fsEntries .full ent := by
    intro code out ent P hc hq hP
    refine (sepConj_mono hP (sepConj_mono_right emp herr_stream)).trans ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hr0 =>
      Entails.trans ?_ (sepExists_intro _ code)
    exact (by sep_cancel : _ ⊢ stdoutStream out ∗ stderrStream [] ∗
      fsEntries .full ent).trans (pure_sepConj_intro_left ⟨hc, hr0, hq⟩ Entails.rfl)
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ :=
    validArgvOfCmd_props cmd origStdin hnot_kg
  unfold cliMainPost cliExecTarget; unfold cliExecEval at hQ
  dsimp only [Option.getD, List.nil_append]; rw [hv_addr, hv_eff, hv_win, hv_send]
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    rw [haddr] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    finish_exit 2, [], fs0.entries
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; rw [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · simp only [hcap.1, hcap.2, and_self, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      by_cases hover : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · have h2 : MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        simp only [hover.1, hover.2, h2, and_self, ↓reduceIte, Bool.false_eq_true] at hQ ⊢
        finish_exit 1, [], fs0.entries
      · have hn2 : ¬ (cmdIsSend cmd = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) := hover
        simp only [hover, hn2, ↓reduceIte] at hQ ⊢
        cases hre : re fs0.entries (cmdToCallVal cmd pn pd) {}
            (cmdEffInput cmd origStdin) coins with
        | panic =>
          simp only [↓reduceIte]; exact (by sep_cancel : _ ⊢ ⌜False⌝).trans (false_elim _)
        | err =>
          rw [hre] at hQ; dsimp only at hQ; simp only [Bool.false_eq_true, ↓reduceIte]
          finish_exit 1, [], fs0.entries
        | ok val =>
          rcases val with ⟨st', out⟩
          rw [hre] at hQ; dsimp only at hQ; simp only [Bool.false_eq_true, ↓reduceIte]
          finish_exit 0, out, commitStoresEntries fs0.entries st'
    · simp only [hcap, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      finish_exit 2, [], fs0.entries

abbrev ElfCarveSpec (elf : ElfImage) (i : Inputs)
    (LoadedCtx WritableInit : SepProp) : Prop :=
  ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit)

/-- Unconditional (`0`-excuse) single-call `.gib2` execution theorem for any
mutant ELF and any non-`keygen` command `cmd` (parameterized by `runDom` and
`runEval`, inferred from `hpre`). -/
theorem cli_mutant_single_call_runsTo_gib2 {elf : ElfImage} {i : Inputs}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes coins : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (hargv : i.argv = cmd.argv)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d)
    (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcoins : (initFsState (cliProcessInputs i)).entries
      (normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file coins))
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    {runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop}
    {runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
    (hpa_ok : mainValidPhys (cliRunPhys pops hops) i.stdin.length ≤ 2 ^ 30)
    (hsa_ok : mainValidSlots (cliRunSlots pops hops) i.stdin.length ≤ 130800)
    (hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264)
    (hpre : cliExecPre runDom runEval cmd
      (initFsState (cliProcessInputs i)).entries coins i.stdin)
    (hcarve : ElfCarveSpec elf i LoadedCtx WritableInit)
    (hloaded_core : LoadedCtx ⊢
      LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hdeps : ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs i) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
      let fs0 := initFsState (cliProcessInputs i)
      let o := cliExecEval runEval cmd fs0 coins i.stdin
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp i phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      MainCalleeDeps onExit pl mainCtx m (BoundedRunDom runDom) runEval
        (cliRunPhys pops hops) (cliRunSlots pops hops) (cliRunStack m pops hops)
        (CliAbortRunEnv abortTidEnv)) :
    let o := cliExecEval runEval cmd
      (initFsState (cliProcessInputs i)) coins i.stdin
    CliRunsTo elf i o ∧ cliRun elf i = some o := by
  intro o
  let fs0 := initFsState (cliProcessInputs i)
  let t := cliExecTarget runEval cmd fs0.entries coins i.stdin
  have hQ0 : (· = o) (cliExecEval runEval cmd fs0 coins i.stdin) := rfl
  refine cli_mutant_runsTo_of_main_gib2 (o := o) (finalOut := t.1)
    (finalEntries := t.2.1) hpl htls hwf hentry hphdr hphent hphnum hbrk
    hascii hfit hdirs hfiles hcarve hloaded_core hloaded_cli hwritable
    fun s0 hload γ lseFlag featWord hnz => ?_
  let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let m := mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum γ
  let abortEnv := CliAbortEnv pl tp tdataBytes
  let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
  let v := validArgvOfCmd cmd
  let pairs := transparentArgvPairs (cliInputs0 i)
  refine ⟨cliMainSpec m runDom runEval (cliRunPhys pops hops)
      (cliRunSlots pops hops) (cliRunStack m pops hops) abortTidEnv
      (execveArgvPtr s0.sp) v pairs fs0.entries (some coins) i.stdin []
      (2 ^ 30) 130800,
    t.2.2, emp,
    cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    ?_,
    cli_exec_main_ok (hdeps s0 hload γ lseFlag featWord hnz)
      (execveArgvPtr s0.sp) v pairs fs0.entries (some coins) i.stdin []
      (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
    ?_, ?_⟩
  · dsimp only [cliMainSpec]; unfold mainStackNeed cliRunStack
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le
    have := m.freeStackNeed_le; omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd :
        (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    obtain ⟨hv_raw, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ :=
      validArgvOfCmd_props cmd i.stdin hnot_kg
    have hplen : pairs.length = v.rawArgs.length := by
      rw [hv_raw, ← hargv]; exact transparentArgvPairs_cliInputs0_length i
    have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
      rw [transparentArgvPairs_cliInputs0_snd i k hk]
      have hlist : i.argv = v.rawArgs := hargv.trans hv_raw.symm
      have hki : k < i.argv.length := by rw [hlist]; omega
      have hget := congrArg (fun (l : List String) => l[k]?) hlist
      rw [List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hk'] at hget
      injection hget with hget; exact congrArg bytesOfString hget
    have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
        coins.length ≤ FILE_CAP → validWithinStdinCap v i.stdin = true →
        ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < i.stdin.length) →
        runDom fs0.entries (v.toCallVal pn pd) {} (validEffInput v i.stdin) coins ∧
        (∀ st' out, runEval fs0.entries (v.toCallVal pn pd) {}
          (validEffInput v i.stdin) coins = .ok (st', out) →
          CommitStoresValid fs0.entries st') := by
      intro pn pd had hcf hwin hnover
      rw [hv_addr] at had; rw [hv_win] at hwin; rw [hv_send] at hnover
      rw [hv_call, hv_eff]; exact hpre pn pd had hcf hwin hnover
    rw [sepConj_emp]
    dsimp only [cliMainSpec, Option.getD, CliMainSpatialPre,
      AtomSep.VaGranularity.initSupply]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hplen, hpbs, by rwa [hv_raw, ← hargv],
        by rwa [hv_raw, ← hargv], htail_bnd, hcoins, hpa_ok, hsa_ok, hpre_v⟩ ?_
    refine (sepConj_mono
      (show _ ⊢ CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ CliHwStorageInv pl ∗
          fdCredit 1 ∗ fsEntries .full fs0.entries ∗ stdoutStream [] ∗
          m.Heap (2 ^ 30) 130800 by
        sep_rw [spqrOnceStorageInv_of_init pl]; dsimp only [CliHwStorageInv]; sep_cancel)
      (cliAbort_pre_align (Q := (· = o)) runEval cmd hnot_kg fs0 coins i.stdin
        hQ0 abortEnv)).trans ?_
    dsimp only [v, abortEnv, abortTidEnv, CliAbortTidEnv]
    repeat rw [sepConj_assoc]
    exact Entails.rfl
  · intro _ rb_out _ _ _
    exact cliMainPost_align (Q := (· = o)) m runEval
      (cliRunPhys pops hops) (cliRunSlots pops hops) cmd hnot_kg fs0 coins
      i.stdin (2 ^ 30) 130800 rb_out hQ0 (by unfold CliAbortEnv; sep_cancel)

end SingleCallSection

/-! ## 4. Shared `aliceSt0` `send` Core & Turnkey `smBuild` Driver -/

attribute [local irreducible]
  Witnesses.aliceInit0Pair Witnesses.cleanAliceSend0Pair

/-- `CliHrmModelOps` with only `encDom`/`encEval` active (all other arms
vacuously `False`), preserving identical numeric `.gib2` budgets to
`defaultHrmModelOps`. -/
noncomputable def sendOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
  encDom := ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops
  encEval := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops
  decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
  decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  initPhys := handshakeInitPhys pops sops
  initSlots := handshakeInitSlots pops sops
  hrmPhys := fun n => Nat.max (handshakeDecPrekeyPhys pops sops n)
    (ratchetPhys pops sops n)
  hrmSlots := fun n => Nat.max (handshakeDecPrekeySlots pops sops n)
    (ratchetSlots pops sops n)
  hrmStack := hrmStack

noncomputable def sendMutProtocolOps : CliProtocolModelOps :=
  cliProtocolOpsWith False False (fun _ _ => False) (allowConsumeMk := False)
    (bobPre := fun _ _ _ _ _ _ _ => False)
    (signalMsgTryFromDom := fun _ => False)
    (allowPksmTryFrom := False) (allowSetUnack := False)

noncomputable def sendMutStoresSpqrOps
    (smBuild : ShaCompress → SignalMessageBuilder) : CliStoresSpqrOps :=
  { cliStoresSpqrOps with
    otrEncryptEval := fun F K => otrEncryptPureWith F K (smBuild F) }

private theorem exec_otrFromSessionState_ok
    (s : SessionState (List (BitVec 8))) (sc : SenderChain) (rem : IdentityKey)
    (hsc : s.senderChain = some sc) (hver : s.version.toNat < 256)
    (hrem : s.remoteIdentity = some rem) :
    Mut.exec OutgoingTripleRatchet.fromSessionState s =
      (.ok ⟨sc.ratchetKey, sc.chainKey, s.previousCounter, s.pqRatchetState,
            BitVec.ofNat 8 s.version.toNat, s.localIdentity, rem⟩,
       { s with pqRatchetState := [] }) := by
  rcases s with ⟨sv, lid, rid, rk, pc, _ | sc', rcs, ppk, pqs⟩
  · cases hsc
  · simp only at hsc hrem hver
    injection hsc with h1; subst h1; subst hrem
    have hge : ¬ 256 ≤ (if sv = 0 then 2 else sv).toNat := by
      dsimp only [SessionState.version] at hver; omega
    unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
    dsimp only [Mut.exec, StateT.run, ExceptT.run, bind, ExceptT.bind,
      ExceptT.bindCont, StateT.bind, ExceptT.pure, StateT.pure,
      get, getThe, MonadStateOf.get, StateT.get,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, ExceptT.lift, ExceptT.mk, Functor.map, StateT.map,
      Id.run, Id.instMonad, Pure.pure, Bind.bind, SessionState.version]
    simp only [hge, ↓reduceIte]; rfl

theorem aliceInit0_core :
    ∃ (sc : SenderChain) (otr : OutgoingTripleRatchet (List (BitVec 8)))
      (k : BitVec 256),
      aliceInit0Pair.2.session.pqRatchetState =
        spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k ∧
      aliceInit0Pair.2.session.senderChain = some sc ∧
      aliceInit0Pair.2.session.remoteIdentity = some ⟨⟨bobBundle.idPub⟩⟩ ∧
      aliceInit0Pair.2.session.pendingPreKey = true ∧
      aliceInit0Pair.2.session.version.toNat < 256 ∧
      Mut.exec OutgoingTripleRatchet.fromSessionState aliceInit0Pair.2.session =
        (.ok otr, { aliceInit0Pair.2.session with pqRatchetState := [] }) ∧
      otr.pqrState = aliceInit0Pair.2.session.pqRatchetState ∧
      otr.senderChainKey.index = 0#32 ∧
      otr.remoteIdentityKey = ⟨⟨bobBundle.idPub⟩⟩ ∧
      otr.sessionVersion =
        BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
      otr.localIdentityKey = aliceInit0Pair.2.session.localIdentity := by
  have hinit := aliceInit0_eq; unfold initiateState at hinit
  cases hik : SignalPqxdh.Model.initiateKeys
      (modelPrims dummyUnreached realPEParams)
      (initiateInput realPEParams aliceMe bobBundle initCoins0) with
  | none => simp [hik] at hinit
  | some dkh =>
    rcases dkh with ⟨dk, hdr⟩; simp only [hik] at hinit
    cases his : initializeInitiatorSession realPEParams.C
        (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C aliceMe.idPriv).publicKey⟩ ⟨⟨bobBundle.idPub⟩⟩
        ⟨bobBundle.spkPub⟩ (bytesToKey32 (ofU8 dk.rootKey))
        (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
        (bytesToKey32 ((initCoins0.toList.drop 160).take 32)) with
    | error _ => simp [his] at hinit
    | ok st =>
      simp only [his, Option.some.injEq] at hinit; rw [← hinit]
      unfold initializeInitiatorSession at his
      simp only [bind, Except.bind, Pure.pure, Except.pure] at his
      cases hcc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey))
          ⟨bobBundle.spkPub⟩
          (KeyPair.generate realPEParams.C
            (bytesToKey32 ((initCoins0.toList.drop 160).take 32))).privateKey with
      | error _ => simp [hcc] at his
      | ok rkck =>
        rcases rkck with ⟨rk1, ck1⟩
        simp only [hcc, Except.ok.injEq] at his; rw [← his]
        have hver : (currentVersion.zeroExtend 32).toNat < 256 := by decide
        have hck0 : ck1.index = 0#32 := by
          unfold rootCreateChain at hcc; split at hcc
          · cases hcc
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hcc; rw [← hcc.2]; rfl
        exact ⟨⟨_, ck1⟩, _, bytesToKey32 (ofU8 dk.pqrKey), rfl, rfl, rfl, rfl, hver,
          exec_otrFromSessionState_ok _ ⟨_, ck1⟩ ⟨⟨bobBundle.idPub⟩⟩ rfl hver rfl,
          rfl, hck0, rfl, rfl, rfl⟩

/-- Concrete `OutgoingTripleRatchet` extracted from `aliceSt0`. -/
noncomputable def aliceOtr0 : OutgoingTripleRatchet (List (BitVec 8)) :=
  Classical.choose (Classical.choose_spec aliceInit0_core)

theorem aliceOtr0_spec :
    Mut.exec OutgoingTripleRatchet.fromSessionState aliceInit0Pair.2.session =
      (.ok aliceOtr0, { aliceInit0Pair.2.session with pqRatchetState := [] }) ∧
    aliceOtr0.pqrState = aliceInit0Pair.2.session.pqRatchetState ∧
    aliceOtr0.senderChainKey.index = 0#32 ∧
    aliceOtr0.remoteIdentityKey = ⟨⟨bobBundle.idPub⟩⟩ ∧
    aliceOtr0.sessionVersion =
      BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
    aliceOtr0.localIdentityKey = aliceInit0Pair.2.session.localIdentity := by
  have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec aliceInit0_core))
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Serialized `(A, B)` protocol addresses (`36` bytes) for `aliceSt0` `send`. -/
def aliceSendAddrs0 : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse
    (bytesOfString (partyAddress .A).name)
    ((BitVec.ofNat 8 (partyAddress .A).device).zeroExtend 32)
    (bytesOfString (partyAddress .B).name)
    ((BitVec.ofNat 8 (partyAddress .B).device).zeroExtend 32)

private theorem aliceSendAddrs0_len_le :
    ∀ a, aliceSendAddrs0 = some a → a.length ≤ 64 := by
  intro a ha; unfold aliceSendAddrs0 serializeProtocolAddresses at ha
  rcases h1 : serviceIdParse uuidTryParse (bytesOfString (partyAddress .A).name) with _ | s <;>
    rcases h2 : serviceIdParse uuidTryParse (bytesOfString (partyAddress .B).name) with _ | r <;>
    simp [h1, h2, Option.bind] at ha
  subst ha; simp [addrBytes]

/-- Shared `aliceOtr0` SPQR-send tightness, non-panic, and output bounds. -/
theorem aliceOtr0_spqr_send_facts :
    TopStateTight realCrypto.F realPqxdhPrims.K aliceOtr0.pqrState ∧
    sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      aliceOtr0.pqrState (coinsTapePad sendCoins0.toList) = false ∧
    ∃ (newPqr : List (BitVec 8)) (pqKey : Salt) (pqMsg : List (BitVec 8)),
      (spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
        (coinsTapePad sendCoins0.toList) = some (newPqr, pqKey, pqMsg) ∧
      newPqr.length ≤ 286196 ∧ pqMsg.length ≤ 100 := by
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) aliceSt0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr aliceSt0_inSpecDomain
  obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom.1 aliceInit0Pair.1 aliceInit0Pair.2
    (show aliceSt0.session = some (aliceInit0Pair.1, aliceInit0Pair.2) from rfl)
  have htop : TopStateTight realCrypto.F realPqxdhPrims.K aliceOtr0.pqrState := by
    rw [aliceOtr0_spec.2.1, ← hsess]; exact reachPqFor_topStateTight hR
  have h64 : 64 ≤ sendCoins0.toList.length := by decide
  have hpan0 : (pqxdhSpqrSession realPEParams).sendPanics aliceOtr0.pqrState
      sendCoins0.toList = false := by
    have hok := Witnesses.clean_aliceSt0_send_eq
    unfold pqSendModel SessionState.messageEncrypt at hok; dsimp only [aliceSt0] at hok
    rw [show realPEParams.C = realCrypto from rfl, aliceOtr0_spec.1] at hok
    dsimp only at hok
    cases hp : (pqxdhSpqrSession realPEParams).sendPanics aliceOtr0.pqrState
        sendCoins0.toList with
    | false => rfl
    | true =>
      have hpan_ex : ∀ addrs, Mut.exec (OutgoingTripleRatchet.encrypt realCrypto
          protoSignalCodec (pqxdhSpqrSession realPEParams) helloBobBytes addrs
          sendCoins0.toList) aliceOtr0 = (.error .panic, aliceOtr0) := fun addrs => by
        unfold OutgoingTripleRatchet.encrypt
        dsimp only [Mut.exec, StateT.run, ExceptT.run, bind, ExceptT.bind,
          ExceptT.bindCont, StateT.bind, ExceptT.pure, StateT.pure, get, getThe,
          MonadStateOf.get, StateT.get, liftM, monadLift, MonadLiftT.monadLift,
          MonadLift.monadLift, StateT.lift, ExceptT.lift, throw, throwThe,
          MonadExceptOf.throw, ExceptT.mk, Functor.map, StateT.map, Id.run,
          Id.instMonad, Pure.pure, Bind.bind]
        simp only [hp, ↓reduceIte]; rfl
      rw [hpan_ex] at hok; simp at hok
  have hnot_pan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) aliceOtr0.pqrState
      (coinsTapePad sendCoins0.toList) = false := by
    rw [sendPanicsB_eq_sendPanicsPureB]
    unfold sendPanicsPureB; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; exact hpan0
  have hsome : ((spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
      (coinsTapePad sendCoins0.toList)).isSome = true := by
    have hsm := reachPqFor_spqr_send_some_or_panic hR h64
      (by rw [hsess, ← aliceOtr0_spec.2.1]; exact hpan0)
    change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢
    unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢
    rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, aliceOtr0_spec.2.1, ← hsess]
  obtain ⟨⟨newPqr, pqKey, pqMsg⟩, hsp⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨htop, hnot_pan, newPqr, pqKey, pqMsg, hsp,
    topStateTight_length_le _ _ (topStateTight_send _ _ htop hsp),
    Nat.le_trans (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp)
      (by decide)⟩

/-- Shared pure evaluation and output-length bounds on `aliceOtr0` `send`,
definitionally matching both `otrEncryptPureWith` (`α = SignalMessage`,
`getSm = id`) and `otrEncryptPureOf` (`α = SignalMessage × Option _`,
`getSm = Prod.fst`). -/
theorem aliceOtr0_send_eval_bounds {α : Type}
    (ckMk : ChainKey → MessageKeyGenerator) (ckNx : ChainKey → ChainKey)
    (smFn : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → α)
    (getSm : α → SignalMessage)
    (hsm_len_le : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      (getSm (smFn ver mk addrs srk ctr pctr ct sIk rIk pq)).serialized.length ≤
        ct.length + 496) :
    let eval := fun (addrs : Option (List (BitVec 8))) =>
      match (spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
          (coinsTapePad sendCoins0.toList) with
      | none => Except.error SignalProtocolError.invalidState
      | some (newPqr, pqKey, pqMsg) =>
        let mks := (ckMk aliceOtr0.senderChainKey).generateKeys realCrypto.F pqKey
        let ct := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv helloBobBytes
        Except.ok (smFn aliceOtr0.sessionVersion mks.macKey addrs
          aliceOtr0.senderRatchetKey.publicKey aliceOtr0.senderChainKey.index
          aliceOtr0.previousCounter ct aliceOtr0.localIdentityKey
          aliceOtr0.remoteIdentityKey pqMsg,
          { aliceOtr0 with senderChainKey := ckNx aliceOtr0.senderChainKey,
                           pqrState := newPqr })
    ∃ (res : α) (otrMut : OutgoingTripleRatchet (List (BitVec 8))),
      eval aliceSendAddrs0 = .ok (res, otrMut) ∧
      (otrMut.sessionVersion =
          BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
        otrMut.localIdentityKey = aliceInit0Pair.2.session.localIdentity) ∧
      (∀ serAddrs r otr', eval serAddrs = .ok (r, otr') →
        otr'.pqrState.length ≤ 286196 ∧
        ((∀ a, serAddrs = some a → a.length ≤ 64) →
          (getSm r).serialized.length ≤ helloBobBytes.length + 512)) := by
  intro eval
  obtain ⟨_, _, newPqr, pqKey, pqMsg, hsp, hnew_pqr_le, hpq_le⟩ :=
    aliceOtr0_spqr_send_facts
  have hstep : ∀ serAddrs,
      ∃ r otr', eval serAddrs = .ok (r, otr') ∧ otr'.pqrState = newPqr ∧
        otr'.sessionVersion = aliceOtr0.sessionVersion ∧
        otr'.localIdentityKey = aliceOtr0.localIdentityKey ∧
        ((∀ a, serAddrs = some a → a.length ≤ 64) →
          (getSm r).serialized.length ≤ helloBobBytes.length + 512) := by
    intro serAddrs; dsimp only [eval]; rw [hsp]; dsimp only
    refine ⟨_, _, rfl, rfl, rfl, rfl, fun haddr_le => ?_⟩
    let mks := (ckMk aliceOtr0.senderChainKey).generateKeys realCrypto.F pqKey
    let ct := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv helloBobBytes
    have hct_le : ct.length ≤ helloBobBytes.length + 16 := by
      rw [ctext_length_eq_outLen]; omega
    exact Nat.le_trans
      (hsm_len_le _ mks.macKey serAddrs _ _ _ ct _ _ pqMsg hpq_le haddr_le)
      (Nat.add_le_add_right hct_le 496)
  obtain ⟨res, otrMut, hev, _, hv, hik, _⟩ := hstep aliceSendAddrs0
  refine ⟨res, otrMut, hev,
    ⟨hv.trans aliceOtr0_spec.2.2.2.2.1, hik.trans aliceOtr0_spec.2.2.2.2.2⟩,
    fun serAddrs r otr' heq => ?_⟩
  obtain ⟨r0, otr0, he0, hpqr0, _, _, hsm0⟩ := hstep serAddrs
  rw [he0] at heq; injection heq with hp
  rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  exact ⟨hpqr0 ▸ hnew_pqr_le, hsm0⟩

private theorem pksm_len_le_of_sm_le (ver : BitVec 8) (regId spkId : BitVec 32)
    (opkId : Option (BitVec 32)) (kyber : Option KyberPayload)
    (baseKey : PublicKey) (localIk : IdentityKey) (sm : SignalMessage) (ptLen : Nat)
    (hpt : ptLen < 2 ^ 60) (hsm : sm.serialized.length ≤ ptLen + 512)
    (hkyb : ∀ k, kyber = some k → k.ciphertext.length = 1569) :
    cmSerializedLen (.preKey
      (PreKeySignalMessage.new ver regId opkId spkId kyber baseKey localIk sm)
      sm.addresses) ≤ ptLen + 65536 := by
  open CryptoGames.LibsignalSessionApi in
  unfold cmSerializedLen PreKeySignalMessage.new ProtoPreKeySignalMessage.encode
    IdentityKey.serialize
  dsimp only; simp only [List.length_cons, List.length_append]
  have hv (n : Nat) (hn : n < 2 ^ 64) : (Prost.varint n).length ≤ 10 := by
    rw [prostVarint_eq_encodeVarint hn]
    have := varintAux_len_le 10 (BitVec.ofNat 64 n); unfold encodeVarint; omega
  have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (Prost.uint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [Prost.uint32Field]
    | some v =>
      unfold Prost.uint32Field
      have := hv v.toNat (by have := v.isLt; omega)
      rw [List.length_append, prostKey_len_one (by omega)]; omega
  have hbf (t : Nat) (ht : 8 * t + 2 < 128) (bs : List (BitVec 8))
      (hlen : bs.length < 2 ^ 64) :
      (Prost.bytesField t (some bs)).length ≤ bs.length + 11 := by
    unfold Prost.bytesField
    have := hv bs.length hlen
    rw [List.length_append, List.length_append, prostKey_len_one ht]; omega
  have hpk33 (pk : PublicKey) : pk.serialize.length = 33 := by simp [PublicKey.serialize]
  have hf78 : (Prost.uint32Field 7 (kyber.map (·.preKeyId))).length +
      (Prost.bytesField 8 (kyber.map (·.ciphertext))).length ≤ 1600 := by
    cases hxk : kyber with
    | none => simp [Prost.uint32Field, Prost.bytesField]
    | some ky =>
      dsimp only [Option.map]
      have := hu 7 (by omega) (some ky.preKeyId); have hct := hkyb ky hxk
      have := hbf 8 (by omega) ky.ciphertext (by omega); omega
  have := hu 1 (by omega) opkId
  have := hbf 2 (by omega) baseKey.serialize (by rw [hpk33]; decide)
  have := hbf 3 (by omega) localIk.publicKey.serialize (by rw [hpk33]; decide)
  have := hbf 4 (by omega) sm.serialized (by omega)
  have := hu 5 (by omega) (some regId); have := hu 6 (by omega) (some spkId)
  rw [hpk33] at *; omega

private theorem commitStoresValid_replace_session
    {entries : FsPath → Option FsEntry} {peers : DirChanges}
    {k v0 v1 : List (BitVec 8)}
    (h : CommitStoresValid entries
      { identityOwn := [], signed := [], kyberOneTime := [],
        kyberLastResort := [], oneTime := [], pubDir := [],
        identityPeers := peers, sessions := [(k, v0)] })
    (hlen : v1.length ≤ FS_SAFE_MAX_FILESIZE) :
    CommitStoresValid entries
      { identityOwn := [], signed := [], kyberOneTime := [],
        kyberLastResort := [], oneTime := [], pubDir := [],
        identityPeers := peers, sessions := [(k, v1)] } := by
  rcases h with ⟨htot, h0, h1, h2, h3, h4, h5, ⟨⟨c1, c2, c3, c4, c5, _, c7, c8, c9⟩, _⟩, _⟩
  exact ⟨htot, h0, h1, h2, h3, h4, h5, ⟨⟨c1, c2, c3, c4, c5, hlen, c7, c8, c9⟩, trivial⟩, trivial⟩

private theorem aliceSt0_send_inputs_raw :
    pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0 =
      pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) aliceSt0
        (.send (partyAddress .B)) [] sendCoins0.toList helloBobBytes := by
  rw [(pqSendInputsFor_partyAddress realPEParams aliceSt0 helloBobBytes sendCoins0).symm]; rfl

/-- Bundled mutant OTR pure model & output bounds for `aliceSt0_send_gib2_core`. -/
structure AliceSendModel where
  otrPqrValid : List (BitVec 8) → Prop
  spqrSendTerminates : List (BitVec 8) → List (BitVec 8) → Prop
  otrEncryptEval : ShaCompress → MlKem → OutgoingTripleRatchet (List (BitVec 8)) →
    List (BitVec 8) → Option (List (BitVec 8)) → List (BitVec 8) →
    Except SignalProtocolError (SignalMessage × OutgoingTripleRatchet (List (BitVec 8)))
  otrSendPre : OutgoingTripleRatchet (List (BitVec 8)) → List (BitVec 8) →
    Option (List (BitVec 8)) → List (BitVec 8) → Prop
  smMut : SignalMessage
  otrMut : OutgoingTripleRatchet (List (BitVec 8))
  hpqr : TopStateTight realCrypto.F realPqxdhPrims.K aliceOtr0.pqrState →
    otrPqrValid aliceOtr0.pqrState
  hterm : SpqrSendSampleNttTerminates realCrypto.F aliceOtr0.pqrState
      (coinsTapePad sendCoins0.toList) →
    spqrSendTerminates aliceOtr0.pqrState (coinsTapePad sendCoins0.toList)
  heval_otr : otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
    helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
    .ok (smMut, otrMut)
  hotr_meta : otrMut.sessionVersion =
      BitVec.ofNat 8 aliceInit0Pair.2.session.version.toNat ∧
    otrMut.localIdentityKey = aliceInit0Pair.2.session.localIdentity
  hotr_pre : otrSendPre aliceOtr0 helloBobBytes aliceSendAddrs0
    (coinsTapePad sendCoins0.toList)
  hotr_all : ∀ serAddrs sm otr',
    otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0 helloBobBytes
      serAddrs (coinsTapePad sendCoins0.toList) = .ok (sm, otr') →
    otr'.pqrState.length ≤ 286196 ∧
    ((∀ a, serAddrs = some a → a.length ≤ 64) →
      sm.serialized.length ≤ helloBobBytes.length + 512)

noncomputable def AliceSendModel.sops (mdl : AliceSendModel) : CliStoresSpqrOps :=
  { cliStoresSpqrOps with
    otrPqrValid := mdl.otrPqrValid, spqrSendTerminates := mdl.spqrSendTerminates,
    otrEncryptEval := mdl.otrEncryptEval, otrSendPre := mdl.otrSendPre }

noncomputable abbrev aliceSendInp : Inputs :=
  pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0

noncomputable abbrev aliceSendFs0 : FsState := initFsState (cliProcessInputs aliceSendInp)

noncomputable abbrev aliceSendSd0 : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf aliceInit0Pair.1 aliceInit0Pair.2)

noncomputable abbrev aliceSendOut (sm : SignalMessage) (serBs : List (BitVec 8)) :
    Outcome :=
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  .exited 0
    (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session sm)
    (fsView { aliceSendFs0 with
      entries := commitStoresEntries aliceSendFs0.entries
        { identityPeers :=
            [(rName, (⟨⟨bobBundle.idPub⟩⟩ : IdentityKey).publicKey.serialize)]
          sessions := [(addressTextBytes rName rDev, serBs)] } })

noncomputable abbrev aliceSendPops (allowSetSessionState : Prop) : CliProtocolModelOps :=
  cliProtocolOpsWith False False (fun _ _ => False)
    (allowSetSessionState := allowSetSessionState) (allowAllocFormat := True)
    (allowConsumeMk := False) (bobPre := fun _ _ _ _ _ _ _ => False)
    (signalMsgTryFromDom := fun _ => False) (allowPksmTryFrom := False)
    (allowSetUnack := False)

abbrev OtrPanicsCond (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (tape : List (BitVec 8)) : Prop :=
  sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      otr.pqrState (coinsTapePad tape) = true ∨
    (((spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
        (coinsTapePad tape)).isSome = true ∧
      otr.senderChainKey.index = BitVec.allOnes 32)

abbrev OtrPanicGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx abortPre : SepProp) (m : MallocngIface onExit pl) (rb : MachineRegs)
    (sr sfp ptp np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (tape : List (BitVec 8)) (pa sa cap : Nat) : Prop :=
  Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
      OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
      ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
      CliHwStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝)

private theorem aliceSt0_send_pre_and_eval_of_otrEval
    (mdl : AliceSendModel) (hrmStk : Nat) :
    let hops := sendOnlyHrmOps sendMutProtocolOps mdl.sops hrmStk
    ∃ serBs : List (BitVec 8),
      sessEnc [] (some (applyOtrProto mdl.otrMut aliceSendSd0)) = some serBs ∧
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.send (partyAddress .B))
        aliceSendFs0.entries sendCoins0.toList helloBobBytes ∧
      cliExecEval (cliRunEval hops) (.send (partyAddress .B)) aliceSendFs0
        sendCoins0.toList helloBobBytes = aliceSendOut mdl.smMut serBs := by
  intro hops
  let fs0 := aliceSendFs0
  let F := realCrypto.F; let K := realPqxdhPrims.K
  let x0 := aliceInit0Pair.1; let g0 := aliceInit0Pair.2
  let aA := partyAddress .A; let aB := partyAddress .B
  let rName := bytesOfString aB.name; let rDev := BitVec.ofNat 8 aB.device
  let coins := sendCoins0.toList; let pt := helloBobBytes
  let bobIk : IdentityKey := ⟨⟨bobBundle.idPub⟩⟩
  let pops := sendMutProtocolOps; let sops := mdl.sops
  let cmd := Cmd.send aB; let sd' := applyOtrProto mdl.otrMut aliceSendSd0
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB aliceSt0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr aliceSt0_inSpecDomain
  have hlaws := cliProtocolFullLawsFor_holds
  have hcore := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec aliceInit0_core))
  have hinp_raw := aliceSt0_send_inputs_raw
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB)
    (st := aliceSt0) (cmd := cmd) (coins := coins) (stdin := pt)
    hpair nil_dirs_bundle bundleFlat_nil
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := coins)
    (stdin := pt) nil_dirs_bundle bundleFlat_nil
  have hres_own := hstores.1; have hpeer := hstores.2.2.2.1
  have hload : evalLoadSession sops.sessDec fs0.entries [] rName rDev =
      some (some ([], some aliceSendSd0)) := by
    dsimp only [sops, AliceSendModel.sops, fs0, aliceSendFs0, aliceSendInp, rName, rDev,
      aliceSendSd0]; rw [hinp_raw]
    exact evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (coins := coins)
      (stdin := pt) nil_dirs_bundle bundleFlat_nil
  obtain ⟨⟨g0', hR, _, hsess⟩, _, _⟩ := hdom.1 x0 g0
    (show aliceSt0.session = some (x0, g0) from rfl)
  rcases reachPqFor_session_clone_bounds hR hsess with
    ⟨_, _, _, hb_pqr, _, _, hb_ck, _, _, hb_ts, _, _, _, hb_kyb⟩
  have hparts := sessionDataParts_reachPqFor hR hsess
  have hotr_ext : pops.otrExtract aliceSendSd0 = .ok aliceOtr0 := by
    unfold pops sendMutProtocolOps cliProtocolOpsWith; dsimp only
    rw [hlaws.otrExtract_ofSession x0 g0 (hsess ▸ reachPqFor_senderChainClamped hR),
      aliceOtr0_spec.1]
  obtain ⟨htop_tight, hsp_not_pan, _, _, _, hsp_eq, _, _⟩ := aliceOtr0_spqr_send_facts
  have hsp_some : ((spqrV1 F K).send aliceOtr0.pqrState
      (coinsTapePad coins)).isSome = true := by rw [hsp_eq]; rfl
  obtain ⟨hpqr_le, hsm_le_fn⟩ := mdl.hotr_all aliceSendAddrs0 mdl.smMut mdl.otrMut mdl.heval_otr
  have hsm_le := hsm_le_fn aliceSendAddrs0_len_le
  have hsp_term : sops.spqrSendTerminates aliceOtr0.pqrState (coinsTapePad coins) := by
    apply mdl.hterm; rw [aliceOtr0_spec.2.1, hcore.1]
    exact spqrSendSampleNttTerminates_init_a2b _
  have hunack : sendMutProtocolOps.unackEval aliceSendSd0 =
      some (some (x0.pending.preKeyId, x0.kyber.map (·.preKeyId),
        x0.pending.timestamp, 0#32, x0.pending.baseKey,
        x0.kyber.map (·.ciphertext), x0.pending.signedPreKeyId)) := by
    unfold sendMutProtocolOps cliProtocolOpsWith; dsimp only
    rw [hlaws.unackEval_ofSession hR hsess]; dsimp only [g0]
    simp only [hcore.2.2.2.1, ↓reduceIte]
  have hhb_len : helloBobBytes.length = 9 := by decide
  obtain ⟨serBs, hserBs, hserBs_le⟩ : ∃ serBs,
      sessEnc [] (some sd') = some serBs ∧ serBs.length ≤ FS_SAFE_MAX_FILESIZE := by
    have hsb := hlaws.sessSerBounded_of_bounded [] sd' (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hpqr_le))
    exact ⟨_, rfl, Nat.le_trans hsb.2.2.2.1 (by decide)⟩
  refine ⟨serBs, hserBs, ?_⟩
  have hsd0_rem : aliceSendSd0.remoteIdentityPublic = bobIk.serialize := by
    dsimp only [aliceSendSd0, ProtoSessionData.ofSession, pqSessionOf]
    rw [hcore.2.2.1]; rfl
  have hrem_ne : aliceSendSd0.remoteIdentityPublic.isEmpty = false := by
    rw [hsd0_rem]; rfl
  have hrem_dec : decodeIdentityKey aliceSendSd0.remoteIdentityPublic = .ok bobIk := by
    rw [hsd0_rem]; exact decodeIdentityKey_serialize bobIk
  have haddrs_eq : serializeProtocolAddresses uuidTryParse (bytesOfString aA.name)
      ((BitVec.ofNat 8 aA.device).zeroExtend 32) rName (rDev.zeroExtend 32) =
      aliceSendAddrs0 := rfl
  let pmMut := PreKeySignalMessage.new (BitVec.ofNat 8 g0.session.version.toNat)
    x0.localRegistrationId x0.pending.preKeyId x0.pending.signedPreKeyId
    (x0.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩)
    x0.pending.baseKey g0.session.localIdentity mdl.smMut
  let cmMut := CiphertextMessageVal.preKey pmMut mdl.smMut.addresses
  have hcm_eq :
      ratchetEncEval realCrypto.F realPqxdhPrims.K sendMutProtocolOps mdl.sops
        fs0.entries pt (bytesOfString aB.name) (BitVec.ofNat 8 aB.device)
        (bytesOfString aA.name) (BitVec.ofNat 8 aA.device) [] [] [] coins =
      .ok (cmMut, [], [(rName, bobIk.publicKey.serialize)],
        [(addressTextBytes rName rDev, serBs)]) := by
    unfold ratchetEncEval
    rw [hload]; dsimp only; rw [hotr_ext]; dsimp only; rw [hrem_ne, hrem_dec]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.map, hunack]
    rw [show ((x0.pending.timestamp + 2592000#64).slt 0#64) = false by
      rw [hb_ts]; decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [aliceOtr0_spec.2.2.1, hsp_not_pan]
    simp only [show (0#32 == BitVec.allOnes 32) = false by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hev : mdl.sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0 pt
        aliceSendAddrs0 (coinsTapePad coins) = .ok (mdl.smMut, mdl.otrMut) := mdl.heval_otr
    rw [haddrs_eq, hev]; dsimp only
    rw [mdl.hotr_meta.1, mdl.hotr_meta.2,
      show aliceSendSd0.localRegistrationId = x0.localRegistrationId from rfl]
    have hpksm : ∀ k, sendMutProtocolOps.pksmBuild (BitVec.ofNat 8 g0.session.version.toNat)
        x0.localRegistrationId x0.pending.preKeyId x0.pending.signedPreKeyId k
        x0.pending.baseKey g0.session.localIdentity mdl.smMut =
        .ok (PreKeySignalMessage.new _ _ _ _ k _ _ mdl.smMut) := fun k => by
      unfold sendMutProtocolOps cliProtocolOpsWith; dsimp only
      exact hlaws.pksmBuild_eq _ _ _ _ _ _ _ _
    rw [hpksm]; dsimp only [cmMut, pmMut]
    have hpeer' : evalPeerIdentity fs0.entries [] rName =
        some (some ⟨⟨Witnesses.bobIdPub⟩⟩) := by
      dsimp only [fs0, aliceSendFs0, aliceSendInp, rName]; rw [hinp_raw]; exact hpeer
    have hcm_fin : ∀ pm, ratchetEncFinish mdl.sops fs0.entries rName rDev [] [] [] []
        aliceSendSd0 (.preKey pm mdl.smMut.addresses) bobIk mdl.otrMut =
        .ok (.preKey pm mdl.smMut.addresses, [],
          [(rName, bobIk.publicKey.serialize)],
          [(addressTextBytes rName rDev, serBs)]) := fun pm => by
      unfold ratchetEncFinish; rw [hpeer']
      simp only [show (({ publicKey := { bytes := Witnesses.bobIdPub } } :
        IdentityKey) == bobIk) = true by decide,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hse : mdl.sops.sessEnc [] (some sd') = some serBs := hserBs
      rw [hse]; rfl
    rw [hcm_fin]; cases x0.kyber <;> rfl
  have hcm_len_le : cmSerializedLen cmMut ≤ pt.length + 65536 :=
    pksm_len_le_of_sm_le _ x0.localRegistrationId x0.pending.signedPreKeyId
      x0.pending.preKeyId (x0.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩)
      x0.pending.baseKey g0.session.localIdentity mdl.smMut helloBobBytes.length
      (by omega) hsm_le fun k hk => by
      cases hxk : x0.kyber with
      | none => simp [hxk] at hk
      | some ky =>
        simp only [hxk, Option.map_some, Option.some.injEq] at hk; subst hk
        exact hb_kyb ky hxk
  have hdom_enc : ratchetEncDom F K pops sops fs0.entries pt rName rDev
      (bytesOfString aA.name) (BitVec.ofNat 8 aA.device) [] [] [] coins := by
    refine ⟨by decide, by decide,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 aB (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 aB (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne =>
        sessDeserBounded_pqInputsFor (cmd := cmd) (coins := coins) (stdin := pt)
          hlaws hpair hdom nil_dirs_bundle bundleFlat_nil hg hne, ?_⟩
    intro prev curr hls; rw [hload] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls; rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
    have hrem_len : aliceSendSd0.remoteIdentityPublic.length = 33 := by
      rw [hsd0_rem]; simp [IdentityKey.serialize, PublicKey.serialize]
    refine ⟨by omega, fun p hp0 => ?_, fun otr hotr => ?_, ?_⟩
    · dsimp only [aliceSendSd0, ProtoSessionData.ofSession, pqSessionOf] at hp0
      split_ifs at hp0
      · injection hp0 with hp0'; subst hp0'
        dsimp only [ProtoPendingPreKeyData.ofModel]; rw [hb_ts]; decide
      · cases hp0
    · rw [hotr_ext] at hotr; injection hotr with hotr'; subst hotr'
      refine ⟨hb_ck,
        by have := topStateTight_length_le _ _ htop_tight; omega,
        (fun hnone => by rw [hunack] at hnone; cases hnone),
        (fun _ => by rw [haddrs_eq]; exact mdl.hotr_pre),
        fun serAddrs sm otr' henc_o => ?_⟩
      obtain ⟨hpqr', hsm'_fn⟩ := mdl.hotr_all serAddrs sm otr' henc_o
      have hser_sd : sops.sessSerBounded [] (some (applyOtrProto otr' aliceSendSd0)) :=
        hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
          (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hpqr'))
      refine ⟨by rw [show pops.otrSessionAfter aliceSendSd0 =
                  cliProtocolOps.otrSessionAfter aliceSendSd0 from rfl,
                hlaws.otrSessionAfter_apply]; exact hser_sd,
        hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun haddr_le => ?_⟩
      have hsm'_le := hsm'_fn haddr_le
      unfold PksmNewBounded optKyberLen
      rw [hunack] at hun; simp only [Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
      have hopt_le : (match kpkId, kyberCtOpt with
          | some _, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
        rw [← hkpk, ← hkyb]
        cases hxk : x0.kyber with
        | none => simp
        | some ky => dsimp only [Option.map]; rw [hb_kyb ky hxk]; decide
      cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
    · rintro _ _ _ _ _ _ _ hun
      rw [hunack] at hun; simp only [Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, _, htv, hnsec, _, hkyb, _⟩
      rw [← htv, hb_ts, ← hnsec]
      refine ⟨by decide, by decide, by decide, fun bs hbs => ?_⟩
      rw [← hkyb] at hbs
      cases hxk : x0.kyber <;> simp only [hxk, Option.map, Option.some.injEq] at hbs
      · cases hbs
      · subst hbs; rw [hb_kyb _ hxk]; decide
  have hrec0_le : (encodeRecordUnderExtras (fun _ => x0) g0).length ≤
      FS_SAFE_MAX_FILESIZE := by
    have := reachPqFor_encodeRecord_le_1209331_of_eq hR hsess
    unfold FS_SAFE_MAX_FILESIZE; omega
  have hcom_mut : CommitStoresValid fs0.entries
      { identityPeers := [(rName, bobIk.publicKey.serialize)]
        sessions := [(addressTextBytes rName rDev, serBs)] } :=
    commitStoresValid_replace_session (by
      dsimp only [fs0, aliceSendFs0, aliceSendInp, rName, rDev]; rw [hinp_raw]
      exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB)
        (st := aliceSt0) (cmd := cmd) (coins := coins) (stdin := pt)
        hpair nil_dirs_bundle bundleFlat_nil bobIk x0 g0 hrec0_le).1) hserBs_le
  have hres_own' : resolveOwnAddress? fs0.entries [] =
      some (bytesOfString aA.name, BitVec.ofNat 8 aA.device) := by
    dsimp only [fs0, aliceSendFs0, aliceSendInp]; rw [hinp_raw]; exact hres_own
  have hdvr0 : LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead fs0.entries [] []
      addressFileBytes := by
    dsimp only [fs0, aliceSendFs0, aliceSendInp]; rw [hinp_raw]; exact hdvr.1 [] nofun
  have hvalid := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd aB fs0 coins pt (validCliAddress_of_pair hpair .B) rfl
    (by decide) (by decide) (by decide)
    (by
      dsimp only [cmd, cmdToCallVal, cmdEffInput, cliRunDom, hops, sendOnlyHrmOps]
      rw [hres_own']; dsimp only
      refine ⟨hdvr0, ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩, ?_⟩
      · rw [hload] at hls; simp only [Option.some.injEq, Prod.mk.injEq] at hls
        rcases hls with ⟨_, rfl⟩
        rw [hotr_ext] at hotr; injection hotr with hotr'; subst hotr'
        exact ⟨mdl.hpqr htop_tight, fun _ => Or.inr hsp_some, Or.inr hsp_term⟩
      · intro cm c1 c2 c3 hok
        rw [hcm_eq] at hok
        injection hok with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact hcm_len_le)
    (by
      intro st' out hok
      dsimp only [cmd, cmdToCallVal, cmdEffInput, cliRunEval, hops, sendOnlyHrmOps] at hok
      rw [hres_own'] at hok; dsimp only at hok
      rw [hcm_eq] at hok; injection hok with hp
      rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact hcom_mut)
  refine ⟨hvalid.1, ?_⟩
  rw [hvalid.2]; dsimp only [cmd, cmdToCallVal, cmdEffInput, cliRunEval, hops, sendOnlyHrmOps]
  rw [hres_own']; dsimp only; rw [hcm_eq]; rfl

/-- Bundled ELF, TLS, placement, and loaded-context inputs for `aliceSt0_send_gib2_core`. -/
structure AliceSendElfEnv (elf : ElfImage) (pl : LinkPlacement)
    (entryAddr phdrAddr tdataVaddr : BitVec 64) (phnum tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8))
    (LoadedCtx WritableInit : SepProp) [SepPersistent LoadedCtx]
    (allowSetSessionState : Prop) : Prop where
  hfull : LibsignalCliFullPlacement pl entryAddr
  hplFmt : CliRuntimeFmtPlacement pl
  hsyms : CliStoresTraitSymPlacement pl
  htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes
  hrt : RuntimeSatisfiesModule pl
  hwire : WireSatisfiesModule pl
  hwf : elf.WellFormed = true
  hentry : elf.entry = entryAddr
  hphdr : elf.phdrVaddr = phdrAddr
  hphent : elf.phent = 56
  hphnum : elf.phnum = phnum
  hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN
  hcarve : ElfCarveSpec elf aliceSendInp LoadedCtx WritableInit
  hloaded_np : LoadedCtx ⊢
    CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes
  hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl
  hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl
  hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx
  hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl
  hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl
  hloaded_set : allowSetSessionState → LoadedCtx ⊢ ProtocolSetSessionStateCtx pl
  hloaded_derive : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl
  hloaded_rc : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl
  hloaded_find : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl
  hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl

/-- Unified whole-process `.gib2` `send` core on `aliceSt0` constructing
`CliExtProtocol`, `CliParseExtDeps`, `CliStoresExtDeps`, `CliStoresContracts`,
`CliExtStoresSpqr`, `CliHrmContracts`, and `MainCalleeDeps` from only the
mutant's `otr_encrypt_coins_{ok,panic}` contracts. -/
theorem aliceSt0_send_gib2_core {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    {allowSetSessionState : Prop}
    (env : AliceSendElfEnv elf pl entryAddr phdrAddr tdataVaddr phnum tlsIdx
      phdrBytes tdataBytes LoadedCtx WritableInit allowSetSessionState)
    (mdl : AliceSendModel)
    (hotr_contracts :
      let pops := aliceSendPops allowSetSessionState
      let sops := mdl.sops
      let hops := sendOnlyHrmOps pops sops (hrmStackMax pops sops)
      let o := cliExecEval (cliRunEval hops) (.send (partyAddress .B))
        aliceSendFs0 sendCoins0.toList helloBobBytes
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs aliceSendInp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full env.hfull) s0.sp
          aliceSendInp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp aliceSendInp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        mainCtx ⊢ LoadedCtx →
        mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes →
        mainCtx ⊢ RuntimeLoadedCtx pl → mainCtx ⊢ m.Ctx →
        mainCtx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag →
        mainCtx ⊢ CliAllLoadedCtx pl →
        LibsignalBinary.Proofs.Runtime.PanicHookSpec.CliPanicLocContracts
          onExit pl mainCtx m.Heap abortPre →
        (∀ sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa,
          OtrValidAddrs m.Block lap rap sa_opt ao →
          AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) mainCtx
            (otrEncryptCoinsSpec pl realCrypto.F realPqxdhPrims.K sops.otrPqrValid
              sops.spqrSendTerminates m.Heap m.Block sr sfp ptp lap rap np dqp
              dqt otr pt ao sa_opt tape pa sa (sops.otrPhys pt.length)
              (sops.otrSlots pt.length) sops.otrStack sops.otrEncryptEval
              sops.otrSendPre)) ∧
        (∀ rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap,
          OtrValidAddrs m.Block lap rap sa_opt ao →
          rb.sp.toNat % 16 = 0 → sops.otrStack ≤ cap →
          rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp →
          rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
          sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 →
          sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
          ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 →
          otr.pqrState.length ≤ 300000 → sops.otrPqrValid otr.pqrState →
          sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
          OtrPanicsCond otr tape →
          sops.otrSendPre otr pt sa_opt (coinsTapePad tape) →
          sops.otrPhys pt.length ≤ pa → sops.otrSlots pt.length ≤ sa →
          OtrPanicGoal mainCtx abortPre m rb sr sfp ptp np dqp dqt otr pt ao tape
            pa sa cap)) :
    ∃ serBs : List (BitVec 8),
      sessEnc [] (some (applyOtrProto mdl.otrMut aliceSendSd0)) = some serBs ∧
      cliRun elf aliceSendInp = some (aliceSendOut mdl.smMut serBs) := by
  let pops := aliceSendPops allowSetSessionState
  let sops := mdl.sops; let hrmStk := hrmStackMax pops sops
  let hops := sendOnlyHrmOps pops sops hrmStk
  let cmd := Cmd.send (partyAddress .B)
  obtain ⟨serBs, hserBs, hpre, heval⟩ := aliceSt0_send_pre_and_eval_of_otrEval mdl hrmStk
  refine ⟨serBs, hserBs, ?_⟩
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) aliceSt0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr aliceSt0_inSpecDomain
  have hplStart := cliStartupPlacement_of_full env.hfull
  have hargv_ok := pqCmd_argv_valid_for (validCliAddress_of_pair hpair .B) cmd
    (Or.inr (Or.inl rfl))
  have hinp_raw := aliceSt0_send_inputs_raw
  have hdirs_ok := pqInputs_dirs_loadable realPEParams aliceSt0 cmd []
    sendCoins0.toList helloBobBytes nil_dirs_bundle
  have hfiles_ok : ∀ f ∈ aliceSendInp.files, LoadableFile f := by
    dsimp only [aliceSendInp]; rw [hinp_raw]
    exact pqInputsFor_files_loadable hpair hdom (cmd := cmd) (extra := [])
      (coins := sendCoins0.toList) (stdin := helloBobBytes)
      (fun _ h => by cases h) (by decide)
  have hcoins_ok : aliceSendFs0.entries
      (normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file sendCoins0.toList) := by
    dsimp only [aliceSendFs0, aliceSendInp]; rw [hinp_raw]
    exact pqInputsFor_coins_entry realPEParams hpair aliceSt0 cmd
      bundleFlat_nil sendCoins0.toList helloBobBytes
  have hstdin : aliceSendInp.stdin = helloBobBytes := rfl
  have hpa_ok : mainValidPhys (cliRunPhys pops hops) aliceSendInp.stdin.length ≤ 2 ^ 30 :=
    mainValidPhys_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxPhys
      cli_otr_phys_le cli_phys_gib2_le helloBobBytes.length
  have hsa_ok : mainValidSlots (cliRunSlots pops hops) aliceSendInp.stdin.length ≤ 130800 :=
    mainValidSlots_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxSlots
      cli_otr_slots_le cli_slots_gib2_le helloBobBytes.length
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    env.hloaded_np.trans (by unfold CliNonProtocolLoaded; sep_cancel)
  have hruns := cli_mutant_single_call_runsTo_gib2 (i := aliceSendInp)
    (mutantStartupPlacement_of_startup hplStart) env.htls env.hwf env.hentry
    env.hphdr env.hphent env.hphnum env.hbrk cmd (fun _ _ h => by dsimp only [cmd] at h; cases h)
    rfl hargv_ok.1 hargv_ok.2.1 hdirs_ok hfiles_ok hcoins_ok pops hops
    (runDom := cliRunDomWith pops hops) (runEval := cliRunEvalWith pops hops)
    hpa_ok hsa_ok cli_stack_main_le hpre env.hcarve
    (nonProtocol_to_core env.hloaded_np)
    (hloaded_cli.trans cliAllLoadedCtx_to_mutantStartupCli) env.hwritable
    fun s0 hload γ lseFlag featWord hnz => by
      let o := cliExecEval (cliRunEvalWith pops hops) cmd aliceSendFs0
        sendCoins0.toList helloBobBytes
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp aliceSendInp (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp aliceSendInp phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      let abortPre := CliAbortPre abortTidEnv
      have hload_proj : mainCtx ⊢ LoadedCtx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hcli_ctx := hload_proj.trans hloaded_cli
      have hnp_ctx := hload_proj.trans env.hloaded_np
      have hrt_ctx := nonProtocol_to_runtime hnp_ctx
      have hw_ctx := nonProtocol_to_wire hnp_ctx
      have hm_ctx : mainCtx ⊢ m.Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hlse_ctx : mainCtx ⊢
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag := by
        rw [env.hfull.extra.sym_lse]; dsimp only [mainCtx, CliMainStartupCtx]; sep_frame
      have hhrm_ctx := hload_proj.trans env.hloaded_hrm
      have hpanic := cliPanicLocContracts_of_nonProtocol env.hfull env.htls aliceSendInp
        (· = o) s0.sp γ lseFlag featWord
        (Entails.trans (by sep_cancel : (LoadedCtx ∗ emp) ⊢ LoadedCtx) env.hloaded_np)
      let np := env.hloaded_np; let pr := env.hloaded_prot; let prc := pr.core
      have hproto : CliExtProtocol onExit pl mainCtx m realCrypto.F
          realPqxdhPrims.K pops abortPre :=
        cliExtProtocol_of_ratchetCore (allowExcuse := False)
          (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
          (allowSetSessionState := allowSetSessionState) (allowAllocFormat := True)
          (allowConsumeMk := False) (bobPre := fun _ _ _ _ _ _ _ => False)
          (commitSpqrState := true) (signalMsgTryFromDom := fun _ => False)
          (allowPksmTryFrom := False) (allowSetUnack := False)
          hplStart env.hplFmt env.hrt env.hwire rfl np pr (fun _ => env.hloaded_fmt)
          False.elim (fun _ _ _ _ _ _ hf => False.elim hf) False.elim False.elim
          (fun h => cli_set_session_state_of_ctx hplStart np pr (env.hloaded_set h))
          False.elim (cli_handshake_keys_derive_of_ctx hplStart np pr env.hloaded_derive)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            Reaches.assert_pure (φ := False)
              (by dsimp only [initializeBobSessionSpec]
                  exact (sepConj_elim_right _ _).trans <| (sepConj_elim_right _ _).trans <|
                    (sepConj_elim_right _ _).trans <| (sepConj_elim_left _ _).trans <|
                    pure_elim fun h => pure_intro h.2.2.2.2.2.2.1) False.elim)
          False.elim
          (cli_root_key_create_chain_of_ctx hplStart env.hrt env.hwire np pr env.hloaded_rc)
          False.elim
          (cli_ratchet_find_recv_ck_of_ctx hplStart env.hwire np pr env.hloaded_find)
          False.elim
          (fun pPtr aPtr sPtr dqP dqK params ePre pa sa =>
            cli_spqr_initial_state_of_nonProtocol env.hfull env.hrt aliceSendInp (· = o)
              s0.sp γ hnp_ctx mainCtx_to_maxLogOff hm_ctx pPtr aPtr sPtr dqP dqK
              params ePre pa sa)
          (fun _ _ _ _ _ _ _ _ _ =>
            abiCallOk_of_pre_false fun _ => (sepConj_elim_left _ _).trans <|
              pure_elim fun h => pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          False.elim
      have hioCtx : mainCtx ⊢ IoLoadedCtx pl :=
        (cliAllLoadedCtx_to_mainCore hcli_ctx).trans
          (by unfold CliMainCoreLoadedCtx; sep_cancel)
      have hpExt : CliParseExtDeps onExit pl mainCtx m :=
        ⟨env.hrt, hrt_ctx, hm_ctx,
         cli_protocolExtWire_of_nonProtocol hplStart env.hrt env.hwire np prc,
         cli_decode_varint_slow_of_nonProtocol hplStart env.hrt env.hwire np prc,
         cli_kem_pub_key_len_of_nonProtocol hplStart env.hrt env.hwire np prc,
         cli_service_id_parse_of_nonProtocol hplStart env.hrt env.hwire np prc,
         fun sr pp df dp ent pb =>
           read_file_missing_sym_ok sr pp df dp ent pb hplStart.cliAll.io hioCtx,
         fun sr pp df dp ent pb ct pa sa =>
           read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
             hplStart.cliAll.io hioCtx hm_ctx⟩
      have hsExt : CliStoresExtDeps onExit pl mainCtx m sops.sessDec
          sops.sessEnc sops.sessDeserBounded sops.sessSerBounded
          cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
        ⟨env.hrt, hrt_ctx, hm_ctx, hpExt.read_file_missing_ok,
         hpExt.read_file_existing_ok,
         cli_identity_key_decode_of_nonProtocol hplStart prc,
         cli_public_key_eq_of_nonProtocol hplStart env.hwire np prc,
         cli_public_key_serialize_of_nonProtocol hplStart env.hrt np prc,
         cli_identity_key_pair_try_from_of_nonProtocol hplStart env.hrt env.hwire np pr,
         cli_session_record_deserialize_of_nonProtocol hplStart env.hrt env.hwire np pr,
         cli_session_record_serialize_of_nonProtocol hplStart env.hrt env.hwire np pr
           env.hloaded_ser,
         cli_pre_key_record_deserialize_of_nonProtocol hplStart env.hrt env.hwire np pr⟩
      have hpath_ok := fun s dP nP dqD dqN d n pa sa =>
        path_stores_ok m s dP nP dqD dqN d n pa sa hplStart.cliAll.stores
          (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
      have hintra := cliStoresIntraDeps_mk
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
        (hload_proj.trans env.hloaded_dirPut) hsExt hpath_ok
        (fun s sP dq bs pa sa hne =>
          decode_kyber_pre_key_ok m hplStart.cliAll.parse
            (cliAllLoadedCtx_to_parse hcli_ctx) hpExt s sP dq bs pa sa hne)
      have hstores := cliStoresContracts_of_intra
        hplStart.cliAll.stores env.hsyms (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
        hintra (storesPollStack_le m) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      obtain ⟨hotr_ok, hotr_panic⟩ := hotr_contracts s0 hload γ lseFlag featWord hnz
        hload_proj hnp_ctx hrt_ctx hm_ctx hlse_ctx hcli_ctx hpanic
      have hs : CliExtStoresSpqr onExit pl mainCtx m realCrypto.F
          realPqxdhPrims.K pops sops abortPre :=
        ⟨env.hrt, hrt_ctx, env.hwire, hw_ctx, hpExt.decode_varint_slow_ok,
         cli_protocol_addr_fmt_of_nonProtocol hplStart env.hplFmt env.hrt np
           env.hloaded_fmt pr.fmtPrimary,
         hstores.fut_drop_noop_ok,
         hstores.vt_load_session, hstores.vt_store_session, hstores.vt_get_id_kp,
         hstores.vt_get_local_reg, hstores.vt_save_identity,
         hstores.vt_is_trusted_id, hstores.vt_get_identity, hstores.vt_get_spk,
         hstores.vt_get_opk, hstores.vt_remove_opk, hstores.vt_get_kpk,
         hstores.vt_mark_kpk,
         hstores.load_session_ok, hstores.store_session_ok, hstores.get_id_kp_ok,
         hstores.get_local_reg_ok, hstores.save_identity_ok,
         hstores.is_trusted_id_ok, hstores.get_identity_ok, hstores.get_spk_ok,
         hstores.get_opk_ok, hstores.remove_opk_ok, hstores.get_kpk_ok,
         hstores.mark_kpk_ok,
         hstores.poll_load_session_ok, hstores.poll_store_session_ok trivial,
         hstores.poll_get_id_kp_ok, hstores.poll_get_local_reg_ok,
         hstores.poll_save_identity_ok trivial, hstores.poll_is_trusted_id_ok,
         hstores.poll_get_identity_ok, hstores.poll_get_spk_ok,
         hstores.poll_get_opk_ok, hstores.poll_remove_opk_ok trivial,
         hstores.poll_get_kpk_ok, hstores.poll_mark_kpk_ok trivial,
         hotr_ok, False.elim, hotr_panic,
         fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht _ _ =>
           False.elim ht⟩
      have hleaf := cliMainRunLeafDeps_mk
        hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hpath_ok
      obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m pops sops
      have hrm : CliHrmContracts onExit pl mainCtx m hops
          (CliAbortRunEnv abortTidEnv) :=
        ⟨vacuous_initiate_ok m hops (fun _ _ _ _ _ _ _ _ _ _ h => h),
         vacuous_decrypt_prekey_ok m hops
           (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h),
         fun sr pt r l s id nx dqP dqR dqL dqF dqT dqS ent ptx rn rd ln ld c1 c2
             c3 tp_ pa sa =>
           ratchet_encrypt_ok m realCrypto.F realPqxdhPrims.K pops sops hops
             (CliAbortRunEnv abortTidEnv) sr pt r l s id nx dqP dqR dqL dqF dqT
             dqS ent ptx rn rd ln ld c1 c2 c3 tp_ pa sa hplStart.cliAll.hrm
             hhrm_ctx hm_ctx hproto hs (cliAbortRunEnv_with_fsEntries abortTidEnv)
             rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt,
         vacuous_decrypt_signal_ok m hops (fun _ _ _ _ _ _ _ _ _ _ h => h)⟩
      exact
        ⟨hplStart.cliAll, hcli_ctx,
         (nonProtocol_to_core hnp_ctx).trans
           (by unfold LibsignalCliCoreLoaded CliLoadedCtx; sep_cancel),
         env.hrt, hrt_ctx, hm_ctx, hleaf.cli_address_ok,
         fun sr cp sp ip np_ di df dt ent c st inp_ tp_ pa sa =>
           cli_run_with_ok m pops hops hproto hleaf hrm hplStart.cliAll hcli_ctx
             hrt_ctx hm_ctx sr cp sp ip np_ di df dt ent c st inp_ tp_ pa sa⟩
  rw [hstdin, show cliExecEval (cliRunEvalWith pops hops) cmd aliceSendFs0
        sendCoins0.toList helloBobBytes =
      cliExecEval (cliRunEval (sendOnlyHrmOps sendMutProtocolOps sops hrmStk))
        cmd aliceSendFs0 sendCoins0.toList helloBobBytes from rfl,
    heval] at hruns
  exact hruns.2

/-- Turnkey zero-excuse live-ELF `send` execution theorem on `aliceSt0` for any
mutant whose `SignalMessage::new` implements `smBuild` (while keeping all
non-protocol, `ProtocolCoreSubCtxs`, `CliRuntimeFmtCtx`, and `CliAllLoadedCtx`
atoms intact — e.g. `Natural/Bug25`). -/
theorem cli_mutant_send_smBuild_aliceSt0_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hsyms : CliStoresTraitSymPlacement pl)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (smBuild : ShaCompress → SignalMessageBuilder)
    (hsm_len_le : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      (smBuild realCrypto.F ver mk addrs srk ctr pctr ct sIk rIk pq).serialized.length ≤
        ct.length + 496)
    (hcarve : ElfCarveSpec elf aliceSendInp LoadedCtx WritableInit)
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_rat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hloaded_set : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hloaded_find : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hsm_new :
      let pops := sendMutProtocolOps
      let sops := sendMutStoresSpqrOps smBuild
      let hops := sendOnlyHrmOps pops sops (hrmStackMax pops sops)
      let o := cliExecEval (cliRunEval hops) (.send (partyAddress .B))
        aliceSendFs0 sendCoins0.toList helloBobBytes
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs aliceSendInp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp aliceSendInp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp aliceSendInp phdrAddr
          entryAddr tp phnum lseFlag featWord
        ∀ (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
            remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
          (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8)
          (macKey : BitVec 256) (addrOwn : SepProp)
          (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
          (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
          (localIk remoteIk : IdentityKey) (pa sa : Nat),
          OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
            addrOwn →
          AbiCallOk onExit (pl.symAddr signalMessageNewSym) mainCtx
            (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr
              localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
              pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
              addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
              remoteIk pa sa
              (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
              (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
              cliSpqrSendBudgets.signalMsgNewStack (smBuild realCrypto.F))) :
    ∃ (smMut : SignalMessage)
      (otrMut : OutgoingTripleRatchet (List (BitVec 8)))
      (serBs : List (BitVec 8)),
      otrEncryptPureWith realCrypto.F realPqxdhPrims.K (smBuild realCrypto.F)
        aliceOtr0 helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
        .ok (smMut, otrMut) ∧
      sessEnc [] (some (applyOtrProto otrMut aliceSendSd0)) = some serBs ∧
      cliRun elf aliceSendInp = some (aliceSendOut smMut serBs) := by
  obtain ⟨smMut, otrMut, heval_otr, hmeta, hotr_all⟩ :=
    aliceOtr0_send_eval_bounds (fun ck => ck.messageKeys realCrypto.F)
      (fun ck => ⟨bytesToKey32 (chainHmac realCrypto.F ck.key chainKeySeed),
        ck.index + 1⟩)
      (smBuild realCrypto.F) id hsm_len_le
  have hplStart := cliStartupPlacement_of_full hfull
  obtain ⟨serBs, hserBs, hrun⟩ := aliceSt0_send_gib2_core
    ⟨hfull, hplFmt, hsyms, htls, hrt, hwire, hwf, hentry, hphdr, hphent, hphnum,
     hbrk, hcarve, hloaded_np, hloaded_dirPut, hloaded_hrm, hloaded_prot,
     hloaded_ser, hloaded_fmt, fun _ => hloaded_set,
     hloaded_rat.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive,
     hloaded_rat.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain,
     hloaded_find, hwritable⟩
    ⟨TopStateTight realCrypto.F realPqxdhPrims.K,
     SpqrSendSampleNttTerminates realCrypto.F,
     fun F K => otrEncryptPureWith F K (smBuild F), cliStoresSpqrOps.otrSendPre,
     smMut, otrMut, id, id, heval_otr, hmeta, trivial, hotr_all⟩
    fun s0 hload γ lseFlag featWord hnz hload_proj hnp_ctx hrt_ctx hm_ctx
        hlse_ctx hcli_ctx hpanic => by
      let pops := sendMutProtocolOps; let sops := sendMutStoresSpqrOps smBuild
      let hops := sendOnlyHrmOps pops sops (hrmStackMax pops sops)
      let o := cliExecEval (cliRunEval hops) (.send (partyAddress .B)) aliceSendFs0
        sendCoins0.toList helloBobBytes
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp aliceSendInp (· = o) phdrAddr phnum γ
      let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
      have hspqr := cliSpqrSendContracts_mk m realCrypto.F realPqxdhPrims.K
        mlkem768Incremental_encaps1Total cliSpqrSendBudgets cliDecodeMaxPhys
        cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack
        cliHookStack abortPre hplStart.cliAll.spqrSend
        (cliAllLoadedCtx_to_spqrSend hcli_ctx) hrt_ctx hm_ctx
        (cliSpqrSendExtDeps_of_nonProtocol (allowOtr := True) hfull hrt aliceSendInp
          (· = o) s0.sp γ lseFlag hnp_ctx
          (fun _ => hload_proj.trans hloaded_prot.crypto)
          (fun _ => hload_proj.trans hloaded_rat) hlse_ctx mainCtx_to_maxLogOff
          hm_ctx (fun _ => hsm_new s0 hload γ lseFlag featWord hnz))
        (cliSpqrSendPanicExtDeps_of_nonProtocol (allowOtr := True) hfull hrt
          aliceSendInp (· = o) s0.sp γ lseFlag hnp_ctx
          (fun _ => hload_proj.trans hloaded_prot.crypto)
          (fun _ => hload_proj.trans hloaded_rat) hlse_ctx hm_ctx hpanic)
        cli_dec_phys_le cli_dec_slots_le cli_add_phys_le cli_add_slots_le
        hlog_al (smBuild := smBuild realCrypto.F)
      have hotr_stk := otrEncryptStackNeed_le_max m cliSpqrSendBudgets
        cliCallocStack cliHookStack
      exact
        ⟨fun sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa haddr =>
          AbiCallOk.conseq
            (spec := LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.otrEncryptCoinsSpec
              pl realCrypto.F realPqxdhPrims.K m.Heap m.Block sr sfp ptp lap rap np
              dqp dqt otr pt ao sa_opt tape pa sa (cliStoresSpqrOps.otrPhys pt.length)
              (cliStoresSpqrOps.otrSlots pt.length)
              (LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure.otrEncryptStackNeed
                cliSpqrSendBudgets m
                (LibsignalBinary.Proofs.Cli.SpqrSend.spqrSendStackNeed m
                  cliSpqrSendBudgets cliCallocStack cliHookStack))
              (smBuild realCrypto.F))
            hotr_stk
            (fun _ => by
              dsimp only [AliceSendModel.sops, otrEncryptCoinsSpec,
                LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.otrEncryptCoinsSpec,
                cliStoresSpqrOps, concreteStoresSpqrOps]
              exact sepConj_mono_left _ (pure_elim fun
                ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                 h15, h16, h17, _, h19, h20⟩ =>
                pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                  h13, h14, h15, h16, h17, Or.inl trivial, h19, h20⟩))
            (fun _ _ => Entails.rfl)
            (hspqr.otr_encrypt_coins_ok sr sfp ptp lap rap np dqp dqt otr pt ao
              sa_opt tape pa sa haddr),
         fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
             haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1
             hpt2 hpqr_len hval ht hpan _ hpa hsa =>
          hspqr.otr_encrypt_coins_panic rb sr sfp ptp lap rap np dqp dqt otr pt
            ao sa_opt tape pa sa cap haddr hsp (Nat.le_trans hotr_stk hcap) hx0
            hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1 hpt2 hpqr_len hval ht
            hpan hpa hsa (Or.inl trivial)⟩
  exact ⟨smMut, otrMut, serBs, heval_otr, hserBs, hrun⟩

end BugInjection.Proofs.Computational.Tier1a.SingleCallExec
