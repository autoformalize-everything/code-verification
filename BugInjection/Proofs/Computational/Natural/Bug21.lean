/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.RatchetDecrypt1
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import BugInjection.Proofs.Computational.NatTail.Bug21Witness
import BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1
import BugInjection.Proofs.Computational.NatTail.Bug21Decrypt
import BugInjection.Proofs.Computational.NatTail.Bug21Carve

/-!
# Computational Disproof Carrier of `Natural/Bug21` (`natural-21-receiver-chain-eviction-pop-newest`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) on the stock-linked
AArch64 `libsignal-cli` mutant ELF for `natural-21-receiver-chain-eviction-pop-newest`
(`rust/protocol/src/double_ratchet.rs:308`: `self.receiver_chains.remove(0)` → `.pop()`).

## Proof Structure
1. **Static carving & placement (`NatTail.Bug21Carve`):** carves `mutantCliElfBytes` against
   `bug21Pl`, projecting `CliNonProtocolLoaded`, `ProtocolFullLoadedCtx`, `Bug21TryDecryptCtx`,
   and `LibsignalCliStaticWritable`.
2. **Panic-only `decrypt_signal` (`NatTail.Bug21{TryDecrypt1,TryDecrypt2,Decrypt}`):** proves that
   receiving the 6th whisper message `2 || nat21Msg6` (fresh ratchet key `nat21Ek nat21Idx5`,
   `counter = 0`) against Alice's reachable 5-chain state `nat21StA5` runs `dh_ratchet_step`,
   pushes the new chain as element 5 (`len = 6 > 5`), pops that exact chain back off via `.pop()`,
   and panics inside `consume_message_key → set_receiver_chain_key`, aborting with `SIGABRT`
   (`Outcome.aborted`).
3. **Whole-process execution (`MainRun` + `MainExec` + `MutantStartup`):** executes `libsignal-cli`
   from `_start` on `nat21RecvInp`, yielding `cliRun elf nat21RecvInp = some .aborted`.
4. **Refutation (`NatTail.Bug21Witness`):** `binaryRefinementRefuted_of_recv_whisper_aborted` and
   `nat21_expected_ne_aborted` refute `CliPqxdhBinaryCorrect`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Natural.Bug21

open Arm64
open Arm64.Process (ElfImage bytesOfString initFsState)
open AtomSep (
  Entails SepProp VaGranularity emp fsEntries ptsToU8 pure_elim pure_intro
  pure_sepConj_intro_left sepConj_elim_left sepConj_emp sepConj_mono
  sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left
  stderrStream stdoutStream
)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey PrivateKey PublicKey SignalMessage currentVersion
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Outcome cliProcessInputs partyAddress realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_codecs
  protocolFullLoadedCtx_to_codecsCore protocolFullLoadedCtx_to_codecsCoreNoTryFrom
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_crypto
  protocolFullLoadedCtx_to_findRecvChain protocolFullLoadedCtx_to_pqxdhCanon
  protocolFullLoadedCtx_to_ratchetPqxdh protocolFullLoadedCtx_to_session
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_setSessionState
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_valid_sym_ok smNewStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  createChainEval createChainEval_eq_rootCreateChain
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliHwStorageInv addressTextBytes parseCliAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetPhys ratchetSlots ratchetStack)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  ratchetSmallPool_of_ratchetDecrypt ratchetSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps coinsPathBytes mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainSpatialPre
  CliMainStartupCtx cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_session_clone_bounds
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  evalLoadSession_pqInputsFor ext_dirValidRead_nil storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  defaultHrmModelOps mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable
  pqInputsFor_coins_entry reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff reachablePqxdhSessionFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStackMax hrmStack_bounds
  mkCliExtStoresSpqr mkCliParseExtDeps mkCliStoresExtDeps
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliCallocStack cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys
  cliOtrMaxSlots cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
  cliStoresSpqrOps cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_nonProtocol cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol protocolCoreSubCtxs_of_full
)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natXA realCrypto_x25519_ne_zero
)
open BugInjection.Proofs.Computational.NatTail.Bug21Witness (
  binaryRefinementRefuted_of_recv_whisper_aborted nat21Ek nat21GA5 nat21GA5_spec
  nat21IdB nat21Idx5 nat21InnerSm6 nat21Msg6 nat21Msg6_le_stdinCap nat21Msg6_lt_pow32
  nat21Msg6_tryFrom_ok nat21RecvInp nat21Sc5 nat21Sk nat21StA5 nat21_ek5_not_in_chains
  nat21_expected_ne_aborted nat21_reach nat21_stA5_in_domain
)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1 (
  Bug21TryDecryptDom Bug21TryDecryptCtx b21_ctx_rd bug21TdPhys bug21TdSlots bug21TdStack
)
open BugInjection.Proofs.Computational.NatTail.Bug21Decrypt (
  Bug21DecryptDom bug21DecPhys bug21DecSlots bug21DecStack bug21_decrypt_signal_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug21Carve (
  bug21FullPlacement bug21LoadedCtx bug21Pl bug21TdPlacement bug21TlsLayout
  bug21_carve_static bug21_cliStoresDirPut_ok bug21_edwardsTorsionFree_ok
  bug21_nonProtocol_loaded_ok bug21_parse_ok bug21_protocolFull_loaded_ok
  bug21_ratchetPanicLoc_loaded_ok bug21_td_atom_eq bug21_td_ctx_ok bug21_writable_ok
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

/-! ## 1. Pure Protocol & HRM Model Ops + `Bug21DecryptDom` Verification -/

private noncomputable def nat21ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False }

private noncomputable def nat21HrmStack : Nat :=
  hrmStackMax nat21ProtocolOps cliStoresSpqrOps

private noncomputable def nat21Hops : CliHrmModelOps :=
  { defaultHrmModelOps nat21ProtocolOps cliStoresSpqrOps nat21HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decSignalDom := fun entries sm rName rDev lName _ _ _ chSess tape =>
      Bug21DecryptDom realCrypto.F nat21ProtocolOps cliStoresSpqrOps
        entries sm rName rDev lName chSess tape
    decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .panic }

private theorem list_getElem_congr {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Nat)
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

private theorem nat21_createChain_ok (rk : BitVec 256) (priv : PrivateKey) :
    ∃ (rk1 : BitVec 256) (ck : ChainKey),
      ck.index = 0#32 ∧
      createChainEval realCrypto.F (keyToBytes32 rk) (nat21Ek nat21Idx5) priv =
        .ok (keyToBytes32 rk1, ck) := by
  rw [createChainEval_eq_rootCreateChain realCrypto rfl]
  have hne : (realCrypto.X (clampScalar priv.bytes) (nat21Ek nat21Idx5).bytes).toList ≠
      List.replicate 32 0#8 := fun h0 =>
    realCrypto_x25519_ne_zero priv.bytes (nat21Sk nat21Idx5) (List.Vector.eq _ _ h0)
  unfold CryptoGames.LibsignalSession.rootCreateChain CryptoGames.Ratchet.createChain
  rw [ite_eq_right (fun h => absurd h hne)]
  cases h : CryptoGames.Ratchet.rootKdf realCrypto.F rk
      (realCrypto.X (clampScalar priv.bytes) (nat21Ek nat21Idx5).bytes).toList with
  | mk rk1 ckKey => exact ⟨rk1, ⟨ckKey, 0#32⟩, rfl, rfl⟩

private theorem nat21_findIdx_none {ek : PublicKey}
    {rcs : List CryptoGames.LibsignalSession.ReceiverChain}
    (hmiss : ∀ rc ∈ rcs, rc.senderRatchetKey ≠ ek) :
    rcs.findIdx? (fun c => c.senderRatchetKey == ek) = none := by
  unfold List.findIdx?
  have hgo : ∀ (l : List CryptoGames.LibsignalSession.ReceiverChain) (n : Nat),
      (∀ rc ∈ l, rc.senderRatchetKey ≠ ek) →
      List.findIdx?.go (fun c => c.senderRatchetKey == ek) l n = none := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro n hall
      have hx : (x.senderRatchetKey == ek) = false := beq_false_of_ne (hall x (by simp))
      simp only [List.findIdx?.go, hx]
      exact ih (n + 1) (fun rc hmem => hall rc (by simp [hmem]))
  exact hgo rcs 0 hmiss

private theorem nat21_mut_exec_bind {σ α β : Type} (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  simp only [ExceptT.run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, Bind.bind, StateT.bind,
    Pure.pure, StateT.run]
  cases m s with | mk r s' => cases r <;> rfl

private theorem nat21_mut_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (get : CryptoGames.LibsignalSession.Mut σ σ) s =
      (.ok s, s) := rfl

private theorem nat21_consumeMk_panic (F : CryptoGames.LibsignalSession.ShaCompress)
    (ek : PublicKey) (ck : ChainKey) (rs : CryptoGames.LibsignalSession.RatchetState)
    (hidx : ck.index = 0#32)
    (hmiss : ∀ rc ∈ rs.receiverChains, rc.senderRatchetKey ≠ ek) :
    (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey F ek ck 0#32 .whisper rs).1 =
      .error .panic := by
  have hfind : rs.findReceiverChainIndex ek = none := nat21_findIdx_none hmiss
  cases ck with
  | mk ckKey ckIdx =>
    dsimp only at hidx; subst hidx
    let ck1 : ChainKey := ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac F ckKey CryptoGames.Ratchet.chainKeySeed), 1#32⟩
    have hset : CryptoGames.LibsignalSession.Mut.exec
        (CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey ek ck1) rs =
        (.error .panic, rs) := by
      unfold CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey
      rw [nat21_mut_exec_bind, nat21_mut_exec_get]; dsimp only; rw [hfind]; rfl
    have hstep :
        (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey F ek ⟨ckKey, 0#32⟩ 0#32
          .whisper rs).1 =
        (CryptoGames.LibsignalSession.Mut.exec
          (CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey ek ck1 >>=
            fun _ => pure (CryptoGames.LibsignalSession.ChainKey.messageKeys F ⟨ckKey, 0#32⟩))
          rs).1 := by
      unfold CryptoGames.LibsignalSession.RatchetState.consumeMessageKey
      simp only [show ¬(0#32 < 0#32) by decide, ↓reduceIte, BitVec.sub_self, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.not_lt_zero,
        CryptoGames.LibsignalSession.RatchetState.advanceChain,
        CryptoGames.LibsignalSession.ChainKey.nextChainKey]
      rfl
    rw [hstep, nat21_mut_exec_bind, hset]

private theorem nat21_recv_run_ok :
    let fs0 := initFsState (cliProcessInputs nat21RecvInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    cliRunDom nat21Hops fs0.entries (.recv rName rDev) {}
      (wireWhisper :: nat21Msg6) (keyToBytes32 0#256) ∧
    cliRunEval nat21Hops fs0.entries (.recv rName rDev) {}
      (wireWhisper :: nat21Msg6) (keyToBytes32 0#256) = .panic := by
  let cmd : Cmd := .recv (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs nat21RecvInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let lName := bytesOfString (partyAddress .A).name
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat21_stA5_in_domain
  have hEqInp : pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) nat21StA5
      (wireWhisper :: nat21Msg6) 0#256 = nat21RecvInp :=
    pqRecvInputsFor_partyAddress realPEParams nat21StA5 (wireWhisper :: nat21Msg6) 0#256
  have hfs_eq : fs0 = initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        nat21StA5 cmd [] (keyToBytes32 0#256) (wireWhisper :: nat21Msg6))) := by
    dsimp only [fs0]; rw [← hEqInp]; rfl
  have hst_ev := storesEval_pqInputsFor hpair hdomFor (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wireWhisper :: nat21Msg6)
    (by simp [cmd]) (by intro _ h; cases h)
  have hdvr := dirValidRead_pqInputsFor hpair (W := realPEParams) (st := nat21StA5)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
    (stdin := wireWhisper :: nat21Msg6) (by simp [cmd]) (by intro _ h; cases h)
  have hload_s0 := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
    (stdin := wireWhisper :: nat21Msg6) (by simp [cmd]) (by intro _ h; cases h)
  dsimp only at hst_ev hdvr hload_s0
  rw [← hfs_eq] at hst_ev hdvr hload_s0
  dsimp only [nat21StA5, Option.map] at hload_s0
  have hload_s : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some (some ([], some (ProtoSessionData.ofSession (pqSessionOf natXA nat21GA5)))) := by
    simpa [BugInjection.Proofs.Computational.NatTail.SharedInitWitness.natStA1,
      LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, rName, rDev] using hload_s0
  have hdeser : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := fun bs hget hne => by
    rw [hfs_eq] at hget
    exact sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
      (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
      (stdin := wireWhisper :: nat21Msg6) (by simp [cmd]) (by intro _ h; cases h) hget hne
  have hR := reachablePqxdhSessionFor_partyAddress_iff.mpr nat21_reach
  let sd := ProtoSessionData.ofSession (pqSessionOf natXA nat21GA5)
  have hcb := reachPqFor_session_clone_bounds hR rfl
  have hloc33 : sd.localIdentityPublic.length = 33 := hcb.2.2.2.2.1
  have hrem33 : sd.remoteIdentityPublic.length = 33 := hcb.2.2.2.2.2.1
  have hcl := reachPqFor_senderChainClamped hR
  obtain ⟨ck0, ck1, ck2, ck3, ck4, pqr1, _, _, hvers5, hloc5, hrem5, hsc5, _, _, _, hrcs5⟩ :=
    nat21GA5_spec
  have hsd_ver : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      nat21InnerSm6.messageVersion.zeroExtend 32 := by
    have h1 : sd.sessionVersion = nat21GA5.session.sessionVersion := rfl
    have h2 : nat21InnerSm6.messageVersion = currentVersion := rfl
    rw [h1, h2]
    dsimp only [CryptoGames.LibsignalSession.SessionState.version] at hvers5
    simp only [beq_iff_eq]
    exact hvers5
  have hloc_ok : decodeIdentityKey sd.localIdentityPublic =
      .ok nat21GA5.session.localIdentity := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize _
  have hrem_ne : sd.remoteIdentityPublic.isEmpty = false := by
    cases h : sd.remoteIdentityPublic.isEmpty
    · rfl
    · exfalso; exact hcb.2.2.2.2.2.2.1 h
  have htr_false := cliProtocolFullLawsFor_holds.trExtract_false natXA nat21GA5 hcl
  let tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8)) :=
    ⟨⟨nat21GA5.session.rootKey, nat21GA5.session.senderChain, nat21GA5.session.receiverChains,
      nat21GA5.session.previousCounter, CryptoGames.LibsignalSession.maxForwardJumps⟩,
     nat21GA5.session.pqRatchetState, nat21GA5.session.localIdentity, nat21IdB⟩
  have htr_eval : (CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.TripleRatchet.fromSessionState nat21GA5.session).1 =
      .ok tr := by
    have h : ∀ (s : CryptoGames.LibsignalSession.SessionState (List (BitVec 8))) (rem : IdentityKey),
        s.remoteIdentity = some rem →
        (CryptoGames.LibsignalSession.Mut.exec
          CryptoGames.LibsignalSession.TripleRatchet.fromSessionState s).1 =
          .ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
                CryptoGames.LibsignalSession.maxForwardJumps⟩,
               s.pqRatchetState, s.localIdentity, rem⟩ := by
      intro s rem hrem
      cases s; dsimp only at hrem; subst hrem; rfl
    exact h nat21GA5.session nat21IdB hrem5
  have htr_eq : cliProtocolOps.trExtract sd false = .ok tr := htr_false.trans htr_eval
  have hrem_ok : decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf, tr]
    rw [hrem5]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize nat21IdB
  have hsame : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      nat21GA5.session.localIdentity lName tr.remoteIdentityKey rName = false := by
    have h := isSameAccountBool_validPair hpair .A nat21GA5.session.localIdentity tr.remoteIdentityKey
    simpa [lName, rName, LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty] using h
  have hself_false : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
      sd lName rName = false := by
    unfold LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
    rw [hloc_ok, hrem_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hrem_ok, hsame]
  have htr_rc_eq : tr.ratchet.receiverChains = nat21GA5.session.receiverChains := rfl
  have htr_sc_eq : tr.ratchet.senderChain = some nat21Sc5 := hsc5
  have htr_rc5 : tr.ratchet.receiverChains.length = 5 := by
    rw [htr_rc_eq, hrcs5]; rfl
  have htr_miss : ∀ rc ∈ tr.ratchet.receiverChains,
      rc.senderRatchetKey ≠ nat21InnerSm6.senderRatchetKey := by
    rw [htr_rc_eq]; exact nat21_ek5_not_in_chains
  have hfind_none : tr.ratchet.findReceiverChainKey nat21InnerSm6.senderRatchetKey = .ok none := by
    unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey
    unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex
    rw [nat21_findIdx_none htr_miss]
  obtain ⟨rk1, recvCk, hrecv_idx, hcc1⟩ :=
    nat21_createChain_ok tr.ratchet.rootKey nat21Sc5.ratchetKey.privateKey
  have hchains_ok : ∀ (rk2 : BitVec 256) (scNew : CryptoGames.LibsignalSession.SenderChain)
      (pCtr : BitVec 32),
      CryptoVerification.SessionModel.ChainsOk
        { tr.ratchet with rootKey := rk2, senderChain := some scNew, previousCounter := pCtr } := by
    intro rk2 scNew pCtr rc hrc
    dsimp only at hrc
    rw [htr_rc_eq, hrcs5] at hrc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, fun _ h => nomatch h⟩
  have htd_dom : Bug21TryDecryptDom realCrypto.F nat21ProtocolOps sd nat21InnerSm6 .whisper
      rName lName (keyToBytes32 0#256) := by
    refine ⟨by omega, by omega, hrem_ne, by dsimp [rName]; decide,
      by simp [keyToBytes32],
      ⟨nat21GA5.session.localIdentity, hloc_ok⟩, ⟨tr.remoteIdentityKey, hrem_ok⟩,
      ⟨nat21GA5.session.receiverChains, rfl⟩,
      tr, by rw [hself_false]; exact htr_eq, htr_rc5, hfind_none,
      nat21Sc5, htr_sc_eq, keyToBytes32 rk1, recvCk, hcc1, ?_⟩
    intro h32
    let clamped := clampScalar ⟨(keyToBytes32 0#256).take 32, h32⟩
    let newPriv : PrivateKey := ⟨clamped⟩
    obtain ⟨rk2, sendCk, _, hcc2⟩ := nat21_createChain_ok rk1 newPriv
    refine ⟨keyToBytes32 rk2, sendCk, hcc2,
      hchains_ok _ _ _, by dsimp only; decide, trivial, trivial, ?_⟩
    exact nat21_consumeMk_panic realCrypto.F nat21InnerSm6.senderRatchetKey recvCk _
      hrecv_idx htr_miss
  have hdec_dom : Bug21DecryptDom realCrypto.F nat21ProtocolOps cliStoresSpqrOps
      fs0.entries nat21InnerSm6 rName rDev lName [] (keyToBytes32 0#256) :=
    ⟨by dsimp [rName]; decide,
     ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) hvB [] nofun,
     hdeser, sd, hload_s, hcb.1, hcb.2.1, hcb.2.2.1, hsd_ver, htd_dom⟩
  refine ⟨?_, ?_⟩
  · unfold cliRunDom; dsimp only [nat21Hops, wireWhisper]
    rw [hst_ev.1]
    exact ⟨hdvr.1 [] nofun, fun sm' hsm' =>
      Except.ok.inj (nat21Msg6_tryFrom_ok.symm.trans hsm') ▸ hdec_dom⟩
  · unfold cliRunEval; dsimp only [nat21Hops, wireWhisper]
    rw [hst_ev.1]; simp only [nat21Msg6_tryFrom_ok]

private theorem nat21_decPhys_le (n : Nat) :
    bug21DecPhys nat21ProtocolOps cliStoresSpqrOps ≤ nat21Hops.hrmPhys n := by
  have h1 : bug21DecPhys nat21ProtocolOps cliStoresSpqrOps ≤
      ratchetPhys nat21ProtocolOps cliStoresSpqrOps n := by
    dsimp only [bug21DecPhys, bug21TdPhys, ratchetPhys, SMALL_POOL_ENTRY_PHYS, mallocPhysCost,
      nat21ProtocolOps, cliProtocolOps,
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_PHYS_POT_MAX,
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_PHYS_RESERVE,
      VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD, Arm64.Process.pageAlignUp]
    generalize cliStoresSpqrOps.sessPollPhys = sp
    generalize cliStoresSpqrOps.pollPhys = pp
    generalize cliStoresSpqrOps.otrPhys n = op
    generalize LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_PHYS = cmkP
    generalize LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_PHYS = spqrP
    have hmax : cmkP + spqrP + 7 * 5500000 + 5500000 + n ≤
        Nat.max op (cmkP + spqrP + 7 * 5500000 + 5500000 + n) := Nat.le_max_right _ _
    simp only [Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte,
      show Nat.min 1081344 132224 = 132224 by decide,
      show Nat.min 1081344 132656 = 132656 by decide,
      show Nat.min 1081344 132608 = 132608 by decide] at *
    omega
  exact Nat.le_trans h1 (Nat.le_max_right _ _)

private theorem nat21_decSlots_le (n : Nat) :
    bug21DecSlots nat21ProtocolOps cliStoresSpqrOps ≤ nat21Hops.hrmSlots n := by
  have h1 : bug21DecSlots nat21ProtocolOps cliStoresSpqrOps ≤
      ratchetSlots nat21ProtocolOps cliStoresSpqrOps n := by
    dsimp only [bug21DecSlots, bug21TdSlots, ratchetSlots, SMALL_POOL_ENTRY_SLOTS, mallocSlotsCost,
      nat21ProtocolOps, cliProtocolOps,
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_SLOTS_WARMUP,
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_SLOTS_RESERVE,
      VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD]
    generalize cliStoresSpqrOps.sessPollSlots = ss
    generalize cliStoresSpqrOps.pollSlots = ps
    generalize cliStoresSpqrOps.otrSlots n = os
    have hmax :
        LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_SLOTS +
          LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_SLOTS +
          7 * 896 + 320 ≤
        Nat.max os
          (LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_SLOTS +
            LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_SLOTS +
            7 * 896 + 320) := Nat.le_max_right _ _
    simp only [Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte] at *
    omega
  exact Nat.le_trans h1 (Nat.le_max_right _ _)

private theorem nat21_decStack_le {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} (m : VerifiedLibraries.Mallocng.MallocngIface onExit pl) :
    bug21DecStack m nat21ProtocolOps cliStoresSpqrOps ≤ nat21Hops.hrmStack := by
  have h1 : bug21DecStack m nat21ProtocolOps cliStoresSpqrOps ≤
      ratchetStack m.mallocStackNeed m.freeStackNeed nat21ProtocolOps cliStoresSpqrOps := by
    unfold bug21DecStack bug21TdStack ratchetStack
    simp only [Nat.max_def]
    split_ifs <;> omega
  exact Nat.le_trans h1 (hrmStack_bounds m nat21ProtocolOps cliStoresSpqrOps).2.2

/-! ## 2. Whole-Process Execution & Refutation (`theorem disproof`) -/

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhBinaryCorrect`
(`BinaryRefinementRefuted`) on `Natural/Bug21`'s stock-linked mutant ELF. -/
theorem disproof_proof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug21_parse_ok
  let cmd : Cmd := .recv (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs nat21RecvInp)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  obtain ⟨hrun_dom, hrun_ev⟩ := nat21_recv_run_ok
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hEqInp : pqRecvInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) nat21StA5 (wireWhisper :: nat21Msg6) 0#256 =
      nat21RecvInp :=
    pqRecvInputsFor_partyAddress realPEParams nat21StA5 (wireWhisper :: nat21Msg6) 0#256
  have hargv_eq : nat21RecvInp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ nat21RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack nat21RecvInp.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr nat21_stA5_in_domain
  have hdirs : ∀ d ∈ nat21RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [← hEqInp]
    exact pqInputs_dirs_loadable realPEParams nat21StA5 cmd [] (keyToBytes32 0#256)
      (wireWhisper :: nat21Msg6) (by simp [cmd])
  have hfiles : ∀ f ∈ nat21RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    rw [← hEqInp]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (extra := []) (by intro _ h; cases h)
      (coins := keyToBytes32 0#256)
      (by rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide)
      (wireWhisper :: nat21Msg6)
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 0#256)) := by
    dsimp only [fs0]; rw [← hEqInp]
    exact pqInputsFor_coins_entry realPEParams hpair nat21StA5 cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 0#256) (wireWhisper :: nat21Msg6)
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let hplStart := cliStartupPlacement_of_full bug21FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug21FullPlacement
  let hplMut : MutantCliStartupPlacement bug21Pl 0x241aa0#64 :=
    { startup := bug21FullPlacement.startup, mallocng := bug21FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug21FullPlacement.entry_eq,
      entry_ge_mmap_min := bug21FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug21FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug21FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug21FullPlacement.dereg_frame_zero,
      init_arr0 := bug21FullPlacement.init_arr0, init_arr1 := bug21FullPlacement.init_arr1,
      init_arr2 := bug21FullPlacement.init_arr2, fini_arr0 := bug21FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug21FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug21FullPlacement.wire
  have hfmt_load : bug21LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug21Pl :=
    nonProtocol_to_cliRuntimeFmt bug21_nonProtocol_loaded_ok
  have hprotSub := protocolCoreSubCtxs_of_full bug21_protocolFull_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := nat21RecvInp) (o := .aborted)
    (finalOut := []) (finalEntries := fs0.entries)
    hplMut bug21TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug21_carve_static hparse hl)
    (nonProtocol_to_core bug21_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug21_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug21_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_whisper_aborted hparse nat21StA5 nat21_stA5_in_domain
      nat21Msg6 nat21Msg6_lt_pow32 nat21Msg6_le_stdinCap 0#256 hrun_res.2
      nat21_expected_ne_aborted
  · let Q0 : Outcome → Prop := (· = .aborted)
    let onExit := fun out => ∃ o, Q0 o ∧ CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug21Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp nat21RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug21LoadedCtx ∗ emp) s0.sp nat21RecvInp
      0x200040#64 0x241aa0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug21Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug21Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug21LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug21Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug21_nonProtocol_loaded_ok
    have hprot : mainCtx ⊢ LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.ProtocolFullLoadedCtx bug21Pl :=
      Entails.trans hload_proj bug21_protocolFull_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug21Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ ptsToU8 (bug21Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug21Pl mainCtx m realCrypto.F realPqxdhPrims.K nat21ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        hplStart hplFmt hrt hwire {} {} bug21TlsLayout rfl bug21_nonProtocol_loaded_ok
        hprotSub
        (protocolFullLoadedCtx_to_codecsCore bug21_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_session bug21_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_pqxdhCanon bug21_protocolFull_loaded_ok)
        bug21_edwardsTorsionFree_ok
        (protocolFullLoadedCtx_to_ratchetPqxdh bug21_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_setSessionState bug21_protocolFull_loaded_ok)
        (protocolFullLoadedCtx_to_findRecvChain bug21_protocolFull_loaded_ok)
        bug21_ratchetPanicLoc_loaded_ok
        hfmt_load
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug21FullPlacement hrt
            nat21RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug21FullPlacement hrt
            nat21RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug21FullPlacement.protocolFull.core
      (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hprot) (protocolFullLoadedCtx_to_allocDrop hprot)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug21_nonProtocol_loaded_ok hprotSub.core)
    let ext : CliExternalSubsystemDeps onExit bug21Pl mainCtx m realCrypto.F realPqxdhPrims.K
        nat21ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug21_nonProtocol_loaded_ok hprotSub.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug21FullPlacement hrt nat21RecvInp Q0
          s0.sp γ lseFlag hnp
          (fun _ => protocolFullLoadedCtx_to_crypto hprot)
          (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot)
          hlse mainCtx_to_maxLogOff hm_ctx fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
            ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
            macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
            haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
                pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
                serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                bug21FullPlacement.protocolFull.core hrt
                (protocolFullLoadedCtx_to_core hprot) (protocolFullLoadedCtx_to_crypto hprot)
                (protocolFullLoadedCtx_to_codecs hprot) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol bug21FullPlacement nat21RecvInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol bug21FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol bug21FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug21FullPlacement hrt
          nat21RecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => protocolFullLoadedCtx_to_crypto hprot)
          (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug21FullPlacement bug21TlsLayout nat21RecvInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug21_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug21_nonProtocol_loaded_ok hfmt_load hprotSub.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart hprotSub.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug21_nonProtocol_loaded_ok hprotSub.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug21_nonProtocol_loaded_ok hprotSub.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub
          (protocolFullLoadedCtx_to_sessionSerialize bug21_protocolFull_loaded_ok)
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug21_nonProtocol_loaded_ok hprotSub
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug21FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug21_cliStoresDirPut_ok) hm_ctx
      bug21FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    have htd_ctx : mainCtx ⊢ Bug21TryDecryptCtx bug21Pl :=
      Entails.trans hload_proj bug21_td_ctx_ok
    have hpool := ratchetSmallPool_withFrame
      (ratchetSmallPool_of_ratchetDecrypt bug21FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        bug21TdPlacement.hrm (b21_ctx_rd htd_ctx) ext.runtimeCtx hm_ctx)
      (cliShaHwStorageInv bug21Pl)
    have hrm : CliHrmContracts onExit bug21Pl mainCtx m nat21Hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat21Hops] at h; simp only [and_false, false_and] at h)
        decrypt_prekey_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat21Hops] at h; simp only [and_false, false_and] at h)
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h => by
              dsimp only [nat21Hops] at h; simp only [and_false, false_and] at h)
        decrypt_signal_ok := fun sr smP rP lP sP iP np dqSm dqR dqL dqFs dqTp ent sm smA
            rn rd ln ld chIo chIp chS tp' pa sa =>
          bug21_decrypt_signal_ok m hpool realCrypto.F realPqxdhPrims.K nat21ProtocolOps
            cliStoresSpqrOps nat21Hops (CliAbortRunEnv abortTidEnv) (CliAbortPre abortTidEnv)
            bug21TdPlacement bug21_td_atom_eq htd_ctx ext.runtimeCtx hm_ctx ext.protocol hs
            (fun entries' => by
              dsimp only [CliAbortRunEnv, CliAbortPre, CliAbortTidEnv]
              exact Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
                (sepExists_intro
                  (fun curEntries => abortTidEnv ∗ stdoutStream [] ∗ fsEntries .full curEntries)
                  entries'))
            rfl rfl nat21_decPhys_le nat21_decSlots_le (nat21_decStack_le m)
            sr smP rP lP sP iP np dqSm dqR dqL dqFs dqTp ent sm smA
            rn rd ln ld chIo chIp chS tp' pa sa }
    have hmain_deps : MainCalleeDeps onExit bug21Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom nat21Hops))
        (cliRunEval nat21Hops) (cliRunPhys nat21ProtocolOps nat21Hops)
        (cliRunSlots nat21ProtocolOps nat21Hops) (cliRunStack m nat21ProtocolOps nat21Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m nat21ProtocolOps nat21Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let origStdin : List (BitVec 8) := wireWhisper :: nat21Msg6
    let pairs := transparentArgvPairs (cliInputs0 nat21RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom nat21Hops) (cliRunEval nat21Hops)
        (cliRunPhys nat21ProtocolOps nat21Hops) (cliRunSlots nat21ProtocolOps nat21Hops)
        (cliRunStack m nat21ProtocolOps nat21Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 0#256)) origStdin [] (2 ^ 30) 130800,
      true, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 0#256)) origStdin []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + nat21ProtocolOps.callStack + nat21HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : nat21Hops.hrmStack = nat21HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length nat21RecvInp, hargv_eq]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd nat21RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length nat21RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le nat21ProtocolOps cliStoresSpqrOps nat21HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le origStdin.length
      have hsa_ok := mainValidSlots_default_le nat21ProtocolOps cliStoresSpqrOps nat21HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le origStdin.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          (keyToBytes32 0#256).length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) →
          cliRunDom nat21Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin) (keyToBytes32 0#256) ∧
          (∀ st'' out, cliRunEval nat21Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin) (keyToBytes32 0#256) =
              .ok (st'', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st'') := by
        intro pn pd had _ _ _
        have heq := Option.some.inj (hparse_v.symm.trans had)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨hrun_dom, fun _ _ hok => ?_⟩
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin = origStdin from rfl,
          hrun_ev] at hok
        cases hok
      have hcap : (keyToBytes32 0#256).length ≤ FILE_CAP := by
        rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v, origStdin]
        have h1 := nat21Msg6_le_stdinCap
        have h2 : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := by decide
        have h3 : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = 1048576 := by decide
        exact decide_eq_true (by omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hab_al : (if true then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if (keyToBytes32 0#256).length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) ∧
                (cliRunEval nat21Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin)
                  (keyToBytes32 0#256)).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]; dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin = origStdin from rfl,
          hrun_ev]
        simp only [hcap, hwin, hnover, LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
          ↓reduceIte]
        exact pure_sepConj_intro_left rfl Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug21Pl 1#64 0 ∗
          AtomSep.stdinStream origStdin ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug21Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug21Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug21Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug21Pl 1#64 0 ∗
            AtomSep.stdinStream origStdin ∗ CliHwStorageInv bug21Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ _ _ _ _
      have hcap : (keyToBytes32 0#256).length ≤ FILE_CAP := by
        rw [show (keyToBytes32 0#256).length = 32 from rfl]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v origStdin = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v, origStdin]
        have h1 := nat21Msg6_le_stdinCap
        have h2 : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := by decide
        have h3 : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = 1048576 := by decide
        exact decide_eq_true (by omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := by
        simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v origStdin = origStdin from rfl,
        hrun_ev]
      dsimp only
      exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

end BugInjection.Proofs.Computational.Natural.Bug21
