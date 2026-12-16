/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.HkdfSalt
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers
import LibsignalBinary.Proofs.Crypto.MlKem.Incremental768
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.RatchetKeys3
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.KdfAuth
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase
import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.ChainFromVn
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.Spqr.MsgSerialize
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e

/-!
# Top-Level `CliSpqrSendExtDeps` & `CliSpqrSendPanicExtDeps` Assembly (`Cli.LinkExtSpqrSend`)

Assembles `cliSpqrSendExtDeps_holds` and `cliSpqrSendPanicExtDeps_holds` (`0` `sorry`) directly over
`LibsignalCliStaticLoaded` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac Entails GName Reaches Reaches_ptsTo_va_bound SepPersistent SepProp
  StackBelow emp pers_and_eq_sepConj ptsTo ptsToU8 ptsToU64 ptsToUninit pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepAnd_intro sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost)
open CryptoGames.HKDF (Salt)
open CryptoGames.HMAC (hmacWith)
open CryptoGames.LibsignalSession (ChainKey IdentityKey MessageKeyGenerator PublicKey SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (Chain spqrHkdfWith)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_protocolFull libsignalCliStaticLoaded_to_wire)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (CliPanicLocContracts PANIC_HOOK_STACK)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_mlkem)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Sha256HwStorageInv compress256Spec
  sha256StateAt sha256StateBytes)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv compress512Spec sha512StateAt)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (EncodeTagOpt hmacPhysCost hmacSlotsCost
  hmacTagOutLen libcruxHmacSha256VecSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (MlKemLoadedCtx mlkemLoadedCtx_inc768)
open LibsignalBinary.Proofs.Crypto.MlKem.Incremental768 (incremental768LoadedCtx_encaps1
  incremental768LoadedCtx_fromSeed)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768 (mlkem768_encaps1_call_stuck
  mlkem768_from_seed_call_stuck)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (sha256CompressState_eq_spqrSha256Compress)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (x25519Pubkey_eq_edBasepoint)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx
  ProtocolMkgGenCtx protocolRatchetPqxdhCtx_to_ckMsgKeys protocolRatchetPqxdhCtx_to_ckNext
  protocolRatchetPqxdhCtx_to_mkgGen)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolFullLoadedCtx_to_allocDrop
  protocolFullLoadedCtx_to_codecs protocolFullLoadedCtx_to_codecsCoreNoTryFrom
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_ratchetPqxdh)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (ProtocolExtCrypto sha256CompressBlocksCallSpec
  sha512CompressBlocksCallSpec shaStateBytes x25519PublicFromStaticCallSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (chain_key_message_keys_sym_of_ctx_ok
  chain_key_next_chain_key_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (message_key_gen_generate_keys_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn extLibcruxHmacSym)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (spqrLoaded_to_kdfAuthCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (libcruxHmacSha256CallSpec)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KdfConcat (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (SpqrKdfAuthExtDeps hkdf_to_slice_chain_ok
  slice_concat2_chain_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (vecDequeGrowPhysCost)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainFromVn (chainFromVnPhysCost chainFromVnSlotsCost chainFromVnSpec)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochPhysCost chainAddEpochSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (chainSendKeyExcept chainSendKeyPhysCost
  chainSendKeySlotsCost)
open LibsignalBinary.Proofs.Spqr.MsgSerialize (spqrMessageSerializeSpec)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (opt_req_le_max_of_phys_avail)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliMkMallocngGib2OnExit
  cliMkMallocngGib2RawOnExit cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (chainAddEpochCallSpec chainFromPbSpec
  chainFromVnCallSpec chainIntoPbSpec chainSendKeyCallSpec messageSerializeCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (chainKeyMessageKeysSym chainKeyNextChainKeySym
  messageKeyGenGenerateKeysSym signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendExtDeps MkgGenerator OtrValidAddrs
  SignalMessageBuilder chainKeyMessageKeysCallSpec chainKeyNextChainKeyCallSpec
  messageKeyGenGenerateKeysCallSpec signalMessageNewCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps chainKeyNextChainKeyPanicSpec
  chainSendKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliCallocStack cliHookStack cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (chain_send_key_panic_loc_ok
  ck_next_chain_key_panic_loc_of_ctx_ok)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (cliMlkemPkSlicePlacement_of_full
  cliRuntimeFmtPlacement_of_full noMlKem_to_cliRuntimeFmt nonProtocol_to_cliMlkemPkSlice)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (protocolExtWire_of_loaded)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliSpqrPanicPlacement_of_full cliStartupPlacement_of_full
  cli_calloc_gib2_10908_of_nonProtocolNoMlKem cli_memcpy_uninit_of_nonProtocol
  cli_memcpy_uninit_of_nonProtocolNoMlKem cli_memmove_of_nonProtocolNoMlKem
  cli_memset_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocolNoMlKem
  libsignalCliStaticLoaded_to_nonProtocol noMlKem_to_cliSpqrPanicRo noMlKem_to_cryptoSym
  noMlKem_to_curve25519 noMlKem_to_protocolRatchetPanicCoreRo noMlKem_to_runtime noMlKem_to_spqrExtRo
  noMlKem_to_spqrFull nonProtocol_to_cryptoFull nonProtocol_to_noMlKem
  protocolRatchetPanicPlacement_of_full staticLoaded_to_runtime)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_aes256_cbc_encrypt_of_nonProtocolNoMlKem
  cli_getauxval_hwcap_callee_emp_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt (cli_spqr_fmt_inner_err_bounded_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliGib2_heap_le_max_onExit
  cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem cli_decode_varint_slow_gib2_ok)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (CliMlkemPkSliceCtx
  cli_spqr_header_sent_send_ek_chunk_reloc_of_nonProtocolNoMlKem
  cli_spqr_poly_encode_bytes_of_nonProtocolNoMlKem cli_spqr_poly_next_chunk_of_nonProtocolNoMlKem
  cli_spqr_single_chunk_of_nonProtocolNoMlKem cliSpqrSendArmsExtraDeps_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e (chainOwn_eq chainPBOwn_eq chainResultOwn_eq
  cli_spqr_send_decode_state_of_nonProtocolNoMlKem cli_spqr_states_from_pb_of_nonProtocolNoMlKem
  cli_spqr_states_into_pb_of_nonProtocolNoMlKem messageOwn_eq sendKeyResultOwn_eq spqrByteVecOwn_eq
  versionNegotiationPBOwn_eq)

/-! ## 1. Shared Pure & Cryptographic Helpers -/

private theorem conseqId {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {spec spec' : AtomSep.AbiSpec} (h : AbiCallOk onExit pc ctx spec)
    (hs : spec.stackNeed ≤ spec'.stackNeed := by exact Nat.le_refl _)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb := by intros; exact Entails.rfl)
    (hpost : ∀ rb rv, spec.post rb rv ⊢ spec'.post rb rv := by intros; exact Entails.rfl) :
    AbiCallOk onExit pc ctx spec' :=
  AbiCallOk.conseq hs hpre hpost h

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]; exact sepAnd_intro h Entails.rfl

private theorem reaches_false_of_byteVec_ge60 {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {pc vecPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hge : ¬ bs.length < 2 ^ 60) :
    Reaches onExit pc (SpqrByteVecOwn block vecPtr dq bs ∗ R) Q := by
  unfold SpqrByteVecOwn; sym_open_inv as ⟨cap, _, _, _, _, _, _⟩
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches_ptsTo_va_bound (bs := bs) (fun h => hge (by simp [h]))
      fun hva => False.elim (hge (by unfold USER_VA_LIMIT at hva; omega)))

private theorem trunc32_and1_of_trunc8_eq1 {w : BitVec 64} (h : w.truncate 8 = 1#8) :
    (w.truncate 32 &&& 1#32) = 1#32 := by
  have hm : w.toNat % 256 = 1 := by
    simpa [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem hmacWith_take32_length
    (F : CryptoGames.HMAC.ShaState → List (BitVec 8) → CryptoGames.HMAC.ShaState)
    (key data : List (BitVec 8)) : ((hmacWith F key data).take 32).length = 32 := by
  rw [List.length_take, CryptoVerification.LibsignalSpqrV1.length_hmacWith F key data]; rfl

set_option hygiene false in
local macro "ck_mk_cb" onExit:term:max m:term:max : term =>
  `(∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
      AbiCallOk $onExit (pl.symAddr chainKeyMessageKeysSym) ctx
        (chainKeyMessageKeysCallSpec realCrypto.F ($m).Heap ($m).Block ckPtr sretPtr dqCk ck pa sa
          cliSpqrSendBudgets.ckMessageKeysStack))

set_option hygiene false in
local macro "mkg_gen_cb" onExit:term:max m:term:max gen:term:max : term =>
  `(∀ (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt) (pa sa : Nat),
      AbiCallOk $onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
        (messageKeyGenGenerateKeysCallSpec realCrypto.F ($m).Heap ($m).Block mkgPtr optKeyPtr sretPtr
          mkg salt pa sa cliSpqrSendBudgets.mkgGenerateKeysStack $gen))

set_option hygiene false in
local macro "ck_next_cb" onExit:term:max m:term:max : term =>
  `(∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
      AbiCallOk $onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyCallSpec realCrypto.F ($m).Heap ckPtr sretPtr dqCk ck pa sa
          cliSpqrSendBudgets.ckNextChainKeyStack))

set_option hygiene false in
local macro "sm_new_cb" onExit:term:max m:term:max build:term:max : term =>
  `(∀ (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
        sretPtr : BitVec 64) (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8)
      (macKey : BitVec 256) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
      (srk : PublicKey) (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
      (localIk remoteIk : IdentityKey) (pa sa : Nat),
      OtrValidAddrs ($m).Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn →
      AbiCallOk $onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpec realCrypto.F ($m).Heap ($m).Block macKeyPtr localAddrOptPtr
          remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt
          dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
          localIk remoteIk pa sa (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
          (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
          cliSpqrSendBudgets.signalMsgNewStack $build))

set_option hygiene false in
local macro "ck_next_panic_cb" onExit:term:max m:term:max : term =>
  `(∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
      AbiCallOk $onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec ($m).Heap ckPtr sretPtr dqCk ck abortPre pa sa
          cliSpqrSendBudgets.ckNextChainKeyStack))

set_option hygiene false in
local macro "mGib2OE" : term =>
  `(cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ)

set_option hygiene false in
local macro "mGib2" : term =>
  `(cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ)

set_option hygiene false in
local macro "qExit" : term =>
  `(fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out)

section OnExitPoly
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}

section OnExitNoRt
variable (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
include hstat

theorem cli_sha256_compress_of_nonProtocolNoMlKem
    (hm : ctx ⊢ (mGib2OE).Ctx) (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : CryptoGames.HMAC.ShaState) (n : Nat) (bs : List (BitVec 8)) :
    let m := mGib2OE
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec realCrypto.F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs) := by
  intro m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have hhwcap := cli_getauxval_hwcap_callee_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm
  refine abiCallOk_frame_conseq
    ((cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa ∗
      Sha512HwStorageInv pl)
    (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n (noMlKem_to_cryptoSym hstat) (by decide) hhwcap)
    (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes,
      shaStateBytes, m, cliMkMallocngGib2OnExit, mallocngWithFrame, cliShaHwStorageInv]
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ =>
      (pure_sepConj_intro_left (⟨hx0, hx1, hx2, hlen⟩ : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧
        rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n) Entails.rfl).trans (by sep_perm)
  · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes,
      shaStateBytes, m, cliMkMallocngGib2OnExit, mallocngWithFrame, cliShaHwStorageInv, realCrypto]
    rw [sha256CompressState_eq_spqrSha256Compress]; sep_perm

set_option maxRecDepth 4000 in
theorem cliProtocolExtCrypto_of_nonProtocolNoMlKem (hm : ctx ⊢ (mGib2OE).Ctx) :
    let m := mGib2OE
    ProtocolExtCrypto onExit pl ctx m.Heap realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps := by
  intro m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have hc25519 := noMlKem_to_curve25519 hstat
  have hmc := cli_memcpy_uninit_of_nonProtocolNoMlKem (onExit := onExit) hfull hstat
  have hhwcap := cli_getauxval_hwcap_callee_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm
  refine
    { decaps_len := cf.mlkem.kyber1024_decaps_len_32
      sha256_compress_ok := cli_sha256_compress_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm
      sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs => ?_
      x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk =>
        conseqId (cf.curve25519.x25519_dh_ok (by decide : 1808 ≤ 4096) skPtr pkPtr sretPtr dqSk dqPk sk pk hc25519)
      x25519_pub_from_static_ok := fun sretPtr skPtr dqSk skBs => ?_
      x25519_shared_drop_ok := fun ptr bs => conseqId (cf.curve25519.x25519_shared_drop_ok 512 ptr bs hc25519)
      x25519_static_drop_ok := fun ptr bs => conseqId (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519)
      mont_to_ed_ok := fun uPtr sretPtr dq u sign =>
        conseqId (cf.curve25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dq u sign hc25519)
      ed_torsion_free_ok := fun ptPtr dq pt P hplTf hctxTf =>
        conseqId (cf.curve25519.ed_torsion_free_ok (by decide : 4848 ≤ 8192) ptPtr dq pt P hplTf hc25519 hctxTf hmc)
      ed_compress_ok := fun ptPtr sretPtr dq pt P =>
        conseqId (cf.curve25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt P hc25519)
      ed_neg_ok := fun ptPtr sretPtr pt P => conseqId (cf.curve25519.ed_neg_ok 2048 ptPtr sretPtr pt P hc25519)
      ed_dsmb_ok := fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b =>
        conseqId (cf.curve25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b hc25519 hmc)
      scalar_mod_ok := fun inPtr sretPtr a =>
        conseqId (cf.curve25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519)
      scalar_wide_ok := fun inPtr sretPtr dq a =>
        conseqId (cf.curve25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519) }
  · by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs = Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      refine abiCallOk_frame_conseq
        ((cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa ∗
          Sha256HwStorageInv pl)
        (cf.sym.compress512_ok stPtr blkPtr dqBlk st bs n (noMlKem_to_cryptoSym hstat) (by decide) hhwcap)
        (by decide : 304 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          Crypto.Sha2.Compress512.sha512StateBytes, Protocol.DefsSpecsCrypto.sha512StateBytes,
          m, cliMkMallocngGib2OnExit, mallocngWithFrame, cliShaHwStorageInv]
        exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ =>
          (pure_sepConj_intro_left (⟨hx0, hx1, hx2, hl⟩ : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧
            rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n) Entails.rfl).trans (by sep_perm)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          Crypto.Sha2.Compress512.sha512StateBytes, Protocol.DefsSpecsCrypto.sha512StateBytes,
          m, cliMkMallocngGib2OnExit, mallocngWithFrame, cliShaHwStorageInv]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [sha512CompressBlocksCallSpec]
      sym_open_inv as ⟨_, _, _, _, _, hl, _, _, _⟩
      exact False.elim (hlen hl)
  · have hpk := AbiCallOk.mono_ctx hc25519 ((cf.curve25519.montgomery (onExit := onExit)
      (ctx := Crypto.Curve25519.Top.Curve25519LoadedCtx pl) Entails.rfl).sym_x25519_pk_from_static_ok
      sretPtr skPtr dqSk skBs)
    refine conseqId hpk (hpost := fun _ _ => by
      dsimp only [x25519PublicKeyFromSecretSpec, x25519PublicFromStaticCallSpec]
      rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl)

theorem cli_ck_message_keys_of_noMlKem
    (hcrypto_ctx : ctx ⊢ ProtocolCryptoCtx pl) (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hm : ctx ⊢ (mGib2OE).Ctx) (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let m := mGib2OE
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec realCrypto.F m.Heap m.Block ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckMessageKeysStack) := by
  intro m; have hms : m.mallocStackNeed = 4880 := rfl
  exact conseqId (chain_key_message_keys_sym_of_ctx_ok m realCrypto.F ckPtr sretPtr dqCk ck pa sa
    cliSpqrSendBudgets.ckMessageKeysStack (by dsimp only [cliSpqrSendBudgets]; rw [hms]; decide)
    hfull.protocolFull.core hck_mk hcrypto_ctx (noMlKem_to_runtime hstat) hm
    (cliProtocolExtCrypto_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm)
    (cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat))

theorem cli_mkg_generate_keys_of_noMlKem
    (hcrypto_ctx : ctx ⊢ ProtocolCryptoCtx pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hm : ctx ⊢ (mGib2OE).Ctx) (mkgPtr optKeyPtr sretPtr : BitVec 64)
    (mkg : MessageKeyGenerator) (salt : Salt) (pa sa : Nat) :
    let m := mGib2OE
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec realCrypto.F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt pa sa
        cliSpqrSendBudgets.mkgGenerateKeysStack) := by
  intro m; have hfs : m.freeStackNeed = 1680 := rfl
  exact conseqId (message_key_gen_generate_keys_sym_of_ctx_ok m realCrypto.F mkgPtr optKeyPtr sretPtr mkg salt pa sa
    cliSpqrSendBudgets.mkgGenerateKeysStack (by dsimp only [cliSpqrSendBudgets]; rw [hfs]; decide)
    hfull.protocolFull.core hmkg hcrypto_ctx (noMlKem_to_runtime hstat) hm
    (cliProtocolExtCrypto_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm)
    (cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat))

theorem cli_ck_next_chain_key_of_noMlKem
    (hcrypto_ctx : ctx ⊢ ProtocolCryptoCtx pl) (hck_next : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hm : ctx ⊢ (mGib2OE).Ctx) (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let m := mGib2OE
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack) := by
  intro m
  exact conseqId (chain_key_next_chain_key_sym_of_ctx_ok realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
    cliSpqrSendBudgets.ckNextChainKeyStack (by dsimp only [cliSpqrSendBudgets]; decide)
    hfull.protocolFull.core hck_next hcrypto_ctx (noMlKem_to_runtime hstat)
    (cliProtocolExtCrypto_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm)
    (cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat))

end OnExitNoRt

private theorem cli_hmac_gib2_of_nonProtocolNoMlKem
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (mGib2OE).Ctx) (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) (pa sa : Nat) :
    let m := mGib2OE
    AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
      (libcruxHmacSha256CallSpec realCrypto.F m.Heap m.Block
        sretPtr keyPtr dataPtr dqKey dqData key data pa sa hmacPhysCost hmacSlotsCost 5152) := by
  intro m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl
  have hvec := cf.sym.libcrux_hmac_sha256_vec_ok m sretPtr keyPtr dqKey key dataPtr dqData data
    (some 32#64) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 (by decide) hrt.placement
    (noMlKem_to_cryptoSym hstat) (noMlKem_to_runtime hstat) hm
    (cli_calloc_gib2_10908_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm pa sa 4928 (Nat.le_refl _))
  change AbiCallOk onExit (pl.symAddr Crypto.Hmac.HmacHelpers.libcruxHmacSym) ctx _
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [libcruxHmacSha256CallSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8, hk32, hd32, hkb, hdb, hsr_al, hsr24, hpa, hsa⟩
  have hx2_nat : rb.x2.toNat = key.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide))]
  have hx4_nat : rb.x4.toNat = data.length := by
    rw [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))]
  refine Reaches.conseq ?_ (fun _ => ?_)
    (hvec rb 5152 hsp (by dsimp [libcruxHmacSha256VecSpec]; rw [hms, hfs]; decide))
  · dsimp only [libcruxHmacSha256VecSpec, Crypto.Hmac.HmacHelpers.libcruxHmacSha256Spec, EncodeTagOpt]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx2_nat, hk32, hkb, hx3, hx4_nat, hd32, hdb,
        ⟨trunc32_and1_of_trunc8_eq1 hx5, hx6⟩, hx8, hsr_al, hsr24, hpa, hsa⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [libcruxHmacSha256VecSpec, hmacTagOutLen, realCrypto]
    rw [sha256CompressState_eq_spqrSha256Compress]
    refine sepExists_elim fun outPtr => pure_sepConj_elim_left fun ⟨honz, _, _, hobnd⟩ => ?_
    let tagBs := (hmacWith CryptoVerification.LibsignalSpqrV1.sha256Compress key data).take 32
    have htag32 : tagBs.length = 32 := hmacWith_take32_length _ key data
    refine Entails.trans ?_ (sepExists_intro _ (pa - hmacPhysCost))
    refine Entails.trans ?_ (sepExists_intro _ (sa - hmacSlotsCost))
    refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
    have hpack :
        (ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
          ptsToU64 (sretPtr + 16#64) .full 32#64 ∗ ptsTo outPtr .full tagBs ∗
          ptsToUninit (outPtr + 32#64) 0 ∗ m.Block outPtr 32) ⊢
        SpqrByteVecOwn m.Block sretPtr .full tagBs := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ outPtr)
      simp only [htag32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self]
      exact pure_sepConj_intro_left ⟨hsr24, Nat.le_refl 32, by decide, honz, hobnd⟩ (by sep_perm)
    sep_rw [hpack]; sep_perm

private theorem cliSpqrChainExtDeps_of_nonProtocolNoMlKem
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (mGib2OE).Ctx) :
    ChainExtDeps onExit pl ctx realCrypto.F mGib2OE 4976 1440 4880 4960 1680 := by
  have hrt_ctx := noMlKem_to_runtime hstat
  have hms : (mGib2OE).mallocStackNeed = 4880 := rfl; have hfs : (mGib2OE).freeStackNeed = 1680 := rfl
  have hrs : Nat.max 64 (mGib2OE).reallocStackNeed = 4960 := rfl
  have hro := noMlKem_to_spqrExtRo hstat
  have hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx (noMlKem_to_spqrFull hstat) hro
  have hkdfDeps : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mGib2OE 4880 4928 1680 208 :=
    hms ▸ hfs ▸ cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  exact
    { ro_cst32 := hro.trans (by extract_loaded_ctx)
      ro_cst16_100 := hro.trans (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfDeps
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfDeps
      shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
      alloc_ok := fun pa sa => hms ▸ hrt.rust_alloc_ok mGib2OE pa sa hrt_ctx hm
      realloc_ok := fun ptr bs oldReq pa sa => hrs ▸ hrt.rust_realloc_ok mGib2OE ptr bs oldReq pa sa hrt_ctx hm
      dealloc_ok := fun ptr req pa sa => hfs ▸ hrt.rust_dealloc_block_ok mGib2OE ptr req pa sa hrt_ctx hm
      memcpy_ok := cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full
      memmove_ok := cli_memmove_of_nonProtocolNoMlKem hfull hstat .full }

/-! ## 2. `onExit`-Polymorphic `CliSpqrSendExtDeps` & `CliSpqrSendPanicExtDeps` Assemblers -/

section OnExitSend
variable (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
  {ctx : SepProp} [SepPersistent ctx] {allowOtr allowMlKem : Prop}
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hmlkem : allowMlKem → ctx ⊢ MlKemLoadedCtx pl)
include hrt hstat hmlkem

theorem cliSpqrSendExtDeps_of_coreNoMlKem
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hm : ctx ⊢ (mGib2OE).Ctx)
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator}
    (hck_mk : allowOtr → let m := mGib2OE; ck_mk_cb onExit m)
    (hmkg_gen : allowOtr → let m := mGib2OE; mkg_gen_cb onExit m mkgGen)
    (hck_next : allowOtr → let m := mGib2OE; ck_next_cb onExit m)
    (hsm_new : allowOtr → let m := mGib2OE; sm_new_cb onExit m smBuild) :
    let m := mGib2OE
    CliSpqrSendExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
      smBuild allowOtr mkgGen allowMlKem := by
  intro m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have spqr := spqr_full_satisfies hfull.spqrFull
  have hspqr := noMlKem_to_spqrFull hstat; have hro := noMlKem_to_spqrExtRo hstat
  have hrt_ctx := noMlKem_to_runtime hstat
  have hms : m.mallocStackNeed = 4880 := rfl; have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hkd := cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  have hchd := cliSpqrChainExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  exact
    { runtime := hrt
      crypto_pl := hfull.cryptoFull.sampleNtt
      ctx_max_log := hlog
      decode_state_ok := cli_spqr_send_decode_state_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm lseFlag hlse
      states_from_pb_ok := cli_spqr_states_from_pb_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm hrt
      states_into_pb_ok := cli_spqr_states_into_pb_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm hrt
      poly_next_chunk_ok := cli_spqr_poly_next_chunk_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
      header_sent_send_ek_chunk_ok :=
        cli_spqr_header_sent_send_ek_chunk_reloc_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
      ct1_recv_send_ek_chunk_ok :=
        cli_spqr_single_chunk_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
          spqr.ct1_recv_send_ek_chunk_ok (by dsimp [cliSpqrSendBudgets]; decide)
      ek_recv_ct1_sampled_send_ct1_chunk_ok :=
        cli_spqr_single_chunk_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
          spqr.ek_recv_ct1_sampled_send_ct1_chunk_ok (by dsimp [cliSpqrSendBudgets]; decide)
      ct2_sampled_send_ct2_chunk_ok :=
        cli_spqr_single_chunk_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
          spqr.ct2_sampled_send_ct2_chunk_ok (by dsimp [cliSpqrSendBudgets]; decide)
      auth_update_ok := fun selfPtr kPtr dqK auth ep k pa sa hrk hk =>
        spqr.auth_update_ok selfPtr kPtr dqK auth ep k pa sa
          cliSpqrSendBudgets.authUpdatePhys cliSpqrSendBudgets.authUpdateSlots
          cliSpqrSendBudgets.authUpdateStack hspqr hro hkd
          (by dsimp only [cliSpqrSendBudgets]; rw [hrk, hk])
          (by dsimp only [cliSpqrSendBudgets]; rw [hrk, hk])
          (by dsimp only [cliSpqrSendBudgets]; rw [hms, hfs]; decide)
      auth_mac_hdr_ok := fun selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa hhdr =>
        spqr.auth_mac_hdr_ok selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa
          cliSpqrSendBudgets.authMacHdrPhys cliSpqrSendBudgets.authMacHdrSlots
          cliSpqrSendBudgets.authMacHdrStack hspqr hro hkd
          (by dsimp only [cliSpqrSendBudgets]; rw [hhdr])
          (by dsimp only [cliSpqrSendBudgets]; rw [hhdr])
          (by dsimp only [cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun kP dP pa0 sa0 =>
            cli_hmac_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm sretPtr kP dP dqSelf .full auth.macKey _ pa0 sa0)
      poly_encode_bytes_ok := cli_spqr_poly_encode_bytes_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
      hkdf_to_vec_ok := fun saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo salt ikm info okmLen pa sa hokm =>
        spqr.hkdf_to_vec_ok saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo salt ikm info okmLen pa sa
          cliSpqrSendBudgets.hkdfToVecPhys cliSpqrSendBudgets.hkdfToVecSlots
          cliSpqrSendBudgets.hkdfToVecStack hspqr hro hkd
          (by dsimp only [optAllocPhysCost, cliSpqrSendBudgets, Spqr.StatesFromPbBase.optAllocPhysCost]
              have h64 : ¬(64 = 0) := by decide
              simp only [h64, ↓reduceIte]; split
              · decide
              · unfold mallocPhysCost MMAP_THRESHOLD
                simp only [show okmLen < 131052 by omega, show (64 : Nat) < 131052 by decide, ↓reduceIte]
                change Nat.min _ _ ≤ Nat.min _ _; rw [show Nat.min = min from rfl]; omega)
          (by rw [show cliSpqrSendBudgets.hkdfToVecSlots = 32 by decide]
              dsimp only [optAllocSlotsCost]; split
              · decide
              · unfold mallocSlotsCost MMAP_THRESHOLD; split <;> omega)
          (by dsimp only [cliSpqrSendBudgets]; decide)
      chain_from_pb_ok := fun pbPtr sretPtr pb pa sa =>
        conseqId (spqr.chain_from_pb_ok m pbPtr sretPtr pb pa sa m.freeStackNeed hspqr
            (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm))
          (hpre := fun _ => by dsimp only [chainFromPbSpec, Spqr.ChainFromPbAfterBase.chainFromPbSpec]; rw [chainPBOwn_eq]; exact Entails.rfl)
          (hpost := fun _ _ => by dsimp only [chainFromPbSpec, Spqr.ChainFromPbAfterBase.chainFromPbSpec]; rw [chainResultOwn_eq]; exact Entails.rfl)
      chain_into_pb_ok := fun selfPtr sretPtr ch pa sa =>
        conseqId (spqr.chain_into_pb_ok m selfPtr sretPtr ch pa sa m.mallocStackNeed m.freeStackNeed hspqr
            (hrt.rust_no_alloc_shim_ok hrt_ctx) (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
            (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm))
          (hpre := fun _ => by
            dsimp only [chainIntoPbSpec, Spqr.ChainIntoPbLoop.chainIntoPbSpec,
              Spqr.ChainDefs.optAllocPhysCost, Spqr.ChainDefs.optAllocSlotsCost,
              SpqrSendExtSpqrSpecs.optAllocPhysCost, SpqrSendExtSpqrSpecs.optAllocSlotsCost]
            rw [chainOwn_eq]; exact Entails.rfl)
          (hpost := fun _ _ => by
            dsimp only [chainIntoPbSpec, Spqr.ChainIntoPbLoop.chainIntoPbSpec,
              Spqr.ChainDefs.optAllocPhysCost, Spqr.ChainDefs.optAllocSlotsCost,
              SpqrSendExtSpqrSpecs.optAllocPhysCost, SpqrSendExtSpqrSpecs.optAllocSlotsCost]
            rw [chainPBOwn_eq]; exact Entails.rfl)
      chain_from_vn_ok := fun vnPtr sretPtr dqVn vn pa sa => by
        have hp_le : chainFromVnPhysCost vn ≤ chainNewPhysCost := by
          unfold chainFromVnPhysCost; split <;> [exact Nat.le_refl _; exact Nat.zero_le _]
        have hs_le : chainFromVnSlotsCost vn ≤ chainNewSlotsCost := by
          unfold chainFromVnSlotsCost; split <;> [exact Nat.le_refl _; exact Nat.zero_le _]
        exact conseqId (spqr.chain_from_vn_ok realCrypto.F m dqVn vnPtr sretPtr vn pa sa hspqr hchd)
          (by dsimp only [Spqr.Chain.chainFromVnCallSpec, chainFromVnSpec, chainFromVnCallSpec, cliSpqrSendBudgets]; decide)
          (fun _ => by
            dsimp only [chainFromVnCallSpec, Spqr.Chain.chainFromVnCallSpec, cliSpqrSendBudgets]
            rw [versionNegotiationPBOwn_eq]
            exact pure_sepConj_elim_left fun ⟨h0, h8, _, _, _, hs0, hp, hsl⟩ =>
              pure_sepConj_intro_left ⟨h0, h8, hs0, by omega, by omega⟩ (by sep_perm))
          (fun _ _ => by
            dsimp only [chainFromVnCallSpec, Spqr.Chain.chainFromVnCallSpec, chainFromVnSpec, cliSpqrSendBudgets]
            rw [chainResultOwn_eq, versionNegotiationPBOwn_eq]
            refine Entails.trans ?_ (sepExists_intro _ (pa - chainFromVnPhysCost vn))
            refine Entails.trans ?_ (sepExists_intro _ (sa - chainFromVnSlotsCost vn))
            exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm))
      chain_add_epoch_ok := fun selfPtr esPtr ch ch' es pa sa => by
        by_cases hnr : ch.nextRoot.length < 2 ^ 60
        · by_cases hes : es.secret.length < 2 ^ 60
          · intro rb cap hsp hneed
            refine Reaches.mono_pre
              (keep_pure (Entails.trans (by dsimp only [chainAddEpochCallSpec]; sep_cancel)
                (cliGib2_heap_le_max_onExit (onExit := onExit) (phdrAddr := phdrAddr) (phnum := phnum) hfull i sp0 γ pa sa)))
              (Reaches.pure_left fun hpa => ?_)
            refine Reaches.assert_pure
              (φ := Chain.addEpoch (spqrHkdfWith realCrypto.F) ch es = .ok ch' ∧
                chainAddEpochPhysCost ch.links.length ≤ pa)
              (by dsimp only [chainAddEpochCallSpec, cliSpqrSendBudgets]; sep_frame
                  exact ⟨hpure.2.2.1, hpure.2.2.2.2.2.2.2.2.1⟩)
              fun ⟨hadd, hphys⟩ => ?_
            have hcur_ne : ch.currentEpoch ≠ 0xffffffffffffffff#64 := fun h => by simp [Chain.addEpoch, h] at hadd
            have hep_eq : es.epoch = ch.currentEpoch + 1#64 := by
              by_contra h
              have hb : (es.epoch != ch.currentEpoch + 1#64) = true := bne_iff_ne.mpr h
              simp [Chain.addEpoch, hcur_ne, hb] at hadd
            have hgrow_max : 112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ := by
              have hv : Spqr.InitApiDefs.optAllocPhysCost (112 * rawVecGrowOneCap ch.links.length) ≤ pa := by
                dsimp only [chainAddEpochPhysCost, vecDequeGrowPhysCost, reallocPhysCost,
                  Spqr.InitApiDefs.optAllocPhysCost] at hphys ⊢
                split_ifs at hphys ⊢ <;> omega
              exact opt_req_le_max_of_phys_avail hv hpa
            exact (conseqId
              (spqr.chain_add_epoch_ok realCrypto.F m selfPtr esPtr ch es pa sa hspqr hchd (by decide))
              (by dsimp only [Spqr.ChainAddEpochPure.chainAddEpochSpec, chainAddEpochCallSpec, cliSpqrSendBudgets]; decide)
              (fun _ => by
                dsimp only [chainAddEpochCallSpec, Spqr.ChainAddEpochPure.chainAddEpochSpec, cliSpqrSendBudgets]
                rw [chainOwn_eq]
                exact pure_sepConj_elim_left fun ⟨h0, h1, _, _, _, _, _, _, hp, hsl⟩ =>
                  pure_sepConj_intro_left ⟨h0, h1, hcur_ne, hep_eq, hnr, hes, hgrow_max, hp, hsl⟩ Entails.rfl)
              (fun _ _ => by
                dsimp only [chainAddEpochCallSpec, Spqr.ChainAddEpochPure.chainAddEpochSpec, cliSpqrSendBudgets]
                refine pure_sepConj_elim_left fun hadd' => ?_
                rw [Except.ok.inj (hadd'.symm.trans hadd), chainOwn_eq]
                refine Entails.trans ?_ (sepExists_intro _ (pa - chainAddEpochPhysCost ch.links.length))
                refine Entails.trans ?_ (sepExists_intro _ (sa - chainAddEpochSlotsCost ch.links.length))
                exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))
              rb cap hsp hneed
          · apply AbiCallOk.of_exact_stack; intro _ _
            dsimp only [chainAddEpochCallSpec, SpqrSendDefs.EpochSecretOwn]
            rw [← spqrByteVecOwn_eq]
            exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_byteVec_ge60 hes)
        · apply AbiCallOk.of_exact_stack; intro _ _
          dsimp only [chainAddEpochCallSpec]; rw [← chainOwn_eq]
          sym_open_inv [Spqr.Defs.ChainOwn]
          exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
            (reaches_false_of_byteVec_ge60 (block := m.Block) (vecPtr := selfPtr + 0x20#64) (dq := .full) hnr)
      chain_send_key_ok := fun selfPtr sretPtr ch ch' ep res pa sa => by
        have hp_le : chainSendKeyPhysCost ch ep ≤ cliSpqrSendBudgets.chainSendKeyPhys := by
          unfold chainSendKeyPhysCost; dsimp only [cliSpqrSendBudgets]; split <;> [decide; (split <;> decide)]
        have hs_le : chainSendKeySlotsCost ch ep ≤ cliSpqrSendBudgets.chainSendKeySlots := by
          unfold chainSendKeySlotsCost; dsimp only [cliSpqrSendBudgets]; split <;> [decide; (split <;> decide)]
        intro rb cap hsp hneed
        refine Reaches.assert_pure
          (φ := match Chain.sendKey (spqrHkdfWith realCrypto.F) ch ep with
            | .ok (c1, out) => ch' = c1 ∧ res = .ok out
            | .error (.err e) => ch' = ch ∧ res = .error e
            | .error (.panic _) => False)
          (by dsimp only [chainSendKeyCallSpec]; sep_frame; exact hpure.2.2.2.1)
          fun hmatch => (conseqId
            (spqr.chain_send_key_nopanic_ok realCrypto.F m selfPtr sretPtr ch ep pa sa hspqr hchd)
            (by dsimp only [Spqr.Chain.chainSendKeyNoPanicSpec, Spqr.ChainSendPure.chainSendKeySpec,
                  chainSendKeyCallSpec, cliSpqrSendBudgets]; decide)
            (fun _ => by
              dsimp only [chainSendKeyCallSpec, Spqr.Chain.chainSendKeyNoPanicSpec]
              rw [chainOwn_eq]
              refine pure_sepConj_elim_left fun ⟨h0, h1, h8, hm0, _, _, _, hs0, hp, hsl⟩ => ?_
              have hnoP : !(ch.sendKey (spqrHkdfWith realCrypto.F) ep).isPanic = true := by
                cases hsk : Chain.sendKey (spqrHkdfWith realCrypto.F) ch ep with
                | ok _ => rfl
                | error ce => cases ce with | err _ => rfl | panic _ => rw [hsk] at hm0; exact False.elim hm0
              exact pure_sepConj_intro_left ⟨h0, h1, h8, hs0, hnoP, by omega, by omega⟩ (by sep_perm))
            (fun _ _ => by
              dsimp only [chainSendKeyCallSpec, Spqr.Chain.chainSendKeyNoPanicSpec,
                Spqr.ChainSendPure.chainSendKeySpec]
              cases chainSendKeyExcept realCrypto.F ch ep <;>
                (refine pure_sepConj_elim_left fun hsk => ?_
                 have hm' := hmatch; rw [hsk] at hm'; rcases hm' with ⟨hch_eq, rfl⟩
                 rw [hch_eq, chainOwn_eq, sendKeyResultOwn_eq]
                 refine Entails.trans ?_ (sepExists_intro _ (pa - chainSendKeyPhysCost ch ep))
                 refine Entails.trans ?_ (sepExists_intro _ (sa - chainSendKeySlotsCost ch ep))
                 exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)))
            rb cap hsp hneed
      message_serialize_ok := fun msgPtr sretPtr dqMsg msg index pa sa => by
        have hrs_max : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by rw [hrs]; decide
        exact conseqId
          (spqr.message_serialize_ok m msgPtr sretPtr dqMsg msg index pa sa m.mallocStackNeed m.reallocStackNeed hspqr
            (hrt.rust_no_alloc_shim_ok hrt_ctx) (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
            (fun oP cB oR a s => hrs_max ▸ hrt.rust_realloc_ok m oP cB oR a s hrt_ctx hm))
          (by dsimp only [spqrMessageSerializeSpec, messageSerializeCallSpec, cliSpqrSendBudgets]
              rw [hms, hrs]; decide)
          (fun _ => by
            dsimp only [messageSerializeCallSpec, spqrMessageSerializeSpec, cliSpqrSendBudgets]
            rw [messageOwn_eq]
            exact pure_sepConj_elim_left fun ⟨h0, h1, h8, _, _, _, hs24, hp, hsl⟩ =>
              pure_sepConj_intro_left ⟨h0, h1, h8, hs24, hp, hsl⟩ Entails.rfl)
          (fun _ _ => by
            dsimp only [messageSerializeCallSpec, spqrMessageSerializeSpec, cliSpqrSendBudgets]
            rw [messageOwn_eq]; exact Entails.rfl)
      mlkem_from_seed_ok := fun hmk seedPtr sretPtr dqSeed seed =>
        conseqId (cf.mlkem.inc768.from_seed_term_ok ((hmlkem hmk).trans (mlkemLoadedCtx_inc768 pl))
          seedPtr sretPtr dqSeed seed
          cliSpqrSendBudgets.mlkemFromSeedStack (by dsimp only [cliSpqrSendBudgets]; decide))
      mlkem_from_seed_stuck := fun hmk rb seedPtr sretPtr dqSeed seed cap hsp hcap hx0 hx8 hdiv hbSeed hbSret =>
        mlkem768_from_seed_call_stuck cf.mlkem.inc768.placement.fromSeed
          (((hmlkem hmk).trans (mlkemLoadedCtx_inc768 pl)).trans (incremental768LoadedCtx_fromSeed cf.mlkem.inc768.placement))
          rb seedPtr sretPtr dqSeed seed cap hsp
          (Nat.le_trans (by dsimp only [cliSpqrSendBudgets]; decide) hcap) hx0 hx8 hdiv hbSeed hbSret
      mlkem_encaps1_ok := fun hmk hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand =>
        conseqId (cf.mlkem.inc768.encaps1_term_ok ((hmlkem hmk).trans (mlkemLoadedCtx_inc768 pl))
          hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand
          cliSpqrSendBudgets.mlkemEncaps1Stack (by dsimp only [cliSpqrSendBudgets]; decide))
      mlkem_encaps1_stuck := fun hmk rb hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand cap hsp hcap
          hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hdiv hlt hbHdr hbRand hbEs hbSs hbSret =>
        mlkem768_encaps1_call_stuck cf.mlkem.inc768.placement.encaps1
          (((hmlkem hmk).trans (mlkemLoadedCtx_inc768 pl)).trans (incremental768LoadedCtx_encaps1 pl))
          rb hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand cap hsp
          (Nat.le_trans (by dsimp only [cliSpqrSendBudgets]; decide) hcap)
          hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hdiv hlt hbHdr hbRand hbEs hbSs hbSret
      aes256_cbc_encrypt_ok := cli_aes256_cbc_encrypt_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
      ck_message_keys_ok := hck_mk
      mkg_generate_keys_ok := hmkg_gen
      ck_next_chain_key_ok := hck_next
      signal_message_new_ok := hsm_new
      fmt_inner_err_ok :=
        cli_spqr_fmt_inner_err_bounded_of_nonProtocolNoMlKem hfull hrt (cliRuntimeFmtPlacement_of_full hfull)
          i sp0 γ hstat (noMlKem_to_cliRuntimeFmt hstat) hm }

theorem cliSpqrSendExtDeps_of_nonProtocolNoMlKem
    (hcrypto_ctx : allowOtr → (ctx ⊢ ProtocolCryptoCtx pl))
    (hrat_ctx : allowOtr → (ctx ⊢ ProtocolRatchetPqxdhCtx pl))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hm : ctx ⊢ (mGib2OE).Ctx)
    {smBuild : SignalMessageBuilder}
    (hsm_new : allowOtr → let m := mGib2OE; sm_new_cb onExit m smBuild) :
    let m := mGib2OE
    CliSpqrSendExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
      smBuild allowOtr (allowMlKem := allowMlKem) :=
  cliSpqrSendExtDeps_of_coreNoMlKem hfull hrt i sp0 γ lseFlag hstat hmlkem hlse hlog hm
    (fun ha => cli_ck_message_keys_of_noMlKem hfull i sp0 γ hstat (hcrypto_ctx ha)
      ((hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_ckMsgKeys) hm)
    (fun ha => cli_mkg_generate_keys_of_noMlKem hfull i sp0 γ hstat (hcrypto_ctx ha)
      ((hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_mkgGen) hm)
    (fun ha => cli_ck_next_chain_key_of_noMlKem hfull i sp0 γ hstat (hcrypto_ctx ha)
      ((hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_ckNext) hm) hsm_new

end OnExitSend

section OnExitPanic
variable (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
  {ctx abortPre : SepProp} [SepPersistent ctx] {allowOtr allowMlKem : Prop}
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hctxPk : allowMlKem → ctx ⊢ CliMlkemPkSliceCtx pl)
include hrt hstat hctxPk

theorem cliSpqrSendPanicExtDeps_of_coreNoMlKem
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2OE).Ctx) (hp : CliPanicLocContracts onExit pl ctx (mGib2OE).Heap abortPre)
    (hck_next_panic : allowOtr → let m := mGib2OE; ck_next_panic_cb onExit m) :
    let m := mGib2OE
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre allowOtr allowMlKem := by
  intro m
  have hfs : m.freeStackNeed = 1680 := rfl; have hrt_ctx := noMlKem_to_runtime hstat
  have hchCode : ctx ⊢ Spqr.ChainDefs.SpqrChainCodeCtx pl :=
    ((Entails.of_eq (AtomSep.pers_dup ctx)).trans
      (AtomSep.sepConj_mono (noMlKem_to_spqrFull hstat) (noMlKem_to_spqrExtRo hstat))).trans
      (by extract_loaded_ctx)
  exact
    { arms_extra := cliSpqrSendArmsExtraDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
        lseFlag hlse (cliMlkemPkSlicePlacement_of_full hfull) hctxPk
      calloc_ok := fun pa sa =>
        cli_calloc_gib2_10908_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm pa sa cliCallocStack
          (by dsimp only [cliCallocStack]; decide)
      chain_send_key_panic := fun selfPtr sretPtr ch ep pa sa =>
        conseqId (chain_send_key_panic_loc_ok realCrypto.F m selfPtr sretPtr ch ep abortPre pa sa
            cliSpqrSendBudgets.chainSendKeyPhys cliSpqrSendBudgets.chainSendKeySlots
            m.freeStackNeed cliSpqrSendBudgets.chainSendKeyStack
            (by dsimp only [PANIC_HOOK_STACK, cliSpqrSendBudgets]; rw [hfs]; decide)
            hfull.spqrFull.chain (cliSpqrPanicPlacement_of_full hfull) hchCode
            (noMlKem_to_cliSpqrPanicRo hstat)
            (fun ptr req pa' sa' => hrt.rust_dealloc_block_ok m ptr req pa' sa' hrt_ctx hm) hp)
          (hpre := fun _ => by
            dsimp only [chainSendKeyPanicSpec, LinkSpqrPanicsAux.chainSendKeyPanicSpec]
            rw [← chainOwn_eq]; exact Entails.rfl)
      ck_next_chain_key_panic := hck_next_panic }

theorem cliSpqrSendPanicExtDeps_of_ckNextNoMlKem
    (hcrypto_ctx : allowOtr → (ctx ⊢ ProtocolCryptoCtx pl))
    (hck_next : allowOtr → (ctx ⊢ ProtocolChainKeyNextCtx pl))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2OE).Ctx) (hp : CliPanicLocContracts onExit pl ctx (mGib2OE).Heap abortPre) :
    let m := mGib2OE
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre allowOtr allowMlKem :=
  cliSpqrSendPanicExtDeps_of_coreNoMlKem hfull hrt i sp0 γ lseFlag hstat hctxPk hlse hm hp
    fun ha ckPtr sretPtr dqCk ck pa sa =>
      conseqId (ck_next_chain_key_panic_loc_of_ctx_ok realCrypto.F ckPtr sretPtr dqCk ck abortPre pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack (by dsimp only [PANIC_HOOK_STACK, cliSpqrSendBudgets]; decide)
        hfull.protocolFull.core (protocolRatchetPanicPlacement_of_full hfull)
        (cliSpqrPanicPlacement_of_full hfull) (hck_next ha) (hcrypto_ctx ha)
        (noMlKem_to_runtime hstat) (noMlKem_to_protocolRatchetPanicCoreRo hstat)
        (cliProtocolExtCrypto_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm)
        (cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat) hp)

theorem cliSpqrSendPanicExtDeps_of_nonProtocolNoMlKem
    (hcrypto_ctx : allowOtr → (ctx ⊢ ProtocolCryptoCtx pl))
    (hrat_ctx : allowOtr → (ctx ⊢ ProtocolRatchetPqxdhCtx pl))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2OE).Ctx) (hp : CliPanicLocContracts onExit pl ctx (mGib2OE).Heap abortPre) :
    let m := mGib2OE
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre allowOtr allowMlKem :=
  cliSpqrSendPanicExtDeps_of_ckNextNoMlKem hfull hrt i sp0 γ lseFlag hstat hctxPk hcrypto_ctx
    (fun ha => (hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_ckNext) hlse hm hp

end OnExitPanic
end OnExitPoly

/-! ## 3. `CliNonProtocolLoaded` & `LibsignalCliStaticLoaded` Compatibility Wrappers -/

section NonProtocolCompat
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}

section CompatNoRt
variable (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
include hstat

theorem cli_sha256_compress_of_nonProtocol (hm : ctx ⊢ (mGib2).Ctx)
    (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
    (st : CryptoGames.HMAC.ShaState) (n : Nat) (bs : List (BitVec 8)) :
    let onExit := qExit; let m := mGib2
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec realCrypto.F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs) :=
  cli_sha256_compress_of_nonProtocolNoMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hm
    pa sa stPtr blkPtr dqBlk st n bs

theorem cliProtocolExtCrypto_of_nonProtocol (hm : ctx ⊢ (mGib2).Ctx) :
    let onExit := qExit; let m := mGib2
    ProtocolExtCrypto onExit pl ctx m.Heap realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps :=
  cliProtocolExtCrypto_of_nonProtocolNoMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hm

theorem cli_ck_message_keys_of_ctx (hcrypto_ctx : ctx ⊢ ProtocolCryptoCtx pl)
    (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl) (hm : ctx ⊢ (mGib2).Ctx)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := qExit; let m := mGib2
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec realCrypto.F m.Heap m.Block ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckMessageKeysStack) :=
  cli_ck_message_keys_of_noMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hcrypto_ctx hck_mk hm
    ckPtr sretPtr dqCk ck pa sa

theorem cli_mkg_generate_keys_of_ctx (hcrypto_ctx : ctx ⊢ ProtocolCryptoCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) (hm : ctx ⊢ (mGib2).Ctx)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt) (pa sa : Nat) :
    let onExit := qExit; let m := mGib2
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec realCrypto.F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt pa sa
        cliSpqrSendBudgets.mkgGenerateKeysStack) :=
  cli_mkg_generate_keys_of_noMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hcrypto_ctx hmkg hm
    mkgPtr optKeyPtr sretPtr mkg salt pa sa

theorem cli_ck_next_chain_key_of_ctx (hcrypto_ctx : ctx ⊢ ProtocolCryptoCtx pl)
    (hck_next : ctx ⊢ ProtocolChainKeyNextCtx pl) (hm : ctx ⊢ (mGib2).Ctx)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := qExit; let m := mGib2
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack) :=
  cli_ck_next_chain_key_of_noMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hcrypto_ctx
    hck_next hm ckPtr sretPtr dqCk ck pa sa

end CompatNoRt

section CompatSend
variable (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
  {ctx : SepProp} [SepPersistent ctx] {allowOtr : Prop}
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
include hrt hstat

theorem cliSpqrSendExtDeps_of_core
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hm : ctx ⊢ (mGib2).Ctx)
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator}
    (hck_mk : allowOtr → let onExit := qExit; let m := mGib2; ck_mk_cb onExit m)
    (hmkg_gen : allowOtr → let onExit := qExit; let m := mGib2; mkg_gen_cb onExit m mkgGen)
    (hck_next : allowOtr → let onExit := qExit; let m := mGib2; ck_next_cb onExit m)
    (hsm_new : allowOtr → let onExit := qExit; let m := mGib2; sm_new_cb onExit m smBuild) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
      smBuild allowOtr mkgGen :=
  cliSpqrSendExtDeps_of_coreNoMlKem hfull hrt i sp0 γ lseFlag (nonProtocol_to_noMlKem hstat)
    (fun _ => (nonProtocol_to_cryptoFull hstat).trans (cryptoFullLoadedCtx_mlkem pl))
    hlse hlog hm hck_mk hmkg_gen hck_next hsm_new

theorem cliSpqrSendExtDeps_of_nonProtocol
    (hcrypto_ctx : allowOtr → (ctx ⊢ ProtocolCryptoCtx pl))
    (hrat_ctx : allowOtr → (ctx ⊢ ProtocolRatchetPqxdhCtx pl))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hm : ctx ⊢ (mGib2).Ctx) {smBuild : SignalMessageBuilder}
    (hsm_new : allowOtr → let onExit := qExit; let m := mGib2; sm_new_cb onExit m smBuild) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets smBuild allowOtr :=
  cliSpqrSendExtDeps_of_core hfull hrt i Q sp0 γ lseFlag hstat hlse hlog hm
    (fun ha => cli_ck_message_keys_of_ctx hfull i Q sp0 γ hstat (hcrypto_ctx ha)
      ((hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_ckMsgKeys) hm)
    (fun ha => cli_mkg_generate_keys_of_ctx hfull i Q sp0 γ hstat (hcrypto_ctx ha)
      ((hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_mkgGen) hm)
    (fun ha => cli_ck_next_chain_key_of_ctx hfull i Q sp0 γ hstat (hcrypto_ctx ha)
      ((hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_ckNext) hm) hsm_new

end CompatSend

theorem cliSpqrSendExtDeps_holds
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (_hexc : ctx ⊢ SampleNttExcuseCtx qExit pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hm : ctx ⊢ (mGib2).Ctx) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets := by
  intro onExit m
  have hnp := libsignalCliStaticLoaded_to_nonProtocol hstat
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  have hrt_ctx := staticLoaded_to_runtime hstat
  have hms : m.mallocStackNeed = 4880 := rfl; have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire
    (libsignalCliStaticLoaded_to_wire hstat) m hm (by rw [hrs]; decide)
  have hprost := protocolProstPrimitives_ok m hfull.protocolFull.core
    (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hprot) (protocolFullLoadedCtx_to_allocDrop hprot)
    hrt_ctx hm hwire_ext (cli_decode_varint_slow_gib2_ok hfull hrt hwire i Q sp0 γ hnp hm)
  exact cliSpqrSendExtDeps_of_nonProtocol hfull hrt i Q sp0 γ lseFlag hnp
    (fun _ => protocolFullLoadedCtx_to_crypto hprot) (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot)
    hlse hlog hm fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
      pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
      counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
      abiCallOk_conseq
        (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
          macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
          dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
          ct pqMsg localIk remoteIk pa sa haddr hfull.protocolFull.core hrt
          (protocolFullLoadedCtx_to_core hprot) (protocolFullLoadedCtx_to_crypto hprot)
          (protocolFullLoadedCtx_to_codecs hprot) hrt_ctx hm
          (cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm)
          (cli_memcpy_uninit_of_nonProtocol hfull hnp)
          (cli_memset_uninit_of_nonProtocol hfull hnp))
        (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
          dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

section CompatPanic
variable (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
  {ctx abortPre : SepProp} [SepPersistent ctx] {allowOtr : Prop}
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
include hrt hstat

theorem cliSpqrSendPanicExtDeps_of_core
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2).Ctx) (hp : CliPanicLocContracts qExit pl ctx (mGib2).Heap abortPre)
    (hck_next_panic : allowOtr → let onExit := qExit; let m := mGib2; ck_next_panic_cb onExit m) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre allowOtr :=
  cliSpqrSendPanicExtDeps_of_coreNoMlKem hfull hrt i sp0 γ lseFlag (nonProtocol_to_noMlKem hstat)
    (fun _ => nonProtocol_to_cliMlkemPkSlice hstat) hlse hm hp hck_next_panic

theorem cliSpqrSendPanicExtDeps_of_ckNext
    (hcrypto_ctx : allowOtr → (ctx ⊢ ProtocolCryptoCtx pl))
    (hck_next : allowOtr → (ctx ⊢ ProtocolChainKeyNextCtx pl))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2).Ctx) (hp : CliPanicLocContracts qExit pl ctx (mGib2).Heap abortPre) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre allowOtr :=
  cliSpqrSendPanicExtDeps_of_ckNextNoMlKem hfull hrt i sp0 γ lseFlag (nonProtocol_to_noMlKem hstat)
    (fun _ => nonProtocol_to_cliMlkemPkSlice hstat) hcrypto_ctx hck_next hlse hm hp

theorem cliSpqrSendPanicExtDeps_of_nonProtocol
    (hcrypto_ctx : allowOtr → (ctx ⊢ ProtocolCryptoCtx pl))
    (hrat_ctx : allowOtr → (ctx ⊢ ProtocolRatchetPqxdhCtx pl))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2).Ctx) (hp : CliPanicLocContracts qExit pl ctx (mGib2).Heap abortPre) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre allowOtr :=
  cliSpqrSendPanicExtDeps_of_ckNext hfull hrt i Q sp0 γ lseFlag hstat hcrypto_ctx
    (fun ha => (hrat_ctx ha).trans protocolRatchetPqxdhCtx_to_ckNext) hlse hm hp

end CompatPanic

theorem cliSpqrSendPanicExtDeps_holds
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (_hexc : ctx ⊢ SampleNttExcuseCtx qExit pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (mGib2).Ctx) (hp : CliPanicLocContracts qExit pl ctx (mGib2).Heap abortPre) :
    let onExit := qExit; let m := mGib2
    CliSpqrSendPanicExtDeps onExit pl ctx m realCrypto.F cliSpqrSendBudgets
      cliCallocStack cliHookStack abortPre :=
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  cliSpqrSendPanicExtDeps_of_nonProtocol hfull hrt i Q sp0 γ lseFlag
    (libsignalCliStaticLoaded_to_nonProtocol hstat)
    (fun _ => protocolFullLoadedCtx_to_crypto hprot)
    (fun _ => protocolFullLoadedCtx_to_ratchetPqxdh hprot) hlse hm hp

end NonProtocolCompat

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
