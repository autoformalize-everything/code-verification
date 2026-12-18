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
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import VerifiedLibraries.MuslRust

/-!
# Shared Definitions, Pure Evaluators, & Context Projections for `Cli.Ratchet` (`Cli.RatchetDefs`)

Defines code/data atom abbreviations, `CliHrmLoadedCtx` projection lemmas, heap/stack budgets, and
pure domain/evaluator functions (`ratchetEncDom`, `ratchetEncEval`, `ratchetDecSignalDom`,
`ratchetDecSignalEval`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDefs

open Arm64
open AtomSep (
  SepProp SepPersistent Dfrac Entails ptsToU8
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memmoveAtom)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey ReceiverChain
  SignalMessage RatchetState TripleRatchet OutgoingTripleRatchet
  aesCbcDecrypt
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse serviceIdParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem spqrDeps spqrHkdfWith recv recvKeyToSalt? sendPanicsB
)
open LibsignalBinary.Generated.Cli (
  rNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encryptAtom
  rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom
  libsignal_cli_handshake_cst16_off40Atom
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  AesHwStorageInv featuresAesStorageSym AesHwStorageInv_of_ff AesHwStorageInv_of_one
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (x25519Pubkey_length)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.Base (CliIoCodeCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliTryDecryptCodeCtx CliRatchetCodeCtx CliRatchetDataCtx
  CliRatchetDataCtxPart1 CliRatchetDataCtxPart2 CliRatchetDataCtxPart3
  CliMainCoreLoadedCtx CliRatchetDecryptLoadedCtx CliHrmLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CiphertextMessageVal
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool PksmNewBounded
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyOtrProto applyTrProto evalMkgGenerateKeys
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt sessionsDirBytes identitiesDirBytes
  dirUpsert evalLoadSession evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  coinsTapePad otrEncryptPure CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges HrmEval
)

/-! ## 1. Live `libsignal_cli_ratchet` Code & `.rodata` Atom Abbreviations -/

#derive_code_word_tree rNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encryptAtom

abbrev encryptAtom := rNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encryptAtom
abbrev decryptSignalAtom := rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
abbrev dropSessionStructureAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
abbrev optMapKyberAtom :=
  rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtom
abbrev dropCiphertextAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
abbrev chainCloneAtom :=
  libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
#derive_code_word_tree chainCloneAtom
abbrev tryDecryptWithStateAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
abbrev closure0Atom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom
abbrev dropChainAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
abbrev decryptSignalJtAtom :=
  libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom

/-! ## 2. Persistent Context Projection & `AesHwStorageInv` Helpers -/

theorem ctx_ratchet_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CliRatchetCodeCtx pl :=
  Entails.trans hctx (by unfold CliHrmLoadedCtx; sep_cancel)

theorem ctx_ratchet_data {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CliRatchetDataCtx pl :=
  Entails.trans hctx (by unfold CliHrmLoadedCtx; sep_cancel)

theorem ctx_memcpy_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans hctx (by unfold CliHrmLoadedCtx; sep_cancel)

theorem ctx_memmove_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded memmoveAtom pl :=
  Entails.trans hctx (by unfold CliHrmLoadedCtx; sep_cancel)

theorem ctx_coins_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans hctx (by unfold CliHrmLoadedCtx; sep_cancel)

theorem ctx_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded encryptAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_decrypt_signal_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded decryptSignalAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_drop_ss_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_opt_map_kyber_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded optMapKyberAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_drop_ciphertext_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded dropCiphertextAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_chain_clone_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded chainCloneAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_try_decrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (htry : ctx ⊢ CliTryDecryptCodeCtx pl) : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl :=
  Entails.trans htry (by unfold CliTryDecryptCodeCtx; sep_cancel)

theorem ctx_closure0_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded closure0Atom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_drop_chain_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CodeAtomLoaded dropChainAtom pl :=
  Entails.trans (ctx_ratchet_code hctx) (by unfold CliRatchetCodeCtx; sep_cancel)

theorem ctx_decrypt_signal_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ RODataAtomLoaded decryptSignalJtAtom pl :=
  Entails.trans (ctx_ratchet_data hctx)
    (by unfold CliRatchetDataCtx CliRatchetDataCtxPart3; sep_cancel)

theorem ctx_mac_failed_str {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79Atom pl :=
  Entails.trans (ctx_ratchet_data hctx)
    (by unfold CliRatchetDataCtx CliRatchetDataCtxPart3; sep_cancel)

theorem ctx_dec_failed_str {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113Atom pl :=
  Entails.trans (ctx_ratchet_data hctx)
    (by unfold CliRatchetDataCtx CliRatchetDataCtxPart1; sep_cancel)

theorem ctx_fmt_write_vt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom pl :=
  Entails.trans (ctx_ratchet_data hctx)
    (by unfold CliRatchetDataCtx CliRatchetDataCtxPart2; sep_cancel)

theorem rd_ctx_memcpy_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx CliMainCoreLoadedCtx; sep_cancel)

theorem rd_ctx_cli_io_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CliIoCodeCtx pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx CliMainCoreLoadedCtx; sep_cancel)

theorem rd_ctx_decrypt_signal_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded decryptSignalAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_drop_ss_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_chain_clone_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded chainCloneAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_closure0_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded closure0Atom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_drop_chain_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded dropChainAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_opt_map_kyber_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded optMapKyberAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_drop_ciphertext_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded dropCiphertextAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_decrypt_signal_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ RODataAtomLoaded decryptSignalJtAtom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_lanon_43 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_cst16_off40 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded libsignal_cli_handshake_cst16_off40Atom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem rd_ctx_lanon_8 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom pl :=
  Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem aesHwStorageInv_of_ptsTo {pl : LinkPlacement} {b : BitVec 8}
    (hb : b = 0xff#8 ∨ b = 1#8) :
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ⊢ AesHwStorageInv pl := by
  rcases hb with rfl | rfl
  · exact AesHwStorageInv_of_ff pl
  · exact AesHwStorageInv_of_one pl

/-! ## 3. Quantitative Heap & Stack Budgets (`ratchetPhys`, `ratchetSlots`, `ratchetStack`) -/

theorem mallocPhysCost_le_linear (req : Nat) :
    mallocPhysCost req ≤ 1081344 + req := by
  unfold mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
  by_cases hlt : req < 131052
  · rw [ite_eq_left hlt]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
  · rw [ite_eq_right hlt]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem mallocSlotsCost_le_const (req : Nat) :
    mallocSlotsCost req ≤ 64 := by
  unfold mallocSlotsCost
  split <;> decide

@[expose] def vecU8ClonePhysCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else mallocPhysCost bs.length
@[expose] def vecU8CloneSlotsCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else mallocSlotsCost bs.length
@[expose] def mkClonePhysCost (mk : ProtoMessageKeyData) : Nat :=
  vecU8ClonePhysCost mk.cipherKey + vecU8ClonePhysCost mk.macKey +
    vecU8ClonePhysCost mk.iv + vecU8ClonePhysCost mk.seed
@[expose] def mkCloneSlotsCost (mk : ProtoMessageKeyData) : Nat :=
  vecU8CloneSlotsCost mk.cipherKey + vecU8CloneSlotsCost mk.macKey +
    vecU8CloneSlotsCost mk.iv + vecU8CloneSlotsCost mk.seed
@[expose] def mkSliceClonePhysCost : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkClonePhysCost mk + mkSliceClonePhysCost mks
@[expose] def mkSliceCloneSlotsCost : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkCloneSlotsCost mk + mkSliceCloneSlotsCost mks
@[expose] def vecMkClonePhysCost (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocPhysCost (104 * mks.length) + mkSliceClonePhysCost mks
@[expose] def vecMkCloneSlotsCost (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocSlotsCost (104 * mks.length) + mkSliceCloneSlotsCost mks
@[expose] def optChainKeyClonePhysCost : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8ClonePhysCost ck.key
@[expose] def optChainKeyCloneSlotsCost : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8CloneSlotsCost ck.key
@[expose] def protoChainClonePhysCost (ch : ProtoChainData) : Nat :=
  vecU8ClonePhysCost ch.senderRatchetKey + vecU8ClonePhysCost ch.senderRatchetKeyPrivate +
    optChainKeyClonePhysCost ch.chainKey + vecMkClonePhysCost ch.messageKeys
@[expose] def protoChainCloneSlotsCost (ch : ProtoChainData) : Nat :=
  vecU8CloneSlotsCost ch.senderRatchetKey + vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
    optChainKeyCloneSlotsCost ch.chainKey + vecMkCloneSlotsCost ch.messageKeys
@[expose] def optChainClonePhysCost : Option ProtoChainData → Nat
  | none => 0
  | some ch => protoChainClonePhysCost ch
@[expose] def optChainCloneSlotsCost : Option ProtoChainData → Nat
  | none => 0
  | some ch => protoChainCloneSlotsCost ch
@[expose] def chainSliceClonePhysCost : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => protoChainClonePhysCost ch + chainSliceClonePhysCost chs
@[expose] def chainSliceCloneSlotsCost : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => protoChainCloneSlotsCost ch + chainSliceCloneSlotsCost chs
@[expose] def vecChainClonePhysCost (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocPhysCost (104 * chs.length) + chainSliceClonePhysCost chs
@[expose] def vecChainCloneSlotsCost (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocSlotsCost (104 * chs.length) + chainSliceCloneSlotsCost chs
@[expose] def optPendingPreKeyClonePhysCost : Option ProtoPendingPreKeyData → Nat
  | none => 0
  | some p => vecU8ClonePhysCost p.baseKey
@[expose] def optPendingPreKeyCloneSlotsCost : Option ProtoPendingPreKeyData → Nat
  | none => 0
  | some p => vecU8CloneSlotsCost p.baseKey
@[expose] def optPendingKyberClonePhysCost : Option ProtoPendingKyberData → Nat
  | none => 0
  | some p => vecU8ClonePhysCost p.ciphertext
@[expose] def optPendingKyberCloneSlotsCost : Option ProtoPendingKyberData → Nat
  | none => 0
  | some p => vecU8CloneSlotsCost p.ciphertext
@[expose] def sessionStructureClonePhysCost (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + optChainClonePhysCost sd.senderChain +
  vecChainClonePhysCost sd.receiverChains + optPendingPreKeyClonePhysCost sd.pendingPreKey +
  optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey +
  vecU8ClonePhysCost sd.pqRatchetState
@[expose] def sessionStructureCloneSlotsCost (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + optChainCloneSlotsCost sd.senderChain +
  vecChainCloneSlotsCost sd.receiverChains + optPendingPreKeyCloneSlotsCost sd.pendingPreKey +
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState

@[expose] def amortizedVecClonePhys (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else if bs.length ≤ 64 then 2048 else mallocPhysCost bs.length
@[expose] def amortizedVecCloneSlots (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else if bs.length ≤ 64 then 1 else mallocSlotsCost bs.length
@[expose] def amortizedMkClonePhys (mk : ProtoMessageKeyData) : Nat :=
  amortizedVecClonePhys mk.cipherKey + amortizedVecClonePhys mk.macKey +
    amortizedVecClonePhys mk.iv + amortizedVecClonePhys mk.seed
@[expose] def amortizedMkCloneSlots (mk : ProtoMessageKeyData) : Nat :=
  amortizedVecCloneSlots mk.cipherKey + amortizedVecCloneSlots mk.macKey +
    amortizedVecCloneSlots mk.iv + amortizedVecCloneSlots mk.seed
@[expose] def amortizedMkSliceClonePhys : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => amortizedMkClonePhys mk + amortizedMkSliceClonePhys mks
@[expose] def amortizedMkSliceCloneSlots : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => amortizedMkCloneSlots mk + amortizedMkSliceCloneSlots mks
@[expose] def amortizedVecMkClonePhys (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocPhysCost (104 * mks.length) + amortizedMkSliceClonePhys mks
@[expose] def amortizedVecMkCloneSlots (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocSlotsCost (104 * mks.length) + amortizedMkSliceCloneSlots mks
@[expose] def amortizedProtoChainClonePhys (ch : ProtoChainData) : Nat :=
  vecU8ClonePhysCost ch.senderRatchetKey + vecU8ClonePhysCost ch.senderRatchetKeyPrivate +
    optChainKeyClonePhysCost ch.chainKey + amortizedVecMkClonePhys ch.messageKeys
@[expose] def amortizedProtoChainCloneSlots (ch : ProtoChainData) : Nat :=
  vecU8CloneSlotsCost ch.senderRatchetKey + vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
    optChainKeyCloneSlotsCost ch.chainKey + amortizedVecMkCloneSlots ch.messageKeys
@[expose] def amortizedOptChainClonePhys : Option ProtoChainData → Nat
  | none => 0
  | some ch => amortizedProtoChainClonePhys ch
@[expose] def amortizedOptChainCloneSlots : Option ProtoChainData → Nat
  | none => 0
  | some ch => amortizedProtoChainCloneSlots ch
@[expose] def amortizedChainSliceClonePhys : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => amortizedProtoChainClonePhys ch + amortizedChainSliceClonePhys chs
@[expose] def amortizedChainSliceCloneSlots : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => amortizedProtoChainCloneSlots ch + amortizedChainSliceCloneSlots chs
@[expose] def amortizedVecChainClonePhys (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocPhysCost (104 * chs.length) + amortizedChainSliceClonePhys chs
@[expose] def amortizedVecChainCloneSlots (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocSlotsCost (104 * chs.length) + amortizedChainSliceCloneSlots chs
@[expose] def amortizedSessionClonePhysCost (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + amortizedOptChainClonePhys sd.senderChain +
  amortizedVecChainClonePhys sd.receiverChains + optPendingPreKeyClonePhysCost sd.pendingPreKey +
  optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey +
  vecU8ClonePhysCost sd.pqRatchetState
@[expose] def amortizedSessionCloneSlotsCost (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + amortizedOptChainCloneSlots sd.senderChain +
  amortizedVecChainCloneSlots sd.receiverChains + optPendingPreKeyCloneSlotsCost sd.pendingPreKey +
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState

@[expose] def ProtoMessageKeyCloneBounded (mk : ProtoMessageKeyData) : Prop :=
  mk.cipherKey.length ≤ MAX_MALLOC_REQ ∧ mk.macKey.length ≤ MAX_MALLOC_REQ ∧
  mk.iv.length ≤ MAX_MALLOC_REQ ∧ mk.seed.length ≤ MAX_MALLOC_REQ
@[expose] def ProtoChainCloneBounded (ch : ProtoChainData) : Prop :=
  ch.senderRatchetKey.length ≤ MAX_MALLOC_REQ ∧
  ch.senderRatchetKeyPrivate.length ≤ MAX_MALLOC_REQ ∧
  (match ch.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ) ∧
  104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ ∧
  (∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
@[expose] def SessionStructureCloneBounded (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ ∧
  sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ ∧
  sd.rootKey.length ≤ MAX_MALLOC_REQ ∧
  (match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) ∧
  104 * sd.receiverChains.length ≤ MAX_MALLOC_REQ ∧
  (∀ ch ∈ sd.receiverChains, ProtoChainCloneBounded ch) ∧
  (match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) ∧
  (match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
  sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ ∧ sd.pqRatchetState.length ≤ MAX_MALLOC_REQ

/-- Physical-memory budget for both `libsignal_cli_ratchet::encrypt` (`n = ptext.length`)
and `libsignal_cli_ratchet::decrypt_signal` (`n = sm.serialized.length`). -/
@[expose] def ratchetPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (n : Nat) : Nat :=
  48000000 + 6 * pops.callPhys +
    Nat.max (sops.otrPhys n)
      (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + n) +
    2 * sops.sessPollPhys + 2 * sops.pollPhys

/-- Allocator-slot budget for `encrypt` and `decrypt_signal`. -/
@[expose] def ratchetSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (n : Nat) : Nat :=
  18000 + 6 * pops.callSlots +
    Nat.max (sops.otrSlots n)
      (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
    2 * sops.sessPollSlots + 2 * sops.pollSlots

/-- Stack headroom for `encrypt` (`0xbe0` frame) and `decrypt_signal` (`0xf10` frame +
`try_decrypt_with_state` `0x5e0` frame + external callees). -/
@[expose] def ratchetStack (allocStack freeStack : Nat)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  16384 + allocStack + freeStack + pops.callStack + sops.pollStack + sops.otrStack

/-! ## 4. Pure Domain & Evaluator for `libsignal_cli_ratchet::encrypt` -/

/-- Shared store-trust, `save_identity`, `apply_to_session_state`, and `store_session` tail of
`libsignal_cli_ratchet::encrypt`. -/
@[expose] def ratchetEncFinish
    (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (cm : CiphertextMessageVal) (remoteIk : IdentityKey)
    (otr' : OutgoingTripleRatchet (List (BitVec 8))) :
    HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) :=
  match evalPeerIdentity entries chIdPeers rName with
  | none => .err
  | some peerOpt =>
    let trusted : Bool :=
      match peerOpt with
      | none => true
      | some known => known == remoteIk
    if !trusted then .err
    else
      let chPeers' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
      let sd' := applyOtrProto otr' sd
      match sops.sessEnc prev (some sd') with
      | none => .err
      | some serBs =>
        let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
        .ok (cm, chIdOwn, chPeers', chSess')

/-- Concrete domain predicate `ratchetEncDom` for `libsignal_cli_ratchet::encrypt`. -/
@[expose] def ratchetEncDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (_chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  (serviceIdParse uuidTryParse rName).isSome ∧
  (serviceIdParse uuidTryParse lName).isSome ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  ∀ prev curr,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr)) →
      prev = [] ∧
      ∀ sd, curr = some sd →
        sd.remoteIdentityPublic.length < 2 ^ 63 ∧
        (∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63) ∧
        (∀ otr, pops.otrExtract sd = .ok otr →
          ¬ sd.remoteIdentityPublic.isEmpty ∧
          otr.pqrState.length ≤ 300000 ∧
          (pops.unackEval sd = some none →
            sops.otrSendPre otr ptext none (coinsTapePad tape)) ∧
          ((∃ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
              pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId))) →
            sops.otrSendPre otr ptext
              (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
              (coinsTapePad tape)) ∧
          (∀ serAddrs sm otr',
            sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
            sops.sessSerBounded prev (some (applyOtrProto otr' (pops.otrSessionAfter sd))) ∧
            sops.sessSerBounded prev (some (applyOtrProto otr' sd)) ∧
            ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
              pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
              (∀ a, serAddrs = some a → a.length ≤ 64) →
              PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm)) ∧
        (∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
          pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
            0 ≤ tvSec.toInt ∧
            tvSec.toInt + 2592000 < 2 ^ 63 ∧
            tvNsec.toNat < 1000000000 ∧
            (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))

/-- Concrete pure evaluator `ratchetEncEval` for `libsignal_cli_ratchet::encrypt`. -/
@[expose] def ratchetEncEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) :
    HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | none | some none | some (some (_, none)) => .err
  | some (some (prev, some sd)) =>
    match pops.otrExtract sd with
    | .error _ => .err
    | .ok otr =>
      let remIkRes :=
        if sd.remoteIdentityPublic.isEmpty then .ok none
        else (decodeIdentityKey sd.remoteIdentityPublic).map some
      match remIkRes with
      | .error _ => .err
      | .ok none => .panic
      | .ok (some remoteIk) =>
        let padded := coinsTapePad tape
        match pops.unackEval sd with
        | none => .err
        | some none =>
          if otr.senderChainKey.index == BitVec.allOnes 32 ||
              sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then
            .panic
          else
            match sops.otrEncryptEval F K otr ptext none padded with
            | .error _ => .err
            | .ok (sm, otr') =>
              ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess
                prev sd (.signal sm sm.addresses) remoteIk otr'
        | some (some (opkId, kpkId, tvSec, _tvNsec, bk, kyberCtOpt, spkId)) =>
          if (tvSec + 2592000#64).slt 0#64 then .err
          else
            let kyberOpt : Option KyberPayload :=
              match kpkId, kyberCtOpt with
              | some id, some bs => some ⟨id, bs⟩
              | _, _ => none
            let serAddrs :=
              serializeProtocolAddresses uuidTryParse
                lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
            if otr.senderChainKey.index == BitVec.allOnes 32 ||
                sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then
              .panic
            else
              match sops.otrEncryptEval F K otr ptext serAddrs padded with
              | .error _ => .err
              | .ok (sm, otr') =>
                match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId
                    opkId spkId kyberOpt bk otr'.localIdentityKey sm with
                | .error _ => .err
                | .ok pm =>
                  ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess
                    prev sd (.preKey pm sm.addresses) remoteIk otr'

/-! ## 5. Pure Domain & Evaluator for `try_decrypt_with_state` & `decrypt_signal` -/

theorem x25519Pubkey_len (s : List (BitVec 8)) : (x25519Pubkey s).length = 32 :=
  x25519Pubkey_length s

/-- Pure DH ratchet step inside `try_decrypt_with_state<Coins>` (`+0x4f8..+0xc04`), parameterized
over `pops.createChainEval` and taking the first 32 bytes of `tape`. -/
@[expose] def evalDhRatchetStep
    (pops : CliProtocolModelOps)
    (rs : RatchetState) (theirEk : PublicKey) (tape : List (BitVec 8)) :
    Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1Bs, recvCk) =>
      if h32 : (tape.take 32).length = 32 then
        let clamped := clampScalar ⟨tape.take 32, h32⟩
        let newPriv : PrivateKey := ⟨clamped⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey clamped.toList, x25519Pubkey_len clamped.toList⟩⟩
        match pops.createChainEval rk1Bs theirEk newPriv with
        | .error _ => none
        | .ok (rk2Bs, sendCk) =>
          let prevCtr : BitVec 32 :=
            if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
          let appended := rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          let trimmed := if pops.dhRatchetEvict then appended.drop (appended.length - 5) else appended
          let rs' : RatchetState :=
            { rs with
              rootKey := bytesToKey32 rk2Bs
              senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
              receiverChains := trimmed
              previousCounter := prevCtr }
          some (rs', recvCk)
      else none

/-- Pure evaluator for `try_decrypt_with_state<Coins>` (`MessageType.whisper`, `Current`),
returning `.panic`, `.err`, or `.ok (pt, sd'', remoteIk)`. -/
@[expose] def evalTryDecryptWithState
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  let selfSession : Bool :=
    match decodeIdentityKey sd.localIdentityPublic,
        (if sd.remoteIdentityPublic.isEmpty then .ok none
         else (decodeIdentityKey sd.remoteIdentityPublic).map some) with
    | .ok localIk, .ok (some remoteIk) =>
      isSameAccountBool localIk recipientName remoteIk senderName
    | _, _ => false
  match pops.trExtract sd selfSession with
  | .error _ => .err
  | .ok tr =>
    let chainStepOpt : Option (RatchetState × ChainKey) :=
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none
      | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape
    match chainStepOpt with
    | none => .err
    | some (rs1, ck) =>
      let (mkRes, rs2) :=
        pops.consumeMkEval F sm.senderRatchetKey ck sm.counter .whisper rs1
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
            let serAddrs :=
              serializeProtocolAddresses uuidTryParse
                senderName (senderDev.zeroExtend 32)
                recipientName (recipientDev.zeroExtend 32)
            if !pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then
              .err
            else
              match aesCbcDecrypt aes256Dec
                  (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv))
                  sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with
                    ratchet := rs2
                    pqrState := if pops.commitSpqrState then spqrOut.state else tr.pqrState }
                let sd'' : ProtoSessionData :=
                  { applyTrProto tr' sd with
                    pendingPreKey := none
                    pendingKyberPreKey := none }
                .ok (pt, sd'', tr.remoteIdentityKey)

/-- Pure `is_self_send` flag computed in `try_decrypt_with_state` (`rfl`-identical to
`RatchetTryDecrypt0.evalIsSelfSend`). -/
@[expose] def ratchetIsSelfSend (sd : ProtoSessionData)
    (recipientName senderName : List (BitVec 8)) : Bool :=
  match decodeIdentityKey sd.localIdentityPublic with
  | .error _ => false
  | .ok localIk =>
    if sd.remoteIdentityPublic.isEmpty then false
    else
      match decodeIdentityKey sd.remoteIdentityPublic with
      | .error _ => false
      | .ok remoteIk => isSameAccountBool localIk recipientName remoteIk senderName

/-- Concrete domain predicate `ratchetDecSignalDom` for `libsignal_cli_ratchet::decrypt_signal`. -/
@[expose] def ratchetDecSignalDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (_chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  (serviceIdParse uuidTryParse rName).isSome ∧
  (serviceIdParse uuidTryParse lName).isSome ∧
  8 ≤ sm.serialized.length ∧
  sm.serialized.length < 2 ^ 58 ∧
  sm.pqRatchet.length ≤ 2097152 ∧
  sm.ciphertext.length ≤ MAX_MALLOC_REQ ∧
  sm.ciphertext.length ≤ sm.serialized.length + 4096 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  ∀ prev curr,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr)) →
      prev = [] ∧
      ∀ sd, curr = some sd →
        SessionStructureCloneBounded sd ∧
        amortizedSessionClonePhysCost sd ≤ 33554432 ∧
        amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
        pops.tryDecryptPred sd sm .whisper rName rDev lName lDev tape ∧
        pops.allowSetSessionState ∧
        (∀ pt sd'' rik,
          evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) →
          sops.sessSerBounded prev (some sd'')) ∧
        (∀ selfS tr, pops.trExtract sd selfS = .ok tr →
          ¬ sd.remoteIdentityPublic.isEmpty ∧
          decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey ∧
          (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
          ChainsOk tr.ratchet ∧
          (selfS = ratchetIsSelfSend sd lName rName → tr.ratchet.maxForwardJumps ≤ 25000) ∧
          (∀ rs1 ck, evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck) →
            ChainsOk rs1) ∧
          tr.pqrState.length ≤ 300000 ∧
          pops.trPqrValid tr.pqrState ∧
          tr.ratchet.receiverChains.length ≤ 999 ∧
          (∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) ∧
          ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none →
            32 ≤ tape.length) ∧
          (pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet) ∧
          pops.allowSignalMsgVerifyMac ∧
          pops.allowAllocFormat ∧
          pops.allowConsumeMk ∧
          (∀ ck mt, (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) →
            pops.consumeMkDom sm.senderRatchetKey ck sm.counter mt tr.ratchet) ∧
          ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none →
            ∀ rs1 ck mt, evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck) →
              pops.consumeMkDom sm.senderRatchetKey ck sm.counter mt rs1))

/-- Concrete pure evaluator `ratchetDecSignalEval` for `libsignal_cli_ratchet::decrypt_signal`. -/
@[expose] def ratchetDecSignalEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | none | some none | some (some (_, none)) => .err
  | some (some (prev, some sd)) =>
    let sessVer : BitVec 32 :=
      if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
    if sessVer != sm.messageVersion.zeroExtend 32 then .err
    else
      match evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape with
      | .panic => .panic
      | .err => .err
      | .ok (pt, sd'', remoteIk) =>
        match evalPeerIdentity entries chIdPeers rName with
        | none => .err
        | some peerOpt =>
          let trusted : Bool :=
            match peerOpt with
            | none => true
            | some known => known == remoteIk
          if !trusted then .err
          else
            let chPeers' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
            match sops.sessEnc prev (some sd'') with
            | none => .err
            | some serBs =>
              let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
              .ok (pt, chIdOwn, chPeers', chSess')

end LibsignalBinary.Proofs.Cli.RatchetDefs
