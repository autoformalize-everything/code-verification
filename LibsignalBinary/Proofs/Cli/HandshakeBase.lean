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
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `libsignal_cli_handshake` Shared Atom Aliases, Context Extractors, & Leaf Contracts (`Cli.HandshakeBase`)

Provides shared code/`.rodata` atom aliases, `CliHrmLoadedCtx` extraction lemmas,
`<kem::Key<Public>>::serialize`, `<str as ToOwned>::to_owned`,
`drop_glue<process_prekey_impl::{closure#0}>` (state `≤ 2`), and
`try_decrypt_from_record::<Coins>::{closure#0}` (log-off fast path) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left false_elim ptsTo_append pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (
  memcpyAtom memmoveAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec rdlAllocSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (strToOwnedAtom strToOwnedSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  CliHandshakeCodeCtx CliHandshakeDataCtx
  CliHandshakeDataCtxPart1 CliHandshakeDataCtxPart2
  CliHandshakeDataCtxPart3 CliHandshakeDataCtxPart4
  CliMainCoreLoadedCtx CliHrmLoadedCtx
)
open LibsignalBinary.Generated.Cli (
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

/-! ## 1. `Handshake` Code & `.rodata` Atom Abbreviations -/

#derive_code_word_tree rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom

abbrev handshakeInitiateAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom
#derive_code_word_tree handshakeInitiateAtom

abbrev handshakeDecryptPrekeyAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev handshakeKemPubSerializeAtom :=
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDropGlueSessionStructureAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev messageDecryptPrekeyClosureAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev handshakeDropGlueChainAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDropGlueSpeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev dropGlueProcessPrekeyImplAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeChainCloneAtom :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev tryDecryptWithStateAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom

abbrev tryDecryptFromRecordClosureAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom

abbrev handshakeDecodeVarintAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeBytesMergeAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeMessageMergeChainAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
#derive_code_word_tree handshakeMessageMergeChainAtom

abbrev handshakeSkipFieldAtom :=
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDropGlueSpeJtAtom :=
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev messageDecryptPrekeyJtAtom :=
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

/-! ## 2. `CliHrmLoadedCtx` Extraction Lemmas -/

theorem hrm_ctx_memcpy {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_memmove {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memmoveAtom pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_hs_code {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeCodeCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_hs_data {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)

theorem hrm_ctx_hs_data1 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart1 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem hrm_ctx_hs_data2 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart2 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem hrm_ctx_hs_data3 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart3 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem hrm_ctx_hs_data4 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CliHandshakeDataCtxPart4 pl :=
  Entails.trans (hrm_ctx_hs_data h) (by unfold CliHandshakeDataCtx; sep_cancel)

theorem handshakeInit_ctx_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliHandshakeInitCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := h

theorem hrm_ctx_decrypt_prekey {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_kem_pub_ser {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeKemPubSerializeAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_sess {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_do_reserve {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_mdp_closure {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded messageDecryptPrekeyClosureAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_chain {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_finish_grow {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_str_to_owned {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded strToOwnedAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_spe {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_drop_ppi {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_chain_clone {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem tryDecrypt_ctx_hs_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliTryDecryptCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl :=
  Entails.trans h (by unfold CliTryDecryptCodeCtx; sep_cancel)

theorem hrm_ctx_try_decrypt_rec_closure {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_decode_varint {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeDecodeVarintAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_bytes_merge {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_merge_chain {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeMessageMergeChainAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_skip_field {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeSkipFieldAtom pl :=
  Entails.trans (hrm_ctx_hs_code h) (by unfold CliHandshakeCodeCtx; sep_cancel)

theorem hrm_ctx_spe_jt {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded handshakeDropGlueSpeJtAtom pl :=
  Entails.trans (hrm_ctx_hs_data4 h) (by unfold CliHandshakeDataCtxPart4; sep_cancel)

theorem hrm_ctx_mdp_jt {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded messageDecryptPrekeyJtAtom pl :=
  Entails.trans (hrm_ctx_hs_data4 h) (by unfold CliHandshakeDataCtxPart4; sep_cancel)

theorem hrm_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (hrm_ctx_memcpy hctx) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem mainCore_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliMainCoreLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hctx (by unfold CliMainCoreLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

/-! ## 3. Shared Arithmetic & Separation-Logic Combinators -/

theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (ha : ctx ⊢ A) (hb : ctx ⊢ B) :
    ctx ⊢ A ∗ B :=
  (Entails.of_eq (pers_dup ctx)).trans (sepConj_mono ha hb)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have heq : x = BitVec.ofNat 64 x.toNat := by simp
  rw [heq, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hx]

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_exists_4th {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem reaches_pure_in_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C inner rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ (inner ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((⌜P⌝ ∗ inner) ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

/-! ## 4. `<kem::Key<Public>>::serialize` & `<str as ToOwned>::to_owned` -/

@[expose] def kemPublicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost outLen ≤ physAvail ∧ mallocSlotsCost outLen ≤ slotsAvail⌝ ∗
    ptsTo rawPtr dq rawBs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    m.Heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)

#derive_abi_frames kemPublicKeySerializeSpec

theorem kem_public_key_serialize_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeKemPubSerializeAtom pl := hrm_ctx_kem_pub_ser hctx
  have hven_shim := hpl.no_veneers handshakeKemPubSerializeAtom.id 0x34
  have hven_alloc := hpl.no_veneers handshakeKemPubSerializeAtom.id 0x44
  have hven_mc := hpl.no_veneers handshakeKemPubSerializeAtom.id 0x68
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm
  have hmc := hrm_memcpy_uninit_ok (onExit := onExit) dq rawBs hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kemPublicKeySerializeSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hraw_bnd, hout_max, hphys, hslots⟩ => ?_
  subst hx0
  let outLen := 1 + rawBs.length
  have hout_lt63 : outLen < 2 ^ 63 := Nat.lt_of_le_of_lt hout_max max_malloc_req_lt_pow63
  have hraw_lt63 : rawBs.length < 2 ^ 63 := by dsimp [outLen] at hout_lt63; omega
  have hout_eq : BitVec.ofNat 64 rawBs.length + 1#64 = BitVec.ofNat 64 outLen := by
    apply BitVec.eq_of_toNat_eq
    dsimp [outLen] at hout_lt63 ⊢
    simp only [BitVec.toNat_ofNat]
    change (rawBs.length % 2 ^ 64 + 1) % 2 ^ 64 = (1 + rawBs.length) % 2 ^ 64
    omega
  have hout_toNat : (BitVec.ofNat 64 rawBs.length + 1#64).toNat = outLen := by
    rw [hout_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hout_bv_lt63 : (BitVec.ofNat 64 outLen).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_lt63
  sym_stack_alloc 48
  sym_steps
  rw [hx1]
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_branch hbr_tbz
    · sym_steps
      sym_call hshim
      sym_steps
      have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have hpure_alloc : 1 ≤ (BitVec.ofNat 64 rawBs.length + 1#64).toNat ∧
          (BitVec.ofNat 64 rawBs.length + 1#64).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
            (BitVec.ofNat 64 rawBs.length + 1#64).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 rawBs.length + 1#64).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 rawBs.length + 1#64).toNat ≤ slotsAvail := by
        rw [halign1, hout_toNat]; exact ⟨by omega, hout_max, by omega, by omega, hphys, hslots⟩
      sym_call halloc
      rw [hout_toNat]
      sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom
        simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · refine reaches_pure_4th fun ⟨hptr_nz, _, _, hptr_bnd⟩ => ?_
        have hsplit_u : ptsToUninit rb_ret.x0 outLen =
            (ptsToUninit rb_ret.x0 1 ∗ ptsToUninit (rb_ret.x0 + 1#64) rawBs.length) :=
          AtomSep.ptsToUninit_add (addr := rb_ret.x0) (m := 1) (n := rawBs.length)
            (by dsimp [outLen] at hptr_bnd; omega)
        sep_rw [Entails.of_eq hsplit_u]
        have h8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := rfl
        sym_steps
        rw [h8]
        sym_branch hbr_z
        · have hz : rawBs.length = 0 := by
            simp only [beq_iff_eq] at hbr_z
            have ht := congrArg BitVec.toNat hbr_z
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
          have hnil : rawBs = [] := List.eq_nil_of_length_eq_zero hz
          subst hnil
          simp only [List.length_nil, AtomSep.ptsToUninit_zero]
          sym_steps; sym_stack_free; sym_ret
          dsimp only [BoxSliceRegsOwn, outLen] at *
          simp only [List.length_cons, List.length_nil, Nat.succ_ne_zero, ↓reduceIte]
          sym_pack_post
        · have hnz : rawBs.length ≠ 0 := by
            intro hz; rw [List.eq_nil_of_length_eq_zero hz] at hbr_z; simp at hbr_z
          let bufPtr := rb_ret.x0
          have hbuf_nz : bufPtr ≠ 0#64 := hptr_nz
          have hbuf_bnd : bufPtr.toNat + outLen ≤ 2 ^ 64 := hptr_bnd
          sym_steps
          have hdst_mc : (bufPtr + 1#64).toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 := by
            have hadd1 : (bufPtr + 1#64).toNat = bufPtr.toNat + 1 := by
              rw [BitVec.toNat_add]
              change (bufPtr.toNat + 1) % 2 ^ 64 = bufPtr.toNat + 1
              dsimp [outLen] at hbuf_bnd; omega
            rw [hadd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            dsimp [outLen] at hbuf_bnd; omega
          have hsrc_mc : rb.x0.toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hraw_bnd
          have hlen_mc : rawBs.length = (BitVec.ofNat 64 rawBs.length).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          sym_call hmc
          sym_steps; sym_stack_free; sym_ret
          dsimp only [BoxSliceRegsOwn, outLen] at *
          have hcons_eq : (ptsTo bufPtr .full [8#8] ∗ ptsTo (bufPtr + 1#64) .full rawBs) =
              ptsTo bufPtr .full (0x08#8 :: rawBs) := by
            have happ := ptsTo_append (addr := bufPtr) (dq := .full)
              (bs1 := [0x08#8]) (bs2 := rawBs) (by simp; omega)
            simpa using happ.symm
          sep_rw [Entails.of_eq hcons_eq]
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [hout_eq, show rawBs.length + 1 = 1 + rawBs.length by omega]
          sym_pack_post
    · exfalso
      rw [hout_eq, getLsbD_63_false_of_toNat_lt hout_bv_lt63] at hbr_tbz
      simp at hbr_tbz

theorem pack_rustVecU8Own_full_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ bs.length ∧ bs.length < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hne0 : bs.length ≠ 0) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      block bufPtr bs.length) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hp ?_
  simp only [hne0, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero]
  sep_frame

theorem str_to_owned_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dqSrc bs physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded strToOwnedAtom pl := hrm_ctx_str_to_owned hctx
  have hven_shim := hpl.no_veneers strToOwnedAtom.id 0x1c
  have hven_alloc := hpl.no_veneers strToOwnedAtom.id 0x28
  have hven_mc := hpl.no_veneers strToOwnedAtom.id 0x3c
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm
  have hmc := hrm_memcpy_uninit_ok (onExit := onExit) dqSrc bs hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [strToOwnedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsret, hsrc, h1, hmax, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_call hshim
  sym_steps
  have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  have hpure_alloc : 1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
      (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
      mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
    rw [halign1, hlen_toNat]; exact ⟨h1, hmax, by omega, h1, hphys, hslots⟩
  sym_call halloc
  rw [hlen_toNat]
  sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom
    simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · refine reaches_pure_4th fun ⟨hptr_nz, _, _, hptr_bnd⟩ => ?_
    let bufPtr := rb_ret.x0
    have hbuf_nz : bufPtr ≠ 0#64 := hptr_nz
    have hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64 := hptr_bnd
    sym_steps
    have hdst_mc : bufPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; exact hbuf_bnd
    have hsrc_mc : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; exact hsrc
    have hlen_mc : bs.length = (BitVec.ofNat 64 bs.length).toNat := hlen_toNat.symm
    sym_call hmc
    sym_steps
    sym_stack_free
    sym_ret
    sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 bs.length) bufPtr).symm]
    have hpack := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := rb.x0)
      (bufPtr := bufPtr) (bs := bs) ⟨hsret, Nat.le_refl _, hlt63, hbuf_nz, hbuf_bnd⟩ (by omega)
    sep_rw [hpack]
    sym_pack_post

/-! ## 5. `drop_glue<process_prekey_impl::{closure#0}>` (`st ≤ 2`) & `try_decrypt_from_record::{closure#0}` -/

@[expose] def dropGlueProcessPrekeyImplNoopSpec (selfPtr : BitVec 64) (dq : Dfrac)
    (st : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ st.toNat ≤ 2⌝ ∗
    ptsToU8 (selfPtr + 0x15a#64) dq st
  post := fun _ _ =>
    ptsToU8 (selfPtr + 0x15a#64) dq st

#derive_abi_frames dropGlueProcessPrekeyImplNoopSpec

theorem drop_glue_process_prekey_impl_noop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueProcessPrekeyImplAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl := hrm_ctx_drop_ppi hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  refine reaches_pure_4th fun ⟨hx0, hst⟩ => ?_
  subst hx0
  have hcases : st = 0#8 ∨ st = 1#8 ∨ st = 2#8 := by
    have : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 := by omega
    rcases this with h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

@[expose] def tryDecryptFromRecordClosureSpec : AbiSpec where
  stackNeed := 432
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames tryDecryptFromRecordClosureSpec

theorem try_decrypt_from_record_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr tryDecryptFromRecordClosureAtom.id) ctx
      tryDecryptFromRecordClosureSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl :=
    hrm_ctx_try_decrypt_rec_closure hctx
  have hlog_pts : ctx ⊢ ptsToU64 (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym) .discarded 0#64 :=
    hlog
  have hctx2 : ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl ∗
      ptsToU64 (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym) .discarded 0#64 :=
    pers_pair hcode hlog_pts
  apply AbiCallOk.mono_ctx hctx2
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [tryDecryptFromRecordClosureSpec]
  sym_stack_alloc 432
  sym_steps
  sym_stack_free
  sym_ret

end LibsignalBinary.Proofs.Cli.HandshakeBase
