/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.AllocShims
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeRawVec
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.SmallClonePool
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
public import LibsignalBinary.Proofs.Cli.StoresDropSpe
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetDrop3
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import BugInjection.Proofs.Computational.Tier1a.MdpCommon
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
import GeneratedLean.CliAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import LibsignalBinary.Proofs.Cli.SmallClonePool2

/-!
# Narrow Context, Placement, & Core Helpers for `Historical/WeakState` (`WeakStateDecryptPrekeyBase`)

Provides `WeakStatePlacement`, `.rodata` / jump-table / `TryDecryptLoadedCtx`
extractors from `WeakStateDecryptPrekeyCtx`, narrow `drop_glue` / `log_failure`
/ `decode_varint` / `do_reserve` contracts, and `HandshakeSmallPool` without
requiring `CliHrmLoadedCtx`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd hiding ptsToU64_pair_eq
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_eight rawVecGrowCap_ge_req
)
open CryptoVerification.LibsignalProtoCodec (
  decodeVarint decodeVarint_encodeVarint encodeVarint
)
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  decodeVarintSlowSym maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom dropGlueProcessPrekeyImplNoopSpec
  getLsbD_63_false_of_toNat_lt handshakeBytesMergeAtom handshakeChainCloneAtom
  handshakeDecodeVarintAtom handshakeDecryptPrekeyAtom handshakeDoReserveAtom
  handshakeDropGlueSessionStructureAtom handshakeDropGlueSpeAtom
  handshakeFinishGrowAtom handshakeMessageMergeChainAtom
  messageDecryptPrekeyClosureAtom messageDecryptPrekeyJtAtom pers_pair
  reaches_contradict_false reaches_pure_4th
  tryDecryptFromRecordClosureAtom tryDecryptFromRecordClosureSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeRawVec (handshakeDoReserveFreshSpec)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  handshake_dr_fresh_ok handshake_fg_fresh_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.SmallClonePool
open LibsignalBinary.Proofs.Cli.SmallClonePool2
open LibsignalBinary.Proofs.Cli.SmallDeserPool3
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  codeAtomLoaded_rebindAtoms rebindPlAtoms reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  handshakeDecodeVarintSomeSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (chainCloneAtom)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeValSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms

/-! ## 1. Minimal `WeakStatePlacement` & Projections from `WeakStateDecryptPrekeyCtx` -/

/-- Minimal placement bundle matching the field names of `CliHrmPlacement` used
by the `Prev1` / `Prev2` / `WeakState` handshake proofs. -/
structure WeakStatePlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl
  no_veneers : ∀ id off, pl.veneerAt id off = none
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  sym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id
  shf_libsignal_cli_handshake_cst16_off50 :
    pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId =
      pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id
  shf_libsignal_cli_handshake_cst16_off70 :
    pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId =
      pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id

theorem weakStatePlacement_of_hrm {pl : LinkPlacement}
    (hpl : CliHrmPlacement pl) : WeakStatePlacement pl where
  runtime := hpl.runtime
  no_veneers := hpl.no_veneers
  sym_memcpy := hpl.sym_memcpy
  sym_memmove := hpl.sym_memmove
  shf_libsignal_cli_handshake_cst16_off50 :=
    hpl.shf_libsignal_cli_handshake_cst16_off50
  shf_libsignal_cli_handshake_cst16_off70 :=
    hpl.shf_libsignal_cli_handshake_cst16_off70

local macro "def_ws_ctx_code" nm:ident atom:ident : command => `(
  theorem $nm {pl : LinkPlacement} {ctx : SepProp}
      (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
      ctx ⊢ CodeAtomLoaded $atom pl :=
    Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))

local macro "def_ws_ctx_ro_bytes" nm:ident atom:ident : command => `(
  theorem $nm {pl : LinkPlacement} {ctx : SepProp}
      (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
      ctx ⊢ ptsTo (pl.atomAddr ($atom).id) .discarded ($atom).bytes :=
    Entails.trans
      (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl rfl))

def_ws_ctx_code ws_ctx_outer handshakeDecryptPrekeyAtom

theorem ws_ctx_mdp_win {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ wsMdpWins := by decide) :
    ctx ⊢ CodeAtomLoaded sub
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id sub.id startOff) :=
  Entails.trans hctx <|
    Entails.trans (by unfold WeakStateDecryptPrekeyCtx; sep_cancel)
      (subAtomsLoaded_mem hmem)

def_ws_ctx_code ws_ctx_decode_varint handshakeDecodeVarintAtom
def_ws_ctx_code ws_ctx_bytes_merge handshakeBytesMergeAtom
def_ws_ctx_code ws_ctx_do_reserve handshakeDoReserveAtom
def_ws_ctx_code ws_ctx_finish_grow handshakeFinishGrowAtom
def_ws_ctx_code ws_ctx_merge_chain handshakeMessageMergeChainAtom
def_ws_ctx_code ws_ctx_chain_clone handshakeChainCloneAtom

theorem ws_ctx_mdp_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    ctx ⊢ RODataAtomLoaded messageDecryptPrekeyJtAtom pl :=
  Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel)

def_ws_ctx_ro_bytes ws_ctx_lanon_17 lanon_f338034f43cf1bed19add95adef97012_17Atom
def_ws_ctx_ro_bytes ws_ctx_lanon_89 lanon_f338034f43cf1bed19add95adef97012_89Atom
def_ws_ctx_ro_bytes ws_ctx_cst16_20 libsignal_cli_handshake_cst16_off20Atom
def_ws_ctx_ro_bytes ws_ctx_cst16_30 libsignal_cli_handshake_cst16_off30Atom

theorem ws_ctx_cst16_20_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId)
      .discarded (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) := by
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off20Atom.bytes) (by decide)]
  exact ws_ctx_cst16_20 hctx

theorem ws_ctx_cst16_50_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId)
      .discarded (word128OfBytesLE libsignal_cli_handshake_cst16_off0Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id)
      .discarded libsignal_cli_handshake_cst16_off0Atom.bytes :=
    Entails.trans
      (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl rfl)
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off0Atom.bytes) (by decide)]
  change ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId) .discarded _
  rwa [show pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId =
    pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id from
      hpl.shf_libsignal_cli_handshake_cst16_off50]

theorem ws_ctx_cst16_70_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId)
      .discarded (word128OfBytesLE libsignal_cli_handshake_cst16_off10Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id)
      .discarded libsignal_cli_handshake_cst16_off10Atom.bytes :=
    Entails.trans
      (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl rfl)
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off10Atom.bytes) (by decide)]
  change ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId) .discarded _
  rwa [show pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId =
    pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id from
      hpl.shf_libsignal_cli_handshake_cst16_off70]

theorem ws_ctx_cst8_10_u64 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr cst8_off10AtomId) .discarded
      (word64OfBytesLE cst8_off10Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded cst8_off10Atom.bytes :=
    Entails.trans
      (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))
      (roDataAtomLoaded_noRelocs rfl rfl)
  dsimp only [ptsToU64]
  rwa [leBytes64_word64_exact (xs := cst8_off10Atom.bytes) (by decide)]

theorem ws_ctx_cst8_18_exists_u64 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    ctx ⊢ ∃ₛ w18 : BitVec 64, ptsToU64 (pl.atomAddr cst8_off18AtomId) .discarded w18 := by
  have hro : ctx ⊢ WeakStateCst8Off18Ctx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel)
  refine Entails.trans hro ?_
  unfold WeakStateCst8Off18Ctx
  refine AtomSep.sepExists_elim fun bs8 => pure_sepConj_elim_left fun hlen => ?_
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ (word64OfBytesLE bs8 0))
  dsimp only [ptsToU64]
  rw [leBytes64_word64_exact hlen]
  exact Entails.rfl

theorem ws_memcpy_uninit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : WeakStatePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  mdp_memcpy_uninit_ok dq srcBs hpl.runtime hrt

/-! ## 2. Narrow `drop_glue` & `try_decrypt_from_record` Closure Contracts -/

theorem ws_drop_glue_ppi_noop_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueProcessPrekeyImplAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) :=
  mdp_drop_glue_ppi_noop_ok selfPtr dq st
    (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))

theorem ws_drop_glue_spe_val_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal)
    (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail
        m.freeStackNeed) :=
  mdp_drop_glue_spe_val_ok m selfPtr rv physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))
    (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel)) hrt hm

theorem ws_drop_glue_session_structure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat)
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa
        m.freeStackNeed) :=
  mdp_drop_glue_session_structure_ok m selfPtr sd pa sa hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel))
    (Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel)) hrt hm

theorem ws_try_decrypt_from_record_closure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr tryDecryptFromRecordClosureAtom.id) ctx
      tryDecryptFromRecordClosureSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl :=
    Entails.trans hctx (by unfold WeakStateDecryptPrekeyCtx; sep_cancel)
  have hlog_pts : ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
    hlog
  have hctx2 : ctx ⊢ CodeAtomLoaded tryDecryptFromRecordClosureAtom pl ∗
      ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
    pers_pair hcode hlog_pts
  apply AbiCallOk.mono_ctx hctx2
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [tryDecryptFromRecordClosureSpec]
  sym_stack_alloc 432
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 3. Narrow `decode_varint`, `do_reserve`, & `HandshakeSmallPool` -/

private def wsVarintPairs : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_225AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_101AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_226AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_102AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_227AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_103AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_228AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_104AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_229AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_105AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_230AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_106AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_231AtomId,
     LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_107AtomId) ]

private theorem ws_spqr_decodeVarintAux_eq_cli :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8)),
      fuel + idx = 10 → idx < 10 →
      (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc bs with
       | .ok p => some p | .error _ => none) =
        CryptoVerification.LibsignalProtoCodec.decodeVarintAux idx acc bs
  | 0, _, _, _, h, hlt => by omega
  | fuel + 1, idx, acc, [], _, _ => rfl
  | fuel + 1, idx, acc, b :: rest, hsum, _ => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux
      CryptoVerification.LibsignalProtoCodec.decodeVarintAux
    by_cases h9 : idx = 9
    · subst h9; simp only [beq_self_eq_true, ↓reduceIte, show 7 * 9 = 63 from rfl]
      by_cases hb2 : b ≥ 0x02#8
      · have hle : 2 ≤ b.toNat := BitVec.le_def.mp hb2
        simp only [hb2, ↓reduceIte]; split <;> [simp [hle]; rfl]
      · have hlt : b.toNat < 2 := by
          have : ¬ (2 ≤ b.toNat) := fun h => hb2 (BitVec.le_def.mpr h); omega
        have h127 : (0x7f#8 : BitVec 8) = 127 := rfl
        have h7f : (b &&& 0x7f#8) = b := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (0x7f#8).toNat = 127 from rfl]
          have : b.toNat = 0 ∨ b.toNat = 1 := by omega
          rcases this with h | h <;> simp [h]
        simp only [hb2, ↓reduceIte, show b.toNat ≤ 127 by omega, show ¬ (2 ≤ b.toNat) by omega,
          and_false, ← h127, h7f]
    · have hne9 : (idx == 9) = false := beq_false_of_ne h9
      have h127 : (0x7f#8 : BitVec 8) = 127 := rfl
      simp only [hne9, Bool.false_eq_true, ↓reduceIte, h9, false_and,
        show 7 * idx = idx * 7 by omega, ← h127]
      by_cases hb80 : b < 0x80#8
      · have hlt80 : b.toNat < 128 := BitVec.lt_def.mp hb80
        simp only [hb80, ↓reduceIte, show b.toNat ≤ 127 by omega]
      · have hge80 : 128 ≤ b.toNat := by
          have : ¬ (b.toNat < 128) := fun h => hb80 (BitVec.lt_def.mpr h); omega
        simp only [hb80, ↓reduceIte, show ¬ (b.toNat ≤ 127) by omega]
        exact ws_spqr_decodeVarintAux_eq_cli fuel (idx + 1) _ rest (by omega) (by omega)

private theorem ws_inner0_wire_eq_proto (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) :
    LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] =
      ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] := by
  unfold LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn ProstDecodeErrorInnerOwn
  congr 1; funext stackPtr
  simp only [LibsignalBinary.Proofs.Wire.Prost.ProstStackBufOwn,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn, Nat.lt_irrefl, ↓reduceIte]
  rfl

set_option maxRecDepth 2048 in
theorem ws_handshake_decode_varint_some_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs bs' : List (BitVec 8)) (val : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeDecodeVarintAtom.id) ctx
      (handshakeDecodeVarintSomeSpec m bufPtrPtr slicePtr dataPtr dq bs bs' val physAvail slotsAvail) := by
  let pl' := rebindPlAtoms pl wsVarintPairs
  have hcode' : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom pl' :=
    Entails.trans (ws_ctx_decode_varint hctx)
      (codeAtomLoaded_rebindAtoms handshakeDecodeVarintAtom
        LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom pl wsVarintPairs rfl rfl rfl rfl rfl)
  have herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl'.symAddr LibsignalBinary.Proofs.Spqr.Defs.extProstDecodeErrorFromSym) ctx
        (LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
          m.Heap m.Block kindPtr .full kindBytes pa sa m.mallocStackNeed) := fun kp kb pa sa => by
    have hspec : LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
        m.Heap m.Block kp .full kb pa sa m.mallocStackNeed =
        prostDecodeErrorFromCallSpec m.Heap m.Block kp .full kb pa sa (32 + m.mallocStackNeed) := by
      unfold LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec prostDecodeErrorFromCallSpec
      congr 1; funext _ rb'; rw [ws_inner0_wire_eq_proto]
    rw [hspec]; exact hwire.prost_err_from_ok kp .full kb pa sa
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeDecodeVarintSomeSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hdec, hbs_lt, hp, hs⟩ => ?_
  have hspqr := LibsignalBinary.Proofs.Spqr.ProtoVarintDec.prost_decode_varint_of_code
    (pl := pl') m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed
    hbs_lt hcode' (hpl.no_veneers handshakeDecodeVarintAtom.id 0x1c8)
    (hpl.no_veneers handshakeDecodeVarintAtom.id 0x1e0)
    (fun hbud => AbiCallOk.conseq
      (by dsimp [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec, decodeVarintSlowCallSpec]; omega)
      (fun r => by
        dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec, decodeVarintSlowCallSpec]
        exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hbud Entails.rfl)))))
      (fun _ _ => by
        dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec, decodeVarintSlowCallSpec,
          LibsignalBinary.Proofs.Spqr.Varint.DecodeVarintSlowPost,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.DecodeVarintSlowPost]
        cases CryptoVerification.LibsignalTripleRatchet.varintSlow bs with
        | some p => exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_elim_right _ _))))
        | none =>
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (AtomSep.sepExists_mono fun padBs => sepConj_mono_right _ ?_)))
          rw [ws_inner0_wire_eq_proto]; exact Entails.rfl)
      hslow)
    herr_from
  have hspqr_dec : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs = .ok (val, bs') := by
    have heq := ws_spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by decide)
    change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with | .ok p => some p | .error _ => none) =
      decodeVarint bs at heq
    rw [hdec] at heq
    cases hsd : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
    | error e => rw [hsd] at heq; cases heq
    | ok p => rw [hsd] at heq; exact congrArg Except.ok (Option.some.inj heq)
  have hcall := hspqr rb (160 + m.mallocStackNeed) hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec] at hcall
  rw [hspqr_dec] at hcall
  refine Reaches.mono_pre ?_ hcall
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨hx0, hp, hs⟩ Entails.rfl)))

theorem ws_handshake_decode_varint_encode_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (val : BitVec 64) (rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq
        (encodeVarint val ++ rest)
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeDecodeVarintAtom.id) ctx
      (handshakeDecodeVarintEncodeSpec m bufPtrPtr slicePtr dataPtr dq val rest physAvail slotsAvail) := by
  have hok := ws_handshake_decode_varint_some_ok m bufPtrPtr slicePtr dataPtr dq
    (encodeVarint val ++ rest) rest val physAvail slotsAvail hpl hctx hwire hslow
  have hdec := decodeVarint_encodeVarint val rest
  have hlen : (encodeVarint val ++ rest).length - rest.length = (encodeVarint val).length := by
    rw [List.length_append, Nat.add_sub_cancel]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hcall := hok rb (160 + m.mallocStackNeed) hsp (Nat.le_refl _)
  dsimp only [handshakeDecodeVarintSomeSpec, handshakeDecodeVarintEncodeSpec] at hcall ⊢
  rw [hlen] at hcall
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))) hcall
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ =>
    pure_sepConj_intro_left ⟨h1, hdec, h2, h3, h4⟩ Entails.rfl

theorem ws_handshake_do_reserve_fresh_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (handshakeDoReserveFreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) :=
  handshake_dr_fresh_ok m selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed
    hpl.no_veneers (ws_ctx_do_reserve hctx)
    (fun outPtr =>
      handshake_fg_fresh_ok m outPtr physAvail slotsAvail m.mallocStackNeed
        hpl.no_veneers (ws_ctx_finish_grow hctx)
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
        (hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm))

private theorem ws_sp64_sret_props {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64) ≠ 0#64 ∧ ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

private theorem ws_bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : BitVec.ofNat 64 y < BitVec.ofNat 64 x ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx]
  by_cases h : y < x
  · simp [hlt_iff, h, Nat.max_eq_left (Nat.le_of_lt h)]
  · simp [hlt_iff, h, Nat.max_eq_right (Nat.le_of_not_lt h)]

private theorem ws_grow_cap_reg_small64 {x1 x2 : BitVec 64}
    (h64 : rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then (0#64 : BitVec 64)
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (rawVecGrowCap 0 (x1.toNat + x2.toNat)) := by
  have hreq_le := rawVecGrowCap_ge_req 0 (x1.toNat + x2.toNat)
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  dsimp only
  have hubfm : (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then (0#64 : BitVec 64)
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = 0#64 := rfl
  simp only [decide_eq_true_eq, hsum_eq, hubfm]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ws_bv_max_if hsum_lt (by omega)]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) 0 < 2 ^ 64 := by simp only [Nat.max_def]; split <;> omega
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 from rfl,
    ws_bv_max_if hm1_lt (by omega)]
  rfl

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  finishGrowU8Small64Spec_frameX16 finishGrowU8Small64Spec_frameX30 in
theorem ws_handshake_finish_grow_small64_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8Small64Spec heap block outPtr physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl := ws_ctx_finish_grow hctx
  have hven_shim := hpl.no_veneers handshakeFinishGrowAtom.id 0x54
  have hven_alloc := hpl.no_veneers handshakeFinishGrowAtom.id 0x60
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [finishGrowU8Small64Spec]
  refine reaches_pure_4th fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnew64, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : rb.x3.toNat < 2 ^ 63 := by omega
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32; sym_steps; sym_branch hbr_bit63
  · exfalso; rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63; exact Bool.false_ne_true hbr_bit63
  · sym_steps; sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso; simp only [beq_iff_eq] at hbr_new0; have hz : rb.x3.toNat = 0 := by rw [hbr_new0]; rfl
        omega
      · sym_call hshim; sym_steps
        have hpure_alloc : 1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 64 ∧
            BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
            DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail :=
          ⟨hnew1, hnew64, rfl, hphys, hslots⟩
        sym_call halloc; sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [rb_ret.x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
    · exfalso; simp only [beq_eq_false_iff_ne] at hbr_old0; exact hbr_old0 hx1

attribute [local simp] finishGrowU8Small64Spec_frameX16 finishGrowU8Small64Spec_frameX30 in
theorem ws_handshake_do_reserve_small64_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (handshakeDoReserveSmall64Spec heap block selfPtr oldPtr physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl := ws_ctx_do_reserve hctx
  have hven_fg := hpl.no_veneers handshakeDoReserveAtom.id 0x40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [handshakeDoReserveSmall64Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hcap64, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
  have hreq_le := rawVecGrowCap_ge_req 0 (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := by omega
  have hcap_lt64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  sep_rw [Entails.of_eq (LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps; rw [ws_grow_cap_reg_small64 hcap64]
    obtain ⟨hout_nz, hout_al, hout_bnd⟩ := ws_sp64_sret_props hsp hsp_bound
    have hpure_fg : ((rb.sp - 64#64) + 8#64) = ((rb.sp - 64#64) + 8#64) ∧
        ((rb.sp - 64#64) + 8#64) ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
        ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ 0#64 = 0#64 ∧
        1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ 64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail := by
      rw [hcap_toNat]; exact ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, by omega, hcap64, hphys, hslots⟩
    dsimp only [newCap] at hcap_toNat hpure_fg
    have hfg := ws_handshake_finish_grow_small64_ok heap block ((rb.sp - 64#64) + 8#64)
      physAvail slotsAvail allocStackNeed hpl hctx hrt_ctx hrt halloc
    sym_call hfg; rw [hcap_toNat]
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq]; sym_ret; sym_pack_post [newPtr]

private def wsChainCloneRemap : PlRemap :=
  { atoms := [(chainCloneAtom.id, .atom handshakeChainCloneAtom.id 0)] }

private theorem wsChainClone_twin_ok :
    checkTwinCodeAtom wsChainCloneRemap handshakeChainCloneAtom chainCloneAtom = true := by
  decide +kernel

theorem ws_handshakeSmallPool_of_mkMallocngIface {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (hpl : WeakStatePlacement pl) (hwireMod : WireSatisfiesModule pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    HandshakeSmallPool onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) := by
  refine ⟨SmallClonePoolHeap γ pl,
    { mono := smallClonePoolHeap_mono
      enter := enter_smallClonePool γ pl
      exit := exit_smallClonePool γ pl
      alloc_std_ok := fun pa sa =>
        rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs
          randPtr rand16 secureByte γ hpl.runtime hrt hm pa sa
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa => by
        have hraw := amortized_chain_clone_raw_ok (pl := wsChainCloneRemap.apply pl)
          (SmallClonePoolHeap γ pl) (VerifiedLibraries.Mallocng.MallocngBlock γ)
          4880 srcBlock sretPtr srcPtr dq ch pa sa
          (ctx_codeAtomLoaded_of_checkTwin (ws_ctx_chain_clone hctx) wsChainClone_twin_ok)
          (wsChainCloneRemap.apply_no_veneers hpl.no_veneers chainCloneAtom.id)
          (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
          (fun bs => ws_memcpy_uninit_ok (onExit := onExit) (pl := pl) dq bs hpl hrt)
          smallClonePoolHeap_mono
          (fun pa' sa' =>
            rust_alloc_amortized_in_runtime_ctx (onExit := onExit) (pl := pl)
              hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl.runtime hrt hm pa' sa')
        have haddr : (wsChainCloneRemap.apply pl).atomAddr chainCloneAtom.id =
            pl.atomAddr handshakeChainCloneAtom.id := by
          rw [wsChainCloneRemap.apply_atomAddr_of_lookup pl _ (t := .atom handshakeChainCloneAtom.id 0) (by decide)]
          simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        rw [haddr] at hraw
        exact hraw
      deser_pool := ⟨mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
        fun _ => rfl,
        fun gid0 => by rw [mkDeserPoolIface_ctx_eq]; exact hm,
        fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => by simp,
        fun pa sa => enter_deserPoolHeap γ pl (Nat.le_refl _) (Nat.le_refl _),
        fun gid0 pa sa => exit_deserPoolHeap γ pl gid0 pa sa,
        fun gid0 hw => protocolExtWire_reheap hw hwireMod hwireCtx hpl.runtime hrt
          (by rw [mkDeserPoolIface_ctx_eq]; exact hm) (by simp),
        fun gid0 pa sa => rust_alloc_small64_deserPool_ok hplM muslDeps auxvPtr pairs
          randPtr rand16 secureByte γ hpl.runtime hrt hm gid0 pa sa⟩ }⟩

/-! ## 4. Sub-Atom Entry & Jump-Table Helpers -/

theorem reaches_with_wsMdp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx P rest : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hmem : (startOff, subAtom) ∈ wsMdpWins := by decide)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [SepPersistent ctxSub] →
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + offBv) P post :=
  reaches_with_subWindow subAtom startOff localOff hven
    (ws_ctx_mdp_win hctx hmem) hoff hperm hk

private theorem ws_mdp_jt_slice_eq {idx : Nat} (hle : idx ≤ 14) :
    idx + 1 ≤ messageDecryptPrekeyJtAtom.size ∧
    (messageDecryptPrekeyJtAtom.bytes.drop idx).take 1 =
      [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] := by
  have hdec : ∀ i : Nat, i ≤ 14 →
      i + 1 ≤ messageDecryptPrekeyJtAtom.size ∧
      (messageDecryptPrekeyJtAtom.bytes.drop i).take 1 =
        [messageDecryptPrekeyJtAtom.bytes.getD i 0#8] := by decide
  exact hdec idx hle

theorem reaches_with_ws_jt_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx ctxSub P : SepProp} [SepPersistent ctxSub] {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl) (idx : Nat) (hle : idx ≤ 14)
    (hsub_ctx : ctxSub ⊢ ctx)
    (hk :
      let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_209c.id 0x209c
      Reaches onExit pc
        (ctxSub ∗ ptsTo (plSub.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId +
          BitVec.ofNat 64 idx) .discarded [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] ∗ P) post) :
    Reaches onExit pc (ctxSub ∗ P) post := by
  obtain ⟨hsz, htake⟩ := ws_mdp_jt_slice_eq hle
  let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_209c.id 0x209c
  have haddr : plSub.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId =
      pl.atomAddr messageDecryptPrekeyJtAtom.id :=
    shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id wsMdpWin_209c.id
      messageDecryptPrekeyJtAtom.id 0x209c (by decide)
  have hslice : RODataAtomLoaded messageDecryptPrekeyJtAtom pl ⊢
      ptsTo (plSub.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId +
        BitVec.ofNat 64 idx) .discarded [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] := by
    rw [haddr, ← htake]; exact roDataAtomLoaded_extract_slice hsz
  have hro := Entails.trans hsub_ctx (Entails.trans (ws_ctx_mdp_jt hctx) hslice)
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctxSub)) (sepConj_mono_right ctxSub hro)
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left P hdup) (Entails.of_eq (sepConj_assoc _ _ _))) hk

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
