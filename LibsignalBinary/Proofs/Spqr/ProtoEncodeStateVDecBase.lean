/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
public import ProofLib.IPM
public import ProofLib.VDec.IR.Syntax
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
public import GeneratedLean.VDec.SpqrPqEncodeToVecDecomp -- proof-setup: allow-public-import
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLen
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 Base (`ProtoEncodeStateVDecBase`)

Shared ProofLib V2 infrastructure for `PqRatchetState::encode_to_vec` (`spqrPqEncodeToVecIR`):
- Dead-block pruning (`deadPqEncBlocks`), O(1) shard block lookup, and O(1) `CallCfg.checkCall`,
- `PqEncDeps` callee dependency bundle with V2 `FnSpecAt` adapters,
- Native V2 `wpBlock`/`wpOps` stepping tactics (`pq_enter`, `pq_steps`, `pq_call_*`,
  `open_vec_push`, `close_vec_byte`, `step_bytes_field`, `step_epoch_field`),
- Pure protobuf / hardware `CLZ` / bitvector branch lemmas,
- Generic `Dfrac`-polymorphic V2 peek/unpeek combinators (`wp_peek_opt_niche1`, `wp_peek_opt_niche2`),
- Shared epilogue `B87` and shared `V1State` poly tail blocks (`B128`, `B220`, `B261`, `B285`, `B286`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit addPState subPState
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepImp_intro sepImp_mp pers_dup bupd_intro Reaches
)
open AtomSep.ObjLink (AtomId LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded TargetRef)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB VersionNegotiationPB
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State PqRatchetState
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint64Field encodeInt32Field
  encodeBytesField encodeBytesUncond encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  varintLen_bounds hwVarintLen_eq_ofNat_varintLen protoEncodedLenVarint_eq_varintLen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
  EpochDirectionPBOwn ChainEpochPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom pqRatchetEncodeToVecJtAtom encodeToVecOffs
  ProtoEncodePlacement ProtoEncodeCodeCtx veneer_none_of_all roData_ptsTo_full
  SpqrByteVecCapOwn uninit_split_at prostEncodeVarintCapSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv64_ofNat_add_one prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts bv64_ofNat_add bv64_len_toNat bv64_dst_bound
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLen (
  enc_len_epoch_ok enc_len_chain_ok enc_len_ch_header_sent_ok
  enc_len_ch_ct1_sampled_ok enc_len_v1_state_ok
  enc_len_poly_encoder_ok enc_len_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (hw_clz_lsr6_eq_varintLen msg_wrap_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (
  SepElim peek_byteVec peek_polyEncoder peek_polyDecoder
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (
  ctx_encoded_len_of_encode memcpy_uninit_in_ctx
  prost_msg_encode_chain_params_ok prost_msg_encode_authenticator_ok
  prost_msg_encode_epoch_direction_ok prost_msg_encode_poly_decoder_ok
  prost_msg_encode_poly_encoder_ok prost_msg_encode_uc_ek_sent_ct1_recv_ok
  prost_msg_encode_uc_ct1_sent_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  memcpyUninitV2Spec fnSpecAt_memcpyUninit rdlAllocV2Spec fnSpecAt_rdlAlloc
  rustNoAllocShimV2Spec fnSpecAt_rustNoAllocShim encLenV2Spec
  v2_wpBlock_enter v2_wpOps_pure_eq v2_wpOps_load64 v2_wpOps_load32_u32 v2_wpOps_load32_s64
  v2_wpOps_loadPair64_u64 v2_wpOps_loadQ v2_wpOps_load16_u32_slice
  v2_wpOps_nil_jump v2_wpOps_nil_condBr v2_wpOps_nil_switch
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs (
  encodeVarintV2Spec msgEncodeFixedV2Spec msgEncodeDyn0V2Spec msgEncodeDyn1V2Spec chainParamsV2Spec
  fnSpecAt_encLen fnSpecAt_encodeVarint fnSpecAt_msgEncodeFixed
  fnSpecAt_msgEncodeDyn0 fnSpecAt_msgEncodeDyn1 fnSpecAt_chainParams
)
open GeneratedLean.VDec.SpqrPqEncodeToVecDecomp (
  spqrPqEncodeToVecMachCFG spqrPqEncodeToVecHints spqrPqEncodeToVecIR
  spqrPqEncodeToVec_shard0_irs spqrPqEncodeToVec_shard1_irs spqrPqEncodeToVec_shard2_irs
  spqrPqEncodeToVec_ir_87 spqrPqEncodeToVec_ir_128 spqrPqEncodeToVec_ir_220
  spqrPqEncodeToVec_ir_261 spqrPqEncodeToVec_ir_285 spqrPqEncodeToVec_ir_286
)
open VDec.IR (BasicBlock BlockId IRFn Op SymId Val allocasUninit envGet envGetList)
open VDec.V2 (
  CallCfg wpBlock wpOps wpOps_store_uninit wpOps_store_full wpOps_storePair64_uninit
  wpOps_storeQ_uninit wpOps_call wpOps_nil wpTerm wpSwitch abiValsOfVals abiValOfVal
)
open VDec.High (
  fuse_add_EQ fuse_add_NE fuse_add_CS fuse_add_CC
  fuse_sub_EQ fuse_sub_CC fuse_sub_HI fuse_sub_LS
)

/-! ## 1. Dead Blocks, O(1) Shard/CFG Lookups, & V2 Callee Dependencies -/

/-- All cold `do_reserve_and_handle` (`sym 11`) and `.unreachable` panic blocks. -/
@[expose] def deadPqEncBlocks : List BlockId :=
  [25, 26, 38, 74, 96, 100, 120, 132, 139, 146, 157, 161, 165, 169, 173, 177, 181, 185] ++
    List.range' 287 69

@[expose] def pqEncIR : IRFn := spqrPqEncodeToVecIR.markDeadBlocks deadPqEncBlocks

@[expose] def pqEncMachCFG : VDec.Lift.FnMachCFG :=
  spqrPqEncodeToVecMachCFG.markDeadBlocks deadPqEncBlocks

abbrev pqEncCfg (pl : LinkPlacement) (allocSN : Nat) : CallCfg :=
  CallCfg.ofFn pl pqEncMachCFG spqrPqEncodeToVecHints (max 176 allocSN) .sysv

/-- Core ProofLib V2 block judgment for `spqrPqEncodeToVec` (`PqEncWP`). -/
abbrev PqEncWP {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (allocSN : Nat) (ab : Nat → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val) (P : SepProp)
    (tailPost : List Val → SepProp := post) : Prop :=
  P ⊢ ctx -∗ wpBlock onExit (pqEncCfg pl allocSN) pqEncIR ab post bid args tailPost

theorem pqEnc_liveOffs_sub :
    ∀ off ∈ pqEncMachCFG.liveCallOffsets, off ∈ encodeToVecOffs := by decide +kernel
theorem pqEnc_noGot : spqrPqEncodeToVecMachCFG.gotTargets = [] := by decide +kernel
theorem pqEnc_entry0 : spqrPqEncodeToVecMachCFG.entryOff = 0 := by decide +kernel
theorem pqEnc_strong : VDec.V2.allSigsStrong spqrPqEncodeToVecMachCFG.symSigs = true := by
  decide +kernel
theorem pqEnc_chkShape :
    VDec.V2.checkFnCallSpecShape spqrPqEncodeToVecMachCFG spqrPqEncodeToVecHints spqrPqEncodeToVecIR
      (AtomSep.ABI.V2.RegLoc.gprs 2) (AtomSep.ABI.V2.RegLoc.gprs 0) = true := by decide +kernel

private theorem getElem?_markDeadIRBlocksAux (dead : List BlockId) :
    ∀ (idx k : Nat) (bs : List BasicBlock),
      dead.contains (idx + k) = false → (VDec.Lift.markDeadIRBlocksAux dead idx bs)[k]? = bs[k]?
  | _, _, [], _ => rfl
  | idx, 0, _ :: _, h => by
    simp only [Nat.add_zero] at h
    simp only [VDec.Lift.markDeadIRBlocksAux, List.getElem?_cons_zero, h, Bool.false_eq_true,
      ↓reduceIte]
  | idx, k + 1, _ :: rest, h => by
    simp only [VDec.Lift.markDeadIRBlocksAux, List.getElem?_cons_succ]
    exact getElem?_markDeadIRBlocksAux dead (idx + 1) k rest (by rwa [Nat.add_right_comm])

private theorem shard0_len : spqrPqEncodeToVec_shard0_irs.length = 91 := rfl
private theorem shard1_len : spqrPqEncodeToVec_shard1_irs.length = 89 := rfl
private theorem shard2_len : spqrPqEncodeToVec_shard2_irs.length = 108 := rfl

theorem pqEncIR_blk_s0 (i : Nat) (hi : i < 91) (hnd : deadPqEncBlocks.contains i = false)
    {b : BasicBlock} (hb : spqrPqEncodeToVec_shard0_irs[i]? = some b) :
    pqEncIR.blocks[i]? = some b := by
  dsimp only [pqEncIR, VDec.IR.IRFn.markDeadBlocks]
  rw [getElem?_markDeadIRBlocksAux deadPqEncBlocks 0 i _ (by simpa using hnd)]
  dsimp only [spqrPqEncodeToVecIR]; simp only [List.append_eq]
  rw [List.getElem?_append_left (by rw [List.length_append, shard0_len, shard1_len]; omega),
      List.getElem?_append_left (by rw [shard0_len]; omega)]
  exact hb

theorem pqEncIR_blk_s1 (i : Nat) (hi1 : 91 ≤ i) (hi2 : i < 180)
    (hnd : deadPqEncBlocks.contains i = false)
    {b : BasicBlock} (hb : spqrPqEncodeToVec_shard1_irs[i - 91]? = some b) :
    pqEncIR.blocks[i]? = some b := by
  dsimp only [pqEncIR, VDec.IR.IRFn.markDeadBlocks]
  rw [getElem?_markDeadIRBlocksAux deadPqEncBlocks 0 i _ (by simpa using hnd)]
  dsimp only [spqrPqEncodeToVecIR]; simp only [List.append_eq]
  rw [List.getElem?_append_left (by rw [List.length_append, shard0_len, shard1_len]; omega),
      List.getElem?_append_right (by rw [shard0_len]; omega), shard0_len]
  exact hb

theorem pqEncIR_blk_s2 (i : Nat) (hi1 : 180 ≤ i) (hi2 : i < 288)
    (hnd : deadPqEncBlocks.contains i = false)
    {b : BasicBlock} (hb : spqrPqEncodeToVec_shard2_irs[i - 180]? = some b) :
    pqEncIR.blocks[i]? = some b := by
  dsimp only [pqEncIR, VDec.IR.IRFn.markDeadBlocks]
  rw [getElem?_markDeadIRBlocksAux deadPqEncBlocks 0 i _ (by simpa using hnd)]
  dsimp only [spqrPqEncodeToVecIR]; simp only [List.append_eq]
  rw [List.getElem?_append_right (by rw [List.length_append, shard0_len, shard1_len]; omega),
      List.length_append, shard0_len, shard1_len,
      List.getElem?_append_left (by rw [shard2_len]; omega)]
  exact hb

theorem pqEnc_symAddr_of_getElem? {pl : LinkPlacement} {aSN : Nat} {sym : SymId}
    {t : TargetRef} {ac rc : Nat}
    (h : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, ac, rc) := by rfl) :
    (pqEncCfg pl aSN).symAddr sym = pl.targetBase t := by
  dsimp only [pqEncCfg, CallCfg.ofFn, pqEncMachCFG, VDec.Lift.FnMachCFG.markDeadBlocks,
    VDec.V2.symAddrOfSigs]
  rw [h]

theorem pqEnc_symAddr_of_atom {pl : LinkPlacement} {aSN : Nat} {sym : SymId}
    {id : AtomId} {ac rc : Nat}
    (h : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (.atom id 0, ac, rc) := by rfl) :
    (pqEncCfg pl aSN).symAddr sym = pl.atomAddr id := by
  rw [pqEnc_symAddr_of_getElem? h]; exact BitVec.add_zero _

theorem symAddr_jt (pl : LinkPlacement) (aSN : Nat) :
    (pqEncCfg pl aSN).symAddr 28 = pl.atomAddr pqRatchetEncodeToVecJtAtom.id :=
  pqEnc_symAddr_of_atom (sym := 28)

private theorem pqEnc_sretSyms : pqEncMachCFG.sretSyms = [] := rfl
private theorem pqEnc_symSimdSigs : pqEncMachCFG.symSimdSigs = [] := rfl

theorem pqEnc_checkCall {pl : LinkPlacement} {aSN : Nat} {sym : SymId}
    {t : TargetRef} {nArgs nRets stack : Nat}
    (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, nArgs, nRets) := by rfl)
    (hnA : nArgs ≤ 8 := by decide) (hnR : nRets ≤ 2 := by decide)
    (hstk : stack ≤ max 176 aSN := by omega) :
    (pqEncCfg pl aSN).checkCall (some sym) nArgs nRets (.c nArgs nRets stack .sysv) false
      ((pqEncCfg pl aSN).symSimdSig sym).1 0 = true := by
  have hsimd : (pqEncCfg pl aSN).symSimdSig sym = (0, 0) := by
    dsimp only [pqEncCfg, CallCfg.ofFn]; rw [pqEnc_symSimdSigs]; rfl
  have hsymSig : (pqEncCfg pl aSN).symSig? sym = some (nArgs, nRets) := by
    dsimp only [pqEncCfg, CallCfg.ofFn, pqEncMachCFG, VDec.Lift.FnMachCFG.markDeadBlocks,
      VDec.V2.symSigOfSigs]
    rw [hsig]
  have hsimd8 : (pqEncCfg pl aSN).8 sym = (0, 0) := hsimd
  unfold CallCfg.checkCall
  rw [show (pqEncCfg pl aSN).sretSyms = [] from pqEnc_sretSyms, hsimd]
  dsimp only [VDec.V2.symSigMatches]
  rw [hsymSig, show (pqEncCfg pl aSN).maxCalleeStack = max 176 aSN from rfl,
      show (pqEncCfg pl aSN).flavor = .sysv from rfl]
  simp [CallSig.fitsCall, CallSig.c, AtomSep.ABI.V2.RegLoc.simds, hsimd8, hnA, hnR, hstk,
    show (AtomSep.AbiFlavor.sysv == AtomSep.AbiFlavor.sysv) = true from rfl]

/-- Callee dependency bundle for `spqrPqEncodeToVec` (`PqRatchetState::encode_to_vec`). -/
structure PqEncDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctx : SepProp) (dq : Dfrac)
    (physAvail slotsAvail allocStackNeed : Nat) : Prop where
  hpl : ProtoEncodePlacement pl
  hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  hctx : ctx ⊢ ProtoEncodeCodeCtx pl
  hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
    (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)

theorem abiCallOk_with_roData {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : ObjDataAtom} {spec : AbiSpec}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hok : AbiCallOk onExit addr ctx { spec with
      pre := fun rb => spec.pre rb ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes })
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    AbiCallOk onExit addr ctx spec := fun rb cap hsp hcap => by
  refine Reaches.mono_pre ?_ (hok rb cap hsp hcap)
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  dsimp only; exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

/-! ### V2 Callee `CallSpec` & `PqEncDeps` `FnSpecAt` Getters -/

namespace PqEncDeps

section DepsGetters
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
  {dq : Dfrac} {pa sa aSN : Nat} (d : PqEncDeps m ctx dq pa sa aSN)
include d

theorem fnSpec_alloc :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 0) (rdlAllocV2Spec m.Heap m.Block pa sa aSN) := by
  rw [pqEnc_symAddr_of_getElem? (sym := 0)]; exact fnSpecAt_rdlAlloc d.halloc

theorem fnSpec_shim :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 1) rustNoAllocShimV2Spec := by
  rw [pqEnc_symAddr_of_getElem? (sym := 1)]; exact fnSpecAt_rustNoAllocShim d.hshim

theorem fnSpec_memcpy (srcBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 2) (memcpyUninitV2Spec dq srcBs) := by
  rw [pqEnc_symAddr_of_getElem? (sym := 2)]
  exact fnSpecAt_memcpyUninit (memcpy_uninit_in_ctx dq srcBs d.hsym_memcpy d.hmemcpy)

theorem fnSpec_varint (val vp bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 3) (encodeVarintV2Spec val vp bp cap bs) := by
  rw [pqEnc_symAddr_of_atom (sym := 3)]
  have hc : ctx ⊢ CodeAtomLoaded ProtoVarintBase.encodeVarintAtom pl :=
    Entails.trans d.hctx (by unfold ProtoEncodeCodeCtx ProtoVarintBase.ProtoVarintCodeCtx; sep_cancel)
  exact fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok val vp bp cap bs hc)

theorem fnSpec_chainParams (tag : BitVec 32) (p : ChainParamsPB) (vp bp : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 4) (chainParamsV2Spec tag p vp bp cap bs) := by
  rw [pqEnc_symAddr_of_atom (sym := 4)]
  exact fnSpecAt_chainParams (prost_msg_encode_chain_params_ok tag p vp bp cap bs d.hpl d.hctx)

theorem fnSpec_polyDec (tag : BitVec 32) (mp vp bp : BitVec 64) (pb : PolynomialDecoder)
    (cap : Nat) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 6)
      (msgEncodeDyn0V2Spec tag mp vp bp (PolynomialDecoderPBOwn m.Block mp dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176) := by
  rw [pqEnc_symAddr_of_atom (sym := 6)]
  exact fnSpecAt_msgEncodeDyn0
    (prost_msg_encode_poly_decoder_ok m.Block tag mp vp bp dq pb cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy)

theorem fnSpec_epochDir (tag : BitVec 32) (mp vp bp : BitVec 64) (ed : EpochDirectionPB)
    (cap : Nat) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr 8)
      (msgEncodeDyn1V2Spec tag mp vp bp (EpochDirectionPBOwn m.Block mp dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) := by
  rw [pqEnc_symAddr_of_atom (sym := 8)]
  exact fnSpecAt_msgEncodeDyn1
    (prost_msg_encode_epoch_direction_ok m.Block tag mp vp bp dq ed cap bs d.hpl d.hsym_memcpy d.hctx d.hmemcpy)

local macro "def_pq_msgFix" nm:ident "," sym:num "," ty:term "," own:term "," enc:term "," tag:term "," stk:num "," thm:ident : command =>
  let dId := Lean.mkIdent `d
  `(theorem $nm (mp vp bp : BitVec 64) (v : $ty) (cap : Nat) (bs : List (BitVec 8)) :
        ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr $sym)
          (msgEncodeFixedV2Spec mp vp bp ($own m.Block mp dq v) (encodeMessage $enc $tag v) cap bs $stk) := by
      rw [pqEnc_symAddr_of_atom (sym := $sym)]
      exact fnSpecAt_msgEncodeFixed ($thm m.Block mp vp bp dq v cap bs ($dId).hpl ($dId).hsym_memcpy ($dId).hctx ($dId).hmemcpy))

local macro "def_pq_encLen" nm:ident "," sym:num "," ty:term "," own:term "," lenFn:term "," stk:num "," thm:ident : command =>
  let dId := Lean.mkIdent `d
  `(theorem $nm (p : BitVec 64) (v : $ty) :
        ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr $sym)
          (encLenV2Spec p ($own m.Block p dq v) ($lenFn v) $stk) := by
      rw [pqEnc_symAddr_of_atom (sym := $sym)]
      exact fnSpecAt_encLen ($thm m.Block p dq v (ctx_encoded_len_of_encode ($dId).hctx)))

local macro "def_pq_encLenPl" nm:ident "," sym:num "," ty:term "," own:term "," lenFn:term "," stk:num "," thm:ident : command =>
  let dId := Lean.mkIdent `d
  `(theorem $nm (p : BitVec 64) (v : $ty) :
        ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr $sym)
          (encLenV2Spec p ($own m.Block p dq v) ($lenFn v) $stk) := by
      rw [pqEnc_symAddr_of_atom (sym := $sym)]
      exact fnSpecAt_encLen ($thm m.Block p dq v ($dId).hpl (ctx_encoded_len_of_encode ($dId).hctx)))

def_pq_msgFix fnSpec_auth, 5, ProtoAuthenticator, ProtoAuthenticatorOwn,
  ProtoAuthenticator.encodeRaw, 2#32, 112, prost_msg_encode_authenticator_ok
def_pq_msgFix fnSpec_polyEnc, 7, PolynomialEncoder, PolynomialEncoderPBOwn,
  PolynomialEncoder.encodeRaw, 2#32, 176, prost_msg_encode_poly_encoder_ok
def_pq_msgFix fnSpec_ucEkCt1, 9, V1State.Unchunked.EkSentCt1Received, UnchunkedEkSentCt1ReceivedPBOwn,
  V1State.Unchunked.EkSentCt1Received.encodeRaw, 1#32, 176, prost_msg_encode_uc_ek_sent_ct1_recv_ok
def_pq_msgFix fnSpec_ucCt1Sent, 10, V1State.Unchunked.Ct1Sent, UnchunkedCt1SentPBOwn,
  V1State.Unchunked.Ct1Sent.encodeRaw, 1#32, 176, prost_msg_encode_uc_ct1_sent_ok

def_pq_encLen fnSpec_encLen_12, 12, V1State.Unchunked.Ct1SentEkReceived, UnchunkedCt1SentEkReceivedPBOwn,
  V1State.Unchunked.Ct1SentEkReceived.encodedLen, 16, enc_len_uc_ct1_sent_ek_recv_ok
def_pq_encLen fnSpec_encLen_13, 13, V1State.Unchunked.Ct2Sent, UnchunkedCt2SentPBOwn,
  V1State.Unchunked.Ct2Sent.encodedLen, 16, enc_len_uc_ct2_sent_ok
def_pq_encLen fnSpec_encLen_14, 14, ChainEpochPB, ChainEpochPBOwn,
  ChainEpochPB.encodedLen, 16, enc_len_epoch_ok
def_pq_encLen fnSpec_encLen_15, 15, V1State.Unchunked.KeysUnsampled, UnchunkedKeysUnsampledPBOwn,
  V1State.Unchunked.KeysUnsampled.encodedLen, 16, enc_len_uc_keys_unsampled_ok
def_pq_encLen fnSpec_encLen_16, 16, PolynomialEncoder, PolynomialEncoderPBOwn,
  PolynomialEncoder.encodedLen, 16, enc_len_poly_encoder_ok
def_pq_encLen fnSpec_encLen_17, 17, V1State.Unchunked.HeaderReceived, UnchunkedHeaderReceivedPBOwn,
  V1State.Unchunked.HeaderReceived.encodedLen, 16, enc_len_uc_header_recv_ok
def_pq_encLenPl fnSpec_encLen_18, 18, V1State, V1StatePBOwn,
  V1State.encodedLen, 80, enc_len_v1_state_ok
def_pq_encLenPl fnSpec_encLen_19, 19, ChainPB, ChainPBOwn,
  ChainPB.encodedLen, 96, enc_len_chain_ok
def_pq_encLenPl fnSpec_encLen_20, 20, V1State.Chunked.Ct1Sampled, ChunkedCt1SampledPBOwn,
  V1State.Chunked.Ct1Sampled.encodedLen, 48, enc_len_ch_ct1_sampled_ok
def_pq_encLen fnSpec_encLen_21, 21, V1State.Unchunked.Ct1Sent, UnchunkedCt1SentPBOwn,
  V1State.Unchunked.Ct1Sent.encodedLen, 16, enc_len_uc_ct1_sent_ok
def_pq_encLen fnSpec_encLen_22, 22, V1State.Unchunked.HeaderSent, UnchunkedHeaderSentPBOwn,
  V1State.Unchunked.HeaderSent.encodedLen, 16, enc_len_uc_header_sent_ok
def_pq_encLen fnSpec_encLen_23, 23, PolynomialDecoder, PolynomialDecoderPBOwn,
  PolynomialDecoder.encodedLen, 16, enc_len_poly_decoder_ok
def_pq_encLenPl fnSpec_encLen_24, 24, V1State.Chunked.HeaderSent, ChunkedHeaderSentPBOwn,
  V1State.Chunked.HeaderSent.encodedLen, 48, enc_len_ch_header_sent_ok
def_pq_encLen fnSpec_encLen_25, 25, V1State.Unchunked.EkSent, UnchunkedEkSentPBOwn,
  V1State.Unchunked.EkSent.encodedLen, 16, enc_len_uc_ek_sent_ok
def_pq_encLen fnSpec_encLen_26, 26, V1State.Unchunked.EkSentCt1Received, UnchunkedEkSentCt1ReceivedPBOwn,
  V1State.Unchunked.EkSentCt1Received.encodedLen, 16, enc_len_uc_ek_sent_ct1_recv_ok
def_pq_encLen fnSpec_encLen_27, 27, V1State.Unchunked.NoHeaderReceived, UnchunkedNoHeaderReceivedPBOwn,
  V1State.Unchunked.NoHeaderReceived.encodedLen, 16, enc_len_uc_no_header_recv_ok

end DepsGetters
end PqEncDeps

/-! ## 2. Native V2 `wpBlock` / `wpOps` Stepping & Call Combinators -/

theorem pq_conseq {P P' Q : SepProp} (h : P ⊢ P') (hk : P' ⊢ Q) : P ⊢ Q := Entails.trans h hk

theorem pq_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {aSN : Nat} {ab : Nat → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} {P P' : SepProp}
    (hb : P ⊢ |==> P')
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post bid args P' tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post bid args P tailPost :=
  sepImp_intro (Entails.trans (Entails.trans (sepConj_mono_left ctx hb) (AtomSep.bupd_frame_r _ _))
    (Entails.trans (AtomSep.bupd_mono (Entails.trans (sepConj_mono_left ctx hk) (sepImp_mp _ _)))
      (VDec.V2.wpBlockG_closed VDec.V2.arm64V2Arch onExit (pqEncCfg pl aSN) pqEncIR ab post bid args tailPost).1))

private theorem pq_store_uninit_raw {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {w : Arm64.MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} {ctx P R : SepProp}
    {a : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (haddr : (envGet env addrIdx).as64 = a) (hbytes : w.bytes = n)
    (henc : VDec.IR.encodeStoreVal w (envGet env valIdx) = bs)
    (hent : P ⊢ ptsToUninit a n ∗ R)
    (hnext : (ptsTo a .full bs ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store w addrIdx valIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm : (ptsToUninit a n ∗ R) ∗ ctx ⊢ ptsToUninit a n ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_store_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := w) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  rw [haddr, hbytes, henc] at hwp
  refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_)) hwp
  exact Entails.trans (by sep_perm : (R ∗ ctx) ∗ ptsTo a .full bs ⊢ (ptsTo a .full bs ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

private theorem pq_store_full_raw {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {w : Arm64.MemWidth} {addrIdx valIdx : Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} {ctx P R : SepProp}
    {a : BitVec 64} {oldBs bs : List (BitVec 8)}
    (haddr : (envGet env addrIdx).as64 = a) (hlen : oldBs.length = w.bytes)
    (henc : VDec.IR.encodeStoreVal w (envGet env valIdx) = bs)
    (hent : P ⊢ ptsTo a .full oldBs ∗ R)
    (hnext : (ptsTo a .full bs ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store w addrIdx valIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm : (ptsTo a .full oldBs ∗ R) ∗ ctx ⊢ ptsTo a .full oldBs ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_store_full (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := w) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
    (oldBs := oldBs) hlen
  rw [haddr, henc] at hwp
  refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_)) hwp
  exact Entails.trans (by sep_perm : (R ∗ ctx) ∗ ptsTo a .full bs ⊢ (ptsTo a .full bs ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

theorem pq_wpOps_store8_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {b : BitVec 8}
    (haddr : (envGet env addrIdx).as64 = a) (hval : (envGet env valIdx).as32.truncate 8 = b)
    (hent : P ⊢ ptsToUninit a 1 ∗ R)
    (hnext : (ptsTo a .full [b] ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store .B8 addrIdx valIdx :: rest) env K :=
  pq_store_uninit_raw haddr rfl (by simp [VDec.IR.encodeStoreVal, hval]) hent hnext

theorem pq_wpOps_store32_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {v : BitVec 32}
    (haddr : (envGet env addrIdx).as64 = a) (hval : (envGet env valIdx).as32 = v)
    (hent : P ⊢ ptsToUninit a 4 ∗ R)
    (hnext : (ptsToU32 a .full v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store .W32 addrIdx valIdx :: rest) env K :=
  pq_store_uninit_raw haddr rfl (by simp [VDec.IR.encodeStoreVal, hval]) hent hnext

theorem pq_wpOps_store32_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {oldV v : BitVec 32}
    (haddr : (envGet env addrIdx).as64 = a) (hval : (envGet env valIdx).as32 = v)
    (hent : P ⊢ ptsToU32 a .full oldV ∗ R)
    (hnext : (ptsToU32 a .full v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store .W32 addrIdx valIdx :: rest) env K :=
  pq_store_full_raw haddr (by simp) (by simp [VDec.IR.encodeStoreVal, hval]) hent hnext

theorem pq_wpOps_store64_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {v : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = a) (hval : (envGet env valIdx).as64 = v)
    (hent : P ⊢ ptsToUninit a 8 ∗ R)
    (hnext : (ptsToU64 a .full v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store .X64 addrIdx valIdx :: rest) env K :=
  pq_store_uninit_raw haddr rfl (by simp [VDec.IR.encodeStoreVal, hval]) hent hnext

theorem pq_wpOps_store64_full {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {oldV v : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = a) (hval : (envGet env valIdx).as64 = v)
    (hent : P ⊢ ptsToU64 a .full oldV ∗ R)
    (hnext : (ptsToU64 a .full v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store .X64 addrIdx valIdx :: rest) env K :=
  pq_store_full_raw haddr (by simp) (by simp [VDec.IR.encodeStoreVal, hval]) hent hnext

theorem pq_wpOps_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a v1 v2 : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = a) (hv1 : (envGet env val1Idx).as64 = v1)
    (hv2 : (envGet env val2Idx).as64 = v2) (hent : P ⊢ ptsToUninit a 16 ∗ R)
    (hnext : (ptsToU64 a .full v1 ∗ ptsToU64 (a + 8#64) .full v2 ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm : (ptsToUninit a 16 ∗ R) ∗ ctx ⊢ ptsToUninit a 16 ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_storePair64_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (val1Idx := val1Idx) (val2Idx := val2Idx) (rest := rest) (env := env) (K := K)
  rw [haddr, hv1, hv2] at hwp
  refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_)) hwp
  exact Entails.trans (by sep_perm :
    (R ∗ ctx) ∗ (ptsTo a .full (leBytes64 v1) ∗ ptsTo (a + 8#64) .full (leBytes64 v2)) ⊢
    (ptsToU64 a .full v1 ∗ ptsToU64 (a + 8#64) .full v2 ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

theorem pq_wpOps_storeQ_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {v : BitVec 128}
    (haddr : (envGet env addrIdx).as64 = a) (hval : (envGet env valIdx).as128 = v)
    (hent : P ⊢ ptsToUninit a 16 ∗ R)
    (hnext : (ptsTo a .full (leBytes128 v) ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.storeQ addrIdx valIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm : (ptsToUninit a 16 ∗ R) ∗ ctx ⊢ ptsToUninit a 16 ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_storeQ_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  rw [haddr, hval] at hwp
  refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_)) hwp
  exact Entails.trans (by sep_perm : (R ∗ ctx) ∗ ptsTo a .full (leBytes128 v) ⊢ (ptsTo a .full (leBytes128 v) ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

theorem pq_wpOps_nil_jump {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {target : BlockId} {argIdxs : List Nat} {allocas : List Nat} {ctx P : SepProp}
    {nextArgs : List Val} (hargs : envGetList env argIdxs = nextArgs)
    (h : P ⊢ ctx -∗ onJump target nextArgs) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.jump target argIdxs) env' allocas ab onTailRet) := by
  rw [← hargs] at h; exact v2_wpOps_nil_jump h

theorem pq_wpOps_nil_condBr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {c : VDec.IR.Cond} {tTarget : BlockId} {tArgs : List Nat}
    {fTarget : BlockId} {fArgs : List Nat} {allocas : List Nat} {ctx P : SepProp}
    {condVal : Bool} {tVals fVals : List Val}
    (hc : VDec.IR.evalCond env c = condVal)
    (htArgs : envGetList env tArgs = tVals) (hfArgs : envGetList env fArgs = fVals)
    (h : (condVal = true → P ⊢ ctx -∗ onJump tTarget tVals) ∧
         (condVal = false → P ⊢ ctx -∗ onJump fTarget fVals)) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.condBr c tTarget tArgs fTarget fArgs) env' allocas ab onTailRet) := by
  rw [← hc, ← htArgs, ← hfArgs] at h; exact v2_wpOps_nil_condBr h

theorem pq_wpOps_nil_ret_bupd {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : Nat → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {valIdxs : List Nat} {allocas : List Nat} {ctx P : SepProp}
    {retVals : List Val} (hvals : envGetList env valIdxs = retVals)
    (h : P ⊢ |==> onRet retVals) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.ret valIdxs) env' allocas ab onTailRet) := by
  rw [← hvals] at h
  refine sepImp_intro (Entails.trans (sepConj_elim_left P ctx) (Entails.trans h ?_))
  exact Entails.trans
    (VDec.V2.wpModalG_intro (L := AtomSep.IPM.instIpmLogicAtomSep)
      (Q := VDec.V2.wpTermBody onExit cfg onJump onRet (.ret valIdxs) env allocas ab onTailRet))
    (wpOps_nil (onExit := onExit) (cfg := cfg) (allocaBase := ab) (K := fun env' =>
      wpTerm onExit cfg onJump onRet (.ret valIdxs) env' allocas ab onTailRet))

theorem pq_wpSwitch_of_find {onJump : BlockId → List Val → SepProp} {env : List Val}
    {v : BitVec 64} {cases : List (BitVec 64 × BlockId × List Nat)}
    {tgt : BlockId} {targs : List Nat} {ctx P : SepProp}
    (hfind : cases.find? (fun c => decide (v = c.1)) = some (v, tgt, targs))
    (h : P ⊢ ctx -∗ onJump tgt (envGetList env targs)) :
    P ⊢ ctx -∗ wpSwitch onJump env v cases := by
  induction cases with
  | nil => simp at hfind
  | cons hd tl ih =>
    rcases hd with ⟨k, b, a⟩
    by_cases heq : v = k
    · subst heq; dsimp only [List.find?] at hfind
      simp only [decide_true, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨_, rfl, rfl⟩
      exact sepImp_intro (VDec.V2.wpSwitch_cons
        (fun _ => Entails.trans (sepConj_mono_left ctx h) (sepImp_mp _ _))
        (fun hne => absurd rfl hne))
    · dsimp only [List.find?] at hfind; simp only [decide_eq_false heq] at hfind
      exact sepImp_intro (VDec.V2.wpSwitch_cons
        (fun hv => absurd hv heq)
        (fun _ => Entails.trans (sepConj_mono_left ctx (ih hfind)) (sepImp_mp _ _)))

/-! ### Universal V2 `wpOps_call` & Typed Call Combinators -/

theorem pq_wpOps_call_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {aSN : Nat}
    {ab : Nat → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {ctx P R : SepProp} [SepPersistent ctx] {spec : CallSpec} {t : TargetRef} {stk : Nat}
    (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, argIdxs.length, 0) := by rfl)
    (hnA : argIdxs.length ≤ 8 := by decide) (hspecSig : spec.sig = .c argIdxs.length 0 stk .sysv := by rfl)
    (hstk : stk ≤ max 176 aSN := by omega)
    (hfn : ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) spec)
    (hent : P ⊢ spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R)
    (hnext : (spec.post (abiValsOfVals (envGetList env argIdxs)) [] ∗ R) ⊢
      ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call sym argIdxs 0 :: rest) env K := by
  have hchk : (pqEncCfg pl aSN).checkCall (some sym) argIdxs.length 0 spec.sig false
      ((pqEncCfg pl aSN).symSimdSig sym).1 0 = true := by
    rw [hspecSig]; exact pqEnc_checkCall hsig hnA (by decide) hstk
  apply sepImp_intro
  refine Entails.trans (AtomSep.sepConj_mono hent (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx hfn)) ?_
  refine Entails.trans (by sep_perm :
    (spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R) ∗
      (FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) spec ∗ ctx) ⊢
    FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) spec ∗
      spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ (R ∗ ctx)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    (VDec.V2.wpOps_call_0 (onExit := onExit) (cfg := pqEncCfg pl aSN) (allocaBase := ab)
      (sym := sym) (argIdxs := argIdxs) (rest := rest) (env := env) (K := K) spec hchk)
  exact Entails.trans (by sep_perm :
    ((R ∗ ctx) ∗ spec.post (abiValsOfVals (envGetList env argIdxs)) []) ⊢
    (spec.post (abiValsOfVals (envGetList env argIdxs)) [] ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

theorem pq_wpOps_call_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {aSN : Nat}
    {ab : Nat → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {ctx P R : SepProp} [SepPersistent ctx] {spec : CallSpec} {t : TargetRef} {stk : Nat}
    (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, argIdxs.length, 1) := by rfl)
    (hnA : argIdxs.length ≤ 8 := by decide) (hspecSig : spec.sig = .c argIdxs.length 1 stk .sysv := by rfl)
    (hstk : stk ≤ max 176 aSN := by omega)
    (hfn : ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) spec)
    (hent : P ⊢ spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R)
    (hnext : ∀ r0 : BitVec 64,
      (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call sym argIdxs 1 :: rest) env K := by
  have hchk : (pqEncCfg pl aSN).checkCall (some sym) argIdxs.length 1 spec.sig false
      ((pqEncCfg pl aSN).symSimdSig sym).1 0 = true := by
    rw [hspecSig]; exact pqEnc_checkCall hsig hnA (by decide) hstk
  apply sepImp_intro
  refine Entails.trans (AtomSep.sepConj_mono hent (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx hfn)) ?_
  refine Entails.trans (by sep_perm :
    (spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ R) ∗
      (FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) spec ∗ ctx) ⊢
    FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) spec ∗
      spec.pre (abiValsOfVals (envGetList env argIdxs)) ∗ (R ∗ ctx)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (AtomSep.sepForall_intro fun r0 => sepImp_intro ?_)))
    (VDec.V2.wpOps_call_1 (onExit := onExit) (cfg := pqEncCfg pl aSN) (allocaBase := ab)
      (sym := sym) (argIdxs := argIdxs) (rest := rest) (env := env) (K := K) spec hchk)
  exact Entails.trans (by sep_perm :
    ((R ∗ ctx) ∗ spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0]) ⊢
    (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0] ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx (hnext r0)) (sepImp_mp _ _))

section TypedCalls
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {aSN : Nat}
  {ab : Nat → BitVec 64} {rest : List Op} {env : List Val} {K : List Val → SepProp}
  {ctx P R : SepProp} [SepPersistent ctx]

theorem pq_call_encLen {sym : SymId} {a0 : Nat} {Own : SepProp} {ptr : BitVec 64} {encLen stk : Nat}
    {t : TargetRef} (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, 1, 1) := by rfl)
    (hstk : stk ≤ max 176 aSN := by omega)
    (hfn : ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym) (encLenV2Spec ptr Own encLen stk))
    (hent : P ⊢ Own ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (Own ∗ R) ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 (BitVec.ofNat 64 encLen) :: env) K)
    (hpure : (abiValOfVal (envGet env a0)).as64 = ptr ∧ encLen < 2 ^ 63) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call sym [a0] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) hsig (by simp) rfl hstk hfn ?_ fun r0 => ?_
  · dsimp only [encLenV2Spec, CallSpec.fn1, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    exact Entails.trans hent (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl))
  · dsimp only [encLenV2Spec, CallSpec.fn1, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
    exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr => by subst hr; exact hnext)

theorem pq_call_varint {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 : Nat} (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hent : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ r0 : BitVec 64,
      (SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K)
    (hpure : (abiValOfVal (envGet env a0)).as64 = val ∧ (abiValOfVal (envGet env a1)).as64 = vecPtr ∧
      bs.length + (encodeVarint val).length ≤ cap) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call 3 [a0, a1] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) rfl (by simp) rfl (by omega) (d.fnSpec_varint val vecPtr bufPtr cap bs) ?_ fun r0 => ?_
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    exact Entails.trans hent (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl))
  · exact hnext r0

theorem pq_call_memcpy {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 a2 : Nat} {dst src n : BitVec 64} (srcBs : List (BitVec 8))
    (h0 : (abiValOfVal (envGet env a0)).as64 = dst := by rfl)
    (h1 : (abiValOfVal (envGet env a1)).as64 = src := by rfl)
    (h2 : (abiValOfVal (envGet env a2)).as64 = n := by rfl)
    (hent : P ⊢ ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ r0 : BitVec 64,
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K)
    (hpure : srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call 2 [a0, a1, a2] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) rfl (by simp) rfl (by omega) (d.fnSpec_memcpy srcBs) ?_ fun r0 => ?_
  · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    rw [h0, h1, h2]
    exact Entails.trans hent (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl)))
  · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    rw [h0, h1]
    exact Entails.trans (by sep_perm :
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜(AtomSep.ABI.V2.AbiVal.gpr r0).as64 = dst⌝) ∗ R ⊢
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) ∗ ⌜r0 = dst⌝)
      (Entails.trans (AtomSep.sepConj_elim_left _ _) (hnext r0))

theorem pq_call_msgFixed {sym : SymId} {a0 a1 : Nat} {Own : SepProp}
    {msgPtr vecPtr bufPtr : BitVec 64} {outBs : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)}
    {stk : Nat} {t : TargetRef}
    (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, 2, 1) := by rfl)
    (hstk : stk ≤ max 176 aSN := by omega)
    (hfn : ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym)
      (msgEncodeFixedV2Spec msgPtr vecPtr bufPtr Own outBs cap bs stk))
    (hent : P ⊢ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ r0 : BitVec 64,
      (Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs) ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K)
    (hpure : (abiValOfVal (envGet env a0)).as64 = msgPtr ∧ (abiValOfVal (envGet env a1)).as64 = vecPtr ∧
      bs.length + outBs.length ≤ cap) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call sym [a0, a1] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) hsig (by simp) rfl hstk hfn ?_ fun r0 => ?_
  · dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    exact Entails.trans hent (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl)))
  · dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2]
    exact Entails.trans (by sep_perm) (hnext r0)

theorem pq_call_msgDyn0 {sym : SymId} {a0 a1 a2 : Nat} {Own : SepProp}
    {tag : BitVec 32} {msgPtr vecPtr bufPtr : BitVec 64} {outBs : List (BitVec 8)}
    {cap : Nat} {bs : List (BitVec 8)} {stk : Nat} {t : TargetRef}
    (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, 3, 0) := by rfl)
    (hstk : stk ≤ max 176 aSN := by omega)
    (hfn : ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym)
      (msgEncodeDyn0V2Spec tag msgPtr vecPtr bufPtr Own outBs cap bs stk))
    (hent : P ⊢ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : (Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs) ∗ R) ⊢
      ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest env K)
    (hpure : (abiValOfVal (envGet env a0)).as64.truncate 32 = tag ∧ (abiValOfVal (envGet env a1)).as64 = msgPtr ∧
      (abiValOfVal (envGet env a2)).as64 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      bs.length + outBs.length ≤ cap) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call sym [a0, a1, a2] 0 :: rest) env K := by
  refine pq_wpOps_call_0 (R := R) hsig (by simp) rfl hstk hfn ?_ ?_
  · dsimp only [msgEncodeDyn0V2Spec, CallSpec.fn3_void, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    exact Entails.trans hent (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl)))
  · dsimp only [msgEncodeDyn0V2Spec, CallSpec.fn3_void]
    exact Entails.trans (by sep_perm) hnext

theorem pq_call_msgDyn1 {sym : SymId} {a0 a1 a2 : Nat} {Own : SepProp}
    {tag : BitVec 32} {msgPtr vecPtr bufPtr : BitVec 64} {outBs : List (BitVec 8)}
    {cap : Nat} {bs : List (BitVec 8)} {stk : Nat} {t : TargetRef}
    (hsig : spqrPqEncodeToVecMachCFG.symSigs[sym]? = some (t, 3, 1) := by rfl)
    (hstk : stk ≤ max 176 aSN := by omega)
    (hfn : ctx ⊢ FnSpecAt onExit ((pqEncCfg pl aSN).symAddr sym)
      (msgEncodeDyn1V2Spec tag msgPtr vecPtr bufPtr Own outBs cap bs stk))
    (hent : P ⊢ Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ r0 : BitVec 64,
      (Own ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBs) ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K)
    (hpure : (abiValOfVal (envGet env a0)).as64.truncate 32 = tag ∧ (abiValOfVal (envGet env a1)).as64 = msgPtr ∧
      (abiValOfVal (envGet env a2)).as64 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      bs.length + outBs.length ≤ cap) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call sym [a0, a1, a2] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) hsig (by simp) rfl hstk hfn ?_ fun r0 => ?_
  · dsimp only [msgEncodeDyn1V2Spec, CallSpec.fn3, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    exact Entails.trans hent (Entails.trans (by sep_perm) (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl)))
  · dsimp only [msgEncodeDyn1V2Spec, CallSpec.fn3]
    exact Entails.trans (by sep_perm) (hnext r0)

theorem pq_call_chainParams {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 a2 a3 : Nat}
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hent : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ R := by sep_frame; exact Entails.rfl)
    (hnext : ∀ r0 : BitVec 64,
      (SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p) ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K)
    (hpure : (abiValOfVal (envGet env a0)).as64.truncate 32 = tag ∧
      (abiValOfVal (envGet env a1)).as64.truncate 32 = p.maxJump ∧
      (abiValOfVal (envGet env a2)).as64.truncate 32 = p.maxOooKeys ∧
      (abiValOfVal (envGet env a3)).as64 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call 4 [a0, a1, a2, a3] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) rfl (by simp) rfl (by omega)
    (d.fnSpec_chainParams tag p vecPtr bufPtr cap bs) ?_ fun r0 => ?_
  · dsimp only [chainParamsV2Spec, CallSpec.fn4, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    exact Entails.trans hent (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl))
  · exact hnext r0

theorem pq_call_shim {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN)
    (hnext : P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call 1 [] 0 :: rest) env K := by
  refine pq_wpOps_call_0 (R := P) rfl (by decide) rfl (by omega) d.fnSpec_shim
    (Entails.of_eq (AtomSep.emp_sepConj P).symm) ?_
  exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj P)) hnext

theorem pq_call_alloc {m : MallocngIface onExit pl} {dq : Dfrac} {pa sa : Nat}
    (d : PqEncDeps m ctx dq pa sa aSN) {a0 a1 : Nat} {req align : BitVec 64}
    (hent : P ⊢ m.Heap pa sa ∗ R := by sep_frame; exact Entails.rfl)
    (hreq : (abiValOfVal (envGet env a0)).as64 = req := by rfl)
    (halign : (abiValOfVal (envGet env a1)).as64 = align := by rfl)
    (hnext : ∀ r0 : BitVec 64,
      (⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + req.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit r0 req.toNat ∗ m.Block r0 req.toNat ∗
        m.Heap (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost req.toNat)
          (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req.toNat) ∗ R) ⊢
        ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab rest (.i64 r0 :: env) K)
    (hpure : 1 ≤ req.toNat ∧ req.toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost req.toNat ≤ pa ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost req.toNat ≤ sa) :
    P ⊢ ctx -∗ wpOps onExit (pqEncCfg pl aSN) ab (.call 0 [a0, a1] 1 :: rest) env K := by
  refine pq_wpOps_call_1 (R := R) rfl (by simp) rfl (by omega) d.fnSpec_alloc ?_ fun r0 => ?_
  · dsimp only [rdlAllocV2Spec, CallSpec.fn2, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    rw [hreq, halign]
    exact Entails.trans hent (sepConj_mono_left R (pure_sepConj_intro_left hpure Entails.rfl))
  · dsimp only [rdlAllocV2Spec, CallSpec.fn2, abiValsOfVals, envGetList, List.map, CallSpec.listGetD, CallSpec.a64]
    rw [hreq]; dsimp only [AtomSep.ABI.V2.AbiVal.as64]
    exact Entails.trans (by sep_perm) (hnext r0)

end TypedCalls

theorem pq_pull_ex_frame {α : Type} {Φ : α → SepProp} {P R Q : SepProp}
    (hperm : P ⊢ (∃ₛ x, Φ x) ∗ R) (hk : ∀ x, (Φ x ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (Entails.of_eq (sepExists_sepConj_left Φ R)) (sepExists_elim hk))

theorem pq_pull_pure_frame {φ : Prop} {P R Q : SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (pure_sepConj_elim_left hk)

/-! ### Lightweight Meta Tactics (`pq_enter`, `pq_steps`, `pq_sep_rw`, `pq_branch_bv`) -/

section PqMeta
open Lean Meta Elab Tactic

private meta def pqNatLit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal k) => some k
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => match n.cleanupAnnotations with | .lit (.natVal k) => some k | _ => none
    | _ => none

private meta def pqEvalNat? (e : Expr) : MetaM (Option Nat) := return pqNatLit? (← whnfR e)

private meta def pqMkPureSimpCtx (includeCond : Bool := false) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.evalPureOp, ``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.getD, ``Option.getD, ``List.reverse, ``List.reverseAux, ``List.append] do
    thms ← thms.addDeclToUnfold decl
  if includeCond then thms ← thms.addDeclToUnfold ``VDec.IR.evalCond
  for lem in #[``List.getD_cons_zero, ``List.getD_cons_succ, ``List.getD_nil,
      ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``List.getElem?_nil,
      ``Option.getD_some, ``Option.getD_none, ``BitVec.ofInt_ofNat,
      ``BitVec.add_zero, ``BitVec.sub_zero, ``BitVec.zero_or, ``BitVec.or_zero] do
    thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private meta def pqSimplifyExpr (e : Expr) (includeCond : Bool := false) : MetaM (Expr × Expr) := do
  let (res, _) ← Meta.simp e (← pqMkPureSimpCtx includeCond)
  return (res.expr, ← res.proof?.getDM (mkEqRefl e))

private meta partial def pqCollectAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e.getAppFnArgs with
  | (``AtomSep.sepConj, #[a, b]) => pqCollectAtoms b (pqCollectAtoms a acc)
  | _ => acc.push e

private meta def pqBv64Lit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) | (``BitVec.ofNat, #[_, n]) => pqNatLit? n
  | (``BitVec.ofInt, #[_, n]) => match n.cleanupAnnotations.getAppFnArgs with
    | (``Int.ofNat, #[m]) | (``OfNat.ofNat, #[_, m, _]) => pqNatLit? m | _ => none
  | _ => none

private meta partial def pqSplitAddr (e : Expr) : Expr × Nat :=
  let e := e.cleanupAnnotations
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    match pqBv64Lit? b with
    | some k => let (base, off) := pqSplitAddr a; (base, (off + k) % (2 ^ 64))
    | none => (e, 0)
  | _ => (e, 0)

private meta def pqProveBv64Eq? (a b : Expr) : TermElabM (Option Expr) := do
  let a := a.cleanupAnnotations; let b := b.cleanupAnnotations
  if a == b || (← isDefEq a b) then return some (← mkEqRefl a)
  let (ba, oa) := pqSplitAddr a; let (bb, ob) := pqSplitAddr b
  if oa == ob && (ba == bb || (← isDefEq ba bb)) then
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
    let ok ← try
      let [] ← Elab.Tactic.run m.mvarId! (Elab.Tactic.evalTactic
        (← `(tactic| (try simp only [BitVec.add_assoc, BitVec.add_zero, BitVec.ofInt_ofNat]; first | rfl | bv_omega))))
        | return none
      pure true
    catch _ => pure false
    if ok then return some (← instantiateMVars m)
  return none

private meta def pqRunSepFrame (g : MVarId) : TermElabM Bool := do
  try
    let [] ← Elab.Tactic.run g (Elab.Tactic.evalTactic (← `(tactic| (sep_frame; exact AtomSep.Entails.rfl))))
      | return false
    return true
  catch _ => return false

private meta def pqFrameAtom? (pExpr at_ : Expr) : TermElabM (Option (Expr × Expr)) := do
  let mR ← mkFreshExprMVar (mkConst ``AtomSep.SepProp)
  let mEnt ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``AtomSep.Entails #[pExpr, ← mkAppM ``AtomSep.sepConj #[at_, mR]])
  if !(← pqRunSepFrame mEnt.mvarId!) then return none
  return some (← instantiateMVars mR, ← instantiateMVars mEnt)

private meta def pqTrySingleAtom (g : MVarId) (pExpr addrVal hAddrSimp : Expr) (atoms : Array Expr)
    (build : Expr → Expr → Expr → Expr → TermElabM (Option Expr)) : TermElabM (Option (List MVarId)) := do
  for at_ in atoms do
    let some pf ← build at_ addrVal hAddrSimp pExpr | continue
    try
      let [g'] ← g.apply pf | continue
      return some [g']
    catch _ => continue
  return none

private meta def pqEnterMain : TacticM Unit := do
  evalTactic (← `(tactic| try dsimp only [PqEncWP]))
  let g ← getMainGoal
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    let (``AtomSep.Entails, #[_, rhs]) := ty.getAppFnArgs | throwError "pq_enter: expected Entails"
    let (``AtomSep.sepImp, #[_, wp]) := (← whnfR rhs).getAppFnArgs | throwError "pq_enter: expected sepImp"
    let (``VDec.V2.wpBlockG, #[_, _, _, _, _, _, _, bidExpr, _, _]) := (← whnfR wp).getAppFnArgs
      | throwError "pq_enter: expected wpBlock"
    let some bid ← pqEvalNat? bidExpr | throwError "pq_enter: non-numeral bid {bidExpr}"
    let irId := mkIdent (Name.mkStr (Name.mkStr (Name.mkStr `GeneratedLean "VDec") "SpqrPqEncodeToVecDecomp")
      s!"spqrPqEncodeToVec_ir_{bid}")
    let bidLit := Syntax.mkNumLit (toString bid)
    if bid < 91 then
      evalTactic (← `(tactic| refine v2_wpBlock_enter (pqEncIR_blk_s0 $bidLit (by decide) (by decide) (b := $irId) rfl) ?_))
    else if bid < 180 then
      evalTactic (← `(tactic| refine v2_wpBlock_enter (pqEncIR_blk_s1 $bidLit (by decide) (by decide) (by decide) (b := $irId) rfl) ?_))
    else if bid < 288 then
      evalTactic (← `(tactic| refine v2_wpBlock_enter (pqEncIR_blk_s2 $bidLit (by decide) (by decide) (by decide) (b := $irId) rfl) ?_))
    else throwError "pq_enter: block {bid} out of live shards"
    evalTactic (← `(tactic| dsimp only [$irId:ident, List.reverse, List.reverseAux]))

private meta def pqStepOnce (g : MVarId) : TermElabM (Option (List MVarId)) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let (``AtomSep.Entails, #[pExpr, rhs]) := ty.getAppFnArgs | return none
  let (``AtomSep.sepImp, #[ctxExpr, wp]) := (← whnfR rhs).getAppFnArgs | return none
  let (``VDec.V2.wpOpsG, #[_, _, onExitExpr, cfg, ab, ops, env, kExpr]) := (← whnfR wp).getAppFnArgs | return none
  let mkAddr (idx : Expr) : TermElabM (Expr × Expr) := do
    pqSimplifyExpr (← mkAppM ``VDec.IR.Val.as64 #[← mkAppM ``VDec.IR.envGet #[env, idx]])
  match (← whnfR ops).getAppFnArgs with
  | (``List.cons, #[_, op, rest]) =>
    match (← whnfR op).getAppFnArgs with
    | (``VDec.IR.Op.pure, #[pOp, argIdxs]) =>
      let evalTerm ← mkAppM ``VDec.IR.evalPureOp
        #[← mkAppM ``VDec.V2.CallCfg.symAddr #[cfg], ab, pOp, ← mkAppM ``VDec.IR.envGetList #[env, argIdxs]]
      let (v, hv) ← pqSimplifyExpr evalTerm
      let pf ← mkAppOptM ``v2_wpOps_pure_eq
        #[some onExitExpr, some cfg, some ab, some pOp, some argIdxs, some rest, some env,
          some kExpr, some ctxExpr, some pExpr, some v, some hv]
      try
        let [g'] ← g.apply pf | return none
        return some [g']
      catch _ => return none
    | (``VDec.IR.Op.load, #[w, signed, out64, addrIdx]) =>
      let w ← whnfR w; let signed ← whnfR signed; let out64 ← whnfR out64
      let (addrVal, hAddrSimp) ← mkAddr addrIdx
      let (atomC, lemNm) :=
        if w.isConstOf ``Arm64.MemWidth.X64 && signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.true then
          (``AtomSep.ptsToU64, ``v2_wpOps_load64)
        else if w.isConstOf ``Arm64.MemWidth.W32 && signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.false then
          (``AtomSep.ptsToU32, ``v2_wpOps_load32_u32)
        else if w.isConstOf ``Arm64.MemWidth.W32 && signed.isConstOf ``Bool.true && out64.isConstOf ``Bool.true then
          (``AtomSep.ptsToU32, ``v2_wpOps_load32_s64)
        else (`_none, `_none)
      if lemNm == `_none then return none
      pqTrySingleAtom g pExpr addrVal hAddrSimp (pqCollectAtoms pExpr) fun at_ av hs pe => do
        let (c, #[a, dq, v]) := at_.getAppFnArgs | return none
        if c != atomC then return none
        let some hEq ← pqProveBv64Eq? av a | return none
        let some (rVal, ent) ← pqFrameAtom? pe at_ | return none
        some <$> mkAppOptM lemNm #[some onExitExpr, some cfg, some ab, some addrIdx, some rest, some env,
          some kExpr, some ctxExpr, some pe, some rVal, some a, some dq, some v, some (← mkEqTrans hs hEq), some ent]
    | (``VDec.IR.Op.loadPair64, #[addrIdx]) =>
      let (addrVal, hAddrSimp) ← mkAddr addrIdx; let atoms := pqCollectAtoms pExpr
      for at1 in atoms do
        let (``AtomSep.ptsToU64, #[a1, dq1, v1]) := at1.getAppFnArgs | continue
        let some hEq1 ← pqProveBv64Eq? addrVal a1 | continue
        let haddr1 ← mkEqTrans hAddrSimp hEq1
        let a1Plus8 ← mkAppM ``HAdd.hAdd #[a1, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 8]]
        for at2 in atoms do
          let (``AtomSep.ptsToU64, #[a2, dq2, v2]) := at2.getAppFnArgs | continue
          if !(← isDefEq dq1 dq2) then continue
          let some haddr2 ← pqProveBv64Eq? a1Plus8 a2 | continue
          let mR ← mkFreshExprMVar (mkConst ``AtomSep.SepProp)
          let mEnt ← mkFreshExprSyntheticOpaqueMVar
            (← mkAppM ``AtomSep.Entails #[pExpr, ← mkAppM ``AtomSep.sepConj #[at1, ← mkAppM ``AtomSep.sepConj #[at2, mR]]])
          if !(← pqRunSepFrame mEnt.mvarId!) then continue
          let pf ← mkAppOptM ``v2_wpOps_loadPair64_u64
            #[some onExitExpr, some cfg, some ab, some addrIdx, some rest, some env, some kExpr,
              some ctxExpr, some pExpr, some (← instantiateMVars mR), some a1, some a2, some dq1,
              some v1, some v2, some haddr1, some haddr2, some (← instantiateMVars mEnt)]
          try
      let [g'] ← g.apply pf | continue
      return some [g']
    catch _ => continue
      return none
    | (``VDec.IR.Op.loadQ, #[addrIdx]) =>
      let (addrVal, hAddrSimp) ← mkAddr addrIdx
      pqTrySingleAtom g pExpr addrVal hAddrSimp (pqCollectAtoms pExpr) fun at_ av hs pe => do
        let (``AtomSep.ptsTo, #[a, dq, bs]) := at_.getAppFnArgs | return none
        let some hEq ← pqProveBv64Eq? av a | return none
        let mLen ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``List.length #[bs]) (mkNatLit 16))
        let lenOk ← try
          let [] ← Elab.Tactic.run mLen.mvarId! (Elab.Tactic.evalTactic (← `(tactic| (simp [Arm64.leBytes128])))) | pure false
          pure true
        catch _ => pure false
        if !lenOk then return none
        let some (rVal, ent) ← pqFrameAtom? pe at_ | return none
        some <$> mkAppOptM ``v2_wpOps_loadQ #[some onExitExpr, some cfg, some ab, some addrIdx, some rest, some env,
          some kExpr, some ctxExpr, some pe, some rVal, some a, some dq, some bs,
          some (← mkEqTrans hs hEq), some (← instantiateMVars mLen), some ent]
    | (``VDec.IR.Op.store, #[w, addrIdx, valIdx]) =>
      let w ← whnfR w; let (addrVal, hAddrSimp) ← mkAddr addrIdx; let atoms := pqCollectAtoms pExpr
      let (sz, valTerm, uninitLem, fullC, fullLem) ←
        if w.isConstOf ``Arm64.MemWidth.B8 then
          pure (1, ← mkAppM ``BitVec.truncate #[mkNatLit 8, ← mkAppM ``VDec.IR.Val.as32 #[← mkAppM ``VDec.IR.envGet #[env, valIdx]]],
            ``pq_wpOps_store8_uninit, `_none, `_none)
        else if w.isConstOf ``Arm64.MemWidth.W32 then
          pure (4, ← mkAppM ``VDec.IR.Val.as32 #[← mkAppM ``VDec.IR.envGet #[env, valIdx]],
            ``pq_wpOps_store32_uninit, ``AtomSep.ptsToU32, ``pq_wpOps_store32_full)
        else if w.isConstOf ``Arm64.MemWidth.X64 then
          pure (8, ← mkAppM ``VDec.IR.Val.as64 #[← mkAppM ``VDec.IR.envGet #[env, valIdx]],
            ``pq_wpOps_store64_uninit, ``AtomSep.ptsToU64, ``pq_wpOps_store64_full)
        else return none
      let (valS, hValSimp) ← pqSimplifyExpr valTerm
      pqTrySingleAtom g pExpr addrVal hAddrSimp atoms fun at_ av hs pe => do
        match at_.getAppFnArgs with
        | (``AtomSep.ptsToUninit, #[a, n]) =>
          let some k ← pqEvalNat? n | return none
          if k != sz then return none
          let some hEq ← pqProveBv64Eq? av a | return none
          let some (rVal, ent) ← pqFrameAtom? pe at_ | return none
          some <$> mkAppOptM uninitLem #[some onExitExpr, some cfg, some ab, some addrIdx, some valIdx, some rest,
            some env, some kExpr, some ctxExpr, some pe, some rVal, some a, some valS,
            some (← mkEqTrans hs hEq), some hValSimp, some ent]
        | (c, #[a, dq, oldV]) =>
          if c != fullC || !dq.isConstOf ``AtomSep.Dfrac.full then return none
          let some hEq ← pqProveBv64Eq? av a | return none
          let some (rVal, ent) ← pqFrameAtom? pe at_ | return none
          some <$> mkAppOptM fullLem #[some onExitExpr, some cfg, some ab, some addrIdx, some valIdx, some rest,
            some env, some kExpr, some ctxExpr, some pe, some rVal, some a, some oldV, some valS,
            some (← mkEqTrans hs hEq), some hValSimp, some ent]
        | _ => return none
    | (``VDec.IR.Op.storePair64, #[addrIdx, val1Idx, val2Idx]) =>
      let (addrVal, hAddrSimp) ← mkAddr addrIdx
      let (val1, hVal1) ← mkAddr val1Idx; let (val2, hVal2) ← mkAddr val2Idx
      pqTrySingleAtom g pExpr addrVal hAddrSimp (pqCollectAtoms pExpr) fun at_ av hs pe => do
        let (``AtomSep.ptsToUninit, #[a, n]) := at_.getAppFnArgs | return none
        let some 16 ← pqEvalNat? n | return none
        let some hEq ← pqProveBv64Eq? av a | return none
        let some (rVal, ent) ← pqFrameAtom? pe at_ | return none
        some <$> mkAppOptM ``pq_wpOps_storePair64_uninit #[some onExitExpr, some cfg, some ab, some addrIdx,
          some val1Idx, some val2Idx, some rest, some env, some kExpr, some ctxExpr, some pe, some rVal,
          some a, some val1, some val2, some (← mkEqTrans hs hEq), some hVal1, some hVal2, some ent]
    | (``VDec.IR.Op.storeQ, #[addrIdx, valIdx]) =>
      let (addrVal, hAddrSimp) ← mkAddr addrIdx
      let (val128, hValSimp) ← pqSimplifyExpr (← mkAppM ``VDec.IR.Val.as128 #[← mkAppM ``VDec.IR.envGet #[env, valIdx]])
      pqTrySingleAtom g pExpr addrVal hAddrSimp (pqCollectAtoms pExpr) fun at_ av hs pe => do
        let (``AtomSep.ptsToUninit, #[a, n]) := at_.getAppFnArgs | return none
        let some 16 ← pqEvalNat? n | return none
        let some hEq ← pqProveBv64Eq? av a | return none
        let some (rVal, ent) ← pqFrameAtom? pe at_ | return none
        some <$> mkAppOptM ``pq_wpOps_storeQ_uninit #[some onExitExpr, some cfg, some ab, some addrIdx, some valIdx,
          some rest, some env, some kExpr, some ctxExpr, some pe, some rVal, some a, some val128,
          some (← mkEqTrans hs hEq), some hValSimp, some ent]
    | _ => return none
  | (``List.nil, _) =>
    let .lam _ _ body _ := kExpr | return none
    let (``VDec.V2.wpTermG, #[_, _, _, _, onJump, onRet, term, _, allocas, _, onTailRet]) :=
      (← whnfR (body.instantiate1 env)).getAppFnArgs | return none
    match (← whnfR term).getAppFnArgs with
    | (``VDec.IR.Term.jump, #[tgt, argIdxs]) =>
      let (nextArgs, hargs) ← pqSimplifyExpr (← mkAppM ``VDec.IR.envGetList #[env, argIdxs])
      let pf ← mkAppOptM ``pq_wpOps_nil_jump #[some onExitExpr, some cfg, some ab, some env, some onJump,
        some onRet, some onTailRet, some tgt, some argIdxs, some allocas, some ctxExpr, some pExpr, some nextArgs, some hargs]
      try
        let [g'] ← g.apply pf | return none
        return some [g']
      catch _ => return none
    | (``VDec.IR.Term.condBr, #[c, tTgt, tArgs, fTgt, fArgs]) =>
      let (condVal, hc) ← pqSimplifyExpr (← mkAppM ``VDec.IR.evalCond #[env, c]) (includeCond := true)
      let (tVals, ht) ← pqSimplifyExpr (← mkAppM ``VDec.IR.envGetList #[env, tArgs])
      let (fVals, hf) ← pqSimplifyExpr (← mkAppM ``VDec.IR.envGetList #[env, fArgs])
      let pf ← mkAppOptM ``pq_wpOps_nil_condBr #[some onExitExpr, some cfg, some ab, some env, some onJump,
        some onRet, some onTailRet, some c, some tTgt, some tArgs, some fTgt, some fArgs, some allocas,
        some ctxExpr, some pExpr, some condVal, some tVals, some fVals, some hc, some ht, some hf]
      try
        let [g'] ← g.apply pf | return none
        return some [g']
      catch _ => return none
    | (``VDec.IR.Term.ret, #[valIdxs]) =>
      let (retVals, hvals) ← pqSimplifyExpr (← mkAppM ``VDec.IR.envGetList #[env, valIdxs])
      let pf ← mkAppOptM ``pq_wpOps_nil_ret_bupd #[some onExitExpr, some cfg, some ab, some env, some onJump,
        some onRet, some onTailRet, some valIdxs, some allocas, some ctxExpr, some pExpr, some retVals, some hvals]
      try
        let [g'] ← g.apply pf | return none
        return some [g']
      catch _ => return none
    | _ => return none
  | _ => return none

private meta def pqStepsMain : TacticM Unit := do
  let mut g ← getMainGoal
  for _ in [:200] do
    match ← pqStepOnce g with | some [g'] => g := g' | _ => break
  replaceMainGoal [g]

elab "pq_enter" : tactic => do pqEnterMain; pqStepsMain
elab "pq_steps" : tactic => pqStepsMain

elab "pq_exists" x:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (``AtomSep.Entails, #[pExpr, qExpr]) := (← whnfR (← instantiateMVars (← g.getType))).getAppFnArgs
      | throwError "pq_exists: expected Entails"
    for at_ in pqCollectAtoms pExpr do
      let (``AtomSep.sepExists, #[α, Φ]) := at_.getAppFnArgs | continue
      let some (rVal, perm) ← pqFrameAtom? pExpr at_ | continue
      let bodyTy ← withLocalDeclD x.getId α fun fv => do
        mkForallFVars #[fv] (← mkAppM ``AtomSep.Entails #[← mkAppM ``AtomSep.sepConj #[Φ.beta #[fv], rVal], qExpr])
      let mNext ← mkFreshExprSyntheticOpaqueMVar bodyTy
      g.assign (← mkAppOptM ``pq_pull_ex_frame #[some α, some Φ, some pExpr, some rVal, some qExpr, some perm, some mNext])
      replaceMainGoal [mNext.mvarId!]; evalTactic (← `(tactic| intro $x:ident)); return
    throwError "pq_exists: no ∃ₛ atom found"

elab "pq_pure_left" h:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (``AtomSep.Entails, #[pExpr, qExpr]) := (← whnfR (← instantiateMVars (← g.getType))).getAppFnArgs
      | throwError "pq_pure_left: expected Entails"
    for at_ in pqCollectAtoms pExpr do
      let (``AtomSep.pure, #[φ]) := at_.getAppFnArgs | continue
      let some (rVal, perm) ← pqFrameAtom? pExpr at_ | continue
      let mNext ← mkFreshExprSyntheticOpaqueMVar (← mkArrow φ (← mkAppM ``AtomSep.Entails #[rVal, qExpr]))
      g.assign (← mkAppOptM ``pq_pull_pure_frame #[some φ, some pExpr, some rVal, some qExpr, some perm, some mNext])
      replaceMainGoal [mNext.mvarId!]; evalTactic (← `(tactic| intro $h:ident)); return
    throwError "pq_pure_left: no ⌜φ⌝ atom found"

end PqMeta

macro "pq_sep_rw" r:Lean.Parser.Tactic.rwRuleSeq : tactic =>
  `(tactic| (refine pq_conseq (by sep_rw $r; exact AtomSep.Entails.rfl) ?_))

macro "pq_branch_bv" h:ident : tactic =>
  `(tactic| (
    refine ⟨fun $h => ?_, fun $h => ?_⟩ <;>
      (try simp only [VDec.High.fuse_sub_EQ, VDec.High.fuse_sub_NE, VDec.High.fuse_sub_HI,
        VDec.High.fuse_sub_LS, VDec.High.fuse_sub_CC, VDec.High.fuse_sub_CS,
        VDec.High.fuse_add_EQ, VDec.High.fuse_add_NE, VDec.High.fuse_add_CS,
        VDec.High.fuse_add_CC] at $h:ident)))

theorem pack_ex_pure {α : Type} {P : α → Prop} {Q : α → SepProp} {A : SepProp}
    (x : α) (hp : P x) (h : A ⊢ Q x) : A ⊢ ∃ₛ y, ⌜P y⌝ ∗ Q y :=
  Entails.trans (pure_sepConj_intro_left hp h) (sepExists_intro (fun y => ⌜P y⌝ ∗ Q y) x)

theorem pack_byteVec {block : BitVec 64 → Nat → SepProp} {p bufPtr : BitVec 64}
    {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)}
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ⊢
      SpqrByteVecOwn block p dq bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) ?_
  refine Entails.trans (sepExists_intro (fun b =>
    ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq b ∗
    ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo b dq bs ∗
      if dq = .full then ptsToUninit (b + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block b cap else emp)) bufPtr) ?_
  exact sepExists_intro (fun c => ∃ₛ b,
    ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 p dq (BitVec.ofNat 64 c) ∗ ptsToU64 (p + 8#64) dq b ∗
    ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp else ptsTo b dq bs ∗
      if dq = .full then ptsToUninit (b + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block b c else emp)) cap

/-! ## 3. Pure Wire-Encoding, Hardware `CLZ`, & Branch Helpers -/

theorem encodeKey_1_varint : encodeKey 1#32 .varint = [0x08#8] := by decide
theorem encodeKey_2_varint : encodeKey 2#32 .varint = [0x10#8] := by decide
theorem encodeKey_3_varint : encodeKey 3#32 .varint = [0x18#8] := by decide
theorem encodeKey_5_varint : encodeKey 5#32 .varint = [0x28#8] := by decide
theorem encodeKey_1_lenDelim : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
theorem encodeKey_2_lenDelim : encodeKey 2#32 .lengthDelimited = [0x12#8] := by decide
theorem encodeKey_3_lenDelim : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
theorem encodeKey_4_lenDelim : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide

theorem encodeVarint_length_eq (v : BitVec 64) : (encodeVarint v).length = varintLen v :=
  protoEncodedLenVarint_eq_varintLen v

theorem encodeUint64Field_zero (tag : BitVec 32) : encodeUint64Field tag 0#64 = [] := rfl
theorem encodeUint64Field_ne_zero (tag : BitVec 32) (v : BitVec 64) (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  unfold encodeUint64Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem encodeInt32Field_zero (tag : BitVec 32) : encodeInt32Field tag 0#32 = [] := rfl
theorem encodeInt32Field_ne_zero (tag v : BitVec 32) (hv : v ≠ 0#32) :
    encodeInt32Field tag v = encodeKey tag .varint ++ encodeVarint (v.signExtend 64) := by
  unfold encodeInt32Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem encodeBytesField_zero (tag : BitVec 32) : encodeBytesField tag [] = [] := rfl
theorem encodeBytesField_ne_zero (tag : BitVec 32) (bs : List (BitVec 8)) (hne : bs.length ≠ 0) :
    encodeBytesField tag bs =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  unfold encodeBytesField encodeBytesUncond
  cases bs with | nil => exact absurd rfl hne | cons _ _ => simp [List.isEmpty, List.append_assoc]

theorem sext32_trunc32 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  ext i hi; rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, decide_eq_true (by omega : i < 64)]
  simp only [hi, ↓reduceIte, Bool.true_and, BitVec.getLsbD_eq_getElem hi]

theorem hw_varint_vdec (n : Nat) :
    (((BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) := hw_clz_lsr6_eq_varintLen (BitVec.ofNat 64 n)

theorem hw_varint_vdec_bv (v : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen v) := hw_clz_lsr6_eq_varintLen v

theorem hw_i32_field_len_vdec {v : BitVec 32} (hv : v ≠ 0#32) :
    BitVec.ofNat 64 (varintLen (v.signExtend 64)) + 1#64 = BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  have hb := varintLen_bounds (v.signExtend 64)
  rw [bv64_ofNat_add_one (by omega)]; unfold i32VarintFieldEncodedLen; simp [hv, Nat.add_comm]

theorem hw_u32_maxjump_len_vdec {v : BitVec 32} (hv : v ≠ 0#32) :
    BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + 3#64 = BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  have hb := varintLen_bounds (v.zeroExtend 64)
  change BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + BitVec.ofNat 64 3 = _
  rw [bv64_ofNat_add (by omega)]; unfold u32VarintFieldEncodedLen; simp [hv]; congr 1; omega

theorem hi_msg_wrap {n : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    ConditionHolds .HI (subPState (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64)
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)))) = true := by
  rw [fuse_sub_HI, msg_wrap_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2; exact decide_eq_true (by omega)

theorem ls_msg_wrap {n : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    ConditionHolds .LS (subPState (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64)
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)))) = false := by
  rw [fuse_sub_LS, msg_wrap_eq]; simp only [BitVec.le_def, BitVec.toNat_ofNat]
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2; exact decide_eq_false (by omega)

theorem cs_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_add_CS]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega)

theorem cc_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    ConditionHolds .CC (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true := by
  rw [fuse_add_CC]; simp only [BitVec.toNat_ofNat]; exact decide_eq_true (by omega)

theorem ofNat_add_ne_zero {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 3) :
    BitVec.ofNat 64 cap + BitVec.ofNat 64 k ≠ 0#64 := fun h => by
  have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem eq_cap_addk {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 3) :
    ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 k)) = false := by
  rw [fuse_add_EQ, beq_eq_false_iff_ne]; exact ofNat_add_ne_zero hcap hk

theorem ne_cap_addk {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 3) :
    ConditionHolds .NE (addPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 k)) = true := by
  rw [fuse_add_NE, bne_iff_ne]; exact ofNat_add_ne_zero hcap hk

theorem eq_cap_add1 {cap : Nat} (h : cap < 2 ^ 63) : ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) 1#64) = false :=
  eq_cap_addk h ⟨by decide, by decide⟩
theorem eq_cap_add2 {cap : Nat} (h : cap < 2 ^ 63) : ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) 2#64) = false :=
  eq_cap_addk h ⟨by decide, by decide⟩
theorem eq_cap_add3 {cap : Nat} (h : cap < 2 ^ 63) : ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) 3#64) = false :=
  eq_cap_addk h ⟨by decide, by decide⟩
theorem ne_cap_add1 {cap : Nat} (h : cap < 2 ^ 63) : ConditionHolds .NE (addPState (BitVec.ofNat 64 cap) 1#64) = true :=
  ne_cap_addk h ⟨by decide, by decide⟩
theorem ne_cap_add2 {cap : Nat} (h : cap < 2 ^ 63) : ConditionHolds .NE (addPState (BitVec.ofNat 64 cap) 2#64) = true :=
  ne_cap_addk h ⟨by decide, by decide⟩

theorem cc_xor_sign_11_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    ConditionHolds .CC (subPState (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) 0xb#64) = false := by
  rw [fuse_sub_CC, decide_eq_false_iff_not]; intro hlt
  have h63 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hcap]
  have h11 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat < 11 := by simpa [BitVec.lt_def] using hlt
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (i := 63) (by omega)).symm.trans h63)

theorem sub_hi_false {cap cur n : Nat} (hle : cur + n ≤ cap) (hcap : cap < 2 ^ 63) :
    ConditionHolds .HI (subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 cap - BitVec.ofNat 64 cur)) = false := by
  rw [fuse_sub_HI, decide_eq_false_iff_not]
  have hsub : (BitVec.ofNat 64 cap - BitVec.ofNat 64 cur).toNat = cap - cur := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  rw [BitVec.lt_def, hsub, BitVec.toNat_ofNat]; omega

theorem sub_eq_false_of_lt {cap cur : Nat} (hlt : cur < cap) (hcap : cap < 2 ^ 63) :
    ConditionHolds .EQ (subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 cur)) = false := by
  rw [fuse_sub_EQ, beq_eq_false_iff_ne]
  intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega

macro "open_vec_push" bufPtr:ident cap:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    pq_sep_rw [spqrByteVecCapOwn_drop_pure $cap $curBs
      (by (try simp only [List.length_nil, List.length_append, List.length_singleton]); omega)]
    pq_sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $cap
      (by (try simp only [List.length_nil, List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    pq_enter; pq_steps
    rw [sub_eq_false_of_lt (by (try simp only [List.length_nil, List.length_append, List.length_singleton]); omega) ($hvf).2.1]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩))

macro "close_vec_byte" curBs:term "," b:term "," hvf:ident : tactic =>
  `(tactic| (pq_sep_rw [spqrByteVecCapOwn_close_byte $curBs $b $hvf
    (by (try simp only [List.length_nil, List.length_append, List.length_singleton]); omega)]))

macro "pq_call_enc" hfn:term : tactic =>
  `(tactic| (refine pq_call_encLen (R := ?_) (hsig := rfl) (hstk := by omega) (hfn := $hfn) (hent := ?hent) (hnext := ?_) (hpure := ?_); case hent => (sep_frame; exact AtomSep.Entails.rfl)))

macro "pq_call_var" d:term "," val:term "," vp:term "," bp:term "," cap:term "," bs:term : tactic =>
  `(tactic| (refine pq_call_varint $d $val $vp $bp $cap $bs (R := ?_) (hent := ?hent) (hnext := fun _ => ?_) (hpure := ?_); case hent => (sep_frame; exact AtomSep.Entails.rfl)))

macro "pq_call_cpy" d:term "," srcBs:term : tactic =>
  `(tactic| (
    refine pq_call_memcpy $d $srcBs (R := ?_) (h0 := rfl) (h1 := rfl) (h2 := rfl) (hent := ?hent) (hnext := fun _ => ?_) (hpure := ?_);
    case hent => (sep_frame; exact AtomSep.Entails.rfl)
    all_goals try dsimp only [VDec.V2.abiValOfVal, VDec.IR.envGet, AtomSep.ABI.V2.AbiVal.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD]))

macro "pq_call_fix" hfn:term : tactic =>
  `(tactic| (refine pq_call_msgFixed (R := ?_) (hsig := rfl) (hstk := by omega) (hfn := $hfn) (hent := ?hent) (hnext := fun _ => ?_) (hpure := ?_); case hent => (sep_frame; exact AtomSep.Entails.rfl)))

macro "pq_call_dyn0" hfn:term : tactic =>
  `(tactic| (refine pq_call_msgDyn0 (R := ?_) (hsig := rfl) (hstk := by omega) (hfn := $hfn) (hent := ?hent) (hnext := ?_) (hpure := ?_); case hent => (sep_frame; exact AtomSep.Entails.rfl)))

macro "pq_call_dyn1" hfn:term : tactic =>
  `(tactic| (
    refine pq_call_msgDyn1 (R := ?_) (hsig := rfl) (hstk := by omega) (hfn := $hfn) (hent := ?hent) (hnext := fun _ => ?_) (hpure := ?_);
    case hent => (sep_frame; exact AtomSep.Entails.rfl)
    all_goals try dsimp only [VDec.V2.abiValOfVal, VDec.IR.envGet, AtomSep.ABI.V2.AbiVal.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD]))

macro "pq_call_cp" d:term "," tag:term "," p:term "," vp:term "," bp:term "," cap:term "," bs:term : tactic =>
  `(tactic| (
    refine pq_call_chainParams $d $tag $p $vp $bp $cap $bs (R := ?_) (hent := ?hent) (hnext := fun _ => ?_) (hpure := ?_);
    case hent => (sep_frame; exact AtomSep.Entails.rfl)
    all_goals try dsimp only [VDec.V2.abiValOfVal, VDec.IR.envGet, AtomSep.ABI.V2.AbiVal.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD]))

macro "pq_call_alc" d:term "," r0:ident : tactic =>
  `(tactic| (
    refine pq_call_alloc $d (R := ?_) (hent := ?hent) (hreq := rfl) (halign := rfl) (hnext := fun $r0 => ?_) (hpure := ?_);
    case hent => (sep_frame; exact AtomSep.Entails.rfl)
    all_goals try dsimp only [VDec.V2.abiValOfVal, VDec.IR.envGet, AtomSep.ABI.V2.AbiVal.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD]))

/-- Shared macro to encode a protobuf `bytes` field (length-check branch + tag byte + varint + memcpy). -/
macro "step_bytes_field" deps:ident m:ident dq:ident ab:ident bufPtr:ident cap:ident hvf:ident hcap63:ident hnil:ident
    fieldAddr:term "," fieldPtrOff:term "," fieldLenOff:term ","
    fieldVal:term "," tag32:term "," tagByte:term "," curB:ident "," hcurB_fit:ident ","
    onZero:tactic "," onNonZero:tactic : tactic =>
  `(tactic| (
    have hsplit_v : SpqrByteVecOwn ($m).Block ($fieldAddr) $dq ($fieldVal) =
        (∃ₛ c, ∃ₛ p, ⌜($fieldAddr).toNat + 24 ≤ 2 ^ 64 ∧ ($fieldVal).length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
          ptsToU64 ($fieldAddr) $dq (BitVec.ofNat 64 c) ∗
          ptsToU64 ($fieldPtrOff) $dq p ∗
          ptsToU64 ($fieldLenOff) $dq (BitVec.ofNat 64 ($fieldVal).length) ∗
          (if c = 0 then emp else ptsTo p $dq ($fieldVal) ∗
            if $dq = .full then ptsToUninit (p + BitVec.ofNat 64 ($fieldVal).length) (c - ($fieldVal).length) ∗ ($m).Block p c else emp)) := by
      unfold SpqrByteVecOwn
      have ha1 : ($fieldAddr) + 8#64 = $fieldPtrOff := by rw [BitVec.add_assoc]; rfl
      have ha2 : ($fieldAddr) + 16#64 = $fieldLenOff := by rw [BitVec.add_assoc]; rfl
      rw [ha1, ha2]
    rw [hsplit_v]; pq_exists dC; pq_exists dP; pq_pure_left hdP
    have hrep_v : (ptsToU64 ($fieldAddr) $dq (BitVec.ofNat 64 dC) ∗
        ptsToU64 ($fieldPtrOff) $dq dP ∗
        ptsToU64 ($fieldLenOff) $dq (BitVec.ofNat 64 ($fieldVal).length) ∗
        (if dC = 0 then emp else ptsTo dP $dq ($fieldVal) ∗
          if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp)) ⊢
        SpqrByteVecOwn ($m).Block ($fieldAddr) $dq ($fieldVal) := by
      have ha1 : ($fieldAddr) + 8#64 = $fieldPtrOff := by rw [BitVec.add_assoc]; rfl
      have ha2 : ($fieldAddr) + 16#64 = $fieldLenOff := by rw [BitVec.add_assoc]; rfl
      rw [← ha1, ← ha2]; exact pack_byteVec (block := ($m).Block) (dq := $dq) hdP
    pq_enter; pq_steps; pq_branch_bv hv0
    · have hlen0 : ($fieldVal).length = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hv0); simp only [BitVec.toNat_ofNat] at ht; omega
      have $hnil : ($fieldVal) = [] := List.eq_nil_of_length_eq_zero hlen0
      pq_sep_rw [hrep_v]; $onZero
    · have hlen_nz : ($fieldVal).length ≠ 0 := fun h => by rw [h] at hv0; simp at hv0
      have hbf := encodeBytesField_ne_zero ($tag32) ($fieldVal) hlen_nz
      rw [show encodeKey ($tag32) .lengthDelimited = [$tagByte] by decide] at hbf
      have hbf_len : ($curB).length + 1 + (encodeVarint (BitVec.ofNat 64 ($fieldVal).length)).length + ($fieldVal).length ≤ $cap := by
        have htmp := $hcurB_fit; rw [hbf] at htmp; simp only [List.length_append, List.length_singleton] at htmp; omega
      have hdC_nz : dC ≠ 0 := by omega
      have hite_v : (if dC = 0 then emp else ptsTo dP $dq ($fieldVal) ∗
          if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp) =
          (ptsTo dP $dq ($fieldVal) ∗
            if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp) :=
        ite_eq_right (fun h => absurd h hdC_nz)
      rw [hite_v]; open_vec_push $bufPtr $cap $hvf $curB; pq_enter; pq_steps
      close_vec_byte $curB, $tagByte, $hvf
      pq_call_var $deps, (BitVec.ofNat 64 ($fieldVal).length), ($ab 0 + 12#64), $bufPtr, $cap, ($curB ++ [$tagByte])
      · set curNext := ($curB ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($fieldVal).length)
        have hcurNext_len : curNext.length = ($curB).length + 1 + (encodeVarint (BitVec.ofNat 64 ($fieldVal).length)).length := by
          simp only [curNext, List.length_append, List.length_singleton]
        pq_sep_rw [spqrByteVecCapOwn_drop_pure $cap curNext (by omega)]
        pq_sep_rw [uninit_split_at $bufPtr curNext.length ($fieldVal).length $cap (by omega) ($hvf).2.2.2]
        pq_steps; rw [sub_hi_false (by omega) $hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        have hlen_bv : (BitVec.ofNat 64 ($fieldVal).length).toNat = ($fieldVal).length := bv64_len_toNat hdP.2.1 hdP.2.2.1
        pq_sep_rw [show ptsToUninit ($bufPtr + BitVec.ofNat 64 curNext.length) ($fieldVal).length ⊢
          ptsToUninit ($bufPtr + BitVec.ofNat 64 curNext.length) (BitVec.ofNat 64 ($fieldVal).length).toNat
          from by rw [hlen_bv]; exact Entails.rfl]
        pq_enter; pq_steps; pq_call_cpy $deps, ($fieldVal)
        · pq_steps; pq_sep_rw [spqrByteVecCapOwn_close_slice curNext ($fieldVal) (by omega) $hvf (by omega)]
          have hrep_v' : (ptsToU64 ($fieldAddr) $dq (BitVec.ofNat 64 dC) ∗ ptsToU64 ($fieldPtrOff) $dq dP ∗
              ptsToU64 ($fieldLenOff) $dq (BitVec.ofNat 64 ($fieldVal).length) ∗
              (ptsTo dP $dq ($fieldVal) ∗
                if $dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ($fieldVal).length) (dC - ($fieldVal).length) ∗ ($m).Block dP dC else emp)) ⊢
              SpqrByteVecOwn ($m).Block ($fieldAddr) $dq ($fieldVal) := by rw [← hite_v]; exact hrep_v
          pq_sep_rw [hrep_v']
          have hnext_eq : curNext ++ ($fieldVal) = $curB ++ encodeBytesField ($tag32) ($fieldVal) := by
            rw [hbf]; simp only [curNext, List.append_assoc]
          rw [hnext_eq]; $onNonZero
        · exact ⟨hlen_bv.symm, bv64_dst_bound (Nat.pos_of_ne_zero hlen_nz) (by omega) $hcap63 ($hvf).2.2.2,
            by rw [hlen_bv]; omega⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

/-- Shared macro to encode a protobuf `uint64` field (`tag32`/`tagByte`) into `curBase`, jumping to `hCont`. -/
macro "step_u64_field" deps:ident ab:ident bufPtr:ident cap:ident hvf:ident
    tag32:term "," tagByte:term "," val:term "," curBase:ident ","
    rwPrev:tactic "," hFit:term "," hCont:ident : tactic =>
  `(tactic| (
    pq_steps; pq_branch_bv hf0
    · have hz : ($val) = 0#64 := beq_iff_eq.mp hf0
      exact pq_conseq (by sep_perm)
        ($hCont $curBase (by $rwPrev; rw [hz, encodeUint64Field_zero, List.append_nil]))
    · have hne : ($val) ≠ 0#64 := fun h => by rw [h] at hf0; simp at hf0
      have hfeq : encodeUint64Field ($tag32) ($val) = [$tagByte] ++ encodeVarint ($val) := by
        rw [encodeUint64Field_ne_zero ($tag32) ($val) hne,
          show encodeKey ($tag32) .varint = [$tagByte] by decide]
      have hflen : ($curBase).length + 1 + (encodeVarint ($val)).length ≤ $cap := by
        have hfe := $hFit; rw [hfeq] at hfe
        simp only [List.length_append, List.length_singleton] at hfe; omega
      open_vec_push $bufPtr $cap $hvf $curBase; pq_enter; pq_steps
      close_vec_byte $curBase, $tagByte, $hvf
      pq_call_var $deps, ($val), ($ab 0 + 12#64), $bufPtr, $cap, ($curBase ++ [$tagByte])
      · pq_steps
        exact pq_conseq (by sep_perm)
          ($hCont (($curBase ++ [$tagByte]) ++ encodeVarint ($val))
            (by $rwPrev; rw [hfeq, List.append_assoc]))
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

/-- Shared macro to encode a protobuf `int32` field (`tag32`/`tagByte`) into `curBase`, jumping to `hCont`. -/
macro "step_i32_field" deps:ident ab:ident bufPtr:ident cap:ident hvf:ident
    tag32:term "," tagByte:term "," val:term "," curBase:ident ","
    rwPrev:tactic "," hFit:term "," hCont:ident : tactic =>
  `(tactic| (
    pq_steps; rw [sext32_trunc32]; pq_branch_bv hf0
    · have hz : ($val) = 0#32 := beq_iff_eq.mp hf0
      exact pq_conseq (by sep_perm)
        ($hCont $curBase (by $rwPrev; rw [hz, encodeInt32Field_zero, List.append_nil]))
    · have hne : ($val) ≠ 0#32 := fun h => by rw [h] at hf0; simp at hf0
      have hfeq : encodeInt32Field ($tag32) ($val) = [$tagByte] ++ encodeVarint (($val).signExtend 64) := by
        rw [encodeInt32Field_ne_zero ($tag32) ($val) hne,
          show encodeKey ($tag32) .varint = [$tagByte] by decide]
      have hflen : ($curBase).length + 1 + (encodeVarint (($val).signExtend 64)).length ≤ $cap := by
        have hfe := $hFit; rw [hfeq] at hfe
        simp only [List.length_append, List.length_singleton] at hfe; omega
      open_vec_push $bufPtr $cap $hvf $curBase; pq_enter; pq_steps
      close_vec_byte $curBase, $tagByte, $hvf
      pq_call_var $deps, (($val).signExtend 64), ($ab 0 + 12#64), $bufPtr, $cap, ($curBase ++ [$tagByte])
      · pq_steps
        exact pq_conseq (by sep_perm)
          ($hCont (($curBase ++ [$tagByte]) ++ encodeVarint (($val).signExtend 64))
            (by $rwPrev; rw [hfeq, List.append_assoc]))
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

/-! ## 4. `V1Word0Spec` & `Dfrac`-Polymorphic V2 Peek/Unpeek Helpers -/

@[expose] def V1Word0Spec (v : V1State) (w : BitVec 64) : Prop :=
  ConditionHolds .EQ (addPState w 3#64) = false ∧
  match v.innerState with
  | none                           => w = nicheMinus2Word
  | some (.keysUnsampled _)        => w = 0x8000000000000000#64
  | some (.keysSampled _)          => w = 0x8000000000000001#64
  | some (.headerSent _)           => w = 0x8000000000000002#64
  | some (.ct1Received _)          => w = 0x8000000000000003#64
  | some (.ekSentCt1Received _)    => w = 0x8000000000000004#64
  | some (.noHeaderReceived _)     => w = 0x8000000000000005#64
  | some (.headerReceived _)       => w = 0x8000000000000006#64
  | some (.ct1Sampled c)           =>
      ConditionHolds .NE (addPState w 2#64) = true ∧
      ConditionHolds .CC (subPState (w ^^^ 0x8000000000000000#64) 0xb#64) = false ∧
      ConditionHolds .EQ (addPState w 1#64) = c.uc.isNone
  | some (.ekReceivedCt1Sampled _) => w = 0x8000000000000008#64
  | some (.ct1Acknowledged _)      => w = 0x8000000000000009#64
  | some (.ct2Sampled _)           => w = 0x800000000000000a#64

section WpHelpers
variable {Q : SepProp}

private theorem wp_sepElim : SepElim (fun P : SepProp => P ⊢ Q) :=
  ⟨fun h hk => Entails.trans h hk, fun hk => sepExists_elim hk, fun hk => pure_sepConj_elim_left hk⟩

theorem wp_pull_ex {α : Type} {Φ : α → SepProp} {R : SepProp}
    (hk : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left Φ R)) (sepExists_elim hk)

theorem wp_pull_pure {φ : Prop} {P R : SepProp}
    (hk : φ → (P ∗ R) ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left hk)

theorem wp_peek_byteVec {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p dq bs) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  peek_byteVec wp_sepElim p dq bs hperm hk

theorem wp_peek_polyEncoder {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder)
    (hperm : P ⊢ PolynomialEncoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  peek_polyEncoder wp_sepElim p dq pb hperm hk

theorem wp_peek_polyDecoder {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder)
    (hperm : P ⊢ PolynomialDecoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  peek_polyDecoder wp_sepElim p dq pb hperm hk

/-- Generic `vecNoneNicheWord` (niche `-1`) option peek combinator for `Option α` whose `some`
    starts with a `SpqrByteVecOwn` (or `Polynomial{Encoder,Decoder}PBOwn`) capacity word. -/
theorem wp_peek_opt_niche1 {α : Type} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option α) (Own : Option α → SepProp)
    (sz : Nat)
    (hnone : Own none = (∃ₛ tail, ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = sz - 8⌝ ∗
      ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail))
    (hsome : ∀ a,
      (∀ (_ : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
        ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ Own (some a)) →
        (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q),
        (Own (some a) ∗ Frame) ⊢ Q))
    (hperm : P ⊢ Own opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ConditionHolds .NE (addPState w 1#64) = opt.isSome →
      ConditionHolds .EQ (addPState w 2#64) = false →
      ConditionHolds .NE (addPState w 2#64) = true →
      ConditionHolds .EQ (addPState w 3#64) = false →
      ConditionHolds .CC (subPState (w ^^^ 0x8000000000000000#64) 0xb#64) = false →
      ((ptsToU64 p dq w ∗ rest) ⊢ Own opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_
  cases opt with
  | none =>
    rw [hnone]
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide : _ = true) (by decide : _ = false)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [hnone]; exact pack_ex_pure tail hp Entails.rfl))
  | some a =>
    exact hsome a fun cap rest hcap hrep =>
      hk (BitVec.ofNat 64 cap) rest (eq_cap_add1 hcap) (ne_cap_add1 hcap)
        (eq_cap_add2 hcap) (ne_cap_add2 hcap)
        (eq_cap_add3 hcap) (cc_xor_sign_11_false hcap) hrep

/-- Generic helper for `some a` branch of `wp_peek_opt_niche1` when `Own (some a) = ⌜φ⌝ ∗ SpqrByteVecOwn b p dq v ∗ Tail`. -/
theorem wp_peek_vec_head {block : BitVec 64 → Nat → SepProp} {φ : Prop} {Tail Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ ⌜φ⌝ ∗ SpqrByteVecOwn block p dq bs ∗ Tail) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) :
    ((⌜φ⌝ ∗ SpqrByteVecOwn block p dq bs ∗ Tail) ∗ Frame) ⊢ Q := by
  refine wp_pull_pure fun hp => ?_
  refine wp_peek_byteVec p dq bs (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
  refine Entails.trans (by sep_perm) (hk cap (vrest ∗ Tail) hcap ?_)
  exact pure_sepConj_intro_left hp
    (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ Tail)
      (sepConj_mono_left Tail hvrep))

theorem wp_peek_optAuth {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator)
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ConditionHolds .EQ (addPState w 2#64) = false →
      ConditionHolds .NE (addPState w 2#64) = true →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptProtoAuthenticatorOwn block p dq) 48 rfl
    (fun a hk' => wp_peek_vec_head p dq a.rootKey hk') hperm
    (fun w r h1 _ h2 h3 _ _ hr => hk w r h1 h2 h3 hr)

/-- Generic `nicheMinus2Word` (niche `-2`) option peek combinator for `Option α` whose `some`
    starts with `OptProtoAuthenticatorOwn` followed by a tail (`Unchunked.{NoHeaderReceived,Ct2Sent}`). -/
theorem wp_peek_opt_niche2_auth {α : Type} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option α) (Own : Option α → SepProp)
    (getAuth : α → Option ProtoAuthenticator) (tailOf : α → SepProp) (bndOf : α → Prop)
    (hnone : Own none = (∃ₛ tail, ⌜p.toNat + 56 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail))
    (hsome : ∀ a, Own (some a) = (⌜bndOf a⌝ ∗ OptProtoAuthenticatorOwn block p dq (getAuth a) ∗ tailOf a))
    (hperm : P ⊢ Own opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .NE (addPState w 2#64) = opt.isSome →
      ConditionHolds .EQ (addPState w 2#64) = opt.isNone →
      (∀ u, opt = some u → ConditionHolds .EQ (addPState w 1#64) = (getAuth u).isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ Own opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_
  cases opt with
  | none =>
    rw [hnone]
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) (by decide : _ = false) (by decide : _ = true)
        (fun _ h => nomatch h)
        (by rw [hnone]; exact pack_ex_pure tail hp Entails.rfl))
  | some a =>
    rw [hsome a]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_optAuth p dq (getAuth a) (by sep_frame; exact Entails.rfl) fun w arest heq1 heq2 hne2 harep => ?_
    refine Entails.trans (by sep_perm) (hk w (arest ∗ tailOf a) hne2 heq2 (fun _ hu => by cases hu; exact heq1) ?_)
    rw [hsome a]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ tailOf a) (sepConj_mono_left _ harep))

theorem wp_peek_optUcEkSentCt1Recv {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSentCt1Received)
    (hperm : P ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedEkSentCt1ReceivedPBOwn block p dq) 104 rfl
    (fun u hk' => wp_peek_vec_head p dq u.dk hk') hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optUcCt1Sent {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1Sent)
    (hperm : P ⊢ OptUnchunkedCt1SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedCt1SentPBOwn block p dq) 128 rfl
    (fun u hk' => wp_peek_vec_head p dq u.hdr hk') hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optPolyDec {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder)
    (hperm : P ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ConditionHolds .NE (addPState w 1#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptPolyDecoderPBOwn block p dq) 40 rfl
    (fun d hk' => wp_peek_polyDecoder p dq d (by sep_frame; exact Entails.rfl) hk') hperm
    (fun w r h1 h2 _ _ _ _ hr => hk w r h1 h2 hr)

theorem wp_peek_optPolyEnc {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder)
    (hperm : P ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ConditionHolds .NE (addPState w 1#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptPolyEncoderPBOwn block p dq) 56 rfl
    (fun e hk' => wp_peek_polyEncoder p dq e (by sep_frame; exact Entails.rfl) hk') hperm
    (fun w r h1 h2 _ _ _ _ hr => hk w r h1 h2 hr)

theorem wp_peek_v1State {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (v : V1State)
    (hperm : P ⊢ V1StatePBOwn block p dq v ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), V1Word0Spec v w →
      ((ptsToU64 p dq w ∗ rest) ⊢ V1StatePBOwn block p dq v) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_; let ⟨is⟩ := v; dsimp only [V1StatePBOwn]
  cases is with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) ⟨by decide, rfl⟩
        (by dsimp only [V1StatePBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some s =>
    cases s with
    | ct1Sampled c =>
      dsimp only [ChunkedCt1SampledPBOwn]; refine wp_pull_pure fun hcp => ?_
      let tailPolys := OptPolyEncoderPBOwn block (p + 0x80#64) dq c.sendingCt1 ∗
        OptPolyDecoderPBOwn block (p + 0xb8#64) dq c.receivingEk
      refine wp_peek_opt_niche1 p dq c.uc (OptUnchunkedCt1SentPBOwn block p dq) 128 rfl
        (fun u hk' => wp_peek_vec_head p dq u.hdr hk') (by sep_perm)
        fun w ucRest heq1 _ _ hne2 heq3 hcc hucRep => ?_
      refine Entails.trans (by dsimp only [tailPolys]; sep_perm)
        (hk w (ucRest ∗ tailPolys) ⟨heq3, hne2, hcc, heq1⟩ ?_)
      dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]
      exact pure_sepConj_intro_left hcp
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ ucRest) ∗ tailPolys)
          (sepConj_mono_left _ hucRep))
    | _ =>
      refine wp_pull_ex fun tail => wp_pull_pure fun hp => ?_
      rw [sepConj_assoc]
      exact hk _ _ ⟨by decide, rfl⟩ (by dsimp only [V1StatePBOwn]; exact pack_ex_pure tail hp Entails.rfl)

end WpHelpers

/-- Shared macro to peek and encode an optional `ProtoAuthenticator` field (tag 2) at `authAddr`. -/
macro "step_opt_auth" deps:ident dq:ident ab:ident bufPtr:ident cap:ident
    hauth:ident a:ident authAddr:term "," authVal:term "," curA:ident "," hFitA:term ","
    onNone:tactic "," onSome:tactic : tactic =>
  `(tactic| (
    refine wp_peek_optAuth ($authAddr) $dq ($authVal) (by sep_frame; exact AtomSep.Entails.rfl)
      fun _ _ heqA _ _ haRep => ?_
    pq_enter; pq_steps
    cases hauth_ : $authVal with
    | none =>
      rw [hauth_] at heqA; dsimp only [Option.isNone] at heqA
      rw [heqA]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      pq_sep_rw [haRep]; have $hauth := hauth_; $onNone
    | some $a =>
      rw [hauth_] at heqA; dsimp only [Option.isNone] at heqA
      rw [heqA]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hauth_] at haRep; pq_sep_rw [haRep]; dsimp only [OptProtoAuthenticatorOwn]
      pq_enter
      pq_call_fix (($deps).fnSpec_auth ($authAddr) ($ab 0 + 12#64) $bufPtr $a $cap $curA)
      · pq_steps; have $hauth := hauth_; $onSome
      · exact ⟨rfl, rfl, by have hfa := $hFitA; rw [hauth_] at hfa; dsimp only [encodeOptMessage] at hfa; exact hfa⟩))

/-! ## 5. Shared Epilogue `B87` & Shared `V1State` Poly Tail Blocks -/

private theorem ptsToU64_pair_eq_128 (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes128 (b ++ a)) := by
  change (ptsTo addr .full (leBytes64 a) ∗ ptsTo (addr + 8#64) .full (leBytes64 b)) = _
  rw [AtomSep.array_leBytes128_append64 b a,
      ptsTo_append (by have h1 : (leBytes64 a).length = 8 := rfl
                       have h2 : (leBytes64 b).length = 8 := rfl; omega)]
  rfl

theorem b87_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {aSN : Nat} {ab : Nat → BitVec 64}
    {post tailPost : List Val → SepProp}
    {outVecPtr bufPtr : BitVec 64} {cap : Nat} {fullBs : List (BitVec 8)} {Frame : SepProp}
    (hfull : fullBs.length = cap) (hout_bnd : outVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hpost : (SpqrByteVecCapOwn outVecPtr bufPtr cap fullBs ∗ Frame) ⊢ post []) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab
      (fun rv => post rv ∗ allocasUninit ab [36] 0) 87 [.i64 outVecPtr]
      (ptsToUninit (ab 0) 12 ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap fullBs ∗
        ptsToUninit outVecPtr 24 ∗ Frame) tailPost := by
  unfold SpqrByteVecCapOwn
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_left_comm _ _ _)) (wp_pull_pure fun hpv => ?_)
  rcases hpv with ⟨_, _, hc63, hbne, hbbd⟩
  have ha20 : (ab 0 + 12#64) + 8#64 = ab 0 + 20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (ab 0 + 12#64) + 16#64 = ab 0 + 28#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha20, ha28, hfull]
  have hpair_sp := ptsToU64_pair_eq_128 (ab 0 + 12#64) (BitVec.ofNat 64 cap) bufPtr
  rw [ha20] at hpair_sp; pq_sep_rw [Entails.of_eq hpair_sp]
  rw [ptsToUninit_add (addr := outVecPtr) (m := 16) (n := 8) (by decide)]
  pq_enter
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, ← ptsToU64_pair_eq_128 outVecPtr (BitVec.ofNat 64 cap) bufPtr]
  have hrecl : (ptsToUninit (ab 0) 12 ∗ ptsTo (ab 0 + 12#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) ∗
      ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 cap)) ⊢ |==> allocasUninit ab [36] 0 := by
    dsimp only [allocasUninit]
    have h16 : ptsTo (ab 0 + 12#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap)) ⊢
        |==> ptsToUninit (ab 0 + 12#64) 16 :=
      ptsTo_uninit_of_full (ab 0 + 12#64) (leBytes128 (bufPtr ++ BitVec.ofNat 64 cap))
    have h8 : ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 cap) ⊢
        |==> ptsToUninit (ab 0 + 28#64) 8 :=
      ptsTo_uninit_of_full (ab 0 + 28#64) (leBytes64 (BitVec.ofNat 64 cap))
    have h24 : (ptsToUninit (ab 0 + 12#64) 16 ∗ ptsToUninit (ab 0 + 28#64) 8) =
        ptsToUninit (ab 0 + 12#64) 24 := by
      have := ptsToUninit_add (addr := ab 0 + 12#64) (m := 16) (n := 8) (by decide)
      rw [BitVec.add_assoc] at this; exact this.symm
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (AtomSep.sepConj_mono h16 h8)
      (AtomSep.bupd_sepConj _ _))) (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
    rw [h24, ← ptsToUninit_add (addr := ab 0) (m := 12) (n := 24) (by decide)]
    exact Entails.of_eq (AtomSep.sepConj_emp _).symm
  have hpack_out :
      (ptsToU64 outVecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (outVecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (outVecPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full fullBs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 cap) (cap - cap))) ⊢
      SpqrByteVecCapOwn outVecPtr bufPtr cap fullBs := by
    unfold SpqrByteVecCapOwn; rw [hfull]
    exact pure_sepConj_intro_left ⟨hout_bnd, Nat.le_refl _, hc63, hbne, hbbd⟩ Entails.rfl
  refine Entails.trans ?_ (AtomSep.bupd_frame_l (post []) (allocasUninit ab [36] 0))
  refine Entails.trans ?_ (AtomSep.sepConj_mono hpost hrecl)
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hpack_out)); sep_perm

section PolyTails
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
  {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
  {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
  {polyPtr outVecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)} {Frame : SepProp}
include deps

theorem b128_polyDec_ok {pb : PolynomialDecoder}
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 128 [.i64 polyPtr, .i64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter
  refine pq_call_msgDyn0 rfl (by omega) (deps.fnSpec_polyDec 3#32 polyPtr (ab 0 + 12#64) bufPtr pb cap curBs)
    (by sep_frame; exact Entails.rfl) (by pq_steps; exact pq_conseq (by sep_perm) hk)
    ⟨rfl, rfl, rfl, by decide, by decide, hfit⟩

theorem b220_polyDec_ok {pb : PolynomialDecoder}
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw 2#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage PolynomialDecoder.encodeRaw 2#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 220 [.i64 polyPtr, .i64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter
  refine pq_call_msgDyn0 rfl (by omega) (deps.fnSpec_polyDec 2#32 polyPtr (ab 0 + 12#64) bufPtr pb cap curBs)
    (by sep_frame; exact Entails.rfl) (by pq_steps; exact pq_conseq (by sep_perm) hk)
    ⟨rfl, rfl, rfl, by decide, by decide, hfit⟩

theorem b261_polyDec_ok {tag : BitVec 32} {tag64 : BitVec 64} {pb : PolynomialDecoder}
    (htag : tag64.truncate 32 = tag) (htag_lo : 1 ≤ tag.toNat) (htag_hi : tag.toNat < 2 ^ 29)
    (hfit : curBs.length + (encodeMessage PolynomialDecoder.encodeRaw tag pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 261 [.i64 polyPtr, .i64 tag64, .i64 outVecPtr]
      (PolynomialDecoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter
  refine pq_call_msgDyn0 rfl (by omega) (deps.fnSpec_polyDec tag polyPtr (ab 0 + 12#64) bufPtr pb cap curBs)
    (by sep_frame; exact Entails.rfl) (by pq_steps; exact pq_conseq (by sep_perm) hk)
    ⟨by simpa using htag, rfl, rfl, htag_lo, htag_hi, hfit⟩

theorem b286_polyEnc_ok {pb : PolynomialEncoder}
    (hfit : curBs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 286 [.i64 polyPtr, .i64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter
  refine pq_call_msgFixed rfl (by omega) (deps.fnSpec_polyEnc polyPtr (ab 0 + 12#64) bufPtr pb cap curBs)
    (by sep_frame; exact Entails.rfl) (fun _ => by pq_steps; exact pq_conseq (by sep_perm) hk)
    ⟨rfl, rfl, hfit⟩

theorem b285_polyEnc_ok {pb : PolynomialEncoder}
    (hfit : curBs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ Frame) tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 285 [.i64 polyPtr, .i64 outVecPtr]
      (PolynomialEncoderPBOwn m.Block polyPtr dq pb ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter; exact b286_polyEnc_ok deps hfit hk

end PolyTails

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase
