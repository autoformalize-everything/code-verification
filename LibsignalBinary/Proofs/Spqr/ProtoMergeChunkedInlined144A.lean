/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked
import GeneratedLean.VDec.SpqrMergeChHdrSentDecomp
import GeneratedLean.VDec.SpqrMergeChEkRecvCt1SampDecomp
import GeneratedLean.VDec.SpqrMergeChKeysSampDecomp
import GeneratedLean.VDec.SpqrMergeChHdrRecvDecomp
import GeneratedLean.VDec.SpqrMergeChKeysUnsampDecomp
import GeneratedLean.VDec.SpqrMergeChNoHdrRecvDecomp
import GeneratedLean.VDec.SpqrMergeChCt2SampDecomp
import GeneratedLean.VDec.SpqrMergeChCt1RecvDecomp
import GeneratedLean.VDec.SpqrMergeChEkSentCt1RecvDecomp
import GeneratedLean.VDec.SpqrMergeChCt1AckDecomp
import GeneratedLean.VDec.SpqrMergeChCt1SampDecomp
meta import Lean

/-!
# SPQR v1.6.0 Chunked Merge Contracts (All 11 Variants, V2)

Unified `ProofLib.VDec.V2` + `IPM` + `ABI.V2` proofs of `prost::encoding::message::merge` for
all eleven `v1_state::chunked::*` variants: the seven inlined-`Unchunked` variants (`HS`, `ERCS`,
`KS`, `HR`, `KU`, `NHR`, `C2S`) and the four direct-subcall variants (`CR`, `ESCR`, `CA`, `CS`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined144A

private theorem drop_drop_sub_len {α : Type _} {bs cur rest : List α}
    (h1 : rest = cur.drop (cur.length - rest.length))
    (h2 : cur = bs.drop (bs.length - cur.length)) :
    rest = bs.drop (bs.length - rest.length) := by
  have hl1 : rest.length ≤ cur.length := by
    have := congrArg List.length h1; rw [List.length_drop] at this; omega
  have hl2 : cur.length ≤ bs.length := by
    have := congrArg List.length h2; rw [List.length_drop] at this; omega
  have hlen : (bs.drop (bs.length - cur.length)).length = cur.length := by
    rw [List.length_drop]; omega
  calc rest = cur.drop (cur.length - rest.length) := h1
    _ = (bs.drop (bs.length - cur.length)).drop (cur.length - rest.length) := by rw [← h2]
    _ = bs.drop (bs.length - cur.length + (cur.length - rest.length)) := List.drop_drop
    _ = bs.drop (bs.length - rest.length) := by
          congr 1; omega

private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let some g ← g.falseOrByContra | return
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let mut negFVar? : Option Lean.FVarId := none
    let mut cands : Array (Lean.Expr × Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      negFVar? := some decl.fvarId
    let some negFVar := negFVar? | throwError "pm_omega: empty context"
    let negExpr := Lean.mkFVar negFVar
    let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
    let seed0 := (Lean.collectFVars {} negTy).fvarSet
    -- Ignore pervasive outer parameters when doing tight Tier-1 overlap
    let mut ignoreSet : Lean.FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let s := decl.userName.toString
      if s == "bs" || s == "deps" || s == "pl" || s == "ctx" || s == "mode" ||
         s == "heap" || s == "block" || s == "onExit" || s == "dq" || s == "msg" ||
         s == "msgPtr" || s == "bufPtrPtr" || s == "slicePtr" || s == "dataPtr" ||
         s == "ab" || s == "physAvail" || s == "slotsAvail" || s == "curM" || s == "curU" ||
         s == "curF" || s == "rest0" || s == "cur" || s == "rest" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
      if ignoreSet.contains fv then acc else acc.insert fv
    for decl in lctx do
      if decl.isImplementationDetail || decl.fvarId == negFVar then continue
      let nmStr := decl.userName.toString
      if nmStr.startsWith "hcb_sc" then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, ty, fvs, !isAnd, true)
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    -- Tier 0: negated goal alone
    if (← tryFacts [negExpr]) then return
    -- Tier 1a: direct tight overlap (ignoring pervasive params) with non-And arith hyps
    let mut t1a : Array Lean.Expr := #[negExpr]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, _, fvs, nonAnd, _) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1a := t1a.push e
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    -- Tier 2: 2-hop tight overlap (no AST node cap — includes hbp_err/hbs_err/hpa_rem/hsa_rem!)
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    -- Tier 3: 1-hop overlap with full seed0 (includes rest0/cur/rest/bs/deps when goal mentions them)
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _, _) in cands do
      if fvarsOverlap fvs seed0 || fvarsOverlap fvs fvs1 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    -- Tier 4: all non-hcb_sc arithmetic hyps
    let mut t4 : Array Lean.Expr := #[negExpr]
    for (e, _, _, _, _) in cands do
      t4 := t4.push e
    if (← tryFacts t4.toList) then return
    -- Tier 5: full omega fallback
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax

open Arm64 (ConditionHolds CondCode leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToU32 ptsToU8 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full length_leBytes64 length_leBytes128)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (Val AllocaId)
open VDec.V2 (CallCfg wpBlock)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey
  skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_ekSent_mergeField protoPrefixStep_chunked_headerSent_mergeField
  protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
  protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
  protoPrefixStep_unchunked_headerSent_mergeField protoPrefixStep_chunked_keysSampled_mergeField
  protoPrefixStep_unchunked_headerReceived_mergeField
  protoPrefixStep_chunked_headerReceived_mergeField
  protoPrefixStep_unchunked_keysUnsampled_mergeField
  protoPrefixStep_chunked_keysUnsampled_mergeField
  protoPrefixStep_unchunked_noHeaderReceived_mergeField
  protoPrefixStep_chunked_noHeaderReceived_mergeField
  protoPrefixStep_unchunked_ct2Sent_mergeField protoPrefixStep_chunked_ct2Sampled_mergeField
  protoPrefixStep_chunked_ct1Received_mergeField protoPrefixStep_chunked_ekSentCt1Received_mergeField
  protoPrefixStep_chunked_ct1Acknowledged_mergeField protoPrefixStep_chunked_ct1Sampled_mergeField
  protoPrefixStep_unchunked_ekSentCt1Received_mergeField protoPrefixStep_unchunked_ct1Sent_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn ChunkedHeaderSentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn ChunkedKeysSampledPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn ChunkedCt2SampledPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom bytesMergeAtom
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  mergeChunkedHeaderSentAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedKeysSampledAtom mergeChunkedHeaderReceivedAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedNoHeaderReceivedAtom mergeChunkedCt2SampledAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt1SampledAtom
  decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers mergeMessage_of_bin_none
  prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs
  polyEnc_mergeMessage_pts_polys_le merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs
  polyDec_mergeMessage_pts_le merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked (
  merge_unchunked_ek_sent_ct1_received_unified_atom_ok
  merge_unchunked_ct1_sent_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (cst16NicheBytes leBytes128_cst16NicheBytes
  sub_msg_err_rem SpqrByteVecCapRest spqrByteVecOwn_open spqrByteVecOwn_close
  cst16Word ro_cst16_ptsTo ptsTo_16_to_uninit bv64_add_nat_add add_flags_niche_eq
  pm_wt_tr32_tr8 dv_ok_or_lin_of_canon pm_wt_ne2_of_sub64 pm_wt_eq2_of_sub64
  pm_wt_ne0_of_nz64 pm_wt_eq0_of_zr64 pm_lt_of_sub_cc pm_le_of_not_cc pm_tr32_zext64_lsr3
  pm_tag_ne_of_le2 pm_tag_ne_of_gt2 pm_tag_ne_of_gt2_gt pm_tag_ne_of_le2_gt
  join_pair64_at uninit_48_for_storePair niche_prefix_to_uninit_v2
  optPolyEnc_none_to_uninit_off polyEncFlexOwn_of_v2_stps_off
  optPolyDec_none_to_uninit_off polyDecFlexOwn_of_v2_stps_off
  polyEncPBOwn_open_cap polyDecPBOwn_open_cap
  optAuth_none_to_uninit_off authFlexOwn_of_v2_stps_off protoAuth_open_cap
  inner_exit_ok_gen bytes_step_err_budget inner_err_budget_from_cur inner_err3_budget_from_cur
  inner_auth_err_budget inner_varint_err_budget)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  MaybeZeroCapByteVecOwn AuthFlexOwn PolyEncFlexOwn PolyDecFlexOwn
  UcEkSentCt1RecvFlexOwn UcCt1SentFlexOwn bytesCostP bytesCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok
  loopBudgetU_has_step_lin loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le loopBudgetU_varint_le
  entry_dv_ok_or_lin
  UcEkSentFlexOwn ucEkSentFlexOwn_to_own UcCt1SentEkRecvFlexOwn ucCt1SentEkRecvFlexOwn_to_own
  UcHdrSentFlexOwn ucHdrSentFlexOwn_to_own UcHdrRecvFlexOwn ucHdrRecvFlexOwn_to_own
  authStepCanon polyEncStepCanon polyDecStepCanon
  ucEkSentStepCanon chunkedHSStepCanon ucCt1SentEkRecvStepCanon chunkedERCSStepCanon
  ucHeaderSentStepCanon chunkedKSStepCanon ucHeaderRecvStepCanon chunkedHRStepCanon
  ucKeysUnsampledStepCanon chunkedKUStepCanon ucNoHeaderRecvStepCanon chunkedNHRStepCanon
  ucCt2SentStepCanon chunkedC2SStepCanon
  ucEkSentCt1RecvStepCanon ucCt1SentStepCanon
  chunkedCRStepCanon chunkedESCRStepCanon chunkedCAStepCanon chunkedCSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  ucEkSentFlexOwn_default_of_stps ucCt1SentEkRecvFlexOwn_default_of_stps
  ucHdrSentFlexOwn_default_of_stps
  ucEkSentCt1RecvFlexOwn_default_of_stps ucCt1SentFlexOwn_default_of_stps
  innerBudgetU_init inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok innerBudgetU_bytes_budget
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs
  chunkedHeaderSentCallOffs chunkedEkRecvCt1SampledCallOffs
  chunkedKeysSampledCallOffs chunkedHeaderReceivedCallOffs
  chunkedKeysUnsampledCallOffs chunkedNoHeaderReceivedCallOffs chunkedCt2SampledCallOffs
  chunkedCt1ReceivedCallOffs chunkedEkSentCt1ReceivedCallOffs
  chunkedCt1AcknowledgedCallOffs chunkedCt1SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  pmPost pm_ret_ok pm_ret_err pm_errKind_tail_ok pm_err_ptr_ne_zero
  pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 pm_le_of_sub_cs pm_lt_of_not_cs pm_sub_len_eq
  pm_ofNat_le_of_ls pm_ofNat_gt_of_ls pm_ofNat_eq_of_subPState pm_ofNat_ne_of_subPState pm_join2_b8
  checkCall_ofFn_c liftFn_prostMerge_abiCallOk fnSpecAt_atom_add_zero
  fnSpecAt_errFromUninit fnSpecAt_errPushWrap fnSpecAt_subDecodeVarint
  fnSpecAt_subSkipField fnSpecAt_subBytesMerge fnSpecAt_subMessageMerge
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec subDecodeVarintV2Spec
  subSkipFieldV2Spec subBytesMergeV2Spec subMessageMergeV2Spec
  ptsTo_nil_intro uninit_split_at uninit_split_8 uninit_rejoin_at add_bnd_v2
  uninit_48_for_err8 uninit_48_for_err10 uninit_48_for_err16
  forget_subCursor_v2 ptsToU64_to_raw raw_to_ptsToU64)
open LibsignalBinary.Generated.Spqr (
  cst16_off0Atom cst16_off10Atom cst16_off20Atom cst16_off30Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst8_off48Atom)
open GeneratedLean.VDec.SpqrMergeChHdrSentDecomp (
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints spqrMergeChHdrSentIR
  spqrMergeChHdrSent_decompiled)
open GeneratedLean.VDec.SpqrMergeChEkRecvCt1SampDecomp (
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints spqrMergeChEkRecvCt1SampIR
  spqrMergeChEkRecvCt1Samp_decompiled)
open GeneratedLean.VDec.SpqrMergeChKeysSampDecomp (
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints spqrMergeChKeysSampIR
  spqrMergeChKeysSamp_decompiled)
open GeneratedLean.VDec.SpqrMergeChHdrRecvDecomp (
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints spqrMergeChHdrRecvIR
  spqrMergeChHdrRecv_decompiled)
open GeneratedLean.VDec.SpqrMergeChKeysUnsampDecomp (
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints spqrMergeChKeysUnsampIR
  spqrMergeChKeysUnsamp_decompiled)
open GeneratedLean.VDec.SpqrMergeChNoHdrRecvDecomp (
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints spqrMergeChNoHdrRecvIR
  spqrMergeChNoHdrRecv_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt2SampDecomp (
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints spqrMergeChCt2SampIR
  spqrMergeChCt2Samp_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt1RecvDecomp (
  spqrMergeChCt1RecvMachCFG spqrMergeChCt1RecvHints spqrMergeChCt1RecvIR
  spqrMergeChCt1Recv_decompiled)
open GeneratedLean.VDec.SpqrMergeChEkSentCt1RecvDecomp (
  spqrMergeChEkSentCt1RecvMachCFG spqrMergeChEkSentCt1RecvHints spqrMergeChEkSentCt1RecvIR
  spqrMergeChEkSentCt1Recv_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt1AckDecomp (
  spqrMergeChCt1AckMachCFG spqrMergeChCt1AckHints spqrMergeChCt1AckIR
  spqrMergeChCt1Ack_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt1SampDecomp (
  spqrMergeChCt1SampMachCFG spqrMergeChCt1SampHints spqrMergeChCt1SampIR
  spqrMergeChCt1Samp_decompiled)

/-! ## 1. Shared `Unchunked` Niche-Init & Cap-Open Helpers -/

private theorem optUc_none_split_tail40_u8 (p : BitVec 64) (tail : List (BitVec 8))
    (k tailLen : Nat) (ht : tail.length = tailLen) (hteq : tailLen = k + 48)
    (hok : 8 + tailLen ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p (8 + k) ∗
        ptsTo (p + BitVec.ofNat 64 (8 + k)) .full ((tail.drop k).take 40) ∗
        ptsToUninit (p + BitVec.ofNat 64 (48 + k)) 8) := by
  have hu := niche_prefix_to_uninit_v2 p tail k tailLen ht (by omega) hok
  have h40 : ((tail.drop k).take 40).length = 40 := by simp [ht, hteq]
  have h8 : ((tail.drop k).drop 40).length = 8 := by simp [ht, hteq]
  have hsp := ptsTo_append (addr := p + BitVec.ofNat 64 (8 + k)) (dq := .full)
    (bs1 := (tail.drop k).take 40) (bs2 := (tail.drop k).drop 40) (by rw [h40, h8]; decide)
  rw [List.take_append_drop, h40, bv64_add_nat_add,
      show 8 + k + 40 = 48 + k by omega] at hsp
  have hu8 : ptsTo (p + BitVec.ofNat 64 (48 + k)) .full ((tail.drop k).drop 40) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 (48 + k)) 8 := by
    have h := ptsTo_uninit_of_full (p + BitVec.ofNat 64 (48 + k)) ((tail.drop k).drop 40)
    rwa [h8] at h
  iStart as [h0 htl]
  iMod (hu) with [h0 htl] as [uPre hrem]
  iDestruct (Entails.of_eq hsp) with [hrem] as [ht40 hlast]
  iMod (hu8) with [hlast] as uEnd
  iFrame

private theorem optUc80_none_to_uninit_v2 (p : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length = 72) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗
        ptsTo (p + 0x20#64) .full ((tail.drop 24).take 40) ∗ ptsToUninit (p + 0x48#64) 8) := by
  have h := optUc_none_split_tail40_u8 p tail 24 72 ht (by decide) (by decide)
  rw [uninit_split_at p 16 16 (by decide)] at h
  iStart as [h0 htl]
  iMod (h) with [h0 htl] as [[u0 u1] [ht40 u48]]
  iFrame

private theorem optUcCt1SentEkRecv_none_to_uninit_v2 (p : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length = 120) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
        ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
        ptsTo (p + 0x50#64) .full ((tail.drop 72).take 40) ∗ ptsToUninit (p + 0x78#64) 8) := by
  have h := optUc_none_split_tail40_u8 p tail 72 120 ht (by decide) (by decide)
  have h80 : ptsToUninit p 80 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
        ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16) := by
    rw [uninit_split_at p 64 16 (by decide), uninit_split_at p 48 16 (by decide),
        uninit_split_at p 32 16 (by decide), uninit_split_at p 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  rw [h80] at h
  iStart as [h0 htl]
  iMod (h) with [h0 htl] as [[u0 [u1 [u2 [u3 u4]]]] [ht40 u78]]
  iFrame

private theorem optUcHdrSent_none_to_uninit_v2 (p : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length = 96) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗
        ptsToUninit (p + 0x28#64) 16 ∗ ptsTo (p + 0x38#64) .full ((tail.drop 48).take 40) ∗
        ptsToUninit (p + 0x60#64) 8) := by
  have h := optUc_none_split_tail40_u8 p tail 48 96 ht (by decide) (by decide)
  have h56 : ptsToUninit p 56 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗
        ptsToUninit (p + 0x28#64) 16) := by
    rw [uninit_split_at p 40 16 (by decide), uninit_split_at p 32 8 (by decide),
        uninit_split_at p 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  rw [h56] at h
  iStart as [h0 htl]
  iMod (h) with [h0 htl] as [[u0 [u1 [u2 u3]]] [ht40 u60]]
  iFrame

private theorem leBytes128_w128_cst16 :
    leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0) = cst16NicheBytes := by
  rw [AtomSep.word128OfBytesLE_leBytes128]; exact leBytes128_cst16NicheBytes

private theorem join_pair64_off (p off a b : BitVec 64) :
    (ptsTo (p + off) .full (leBytes64 a) ∗ ptsTo (p + (off + 8#64)) .full (leBytes64 b)) ⊢
      ptsTo (p + off) .full (leBytes64 a ++ leBytes64 b) :=
  join_pair64_at (BitVec.add_assoc p off 8#64) a b

private theorem ucEkSentFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8))
    (hb : p.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x20#64) .full tail40 ∗ ptsTo (p + 0x48#64) .full (leBytes64 0#64)) ⊢
      UcEkSentFlexOwn fresh block p default := by
  have hdef := ucEkSentFlexOwn_default_of_stps fresh block p tail40 hb ht40
  rw [← leBytes128_cst16NicheBytes] at hdef
  iStart as [a0 a1 a2 a3 a4]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iApply (hdef); iFrame

private theorem ucCt1SentEkRecvFlexOwn_of_v2_stps (fresh : Bool)
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tail40 : List (BitVec 8))
    (hb : p.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (p + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x30#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x38#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x50#64) .full tail40 ∗ ptsTo (p + 0x78#64) .full (leBytes64 0#64)) ⊢
      UcCt1SentEkRecvFlexOwn (fresh, fresh, fresh) block p default := by
  have hdef := ucCt1SentEkRecvFlexOwn_default_of_stps fresh block p tail40 hb ht40
  rw [← leBytes128_cst16NicheBytes] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_off p 0x10#64 0#64 0#64) with [a2 a3] as p1
  iDestruct (join_pair64_off p 0x20#64 1#64 0#64) with [a4 a5] as p2
  iDestruct (join_pair64_off p 0x30#64 0#64 1#64) with [a6 a7] as p3
  iApply (hdef); iFrame

private theorem ucHdrSentFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8))
    (hb : p.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (p + 0x28#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x38#64) .full tail40 ∗ ptsTo (p + 0x60#64) .full (leBytes64 0#64)) ⊢
      UcHdrSentFlexOwn (fresh, fresh) block p default := by
  have hdef := ucHdrSentFlexOwn_default_of_stps fresh block p tail40 hb ht40
  rw [← leBytes128_cst16NicheBytes] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_off p 0x10#64 0#64 0#64) with [a2 a3] as p1
  iApply (hdef); iFrame

private theorem ucHdrRecvFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8))
    (hb : p.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x20#64) .full tail40 ∗ ptsTo (p + 0x48#64) .full (leBytes64 0#64)) ⊢
      UcHdrRecvFlexOwn fresh block p default :=
  ucEkSentFlexOwn_of_v2_stps fresh block p tail40 hb ht40

private theorem ucEkSentCt1RecvFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x28#64) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) ∗
     ptsTo (ptr + 0x38#64) .full tail40 ∗ ptsTo (ptr + 0x60#64) .full (leBytes64 0#64)) ⊢
      UcEkSentCt1RecvFlexOwn (fresh, fresh) block ptr default := by
  have hdef := ucEkSentCt1RecvFlexOwn_default_of_stps fresh block ptr tail40 hb ht40
  rw [← leBytes128_w128_cst16] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_off ptr 0x10#64 0#64 0#64) with [a2 a3] as p10
  iDestruct (raw_to_ptsToU64 (ptr + 0x20#64) 1#64) with [a4] as u20
  iDestruct (raw_to_ptsToU64 (ptr + 0x60#64) 0#64) with [a7] as u60
  iApply (hdef); iFrame

private theorem ucCt1SentFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x38#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x40#64) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) ∗
     ptsTo (ptr + 0x50#64) .full tail40 ∗ ptsTo (ptr + 0x78#64) .full (leBytes64 0#64)) ⊢
      UcCt1SentFlexOwn (fresh, fresh, fresh) block ptr default := by
  have hdef := ucCt1SentFlexOwn_default_of_stps fresh block ptr tail40 hb ht40
  rw [← leBytes128_w128_cst16] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_off ptr 0x10#64 0#64 0#64) with [a2 a3] as p10
  iDestruct (join_pair64_off ptr 0x20#64 1#64 0#64) with [a4 a5] as p20
  iDestruct (join_pair64_off ptr 0x30#64 0#64 1#64) with [a6 a7] as p30
  iDestruct (raw_to_ptsToU64 (ptr + 0x78#64) 0#64) with [a10] as u78
  iApply (hdef); iFrame

private theorem open_vec0_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (v : List (BitVec 8)) (P : Prop) (rest Q : SepProp)
    (hclose : (⌜P⌝ ∗ SpqrByteVecOwn block p .full v ∗ rest) ⊢ Q) :
    (⌜P⌝ ∗ SpqrByteVecOwn block p .full v ∗ rest) ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢ Q)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as [%hp hv hrest]
  iDestruct (spqrByteVecOwn_open block p v) with [hv] as ⟨%cap, %bptr, %hcap, hcap_u, hcr⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrByteVecCapRest block p v cap bptr ∗ rest)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr hre]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p v cap bptr hcap) with [hcu hr] as hv'
      iApply (hclose); iSplit; · exact hp
      · iFrame⟩
  · iFrame

private theorem add2_flags_ne_of_cap (cap : Nat) (hcap : cap < 2 ^ 63) :
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 2#64) = true := by
  simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h0; have hto := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega

private theorem add2_flags_ne_of_minus1 :
    ConditionHolds .NE (AtomSep.addPState vecNoneNicheWord 2#64) = true := by decide

private theorem uc56_none_to_init_slots (p ep : BitVec 64) (hep : p + 0x30#64 = ep)
    (tail : List (BitVec 8)) (ht : tail.length = 48) :
    (ptsTo p .full (leBytes64 nicheMinus2Word) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 8 ∗ ptsTo (p + 8#64) .full (tail.take 40) ∗ ptsToUninit ep 8) := by
  subst hep
  have ht40 : (tail.take 40).length = 40 := by simp [ht]
  have ht8 : (tail.drop 40).length = 8 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := tail.take 40) (bs2 := tail.drop 40) (by rw [ht40, ht8]; decide)
  rw [List.take_append_drop, ht40,
      show (p + 8#64) + 40#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu0 : ptsTo p .full (leBytes64 nicheMinus2Word) ⊢ |==> ptsToUninit p 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 nicheMinus2Word)
  have hu30 : ptsTo (p + 0x30#64) .full (tail.drop 40) ⊢ |==> ptsToUninit (p + 0x30#64) 8 := by
    simpa [ht8] using ptsTo_uninit_of_full (p + 0x30#64) (tail.drop 40)
  iStart as [h0 htl]
  iDestruct (Entails.of_eq hsp) with [htl] as [h40 h8]
  iMod (hu0) with [h0] as u0; iMod (hu30) with [h8] as u30; iFrame

private theorem optAuth_open_word0_ne_minus2 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block p .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ R : SepProp,
        ⌜ConditionHolds .NE (AtomSep.addPState w 2#64) = true ∧
          ((ptsTo p .full (leBytes64 w) ∗ R) ⊢ OptProtoAuthenticatorOwn block p .full opt)⌝ ∗
        ptsTo p .full (leBytes64 w) ∗ R := by
  rcases opt with _ | a
  · iStart as h; unfold OptProtoAuthenticatorOwn; dsimp only
    iDestruct h as ⟨%tail, %ht, hniche, htail⟩
    iDestruct (ptsToU64_to_raw p vecNoneNicheWord) with [hniche] as h0
    iExists vecNoneNicheWord; iExists (ptsTo (p + 8#64) .full tail)
    iSplit
    · exact ⟨add2_flags_ne_of_minus1, by
        iStart as [hw htl]
        iDestruct (raw_to_ptsToU64 p vecNoneNicheWord) with [hw] as hu
        iExists tail; iSplit; · exact ht
        · iFrame⟩
    · iFrame
  · iStart as h; unfold OptProtoAuthenticatorOwn ProtoAuthenticatorOwn; dsimp only
    iDestruct h as ⟨%hb, hchain, hkey⟩
    iDestruct (spqrByteVecOwn_open block p a.rootKey) with [hchain] as ⟨%cap, %bptr, %hcap, hcu, hr⟩
    iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcu] as h0
    iExists (BitVec.ofNat 64 cap)
    iExists (SpqrByteVecCapRest block p a.rootKey cap bptr ∗
      SpqrByteVecOwn block (p + 0x18#64) .full a.macKey)
    iSplit
    · exact ⟨add2_flags_ne_of_cap cap hcap, by
        iStart as [hw [hr' hk]]
        iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hw] as hu
        iDestruct (spqrByteVecOwn_close block p a.rootKey cap bptr hcap) with [hu hr'] as hc
        iSplit; · exact hb
        · iFrame⟩
    · iFrame

local syntax "pm144b_norm_err_addrs" : tactic
local macro_rules
  | `(tactic| pm144b_norm_err_addrs) => `(tactic| (
      (try rw [show ∀ (p : BitVec 64) (n : Nat),
          (p + 16#64) + BitVec.ofNat 64 (8 + n) = p + BitVec.ofNat 64 (24 + n) by
        intro p n; rw [bv64_add_nat_add]; congr 1; congr 1; omega])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 8#64 = p + 24#64 by
        intro p; rw [BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 10#64 = p + 26#64 by
        intro p; rw [BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 16#64 = p + 32#64 by
        intro p; rw [BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 8#64 + 1#64 = p + 25#64 by
        intro p; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 8#64 + 8#64 = p + 32#64 by
        intro p; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl])
      (try rw [bv64_add_nat_add])))

/-! ## 2. Unified V2 Proof Generator for All 7 Inlined Variants (`k = 0..6`) -/

private meta structure VIds where
  onExit : Lean.Ident
  pl : Lean.Ident
  ctx : Lean.Ident
  mode : Lean.Ident
  heap : Lean.Ident
  block : Lean.Ident
  deps : Lean.Ident
  msgPtr : Lean.Ident
  bufPtrPtr : Lean.Ident
  slicePtr : Lean.Ident
  dataPtr : Lean.Ident
  dq : Lean.Ident
  msg : Lean.Ident
  bs : Lean.Ident
  physAvail : Lean.Ident
  slotsAvail : Lean.Ident
  ab : Lean.Ident
  tailPost : Lean.Ident

private meta def mkVIds : VIds :=
  { onExit := Lean.mkIdent `onExit, pl := Lean.mkIdent `pl, ctx := Lean.mkIdent `ctx,
    mode := Lean.mkIdent `mode, heap := Lean.mkIdent `heap, block := Lean.mkIdent `block,
    deps := Lean.mkIdent `deps, msgPtr := Lean.mkIdent `msgPtr,
    bufPtrPtr := Lean.mkIdent `bufPtrPtr, slicePtr := Lean.mkIdent `slicePtr,
    dataPtr := Lean.mkIdent `dataPtr, dq := Lean.mkIdent `dq, msg := Lean.mkIdent `msg,
    bs := Lean.mkIdent `bs, physAvail := Lean.mkIdent `physAvail,
    slotsAvail := Lean.mkIdent `slotsAvail, ab := Lean.mkIdent `ab,
    tailPost := Lean.mkIdent `tailPost }

private meta def VIds.app (v : VIds) (nm : Lean.Ident) : Lean.MacroM (Lean.TSyntax `term) :=
  `($nm $(v.deps) $(v.msgPtr) $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.dq)
    $(v.msg) $(v.bs) $(v.physAvail) $(v.slotsAvail) $(v.ab) $(v.tailPost))

private meta def VIds.appT (v : VIds) (nm : Lean.Ident) : Lean.MacroM (Lean.TSyntax `term) :=
  v.app nm

private meta structure ModIds where
  cfg : Lean.Ident
  mcs : Lean.Ident
  wp : Lean.Ident
  outerIH : Lean.Ident
  inIH : Lean.Ident
  err7 : Lean.Ident
  err7c : Lean.Ident
  ok : Lean.Ident
  err6 : Lean.Ident
  err6c : Lean.Ident
  err4 : Lean.Ident
  err4c : Lean.Ident
  outPush : Lean.Ident
  outPushUc : Lean.Ident
  inFrom : Lean.Ident
  inStore : Lean.Ident
  inPush : Lean.Ident
  outPoly1 : Lean.Ident
  outPoly2 : Lean.Ident
  inEpoch : Lean.Ident
  inAuth : Lean.Ident
  inB1 : Lean.Ident
  inB2 : Lean.Ident
  inB3 : Lean.Ident
  innerLoop : Lean.Ident
  outTag1 : Lean.Ident
  outerLoop : Lean.Ident

private meta def mkModIds (pfx : String) : ModIds :=
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple (pfx ++ "_" ++ s))
  { cfg := mk "cfg", mcs := mk "mcs", wp := mk "Wp", outerIH := mk "OuterIH", inIH := mk "InIH",
    err7 := mk "err7", err7c := mk "err7c", ok := mk "ok", err6 := mk "err6", err6c := mk "err6c",
    err4 := mk "err4", err4c := mk "err4c", outPush := mk "outPush", outPushUc := mk "outPushUc",
    inFrom := mk "inFrom", inStore := mk "inStore", inPush := mk "inPush",
    outPoly1 := mk "outPoly1", outPoly2 := mk "outPoly2", inEpoch := mk "inEpoch",
    inAuth := mk "inAuth", inB1 := mk "inB1", inB2 := mk "inB2", inB3 := mk "inB3",
    innerLoop := mk "innerLoop", outTag1 := mk "outTag1", outerLoop := mk "outerLoop" }

private meta structure InfoInl where
  k : Nat
  isDir : Bool
  is144 : Bool
  hasPoly : Bool
  M : Lean.TSyntax `term
  U : Lean.TSyntax `term
  F : Lean.TSyntax `term
  Own : Lean.Ident
  UOwn : Lean.Ident
  UOpt : Lean.Ident
  sc : Lean.Ident
  usc : Lean.Ident
  hpre : Lean.Ident
  hupre : Lean.Ident
  UFlex : Lean.TSyntax `term
  UFlexId : Lean.Ident
  uToOwn : Lean.TSyntax `term
  mf : Lean.TSyntax `term
  umf : Lean.TSyntax `term
  ucPtr : Lean.TSyntax `term
  epPtr : Lean.TSyntax `term
  vecOk : Lean.TSyntax `term
  restOwn : Lean.TSyntax `term
  errBuf : Lean.TSyntax `term
  errOff8 : Lean.TSyntax `term
  preSlot : Lean.TSyntax `term
  preSlotU : Lean.TSyntax `term
  hab0Ty : Lean.TSyntax `term
  haPat : Lean.TSyntax `ipat
  szM : Lean.TSyntax `num
  frameSz : Lean.TSyntax `num
  allocaSz : Lean.TSyntax `num
  symDv : Lean.TSyntax `num
  symAuth : Lean.TSyntax `num
  authOff : Lean.TSyntax `num
  bErrRet : Lean.TSyntax `num
  bOutLoop : Lean.TSyntax `num
  bInLoop : Lean.TSyntax `num
  bOk : Lean.TSyntax `num
  bOutPush : Lean.TSyntax `num
  bOutPushUc : Lean.TSyntax `num
  bInFrom : Lean.TSyntax `num
  bInStore : Lean.TSyntax `num
  bInPush : Lean.TSyntax `num
  bInEpoch : Lean.TSyntax `num
  bAuthEntry : Lean.TSyntax `num
  bAuthCall : Lean.TSyntax `num
  bOutTag1 : Lean.TSyntax `num
  bInStart : Lean.TSyntax `num
  bOutLoopArgs : Lean.TSyntax `term
  bInLoopArgs : Lean.TSyntax `term
  bInEpochArgs : Lean.TSyntax `term
  bAuthEntryArgs : Lean.TSyntax `term
  bAuthCallArgs : Lean.TSyntax `term
  bOutTag1Args : Lean.TSyntax `term
  bInStartArgs : Lean.TSyntax `term
  normErr : Lean.TSyntax `tactic
  destructFlex : Lean.TSyntax `tactic
  closeNilOuter : Lean.TSyntax `tactic

private meta def mkInfoInl (v : VIds) (k : Nat) : Lean.MacroM InfoInl := do
  let isDir := k >= 7
  let is144 := k < 4 || isDir
  let hasPoly := k != 4
  let mkN (s : String) := Lean.Syntax.mkNumLit s
  let mkQual (s : String) : Lean.Name := (s.splitOn ".").foldl Lean.Name.str .anonymous
  let gId (s : String) := Lean.mkIdent (mkQual s)
  let qId (p s : String) := Lean.mkIdent (mkQual (p ++ "." ++ s))
  -- (mName, uName, sc, usc, hpre, hupre, szM, authOff, bInLoop, bOk, bOutPush, bOutPushUc,
  --  bInFrom, bInStore, bInPush, bInEpoch, bAuthEntry, bAuthCall, bOutTag1, bInStart)
  let row := match k with
    | 0 => ("HeaderSent", "EkSent", "chunkedHSStepCanon", "ucEkSentStepCanon",
        "protoPrefixStep_chunked_headerSent_mergeField", "protoPrefixStep_unchunked_ekSent_mergeField",
        "176", "24", "39", "60", "71", "70", "69", "68", "79", "52", "48", "50", "25", "27")
    | 1 => ("EkReceivedCt1Sampled", "Ct1SentEkReceived", "chunkedERCSStepCanon", "ucCt1SentEkRecvStepCanon",
        "protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField",
        "protoPrefixStep_unchunked_ct1SentEkReceived_mergeField",
        "184", "72", "30", "62", "72", "71", "70", "69", "84", "51", "43", "45", "21", "23")
    | 2 => ("KeysSampled", "HeaderSent", "chunkedKSStepCanon", "ucHeaderSentStepCanon",
        "protoPrefixStep_chunked_keysSampled_mergeField", "protoPrefixStep_unchunked_headerSent_mergeField",
        "160", "48", "34", "59", "69", "68", "67", "66", "80", "51", "42", "44", "21", "23")
    | 3 => ("HeaderReceived", "HeaderReceived", "chunkedHRStepCanon", "ucHeaderRecvStepCanon",
        "protoPrefixStep_chunked_headerReceived_mergeField", "protoPrefixStep_unchunked_headerReceived_mergeField",
        "120", "24", "34", "55", "65", "64", "63", "62", "73", "47", "43", "45", "21", "23")
    | 4 => ("KeysUnsampled", "KeysUnsampled", "chunkedKUStepCanon", "ucKeysUnsampledStepCanon",
        "protoPrefixStep_chunked_keysUnsampled_mergeField", "protoPrefixStep_unchunked_keysUnsampled_mergeField",
        "56", "0", "26", "45", "53", "53", "52", "51", "60", "37", "33", "35", "16", "18")
    | 5 => ("NoHeaderReceived", "NoHeaderReceived", "chunkedNHRStepCanon", "ucNoHeaderRecvStepCanon",
        "protoPrefixStep_chunked_noHeaderReceived_mergeField",
        "protoPrefixStep_unchunked_noHeaderReceived_mergeField",
        "96", "40", "33", "52", "62", "61", "60", "59", "69", "44", "40", "42", "21", "23")
    | 6 => ("Ct2Sampled", "Ct2Sent", "chunkedC2SStepCanon", "ucCt2SentStepCanon",
        "protoPrefixStep_chunked_ct2Sampled_mergeField", "protoPrefixStep_unchunked_ct2Sent_mergeField",
        "112", "56", "33", "52", "62", "61", "60", "59", "69", "44", "40", "42", "21", "23")
    | 7 => ("Ct1Received", "EkSentCt1Received", "chunkedCRStepCanon", "ucEkSentCt1RecvStepCanon",
        "protoPrefixStep_chunked_ct1Received_mergeField", "protoPrefixStep_unchunked_ekSentCt1Received_mergeField",
        "160", "0", "0", "25", "32", "0", "0", "0", "0", "0", "0", "0", "20", "22")
    | 8 => ("EkSentCt1Received", "EkSentCt1Received", "chunkedESCRStepCanon", "ucEkSentCt1RecvStepCanon",
        "protoPrefixStep_chunked_ekSentCt1Received_mergeField", "protoPrefixStep_unchunked_ekSentCt1Received_mergeField",
        "144", "0", "0", "25", "32", "0", "0", "0", "0", "0", "0", "0", "20", "22")
    | 9 => ("Ct1Acknowledged", "Ct1Sent", "chunkedCAStepCanon", "ucCt1SentStepCanon",
        "protoPrefixStep_chunked_ct1Acknowledged_mergeField", "protoPrefixStep_unchunked_ct1Sent_mergeField",
        "168", "0", "0", "25", "32", "0", "0", "0", "0", "0", "0", "0", "20", "22")
    | _ => ("Ct1Sampled", "Ct1Sent", "chunkedCSStepCanon", "ucCt1SentStepCanon",
        "protoPrefixStep_chunked_ct1Sampled_mergeField", "protoPrefixStep_unchunked_ct1Sent_mergeField",
        "224", "0", "0", "30", "38", "0", "0", "0", "0", "0", "0", "0", "25", "27")
  let (mNm, uNm, scS, uscS, hpS, hupS, szMS, auOS, bInL, bOkS, bOP, bOPU, bIF, bIS, bIP, bIE, bAE, bAC, bOT1, bISt) := row
  let M : Lean.TSyntax `term := qId "V1State.Chunked" mNm
  let U : Lean.TSyntax `term := qId "V1State.Unchunked" uNm
  let F ← match k with
    | 1 | 9 | 10 => `(term| Bool × Bool × Bool) | 2 | 7 | 8 => `(term| Bool × Bool)
    | 0 | 3 => `(term| Bool) | _ => `(term| Unit)
  let Own := gId ("Chunked" ++ mNm ++ "PBOwn")
  let UOwn := gId ("Unchunked" ++ uNm ++ "PBOwn")
  let UOpt := gId ("OptUnchunked" ++ uNm ++ "PBOwn")
  let UFlexId ← match k with
    | 0 => `(ident| UcEkSentFlexOwn) | 1 => `(ident| UcCt1SentEkRecvFlexOwn)
    | 2 => `(ident| UcHdrSentFlexOwn) | 3 => `(ident| UcHdrRecvFlexOwn)
    | 7 | 8 => `(ident| UcEkSentCt1RecvFlexOwn) | 9 | 10 => `(ident| UcCt1SentFlexOwn)
    | _ => pure UOwn
  let UFlex ← if is144 then pure (UFlexId : Lean.TSyntax `term)
              else `(term| fun (_ : Unit) b p u => $UOwn b p .full u)
  let uToOwn ← match k with
    | 0 => `(term| ucEkSentFlexOwn_to_own) | 1 => `(term| ucCt1SentEkRecvFlexOwn_to_own)
    | 2 => `(term| ucHdrSentFlexOwn_to_own) | 3 => `(term| ucHdrRecvFlexOwn_to_own)
    | _ => `(term| fun (_ : Unit) _ _ _ => Entails.rfl)
  let mf : Lean.TSyntax `term := qId ("V1State.Chunked." ++ mNm) "mergeField"
  let umf : Lean.TSyntax `term := qId ("V1State.Unchunked." ++ uNm) "mergeField"
  let sc := gId scS; let usc := gId uscS; let hpre := gId hpS; let hupre := gId hupS
  let mp := v.msgPtr; let bl := v.block; let ab := v.ab
  let ucPtr ← match k with | 5 => `(term| $mp + 0x28#64) | 6 => `(term| $mp + 0x38#64) | _ => `(term| $mp)
  let epPtr ← match k with
    | 0 | 3 => `(term| $mp + 0x48#64) | 1 => `(term| $mp + 0x78#64) | 2 => `(term| $mp + 0x60#64)
    | 4 => `(term| $mp + 0x30#64) | 5 => `(term| $mp + 0x58#64) | _ => `(term| $mp + 0x68#64)
  let vecOk ← match k with
    | 0 => `(term| fun (m : $M) (n cap : Nat) => Nat.max (optEncMax m.sendingEk) (optDecMax m.receivingCt1) + n ≤ cap)
    | 1 => `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingCt1 + n ≤ cap)
    | 2 => `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingHdr + n ≤ cap)
    | 3 => `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingEk + n ≤ cap)
    | 4 => `(term| fun (_ : $M) (_ _ : Nat) => True)
    | 5 => `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingHdr + n ≤ cap)
    | 6 => `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingCt2 + n ≤ cap)
    | 7 => `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingEk + n ≤ cap)
    | 8 => `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingCt2 + n ≤ cap)
    | 9 => `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingEk + n ≤ cap)
    | _ => `(term| fun (m : $M) (n cap : Nat) => Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk) + n ≤ cap)
  let curMId ← `(ident| curM)
  let restOwn ← match k with
    | 0 => `(term| OptPolyEncoderPBOwn $bl ($mp + 0x50#64) .full ($curMId).sendingEk ∗
        OptPolyDecoderPBOwn $bl ($mp + 0x88#64) .full ($curMId).receivingCt1)
    | 1 => `(term| OptPolyEncoderPBOwn $bl ($mp + 0x80#64) .full ($curMId).sendingCt1)
    | 2 => `(term| OptPolyEncoderPBOwn $bl ($mp + 0x68#64) .full ($curMId).sendingHdr)
    | 3 => `(term| OptPolyDecoderPBOwn $bl ($mp + 0x50#64) .full ($curMId).receivingEk)
    | 4 => `(term| AtomSep.emp)
    | 5 => `(term| OptPolyDecoderPBOwn $bl $mp .full ($curMId).receivingHdr)
    | 6 => `(term| OptPolyEncoderPBOwn $bl $mp .full ($curMId).sendingCt2)
    | 7 => `(term| OptPolyEncoderPBOwn $bl ($mp + 0x68#64) .full ($curMId).sendingEk)
    | 8 => `(term| OptPolyDecoderPBOwn $bl ($mp + 0x68#64) .full ($curMId).receivingCt2)
    | 9 => `(term| OptPolyDecoderPBOwn $bl ($mp + 0x80#64) .full ($curMId).receivingEk)
    | _ => `(term| OptPolyEncoderPBOwn $bl ($mp + 0x80#64) .full ($curMId).sendingCt1 ∗
        OptPolyDecoderPBOwn $bl ($mp + 0xb8#64) .full ($curMId).receivingEk)
  let errBuf ← if is144 then `(term| $ab 0 + 16#64) else `(term| $ab 0)
  let errOff8 ← if is144 then `(term| $ab 0 + 24#64) else `(term| $ab 0 + 8#64)
  let preSlot ← if is144 then `(term| (ptsTo ($ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit ($ab 0 + 16#64) 48))
                else `(term| ptsToUninit ($ab 0) 48)
  let preSlotU ← if is144 then `(term| (ptsToUninit ($ab 0) 16 ∗ ptsToUninit ($ab 0 + 16#64) 48))
                 else `(term| ptsToUninit ($ab 0) 48)
  let hab0Ty ← if is144 then `(term| ($ab 0).toNat + 64 ≤ 2 ^ 64) else `(term| ($ab 0).toNat + 48 ≤ 2 ^ 64)
  let haPat : Lean.TSyntax `ipat ← if is144 then `(ipat| [hc16 ha48]) else `(ipat| ha48)
  let szM := mkN szMS; let frameSz := mkN (if k < 4 then "144" else "128")
  let allocaSz := mkN (if is144 then "64" else "48")
  let symDv := mkN (if k < 4 then "4" else "3"); let symAuth := mkN (if k < 4 then "5" else "4")
  let authOff := mkN auOS; let bErrRet := mkN (if isDir then "6" else "7")
  let bOutLoop := mkN (if k == 4 then "10" else "9")
  let bInLoop := mkN bInL; let bOk := mkN bOkS; let bOutPush := mkN bOP; let bOutPushUc := mkN bOPU
  let bInFrom := mkN bIF; let bInStore := mkN bIS; let bInPush := mkN bIP; let bInEpoch := mkN bIE
  let bAuthEntry := mkN bAE; let bAuthCall := mkN bAC; let bOutTag1 := mkN bOT1; let bInStart := mkN bISt
  let sp := v.slicePtr; let bp := v.bufPtrPtr
  let r0 ← `(ident| rest0); let ln ← `(ident| len)
  let ir0 ← `(ident| innerRest0); let iln ← `(ident| innerLen)
  let kv ← `(ident| keyVal); let ki ← `(ident| keyIn)
  let limO ← `(term| .i64 (BitVec.ofNat 64 (($r0).length - ($ln).toNat)))
  let limI ← `(term| .i64 (BitVec.ofNat 64 (($ir0).length - ($iln).toNat)))
  let mkA (xs : Array (Lean.TSyntax `term)) : Lean.MacroM (Lean.TSyntax `term) := `(term| [$xs,*])
  let t18 : Array (Lean.TSyntax `term) ← if is144 then pure #[← `(term| .i64 1#64), ← `(term| .i64 8#64)]
    else if hasPoly then pure #[← `(term| .i64 1#64), ← `(term| .i64 vecNoneNicheWord), ← `(term| .i64 8#64)]
    else pure #[← `(term| .i64 1#64), ← `(term| .i64 vecNoneNicheWord)]
  let tOut : Array (Lean.TSyntax `term) ← if is144 then pure #[← `(term| .i64 1#64), ← `(term| .i64 8#64)]
    else if hasPoly then pure #[← `(term| .i64 vecNoneNicheWord), ← `(term| .i64 8#64), ← `(term| .i64 1#64)]
    else pure #[← `(term| .i64 vecNoneNicheWord), ← `(term| .i64 1#64)]
  let bOutLoopArgs ← mkA (#[← `(term| .i64 $sp), limO, ← `(term| .i64 $bp), ← `(term| .i64 $mp)] ++ tOut)
  let bInLoopArgs ← mkA (#[← `(term| .i64 $sp), limI, ← `(term| .i64 $bp), limO, ← `(term| .i64 $mp)] ++ t18)
  let bInEpochArgs ← mkA (#[← `(term| .i64 ($ki &&& 7#64)), ← `(term| .i64 $bp), ← `(term| .i64 $mp),
    ← `(term| .i64 $sp), limI, limO] ++ t18)
  let bAuthEntryArgs ← mkA (#[← `(term| .i64 $mp), ← `(term| .i64 $bp), ← `(term| .i64 ($ki &&& 7#64)),
    ← `(term| .i64 1#64), ← `(term| .i64 $sp), limI, limO] ++ t18.extract 1 t18.size)
  let bAuthCallArgs ← mkA (#[← `(term| .i64 $mp), ← `(term| .i64 $bp), ← `(term| .i64 ($ki &&& 7#64)),
    ← `(term| .i64 $sp), limI, limO] ++ t18)
  let tTag1 ← if is144 then pure #[← `(term| .i64 8#64)]
    else if hasPoly then pure #[← `(term| .i64 1#64), ← `(term| .i64 8#64)]
    else pure #[← `(term| .i64 1#64)]
  let tag1Mid ← if is144 then `(term| .i64 1#64) else `(term| .i64 vecNoneNicheWord)
  let bOutTag1Args ← mkA (#[← `(term| .i64 $mp), ← `(term| .i64 ($kv &&& 7#64)), tag1Mid,
    ← `(term| .i64 $bp), ← `(term| .i64 $sp), limO] ++ tTag1)
  let bInStartArgs ← mkA (#[← `(term| .i64 ($kv &&& 7#64)), ← `(term| .i64 $bp),
    ← `(term| .i64 $sp), limO, ← `(term| .i64 $mp)] ++ t18)
  let normErr ← if is144 then `(tactic| pm144b_norm_err_addrs) else `(tactic| skip)
  let destructFlex ← match k with
    | 0 => `(tactic| (unfold UcEkSentFlexOwn; iDestruct hu_o as ⟨%hb_uc, hdk, hauth_o, hep_o⟩))
    | 1 => `(tactic| (unfold UcCt1SentEkRecvFlexOwn; iDestruct hu_o as ⟨%hb_uc, hes, hek, hct1, hauth_o, hep_o⟩))
    | 2 => `(tactic| (unfold UcHdrSentFlexOwn; iDestruct hu_o as ⟨%hb_uc, hek, hdk, hauth_o, hep_o⟩))
    | 3 => `(tactic| (unfold UcHdrRecvFlexOwn; iDestruct hu_o as ⟨%hb_uc, hhdr, hauth_o, hep_o⟩))
    | _ => `(tactic| ((try dsimp only); unfold $UOwn; iDestruct hu_o as ⟨%hb_uc, hauth_o, hep_o⟩))
  let closeNilOuter ← if k == 0 then
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame
                 iSplitL []; { iApply (ptsTo_nil_intro _); iPureIntro }; iSplit; { exact hb_m }; iFrame))
    else if k == 4 then
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame; iApply (ptsTo_nil_intro _); try iPureIntro))
    else
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame
                 iSplitL []; { iApply (ptsTo_nil_intro _); try iPureIntro }; iPureIntro; exact hb_m))
  pure ⟨k, isDir, is144, hasPoly, M, U, F, Own, UOwn, UOpt, sc, usc, hpre, hupre,
    UFlex, UFlexId, uToOwn, mf, umf, ucPtr, epPtr, vecOk, restOwn, errBuf, errOff8,
    preSlot, preSlotU, hab0Ty, haPat, szM, frameSz, allocaSz, symDv, symAuth, authOff,
    bErrRet, bOutLoop, bInLoop, bOk, bOutPush, bOutPushUc, bInFrom, bInStore, bInPush,
    bInEpoch, bAuthEntry, bAuthCall, bOutTag1, bInStart,
    bOutLoopArgs, bInLoopArgs, bInEpochArgs, bAuthEntryArgs, bAuthCallArgs,
    bOutTag1Args, bInStartArgs, normErr, destructFlex, closeNilOuter⟩

private meta def InfoInl.pNeed (I : InfoInl) (v : VIds) (wt : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `term) :=
  `(term| msgPhysNeedU $(v.mode) $(I.mf) $(I.sc) ($(v.deps)).stepPhys ($(v.deps)).errPhys
    3 $wt () $(v.msg) $(v.bs) 99)

private meta def InfoInl.sNeed (I : InfoInl) (v : VIds) (wt : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `term) :=
  `(term| msgSlotsNeedU $(v.mode) $(I.mf) $(I.sc) ($(v.deps)).stepSlots ($(v.deps)).errSlots
    3 $wt () $(v.msg) $(v.bs) 99)

private meta def InfoInl.errTailOff (I : InfoInl) (v : VIds) (n : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `term) :=
  if I.is144 then `(term| $(v.ab) 0 + BitVec.ofNat 64 (24 + $n))
  else `(term| $(v.ab) 0 + BitVec.ofNat 64 (8 + $n))

private meta def InfoInl.errPre (I : InfoInl) (v : VIds) (c16 : Bool)
    (head tail rem : Lean.TSyntax `term) : Lean.MacroM (Lean.TSyntax `term) :=
  if I.is144 then
    if c16 then `(term| (ptsTo ($(v.ab) 0) .full (leBytes128 cst16Word) ∗ $head ∗ $tail ∗ $rem))
    else `(term| (ptsToUninit ($(v.ab) 0) 16 ∗ $head ∗ $tail ∗ $rem))
  else `(term| ($head ∗ $tail ∗ $rem))

private meta def InfoInl.pushPre (I : InfoInl) (v : VIds) (boxPtr : Lean.Ident) :
    Lean.MacroM (Lean.TSyntax `term) :=
  if I.is144 then
    `(term| (ptsTo ($(v.ab) 0) .full (leBytes128 cst16Word) ∗
      ptsTo ($(v.ab) 0 + 16#64) .full (leBytes64 $boxPtr) ∗ ptsToUninit ($(v.ab) 0 + 24#64) 40))
  else
    `(term| (ptsTo ($(v.ab) 0) .full (leBytes64 $boxPtr) ∗ ptsToUninit ($(v.ab) 0 + 8#64) 40))

private meta def mkBoundsTac (deps : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    have hmax_lt := ($deps).h_maxWireLen_lt
    have hep_b := ($deps).errPhys_bounds; have hes_b := ($deps).errSlots_bounds
    have hsp_b := ($deps).stepPhys_bounds; have hss_b := ($deps).stepSlots_bounds
    have hstk := ($deps).baseCalleeStack_bounds))

private meta def mkChkCall (v : VIds) (m : ModIds) (machCFG hints hNm : Lean.Ident)
    (sym : Lean.TSyntax `num) (nA nR : Nat) (stk hstk : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let na := Lean.Syntax.mkNumLit (toString nA); let nr := Lean.Syntax.mkNumLit (toString nR)
  `(tactic|
    have $hNm:ident : ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).checkCall (some $sym) $na $nr
        (CallSig.c $na $nr $stk .sysv) false 0 0 = true :=
      checkCall_ofFn_c $(v.pl) $machCFG $hints ($(m.mcs) $(v.deps)) $sym $na $nr $stk (hstk := $hstk))

private meta def mkBaseStkPf (m : ModIds) (hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `term) :=
  `(term| by dsimp only [$(m.mcs):term, $hints:term, SpqrProtoCodecDepsU.stackNeedU,
    SpqrProtoCodecDepsU.levelStackNeed]; pm_omega)

private meta def mkDvChk (v : VIds) (I : InfoInl) (m : ModIds) (machCFG hints : Lean.Ident) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let hNm ← `(ident| hchk_dv)
  mkChkCall v m machCFG hints hNm I.symDv 1 2 (← `(term| ($(v.deps)).varintStack))
    (← `(term| stackNeedU_varint_le $(v.deps) 2 5600 $(I.frameSz) (by decide) (by decide)))

private meta def mkPolBr (badFirst : Bool) (h : Lean.Ident)
    (bad good : Lean.TSyntax `tactic) : Lean.MacroM (Lean.TSyntax `tactic) :=
  if badFirst then `(tactic| (wp_branch $h:ident; { $bad:tactic }; $good:tactic))
  else `(tactic| (wp_branch $h:ident; { $good:tactic }; $bad:tactic))

private meta def mkDvCall (v : VIds) (I : InfoInl) (m : ModIds)
    (curBs pa sa okOrLin hp hs : Lean.TSyntax `term) (ret0 ret1 hpost : Lean.Ident) :
    Lean.MacroM (Lean.TSyntax `tactic) :=
  `(tactic| (
    have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok $(v.deps) $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.dq) $(v.bs)
        $curBs $pa $sa (by pm_omega) $okOrLin))
    rw [show ($(v.pl)).atomAddr decodeVarintAtom.id + 0#64 =
      ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr $(I.symDv) from rfl] at hspec_dv
    pm_call_dv hctx, hspec_dv,
      (subDecodeVarintV2Spec $(v.heap) $(v.block) $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr)
        $(v.dq) $(v.bs) $curBs $pa $sa ($(v.deps)).varintPhys ($(v.deps)).varintSlots ($(v.deps)).varintStack),
      [hcur hdata hh], ⟨rfl, $hp, $hs⟩ => $ret0:ident $ret1:ident $hpost:ident))

private meta def mkErrStoreBr (v : VIds) (I : InfoInl) (is16 : Bool)
    (curBs callApply : Lean.TSyntax `term) (preForget postTail : Lean.TSyntax `tactic) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let sp ← if is16 then
      `(tactic| iDestruct (Entails.of_eq (uninit_48_for_err16 $(I.errBuf))) with [ha48] as [ha8 [ha8b ha32]])
    else `(tactic| iDestruct (Entails.of_eq (uninit_48_for_err8 $(I.errBuf))) with [ha48] as [ha8 ha40])
  let normLen ← if is16 then `(tactic| rw [length_leBytes64])
    else `(tactic| dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero])
  `(tactic| (
    $preForget:tactic
    iMod (forget_subCursor_v2 $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.bs) $curBs) with [hcur] as [hbp' hsp']
    $sp:tactic
    $(I.normErr):tactic; wp_steps; wp_jump
    iApply ($callApply); $normLen:tactic; $(I.normErr):tactic; $postTail:tactic))

private meta def mkBv32 (s : String) : Lean.MacroM (Lean.TSyntax `term) := match s with
  | "1" => `(term| 1#32) | "2" => `(term| 2#32) | "3" => `(term| 3#32)
  | "4" => `(term| 4#32) | _ => `(term| 5#32)

private meta def mkMpOff (mp : Lean.Ident) (offHex : String) : Lean.MacroM (Lean.TSyntax `term) := match offHex with
  | "" => `(term| $mp) | "0x18" => `(term| $mp + 0x18#64) | "0x30" => `(term| $mp + 0x30#64)
  | "0x50" => `(term| $mp + 0x50#64) | "0x68" => `(term| $mp + 0x68#64)
  | "0x80" => `(term| $mp + 0x80#64) | "0x88" => `(term| $mp + 0x88#64)
  | _ => `(term| $mp + 0xb8#64)

private meta def mkHypId (s : String) : Lean.MacroM Lean.Ident := match s with
  | "hdk" => `(ident| hdk) | "hes" => `(ident| hes) | "hek" => `(ident| hek)
  | "hct1" => `(ident| hct1) | _ => `(ident| hhdr)

private meta def convMZ (bl mp : Lean.Ident) (items : List (String × String × String × String)) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let ts ← items.toArray.mapM fun (flagS, offS, fldS, hypS) => do
    let fId ← match flagS with
      | "curF" => `(term| curF) | "curF.1" => `(term| curF.1) | "curF.2" => `(term| curF.2)
      | "curF.2.1" => `(term| curF.2.1) | _ => `(term| curF.2.2)
    let ptrT ← mkMpOff mp offS
    let fldNm := Lean.mkIdent (Lean.Name.mkSimple fldS)
    let fldT ← `(term| curU.$fldNm)
    let hId ← mkHypId hypS
    let hW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $hId:ident)
    let hP : Lean.TSyntax `ipat ← `(ipat| $hId:ident)
    `(tactic| iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn $fId $bl $ptrT $fldT) with [$hW] as $hP)
  ts.foldlM (fun acc t => `(tactic| ($acc:tactic; $t:tactic))) (← `(tactic| skip))

private meta def mkAbbrevCmds (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints ir : Lean.Ident) : Lean.MacroM (Array (Lean.TSyntax `command)) := do
  let wpA ← v.appT m.wp
  let wtId ← `(ident| wt)
  let pnWt ← I.pNeed v wtId; let snWt ← I.sNeed v wtId
  let c0 ← `(
    private abbrev $(m.cfg) (pl0 : LinkPlacement) (mcs : Nat) : CallCfg :=
      CallCfg.ofFn pl0 $machCFG $hints mcs .sysv
  )
  let c1 ← `(
    private abbrev $(m.mcs) : Nat := ($(v.deps)).stackNeedU 2 5600 - ($hints).layout.frameSize
  )
  let c2 ← `(
    private abbrev $(m.wp) (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
      wpBlock $(v.onExit) ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))) $ir $(v.ab)
        (pmPost $(I.Own) $(I.mf) $(v.heap) $(v.block) wt 99 3
          $(v.msgPtr) $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.dq) $(v.msg) $(v.bs)
          $(v.physAvail) $(v.slotsAvail) $pnWt $snWt $(v.ab) $(I.allocaSz))
        bid args $(v.tailPost)
  )
  let c3 ← `(
    private abbrev $(m.outerIH) (rest0 : List (BitVec 8)) (len : BitVec 64)
        (cur : List (BitVec 8)) : Prop :=
      ∀ (nextM : $(I.M)) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
        nextCur.length < cur.length → nextCur.length ≤ rest0.length →
        $(I.vecOk) nextM nextCur.length ($(v.deps)).maxVecCap →
        mergeLoopBin $(I.mf) (rest0.length - (rest0.length - len.toNat)) $(v.msg) rest0
            (rest0.length - len.toNat) 98 =
          mergeLoopBin $(I.mf) (nextCur.length - (rest0.length - len.toNat)) nextM nextCur
            (rest0.length - len.toNat) 98 →
        LoopBudgetU $(v.mode) $(I.mf) $(I.sc) ($(v.deps)).stepPhys ($(v.deps)).errPhys
          ($(v.deps)).stepSlots ($(v.deps)).errSlots 3 $(v.physAvail) $(v.slotsAvail) ()
          $(v.msg) $(v.bs) 99 () nextM nextCur (rest0.length - len.toNat) 98 nextP nextS →
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $(v.block) $(v.msgPtr) .full nextM ∗
          ProstSubCursorOwn $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.bs) nextCur ∗
          ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) nextP nextS) ⊢
        $wpA .lengthDelimited $(I.bOutLoop) $(I.bOutLoopArgs)
  )
  let c4 ← `(
    private abbrev $(m.inIH) (rest0 : List (BitVec 8)) (len : BitVec 64)
        (curM : $(I.M)) (curPhys curSlots : Nat) (f0 : $(I.F)) (u0 : $(I.U))
        (innerLen : BitVec 64) (innerRest0 cur_in : List (BitVec 8)) : Prop :=
      ∀ (nextF : $(I.F)) (nextU : $(I.U)) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
        nextCur.length < cur_in.length → nextCur.length ≤ innerRest0.length →
        nextCur = ($(v.bs)).drop (($(v.bs)).length - nextCur.length) →
        mergeLoopBin $(I.umf) (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0
            innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $(I.umf) (nextCur.length - (innerRest0.length - innerLen.toNat)) nextU
            nextCur (innerRest0.length - innerLen.toNat) 97 →
        InnerBudgetU $(v.mode) $(I.umf) $(I.usc) ($(v.deps)).stepPhys ($(v.deps)).stepSlots
          curPhys curSlots f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97
          nextF nextU nextCur nextP nextS →
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) nextF $(v.block) $(I.ucPtr) nextU ∗ $(I.restOwn) ∗
          ProstSubCursorOwn $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.bs) nextCur ∗
          ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) nextP nextS) ⊢
        $wpA .lengthDelimited $(I.bInLoop) $(I.bInLoopArgs)
  )
  let incCmd ← `(
    include $(v.deps) $(v.msgPtr) $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) $(v.dq)
      $(v.msg) $(v.bs) $(v.physAvail) $(v.slotsAvail) $(v.ab) $(v.tailPost)
  )
  if I.isDir then pure #[c0, c1, incCmd, c2, c3] else pure #[c0, c1, incCmd, c2, c3, c4]

private meta def mkErrFromCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints thmNm : Lean.Ident) (isInner : Bool) : Lean.MacroM (Lean.TSyntax `command) := do
  let wpA ← v.app m.wp; let retA ← v.app (if isInner then m.outPushUc else m.err7)
  let tailBsId ← `(ident| tailBs); let kId ← `(ident| k)
  let wtT ← if isInner then `(term| .lengthDelimited) else `(term| wt)
  let pn ← I.pNeed v wtT; let sn ← I.sNeed v wtT
  let eTail ← I.errTailOff v (← `(term| ($tailBsId).length))
  let pre ← I.errPre v isInner
    (← `(term| ptsTo $(I.errBuf) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 $kId))))
    (← `(term| ptsTo $(I.errOff8) .full $tailBsId))
    (← `(term| ptsToUninit $eTail (40 - ($tailBsId).length)))
  let pat : Lean.TSyntax `ipat ← if !I.is144 then `(ipat| [h8 [htail hrem]])
    else if isInner then `(ipat| [hc16 [h8 [htail hrem]]]) else `(ipat| [ha16 [h8 [htail hrem]]])
  let habErr ← if I.is144 then
      `(tactic| (have hab16 : ($(v.ab) 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) (by pm_omega)
                 rw [show (24 + ($tailBsId).length : Nat) = 16 + (8 + ($tailBsId).length) by pm_omega]))
    else `(tactic| have hab16 : ($(v.ab) 0).toNat + 48 ≤ 2 ^ 64 := hab0)
  let bid := if isInner then I.bInFrom else Lean.Syntax.mkNumLit "6"
  let costP ← if isInner then `(term| 2 * ($(v.deps)).errPhys) else `(term| ($(v.deps)).errPhys)
  let costS ← if isInner then `(term| 2 * ($(v.deps)).errSlots) else `(term| ($(v.deps)).errSlots)
  let retCall ← if isInner then
      `(tactic| (iApply ($retA rfl .lengthDelimited mErr retF 0 (by decide)
                   (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm
                   (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)); iFrame))
    else
      `(tactic| (iApply ($retA rfl wt mErr retF 0 (by decide)
                   (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by pm_omega) (by pm_omega)); iFrame))
  let introWt ← if isInner then `(tactic| skip) else `(tactic| intro wt)
  let bodyTy ← `(term|
    ∀ (mErr : $(I.M)) (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
      (pa sa : Nat) (e : DecodeErr) (hab0 : $(I.hab0Ty))
      (hmm : mergeMessage $(I.mf) $wtT $(v.msg) $(v.bs) 99 = .error e)
      (hp_e : $costP ≤ pa) (hs_e : $costS ≤ sa)
      (hpa' : $(v.physAvail) - $pn ≤ pa - $costP) (hsa' : $(v.slotsAvail) - $sn ≤ sa - $costS),
      ($(v.ctx) ∗ $pre ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
        ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
        ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) pa sa) ⊢ $wpA $wtT $bid [])
  let sig ← if isInner then pure bodyTy else `(term| (wt : WireType) → $bodyTy)
  let chkEf ← mkChkCall v m machCFG hints (← `(ident| hchk)) (Lean.Syntax.mkNumLit "1") 1 1
    (← `(term| 32 + ($(v.deps)).allocStack)) (← mkBaseStkPf m hints)
  `(
    private theorem $thmNm (hlin : $(v.mode) = .linear) : $sig := by
      $introWt:tactic
      intro mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'
      subst hlin; have hstk := ($(v.deps)).baseCalleeStack_bounds
      have hep_b := ($(v.deps)).errPhys_bounds; have hes_b := ($(v.deps)).errSlots_bounds
      $habErr:tactic
      $chkEf:tactic
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok $(v.deps) rfl $(I.errBuf) init 0 pa sa)
      rw [show ($(v.pl)).symAddr Defs.extProstDecodeErrorFromSym =
        ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr 1 from rfl] at hspec
      iStart as [#hctx $pat hm hb hs hd hh]
      pm_do_errFrom hctx, hspec,
        (prostErrFromUninitV2Spec $(v.heap) $(v.block) $(I.errBuf) init 0 pa sa ($(v.deps)).allocStack),
        $(I.errBuf), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h8 htail hrem hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by pm_omega, by pm_omega⟩ =>
        retF ha48' herr hh'
      wp_jump; $retCall:tactic
  )

private meta def mkErrStoreCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (thmNm : Lean.Ident) (isInner : Bool) : Lean.MacroM (Lean.TSyntax `command) := do
  let wpA ← v.app m.wp; let nextA ← v.app (if isInner then m.inFrom else m.err6)
  let tailBsId ← `(ident| tailBs)
  let wtT ← if isInner then `(term| .lengthDelimited) else `(term| wt)
  let pn ← I.pNeed v wtT; let sn ← I.sNeed v wtT
  let eTail ← I.errTailOff v (← `(term| ($tailBsId).length))
  let pre ← I.errPre v isInner (← `(term| ptsToUninit $(I.errBuf) 8))
    (← `(term| ptsTo $(I.errOff8) .full $tailBsId))
    (← `(term| ptsToUninit $eTail (40 - ($tailBsId).length)))
  let pat : Lean.TSyntax `ipat ← if !I.is144 then `(ipat| [h8 [htail hrem]])
    else if isInner then `(ipat| [hc16 [h8 [htail hrem]]]) else `(ipat| [ha16 [h8 [htail hrem]]])
  let bid := if isInner then I.bInStore else Lean.Syntax.mkNumLit "4"
  let costP ← if isInner then `(term| 2 * ($(v.deps)).errPhys) else `(term| ($(v.deps)).errPhys)
  let costS ← if isInner then `(term| 2 * ($(v.deps)).errSlots) else `(term| ($(v.deps)).errSlots)
  let introWt ← if isInner then `(tactic| skip) else `(tactic| intro wt)
  let callNext ← if isInner then
      `(tactic| (iApply ($nextA hlin mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame))
    else `(tactic| (iApply ($nextA hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame))
  let bodyTy ← `(term|
    ∀ (mErr : $(I.M)) (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
      (pa sa : Nat) (e : DecodeErr) (hab0 : $(I.hab0Ty))
      (hmm : mergeMessage $(I.mf) $wtT $(v.msg) $(v.bs) 99 = .error e)
      (hp_e : $costP ≤ pa) (hs_e : $costS ≤ sa)
      (hpa' : $(v.physAvail) - $pn ≤ pa - $costP) (hsa' : $(v.slotsAvail) - $sn ≤ sa - $costS),
      ($(v.ctx) ∗ $pre ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
        ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
        ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) pa sa) ⊢
      $wpA $wtT $bid [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)])
  let sig ← if isInner then pure bodyTy else `(term| (wt : WireType) → $bodyTy)
  `(
    private theorem $thmNm (hlin : $(v.mode) = .linear) : $sig := by
      $introWt:tactic
      intro mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'
      iStart as [#hctx $pat hm hb hs hd hh]; wp_steps; wp_jump; $callNext:tactic
  )

private meta def mkErrPushCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints thmNm : Lean.Ident) (isInner : Bool) : Lean.MacroM (Lean.TSyntax `command) := do
  let wpA ← v.app m.wp; let err7A ← v.app m.err7; let err7cA ← v.app m.err7c
  let outPushUcA ← v.app m.outPushUc
  let bpId ← `(ident| boxPtr)
  let wtT ← if isInner then `(term| .lengthDelimited) else `(term| wt)
  let pn ← I.pNeed v wtT; let sn ← I.sNeed v wtT
  let pPre ← I.pushPre v bpId
  let patP : Lean.TSyntax `ipat ← if I.is144 then `(ipat| [hc16 [hbox ha40]]) else `(ipat| [hbox ha40])
  let rwPush ← if I.is144 then
      `(tactic| rw [show $(v.ab) 0 + 24#64 = ($(v.ab) 0 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl])
    else `(tactic| skip)
  let bid := if isInner then I.bInPush else I.bOutPush
  let hkTy ← if isInner then `(term| k + 2 ≤ 3) else `(term| k + 1 ≤ 3)
  let costP ← if isInner then `(term| 2 * prostErrStepPhys) else `(term| prostErrStepPhys)
  let costS ← if isInner then `(term| 2 * prostErrStepSlots) else `(term| prostErrStepSlots)
  let introWt ← if isInner then `(tactic| skip) else `(tactic| intro wt)
  let retTarget ← if isInner then pure outPushUcA else if I.is144 then pure err7cA else pure err7A
  let retCall ← if isInner then
      `(tactic| (iApply ($retTarget rfl .lengthDelimited mErr boxPtr (k + 1) (by pm_omega) pa' sa' e hmm
                   (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)); iFrame))
    else `(tactic| (iApply ($retTarget rfl wt mErr boxPtr (k + 1) hk pa' sa' e hmm (by pm_omega) (by pm_omega)); iFrame))
  let bodyTy ← `(term|
    ∀ (mErr : $(I.M)) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (k : Nat) (hk : $hkTy)
      (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage $(I.mf) $wtT $(v.msg) $(v.bs) 99 = .error e)
      (hp_s : $costP ≤ pa) (hs_s : $costS ≤ sa)
      (hpa' : $(v.physAvail) - $pn ≤ pa - $costP) (hsa' : $(v.slotsAvail) - $sn ≤ sa - $costS),
      ($(v.ctx) ∗ $pPre ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
        ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
        ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ ProstDecodeErrOwn $(v.block) boxPtr k ∗ $(v.heap) pa sa) ⊢
      $wpA $wtT $bid [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen])
  let sig ← if isInner then pure bodyTy else `(term| (wt : WireType) → $bodyTy)
  let chkEp ← mkChkCall v m machCFG hints (← `(ident| hchk)) (Lean.Syntax.mkNumLit "0") 5 0
    (← `(term| 176 + Nat.max ($(v.deps)).allocStack ($(v.deps)).reallocStack)) (← mkBaseStkPf m hints)
  `(
    private theorem $thmNm (hlin : $(v.mode) = .linear) : $sig := by
      $introWt:tactic
      intro mErr boxPtr msgStr msgLen fldStr fldLen k hk pa sa e hmm hp_s hs_s hpa' hsa'
      subst hlin; have hstk := ($(v.deps)).baseCalleeStack_bounds
      $chkEp:tactic
      let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
      have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok $(v.deps) rfl $(I.errBuf) boxPtr entry k pa sa)
      rw [show ($(v.pl)).symAddr Defs.extProstDecodeErrorPushSym =
        ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr 0 from rfl] at hspec
      iStart as [#hctx $patP hm hb hs hd herr hh]; $rwPush:tactic
      pm_do_errPush hctx, hspec,
        (prostErrPushWrapV2Spec $(v.heap) $(v.block) $(I.errBuf) boxPtr entry k pa sa
          ($(v.deps)).allocStack ($(v.deps)).reallocStack),
        $(I.errBuf), boxPtr, [hbox ha40 herr hh],
        ⟨rfl, rfl, rfl, rfl, rfl, by pm_omega, by pm_omega, by pm_omega⟩ => pa' sa' hpe ha48 herr' hh'
      wp_jump; $retCall:tactic
  )

private meta def mkOutExitCmds (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Array (Lean.TSyntax `command)) := do
  let wpA ← v.app m.wp; let err7A ← v.app m.err7; let err6A ← v.app m.err6; let err4A ← v.app m.err4
  let wtId ← `(ident| wt); let tailBsId ← `(ident| tailBs); let kId ← `(ident| k)
  let pnWt ← I.pNeed v wtId; let snWt ← I.sNeed v wtId
  let pnLd ← I.pNeed v (← `(term| .lengthDelimited)); let snLd ← I.sNeed v (← `(term| .lengthDelimited))
  let eTail ← I.errTailOff v (← `(term| ($tailBsId).length))
  let eTl ← `(term| ptsTo $(I.errOff8) .full $tailBsId)
  let eRm ← `(term| ptsToUninit $eTail (40 - ($tailBsId).length))
  let patU : Lean.TSyntax `ipat ← if I.is144 then `(ipat| [ha16 ha48]) else `(ipat| ha48)
  let rejoinErr7 ← if I.is144 then
      `(tactic| iDestruct (uninit_rejoin_at ($(v.ab) 0) 16 48 (by decide)) with [ha16 ha48] as ha64)
    else `(tactic| skip)
  let okMod ← if I.is144 then
      `(tactic| (iMod (ptsTo_16_to_uninit ($(v.ab) 0) cst16Word) with [hc16] as ha16
                 iDestruct (uninit_rejoin_at ($(v.ab) 0) 16 48 (by decide)) with [ha16 ha48] as ha64))
    else `(tactic| skip)
  let cErr7 ← `(
    private theorem $(m.err7) (hlin : $(v.mode) = .linear) (wt : WireType) (mErr : $(I.M))
        (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 3) (pa' sa' : Nat) (e : DecodeErr)
        (hmm : mergeMessage $(I.mf) wt $(v.msg) $(v.bs) 99 = .error e)
        (hpa' : $(v.physAvail) - $pnWt ≤ pa') (hsa' : $(v.slotsAvail) - $snWt ≤ sa') :
        ($(v.ctx) ∗ $(I.preSlotU) ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
          ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
          ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ ProstDecodeErrOwn $(v.block) boxPtr k ∗ $(v.heap) pa' sa') ⊢
        $wpA wt $(I.bErrRet) [.i64 boxPtr] := by
      subst hlin; iStart as [#hctx $patU hm hb hs hd herr hh]; $rejoinErr7:tactic
      iDestruct (prostDecodeErrOwn_mono $(v.block) boxPtr hk) with [herr] as herr3
      wp_steps; wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); iFrame
  )
  let cOk ← `(
    private theorem $(m.ok) (msg' : $(I.M)) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
        (hmm : mergeMessage $(I.mf) .lengthDelimited $(v.msg) $(v.bs) 99 = .ok (msg', cur))
        (hpa' : $(v.physAvail) - $pnLd ≤ curPhys) (hsa' : $(v.slotsAvail) - $snLd ≤ curSlots) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $(v.block) $(v.msgPtr) .full msg' ∗
          ProstBufCursorOwn $(v.bufPtrPtr) $(v.slicePtr)
            ($(v.dataPtr) + BitVec.ofNat 64 (($(v.bs)).length - cur.length)) cur ∗
          ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) curPhys curSlots) ⊢
        $wpA .lengthDelimited $(I.bOk) [] := by
      iStart as [#hctx $(I.haPat) hm hbuf hd hh]; $okMod:tactic
      wp_steps; wp_jump; wp_steps; wp_ret
      iApply (pm_ret_ok (pa := curPhys) (sa := curSlots) hmm hpa' hsa'); iFrame
  )
  let mkC16Err (nm : Lean.Ident) (pre : Lean.TSyntax `term) (bid : Lean.TSyntax `num)
      (args target : Lean.TSyntax `term) (pat : Lean.TSyntax `ipat) : Lean.MacroM (Lean.TSyntax `command) := `(
    private theorem $nm (hlin : $(v.mode) = .linear) (wt : WireType) (mErr : $(I.M))
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : $(I.hab0Ty))
        (hmm : mergeMessage $(I.mf) wt $(v.msg) $(v.bs) 99 = .error e)
        (hp_e : ($(v.deps)).errPhys ≤ pa) (hs_e : ($(v.deps)).errSlots ≤ sa)
        (hpa' : $(v.physAvail) - $pnWt ≤ pa - ($(v.deps)).errPhys)
        (hsa' : $(v.slotsAvail) - $snWt ≤ sa - ($(v.deps)).errSlots) :
        ($(v.ctx) ∗ $pre ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
          ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
          ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) pa sa) ⊢ $wpA wt $bid $args := by
      iStart as [#hctx $pat hm hb hs hd hh]
      iMod (ptsTo_16_to_uninit ($(v.ab) 0) cst16Word) with [hc16] as ha16
      iApply ($target hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame
  )
  let c7c ← `(
    private theorem $(m.err7c) (hlin : $(v.mode) = .linear) (wt : WireType) (mErr : $(I.M))
        (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 3) (pa' sa' : Nat) (e : DecodeErr)
        (hmm : mergeMessage $(I.mf) wt $(v.msg) $(v.bs) 99 = .error e)
        (hpa' : $(v.physAvail) - $pnWt ≤ pa') (hsa' : $(v.slotsAvail) - $snWt ≤ sa') :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
          ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
          ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ ProstDecodeErrOwn $(v.block) boxPtr k ∗ $(v.heap) pa' sa') ⊢
        $wpA wt $(I.bErrRet) [.i64 boxPtr] := by
      iStart as [#hctx $(I.haPat) hm hb hs hd herr hh]
      iMod (ptsTo_16_to_uninit ($(v.ab) 0) cst16Word) with [hc16] as ha16
      iApply ($err7A hlin wt mErr boxPtr k hk pa' sa' e hmm hpa' hsa'); iFrame
  )
  if I.isDir then do
    let chkEfDir ← mkChkCall v m machCFG hints (← `(ident| hchk)) (Lean.Syntax.mkNumLit "1") 1 1
      (← `(term| 32 + ($(v.deps)).allocStack)) (← mkBaseStkPf m hints)
    let cDirErr5 ← `(
      private theorem $(m.err4) (hlin : $(v.mode) = .linear) (wt : WireType) (mErr : $(I.M))
          (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
          (pa sa : Nat) (e : DecodeErr) (hab0 : ($(v.ab) 0).toNat + 64 ≤ 2 ^ 64)
          (hmm : mergeMessage $(I.mf) wt $(v.msg) $(v.bs) 99 = .error e)
          (hp_e : ($(v.deps)).errPhys ≤ pa) (hs_e : ($(v.deps)).errSlots ≤ sa)
          (hpa' : $(v.physAvail) - $pnWt ≤ pa - ($(v.deps)).errPhys)
          (hsa' : $(v.slotsAvail) - $snWt ≤ sa - ($(v.deps)).errSlots) :
          ($(v.ctx) ∗ ptsToUninit ($(v.ab) 0) 16 ∗ ptsToUninit ($(v.ab) 0 + 16#64) 8 ∗
            ptsTo ($(v.ab) 0 + 16#64 + 8#64) .full tailBs ∗
            ptsToUninit ($(v.ab) 0 + 16#64 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
            $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
            ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
            ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ $(v.heap) pa sa) ⊢
          $wpA wt 5 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
        subst hlin; have hstk := ($(v.deps)).baseCalleeStack_bounds
        have hep_b := ($(v.deps)).errPhys_bounds; have hes_b := ($(v.deps)).errSlots_bounds
        have hab16 : ($(v.ab) 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) hab0
        $chkEfDir:tactic
        let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
        have hkt := pm_errKind_tail_ok k hk tailBs ht
        have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok $(v.deps) rfl ($(v.ab) 0 + 16#64) init 0 pa sa)
        rw [show ($(v.pl)).symAddr Defs.extProstDecodeErrorFromSym =
          ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr 1 from rfl] at hspec
        iStart as [#hctx ha16 h8 htail hrem hm hb hs hd hh]
        pm_norm_err_addrs; wp_steps
        pm_do_errFrom hctx, hspec,
          (prostErrFromUninitV2Spec $(v.heap) $(v.block) ($(v.ab) 0 + 16#64) init 0 pa sa ($(v.deps)).allocStack),
          ($(v.ab) 0 + 16#64), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
          [h8 htail hrem hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by pm_omega, by pm_omega⟩ =>
          retF ha48' herr hh'
        wp_jump
        iApply ($err7A rfl wt mErr retF 0 (by decide) (pa - prostErrStepPhys)
          (sa - prostErrStepSlots) e hmm (by pm_omega) (by pm_omega)); iFrame
    )
    let dirPreC ← `(term| (ptsTo ($(v.ab) 0) .full (leBytes128 cst16Word) ∗ ptsToUninit ($(v.ab) 0 + 16#64) 8 ∗
      ptsTo ($(v.ab) 0 + 16#64 + 8#64) .full $tailBsId ∗
      ptsToUninit ($(v.ab) 0 + 16#64 + BitVec.ofNat 64 (8 + ($tailBsId).length)) (40 - ($tailBsId).length)))
    let cDirErr5c ← mkC16Err m.err4c dirPreC (Lean.Syntax.mkNumLit "5")
      (← `(term| [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)])) err4A (← `(ipat| [hc16 [h8 [htail hrem]]]))
    return #[cErr7, cOk, c7c, cDirErr5, cDirErr5c]
  let cErr6 ← mkErrFromCmd v I m machCFG hints m.err6 false
  let cErr4 ← mkErrStoreCmd v I m m.err4 false
  let cWrap144 : Array (Lean.TSyntax `command) ← if I.is144 then do
    let e6PreC ← I.errPre v true
      (← `(term| ptsTo $(I.errBuf) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 $kId)))) eTl eRm
    let e4PreC ← I.errPre v true (← `(term| ptsToUninit $(I.errBuf) 8)) eTl eRm
    let p144 ← `(ipat| [hc16 [h8 [htail hrem]]])
    pure #[c7c,
      ← mkC16Err m.err6c e6PreC (Lean.Syntax.mkNumLit "6") (← `(term| [])) err6A p144,
      ← mkC16Err m.err4c e4PreC (Lean.Syntax.mkNumLit "4")
        (← `(term| [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)])) err4A p144]
  else pure #[]
  pure (#[cErr7, cOk, cErr6, cErr4] ++ cWrap144)

private meta def mkPushExitCmds (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Array (Lean.TSyntax `command)) := do
  if I.isDir then return #[← mkErrPushCmd v I m machCFG hints m.outPush false]
  let wpA ← v.app m.wp; let err7A ← v.app m.err7; let outPushA ← v.app m.outPush
  let wtId ← `(ident| wt); let pnWt ← I.pNeed v wtId; let snWt ← I.sNeed v wtId
  let cOutPush : Array (Lean.TSyntax `command) ← if I.hasPoly then do
    let cp ← mkErrPushCmd v I m machCFG hints m.outPush false
    let cpUc ← `(
      private theorem $(m.outPushUc) (hlin : $(v.mode) = .linear) (wt : WireType) (mErr : $(I.M))
          (boxPtr : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3) (pa sa : Nat) (e : DecodeErr)
          (hmm : mergeMessage $(I.mf) wt $(v.msg) $(v.bs) 99 = .error e)
          (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
          (hpa' : $(v.physAvail) - $pnWt ≤ pa - prostErrStepPhys)
          (hsa' : $(v.slotsAvail) - $snWt ≤ sa - prostErrStepSlots) :
          ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
            ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
            ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ ProstDecodeErrOwn $(v.block) boxPtr k ∗ $(v.heap) pa sa) ⊢
          $wpA wt $(I.bOutPushUc) [.i64 boxPtr] := by
        iStart as [#hctx $(I.haPat) hm hb hs hd herr hh]
        iDestruct (Entails.of_eq (uninit_split_8 $(I.errBuf) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump
        iApply ($outPushA hlin wt mErr boxPtr _ _ _ _ k hk pa sa e hmm hp_s hs_s hpa' hsa')
        $(I.normErr):tactic; iFrame
    )
    pure #[cp, cpUc]
  else do
    let chkUcEp ← mkChkCall v m machCFG hints (← `(ident| hchk)) (Lean.Syntax.mkNumLit "0") 5 0
      (← `(term| 176 + Nat.max ($(v.deps)).allocStack ($(v.deps)).reallocStack)) (← mkBaseStkPf m hints)
    let cpUc ← `(
      private theorem $(m.outPushUc) (hlin : $(v.mode) = .linear) (wt : WireType) (mErr : $(I.M))
          (boxPtr : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3) (pa sa : Nat) (e : DecodeErr)
          (hmm : mergeMessage $(I.mf) wt $(v.msg) $(v.bs) 99 = .error e)
          (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
          (hpa' : $(v.physAvail) - $pnWt ≤ pa - prostErrStepPhys)
          (hsa' : $(v.slotsAvail) - $snWt ≤ sa - prostErrStepSlots) :
          ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $(v.block) $(v.msgPtr) .full mErr ∗
            ptsToU64 $(v.bufPtrPtr) .full $(v.slicePtr) ∗ ptsToUninit $(v.slicePtr) 16 ∗
            ptsTo $(v.dataPtr) $(v.dq) $(v.bs) ∗ ProstDecodeErrOwn $(v.block) boxPtr k ∗ $(v.heap) pa sa) ⊢
          $wpA wt $(I.bOutPushUc) [.i64 boxPtr] := by
        subst hlin; have hstk := ($(v.deps)).baseCalleeStack_bounds
        $chkUcEp:tactic
        iStart as [#hctx ha48 hm hb hs hd herr hh]
        iDestruct (Entails.of_eq (uninit_split_8 ($(v.ab) 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps
        let entry : ProstStackEntry :=
          ⟨($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr 5, BitVec.zeroExtend 64 0xd#32,
           ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr 6, BitVec.zeroExtend 64 0x2#32⟩
        have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok $(v.deps) rfl ($(v.ab) 0) boxPtr entry k pa sa)
        rw [show ($(v.pl)).symAddr Defs.extProstDecodeErrorPushSym =
          ($(m.cfg) $(v.pl) ($(m.mcs) $(v.deps))).symAddr 0 from rfl] at hspec
        pm_do_errPush hctx, hspec,
          (prostErrPushWrapV2Spec $(v.heap) $(v.block) ($(v.ab) 0) boxPtr entry k pa sa
            ($(v.deps)).allocStack ($(v.deps)).reallocStack),
          ($(v.ab) 0), boxPtr, [ha8 ha40 herr hh],
          ⟨rfl, rfl, rfl, rfl, rfl, by pm_omega, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
        wp_jump; iApply ($err7A rfl wt mErr boxPtr (k + 1) hk pa' sa' e hmm (by pm_omega) (by pm_omega)); iFrame
    )
    pure #[cpUc]
  pure (cOutPush ++ #[← mkErrFromCmd v I m machCFG hints m.inFrom true,
    ← mkErrStoreCmd v I m m.inStore true, ← mkErrPushCmd v I m machCFG hints m.inPush true])

private meta def mkPolyCmd (v : VIds) (I : InfoInl) (m : ModIds) (s : Nat)
    (outPolyName machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  -- s=0..6: HS(PE/PD), ERCS(PE), KS(PE), HR(PD), NHR(PD), C2S(PE)
  -- s=7..11: CR(PE@0x68), ESCR(PD@0x68 tag3), CA(PD@0x80), CS(PE@0x80, PD@0xb8 tag3)
  let isSinglePoly := s >= 2 && s <= 6
  let isEnc := s == 0 || s == 2 || s == 3 || s == 6 || s == 7 || s == 10
  let isOff0 := s == 5 || s == 6
  let wpA ← v.appT m.wp; let oihA ← v.appT m.outerIH; let outPushA ← v.app m.outPush
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let (tagS, offS, offHex, symS, bEnS, bCaS, fldS) := match s with
    | 0  => ("2", "80",  "0x50", "7", "21", "23", "sendingEk")
    | 1  => ("3", "136", "0x88", "6", "17", "19", "receivingCt1")
    | 2  => ("2", "128", "0x80", "6", "16", "18", "sendingCt1")
    | 3  => ("2", "104", "0x68", "6", "16", "18", "sendingHdr")
    | 4  => ("2", "80",  "0x50", "6", "16", "18", "receivingEk")
    | 5  => ("2", "0",   "",     "5", "16", "18", "receivingHdr")
    | 6  => ("2", "0",   "",     "5", "16", "18", "sendingCt2")
    | 7  => ("2", "104", "0x68", "4", "16", "18", "sendingEk")
    | 8  => ("3", "104", "0x68", "4", "16", "18", "receivingCt2")
    | 9  => ("2", "128", "0x80", "4", "16", "18", "receivingEk")
    | 10 => ("2", "128", "0x80", "5", "21", "23", "sendingCt1")
    | _  => ("3", "184", "0xb8", "4", "17", "19", "receivingEk")
  let mkN := Lean.Syntax.mkNumLit
  let tagLit ← mkBv32 tagS
  let subOffNat := mkN offS; let subSymLit := mkN symS; let bEntry := mkN bEnS; let bCall := mkN bCaS
  let subPtr ← mkMpOff mp offHex
  let fldId := Lean.mkIdent (Lean.Name.mkSimple fldS)
  let getFld ← `(term| fun (m : $(I.M)) => m.$fldId)
  let setFld ← `(term| fun (m : $(I.M)) w => { m with $fldId:ident := w })
  let subTy ← if isEnc then `(term| PolynomialEncoder) else `(term| PolynomialDecoder)
  let subMf ← if isEnc then `(term| PolynomialEncoder.mergeField) else `(term| PolynomialDecoder.mergeField)
  let subSc ← if isEnc then `(ident| polyEncStepCanon) else `(ident| polyDecStepCanon)
  let subFlex ← if isEnc then `(ident| PolyEncFlexOwn) else `(ident| PolyDecFlexOwn)
  let subPb ← if isEnc then `(ident| PolynomialEncoderPBOwn) else `(ident| PolynomialDecoderPBOwn)
  let subOpt ← if isEnc then `(ident| OptPolyEncoderPBOwn) else `(ident| OptPolyDecoderPBOwn)
  let subAtom ← if isEnc then `(ident| mergePolyEncoderAtom) else `(ident| mergePolyDecoderAtom)
  let subOffs ← if isEnc then `(ident| polyEncoderCallOffs) else `(ident| polyDecoderCallOffs)
  let subMerge ← if isEnc then `(ident| merge_polynomial_encoder_unified_atom_ok)
                 else `(ident| merge_polynomial_decoder_unified_atom_ok)
  let subNone ← if isEnc then `(ident| optPolyEnc_none_to_uninit_off)
                else `(ident| optPolyDec_none_to_uninit_off)
  let subDef ← if isEnc then `(ident| polyEncFlexOwn_of_v2_stps_off)
               else `(ident| polyDecFlexOwn_of_v2_stps_off)
  let subOpen ← if isEnc then `(ident| polyEncPBOwn_open_cap) else `(ident| polyDecPBOwn_open_cap)
  let padDrop := mkN (if isEnc then "44" else "25")
  let otherOwn ← match s with
    | 0  => `(term| OptUnchunkedEkSentPBOwn $bl $mp .full curM.uc ∗ OptPolyDecoderPBOwn $bl ($mp + 0x88#64) .full curM.receivingCt1)
    | 1  => `(term| OptUnchunkedEkSentPBOwn $bl $mp .full curM.uc ∗ OptPolyEncoderPBOwn $bl ($mp + 0x50#64) .full curM.sendingEk)
    | 10 => `(term| OptUnchunkedCt1SentPBOwn $bl $mp .full curM.uc ∗ OptPolyDecoderPBOwn $bl ($mp + 0xb8#64) .full curM.receivingEk)
    | 11 => `(term| OptUnchunkedCt1SentPBOwn $bl $mp .full curM.uc ∗ OptPolyEncoderPBOwn $bl ($mp + 0x80#64) .full curM.sendingCt1)
    | _  => `(term| $(I.UOpt) $bl $(I.ucPtr) .full curM.uc)
  let openMsg ← match s with
    | 0 | 10 => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, huc_r, hsub_o, hoth_r⟩))
    | 1 | 11 => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, huc_r, hoth_r, hsub_o⟩))
    | 5 | 6  => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, hsub_o, huc_r⟩))
    | _      => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, huc_r, hsub_o⟩))
  let packOwn ← if isOff0 then
      `(tactic| (iFrame; unfold $(I.Own) $subOpt; (try dsimp only); iSplit; { exact hb_m }; iFrame))
    else `(tactic| (unfold $(I.Own) $subOpt; (try dsimp only); iFrame))
  let limO ← `(term| .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)))
  let (entryArgs, callArgs) ← if isOff0 then pure (
      ← `(term| [.i64 $mp, .i64 (keyVal &&& 7#64), .i64 $bp, .i64 8#64, .i64 $sp, $limO, .i64 vecNoneNicheWord, .i64 1#64]),
      ← `(term| [.i64 (keyVal &&& 7#64), .i64 $mp, .i64 $bp, .i64 $sp, $limO, .i64 vecNoneNicheWord, .i64 8#64, .i64 1#64]))
    else if isSinglePoly then pure (
      ← `(term| [.i64 $mp, .i64 (keyVal &&& 7#64), .i64 $bp, .i64 8#64, .i64 $sp, $limO, .i64 1#64]),
      ← `(term| [.i64 $mp, .i64 (keyVal &&& 7#64), .i64 $bp, .i64 $sp, $limO, .i64 1#64, .i64 8#64]))
    else pure (
      ← `(term| [.i64 $mp, .i64 $bp, .i64 (keyVal &&& 7#64), .i64 8#64, .i64 $sp, $limO, .i64 1#64]),
      ← `(term| [.i64 $mp, .i64 $bp, .i64 (keyVal &&& 7#64), .i64 $sp, $limO, .i64 1#64, .i64 8#64]))
  let wtArgProof ← if isSinglePoly then `(term| pm_wt_tr32_tr8 _ hwt_tr8) else `(term| hwt_tr8.symm)
  let okCont ← `(tactic| (
    iApply (hih_next (($setFld) curM (some s')) rest' pa' sa' (by pm_omega) (by pm_omega) hvec' hloop' hb')
    $packOwn:tactic))
  let okBranchTac ← if isSinglePoly then
      `(tactic| (wp_steps; wp_branch hzr; { $okCont:tactic }; exfalso; simp [hpe.1] at hzr))
    else `(tactic| (wp_steps; wp_jump; $okCont:tactic))
  let u0c := Lean.mkIdent `u0_clean; let u10c := Lean.mkIdent `u10_clean; let u20c := Lean.mkIdent `u20_clean
  let simpZero ← if isOff0 then `(tactic| simp only [VDec.V2.bv_add_ofNat_zero, Nat.zero_add] at hn)
    else `(tactic| try rw [bv64_add_nat_add] at hn)
  let noneAs : Lean.TSyntax `ipat ← if isEnc then `(ipat| [$u0c:ident [$u10c:ident [$u20c:ident [u30 hpad]]]])
    else `(ipat| [$u0c:ident [$u10c:ident [u20 hpad]]])
  let applySubDef ← if isOff0 then
      `(tactic| (have hdf := $subDef ($mode == .canon) $bl $mp 0 (tail.drop $padDrop) (by simpa using ht_p.1) (by simp [ht_p.2])
                 simp only [VDec.V2.bv_add_ofNat_zero, Nat.zero_add] at hdf; iApply (hdf); iFrame))
    else `(tactic| (iApply ($subDef ($mode == .canon) $bl $mp $subOffNat (tail.drop $padDrop) ht_p.1 (by simp [ht_p.2])); iFrame))
  let optMax ← if isEnc then `(ident| optEncMax) else `(ident| optDecMax)
  let normMax ← `(tactic| (
    (try dsimp only [$optMax:term] at hvec_cur ⊢)
    (try simp only [Nat.max_def, max_def] at hvec_cur ⊢)
    (try split_ifs at hvec_cur ⊢)
    all_goals pm_omega))
  let mkLenLeTerm ← `(term| by
    cases hof : ($getFld) curM with
    | none =>
      have : subInit = default := by rw [hsub_init, hof]; rfl
      subst this; change 0 + rest.length ≤ ($deps).maxVecCap; (try dsimp only at hvec_cur); pm_omega
    | some v0 =>
      have : subInit = v0 := by rw [hsub_init, hof]; rfl
      subst this; (try dsimp only at hof hvec_cur); rw [hof] at hvec_cur; $normMax:tactic)
  let subCallTerm ← if isEnc then
      `(term| $subMerge $deps $subPtr $bp $sp ($dp + BitVec.ofNat 64 (($bs).length - rest.length))
        $dq subInit rest curPhys curSlots wt_f (by pm_omega) ($mkLenLeTerm) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
    else
      `(term| $subMerge $deps $subPtr $bp $sp ($dp + BitVec.ofNat 64 (($bs).length - rest.length))
        $dq subInit rest curPhys curSlots wt_f (by pm_omega) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
  let vecStepTac ← if isEnc then `(tactic| have ⟨h1, h2⟩ := polyEnc_mergeMessage_pts_polys_le hsub)
                   else `(tactic| have h1 := polyDec_mergeMessage_pts_le hsub)
  let defZeroTac ← if isEnc then
      `(tactic| (have : (default : PolynomialEncoder).pts.length = 0 := rfl; have : (default : PolynomialEncoder).polys.length = 0 := rfl))
    else `(tactic| have : (default : PolynomialDecoder).pts.length = 0 := rfl)
  let vecOkTac ← `(tactic| (
    $vecStepTac:tactic
    cases hof : ($getFld) curM with
    | none =>
      have h0d : subInit = default := by rw [hsub_init, hof]; rfl
      subst h0d; $defZeroTac:tactic; (try dsimp only at hof hvec_cur ⊢); rw [hof] at hvec_cur; $normMax:tactic
    | some v0 =>
      have hve : subInit = v0 := by rw [hsub_init, hof]; rfl
      subst hve; (try dsimp only at hof hvec_cur ⊢); rw [hof] at hvec_cur; $normMax:tactic))
  let bndTac ← mkBoundsTac deps
  let chkSub ← mkChkCall v m machCFG hints (← `(ident| hchk_sub)) subSymLit 3 1
    (← `(term| ($deps).stackNeedU 0 5424))
    (← `(term| stackNeedU_sub_le $deps 0 2 5424 5600 $(I.frameSz) (by decide) (by decide) (by decide)))
  `(
    private theorem $outPolyName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hbs_max : ($bs).length ≤ ($deps).maxWireLen)
        (hgrow_min : $mode = .linear → 1081344 ≤ ($deps).growVecPhys ∧ 36 ≤ ($deps).growVecSlots)
        (hcode_sub : $(v.ctx) ⊢ CodeAtomLoaded $subAtom $(v.pl))
        (hven_sub : AtomNoVeneers $(v.pl) ($subAtom).id $subOffs)
        (hdv0 : decodeVarint $bs = .ok (len, rest0))
        (hr0_le : rest0.length ≤ ($bs).length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $(I.M)) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (keyVal : BitVec 64) (wt_f : WireType)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $(I.vecOk) curM cur.length ($deps).maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk_p : decodeKey cur = .ok (($tagLit, wt_f), rest))
        (hloop_eq : mergeLoopBin $(I.mf) (rest0.length - (rest0.length - len.toNat)) $(v.msg) rest0
            (rest0.length - len.toNat) 98 =
          mergeLoopBin $(I.mf) (cur.length - (rest0.length - len.toNat)) curM cur
            (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU $mode $(I.mf) $(I.sc) ($deps).stepPhys ($deps).errPhys
          ($deps).stepSlots ($deps).errSlots 3 $(v.physAvail) $(v.slotsAvail) ()
          $(v.msg) $bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih_next : $oihA rest0 len cur) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $bl $mp .full curM ∗
          ProstSubCursorOwn $bp $sp $dp $bs rest ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
        $wpA .lengthDelimited $bEntry $entryArgs := by
      $bndTac:tactic
      $chkSub:tactic
      iStart as [#hctx $(I.haPat) hmsg hcur hdata hh]
      $openMsg:tactic
      have hcall_poly : ∀ (subInit : $subTy),
          subInit = (($getFld) curM).getD default → ($mode = .canon → ($getFld) curM = none) →
          ($(v.ctx) ∗ $(I.preSlot) ∗ $subFlex ($mode == .canon) $bl $subPtr subInit ∗ $otherOwn ∗
            ProstSubCursorOwn $bp $sp $dp $bs rest ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
          $wpA .lengthDelimited $bCall $callArgs := by
        intro subInit hsub_init hsub_can0
        have herr_imp : ∀ e, mergeMessage $subMf wt_f subInit rest 98 = .error e →
            $(I.mf) curM $tagLit wt_f rest 98 = .error e := by
          intro e he; subst hsub_init; simp [$(I.mf):term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_imp : ∀ s' rest', mergeMessage $subMf wt_f subInit rest 98 = .ok (s', rest') →
            $(I.mf) curM $tagLit wt_f rest 98 = .ok (($setFld) curM (some s'), rest') := by
          intro s' rest' hok; subst hsub_init
          simp [$(I.mf):term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
          (subSc := $subSc) (subF0 := ()) (nextF := ()) (by decide : 1 ≤ 3) hgt hlt_dv hdk_p
          herr_imp (fun s' rest' hok => ⟨($setFld) curM (some s'), hok_imp s' rest' hok⟩)
          (fun hcan f' p s hsc => by
            have hnone := hsub_can0 hcan
            have hinit_eq : subInit = default := by rw [hsub_init, hnone]; rfl
            subst hcan; subst hinit_eq; (try dsimp only at hnone)
            rcases hmc : mergeMsgCanon $subMf $subSc wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
            · simp [$(I.sc):term, hnone, hmc] at hsc
            · simp [$(I.sc):term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩
              cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩) hb
        have hspec_s := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge (sub_message_merge_u_ok ($subCallTerm)))
        rw [show ($(v.pl)).atomAddr ($subAtom).id + 0#64 =
          ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr $subSymLit from rfl] at hspec_s
        iStart as [#hctx $(I.haPat) hsub_fl hoth hcur hdata hh]
        pm_call_submsg hctx, hspec_s,
          (subMessageMergeV2Spec (fun b p _ u => $subFlex ($mode == .canon) b p u) $subPb $subMf
            $(v.heap) $bl wt_f 98 1 $subPtr $bp $sp $dp $dq subInit $bs rest curPhys curSlots
            (msgPhysNeedU $mode $subMf $subSc ($deps).stepPhys ($deps).errPhys 1 wt_f () subInit rest 98)
            (msgSlotsNeedU $mode $subMf $subSc ($deps).stepSlots ($deps).errSlots 1 wt_f () subInit rest 98)
            (($deps).stackNeedU 0 5424)),
          [hsub_fl hcur hdata hh], ⟨$wtArgProof, rfl, rfl, by decide, by pm_omega, hsub_p, hsub_s⟩ => retS hpostS
        rcases hsub : mergeMessage $subMf wt_f subInit rest 98 with esub | ⟨s', rest'⟩
        · dsimp only; iDestruct hpostS as ⟨%mErrS, %pa', %sa', %hpe, hsub', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := retS) (k := 1)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $(I.hpre) hdv0 hlen_le hgt hdk_p (herr_imp esub hsub) hloop_eq hb
          subst hlin; obtain ⟨hbp, hbs⟩ := hb
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
          have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk_p hsub (herr_imp esub hsub) hpe.1 hbp
          have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk_p hsub (herr_imp esub hsub) hpe.2 hbs
          wp_steps; wp_branch hnz
          · iDestruct (Entails.of_eq (uninit_split_8 $(I.errBuf) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump
            iApply ($outPushA rfl .lengthDelimited (($setFld) curM (some mErrS)) retS _ _ _ _ 1 (by decide) pa' sa' e hmm
              (by pm_omega) (by pm_omega) (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; pm_omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; pm_omega))
            $(I.normErr):tactic; $packOwn:tactic
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostS as ⟨%pa', %sa', %hpe, hsub', hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          have hvec' : $(I.vecOk) (($setFld) curM (some s')) rest'.length ($deps).maxVecCap := by skip; $vecOkTac
          have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $(I.hpre) hgt hlt_dv hdk_p hsub (hok_imp s' rest' hsub) hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · $okBranchTac:tactic
      rcases hopt : ($getFld) curM with _ | v0
      · (try dsimp only at hopt); rw [hopt]; dsimp only [$subOpt:term]
        iDestruct hsub_o as ⟨%tail, %ht_p, hniche, htail⟩
        iDestruct (ptsToU64_to_raw $subPtr vecNoneNicheWord) with [hniche] as hniche
        wp_steps; wp_branch hne
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
        · have hn := $subNone $mp $subOffNat tail ht_p.2; $simpZero:tactic
          iMod (hn) with [hniche htail] as $noneAs
          wp_steps; wp_jump
          iApply (hcall_poly default (by (try dsimp only); rw [hopt]; rfl) (fun _ => by (try dsimp only); exact hopt))
          iFrame; (try dsimp only); $applySubDef:tactic
      · (try dsimp only at hopt)
        have hlin := loopU_step_not_canon hgt hdk_p (by simp [$(I.sc):term, hopt]) hb
        subst hlin; rw [hopt]; dsimp only [$subOpt:term]
        iDestruct ($subOpen $bl $subPtr v0) with [hsub_o] as ⟨%cap, %R, %hcap_r, hcap_r, hR⟩
        wp_steps; wp_branch hne
        · iDestruct (hcap_r.2) with [hcap_r hR] as hsub_fl
          iApply (hcall_poly v0 (by (try dsimp only); rw [hopt]; rfl) (fun h => nomatch h)); iFrame
        · exfalso; rw [add_flags_niche_eq cap hcap_r.1] at hne; cases hne
  )

private meta def mkInEpochCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let isErcs := I.k == 1
  let wpA ← v.appT m.wp; let inPushA ← v.app m.inPush
  let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let hab16Tac ← if I.is144 then
      `(tactic| have hab16 : ($(v.ab) 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) (by pm_omega))
    else `(tactic| have hab16 : ($(v.ab) 0).toNat + 48 ≤ 2 ^ 64 := hab0)
  let join2Tac ← if I.is144 then
      `(tactic| (have hjoin2 := pm_join2_b8 ($(v.ab) 0 + 16#64) ((keyIn &&& 7#64).truncate 8) 0#8
                 rw [ProtoMergeV2Defs.bv64_add16_8, ProtoMergeV2Defs.bv64_add16_9] at hjoin2
                 iDestruct (hjoin2) with [ha1a ha1b] as htail2))
    else `(tactic| iDestruct (pm_join2_b8 ($(v.ab) 0) ((keyIn &&& 7#64).truncate 8) 0#8) with [ha1a ha1b] as htail2)
  let packUcErr ← `(tactic| (
    iDestruct ($(I.uToOwn) curF $bl $(I.ucPtr) curU) with [hu_o] as hu_pb
    $(I.normErr):tactic; unfold $(I.Own) $(I.UOpt); (try dsimp only); iFrame))
  let pushErrBody ← `(tactic| (
    iDestruct (Entails.of_eq (uninit_split_8 $(I.errBuf) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
    wp_steps; wp_jump
    iApply ($inPushA rfl { curM with uc := some curU } ret1_ep _ _ _ _ 0 (by decide)
      pa' sa' e hmm hstep_ep.1 hstep_ep.2.1 hstep_ep.2.2.1 hstep_ep.2.2.2)
    $packUcErr:tactic))
  let dvErrBranch ← if isErcs || !I.is144 then do
      let br ← mkPolBr false (← `(ident| hnz_ep))
        (← `(tactic| (exfalso; exact hne0 (by simpa using hnz_ep)))) pushErrBody
      `(tactic| (wp_steps; $br:tactic))
    else do
      let br ← mkPolBr true (← `(ident| hzr_ep))
        (← `(tactic| (exfalso; exact hne0 (by simpa using hzr_ep))))
        (← `(tactic| (wp_steps; wp_jump; $pushErrBody:tactic)))
      `(tactic| (wp_steps; $br:tactic))
  let assocOrRfl ← if I.hasPoly then `(tactic| (rw [BitVec.add_assoc]; rfl)) else `(tactic| rfl)
  let epPrep ← if I.is144 then `(tactic| skip)
    else `(tactic| (have hep_addr : $(I.ucPtr) + 0x30#64 = $(I.epPtr) := by $assocOrRfl:tactic
                    iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full curU.epoch) hep_addr)) with [hep_o] as hep_o))
  let epRestore ← if I.is144 then
      `(tactic| (
        iApply (ihIn curF { curU with epoch := epVal } rest_ep pa_in sa_in (by pm_omega) (by pm_omega) hr_ep_sub_bs hloop_in' hb_in')
        iFrame; unfold $(I.UFlexId); (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    else
      `(tactic| (
        iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full epVal) hep_addr.symm)) with [hepoch_new] as hepoch_new
        iApply (ihIn curF { curU with epoch := epVal } rest_ep pa_in sa_in (by pm_omega) (by pm_omega) hr_ep_sub_bs hloop_in' hb_in')
        iFrame; (try dsimp only); unfold $(I.UOwn); iSplit; { exact hb_uc }; iFrame))
  let okGood ← `(tactic| (iDestruct (raw_to_ptsToU64 $(I.epPtr) epVal) with [hepoch_r] as hepoch_new; $epRestore:tactic))
  let okTailTac ← if isErcs then do
      let br ← mkPolBr false (← `(ident| hzr_ep)) (← `(tactic| (exfalso; simp at hzr_ep))) okGood
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
    else do
      let br ← mkPolBr true (← `(ident| hnz_ep)) (← `(tactic| (exfalso; simp at hnz_ep))) okGood
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
  let bndTac ← mkBoundsTac deps; let dvChk ← mkDvChk v I m machCFG hints
  let chkEf ← mkChkCall v m machCFG hints (← `(ident| hchk_ef)) (Lean.Syntax.mkNumLit "1") 1 1
    (← `(term| 32 + ($deps).allocStack)) (← mkBaseStkPf m hints)
  let dvCallEp ← mkDvCall v I m (← `(term| rest_in)) (← `(term| pa_in)) (← `(term| sa_in))
    (← `(term| dv_ok_or_lin_of_canon hdv_ep_ok_or_lin)) (← `(term| hp_dv_ep)) (← `(term| hs_dv_ep))
    (← `(ident| ret0_ep)) (← `(ident| ret1_ep)) (← `(ident| hpostDvEp))
  `(
    private theorem $(m.inEpoch) (hab0 : $(I.hab0Ty))
        (hwt_in_lt : (keyIn &&& 7#64).toNat < 6)
        (hdk_in1 : decodeKey cur_in = .ok ((1#32, wt_in), rest_in)) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) curF $bl $(I.ucPtr) curU ∗ $(I.restOwn) ∗
          ProstSubCursorOwn $bp $sp $dp $bs rest_in ∗ ptsTo $dp $dq $bs ∗ $(v.heap) pa_in sa_in) ⊢
        $wpA .lengthDelimited $(I.bInEpoch) $(I.bInEpochArgs) := by
      have _ := hb_m; $bndTac:tactic; $dvChk:tactic
      iStart as [#hctx $(I.haPat) hu_o hpoly_o hcur hdata hh]
      wp_steps; wp_branch hwt_ep
      · have hwt_ne0 := pm_wt_ne0_of_nz64 (keyIn &&& 7#64) hwt_in_tr8 hwt_in_lt (by simpa using hwt_ep)
        have herr_ep : $(I.umf) curU 1#32 wt_in rest_in 97 = .error (.unexpectedWireType .varint wt_in) := by
          simp [$(I.umf):term, mergeUint64_ne rest_in hwt_ne0, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
          hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2; $hab16Tac:tactic
        $chkEf:tactic
        have hstep_ep := inner_err3_budget_from_cur hbp_err hbs_err hp_le hs_le (by pm_omega)
        iMod (forget_subCursor_v2 $bp $sp $dp $bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err10 $(I.errBuf))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
        $(I.normErr):tactic; wp_steps; $join2Tac:tactic
        let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [((keyIn &&& 7#64).truncate 8), 0#8]
        have hkt := pm_errKind_tail_ok 6 (by decide) [((keyIn &&& 7#64).truncate 8), 0#8] (by simp)
        have hspec_ef := fnSpecAt_errFromUninit (err_from_uninit_u_ok $deps rfl $(I.errBuf) init 0 pa_in sa_in)
        rw [show ($(v.pl)).symAddr Defs.extProstDecodeErrorFromSym =
          ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr 1 from rfl] at hspec_ef
        pm_do_errFrom hctx, hspec_ef,
          (prostErrFromUninitV2Spec $(v.heap) $bl $(I.errBuf) init 0 pa_in sa_in ($deps).allocStack),
          $(I.errBuf), (0x8000000000000000#64 + BitVec.ofNat 64 6), [((keyIn &&& 7#64).truncate 8), 0#8], (by simp),
          [ha8 htail2 ha38 hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by pm_omega, by pm_omega⟩ => retF ha48' herr hh'
        wp_steps; wp_jump
        iDestruct (Entails.of_eq (uninit_split_8 $(I.errBuf) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
        $(I.normErr):tactic; wp_steps; wp_jump
        iApply ($inPushA rfl { curM with uc := some curU } retF _ _ _ _ 0 (by decide)
          (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) e hmm (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
        $packUcErr:tactic
      have hwt_eq0 := pm_wt_eq0_of_zr64 (keyIn &&& 7#64) hwt_in_tr8 (by simpa using hwt_ep)
      subst hwt_eq0
      have hdv_ep_ok_or_lin : $mode = .canon → (decodeVarint rest_in).isOk = true := by
        intro hcm; subst hcm
        rcases hdv_c : decodeVarint rest_in with e_c | ⟨_, _⟩
        · exfalso
          have herr_ep : $(I.umf) curU 1#32 .varint rest_in 97 = .error e_c := by
            simp [$(I.umf):term, mergeUint64_err hdv_c, Bind.bind, Except.bind]
          have ⟨hlin, _⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
            hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
          cases hlin
        · rfl
      have ⟨hp_dv_ep, hs_dv_ep⟩ := innerBudgetU_varint_le $deps $(I.hupre) hgt hdk1 hdv_in hlen_in
        hcur_in_le hgt_in hout_split hb hb_in
      $dvCallEp:tactic
      rcases hdv_ep : decodeVarint rest_in with edv_ep | ⟨epVal, rest_ep⟩
      · dsimp only; iDestruct hpostDvEp as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := ret1_ep) (k := 0)) with [herr] as [%hne0 herr]
        have herr_ep : $(I.umf) curU 1#32 .varint rest_in 97 = .error edv_ep := by
          simp [$(I.umf):term, mergeUint64_err hdv_ep, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
          hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        have hstep_ep := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.2.1 hpe.2.2
          (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
        wp_steps; wp_branch hbz_ep
        · exfalso; simp [hpe.1] at hbz_ep
        · $dvErrBranch:tactic
      dsimp only; iDestruct hpostDvEp as ⟨%hpok_ep, hcur, hdata, hh⟩
      have ⟨hlt_ep, hr_ep_sub⟩ := decodeVarint_suffix hdv_ep
      have hr_ep_sub_bs : rest_ep = ($bs).drop (($bs).length - rest_ep.length) :=
        drop_drop_sub_len hr_ep_sub hr_in_sub_bs
      have hok_ep : $(I.umf) curU 1#32 .varint rest_in 97 = .ok ({ curU with epoch := epVal }, rest_ep) := by
        simp [$(I.umf):term, mergeUint64_ok hdv_ep, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $(I.hupre) hcur_in_le hgt_in hdk_in1 hok_ep
        (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun _ => by simp [$(I.usc):term, hdv_ep]) (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
      simp only [Nat.sub_zero] at hb_in'
      wp_steps; wp_branch hbz_ep
      swap; · exfalso; simp [hpok_ep.1] at hbz_ep
      rw [hpok_ep.2]; $(I.destructFlex):tactic; $epPrep:tactic
      iDestruct (ptsToU64_to_raw $(I.epPtr) curU.epoch) with [hep_o] as hepoch_r
      $okTailTac:tactic
  )

private meta def mkInAuthCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let isErcs := I.k == 1
  let wpA ← v.appT m.wp; let inPushA ← v.app m.inPush
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let authPtr ← match I.k with
    | 0 | 3 => `(term| $mp + 0x18#64) | 1 => `(term| $mp + 0x48#64) | 2 => `(term| $mp + 0x30#64)
    | 4 => `(term| $mp) | 5 => `(term| $mp + 0x28#64) | _ => `(term| $mp + 0x38#64)
  let otherFieldsTy ← match I.k with
    | 0 => `(term| MaybeZeroCapByteVecOwn curF $bl $mp curU.dk ∗ ptsToU64 ($mp + 0x48#64) .full curU.epoch)
    | 1 => `(term| MaybeZeroCapByteVecOwn curF.1 $bl $mp curU.es ∗ MaybeZeroCapByteVecOwn curF.2.1 $bl ($mp + 0x18#64) curU.ek ∗
        MaybeZeroCapByteVecOwn curF.2.2 $bl ($mp + 0x30#64) curU.ct1 ∗ ptsToU64 ($mp + 0x78#64) .full curU.epoch)
    | 2 => `(term| MaybeZeroCapByteVecOwn curF.1 $bl $mp curU.ek ∗ MaybeZeroCapByteVecOwn curF.2 $bl ($mp + 0x18#64) curU.dk ∗
        ptsToU64 ($mp + 0x60#64) .full curU.epoch)
    | 3 => `(term| MaybeZeroCapByteVecOwn curF $bl $mp curU.hdr ∗ ptsToU64 ($mp + 0x48#64) .full curU.epoch)
    | _ => `(term| ptsToU64 ($(I.ucPtr) + 0x30#64) .full curU.epoch)
  let (othPat, mzList) ← match I.k with
    | 0 => pure (← `(ipat| [hdk hep_o]), [("curF", "", "dk", "hdk")])
    | 1 => pure (← `(ipat| [hes [hek [hct1 hep_o]]]),
        [("curF.1", "", "es", "hes"), ("curF.2.1", "0x18", "ek", "hek"), ("curF.2.2", "0x30", "ct1", "hct1")])
    | 2 => pure (← `(ipat| [hek [hdk hep_o]]),
        [("curF.1", "", "ek", "hek"), ("curF.2", "0x18", "dk", "hdk")])
    | 3 => pure (← `(ipat| [hhdr hep_o]), [("curF", "", "hdr", "hhdr")])
    | _ => pure (← `(ipat| hep_o), [])
  let mzTac ← convMZ bl mp mzList
  let packErr ← if I.is144 then
      `(tactic| (iDestruct hoth_u as $othPat; $mzTac:tactic
                 unfold $(I.Own) $(I.UOpt) $(I.UOwn) OptProtoAuthenticatorOwn; (try dsimp only); iFrame))
    else
      `(tactic| (unfold $(I.Own) $(I.UOpt) $(I.UOwn) OptProtoAuthenticatorOwn; (try dsimp only); (try rw [bv64_add_nat_add]); iFrame))
  let packOk ← if I.is144 then
      `(tactic| (iDestruct hoth_u as $othPat; unfold $(I.UFlexId) OptProtoAuthenticatorOwn; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    else
      `(tactic| ((try dsimp only); unfold $(I.UOwn) OptProtoAuthenticatorOwn; (try dsimp only); iSplit; { exact hb_uc }; (try rw [bv64_add_nat_add]); iFrame))
  let okGood ← `(tactic| (
    iApply (ihIn curF { curU with auth := some a' } rest_a pa' sa' (by pm_omega) (by pm_omega) hr_a_sub_bs hloop_in' hb_in')
    iFrame; $packOk:tactic))
  let okJumpTac ← if isErcs then do
      let br ← mkPolBr false (← `(ident| hzr_a2)) (← `(tactic| (exfalso; simp at hzr_a2))) okGood
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
    else do
      let br ← mkPolBr true (← `(ident| hnz_a)) (← `(tactic| (exfalso; simp at hnz_a))) okGood
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
  let canonUnpack ← if I.is144 then
      `(tactic| (rcases hsc_e with ⟨hf', hp0, hs0⟩; subst hf' hp0 hs0; exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩))
    else
      `(tactic| (rcases hsc_e with ⟨hp0, hs0⟩; cases f'; cases curF; subst hp0 hs0; exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩))
  let u0c := Lean.mkIdent `u0_clean; let u10c := Lean.mkIdent `u10_clean; let u20c := Lean.mkIdent `u20_clean
  let authNoneInit ← if I.k == 4 then
      `(tactic| (have hn := optAuth_none_to_uninit_off $mp 0 tailA htA.2
                 simp only [VDec.V2.bv_add_ofNat_zero, Nat.zero_add] at hn
                 iMod (hn) with [hnicheA htailA] as [$u0c:ident [$u10c:ident $u20c:ident]]
                 wp_steps; wp_jump
                 iApply (hcall_auth default (by rw [hopt_a]; rfl) (fun _ => hopt_a)); iFrame
                 have hdf := authFlexOwn_of_v2_stps_off ($mode == .canon) $bl $mp 0 (by simpa using htA.1)
                 simp only [VDec.V2.bv_add_ofNat_zero, Nat.zero_add] at hdf; iApply (hdf); iFrame))
    else
      `(tactic| (have hn := optAuth_none_to_uninit_off $mp $(I.authOff) tailA htA.2
                 (try rw [bv64_add_nat_add] at hn)
                 iMod (hn) with [hnicheA htailA] as [$u0c:ident [$u10c:ident $u20c:ident]]
                 wp_steps; wp_jump
                 iApply (hcall_auth default (by rw [hopt_a]; rfl) (fun _ => hopt_a))
                 (try rw [bv64_add_nat_add]); iFrame
                 iApply (authFlexOwn_of_v2_stps_off ($mode == .canon) $bl $mp $(I.authOff) htA.1); iFrame))
  let bndTac ← mkBoundsTac deps
  let chkAu ← mkChkCall v m machCFG hints (← `(ident| hchk_au)) I.symAuth 3 1
    (← `(term| ($deps).stackNeedU 0 5360))
    (← `(term| stackNeedU_sub_le $deps 0 2 5360 5600 $(I.frameSz) (by decide) (by decide) (by decide)))
  `(
    private theorem $(m.inAuth)
        (hcode_auth : $(v.ctx) ⊢ CodeAtomLoaded mergeAuthenticatorAtom $(v.pl))
        (h_ro_cst8_48 : $(v.ctx) ⊢ RODataAtomLoaded cst8_off48Atom $(v.pl))
        (hven_auth : AtomNoVeneers $(v.pl) mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdk_in2 : decodeKey cur_in = .ok ((2#32, wt_in), rest_in)) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) curF $bl $(I.ucPtr) curU ∗ $(I.restOwn) ∗
          ProstSubCursorOwn $bp $sp $dp $bs rest_in ∗ ptsTo $dp $dq $bs ∗ $(v.heap) pa_in sa_in) ⊢
        $wpA .lengthDelimited $(I.bAuthEntry) $(I.bAuthEntryArgs) := by
      have _ := hb_m; $bndTac:tactic
      $chkAu:tactic
      iStart as [#hctx $(I.haPat) hu_o hpoly_o hcur hdata hh]
      $(I.destructFlex):tactic
      have hcall_auth : ∀ (aInit : ProtoAuthenticator),
          aInit = curU.auth.getD default → ($mode = .canon → curU.auth = none) →
          ($(v.ctx) ∗ $(I.preSlot) ∗ AuthFlexOwn ($mode == .canon, $mode == .canon) $bl $authPtr aInit ∗
            $otherFieldsTy ∗ $(I.restOwn) ∗
            ProstSubCursorOwn $bp $sp $dp $bs rest_in ∗ ptsTo $dp $dq $bs ∗ $(v.heap) pa_in sa_in) ⊢
          $wpA .lengthDelimited $(I.bAuthCall) $(I.bAuthCallArgs) := by
        intro aInit ha_init ha_can
        have herr_a : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .error e →
            $(I.umf) curU 2#32 wt_in rest_in 97 = .error e := by
          intro e he; subst ha_init; simp [$(I.umf):term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_a : ∀ a' r',
            mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .ok (a', r') →
            $(I.umf) curU 2#32 wt_in rest_in 97 = .ok ({ curU with auth := some a' }, r') := by
          intro a' r' hok; subst ha_init; simp [$(I.umf):term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_a_eq⟩ := innerBudgetU_sub_msg_budget
          (subSc := authStepCanon) (subF0 := ($mode == .canon, $mode == .canon)) (nextF := curF)
          $(I.hupre) (by decide : 1 ≤ 3) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hdk_in2
          herr_out hout_split herr_a (fun a' r' hok => ⟨{ curU with auth := some a' }, hok_a a' r' hok⟩)
          (fun hcm f' p s hsc_e => by
            have hnone := ha_can hcm; have hinit : aInit = default := by rw [ha_init, hnone]; rfl
            subst hcm; subst hinit
            rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in
                (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
            · simp [$(I.usc):term, hnone, hmc] at hsc_e
            · simp [$(I.usc):term, hnone, hmc] at hsc_e; $canonUnpack:tactic)
          hloop_in hb hb_in
        have hspec_a := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
          (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok $deps $authPtr $bp $sp
            ($dp + BitVec.ofNat 64 (($bs).length - rest_in.length)) $dq
            ($mode == .canon, $mode == .canon) aInit rest_in pa_in sa_in wt_in (by pm_omega)
            hsub_can hcode_auth h_ro_cst8_48 hven_auth)))
        rw [show ($(v.pl)).atomAddr mergeAuthenticatorAtom.id + 0#64 =
          ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr $(I.symAuth) from rfl] at hspec_a
        iStart as [#hctx $(I.haPat) ha_fl hoth_u hpoly_o hcur hdata hh]
        pm_call_submsg hctx, hspec_a,
          (subMessageMergeV2Spec (fun b p _ u => AuthFlexOwn ($mode == .canon, $mode == .canon) b p u)
            ProtoAuthenticatorOwn ProtoAuthenticator.mergeField $(v.heap) $bl wt_in 97 1
            $authPtr $bp $sp $dp $dq aInit $bs rest_in pa_in sa_in
            (msgPhysNeedU $mode ProtoAuthenticator.mergeField authStepCanon ($deps).stepPhys ($deps).errPhys 1 wt_in ($mode == .canon, $mode == .canon) aInit rest_in 97)
            (msgSlotsNeedU $mode ProtoAuthenticator.mergeField authStepCanon ($deps).stepSlots ($deps).errSlots 1 wt_in ($mode == .canon, $mode == .canon) aInit rest_in 97)
            (($deps).stackNeedU 0 5360)),
          [ha_fl hcur hdata hh], ⟨hwt_in_tr8.symm, rfl, rfl, by decide, by pm_omega, hsub_p, hsub_s⟩ => retA hpostA
        rcases hsub : mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 with esub | ⟨a', rest_a⟩
        · dsimp only; iDestruct hpostA as ⟨%mErrA, %pa', %sa', %hpe, ha', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := retA) (k := 1)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
            hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_field_err_gen hgt_in hdk_in2 (herr_a esub hsub)) hloop_in hloop_eq hb hb_in
          subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpe
          rw [hsub] at hpe; dsimp only at hpe
          have hstep_a := inner_auth_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2 (by pm_omega) (by pm_omega) (by pm_omega)
          wp_steps; wp_branch hzr_a
          · exfalso; exact hne0 (by simpa using hzr_a)
          · wp_steps; wp_jump
            iDestruct (Entails.of_eq (uninit_split_8 $(I.errBuf) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            $(I.normErr):tactic; wp_steps; wp_jump
            iApply ($inPushA rfl { curM with uc := some { curU with auth := some mErrA } } retA
              _ _ _ _ 1 (by decide) pa' sa' e hmm hstep_a.1 hstep_a.2.1 hstep_a.2.2.1 hstep_a.2.2.2)
            $(I.normErr):tactic; iFrame; $packErr:tactic
        dsimp only; iDestruct hpostA as ⟨%pa', %sa', %hpe, ha', hcur', hd', hh'⟩
        have ⟨hlt_a, hr_a_sub⟩ := mergeMessage_suffix hsub
        have hr_a_sub_bs : rest_a = ($bs).drop (($bs).length - rest_a.length) :=
          drop_drop_sub_len hr_a_sub hr_in_sub_bs
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $(I.hupre) hcur_in_le hgt_in hdk_in2
          (hok_a a' rest_a hsub) (nextF := curF)
          (fun hlin => by
            subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed]
            rw [hsub]; dsimp only; exact ⟨Nat.mul_le_mul_left _ (by pm_omega), Nat.mul_le_mul_left _ (by pm_omega)⟩)
          hcan_a_eq hpe.2.1 hpe.2.2 hloop_in hb_in
        wp_steps; wp_branch hzr_a
        swap; · exfalso; simp [hpe.1] at hzr_a
        $okJumpTac:tactic
      rcases hopt_a : curU.auth with _ | a0
      · dsimp only [OptProtoAuthenticatorOwn]; iDestruct hauth_o as ⟨%tailA, %htA, hnicheA, htailA⟩
        iDestruct (ptsToU64_to_raw $authPtr vecNoneNicheWord) with [hnicheA] as hnicheA
        wp_steps; wp_branch hne_a
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_a
        · $authNoneInit:tactic
      · have hlin := innerBudgetU_step_not_canon hgt_in hdk_in2 (by simp [$(I.usc):term, hopt_a]) hb_in
        subst hlin; dsimp only [OptProtoAuthenticatorOwn]
        iDestruct (protoAuth_open_cap $bl $authPtr a0) with [hauth_o] as ⟨%capA, %RA, %hcapA, hcapA_r, hRA⟩
        wp_steps; wp_branch hne_a
        · iDestruct (hcapA.2) with [hcapA_r hRA] as ha_fl
          iApply (hcall_auth a0 (by rw [hopt_a]; rfl) (fun h => nomatch h)); (try rw [bv64_add_nat_add]); iFrame
        · exfalso; rw [add_flags_niche_eq capA hcapA.1] at hne_a; cases hne_a
  )

private meta def mkInBytesCmd (v : VIds) (I : InfoInl) (m : ModIds) (s : Nat)
    (inBytesName machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let wpA ← v.appT m.wp; let inPushA ← v.app m.inPush
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let (tagS, offHex, fldS, bEnS, hypS, otherMzs) := match s with
    | 0 => ("3", "",     "dk",  "36", "hdk",  [])
    | 1 => ("3", "",     "es",  "47", "hes",  [("curF.2.1", "0x18", "ek", "hek"), ("curF.2.2", "0x30", "ct1", "hct1")])
    | 2 => ("4", "0x18", "ek",  "49", "hek",  [("curF.1", "", "es", "hes"), ("curF.2.2", "0x30", "ct1", "hct1")])
    | 3 => ("5", "0x30", "ct1", "39", "hct1", [("curF.1", "", "es", "hes"), ("curF.2.1", "0x18", "ek", "hek")])
    | 4 => ("3", "",     "ek",  "31", "hek",  [("curF.2", "0x18", "dk", "hdk")])
    | 5 => ("4", "0x18", "dk",  "48", "hdk",  [("curF.1", "", "ek", "hek")])
    | _ => ("3", "",     "hdr", "31", "hhdr", [])
  let mkN := Lean.Syntax.mkNumLit
  let tagLit ← mkBv32 tagS; let bEntry := mkN bEnS
  let fldPtr ← mkMpOff mp offHex
  let fldId := Lean.mkIdent (Lean.Name.mkSimple fldS)
  let getVec ← `(term| curU.$fldId); let setVec ← `(term| fun w => { curU with $fldId:ident := w })
  let bmHyp ← mkHypId hypS
  let (curFlag, nextFlag) ← match s with
    | 0 | 6 => pure (← `(term| curF), ← `(term| false))
    | 1 => pure (← `(term| curF.1), ← `(term| (false, curF.2.1, curF.2.2)))
    | 2 => pure (← `(term| curF.2.1), ← `(term| (curF.1, false, curF.2.2)))
    | 3 => pure (← `(term| curF.2.2), ← `(term| (curF.1, curF.2.1, false)))
    | 4 => pure (← `(term| curF.1), ← `(term| (false, curF.2)))
    | _ => pure (← `(term| curF.2), ← `(term| (curF.1, false)))
  let convOtherErr ← convMZ bl mp otherMzs
  let errSteps ← if s == 0 || s == 3 || s == 6 then `(tactic| (wp_steps; wp_jump))
                 else `(tactic| (wp_steps; wp_jump; wp_steps; wp_jump))
  let errBody ← `(tactic| (
    iDestruct (Entails.of_eq (uninit_split_8 ($(v.ab) 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
    pm144b_norm_err_addrs; $errSteps:tactic; $convOtherErr:tactic
    iApply ($inPushA rfl { curM with uc := some curU } retBm _ _ _ _ 0 (by decide) pa' sa' e hmm
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    pm144b_norm_err_addrs; unfold $(I.Own) $(I.UOpt) $(I.UOwn); (try dsimp only); iFrame))
  let errJumpTac ← if s == 0 || s == 4 || s == 6 then do
      let br ← mkPolBr false (← `(ident| hnz_b)) (← `(tactic| (exfalso; exact hne0 (by simpa using hnz_b)))) errBody
      `(tactic| (wp_steps; $br:tactic))
    else do
      let br ← mkPolBr true (← `(ident| hzr_b)) (← `(tactic| (exfalso; exact hne0 (by simpa using hzr_b))))
        (← `(tactic| (wp_steps; wp_jump; $errBody:tactic)))
      `(tactic| (wp_steps; $br:tactic))
  let okCont ← `(tactic| (
    iApply (ihIn $nextFlag (($setVec) newBs) rest_b pa' sa' (by pm_omega) (by pm_omega) hr_b_sub_bs hloop_in' hb_in')
    iFrame; unfold $(I.UFlexId); simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
    (try dsimp only); iSplit; { exact hb_uc }; iFrame))
  let jBr ← if s == 0 || s == 4 || s == 5 || s == 6 then
      mkPolBr true (← `(ident| hnz_j)) (← `(tactic| (exfalso; simp at hnz_j))) okCont
    else mkPolBr false (← `(ident| hzr_j)) (← `(tactic| (exfalso; simp at hzr_j))) okCont
  let okJumpTac ← if s == 0 || s == 4 || s == 6 then do
      let br ← mkPolBr true (← `(ident| hnz_b)) (← `(tactic| (exfalso; simp [hpe.1] at hnz_b)))
        (← `(tactic| (wp_steps; wp_jump; wp_steps; $jBr:tactic)))
      `(tactic| (wp_steps; $br:tactic))
    else do
      let br ← mkPolBr false (← `(ident| hzr_b)) (← `(tactic| (exfalso; simp [hpe.1] at hzr_b)))
        (← `(tactic| (wp_steps; wp_jump; wp_steps; $jBr:tactic)))
      `(tactic| (wp_steps; $br:tactic))
  let bndTac ← mkBoundsTac deps
  let chkBm ← mkChkCall v m machCFG hints (← `(ident| hchk_bm)) (Lean.Syntax.mkNumLit "3") 3 1
    (← `(term| ($deps).bytesStack)) (← `(term| stackNeedU_bytes_le $deps 2 5600 144 (by decide) (by decide)))
  `(
    private theorem $inBytesName
        (hdk_b : decodeKey cur_in = .ok (($tagLit, wt_in), rest_in)) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) curF $bl $mp curU ∗ $(I.restOwn) ∗
          ProstSubCursorOwn $bp $sp $dp $bs rest_in ∗ ptsTo $dp $dq $bs ∗ $(v.heap) pa_in sa_in) ⊢
        $wpA .lengthDelimited $bEntry [.i64 $mp, .i64 $bp, .i64 (keyIn &&& 7#64), .i64 $sp,
          .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
          .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
      $bndTac:tactic
      $chkBm:tactic
      iStart as [#hctx $(I.haPat) hu_o hpoly_o hcur hdata hh]
      $(I.destructFlex):tactic
      have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget $deps $(I.hupre)
        $curFlag (nextF := $nextFlag) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hdk_b hout_split
        (by simp [$(I.usc):term]) hb hb_in
      have hspec_bm := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
        (sub_bytes_merge_u_ok $deps $curFlag wt_in $fldPtr $bp $sp $dp $dq $getVec $bs rest_in
          pa_in sa_in (by pm_omega) hbm_can))
      rw [show ($(v.pl)).atomAddr bytesMergeAtom.id + 0#64 =
        ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr 3 from rfl] at hspec_bm
      pm_call_bytes hctx, hspec_bm,
        (subBytesMergeV2Spec $curFlag $(v.heap) $bl wt_in $fldPtr $bp $sp $dp $dq $getVec
          $bs rest_in pa_in sa_in (bytesCostP $mode ($deps).bytesPhys wt_in rest_in)
          (bytesCostS $mode ($deps).bytesSlots wt_in rest_in) ($deps).bytesStack),
        [$bmHyp hcur hdata hh], ⟨hwt_in_tr8.symm, rfl, rfl, by pm_omega, hbm_p, hbm_s⟩ => retBm hpostBm
      rcases hmb : mergeBytes wt_in rest_in with eb | ⟨newBs, rest_b⟩
      · dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hv_err, hb', hs', hd', herr, hh'⟩
        iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
        have herr_b : $(I.umf) curU $tagLit wt_in rest_in 97 = .error eb := by
          simp [$(I.umf):term, hmb, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
          hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_b herr_b) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        dsimp only [bytesCostP, bytesCostS] at hpe
        have hstep_b := bytes_step_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2
          (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
        $errJumpTac:tactic
      dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hv_ok, hcur', hd', hh'⟩
      have ⟨hlt_b, hr_b_sub⟩ := mergeBytes_suffix hmb
      have hr_b_sub_bs : rest_b = ($bs).drop (($bs).length - rest_b.length) :=
        drop_drop_sub_len hr_b_sub hr_in_sub_bs
      have hok_b : $(I.umf) curU $tagLit wt_in rest_in 97 = .ok (($setVec) newBs, rest_b) := by
        simp [$(I.umf):term, hmb, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $(I.hupre) hcur_in_le hgt_in hdk_b hok_b
        (nextF := $nextFlag)
        (fun hlin => by
          subst hlin; dsimp only [bytesCostP, bytesCostS]
          exact ⟨Nat.le_trans (by pm_omega) (Nat.le_mul_of_pos_right _ (by pm_omega)),
                 Nat.le_trans (by pm_omega) (Nat.le_mul_of_pos_right _ (by pm_omega))⟩)
        hcan_eq hpe.2.1 hpe.2.2 hloop_in hb_in
      $okJumpTac:tactic
  )

private meta def mkInnerSkipCore (v : VIds) (I : InfoInl) (m : ModIds) (machCFG hints : Lean.Ident)
    (packUcOut : Lean.TSyntax `tactic) (startIpm : Bool) (scNone mfErr mfOk : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let isErcs := I.k == 1
  let outPushUcA ← v.app m.outPushUc
  let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps
  let skipErrCall ← `(tactic| (
    iApply ($outPushUcA rfl .lengthDelimited { curM with uc := some curU }
      retSk 0 (by decide) pa' sa' e hmm (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    $packUcOut:tactic))
  let skipErrTac ← if isErcs then do
      let br ← mkPolBr true (← `(ident| hzr_sk))
        (← `(tactic| (exfalso; exact hne0 (by simpa using hzr_sk))))
        (← `(tactic| (wp_steps; wp_jump; $skipErrCall:tactic)))
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
    else do
      let br ← mkPolBr false (← `(ident| hnz_sk))
        (← `(tactic| (exfalso; exact hne0 (by simpa using hnz_sk)))) skipErrCall
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
  let skipOkCall ← `(tactic| (
    iApply (hih_in curF curU rest_sk pa_in sa_in (by pm_omega) (by pm_omega) hr_sk_sub_bs hloop_in' hb_in'); iFrame))
  let skipOkTac ← if isErcs then do
      let br ← mkPolBr false (← `(ident| hzr_sk))
        (← `(tactic| (exfalso; simp [hpok_sk] at hzr_sk))) skipOkCall
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
    else do
      let br ← mkPolBr true (← `(ident| hnz_sk))
        (← `(tactic| (exfalso; simp [hpok_sk] at hnz_sk))) skipOkCall
      `(tactic| (wp_steps; wp_jump; wp_steps; $br:tactic))
  let st ← if startIpm then `(tactic| iStart as [#hctx $(I.haPat) hu_o hpoly_o hcur hdata hh]) else `(tactic| skip)
  let chkSk ← mkChkCall v m machCFG hints (← `(ident| hchk_sk)) (Lean.Syntax.mkNumLit "2") 4 1
    (← `(term| ($deps).skipStack)) (← mkBaseStkPf m hints)
  `(tactic| (
    have hlin := innerBudgetU_step_not_canon hgt_in hdk_in ($scNone) hb_in; subst hlin
    $chkSk:tactic
    have hp_s := inner_has_step_lin $(I.hupre) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb.1 hb_in.1
    have hs_s := inner_has_step_lin $(I.hupre) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb.2 hb_in.2
    have hspec_sk_in := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
      (sub_skip_field_u_ok $deps rfl wt_in (keyIn.truncate 32 >>> 3) 97 $bp $sp $dp $dq $bs rest_in pa_in sa_in (by pm_omega)))
    rw [show ($(v.pl)).atomAddr skipFieldAtom.id + 0#64 = ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr 2 from rfl] at hspec_sk_in
    $st:tactic
    pm_call_skip hctx, hspec_sk_in,
      (subSkipFieldV2Spec $(v.heap) $bl wt_in (keyIn.truncate 32 >>> 3) 97 $bp $sp $dp $dq
        $bs rest_in pa_in sa_in ($deps).skipPhys ($deps).skipSlots ($deps).skipStack),
      [hcur hdata hh], ⟨hwt_in_tr8.symm, pm_tag_trunc32_zext64 _, rfl, rfl, by pm_omega, by pm_omega, by pm_omega⟩ => retSk hpostSk
    rcases hsk_r : skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 with esk | rest_sk
    · dsimp only; iDestruct hpostSk as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
        hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
        (inner_none_of_field_err_gen hgt_in hdk_in ($mfErr esk hsk_r)) hloop_in hloop_eq hb hb_in
      have hp_le := hb_in.1; have hs_le := hb_in.2
      have hstep_sk := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2 (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
      $skipErrTac:tactic
    dsimp only; iDestruct hpostSk as ⟨%hpok_sk, hcur, hdata, hh⟩
    have ⟨hlt_sk, hr_sk_sub⟩ := skipField_suffix hsk_r
    have hr_sk_sub_bs : rest_sk = ($bs).drop (($bs).length - rest_sk.length) :=
      drop_drop_sub_len hr_sk_sub hr_in_sub_bs
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $(I.hupre) hcur_in_le hgt_in hdk_in
      ($mfOk rest_sk hsk_r) (costP := 0) (costS := 0) (nextF := curF)
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun (h : BudgetMode.linear = .canon) => nomatch h)
      (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
    simp only [Nat.sub_zero] at hb_in'; $skipOkTac:tactic))

private meta def mkInnerDispatch (v : VIds) (I : InfoInl) (m : ModIds) (machCFG hints : Lean.Ident)
    (packUcOut : Lean.TSyntax `tactic) : Lean.MacroM (Lean.TSyntax `tactic × Lean.TSyntax `tactic) := do
  let wpA ← v.appT m.wp
  let inEpochA ← v.app m.inEpoch; let inAuthA ← v.app m.inAuth
  let inB1A ← v.app m.inB1; let inB2A ← v.app m.inB2; let inB3A ← v.app m.inB3
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs
  let bInSkip := Lean.Syntax.mkNumLit (match I.k with | 0 => "47" | 1 => "57" | 2 => "50" | _ => "42")
  let inStepApp (fnApp : Lean.TSyntax `term) : Lean.MacroM (Lean.TSyntax `term) :=
    `($fnApp rest0 len hbs_max hdv0 hr0_le hlen_le curM cur rest curPhys curSlots
        hcur_le hgt hdk1 hloop_eq hb f0 u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in
        herr_out hout_split hb_m curF curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le
        hgt_in hlt_dvk hr_in_sub_bs hwt_in_tr8 hloop_in hb_in hih_in)
  let epApp ← inStepApp inEpochA; let auApp ← inStepApp inAuthA
  let b1App ← inStepApp inB1A; let b2App ← inStepApp inB2A; let b3App ← inStepApp inB3A
  let callEpoch (heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (iApply ($epApp hab0 hwt_in_lt (by rwa [← $heq:ident])); iFrame))
  let callAuth (heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (iApply ($auApp hcode_auth h_ro_cst8_48 hven_auth (by rwa [← $heq:ident])); iFrame))
  let callBytes (appT : Lean.TSyntax `term) (heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (iApply ($appT (by rwa [← $heq:ident])); iFrame))
  let hin1Eq ← `(ident| hin1_eq); let hin2Eq ← `(ident| hin2_eq)
  let hin3Eq ← `(ident| hin3_eq); let hin4Eq ← `(ident| hin4_eq); let hin5Eq ← `(ident| hin5_eq)
  let cEp ← callEpoch hin1Eq; let cAu ← callAuth hin2Eq
  let cB1 ← callBytes b1App hin3Eq; let cB2 ← callBytes b2App hin4Eq; let cB3 ← callBytes b3App hin5Eq
  let mkInSkipCall (nes : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma)) :
      Lean.MacroM (Lean.TSyntax `tactic) := `(tactic| (
    iApply (h_in_skip
      (by simp [$(I.usc):term, beq_iff_eq, $nes,*])
      (fun esk hsk => by simp [$(I.umf):term, beq_iff_eq, $nes,*, hsk, Bind.bind, Except.bind])
      (fun r' hsk => by simp [$(I.umf):term, beq_iff_eq, $nes,*, hsk, Bind.bind, Except.bind])); iFrame))
  let hSkipDecl ← if I.is144 then do
    let sb ← mkInnerSkipCore v I m machCFG hints packUcOut true
      (← `(term| hsc_none)) (← `(term| hmf_err)) (← `(term| hmf_ok))
    `(tactic| (
      have h_in_skip :
          $(I.usc) curF curU (keyIn.truncate 32 >>> 3) wt_in rest_in = none →
          (∀ esk, skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 = .error esk →
            $(I.umf) curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .error esk) →
          (∀ r', skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 = .ok r' →
            $(I.umf) curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .ok (curU, r')) →
          ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) curF $bl $mp curU ∗ $(I.restOwn) ∗
            ProstSubCursorOwn $bp $sp $dp $bs rest_in ∗ ptsTo $dp $dq $bs ∗ $(v.heap) pa_in sa_in) ⊢
          $wpA .lengthDelimited $bInSkip [.i64 $bp, .i64 (keyIn &&& 7#64),
            .i64 (BitVec.zeroExtend 64 (keyIn.truncate 32 >>> 3)), .i64 $sp,
            .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $mp, .i64 1#64, .i64 8#64] := by
        intro hsc_none hmf_err hmf_ok; $sb:tactic))
  else `(tactic| skip)
  let mkSL (id : Lean.Ident) : Lean.MacroM (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) :=
    `(Lean.Parser.Tactic.simpLemma| $id:ident)
  let mkTagBr (tagS : String) (eqFirst : Bool) (hEq hNe : Lean.Ident)
      (eqTac neTac : Lean.TSyntax `tactic) : Lean.MacroM (Lean.TSyntax `tactic) := do
    let tLit ← mkBv32 tagS
    let tEq ← `(tactic| (have $hEq:ident : keyIn.truncate 32 >>> 3 = $tLit := pm_tag_eq (by simpa using htb); $eqTac:tactic))
    let tNe ← `(tactic| (have $hNe:ident : keyIn.truncate 32 >>> 3 ≠ $tLit := pm_tag_ne (by simpa using htb); $neTac:tactic))
    if eqFirst then `(tactic| (wp_steps; wp_branch htb; { $tEq:tactic }; $tNe:tactic))
    else `(tactic| (wp_steps; wp_branch htb; { $tNe:tactic }; $tEq:tactic))
  let hin1Ne ← `(ident| hin1_ne); let hin2Ne ← `(ident| hin2_ne); let hin3Ne ← `(ident| hin3_ne)
  let hin4Ne ← `(ident| hin4_ne); let hin5Ne ← `(ident| hin5_ne)
  let sl1 ← mkSL hin1Ne; let sl2 ← mkSL hin2Ne; let sl3 ← mkSL hin3Ne; let sl4 ← mkSL hin4Ne; let sl5 ← mkSL hin5Ne
  let sk5 ← mkInSkipCall #[sl1, sl2, sl3, sl4, sl5]
  let sk4 ← mkInSkipCall #[sl1, sl2, sl3, sl4]
  let sk3 ← mkInSkipCall #[sl1, sl2, sl3]
  let dispatchTac ← match I.k with
    | 1 => do
      let b12 ← mkTagBr "1" true hin1Eq hin1Ne cEp (← mkTagBr "2" false hin2Eq hin2Ne cAu sk5)
      let b345 ← mkTagBr "3" true hin3Eq hin3Ne cB1 (← mkTagBr "4" true hin4Eq hin4Ne cB2 (← mkTagBr "5" false hin5Eq hin5Ne cB3 sk5))
      `(tactic| (
        wp_steps; wp_branch hle2
        · have ⟨$hin3Ne:ident, $hin4Ne:ident, $hin5Ne:ident⟩ := pm_tag_ne_of_le2 (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hle2)
          $b12:tactic
        · have ⟨$hin1Ne:ident, $hin2Ne:ident⟩ := pm_tag_ne_of_gt2 (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hle2)
          $b345:tactic))
    | 2 => do
      let b34 ← mkTagBr "3" true hin3Eq hin3Ne cB1 (← mkTagBr "4" false hin4Eq hin4Ne cB2 sk4)
      let b12 ← mkTagBr "1" true hin1Eq hin1Ne cEp (← mkTagBr "2" false hin2Eq hin2Ne cAu sk4)
      `(tactic| (
        wp_steps; wp_branch hgt2
        · have ⟨$hin1Ne:ident, $hin2Ne:ident⟩ := pm_tag_ne_of_gt2_gt (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hgt2)
          $b34:tactic
        · have ⟨$hin3Ne:ident, $hin4Ne:ident⟩ := pm_tag_ne_of_le2_gt (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hgt2)
          $b12:tactic))
    | 0 | 3 => mkTagBr "1" true hin1Eq hin1Ne cEp (← mkTagBr "2" true hin2Eq hin2Ne cAu (← mkTagBr "3" true hin3Eq hin3Ne cB1 sk3))
    | _ => do
      let sb ← mkInnerSkipCore v I m machCFG hints packUcOut false
        (← `(term| by simp [$(I.usc):term, beq_iff_eq, $hin1Ne:ident, $hin2Ne:ident]))
        (← `(term| fun (esk : DecodeErr) (hsk : skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 = .error esk) =>
          (by simp [$(I.umf):term, beq_iff_eq, $hin1Ne:ident, $hin2Ne:ident, hsk, Bind.bind, Except.bind] :
            $(I.umf) curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .error esk)))
        (← `(term| fun (r' : List (BitVec 8)) (hsk : skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 = .ok r') =>
          (by simp [$(I.umf):term, beq_iff_eq, $hin1Ne:ident, $hin2Ne:ident, hsk, Bind.bind, Except.bind] :
            $(I.umf) curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .ok (curU, r'))))
      mkTagBr "1" true hin1Eq hin1Ne cEp (← mkTagBr "2" false hin2Eq hin2Ne cAu sb)
  pure (hSkipDecl, dispatchTac)

private meta def mkInnerCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let wpA ← v.appT m.wp; let oihA ← v.appT m.outerIH; let iihA ← v.appT m.inIH
  let outPushUcA ← v.app m.outPushUc; let inStoreA ← v.app m.inStore
  let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let pnLd ← I.pNeed v (← `(term| .lengthDelimited))
  let snLd ← I.sNeed v (← `(term| .lengthDelimited))
  let packUcOut ← `(tactic| (
    iDestruct ($(I.uToOwn) curF $bl $(I.ucPtr) curU) with [hu_o] as hu_own
    unfold $(I.Own) $(I.UOpt); (try dsimp only); iFrame))
  let (hSkipDecl, dispatchTac) ← mkInnerDispatch v I m machCFG hints packUcOut
  let hvecStepArg ← if I.k == 4 then `(term| trivial)
                    else `(term| by (try dsimp only at hvec_cur ⊢); pm_omega)
  let bndTac ← mkBoundsTac deps; let dvChk ← mkDvChk v I m machCFG hints
  let errEofIn ← mkErrStoreBr v I false (← `(term| cur_in))
    (← `(term| $inStoreA hlin { curM with uc := some curU } 8 (by decide) [] (by decide) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| iDestruct ($(I.uToOwn) curF $bl $(I.ucPtr) curU) with [hu_o] as hu_own)) I.closeNilOuter
  let dvCallIn ← mkDvCall v I m (← `(term| cur_in)) (← `(term| pa_in)) (← `(term| sa_in))
    (← `(term| dv_ok_or_lin_of_canon hdv_k_ok_or_lin)) (← `(term| hp_dv_k)) (← `(term| hs_dv_k))
    (← `(ident| ret0_k)) (← `(ident| ret1_k)) (← `(ident| hpostDvK))
  let errHiIn ← mkErrStoreBr v I true (← `(term| rest_in))
    (← `(term| $inStoreA hlin { curM with uc := some curU } 4 (by decide) (leBytes64 keyIn) (by simp) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| skip)) packUcOut
  let errWtIn ← mkErrStoreBr v I true (← `(term| rest_in))
    (← `(term| $inStoreA hlin { curM with uc := some curU } 3 (by decide) (leBytes64 (keyIn &&& 7#64)) (by simp) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| skip)) packUcOut
  let errTag0In ← mkErrStoreBr v I false (← `(term| rest_in))
    (← `(term| $inStoreA hlin { curM with uc := some curU } 5 (by decide) [] (by decide) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| iDestruct ($(I.uToOwn) curF $bl $(I.ucPtr) curU) with [hu_o] as hu_own)) I.closeNilOuter
  `(
    private theorem $(m.innerLoop)
        (hab0 : $(I.hab0Ty))
        (hcode_auth : $(v.ctx) ⊢ CodeAtomLoaded mergeAuthenticatorAtom $(v.pl))
        (h_ro_cst8_48 : $(v.ctx) ⊢ RODataAtomLoaded cst8_off48Atom $(v.pl))
        (hven_auth : AtomNoVeneers $(v.pl) mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hvec_cur : $(I.vecOk) curM cur.length ($deps).maxVecCap)
        (hir_sub : innerRest0 = ($bs).drop (($bs).length - innerRest0.length))
        (hok_out : ∀ u' rest', mergeMessage $(I.umf) .lengthDelimited u0 rest 98 = .ok (u', rest') →
          $(I.mf) curM 1#32 .lengthDelimited rest 98 = .ok ({ curM with uc := some u' }, rest'))
        (hcan_sc : $mode = .canon → ∀ f' p s, $(I.sc) () curM 1#32 .lengthDelimited rest = some (f', p, s) →
          f' = () ∧ ∃ rf, mergeMsgCanon $(I.umf) $(I.usc) .lengthDelimited f0 u0 rest 98 = some (rf, p, s))
        (hih_next : $oihA rest0 len cur)
        (fuelIn : Nat) (curF : $(I.F)) (curU : $(I.U)) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat)
        (hfuel_in : cur_in.length ≤ fuelIn) (hcur_in_le : cur_in.length ≤ innerRest0.length)
        (hcur_in_sub : cur_in = ($bs).drop (($bs).length - cur_in.length))
        (hloop_in : mergeLoopBin $(I.umf) (innerRest0.length - (innerRest0.length - innerLen.toNat))
            u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $(I.umf) (cur_in.length - (innerRest0.length - innerLen.toNat))
            curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU $mode $(I.umf) $(I.usc) ($deps).stepPhys ($deps).stepSlots
          curPhys curSlots f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97
          curF curU cur_in pa_in sa_in) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) curF $bl $(I.ucPtr) curU ∗ $(I.restOwn) ∗
          ProstSubCursorOwn $bp $sp $dp $bs cur_in ∗ ptsTo $dp $dq $bs ∗ $(v.heap) pa_in sa_in) ⊢
        $wpA .lengthDelimited $(I.bInLoop) $(I.bInLoopArgs) := by
      have _ := hb_m; $bndTac:tactic; $dvChk:tactic
      revert curF curU cur_in pa_in sa_in hfuel_in hcur_in_le hcur_in_sub hloop_in hb_in
      refine Nat.strongRecOn fuelIn fun fuelIn ihIn curF curU cur_in pa_in sa_in hfuel_in hcur_in_le
          hcur_in_sub hloop_in hb_in => ?_
      have hcur_in_lt64 : cur_in.length < 2 ^ 64 := by pm_omega
      have hilim_lt64 : innerRest0.length - innerLen.toNat < 2 ^ 64 := by pm_omega
      have hih_in : $iihA rest0 len curM curPhys curSlots f0 u0 innerLen innerRest0 cur_in :=
        fun nf nu nc np ns hlt hle => ihIn nc.length (by pm_omega) nf nu nc np ns (Nat.le_refl _) hle
      have h_in_err_of_none : ∀ (hnone : mergeLoopBin $(I.umf)
            (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
            (innerRest0.length - innerLen.toNat) 97 = none),
          $mode = .linear ∧ ∃ e, mergeMessage $(I.mf) .lengthDelimited $(v.msg) $bs 99 = .error e ∧
            2 * ($deps).errPhys ≤ pa_in ∧ $(v.physAvail) - $pnLd ≤ pa_in - 2 * ($deps).errPhys ∧
            2 * ($deps).errSlots ≤ sa_in ∧ $(v.slotsAvail) - $snLd ≤ sa_in - 2 * ($deps).errSlots := by
        intro hnone
        obtain ⟨hlin_in, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
          hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out hnone hloop_in hloop_eq hb hb_in
        subst hlin_in; have hp_le := hb_in.1; have hs_le := hb_in.2
        have ⟨h1, h2, h3, h4⟩ := inner_err_budget_from_cur hbp_err hbs_err hp_le hs_le (by pm_omega)
        exact ⟨rfl, e, hmm, h1, h2, h3, h4⟩
      iStart as [#hctx $(I.haPat) hu_o hpoly_o hcur hdata hh]
      pm_step_subcur $bp, $sp, $dp, $bs, cur_in, hcur
      wp_branch hls_in
      · have hle_in := pm_ofNat_le_of_ls hcur_in_lt64 hilim_lt64 hls_in
        wp_steps; wp_branch hne_in
        · have hne_lim_in := pm_ofNat_ne_of_subPState hcur_in_lt64 hilim_lt64 hne_in
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ :=
            h_in_err_of_none (inner_none_of_eof_gen hle_in hne_lim_in)
          $errEofIn:tactic
        · have heq_lim_in := pm_ofNat_eq_of_subPState hcur_in_lt64 hilim_lt64 hne_in
          have hsub_ok := inner_exit_ok_gen $(I.hupre) hdv_in (by pm_omega) hir_sub hcur_in_sub
            hlen_in heq_lim_in hloop_in
          have ⟨hloop', hb'⟩ := innerBudgetU_exit_loopU $(I.hpre) hgt hdk1 hdv_in hlen_in heq_lim_in
            (hok_out curU cur_in hsub_ok) hcan_sc hloop_eq hb hb_in
          wp_steps; wp_jump
          iApply (hih_next { curM with uc := some curU } cur_in pa_in sa_in (by pm_omega) (by pm_omega)
            $hvecStepArg hloop' hb')
          $packUcOut:tactic
      have hgt_in := pm_ofNat_gt_of_ls hcur_in_lt64 hilim_lt64 hls_in
      have ⟨hp_dv_k, hs_dv_k⟩ := innerBudgetU_varint_le $deps $(I.hupre) hgt hdk1 hdv_in hlen_in
        hcur_in_le hgt_in hout_split hb hb_in
      have hdv_k_ok_or_lin : $mode = .canon → (decodeVarint cur_in).isOk = true := by
        intro hcm; subst hcm
        rcases hdv_c : decodeVarint cur_in with _ | ⟨_, _⟩
        · exfalso
          have ⟨hlin, _⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
            hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_dk_err_gen hgt_in
              (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]))
            hloop_in hloop_eq hb hb_in
          cases hlin
        · rfl
      $dvCallIn:tactic
      rcases hdv_ki : decodeVarint cur_in with edv_k | ⟨keyIn, rest_in⟩
      · dsimp only; iDestruct hpostDvK as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $(I.hpre) $(I.hupre)
          hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_dk_err_gen hgt_in
            (by simp [decodeKey, hdv_ki, Bind.bind, Except.bind, Except.toOption]))
          hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        have hstep_k := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.2.1 hpe.2.2
          (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
        wp_steps; wp_branch hbit_k
        · iApply ($outPushUcA rfl .lengthDelimited { curM with uc := some curU } ret1_k 0 (by decide)
            pa' sa' e hmm (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
          $packUcOut:tactic
        · exfalso; simp [hpe.1] at hbit_k
      dsimp only; iDestruct hpostDvK as ⟨%hpok_k, hcur, hdata, hh⟩
      have ⟨hlt_dvk, hr_in_sub⟩ := decodeVarint_suffix hdv_ki
      have hr_in_sub_bs : rest_in = ($bs).drop (($bs).length - rest_in.length) :=
        drop_drop_sub_len hr_in_sub hcur_in_sub
      wp_steps; wp_branch hbit_k
      · exfalso; simp [hpok_k.1] at hbit_k
      rw [hpok_k.2]; wp_steps; wp_branch hhi_in
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_hi32 hdv_ki (bne_iff_ne.mp hhi_in)]))
        $errHiIn:tactic
      have hhi_in_eq : keyIn >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi_in
      wp_steps; wp_branch hwt6_in
      · have hwt_ge : 6 ≤ (keyIn &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyIn &&& 7#64) := by simpa using hwt6_in
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_wt_ge6 hdv_ki hhi_in_eq (by pm_omega)]))
        $errWtIn:tactic
      have hwt_in_lt : (keyIn &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyIn &&& 7#64)) := by simpa using hwt6_in
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyIn &&& 7#64).toNat) at hcs; pm_omega
      wp_steps; wp_branch htag0_in
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in
            (by simp [decodeKey_err_of_zero_tag hdv_ki hhi_in_eq hwt_in_lt (by simpa using htag0_in)]))
        $errTag0In:tactic
      have htag_in_ne0 : keyIn.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0_in
      obtain ⟨wt_in, hwt_in_tr8, _, _, hdk_in⟩ := decodeKey_ok_of_checks hdv_ki hhi_in_eq hwt_in_lt htag_in_ne0
      $hSkipDecl:tactic
      $dispatchTac:tactic
  )

private meta def mkOutTag1Cmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let isErcs := I.k == 1
  let wpA ← v.appT m.wp; let oihA ← v.appT m.outerIH; let innerA ← v.app m.innerLoop
  let outPushUcA ← v.app m.outPushUc; let inFromA ← v.app m.inFrom; let inStoreA ← v.app m.inStore
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let openOuter ← match I.k with
    | 0 => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, huc_o, hpe_o, hpd_o⟩))
    | 4 => `(tactic| (unfold $(I.Own); iRename hmsg to huc_o))
    | 5 | 6 => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, hpoly_o, huc_o⟩))
    | _ => `(tactic| (unfold $(I.Own); iDestruct hmsg as ⟨%hb_m, huc_o, hpoly_o⟩))
  let freshDef ← match I.k with
    | 1 => `(term| ($mode == .canon, $mode == .canon, $mode == .canon))
    | 2 => `(term| ($mode == .canon, $mode == .canon))
    | 0 | 3 => `(term| ($mode == .canon))
    | _ => `(term| ())
  let freshTrue ← match I.k with
    | 1 => `(term| (true, true, true)) | 2 => `(term| (true, true))
    | 0 | 3 => `(term| true) | _ => `(term| ())
  let freshFalse ← match I.k with
    | 1 => `(term| (false, false, false)) | 2 => `(term| (false, false))
    | 0 | 3 => `(term| false) | _ => `(term| ())
  let u0c := Lean.mkIdent `u0_clean; let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean; let u30c := Lean.mkIdent `u30_clean
  let qHyp := Lean.mkIdent `u_q
  let qHypW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $qHyp:ident)
  let qHypP : Lean.TSyntax `ipat ← `(ipat| $qHyp:ident)
  let assocOrRfl ← if I.hasPoly then `(tactic| (rw [BitVec.add_assoc]; rfl)) else `(tactic| rfl)
  let initNoneTac ← if I.is144 then do
    let (modNoneTac, qOff, dropN, flexStps) ← match I.k with
      | 1 => pure (← `(tactic| iMod (optUcCt1SentEkRecv_none_to_uninit_v2 $mp tailU htU.2)
          with [hnicheU htailU] as [$u0c:ident [$u10c:ident [$u20c:ident [$u30c:ident [$qHyp:ident [ht40 u78]]]]]]),
        ← `(term| 0x40#64), ← `(term| 72), ← `(ident| ucCt1SentEkRecvFlexOwn_of_v2_stps))
      | 2 => pure (← `(tactic| iMod (optUcHdrSent_none_to_uninit_v2 $mp tailU htU.2)
          with [hnicheU htailU] as [$u0c:ident [$u10c:ident [u20 [$qHyp:ident [ht40 u60]]]]]),
        ← `(term| 0x28#64), ← `(term| 48), ← `(ident| ucHdrSentFlexOwn_of_v2_stps))
      | 3 => pure (← `(tactic| iMod (optUc80_none_to_uninit_v2 $mp tailU htU.2)
          with [hnicheU htailU] as [$u0c:ident [$qHyp:ident [ht40 u48]]]),
        ← `(term| 0x10#64), ← `(term| 24), ← `(ident| ucHdrRecvFlexOwn_of_v2_stps))
      | _ => pure (← `(tactic| iMod (optUc80_none_to_uninit_v2 $mp tailU htU.2)
          with [hnicheU htailU] as [$u0c:ident [$qHyp:ident [ht40 u48]]]),
        ← `(term| 0x10#64), ← `(term| 24), ← `(ident| ucEkSentFlexOwn_of_v2_stps))
    `(tactic| (
      dsimp only [$(I.UOpt):term]; iDestruct huc_o as ⟨%tailU, %htU, hnicheU, htailU⟩
      iDestruct (ptsToU64_to_raw $mp vecNoneNicheWord) with [hnicheU] as hnicheU
      wp_steps; wp_branch hne_uc
      · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_uc
      · $modNoneTac:tactic
        wp_steps; wp_jump
        iDestruct (Entails.of_eq (by rw [AtomSep.word128OfBytesLE_leBytes128] :
          ptsTo ($mp + $qOff) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) =
          ptsTo ($mp + $qOff) .full (leBytes128 cst16Word))) with [$qHypW] as $qHypP
        iApply (h_in_start $freshDef default hb_m (by rw [hopt_uc]; rfl)
          (fun hcm => by subst hcm; exact ⟨rfl, hopt_uc⟩)); iFrame
        iApply ($flexStps ($mode == .canon) $bl $mp ((tailU.drop $dropN).take 40) htU.1
          (by simp [htU.2])); iFrame))
  else do
    let hbMNone ← if I.k == 4 then `(term| htU.1) else `(term| hb_m)
    `(tactic| (
      dsimp only [$(I.UOpt):term]; iDestruct huc_o as ⟨%tailU, %htU, hnicheU, htailU⟩
      iDestruct (ptsToU64_to_raw $(I.ucPtr) nicheMinus2Word) with [hnicheU] as hnicheU
      wp_steps; wp_branch hne_uc
      · exfalso; simp [nicheMinus2Word, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_uc
      · have hep_addr : $(I.ucPtr) + 0x30#64 = $(I.epPtr) := by $assocOrRfl:tactic
        have hn_uc := uc56_none_to_init_slots $(I.ucPtr) $(I.epPtr) hep_addr tailU htU.2
        (try rw [bv64_add_nat_add] at hn_uc)
        iMod (hn_uc) with [hnicheU htailU] as [u0 [ht40 u30]]
        wp_steps; wp_jump
        iApply (h_in_start () ({ auth := none, epoch := 0#64 } : $(I.U)) $hbMNone
          (by rw [hopt_uc]; rfl) (fun _ => ⟨rfl, hopt_uc⟩)); iFrame
        (try dsimp only); unfold $(I.UOwn) OptProtoAuthenticatorOwn; (try dsimp only); iSplit; · exact htU.1
        · iDestruct (raw_to_ptsToU64 $(I.ucPtr) vecNoneNicheWord) with [u0] as hn_a
          iDestruct (raw_to_ptsToU64 $(I.epPtr) 0#64) with [u30] as hep0
          iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full 0#64) hep_addr.symm))
            with [hep0] as hep0
          iFrame; iExists (tailU.take 40); iSplit; · exact ⟨by pm_omega, by simp [htU.2]⟩
          · (try rw [bv64_add_nat_add]); iFrame))
  let openSomeTac ← if I.is144 then
    `(tactic| (
      unfold $(I.UOwn)
      have hop := open_vec0_cap $bl $mp _ _ _ ($(I.UFlex) $freshFalse $bl $mp u0) (by
        unfold $(I.UFlexId); simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
      iDestruct (hop) with [huc_o] as ⟨%capU, %RU, %hcapU, hcapU_r, hRU⟩
      wp_steps; wp_branch hne_uc
      · iDestruct (hcapU.2) with [hcapU_r hRU] as hu_fl
        iApply (h_in_start $freshFalse u0 hb_m (by rw [hopt_uc]; rfl) (fun h => nomatch h)); iFrame
      · exfalso; rw [add_flags_niche_eq capU hcapU.1] at hne_uc; cases hne_uc))
  else do
    let hbMSome ← if I.k == 4 then `(term| hb_uc) else `(term| hb_m)
    `(tactic| (
      unfold $(I.UOwn); iDestruct huc_o as ⟨%hb_uc, hauth_o, hepoch_o⟩
      iDestruct (optAuth_open_word0_ne_minus2 $bl $(I.ucPtr) u0.auth)
        with [hauth_o] as ⟨%w0, %R0, %hw0, hw0_r, hR0⟩
      wp_steps; wp_branch hne_uc
      · iDestruct (hw0.2) with [hw0_r hR0] as hauth_o'
        iApply (h_in_start () u0 $hbMSome (by rw [hopt_uc]; rfl) (fun h => nomatch h)); iFrame
        (try dsimp only); unfold $(I.UOwn); iSplit; · exact hb_uc
        · (try rw [bv64_add_nat_add]); iFrame
      · exfalso; rw [hw0.1] at hne_uc; cases hne_uc))
  let join2Wt ← if I.is144 then
      `(tactic| (have hjoin2 := pm_join2_b8 ($(v.ab) 0 + 16#64) ((keyVal &&& 7#64).truncate 8) 2#8
                 rw [ProtoMergeV2Defs.bv64_add16_8, ProtoMergeV2Defs.bv64_add16_9] at hjoin2
                 iDestruct (hjoin2) with [ha1a ha1b] as htail2))
    else
      `(tactic| iDestruct (pm_join2_b8 ($(v.ab) 0) ((keyVal &&& 7#64).truncate 8) 2#8)
          with [ha1a ha1b] as htail2)
  let rwTail2 ← if I.is144 then
      `(tactic| rw [show BitVec.ofNat 64 (24 + [((keyVal &&& 7#64).truncate 8), 2#8].length) = 26#64 from rfl,
                    show 40 - [((keyVal &&& 7#64).truncate 8), 2#8].length = 38 from rfl])
    else
      `(tactic| rw [show BitVec.ofNat 64 (8 + [((keyVal &&& 7#64).truncate 8), 2#8].length) = 10#64 from rfl,
                    show 40 - [((keyVal &&& 7#64).truncate 8), 2#8].length = 38 from rfl])
  let packOuterIn ← `(tactic| (
    iDestruct ($(I.uToOwn) inF0 $bl $(I.ucPtr) u0) with [hu_o] as hu_own
    unfold $(I.Own) $(I.UOpt); (try dsimp only); iFrame))
  let closeNilIn ← if I.k == 0 then
      `(tactic| (unfold $(I.Own) $(I.UOpt); (try dsimp only); iFrame
                 iSplitL []; { iApply (ptsTo_nil_intro _); iPureIntro }
                 iSplit; { exact hb_m_in }; iFrame))
    else if I.k == 4 then
      `(tactic| (unfold $(I.Own) $(I.UOpt); (try dsimp only); iFrame
                 iApply (ptsTo_nil_intro _); try iPureIntro))
    else
      `(tactic| (unfold $(I.Own) $(I.UOpt); (try dsimp only); iFrame
                 iSplitL []; { iApply (ptsTo_nil_intro _); try iPureIntro }
                 iPureIntro; exact hb_m_in))
  let lenErrJump ← if isErcs then `(tactic| (wp_steps; wp_jump))
                   else `(tactic| (wp_steps; wp_jump; wp_steps; wp_jump))
  let lenErrBody ← `(tactic| (
    obtain ⟨e_in, herr_in⟩ := mergeMessage_of_bin_none $(I.hupre)
      (show mergeMessageBin $(I.umf) .lengthDelimited u0 rest 97 = none by
        unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $(I.hpre) hdv0 hlen_le hgt hdk1
      (herr_out _ herr_in) hloop_eq hb
    subst hlin
    iDestruct ($(I.uToOwn) inF0 $bl $(I.ucPtr) u0) with [hu_o] as hu_own
    iMod (forget_subCursor_v2 $bp $sp $dp $bs innerRest0) with [hcur] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_48_for_err8 $(I.errBuf))) with [ha48] as [ha8 ha40]
    $(I.normErr):tactic; $lenErrJump:tactic
    iApply ($inStoreA rfl { curM with uc := some u0 } 7 (by decide) [] (by decide)
      curPhys curSlots e hab0 hmm (by pm_omega) (by pm_omega)
      (by dsimp only [msgPhysNeedU] at hbp_err ⊢; pm_omega)
      (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; pm_omega))
    dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; $(I.normErr):tactic
    $closeNilIn:tactic))
  let lenBranchTac ← if isErcs then
      `(tactic| (wp_branch hcc_in
                 · have hlt_len_in := pm_lt_of_sub_cc hir_lt64 (by simpa using hcc_in); $lenErrBody:tactic
                 have hlen_in := pm_le_of_not_cc hir_lt64 (by simpa using hcc_in)))
    else
      `(tactic| (wp_branch hcs_in; rotate_left
                 · have hlt_len_in := pm_lt_of_not_cs hir_lt64 (by simpa using hcs_in); $lenErrBody:tactic
                 have hlen_in := pm_le_of_sub_cs hir_lt64 (by simpa using hcs_in)))
  let bndTac ← mkBoundsTac deps; let dvChk ← mkDvChk v I m machCFG hints
  let dvCallTag1 ← mkDvCall v I m (← `(term| rest)) (← `(term| curPhys)) (← `(term| curSlots))
    (← `(term| dv_ok_or_lin_of_canon hdv_in_ok_or_lin)) (← `(term| hp_dv_in)) (← `(term| hs_dv_in))
    (← `(ident| ret0_in)) (← `(ident| ret1_in)) (← `(ident| hpostDvIn))
  `(
    private theorem $(m.outTag1) (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hab0 : $(I.hab0Ty)) (hbs_max : ($bs).length ≤ ($deps).maxWireLen)
        (hcode_auth : $(v.ctx) ⊢ CodeAtomLoaded mergeAuthenticatorAtom $(v.pl))
        (h_ro_cst8_48 : $(v.ctx) ⊢ RODataAtomLoaded cst8_off48Atom $(v.pl))
        (hven_auth : AtomNoVeneers $(v.pl) mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint $bs = .ok (len, rest0))
        (hr0_le : rest0.length ≤ ($bs).length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $(I.M)) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (keyVal : BitVec 64) (wt_f : WireType)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $(I.vecOk) curM cur.length ($deps).maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hdk1 : decodeKey cur = .ok ((1#32, wt_f), rest))
        (hloop_eq : mergeLoopBin $(I.mf) (rest0.length - (rest0.length - len.toNat)) $(v.msg) rest0
            (rest0.length - len.toNat) 98 =
          mergeLoopBin $(I.mf) (cur.length - (rest0.length - len.toNat)) curM cur
            (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU $mode $(I.mf) $(I.sc) ($deps).stepPhys ($deps).errPhys
          ($deps).stepSlots ($deps).errSlots 3 $(v.physAvail) $(v.slotsAvail) ()
          $(v.msg) $bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih_next : $oihA rest0 len cur) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $bl $mp .full curM ∗
          ProstSubCursorOwn $bp $sp $dp $bs rest ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
        $wpA .lengthDelimited $(I.bOutTag1) $(I.bOutTag1Args) := by
      $bndTac:tactic; $dvChk:tactic
      iStart as [#hctx $(I.haPat) hmsg hcur hdata hh]
      $openOuter:tactic
      have h_in_start : ∀ (inF0 : $(I.F)) (u0 : $(I.U)) (hb_m_in : ($mp).toNat + $(I.szM) ≤ 2 ^ 64),
          u0 = curM.uc.getD default → ($mode = .canon → inF0 = $freshTrue ∧ curM.uc = none) →
          ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) inF0 $bl $(I.ucPtr) u0 ∗ $(I.restOwn) ∗
            ProstSubCursorOwn $bp $sp $dp $bs rest ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
          $wpA .lengthDelimited $(I.bInStart) $(I.bInStartArgs) := by
        intro inF0 u0 hb_m_in hu0_eq hu0_can
        have herr_out : ∀ e, mergeMessage $(I.umf) wt_f u0 rest 98 = .error e →
            $(I.mf) curM 1#32 wt_f rest 98 = .error e := by
          intro e he; subst hu0_eq
          simp [$(I.mf):term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_out : ∀ u' rest', mergeMessage $(I.umf) wt_f u0 rest 98 = .ok (u', rest') →
            $(I.mf) curM 1#32 wt_f rest 98 = .ok ({ curM with uc := some u' }, rest') := by
          intro u' rest' hok; subst hu0_eq
          simp [$(I.mf):term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        iStart as [#hctx $(I.haPat) hu_o hpoly_o hcur hdata hh]
        wp_steps; wp_branch hwt_in
        · have hwt_ne2 := pm_wt_ne2_of_sub64 (keyVal &&& 7#64) hwt_tr8 hwt_lt (by simpa using hwt_in)
          have herr_in : mergeMessage $(I.umf) wt_f u0 rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
            simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
              Bind.bind, Except.bind, Ne.symm hwt_ne2]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $(I.hpre) hdv0 hlen_le hgt
            hdk1 (herr_out _ herr_in) hloop_eq hb
          subst hlin
          iMod (forget_subCursor_v2 $bp $sp $dp $bs rest) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err10 $(I.errBuf)))
            with [ha48] as [ha8 [ha1a [ha1b ha38]]]
          $(I.normErr):tactic; wp_steps; wp_jump
          $join2Wt:tactic
          iApply ($inFromA rfl { curM with uc := some u0 } 6 (by decide)
            [((keyVal &&& 7#64).truncate 8), 2#8] (by simp) curPhys curSlots e hab0 hmm
            (by pm_omega) (by pm_omega)
            (by dsimp only [msgPhysNeedU] at hbp_err ⊢; pm_omega)
            (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; pm_omega))
          $rwTail2:tactic; $(I.normErr):tactic; $packOuterIn:tactic
        have hwt_eq2 := pm_wt_eq2_of_sub64 (keyVal &&& 7#64) hwt_tr8 (by simpa using hwt_in)
        subst hwt_eq2
        have ⟨hp_dv_in, hs_dv_in⟩ : ($deps).varintPhys ≤ curPhys ∧ ($deps).varintSlots ≤ curSlots := by
          cases $mode:term with
          | linear => have ⟨hp_s, hs_s⟩ := loopBudgetU_has_step_lin hgt rfl hb; pm_omega
          | canon => have ⟨hvp, hvs⟩ := ($deps).h_canon_varint rfl; pm_omega
        have hdv_in_ok_or_lin : $mode = .canon → (decodeVarint rest).isOk = true := by
          intro hcm; subst hcm; have ⟨_, hnone⟩ := hu0_can rfl
          have ⟨_, _, _, _, _, hsc_eq, _, _, _⟩ := AutoArm64W1S3Base.loopU_step_canon_info hgt hdk1 hb
          rcases hdv_c : decodeVarint rest with _ | ⟨_, _⟩
          · simp [$(I.sc):term, hnone, mergeMsgCanon, hdv_c, Except.toOption] at hsc_eq
          · rfl
        $dvCallTag1:tactic
        rcases hdv_in : decodeVarint rest with edv_in | ⟨innerLen, innerRest0⟩
        · dsimp only; iDestruct hpostDvIn as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := ret1_in) (k := 0))
            with [herr] as [%hne0 herr]
          have herr_in : mergeMessage $(I.umf) .lengthDelimited u0 rest 98 = .error edv_in := by
            simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType,
              Bind.bind, Except.bind, hdv_in]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $(I.hpre) hdv0 hlen_le hgt
            hdk1 (herr_out _ herr_in) hloop_eq hb
          subst hlin; wp_steps; wp_branch hbz
          · exfalso; simp [hpe.1] at hbz
          · wp_steps; wp_branch hnz
            · iApply ($outPushUcA rfl .lengthDelimited { curM with uc := some u0 } ret1_in 0 (by decide)
                pa' sa' e hmm (by pm_omega) (by pm_omega)
                (by dsimp only [msgPhysNeedU] at hbp_err ⊢; pm_omega)
                (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; pm_omega))
              $packOuterIn:tactic
            · exfalso; exact hne0 (by simpa using hnz)
        dsimp only; iDestruct hpostDvIn as ⟨%hpok_in, hcur, hdata, hh⟩
        have ⟨hlt_in0, _⟩ := decodeVarint_suffix hdv_in
        have hir_lt64 : innerRest0.length < 2 ^ 64 := by pm_omega
        wp_steps; wp_branch hbz
        swap; · exfalso; simp [hpok_in.1] at hbz
        rw [hpok_in.2]
        pm_step_subcur $bp, $sp, $dp, $bs, innerRest0, hcur
        $lenBranchTac:tactic
        rw [pm_sub_len_eq hir_lt64 hlen_in]
        have hout_split : ∀ nextM rest', $(I.mf) curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
            ∃ uFin, mergeMessage $(I.umf) .lengthDelimited u0 rest 98 = .ok (uFin, rest') := by
          intro nextM rest' hm; subst hu0_eq
          rcases hmr : mergeMessage $(I.umf) .lengthDelimited (curM.uc.getD default) rest 98 with e | ⟨uFin, r'⟩
          · simp [$(I.mf):term, mergeOptMessage_err hmr, Bind.bind, Except.bind] at hm
          · simp [$(I.mf):term, mergeOptMessage_ok hmr, Bind.bind, Except.bind] at hm
            rcases hm with ⟨_, hre⟩; subst hre; exact ⟨uFin, rfl⟩
        have hcan_sc : $mode = .canon → ∀ f' p s, $(I.sc) () curM 1#32 .lengthDelimited rest = some (f', p, s) →
            f' = () ∧ ∃ rf, mergeMsgCanon $(I.umf) $(I.usc) .lengthDelimited inF0 u0 rest 98 = some (rf, p, s) := by
          intro hcm f' p s hsc_eq
          have ⟨hfr, hnone⟩ := hu0_can hcm
          have hinit : u0 = default := by rw [hu0_eq, hnone]; rfl
          subst hcm; subst hfr; subst hinit
          rcases hmc : mergeMsgCanon $(I.umf) $(I.usc) .lengthDelimited $freshTrue default rest 98 with _ | ⟨rf, p0, s0⟩
          · simp [$(I.sc):term, hnone, hmc] at hsc_eq
          · simp [$(I.sc):term, hnone, hmc] at hsc_eq; rcases hsc_eq with ⟨hp0, hs0⟩
            cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩
        have hb_in0 := innerBudgetU_init hgt hdk1 hdv_in hlen_in (nextFOut := ()) hcan_sc hb
        iDestruct (ProtoMergeV2Defs.subCursor_expose_raw $bp $sp $dp $bs innerRest0)
          with [hcur] as [%hcb_ir hbp_ir hsp_ir hlp_ir]
        iDestruct (ProtoMergeV2Defs.subCursor_reclose_raw $bp $sp $dp $bs innerRest0
          hcb_ir.1 hcb_ir.2.1 hcb_ir.2.2.1 hcb_ir.2.2.2.1 hcb_ir.2.2.2.2)
          with [hbp_ir hsp_ir hlp_ir] as hcur
        iApply ($innerA rest0 len hbs_max hdv0 hr0_le hlen_le curM cur rest curPhys curSlots
          hcur_le hgt hdk1 hloop_eq hb inF0 u0 innerLen innerRest0 hdv_in (Nat.le_of_lt hlt_in0)
          hlt_dv hlen_in herr_out hout_split hb_m_in
          hab0 hcode_auth h_ro_cst8_48 hven_auth hvec_cur hcb_ir.2.1 hok_out hcan_sc hih_next
          innerRest0.length inF0 u0 innerRest0 curPhys curSlots
          (Nat.le_refl _) (Nat.le_refl _) hcb_ir.2.1 rfl hb_in0); iFrame
      rcases hopt_uc : curM.uc with _ | u0
      · $initNoneTac:tactic
      · have hlin := loopU_step_not_canon hgt hdk1 (by simp [$(I.sc):term, hopt_uc]) hb
        subst hlin; dsimp only [$(I.UOpt):term]
        $openSomeTac:tactic
  )

private meta def mkDirUcCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let isUcA := I.k < 9
  let wpA ← v.appT m.wp; let oihA ← v.appT m.outerIH; let outPushA ← v.app m.outPush
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let ucAtom ← if isUcA then `(ident| mergeUnchunkedEkSentCt1ReceivedAtom)
               else `(ident| mergeUnchunkedCt1SentAtom)
  let ucOffs ← if isUcA then `(ident| unchunkedEkSentCt1ReceivedCallOffs)
               else `(ident| unchunkedCt1SentCallOffs)
  let ucMerge ← if isUcA then `(ident| merge_unchunked_ek_sent_ct1_received_unified_atom_ok)
                else `(ident| merge_unchunked_ct1_sent_unified_atom_ok)
  let ucNone ← if isUcA then `(ident| optUcHdrSent_none_to_uninit_v2)
               else `(ident| optUcCt1SentEkRecv_none_to_uninit_v2)
  let ucDef ← if isUcA then `(ident| ucEkSentCt1RecvFlexOwn_of_v2_stps)
              else `(ident| ucCt1SentFlexOwn_of_v2_stps)
  let ucSym := Lean.Syntax.mkNumLit (if I.k == 10 then "6" else "5")
  let ucFrCanon ← if isUcA then `(term| ($mode == .canon, $mode == .canon))
                  else `(term| ($mode == .canon, $mode == .canon, $mode == .canon))
  let ucFrFalse ← if isUcA then `(term| (false, false)) else `(term| (false, false, false))
  let ucFrTrue ← if isUcA then `(term| (true, true)) else `(term| (true, true, true))
  let ucDrop ← if isUcA then `(term| 48) else `(term| 72)
  let u0c := Lean.mkIdent `u0_clean; let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean; let u30c := Lean.mkIdent `u30_clean
  let destructNone ← if isUcA then
      `(tactic| iMod ($ucNone $mp tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [u20 [u28 [ht40 u60]]]]])
    else
      `(tactic| iMod ($ucNone $mp tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [$u20c:ident [$u30c:ident [u40 [ht40 u78]]]]]])
  let bndTac ← mkBoundsTac deps
  let chkUc ← mkChkCall v m machCFG hints (← `(ident| hchk_uc)) ucSym 3 1
    (← `(term| ($deps).stackNeedU 1 5472))
    (← `(term| stackNeedU_sub_le $deps 1 2 5472 5600 128 (by decide) (by decide) (by decide)))
  `(
    private theorem $(m.outTag1) (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hbs_max : ($bs).length ≤ ($deps).maxWireLen)
        (hcode_uc : $(v.ctx) ⊢ CodeAtomLoaded $ucAtom $(v.pl))
        (hcode_auth : $(v.ctx) ⊢ CodeAtomLoaded mergeAuthenticatorAtom $(v.pl))
        (h_ro_cst8_48 : $(v.ctx) ⊢ RODataAtomLoaded cst8_off48Atom $(v.pl))
        (hven_uc : AtomNoVeneers $(v.pl) ($ucAtom).id $ucOffs)
        (hven_auth : AtomNoVeneers $(v.pl) mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint $bs = .ok (len, rest0))
        (hr0_le : rest0.length ≤ ($bs).length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $(I.M)) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (keyVal : BitVec 64) (wt_f : WireType)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $(I.vecOk) curM cur.length ($deps).maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
        (hloop_eq : mergeLoopBin $(I.mf) (rest0.length - (rest0.length - len.toNat)) $(v.msg) rest0
            (rest0.length - len.toNat) 98 =
          mergeLoopBin $(I.mf) (cur.length - (rest0.length - len.toNat)) curM cur
            (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU $mode $(I.mf) $(I.sc) ($deps).stepPhys ($deps).errPhys
          ($deps).stepSlots ($deps).errSlots 3 $(v.physAvail) $(v.slotsAvail) ()
          $(v.msg) $bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih_next : $oihA rest0 len cur) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $bl $mp .full curM ∗
          ProstSubCursorOwn $bp $sp $dp $bs rest ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
        $wpA .lengthDelimited $(I.bOutTag1) [.i64 $mp, .i64 $bp, .i64 (keyVal &&& 7#64), .i64 1#64,
          .i64 $sp, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 8#64] := by
      $bndTac:tactic
      $chkUc:tactic
      have hcall : ∀ (uInit : $(I.U)) (FieldRest : SepProp),
          uInit = curM.uc.getD default → ($mode = .canon → curM.uc = none) →
          (∀ u' : $(I.U), ($(I.UOwn) $bl $mp .full u' ∗ FieldRest) ⊢
            $(I.Own) $bl $mp .full { curM with uc := some u' }) →
          ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.UFlex) $ucFrCanon $bl $mp uInit ∗ FieldRest ∗
            ProstSubCursorOwn $bp $sp $dp $bs rest ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
          $wpA .lengthDelimited $(I.bInStart) [.i64 $mp, .i64 $bp, .i64 (keyVal &&& 7#64),
            .i64 $sp, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
        intro uInit FieldRest hu_init hu_can hpack
        have herr_imp : ∀ e, mergeMessage $(I.umf) wt_f uInit rest 98 = .error e →
            $(I.mf) curM 1#32 wt_f rest 98 = .error e := by
          intro e he; subst hu_init; simp [$(I.mf):term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_imp : ∀ u' rest', mergeMessage $(I.umf) wt_f uInit rest 98 = .ok (u', rest') →
            $(I.mf) curM 1#32 wt_f rest 98 = .ok ({ curM with uc := some u' }, rest') := by
          intro u' rest' hok; subst hu_init; simp [$(I.mf):term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
          (subSc := $(I.usc)) (subF0 := $ucFrCanon) (nextF := ()) (by decide : 2 ≤ 3) hgt hlt_dv hdk
          herr_imp (fun u' rest' hok => ⟨{ curM with uc := some u' }, hok_imp u' rest' hok⟩)
          (fun hcan f' p s hsc => by
            have hnone := hu_can hcan; have hinit_eq : uInit = default := by rw [hu_init, hnone]; rfl
            subst hcan; subst hinit_eq
            rcases hmc : mergeMsgCanon $(I.umf) $(I.usc) wt_f $ucFrTrue default rest 98 with _ | ⟨rf, p0, s0⟩
            · simp [$(I.sc):term, hnone, hmc] at hsc
            · simp [$(I.sc):term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'
              subst hp0 hs0; exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩) hb
        have hspec_u := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
          (sub_message_merge_u_ok ($ucMerge $deps $mp $bp $sp
            ($dp + BitVec.ofNat 64 (($bs).length - rest.length)) $dq $ucFrCanon uInit rest
            curPhys curSlots wt_f (by pm_omega) hsub_can hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth)))
        rw [show ($(v.pl)).atomAddr ($ucAtom).id + 0#64 =
          ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr $ucSym from rfl] at hspec_u
        iStart as [#hctx $(I.haPat) huc hrest hcur hdata hh]
        pm_call_submsg hctx, hspec_u,
          (subMessageMergeV2Spec (fun b p _ u => $(I.UFlex) $ucFrCanon b p u) $(I.UOwn) $(I.umf)
            $(v.heap) $bl wt_f 98 2 $mp $bp $sp $dp $dq uInit $bs rest curPhys curSlots
            (msgPhysNeedU $mode $(I.umf) $(I.usc) ($deps).stepPhys ($deps).errPhys 2 wt_f $ucFrCanon uInit rest 98)
            (msgSlotsNeedU $mode $(I.umf) $(I.usc) ($deps).stepSlots ($deps).errSlots 2 wt_f $ucFrCanon uInit rest 98)
            (($deps).stackNeedU 1 5472)),
          [huc hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by pm_omega, hsub_p, hsub_s⟩ => retU hpostU
        rcases hsub : mergeMessage $(I.umf) wt_f uInit rest 98 with esub | ⟨u', rest'⟩
        · dsimp only; iDestruct hpostU as ⟨%mErrU, %pa', %sa', %hpe, huc', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := $bl) (errPtr := retU) (k := 2)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $(I.hpre) hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
          subst hlin; obtain ⟨hbp, hbs⟩ := hb
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
          have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 2 < 3) hgt hdk hsub (herr_imp esub hsub) hpe.1 hbp
          have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 2 < 3) hgt hdk hsub (herr_imp esub hsub) hpe.2 hbs
          wp_steps; wp_branch hnz
          · iDestruct (hpack mErrU) with [huc' hrest] as hm_err
            iDestruct (Entails.of_eq (uninit_split_8 ($(v.ab) 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            pm144b_norm_err_addrs; wp_steps; wp_jump
            iApply ($outPushA rfl .lengthDelimited { curM with uc := some mErrU } retU _ _ _ _ 2 (by decide)
              pa' sa' e hmm (by pm_omega) (by pm_omega)
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; pm_omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; pm_omega))
            pm144b_norm_err_addrs; iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostU as ⟨%pa', %sa', %hpe, huc', hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $(I.hpre) hgt hlt_dv hdk hsub (hok_imp u' rest' hsub)
            hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · wp_steps; wp_jump
            iDestruct (hpack u') with [huc' hrest] as hm'
            iApply (hih_next { curM with uc := some u' } rest' pa' sa' (by pm_omega) (by pm_omega)
              (by dsimp only at hvec_cur ⊢; pm_omega) hloop' hb'); iFrame
      iStart as [#hctx $(I.haPat) hm hcur hdata hh]
      unfold $(I.Own); iDestruct hm as ⟨%hb_m, huc_v, hrest⟩
      rcases hopt : curM.uc with _ | u0
      · dsimp only [$(I.UOpt):term]; iDestruct huc_v as ⟨%tail, %ht_p, hniche, htail⟩
        iDestruct (ptsToU64_to_raw $mp vecNoneNicheWord) with [hniche] as hniche
        wp_steps; wp_branch hne
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
        · $destructNone:tactic; wp_steps; wp_jump
          iApply (hcall default $(I.restOwn) (by rw [hopt]; rfl) (fun _ => hopt)
            (fun u' => by iStart as [hu hr]; unfold $(I.Own) $(I.UOpt); iSplit; { exact hb_m }; iFrame))
          iFrame; iApply ($ucDef ($mode == .canon) $bl $mp ((tail.drop $ucDrop).take 40)
            ht_p.1 (by simp [ht_p.2])); iFrame
      · have hlin := loopU_step_not_canon hgt hdk (by simp [$(I.sc):term, hopt]) hb
        subst hlin; dsimp only [$(I.UOpt):term]; unfold $(I.UOwn)
        have hop := open_vec0_cap $bl $mp _ _ _ ($(I.UFlex) $ucFrFalse $bl $mp u0) (by
          unfold $(I.UFlexId); simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
          exact Entails.rfl)
        iDestruct (hop) with [huc_v] as ⟨%cap, %R, %hcap_r, hcap_r, hR⟩
        wp_steps; wp_branch hne
        · iDestruct (hcap_r.2) with [hcap_r hR] as huc_fl
          iApply (hcall u0 $(I.restOwn) (by rw [hopt]; rfl) (fun h => nomatch h)
            (fun u' => by iStart as [hu hr]; unfold $(I.Own) $(I.UOpt); iSplit; { exact hb_m }; iFrame))
          iFrame
        · exfalso; rw [add_flags_niche_eq cap hcap_r.1] at hne; cases hne
  )

private meta def mkOuterLoopKey (v : VIds) (I : InfoInl) (m : ModIds) :
    Lean.MacroM (Lean.TSyntax `tactic) := do
  let okA ← v.app m.ok; let err7A ← v.app m.err7; let err6A ← v.app m.err6; let err4A ← v.app m.err4
  let err7cA ← if I.is144 then v.app m.err7c else pure err7A
  let err6cA ← if I.is144 then v.app m.err6c else pure err6A
  let err4cA ← if I.is144 then v.app m.err4c else pure err4A
  let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps
  let u16c := Lean.mkIdent `u16_clean
  let wt6ErrTac ← if I.k == 0 then
      `(tactic| (iDestruct (Entails.of_eq (uninit_48_for_err16 $(I.errBuf))) with [ha48] as [ha8 [ha8b ha32]]
                 pm144b_norm_err_addrs; wp_steps; wp_jump
                 iApply ($err4cA rfl .lengthDelimited curM 3 (by decide)
                   (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
                 rw [length_leBytes64]; pm144b_norm_err_addrs; iFrame))
    else if I.is144 then
      `(tactic| (iDestruct (Entails.of_eq (uninit_48_for_storePair $(I.errBuf))) with [ha48] as [$u16c:ident ha32]
                 pm144b_norm_err_addrs; wp_steps; wp_jump
                 iApply ($err6cA rfl .lengthDelimited curM 3 (by decide)
                   (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
                 rw [length_leBytes64]; pm144b_norm_err_addrs; iFrame))
    else
      `(tactic| (iDestruct (Entails.of_eq (uninit_48_for_err16 $(I.errBuf))) with [ha48] as [ha8 [ha8b ha32]]
                 wp_steps; wp_jump
                 iApply ($err6A rfl .lengthDelimited curM 3 (by decide)
                   (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
                 rw [length_leBytes64]; iFrame))
  let nilFrame ← `(tactic| (iFrame; iApply (ptsTo_nil_intro _); iFrame))
  let errEofOut ← mkErrStoreBr v I false (← `(term| cur))
    (← `(term| $err4cA hlin .lengthDelimited curM 8 (by decide) [] (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| skip)) nilFrame
  let dvCallOut ← mkDvCall v I m (← `(term| cur)) (← `(term| curPhys)) (← `(term| curSlots))
    (← `(term| AutoArm64W1S3Base.loopBudgetU_decode_varint_ok_or_lin hgt hb)) (← `(term| hp_dv)) (← `(term| hs_dv))
    (← `(ident| ret0)) (← `(ident| ret1)) (← `(ident| hpostDv))
  let errHiOut ← mkErrStoreBr v I true (← `(term| rest))
    (← `(term| $err4cA hlin .lengthDelimited curM 4 (by decide) (leBytes64 keyVal) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| skip)) (← `(tactic| iFrame))
  let errTag0Out ← mkErrStoreBr v I false (← `(term| rest))
    (← `(term| $err4cA hlin .lengthDelimited curM 5 (by decide) [] (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem))
    (← `(tactic| skip)) nilFrame
  if I.isDir then `(tactic| (
      have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le $deps hgt hb
      iStart as [#hctx $(I.haPat) hmsg hcur hdata hh]
      pm_loop_key_cascade $bp, $sp, $dp, $bs, rest0, len, cur, ($(v.ab) 0 + 16#64),
        [hctx ha48 hmsg hcur hdata hh], $(I.hpre), hdv0, hr0_sub, hr0_le, hlen_le,
        hcur_lt64, hlim_lt64, hloop_eq, hb,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok $deps $bp $sp $dp $dq $bs cur curPhys curSlots (by pm_omega)
              (AutoArm64W1S3Base.loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
          rw [show ($(v.pl)).atomAddr decodeVarintAtom.id + 0#64 = ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr 3 from rfl] at h; exact h),
        (subDecodeVarintV2Spec $(v.heap) $bl $bp $sp $dp $dq $bs cur curPhys curSlots ($deps).varintPhys ($deps).varintSlots ($deps).varintStack),
        (hdv_b ‹_›).1, (hdv_b ‹_›).2, flexToOwn := Entails.rfl,
        okRet := (fun hmm hpa hsa => $okA curM cur curPhys curSlots hmm hpa hsa),
        errRet := (fun hlin bp pa sa e hmm hpa hsa => $err7cA hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => $err4cA hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
        => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk))
  else `(tactic| (
      iStart as [#hctx $(I.haPat) hmsg hcur hdata hh]
      pm_step_subcur $bp, $sp, $dp, $bs, cur, hcur
      wp_branch hls
      · have hle_lim := pm_ofNat_le_of_ls hcur_lt64 hlim_lt64 hls
        wp_steps; wp_branch hne
        · have hne_lim := pm_ofNat_ne_of_subPState hcur_lt64 hlim_lt64 hne
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_eof $(I.hpre) hdv0 hlen_le hle_lim hne_lim hloop_eq hb
          $errEofOut:tactic
        · have heq_lim := pm_ofNat_eq_of_subPState hcur_lt64 hlim_lt64 hne
          have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok $(I.hpre) hdv0 hlen_le heq_lim hloop_eq hb
          iDestruct (prostSubCursorOwn_finish_ok $bp $sp $dp $bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim) with [hcur] as [%hfin hbuf_end]
          rw [← hfin] at hmm ⊢; iApply ($okA curM cur curPhys curSlots hmm hpa_ok hsa_ok); iFrame
      have hgt := pm_ofNat_gt_of_ls hcur_lt64 hlim_lt64 hls
      have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le $deps hgt hb
      $dvCallOut:tactic
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk $(I.hpre) hdv0 hlen_le hgt
          (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
        wp_steps; wp_branch hbit
        · iApply ($err7cA hlin .lengthDelimited curM ret1 0 (by decide) pa' sa' e hmm (by pm_omega) (by pm_omega)); iFrame
        · exfalso; simp [hpe.1] at hbit
      dsimp only; iDestruct hpostDv as ⟨%hpok, hcur, hdata, hh⟩
      have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
      wp_steps; wp_branch hbit
      · exfalso; simp [hpok.1] at hbit
      rw [hpok.2]; wp_steps; wp_branch hhi
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $(I.hpre) hdv0 hlen_le hgt
          (decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)) hloop_eq hb
        $errHiOut:tactic
      have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
      wp_steps; wp_branch hwt6
      · have hwt_ge : 6 ≤ (keyVal &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyVal &&& 7#64) := by simpa using hwt6
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $(I.hpre) hdv0 hlen_le hgt
          (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by pm_omega)) hloop_eq hb
        subst hlin; iMod (forget_subCursor_v2 $bp $sp $dp $bs rest) with [hcur] as [hbp' hsp']; $wt6ErrTac:tactic
      have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyVal &&& 7#64)) := by simpa using hwt6
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyVal &&& 7#64).toNat) at hcs; pm_omega
      wp_steps; wp_branch htag0
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $(I.hpre) hdv0 hlen_le hgt
          (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)) hloop_eq hb
        $errTag0Out:tactic
      have htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0
      obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0))

private meta def mkOuterCmd (v : VIds) (I : InfoInl) (m : ModIds)
    (machCFG hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let wpA ← v.appT m.wp; let oihA ← v.appT m.outerIH
  let err7A ← v.app m.err7
  let err7cA ← if I.is144 then v.app m.err7c else pure err7A
  let outTag1A ← v.app m.outTag1; let outPoly1A ← v.app m.outPoly1; let outPoly2A ← v.app m.outPoly2
  let mp := v.msgPtr; let bl := v.block; let bp := v.bufPtrPtr; let sp := v.slicePtr
  let dp := v.dataPtr; let dq := v.dq; let bs := v.bs; let deps := v.deps; let mode := v.mode
  let hasPe := I.k == 0 || I.k == 1 || I.k == 2 || I.k == 6 || I.k == 7 || I.k == 10
  let hasPd := I.k == 0 || I.k == 3 || I.k == 5 || I.k == 8 || I.k == 9 || I.k == 10
  let isUcA := I.k < 9
  let ucAtom ← if isUcA then `(ident| mergeUnchunkedEkSentCt1ReceivedAtom)
               else `(ident| mergeUnchunkedCt1SentAtom)
  let ucOffs ← if isUcA then `(ident| unchunkedEkSentCt1ReceivedCallOffs)
               else `(ident| unchunkedCt1SentCallOffs)
  let codeUcTy ← if I.isDir then `(term| $(v.ctx) ⊢ CodeAtomLoaded $ucAtom $(v.pl)) else `(term| True)
  let venUcTy ← if I.isDir then `(term| AtomNoVeneers $(v.pl) ($ucAtom).id $ucOffs) else `(term| True)
  let codePeTy ← if hasPe then `(term| $(v.ctx) ⊢ CodeAtomLoaded mergePolyEncoderAtom $(v.pl))
                 else `(term| True)
  let venPeTy ← if hasPe then `(term| AtomNoVeneers $(v.pl) mergePolyEncoderAtom.id polyEncoderCallOffs)
                else `(term| True)
  let codePdTy ← if hasPd then `(term| $(v.ctx) ⊢ CodeAtomLoaded mergePolyDecoderAtom $(v.pl))
                 else `(term| True)
  let venPdTy ← if hasPd then `(term| AtomNoVeneers $(v.pl) mergePolyDecoderAtom.id polyDecoderCallOffs)
                else `(term| True)
  let growTy ← if I.hasPoly then
      `(term| $mode = .linear → 1081344 ≤ ($deps).growVecPhys ∧ 36 ≤ ($deps).growVecSlots)
    else `(term| True)
  let wtArgSkip ← if I.k == 0 || I.isDir then `(term| hwt_tr8.symm) else `(term| pm_wt_tr32_tr8 _ hwt_tr8)
  let hvecSkipArg ← if I.k == 4 then `(term| trivial)
                    else `(term| by (try dsimp only at hvec_cur ⊢); pm_omega)
  let mkSkip (extraNes : List Lean.Ident) (useEq : Bool) : Lean.MacroM (Lean.TSyntax `tactic) := do
    let ht1Ne ← `(ident| ht1_ne)
    let neArr : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) ←
      (ht1Ne :: extraNes).toArray.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:ident)
    let notCan ← `(term| by simp [$(I.sc):term, beq_iff_eq, $neArr,*])
    let stepErrT ← `(term| fun (esk : DecodeErr)
        (hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 = .error esk) =>
        (by simp [$(I.mf):term, beq_iff_eq, $neArr,*, hsk, Bind.bind, Except.bind] :
          $(I.mf) curM (keyVal.truncate 32 >>> 3) wt_f rest 98 = .error esk))
    let stepOkT ← `(term| fun (rest' : List (BitVec 8))
        (hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 = .ok rest') =>
        (by simp [$(I.mf):term, beq_iff_eq, $neArr,*, hsk, Bind.bind, Except.bind] :
          $(I.mf) curM (keyVal.truncate 32 >>> 3) wt_f rest 98 = .ok (curM, rest')))
    let skSpec ← `(term| subSkipFieldV2Spec $(v.heap) $bl wt_f (keyVal.truncate 32 >>> 3) 98 $bp $sp $dp $dq $bs rest
      curPhys curSlots ($deps).skipPhys ($deps).skipSlots ($deps).skipStack)
    let skPre ← `(term| ⟨$wtArgSkip, pm_tag_trunc32_zext64 _, rfl, rfl, by pm_omega, by pm_omega, by pm_omega⟩)
    let skErr ← `(term| fun hlin bptr pa sa e hmm hpa hsa => $err7cA hlin .lengthDelimited curM bptr 1 (by decide) pa sa e hmm hpa hsa)
    let skipMac ← if useEq then
        `(tactic| pm_skip_arm_eq hctx, hspec_sk, ($skSpec), [hmsg hcur hdata hh], $skPre,
          (), curM, $(I.hpre), hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
          flexToOwn := Entails.rfl, stepErr := ($stepErrT), stepOk := ($stepOkT), errRet := ($skErr) => rest' hlt_sk hloop' hb')
      else
        `(tactic| pm_skip_arm_ne hctx, hspec_sk, ($skSpec), [hmsg hcur hdata hh], $skPre,
          (), curM, $(I.hpre), hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
          flexToOwn := Entails.rfl, stepErr := ($stepErrT), stepOk := ($stepOkT), errRet := ($skErr) => rest' hlt_sk hloop' hb')
    let chkSk ← mkChkCall v m machCFG hints (← `(ident| hchk_sk)) (Lean.Syntax.mkNumLit "2") 4 1
      (← `(term| ($deps).skipStack)) (← mkBaseStkPf m hints)
    `(tactic| (
      have hlin := loopU_step_not_canon hgt hdk ($notCan) hb
      subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      $chkSk:tactic
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok $deps rfl wt_f (keyVal.truncate 32 >>> 3) 98 $bp $sp $dp $dq $bs rest curPhys curSlots (by pm_omega)))
      rw [show ($(v.pl)).atomAddr skipFieldAtom.id + 0#64 = ($(m.cfg) $(v.pl) ($(m.mcs) $deps)).symAddr 2 from rfl] at hspec_sk
      $skipMac:tactic
      iApply (hih_next curM rest' curPhys curSlots (by pm_omega) (by pm_omega) $hvecSkipArg hloop' hb'); iFrame))
  let rotIfKu ← if I.k == 4 then `(tactic| rotate_left) else `(tactic| skip)
  let ht2Ne ← `(ident| ht2_ne); let ht3Ne ← `(ident| ht3_ne)
  let mkPolyCall (fn sc sv : Lean.TSyntax `term) (heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (
      iApply ($fn rest0 len hbs_max hgrow_min $sc $sv hdv0 hr0_le hlen_le curM cur rest curPhys curSlots
        keyVal wt_f hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← $heq:ident]) hloop_eq hb hih_next)
      iFrame))
  let outerRestTac ← if I.k == 4 then mkSkip [] false
    else if I.k == 0 || I.k == 10 then do
      let sk3 ← mkSkip [ht2Ne, ht3Ne] (I.k == 0)
      let cP1 ← mkPolyCall outPoly1A (← `(term| hcode_pe)) (← `(term| hven_pe)) (← `(ident| ht2_eq))
      let cP2 ← mkPolyCall outPoly2A (← `(term| hcode_pd)) (← `(term| hven_pd)) (← `(ident| ht3_eq))
      `(tactic| (
        wp_steps; wp_branch ht2
        · have ht2_eq : keyVal.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using ht2); $cP1:tactic
        · have $ht2Ne:ident : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using ht2)
          wp_steps; wp_branch ht3
          · have $ht3Ne:ident : keyVal.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using ht3); $sk3:tactic
          · have ht3_eq : keyVal.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa using ht3); $cP2:tactic))
    else do
      let sk2 ← mkSkip [ht2Ne] (!I.isDir)
      let tag2BV ← if I.k == 8 then `(term| 3#32) else `(term| 2#32)
      let sc ← if hasPe then `(term| hcode_pe) else `(term| hcode_pd)
      let sv ← if hasPe then `(term| hven_pe) else `(term| hven_pd)
      let cP1 ← mkPolyCall outPoly1A sc sv (← `(ident| ht2_eq))
      `(tactic| (
        wp_steps; wp_branch ht2
        · have $ht2Ne:ident : keyVal.truncate 32 >>> 3 ≠ $tag2BV := pm_tag_ne (by simpa using ht2); $sk2:tactic
        · have ht2_eq : keyVal.truncate 32 >>> 3 = $tag2BV := pm_tag_eq (by simpa using ht2); $cP1:tactic))
  let tag1Apply ← if I.isDir then
      `(tactic| (
        iApply ($outTag1A rest0 len hbs_max hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth
          hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f hcur_le hvec_cur hgt hlt_dv
          hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih_next)
        iFrame))
    else
      `(tactic| (
        iApply ($outTag1A rest0 len hab0 hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le
          curM cur rest curPhys curSlots keyVal wt_f hcur_le hvec_cur hgt hlt_dv hwt_tr8 hwt_lt
          (by rwa [← ht1_eq]) hloop_eq hb hih_next)
        iFrame))
  let bndTac ← mkBoundsTac deps; let dvChk ← mkDvChk v I m machCFG hints
  let loopKeyTac ← mkOuterLoopKey v I m
  `(
    private theorem $(m.outerLoop) (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hab0 : $(I.hab0Ty)) (hbs_max : ($bs).length ≤ ($deps).maxWireLen)
        (hgrow_min : $growTy) (hcode_uc : $codeUcTy) (hcode_pe : $codePeTy) (hcode_pd : $codePdTy)
        (hcode_auth : $(v.ctx) ⊢ CodeAtomLoaded mergeAuthenticatorAtom $(v.pl))
        (h_ro_cst8_48 : $(v.ctx) ⊢ RODataAtomLoaded cst8_off48Atom $(v.pl))
        (hven_uc : $venUcTy) (hven_pe : $venPeTy) (hven_pd : $venPdTy)
        (hven_auth : AtomNoVeneers $(v.pl) mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint $bs = .ok (len, rest0))
        (hr0_sub : rest0 = ($bs).drop (($bs).length - rest0.length))
        (hr0_le : rest0.length ≤ ($bs).length) (hlen_le : len.toNat ≤ rest0.length)
        (fuel : Nat) (curM : $(I.M)) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
        (hfuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ rest0.length)
        (hvec_cur : $(I.vecOk) curM cur.length ($deps).maxVecCap)
        (hloop_eq : mergeLoopBin $(I.mf) (rest0.length - (rest0.length - len.toNat)) $(v.msg) rest0
            (rest0.length - len.toNat) 98 =
          mergeLoopBin $(I.mf) (cur.length - (rest0.length - len.toNat)) curM cur
            (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU $mode $(I.mf) $(I.sc) ($deps).stepPhys ($deps).errPhys
          ($deps).stepSlots ($deps).errSlots 3 $(v.physAvail) $(v.slotsAvail) ()
          $(v.msg) $bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots) :
        ($(v.ctx) ∗ $(I.preSlot) ∗ $(I.Own) $bl $mp .full curM ∗
          ProstSubCursorOwn $bp $sp $dp $bs cur ∗ ptsTo $dp $dq $bs ∗ $(v.heap) curPhys curSlots) ⊢
        $wpA .lengthDelimited $(I.bOutLoop) $(I.bOutLoopArgs) := by
      $bndTac:tactic; $dvChk:tactic
      revert curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb
      refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hvec_cur
          hloop_eq hb => ?_
      have hcur_lt64 : cur.length < 2 ^ 64 := by pm_omega
      have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by pm_omega
      have hih_next : $oihA rest0 len cur :=
        fun nm nc np ns hlt hle => ih nc.length (by pm_omega) nm nc np ns (Nat.le_refl _) hle
      $loopKeyTac:tactic
      wp_steps; wp_branch ht1
      $rotIfKu:tactic
      · have ht1_eq : keyVal.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using ht1)
        $tag1Apply:tactic
      · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using ht1)
        $outerRestTac:tactic
  )

private meta def mkTopCmd (I : InfoInl) (m : ModIds)
    (topName machCFG hints ir decomp atom callOffs : Lean.Ident) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let hasPe := I.k == 0 || I.k == 1 || I.k == 2 || I.k == 6 || I.k == 7 || I.k == 10
  let hasPd := I.k == 0 || I.k == 3 || I.k == 5 || I.k == 8 || I.k == 9 || I.k == 10
  let isUcA := I.k < 9
  let ucAtom ← if isUcA then `(ident| mergeUnchunkedEkSentCt1ReceivedAtom)
               else `(ident| mergeUnchunkedCt1SentAtom)
  let ucOffs ← if isUcA then `(ident| unchunkedEkSentCt1ReceivedCallOffs)
               else `(ident| unchunkedCt1SentCallOffs)
  let roCst16Atom ← match I.k with
    | 0 => `(ident| cst16_off10Atom) | 1 => `(ident| cst16_off70Atom)
    | 2 => `(ident| cst16_off30Atom) | 3 => `(ident| cst16_off40Atom)
    | 7 => `(ident| cst16_off20Atom) | 8 => `(ident| cst16_off60Atom)
    | 9 => `(ident| cst16_off50Atom) | _ => `(ident| cst16_off0Atom)
  let roSym := Lean.Syntax.mkNumLit (match I.k with | 0 => "8" | 1 | 2 | 3 | 10 => "7" | _ => "6")
  let vecMaxTy ← match I.k with
    | 0  => `(term| Nat.max (optEncMax msg.sendingEk) (optDecMax msg.receivingCt1) + bs.length ≤ deps.maxVecCap)
    | 10 => `(term| Nat.max (optEncMax msg.sendingCt1) (optDecMax msg.receivingEk) + bs.length ≤ deps.maxVecCap)
    | _  =>
      let (fn, fld) := match I.k with
        | 1 => (`optEncMax, `sendingCt1) | 2 => (`optEncMax, `sendingHdr) | 3 => (`optDecMax, `receivingEk)
        | 5 => (`optDecMax, `receivingHdr) | 6 => (`optEncMax, `sendingCt2) | 7 => (`optEncMax, `sendingEk)
        | 8 => (`optDecMax, `receivingCt2) | _ => (`optDecMax, `receivingEk)
      `(term| $(Lean.mkIdent fn) msg.$(Lean.mkIdent fld) + bs.length ≤ deps.maxVecCap)
  let abiRet ← `(term|
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) →
    AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
      (prostMessageMergeUnifiedSpec $(I.Own) $(I.Own) $(I.mf) heap block wt 99 3
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode $(I.mf) $(I.sc) deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode $(I.mf) $(I.sc) deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)))
  let mut topSig := abiRet
  if hasPd then topSig ← `(term| (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) → $topSig)
  if hasPe then topSig ← `(term| (hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) → $topSig)
  if I.isDir then topSig ← `(term| (hven_uc : AtomNoVeneers pl ($ucAtom).id $ucOffs) → $topSig)
  topSig ← `(term| (hven : AtomNoVeneers pl ($atom).id $callOffs) → $topSig)
  topSig ← `(term| (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl) → $topSig)
  if I.is144 then topSig ← `(term| (h_ro_cst16 : ctx ⊢ RODataAtomLoaded $roCst16Atom pl) → $topSig)
  topSig ← `(term| (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) → $topSig)
  if hasPd then topSig ← `(term| (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl) → $topSig)
  if hasPe then topSig ← `(term| (hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl) → $topSig)
  if I.isDir then topSig ← `(term| (hcode_uc : ctx ⊢ CodeAtomLoaded $ucAtom pl) → $topSig)
  topSig ← `(term| (hcan : mode = .canon → (mergeMsgCanon $(I.mf) $(I.sc) wt () msg bs 99).isSome = true) →
    (hcode : ctx ⊢ CodeAtomLoaded $atom pl) → $topSig)
  if I.hasPoly then
    topSig ← `(term| (hvec_max : $vecMaxTy) →
      (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) → $topSig)
  let mut iIds : Array Lean.Ident := #[]
  if I.hasPoly then iIds := iIds ++ #[← `(ident| hvec_max), ← `(ident| hgrow_min)]
  iIds := iIds ++ #[← `(ident| hcan), ← `(ident| hcode)]
  if I.isDir then iIds := iIds.push (← `(ident| hcode_uc))
  if hasPe then iIds := iIds.push (← `(ident| hcode_pe))
  if hasPd then iIds := iIds.push (← `(ident| hcode_pd))
  iIds := iIds.push (← `(ident| hcode_auth))
  if I.is144 then iIds := iIds.push (← `(ident| h_ro_cst16))
  iIds := iIds ++ #[← `(ident| h_ro_cst8_48), ← `(ident| hven)]
  if I.isDir then iIds := iIds.push (← `(ident| hven_uc))
  if hasPe then iIds := iIds.push (← `(ident| hven_pe))
  if hasPd then iIds := iIds.push (← `(ident| hven_pd))
  iIds := iIds.push (← `(ident| hven_auth))
  let introTerms : Array (Lean.TSyntax `term) := iIds.map (fun x => ⟨x.raw⟩)
  let introTop ← `(tactic| intro $introTerms*)
  let argGrow ← if I.hasPoly then `(term| hgrow_min) else `(term| trivial)
  let argCodeUc ← if I.isDir then `(term| hcode_uc) else `(term| trivial)
  let argVenUc ← if I.isDir then `(term| hven_uc) else `(term| trivial)
  let argCodePe ← if hasPe then `(term| hcode_pe) else `(term| trivial)
  let argVenPe ← if hasPe then `(term| hven_pe) else `(term| trivial)
  let argCodePd ← if hasPd then `(term| hcode_pd) else `(term| trivial)
  let argVenPd ← if hasPd then `(term| hven_pd) else `(term| trivial)
  let hvecInit ← if I.k == 4 then `(term| trivial) else `(term| by (try dsimp only at hvec_max ⊢); pm_omega)
  let topStart ← if I.is144 then
      `(tactic| (iStart as [#hctx ha64 hmsg hbuf hdata hh]
                 iDestruct (Entails.of_eq (uninit_split_at (ab 0) 16 48 (by decide))) with [ha64] as [ha16 ha48]))
    else `(tactic| iStart as [#hctx ha48 hmsg hbuf hdata hh])
  let topEntryErr ← if I.is144 then `(term| ab 0 + 16#64) else `(term| ab 0)
  let dvSymE := if I.isDir then Lean.Syntax.mkNumLit "3" else I.symDv
  let dvSpecPf ← `(term| by
    have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
    rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($(m.cfg) pl ($(m.mcs) deps)).symAddr $dvSymE from rfl] at h; exact h)
  let dvV2E ← `(term| subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail
    deps.varintPhys deps.varintSlots deps.varintStack)
  let errRetE ← `(term| fun hlin bp pa sa e hmm hpa hsa =>
    $(m.err7) deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      hlin .lengthDelimited msg bp 1 (by decide) pa sa e hmm hpa hsa)
  let errStoreE ← `(term| fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
    $(m.err4) deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
      hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
  let entryTac ← if I.isDir then `(tactic|
      pm_entry_styleA $(I.mf), msg, 99, 98, bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, (ab 0 + 16#64),
        [hctx ha48 hmsg hbuf hdata hh], $(I.hpre), hcan, hphys, hslots, deps, ($dvSpecPf), ($dvV2E),
        flexToOwn := Entails.rfl, errRet := ($errRetE), errStore := ($errStoreE)
        => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur)
    else `(tactic|
      pm_entry_styleB $(I.mf), msg, 99, 98, bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, $topEntryErr,
        [hctx ha48 hmsg hbuf hdata hh], $(I.hpre), hcan, hphys, hslots, deps, ($dvSpecPf), ($dvV2E),
        flexToOwn := Entails.rfl, errRet := ($errRetE), errStore := ($errStoreE),
        errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
          $(m.err6) deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
        => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur)
  let topPostEntry ← if I.is144 then
      `(tactic| (
        have hro16 := Entails.trans h_ro_cst16 (ro_cst16_ptsTo $roCst16Atom pl)
        rw [show pl.atomAddr ($roCst16Atom).id + 0#64 =
          ($(m.cfg) pl ($(m.mcs) deps)).symAddr $roSym from rfl] at hro16
        dsimp only [$(m.cfg):term, CallCfg.ofFn, VDec.V2.symAddrOfSigs] at hro16
        iDestruct (hro16) with [#hctx] as #hro16_p
        wp_steps; wp_jump
        iDestruct (Entails.of_eq (by rw [AtomSep.word128OfBytesLE_leBytes128] :
          ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) =
          ptsTo (ab 0) .full (leBytes128 cst16Word))) with [ha16] as hc16))
    else `(tactic| (wp_steps; wp_jump))
  `(
    public theorem $topName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $(I.M)) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
        (hbs_max : bs.length ≤ deps.maxWireLen) : $topSig := by
      $introTop:tactic
      have hmax_lt := deps.h_maxWireLen_lt
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hstk := deps.baseCalleeStack_bounds
      have hframe : ($hints).layout.frameSize < deps.stackNeedU 2 5600 := by
        cases mode <;> dsimp only [$hints:term, SpqrProtoCodecDepsU.stackNeedU,
          SpqrProtoCodecDepsU.levelStackNeed] <;> pm_omega
      have hchkShape : VDec.V2.checkFnCallSpecShape $machCFG $hints $ir
          (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by
        dsimp only [CallSig.c]; decide
      refine liftFn_prostMerge_abiCallOk $atom $machCFG $hints $ir $callOffs $(I.allocaSz)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hcode := hcode) (hven_no := hven) (hdec := $decomp) (hframe := hframe)
        (hchkShape := hchkShape) (hbody := ?_)
      intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
      have hchk_dv : ($(m.cfg) pl ($(m.mcs) deps)).checkCall (some $(I.symDv)) 1 2
          (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($(m.mcs) deps) $(I.symDv) 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 $(I.frameSz) (by decide) (by decide))
      $topStart:tactic
      $entryTac:tactic
      $topPostEntry:tactic
      iApply ($(m.outerLoop) deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
        rest0 len hab0 hbs_max $argGrow $argCodeUc $argCodePe $argCodePd hcode_auth h_ro_cst8_48
        $argVenUc $argVenPe $argVenPd hven_auth hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
        rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) $hvecInit rfl hb0)
      iFrame
  )

set_option linter.unusedVariables false in
local macro "def_v2_inl_variant"
    kind:num pfx:ident topName:ident
    machCFG:ident hints:ident ir:ident decomp:ident atom:ident callOffs:ident : command => do
  let k := kind.getNat
  let v := mkVIds
  let I ← mkInfoInl v k
  let m := mkModIds pfx.getId.toString
  let secCmd ← `(section)
  let varCmd ← `(
    variable {$(v.onExit) : ProcessOutcome → Prop} {$(v.pl) : LinkPlacement}
      {$(v.ctx) : SepProp} [SepPersistent $(v.ctx)] {$(v.mode) : BudgetMode}
      {$(v.heap) : Nat → Nat → SepProp} {$(v.block) : BitVec 64 → Nat → SepProp}
      ($(v.deps) : SpqrProtoCodecDepsU $(v.onExit) $(v.pl) $(v.ctx) $(v.mode) $(v.heap) $(v.block))
      ($(v.msgPtr) $(v.bufPtrPtr) $(v.slicePtr) $(v.dataPtr) : BitVec 64) ($(v.dq) : Dfrac)
      ($(v.msg) : $(I.M)) ($(v.bs) : List (BitVec 8)) ($(v.physAvail) $(v.slotsAvail) : Nat)
      ($(v.ab) : AllocaId → BitVec 64) ($(v.tailPost) : List Val → SepProp)
  )
  let endCmd ← `(end)
  let baseCmds := (← mkAbbrevCmds v I m machCFG hints ir) ++
    (← mkOutExitCmds v I m machCFG hints) ++ (← mkPushExitCmds v I m machCFG hints)
  let polyCmds : Array (Lean.TSyntax `command) ← match k with
    | 0 => pure #[← mkPolyCmd v I m 0 m.outPoly1 machCFG hints,
                  ← mkPolyCmd v I m 1 m.outPoly2 machCFG hints]
    | 1 => pure #[← mkPolyCmd v I m 2 m.outPoly1 machCFG hints]
    | 2 => pure #[← mkPolyCmd v I m 3 m.outPoly1 machCFG hints]
    | 3 => pure #[← mkPolyCmd v I m 4 m.outPoly1 machCFG hints]
    | 5 => pure #[← mkPolyCmd v I m 5 m.outPoly1 machCFG hints]
    | 6 => pure #[← mkPolyCmd v I m 6 m.outPoly1 machCFG hints]
    | 7 => pure #[← mkPolyCmd v I m 7 m.outPoly1 machCFG hints]
    | 8 => pure #[← mkPolyCmd v I m 8 m.outPoly1 machCFG hints]
    | 9 => pure #[← mkPolyCmd v I m 9 m.outPoly1 machCFG hints]
    | 10 => pure #[← mkPolyCmd v I m 10 m.outPoly1 machCFG hints,
                   ← mkPolyCmd v I m 11 m.outPoly2 machCFG hints]
    | _ => pure #[]
  let outLoopCmd ← mkOuterCmd v I m machCFG hints
  let topCmd ← mkTopCmd I m topName machCFG hints ir decomp atom callOffs
  if I.isDir then
    let dirUcCmd ← mkDirUcCmd v I m machCFG hints
    let allCmds : Array (Lean.TSyntax `command) :=
      #[secCmd, varCmd] ++ baseCmds ++ polyCmds ++ #[dirUcCmd, outLoopCmd, endCmd, topCmd]
    return ⟨Lean.mkNullNode (allCmds.map (·.raw))⟩
  let inEpCmd ← mkInEpochCmd v I m machCFG hints
  let inAuCmd ← mkInAuthCmd v I m machCFG hints
  let inBytesCmds : Array (Lean.TSyntax `command) ← match k with
    | 0 => pure #[← mkInBytesCmd v I m 0 m.inB1 machCFG hints]
    | 1 => pure #[← mkInBytesCmd v I m 1 m.inB1 machCFG hints,
                  ← mkInBytesCmd v I m 2 m.inB2 machCFG hints,
                  ← mkInBytesCmd v I m 3 m.inB3 machCFG hints]
    | 2 => pure #[← mkInBytesCmd v I m 4 m.inB1 machCFG hints,
                  ← mkInBytesCmd v I m 5 m.inB2 machCFG hints]
    | 3 => pure #[← mkInBytesCmd v I m 6 m.inB1 machCFG hints]
    | _ => pure #[]
  let inLoopCmd ← mkInnerCmd v I m machCFG hints
  let outT1Cmd ← mkOutTag1Cmd v I m machCFG hints
  let bs := v.bs; let deps := v.deps; let mode := v.mode; let mp := v.msgPtr
  let iihA ← v.app m.inIH
  let inVarCmd ← `(
    variable (rest0 : List (BitVec 8)) (len : BitVec 64)
      (hbs_max : ($bs).length ≤ ($deps).maxWireLen)
      (hdv0 : decodeVarint $bs = .ok (len, rest0))
      (hr0_le : rest0.length ≤ ($bs).length) (hlen_le : len.toNat ≤ rest0.length)
      (curM : $(I.M)) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
      (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
      (hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
      (hloop_eq : mergeLoopBin $(I.mf) (rest0.length - (rest0.length - len.toNat)) $(v.msg) rest0
          (rest0.length - len.toNat) 98 =
        mergeLoopBin $(I.mf) (cur.length - (rest0.length - len.toNat)) curM cur
          (rest0.length - len.toNat) 98)
      (hb : LoopBudgetU $mode $(I.mf) $(I.sc) ($deps).stepPhys ($deps).errPhys
        ($deps).stepSlots ($deps).errSlots 3 $(v.physAvail) $(v.slotsAvail) ()
        $(v.msg) $bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
      (f0 : $(I.F)) (u0 : $(I.U)) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
      (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
      (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
      (hlen_in : innerLen.toNat ≤ innerRest0.length)
      (herr_out : ∀ e, mergeMessage $(I.umf) .lengthDelimited u0 rest 98 = .error e →
        $(I.mf) curM 1#32 .lengthDelimited rest 98 = .error e)
      (hout_split : ∀ nextM rest', $(I.mf) curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
        ∃ uFin, mergeMessage $(I.umf) .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
      (hb_m : ($mp).toNat + $(I.szM) ≤ 2 ^ 64)
  )
  let inIncCmd ← `(
    include rest0 len hbs_max hdv0 hr0_le hlen_le curM cur rest curPhys curSlots hcur_le hgt
      hdk1 hloop_eq hb f0 u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in
      herr_out hout_split hb_m
  )
  let stepVarCmd ← `(
    variable (curF : $(I.F)) (curU : $(I.U)) (cur_in rest_in : List (BitVec 8))
      (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
      (hcur_in_le : cur_in.length ≤ innerRest0.length)
      (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
      (hlt_dvk : rest_in.length < cur_in.length)
      (hr_in_sub_bs : rest_in = ($bs).drop (($bs).length - rest_in.length))
      (hwt_in_tr8 : wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8)
      (hloop_in : mergeLoopBin $(I.umf) (innerRest0.length - (innerRest0.length - innerLen.toNat))
          u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
        mergeLoopBin $(I.umf) (cur_in.length - (innerRest0.length - innerLen.toNat))
          curU cur_in (innerRest0.length - innerLen.toNat) 97)
      (hb_in : InnerBudgetU $mode $(I.umf) $(I.usc) ($deps).stepPhys ($deps).stepSlots
        curPhys curSlots f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97
        curF curU cur_in pa_in sa_in)
      (ihIn : $iihA rest0 len curM curPhys curSlots f0 u0 innerLen innerRest0 cur_in)
  )
  let stepIncCmd ← `(
    include curF curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le hgt_in hlt_dvk
      hr_in_sub_bs hwt_in_tr8 hloop_in hb_in ihIn
  )
  let allCmds : Array (Lean.TSyntax `command) :=
    #[secCmd, varCmd] ++ baseCmds ++ polyCmds ++
      #[secCmd, inVarCmd, inIncCmd, secCmd, stepVarCmd, stepIncCmd, inEpCmd, inAuCmd] ++
      inBytesCmds ++ #[endCmd, inLoopCmd, endCmd, outT1Cmd, outLoopCmd, endCmd, topCmd]
  pure ⟨Lean.mkNullNode (allCmds.map (·.raw))⟩

/-! ## 3. Variant Instantiations (`HS`, `ERCS`, `KS`, `HR`, `KU`, `NHR`, `C2S`) -/

def_v2_inl_variant 0 hs merge_chunked_header_sent_unified_atom_ok
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints spqrMergeChHdrSentIR
  spqrMergeChHdrSent_decompiled mergeChunkedHeaderSentAtom chunkedHeaderSentCallOffs

def_v2_inl_variant 1 ercs merge_chunked_ek_received_ct1_sampled_unified_atom_ok
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints spqrMergeChEkRecvCt1SampIR
  spqrMergeChEkRecvCt1Samp_decompiled mergeChunkedEkRecvCt1SampledAtom chunkedEkRecvCt1SampledCallOffs

def_v2_inl_variant 2 ks merge_chunked_keys_sampled_unified_atom_ok
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints spqrMergeChKeysSampIR
  spqrMergeChKeysSamp_decompiled mergeChunkedKeysSampledAtom chunkedKeysSampledCallOffs

def_v2_inl_variant 3 hr merge_chunked_header_received_unified_atom_ok
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints spqrMergeChHdrRecvIR
  spqrMergeChHdrRecv_decompiled mergeChunkedHeaderReceivedAtom chunkedHeaderReceivedCallOffs

def_v2_inl_variant 4 ku merge_chunked_keys_unsampled_unified_atom_ok
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints spqrMergeChKeysUnsampIR
  spqrMergeChKeysUnsamp_decompiled mergeChunkedKeysUnsampledAtom chunkedKeysUnsampledCallOffs

def_v2_inl_variant 5 nhr merge_chunked_no_header_received_unified_atom_ok
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints spqrMergeChNoHdrRecvIR
  spqrMergeChNoHdrRecv_decompiled mergeChunkedNoHeaderReceivedAtom chunkedNoHeaderReceivedCallOffs

def_v2_inl_variant 6 c2s merge_chunked_ct2_sampled_unified_atom_ok
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints spqrMergeChCt2SampIR
  spqrMergeChCt2Samp_decompiled mergeChunkedCt2SampledAtom chunkedCt2SampledCallOffs

def_v2_inl_variant 7 cr merge_chunked_ct1_received_unified_atom_ok
  spqrMergeChCt1RecvMachCFG spqrMergeChCt1RecvHints spqrMergeChCt1RecvIR
  spqrMergeChCt1Recv_decompiled mergeChunkedCt1ReceivedAtom chunkedCt1ReceivedCallOffs

def_v2_inl_variant 8 escr merge_chunked_ek_sent_ct1_received_unified_atom_ok
  spqrMergeChEkSentCt1RecvMachCFG spqrMergeChEkSentCt1RecvHints spqrMergeChEkSentCt1RecvIR
  spqrMergeChEkSentCt1Recv_decompiled mergeChunkedEkSentCt1ReceivedAtom chunkedEkSentCt1ReceivedCallOffs

def_v2_inl_variant 9 ca merge_chunked_ct1_acknowledged_unified_atom_ok
  spqrMergeChCt1AckMachCFG spqrMergeChCt1AckHints spqrMergeChCt1AckIR
  spqrMergeChCt1Ack_decompiled mergeChunkedCt1AcknowledgedAtom chunkedCt1AcknowledgedCallOffs

def_v2_inl_variant 10 cs merge_chunked_ct1_sampled_unified_atom_ok
  spqrMergeChCt1SampMachCFG spqrMergeChCt1SampHints spqrMergeChCt1SampIR
  spqrMergeChCt1Samp_decompiled mergeChunkedCt1SampledAtom chunkedCt1SampledCallOffs

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined144A
