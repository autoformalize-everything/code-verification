/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec  -- proof-setup: allow-public-import dfQueryFit and DslRedWFit appear in exported theorems
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGEvalHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt

/-!
# Semantic `DslRedWFit` Answer-Fit for `B_cka`, `B_prng`, `B_cka_u`, `B_prng_u` (`OuterDFReachWFSem`)

**Not trusted.** Proves semantic `DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q`
for all CKA and PRF-PRNG `DeliverForge` reductions (`B_cka`, `B_prng`, `B_cka_u`, `B_prng_u`) of
`v1SessionRedsHaltedClamped`:

* **§1 `ImplWFit` support & `dslRedWFit_of_supportInv`**: reduces `DslRedWFit (fun _ _ => True)` to a
  pure `OracleComp` support invariant along `R.init` and `R.impl (.inr t)`.
* **§2 `lPubOf`, `aeadAtomicEnc`, `fsAtomicB`, and `dfQueryFit` bounds**: proves the disjoint-slice
  protobuf sum bound `lPubOf_pub_len_le`, `dfQueryFit` ciphertext slice bounds, and atomic send/receive
  encoded-length + `RSReachB` bounds on `fsAtomicB`.
* **§3 Unified `LocalFsHooksOk` engine invariant**: proves `sharedWF_df` output-fit and virtual-party
  reachability (`LocalVPInv`) across `implEDFPaper`, `implEDFShiftedPaperGen`, and
  `implEDFPaperBucketRaw` / `withWinEpDF` / `withWinEpDFMode`.
* **§4 Closed `v1SessionRedsHaltedClamped` theorems**: proves
  `v1SessionRedsHaltedClamped_B_cka_dslRedWFit`, `v1SessionRedsHaltedClamped_B_prng_dslRedWFit`,
  `v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit`, and `v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction handlerImpl)
open CryptoGames (Party AEADScheme CKAScheme PRFPRNG FSAEADScheme)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASort CKAOp ckaOps ckaIface ckaSMCodecDF ckaSMQDF ckaSMRDF)
open CryptoGames.PRFPRNG (prngOps prngIface prngSMCodecDF prngSig)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState fromAEADPRG skipKeys)
open CryptoGames.SM (Config Pos Record RecvResult specDF smRrEnc
  and_eval ite_eval letE_eval not_eval orE_eval pair_eval some_eval)
open CryptoGames.SM.Engine (ConfigECAgrees Policy VP Ctx EState HM Hooks HooksCAgrees HooksVRInv
  SMEngineInv SMStateBoundedEngine SMVRInv RSReach TComp
  vSend vSendStep1 vSend_eq_bind vRecv vRecvStep1 vRecv_eq_bind
  commitE abortE liftH run_liftH_bind epMgmt_st_eq
  transmitE challE deliverE injectE coinsE
  implEDFPaper_inv implEDFPaper_vrInv rdecDF_implECDFPaper_eval
  implEDFShiftedPaper_inv implEDFShiftedPaper_vrInv rdecDF_implECDFShiftedPaper_eval
  bucketHandleDFByCorrC bucketHandleDFPaperC rdecDF_bucketHandleDFPaperC_eval
  implEDFPaperBucketRaw_inv implEDFPaperBucketRaw_vrInv
  transmitEBucket_win_eq deliverE_win_eq_of_deliverWin_false corrEPaperBucket_win_eq
  cGsTy cGsEnc vpTblTy vpTblEnc esTy esEnc esH modeCfgEC modeCfgEC_agrees
  deliverForgeEC_eval injectEC_eval
  eval_bind eval_bind_ret eval_caseOpt eval_ret optNatLit)
open CryptoGames.SM.Construction (Header Mode PartyState CKAState PRNGState cacheC
  mkParties abortedParties realParty sampleT healEpoch
  ckaHsTy ckaHsEnc ckaVpEnc ckaEsTy ckaBucketEsTy
  prngHsEnc prngVpEnc prngVpTy prngEsTy
  prngBucketHsTy prngBucketHsEnc prngBucketEsTy
  hooksCKA hooksCKAC hooksCKAC_agrees_vr hooksCKA_startRecv_rs hooksCKA_commit_vR
  ckaStartSendC_eval ckaCommitC_eval ckaRevealC_eval ckaFsSendC ckaFsRecvC
  ckaStartRecvBucketParPaperAnsE hooksCKABucketParPaperC
  hooksCKAShiftedC hooksCKAShiftedC_agrees_vr hooksCKAShifted_startRecv_rs
  initCKAEStateC initCKAEStateC_eval initCKARaw initCKARaw_inv initCKARaw_vrInv
  initCKAShiftedEStateC initCKAShiftedEStateC_eval initCKAShiftedRaw
  hooksPRNG hooksPRNGC hooksPRNGC_agrees_vr hooksPRNG_startRecv_rs hooksPRNG_commit_vR
  initPRNGEStateC initPRNGEStateC_eval initPRNGRaw initPRNGRaw_inv initPRNGRaw_vrInv
  initPRNGBucketHybridEStateC
  bucketParPaperAuthCfgEC bucketParPaperAuthCfgEC_agrees
  validGuessBucketParPaperE validGuessBucketParPaperE_eval
  hooksPRNGBucketSplitPaperC
  redCKAAuthDFPaperProg redCKAAuthDFShiftedPaperGenProg
  redCKAAuthDFShiftedPaperProg redCKAAuthDFShiftedDir2PaperProg
  redCKAAuthDFPaperBucketProg redCKAAuthDFPaperBucketProgGen
  redPRNGAuthDFPaperProg redPRNGAuthDFShiftedPaperGenProg
  redPRNGAuthDFShiftedPaperProg redPRNGAuthDFShiftedDir2PaperProg
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen
  eval_caseSum_inl eval_caseSum_inr)
open CryptoGames.SM.Construction.DeliverForge (CKAStateShifted PRNGBucketState
  afterCorrShifted trivB1
  corrEPaper deliverForgeE implEDFPaper
  injectEB1 deliverForgeEB1 corrEShiftedPaper implEDFShiftedPaperGen
  transmitEBucket challEBucket corrEPaperBucket implEDFPaperBucketRaw implEDFPaperBucket
  withWinEpDF withWinEpDFMode implEDFPaperBucketMode
  hooksCKAShifted setγPreShifted liftCShifted cacheCShifted
  hooksCKABucket bucketAuthCfg
  inStage2Bucket inStage2BucketGen isActiveBucketEpoch
  hooksPRNGBucketHybrid hooksPRNGBucketHybridGen
  hooksPRNGBucketMainGen hooksPRNGBucketForgedHdrGen
  isHonestHdrPRNGBucket resolveCorrRoot liftPBucket)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lAead lPubOf lChainPRG)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey ProtoSignalMessage SignalMessage
  macLength signalWireCodec maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (WireType protoSignalCodec
  decodeVarintAux decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
  mergeBytes mergeUint32 mergeField decodeLoop)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsPaper v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq)
open CryptoVerification.E2E.RAM (CkaG PrngG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFSem

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.ProofLibBridge (encode_bytes_length_eq)
open Computational.Proofs.WordRAM.Session.LinkSlices (sharedWF_df sharedWF_df_dflt sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit optRsSkipCount
  encode_nat_length_le
  sharedWF_df_default sharedWF_df_tr_of_len sharedWF_df_ch_of_fs_len
  sharedWF_df_dl_some sharedWF_df_ij_some sharedWF_df_df_some sharedWF_df_cr_some
  dslRedWFit_const_default dslRedWFit_dummyFig8SmDFRed
  dslRedWFit_compileCkaDFAtomic dslRedWFit_compilePrngDFAtomic dslRedWFit_clampDFRed)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb aeadAtomic aeadAtomicEnc
  fsAtomic fsAtomicB fsAtomicB_receive_eq_fsAtomic RSReachB skipKeys_length)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngStage2AtomicProg
  dummyPrngDFShallowProg redCKAAuthDFPaperBucketAtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductions
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
  (hooksPRNGBucketSplitGen hooksPRNGBucketSplitPaperC_agrees_vr hooksPRNGBucketSplit_vrInv
   implEDFPaperBucketRaw_split_bounded initPRNGBucketHybridEStateC_eval initPRNGBucketRaw
   initPRNGBucketRaw_inv initPRNGBucketRaw_vrInv isHonestHdrPRNGBucketE_eval
   prngBucketHBoundedStep prngBucketHBoundedStep_mono)

/-! ## 1. `ImplWFit` Support Preservation & Pure-Support `DslRedWFit` Constructor -/

section SupportWFit

/-- Simulating any `oa : OracleComp (unifSpec + W) α` against an `ImplWFit` challenger preserves
`Inv` and produces outputs inside `support oa`. -/
theorem support_simulateQ_implWFit {ιW σ α : Type} {W : OracleSpec ιW} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) (oa : OracleComp (unifSpec + W) α) :
    ∀ (s : σ), Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), p.1 ∈ support oa ∧ Inv p.2 := by
  intro s hs p hp
  refine ⟨Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec.mem_support_of_mem_support_simulateQ_run impl oa s hp, ?_⟩
  induction oa using OracleComp.inductionOn generalizing s p with
  | pure _ => supp_solve
  | query_bind q k ih =>
    supp_norm
    rcases q with u | t
    · exact ih _ _ (hFit.coin_inv u s hs _ ‹_›) p ‹_›
    · exact ih _ _ (hFit.chal_fit t s hs _ ‹_›).2 p ‹_›

/-- Pure-support constructor for `DslRedWFit` when `WF_W = fun _ _ => True`: eliminates the
challenger `(σ, impl, Inv)` completely! -/
theorem dslRedWFit_of_supportInv {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hdflt : ∀ t : G.Domain, WF_G t default) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : ∀ p ∈ support (R.init.eval (.cons () .nil)), InvR qF p.2)
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ sR, InvR (k + 1) sR →
      ∀ p ∈ support ((R.impl (.inr t)).run sR), WF_G t p.1 ∧ InvR k p.2) :
    DslRedWFit (fun _ _ => True) WF_G Q_in qF R := by
  refine DslRedWFit.of_stateInv hdflt InvR ?_ ?_
  · intro _ _ _ hFit s₀ hs₀ q hq
    obtain ⟨hq1, hs'⟩ := support_simulateQ_implWFit hFit (R.init.eval (.cons () .nil)) s₀ hs₀ q hq
    exact ⟨hInit q.1 hq1, hs'⟩
  · intro _ _ _ hFit k hk t ht sR s hsR hs q hq
    obtain ⟨hq1, hs'⟩ := support_simulateQ_implWFit hFit ((R.impl (.inr t)).run sR) s hs q hq
    obtain ⟨hWF, hInv'⟩ := hStep k hk t ht sR hsR q.1 hq1
    exact ⟨hWF, hInv', hs'⟩

end SupportWFit

/-! ## 2. Disjoint-Slice Protobuf Bound, `aeadAtomicEnc`, `fsAtomicB`, and `dfQueryFit` -/

section AtomicProtoBounds

private theorem prostDecodeVarintAux_len_le (i : ℕ) (acc : BitVec 64) (bs : List (BitVec 8))
    {v : BitVec 64} {rest : List (BitVec 8)} (h : decodeVarintAux i acc bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  induction bs generalizing i acc with
  | nil => supp_solve [decodeVarintAux]
  | cons b tail ih => supp_solve! [decodeVarintAux]

private theorem prostDecodeVarint_len_le (bs : List (BitVec 8)) {v : BitVec 64} {rest : List (BitVec 8)}
    (h : decodeVarint bs = some (v, rest)) : rest.length ≤ bs.length :=
  prostDecodeVarintAux_len_le 0 0 bs h

private theorem prostDecodeKey_len_le (bs : List (BitVec 8)) {kw : ℕ × WireType} {rest : List (BitVec 8)}
    (h : decodeKey bs = some (kw, rest)) : rest.length ≤ bs.length := by
  have _ := @prostDecodeVarint_len_le
  supp_solve! [decodeKey]

private theorem prostSkipBytes_len_le (n : ℕ) (bs : List (BitVec 8)) {rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  supp_solve! [skipBytes]

private theorem prostSkipScalar_len_le (wt : WireType) (bs : List (BitVec 8))
    {rest : List (BitVec 8)} (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  have _ := @prostDecodeVarint_len_le
  have _ := @prostSkipBytes_len_le
  cases wt <;> supp_solve! [skipScalar]

private theorem prostSkipField_group_len_le : ∀ fuel : ℕ,
      (∀ depth tag wt bs rest, skipField fuel depth tag wt bs = some rest → rest.length ≤ bs.length) ∧
      (∀ depth tag bs rest, skipGroup fuel depth tag bs = some rest → rest.length ≤ bs.length)
  | 0 => ⟨fun _ _ _ _ _ h => by supp_solve [skipField], fun _ _ _ _ h => by supp_solve [skipGroup]⟩
  | fuel + 1 => by
    obtain ⟨ihF, ihG⟩ := prostSkipField_group_len_le fuel
    have _ := @prostSkipScalar_len_le
    have _ := @prostDecodeKey_len_le
    refine ⟨fun depth tag wt bs rest h => ?_, fun depth tag bs rest h => ?_⟩
    · cases wt <;> supp_solve! [skipField]
    · unfold skipGroup at h
      cases hk : decodeKey bs with
      | none => supp_solve
      | some kw =>
        rcases kw with ⟨⟨itag, iwt⟩, r0⟩
        have hr0 := prostDecodeKey_len_le bs hk
        rw [hk] at h
        cases iwt <;> supp_solve!

private theorem prostMergeBytes_sum_le (wt : WireType) (bs : List (BitVec 8))
    {v rest : List (BitVec 8)} (h : mergeBytes wt bs = some (v, rest)) : v.length + rest.length ≤ bs.length := by
  have _ := @prostDecodeVarint_len_le
  supp_solve! [mergeBytes]

private theorem prostMergeUint32_len_le (wt : WireType) (bs : List (BitVec 8))
    {v : BitVec 32} {rest : List (BitVec 8)} (h : mergeUint32 wt bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  have _ := @prostDecodeVarint_len_le
  supp_solve! [mergeUint32]

private def protoPubSum (p : ProtoSignalMessage) : ℕ :=
  (p.pqRatchet.map List.length).getD 0 + (p.addresses.map List.length).getD 0

private theorem prostMergeField_pubSum {p p' : ProtoSignalMessage}
    {tag : ℕ} {wt : WireType} {bs rest : List (BitVec 8)} (h : mergeField p tag wt bs = some (p', rest)) :
    protoPubSum p' + rest.length ≤ protoPubSum p + bs.length := by
  have _ := @prostMergeBytes_sum_le
  have _ := @prostMergeUint32_len_le
  have _ := (prostSkipField_group_len_le (2 * bs.length + 2)).1
  unfold mergeField at h
  match tag with
  | 1 | 2 | 3 | 4 | 5 | 6 | 0 | _ + 7 => supp_solve! [protoPubSum]

private theorem prostDecodeLoop_pubSum (fuel : ℕ) (p : ProtoSignalMessage)
    (bs : List (BitVec 8)) {p' : ProtoSignalMessage} (h : decodeLoop fuel p bs = some p') :
    protoPubSum p' ≤ protoPubSum p + bs.length := by
  have _ := @prostDecodeKey_len_le
  have _ := @prostMergeField_pubSum
  induction fuel generalizing p bs with
  | zero => cases bs <;> supp_solve [decodeLoop]
  | succ fuel ih => cases bs <;> supp_solve! [decodeLoop]

/-- **Disjoint-slice protobuf sum bound on `lPubOf`:** whenever `lPubOf protoSignalCodec wsc = some pub`,
the combined byte length of `pub.pqmsg` and `pub.addrs` is bounded by `wsc.1.1.length`. -/
theorem lPubOf_pub_len_le {wsc : LibsignalCiphertextWithSalt32} {pub : LibsignalMsgPublicPart}
    (h : lPubOf protoSignalCodec wsc = some pub) :
    pub.pqmsg.length + (pub.addrs.map List.length).getD 0 ≤ wsc.1.1.length := by
  rcases wsc with ⟨⟨ser, tag⟩, salt⟩
  supp_norm [lPubOf, signalWireCodec]
  rcases htf : SignalMessage.tryFrom protoSignalCodec (ser ++ List.replicate macLength 0) with _ | m
  · supp_solve
  · have htf' := htf
    unfold SignalMessage.tryFrom at htf
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at htf
    supp_norm [htf']
    set buf := ((ser ++ List.replicate macLength 0).take
      ((ser ++ List.replicate macLength 0).length - macLength)).drop 1
    have hbuf : buf.length ≤ ser.length := by
      dsimp only [buf]
      rw [List.length_append, List.length_replicate, Nat.add_sub_cancel,
        List.take_append_of_le_length (Nat.le_refl _), List.take_length, List.length_drop]
      omega
    have hloop : ∀ p, protoSignalCodec.decode buf = some p → protoPubSum p ≤ buf.length := fun p hp => by
      simpa [protoPubSum, CryptoVerification.LibsignalProtoCodec.emptyProtoSignalMessage] using
        prostDecodeLoop_pubSum _ _ buf hp
    have hpubSum : ∀ p : ProtoSignalMessage,
        (p.pqRatchet.getD []).length + (p.addresses.map List.length).getD 0 ≤ protoPubSum p := by
      intro p
      cases h1 : p.pqRatchet <;> cases h2 : p.addresses <;> simp [protoPubSum, h1, h2]
    split_ifs at htf
    rcases hdec : protoSignalCodec.decode buf with _ | p
    · simp [hdec] at htf
    · simp only [hdec] at htf
      rcases hp1 : p.ratchetKey with _ | rk <;> simp only [hp1] at htf; · cases htf
      rcases hp2 : PublicKey.deserialize rk with _ | sk <;> simp only [hp2] at htf; · cases htf
      rcases hp3 : p.counter with _ | ctr <;> simp only [hp3] at htf; · cases htf
      rcases hp4 : p.ciphertext with _ | ct <;> simp only [hp4] at htf; · cases htf
      cases htf
      have := hloop p hdec; have := hpubSum p
      simp only [SignalMessage.header]; omega

theorem encode_bytes_length : ∀ bs : List (BitVec 8), (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  encode_bytes_length_eq

theorem encode_fig8C_ge_ser {Pt : Type} [BitCodec Pt] (c : Fig8C Pt) :
    9 * c.2.2.1.1.length ≤ (BitCodec.encode c).length := by
  rcases c with ⟨hdr, idx, ⟨ser, mac⟩, salt⟩
  bound_solve

/-- Any `dfQueryFit Pt ℓ n` `.dl` query `(P, c)` has `9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n`. -/
theorem dfQueryFit_dl_ser_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ} {P : Party} {c : Fig8C Pt}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inl (.inr (P, c)))))) : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  have h1 := h.1
  have h2 := encode_fig8C_ge_ser c
  bound_solve

/-- Any `dfQueryFit Pt ℓ n` `.ij` query `(P, c)` has `9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n`. -/
theorem dfQueryFit_ij_ser_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ} {P : Party} {c : Fig8C Pt}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inr (P, c))))) : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  have h1 := h.1
  have h2 := encode_fig8C_ge_ser c
  bound_solve

/-- Any `dfQueryFit Pt ℓ n` `.df` query `(P, c, c')` has `9 * c'.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n`. -/
theorem dfQueryFit_df_ser_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ}
    {P : Party} {c c' : Fig8C Pt} (h : dfQueryFit Pt ℓ n (.inr (P, c, c'))) :
    9 * c'.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  have h1 := h.1
  have h2 := encode_fig8C_ge_ser c'
  bound_solve

/-- When `lPubOf protoSignalCodec wsc = some pub` and `9 * wsc.1.1.length ≤ sessQueryMaxF8 ℓ n`,
`(BitCodec.encode (some (pub, m))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25`. -/
theorem encode_some_msg_len_of_lPubOf {ℓ n : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {pub : LibsignalMsgPublicPart} (m : Plain ℓ) (hpub : lPubOf protoSignalCodec wsc = some pub)
    (hser : 9 * wsc.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    (BitCodec.encode (some (pub, m))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have hsum := lPubOf_pub_len_le hpub
  rcases pub with ⟨pn, pqmsg, salt, addrs⟩
  change (true :: ((BitCodec.encode pn ++ (BitCodec.encode pqmsg ++
    (BitCodec.encode salt ++ BitCodec.encode addrs))) ++ BitCodec.encode m)).length ≤ _
  cases addrs <;>
    bound_solve [sessQueryMaxF8, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]

/-- `aeadAtomicEnc` clamps serialized wire output to `≤ 32 * (2 * (ℓ / 32) + 24)` bytes. -/
theorem aeadAtomicEnc_ser_len_le {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (seed : BitVec 256) (a : (ℕ × Header Pt) × LibsignalMsgPublicPart) (m : Plain ℓ) :
    (aeadAtomicEnc C ℓ encT idOf seed a m).1.1.length ≤ 32 * (2 * (ℓ / 32) + 24) := by
  bound_solve [aeadAtomicEnc]

/-- Encoded bit-length of `some e` for `e = (idx, ((ser, mac), salt))` when `idx < 2 ^ 60` and
`ser.length ≤ 32 * (2 * (ℓ / 32) + 24)`. -/
theorem encode_some_lct_len_of_ser_le {ℓ : ℕ} {e : ℕ × LibsignalCiphertextWithSalt32} (hidx : e.1 < 2 ^ 60)
    (hser : e.2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)) : (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25 := by
  rcases e with ⟨idx, ⟨ser, mac⟩, salt⟩
  have hIdxLen := encode_nat_length_le hidx
  bound_solve

/-- Encoded bit-length of `some default` on `ℕ × LibsignalCiphertextWithSalt32`. -/
theorem encode_some_default_lct_le (ℓ _n : ℕ) :
    (BitCodec.encode (some (default : ℕ × LibsignalCiphertextWithSalt32))).length ≤ 48 * ℓ + 2 ^ 25 :=
  encode_some_lct_len_of_ser_le (e := default)
    (by show (0 : ℕ) < 2 ^ 60; bound_solve)
    (by show ([] : List (BitVec 8)).length ≤ _; bound_solve)

/-- `(fsAtomicB C ℓ encT idOf B0).send` increments `lastIndex` by `1` and always outputs a
ciphertext within `48 * ℓ + 2 ^ 25` bits when `ss.lastIndex + 1 < 2 ^ 60`. -/
theorem fsAtomicB_send_wf_bounds {Pt : Type} (C : Crypto) (ℓ _n B0 : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ss : RatchetSenderState (BitVec 256)) (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hIdx : ss.lastIndex + 1 < 2 ^ 60) :
    let res := (fsAtomicB C ℓ encT idOf B0).send ss hdr pm
    res.1.lastIndex = ss.lastIndex + 1 ∧
    res.2.1 = ss.lastIndex + 1 ∧
    (BitCodec.encode (some res.2)).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, AEADScheme.movePubPartToAD, aeadAtomic]
  exact ⟨rfl, rfl, encode_some_lct_len_of_ser_le hIdx (aeadAtomicEnc_ser_len_le C ℓ encT idOf _ _ _)⟩

private theorem movePubPartToAD_dec_pub {K AD Pub M C : Type}
    (ae : AEADScheme K (AD × Pub) M C) (pubOf : C → Option Pub) {k : K} {a : AD} {c : C} {pm : Pub × M}
    (h : (ae.movePubPartToAD pubOf).dec k a c = some pm) : pubOf c = some pm.1 := by
  supp_solve! [AEADScheme.movePubPartToAD]

/-- Whenever `(fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip).receive` returns `some (rs', i, pm)`,
`pubOf c.2 = some pm.1`, `rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxSkip`, and `RSReachB`
advances from `m` to `m + 1`. -/
theorem fromAEADPRG_movePubPartToAD_receive_bounds {CK MK AD Pub M C : Type}
    (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip m : ℕ)
    {rs rs' : RatchetReceiverState CK MK} {a : AD} {c : ℕ × C} {i : ℕ} {pm : Pub × M}
    (hrs : RSReachB maxSkip m rs) (hrec : (fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip).receive rs a c =
      some (rs', i, pm)) :
    i ≤ (m + 1) * (maxSkip + 1) ∧
    RSReachB maxSkip (m + 1) rs' ∧
    rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxSkip ∧
    pubOf c.2 = some pm.1 := by
  have ⟨hi, hrs'⟩ := RSReachB.receive_fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip m hrs hrec
  refine ⟨hi, hrs', ?_⟩
  rcases c with ⟨idx, wsc⟩
  have _ := @movePubPartToAD_dec_pub _ _ _ _ _ ae pubOf
  dsimp only [fromAEADPRG] at hrec
  rcases hlk : rs.skippedKeys.lookup idx with _ | key
  · rw [hlk] at hrec
    split_ifs at hrec with hbad
    have := not_or.mp hbad
    supp_solve! [skipKeys_length]
  · rw [hlk] at hrec
    cases hdec : (ae.movePubPartToAD pubOf).dec key (idx, a) wsc with
    | none => simp [hdec] at hrec
    | some pm0 =>
      simp only [hdec] at hrec
      cases hrec
      exact ⟨by bound_solve, movePubPartToAD_dec_pub ae pubOf hdec⟩

/-- `(fsAtomicB C ℓ encT idOf B0).receive` step bounds on reachable receiver states (`RSReachB`). -/
theorem fsAtomicB_receive_wf_bounds {Pt : Type} (C : Crypto) (ℓ n B0 m : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {rs rs' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {hdr : Header Pt} {e : ℕ × LibsignalCiphertextWithSalt32} {i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hrs : RSReachB maxForwardJumps m rs) (hmB0 : (m + 1) * (maxForwardJumps + 1) ≤ B0)
    (hser : 9 * e.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive rs hdr e = some (rs', i, pm)) :
    i ≤ (m + 1) * (maxForwardJumps + 1) ∧
    RSReachB maxForwardJumps (m + 1) rs' ∧
    rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps ∧
    (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have hlenB : rs.skippedKeys.length ≤ B0 := by
    have := hrs.1.1; have := hrs.2; bound_solve [maxForwardJumps]
  rw [fsAtomicB_receive_eq_fsAtomic C ℓ encT idOf B0 rs hdr e hlenB] at hrec
  obtain ⟨hi, hrs', hsk, hpub⟩ := fromAEADPRG_movePubPartToAD_receive_bounds
    (aeadAtomic C ℓ encT idOf) (lPubOf protoSignalCodec) (lChainPRG C.F) maxForwardJumps m hrs hrec
  exact ⟨hi, hrs', hsk, encode_some_msg_len_of_lPubOf pm.2 hpub hser⟩

end AtomicProtoBounds

/-! ## 3. Generic Local-FS Engine Step Invariant (`LocalVPInv`, `LocalFsHooksOk`) -/

section LocalFsEngine

attribute [local supp_simp] run_liftH_bind

private abbrev SS256 := RatchetSenderState (BitVec 256)
private abbrev RS256 := RatchetReceiverState (BitVec 256) (BitVec 256)
private abbrev MsgL (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev Ct0 := ℕ × LibsignalCiphertextWithSalt32
private abbrev VP0 (γV Pt σV : Type) := VP γV Pt σV SS256 RS256
private abbrev Ctx0 (γV Pt σV : Type) (ℓ : ℕ) := Ctx γV Pt σV SS256 RS256 (MsgL ℓ) Ct0
private abbrev EState0 (γV Pt σV : Type) (ℓ : ℕ) (HS : Type) :=
  EState (VP0 γV Pt σV) (MsgL ℓ) (Fig8C Pt) HS
private abbrev Hooks0 {ι : Type} (tspec : OracleSpec.{0, 0} ι) (HS Γ Pt RSt γV σV : Type)
    (ℓ : ℕ) :=
  Hooks tspec HS Γ Pt RSt SS256 RS256 (MsgL ℓ) Ct0 (BitVec 256) γV σV SS256 RS256

@[local supp_simp] private theorem run_liftH_supp {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv T Sv SSv RSv M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (p : α × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    p ∈ support ((CryptoGames.SM.Engine.liftH x).run es) ↔
      ∃ h', (p.1, h') ∈ support (x.run es.h) ∧ p.2 = { es with h := h' } := by
  rcases p with ⟨a0, es0⟩
  simp only [CryptoGames.SM.Engine.liftH, StateT.run, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨a, h', hm, ha, he⟩ => ⟨h', ha ▸ hm, he⟩, fun ⟨h', hm, he⟩ => ⟨a0, h', hm, rfl, he⟩⟩

private theorem list_sum_map_update_le {α : Type} [DecidableEq α] {β : Type}
    (g : β → ℕ) (f : α → β) (t : α) (val' : β) (K : ℕ) (hK : g val' ≤ g (f t) + K) :
    ∀ {l : List α}, l.Nodup →
      ((l.map (Function.update f t val')).map g).sum ≤ ((l.map f).map g).sum + K
  | [], _ => by simp
  | a :: tl, hnd => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hat : a = t
      · subst hat
        have hEq : tl.map (Function.update f a val') = tl.map f :=
          List.map_congr_left fun x hx =>
            Function.update_of_ne (by rintro rfl; exact ha hx) val' f
        rw [Function.update_self, hEq]; omega
      · rw [Function.update_of_ne hat]
        have ih := list_sum_map_update_le g f t val' K hK htl; omega

private theorem range_succ_skipSum_update_zero (vR : ℕ → Option RS256)
    (tcur : ℕ) (rs₀ : RS256) (hrs₀ : rs₀.skippedKeys = []) :
    (((List.range (tcur + 1 + 1)).map (Function.update vR (tcur + 1) (some rs₀))).map
        optRsSkipCount).sum =
    (((List.range (tcur + 1)).map vR).map optRsSkipCount).sum := by
  rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
  have hLeft : (List.range (tcur + 1)).map (Function.update vR (tcur + 1) (some rs₀)) =
      (List.range (tcur + 1)).map vR :=
    List.map_congr_left fun ep hep =>
      Function.update_of_ne (by have := List.mem_range.mp hep; omega) _ _
  rw [hLeft]; simp [Function.update_self, optRsSkipCount, hrs₀]

/-- Per-party reachability invariant after `m` elapsed queries (`0 ≤ m ≤ q`) in any local-FS
(`fsAtomicB`) engine reduction. -/
private structure LocalVPInv {γV Pt σV : Type} (m : ℕ) (vp : VP0 γV Pt σV) : Prop where
  tcur_le : vp.tcur ≤ m
  vr_gt_none : ∀ ep > vp.tcur, vp.vR ep = none
  vs_le : ∀ ss, vp.vS = some ss → ss.lastIndex ≤ m
  vr_reach : ∀ ep rs, vp.vR ep = some rs → RSReachB maxForwardJumps m rs
  sk_sum_le :
    (((List.range (vp.tcur + 1)).map vp.vR).map optRsSkipCount).sum ≤ m * maxForwardJumps

private theorem LocalVPInv.mono {γV Pt σV : Type} {m m' : ℕ} {vp : VP0 γV Pt σV}
    (hmm' : m ≤ m') (h : LocalVPInv m vp) : LocalVPInv m' vp where
  tcur_le := le_trans h.tcur_le hmm'
  vr_gt_none := h.vr_gt_none
  vs_le ss hss := le_trans (h.vs_le ss hss) hmm'
  vr_reach ep rs hrs := (h.vr_reach ep rs hrs).mono hmm'
  sk_sum_le := le_trans h.sk_sum_le (Nat.mul_le_mul_right _ hmm')

private theorem LocalVPInv.init_mkParties {γV Pt σV : Type} (C : Crypto) (ℓ B0 : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (γA γB : γV) (σ : σV)
    (k : BitVec 256) (P : Party) :
    LocalVPInv 0
      ((fun | .A => (mkParties (T := Pt) γA γB σ ((fsAtomicB C ℓ encT idOf B0).initSender k)
              ((fsAtomicB C ℓ encT idOf B0).initReceiver k)).1
            | .B => (mkParties (T := Pt) γA γB σ ((fsAtomicB C ℓ encT idOf B0).initSender k)
              ((fsAtomicB C ℓ encT idOf B0).initReceiver k)).2) P) := by
  cases P
  · refine ⟨Nat.le_refl 0, fun ep hep => (by supp_solve! [mkParties]),
      fun _ h => (by cases h), fun ep rs hrs => ?_,
      by simp [mkParties, optRsSkipCount, fsAtomicB, fsAtomic, fromAEADPRG]⟩
    dsimp only [mkParties] at hrs; split_ifs at hrs; cases hrs
    exact RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps k
  · refine ⟨Nat.le_refl 0, fun _ _ => rfl,
      fun ss hss => (by supp_solve [mkParties, fsAtomicB, fsAtomic, fromAEADPRG]),
      fun _ _ h => (by cases h), by simp [mkParties, optRsSkipCount]⟩

private theorem LocalVPInv.init_abortedParties {Γ Pt RSt : Type} (γA γB : Γ) (P : Party) :
    LocalVPInv 0
      ((fun | .A => (abortedParties (T := Pt) (RSt := RSt) (SS := SS256) (RS := RS256) γA γB).1
            | .B => (abortedParties (T := Pt) (RSt := RSt) (SS := SS256) (RS := RS256) γA γB).2)
        P) := by
  cases P <;>
    refine ⟨Nat.le_refl 0, fun _ _ => rfl, fun _ h => (by cases h), fun _ _ h => (by cases h), ?_⟩ <;>
    simp [abortedParties, optRsSkipCount]

/-- Structural contract satisfied by all CKA and PRF-PRNG `Hooks` instantiated over
`fsAtomicB C ℓ encT idOf B0`. -/
private structure LocalFsHooksOk {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} (C : Crypto) (ℓ B0 : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hk : Hooks0 tspec HS Γ Pt RSt γV σV ℓ) : Prop where
  startSend_ss : ∀ ctx P t γ σ r h res,
    res ∈ support ((hk.startSend ctx P t γ σ r).run h) →
    ∀ γ' T' σ' ss, res.1 = some (γ', T', σ', ss) → ss.lastIndex = 0
  startRecv_rs : ∀ ctx P t γ σ Tn h res,
    res ∈ support ((hk.startRecv ctx P t γ σ Tn).run h) →
    ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) →
      RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = []
  fsSend_eq : ∀ ctx P t ss hdr m pair,
    hk.fsSend ctx P t ss hdr m pair = pure (some ((fsAtomicB C ℓ encT idOf B0).send ss hdr m))
  fsRecv_eq : ∀ ctx P t rs hdr e rec_,
    hk.fsRecv ctx P t rs hdr e rec_ = pure (some ((fsAtomicB C ℓ encT idOf B0).receive rs hdr e))
  commit_pres : ∀ ctx P old new h res,
    res ∈ support ((hk.commit ctx P old new).run h) →
    ∀ new', res.1 = some new' → new'.tcur = new.tcur ∧ new'.vS = new.vS ∧ new'.vR = new.vR
  reveal_pres : ∀ ctx P vp h res,
    res ∈ support ((hk.reveal ctx P vp).run h) →
    ∀ st, res.1 = some st → st.tcur = vp.tcur ∧ st.vS = vp.vS ∧ st.vR = vp.vR

private theorem LocalFsHooksOk.vrInv {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} {C : Crypto} {ℓ B0 : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks0 tspec HS Γ Pt RSt γV σV ℓ}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) : HooksVRInv (RSReach maxForwardJumps) hk where
  mono hle hv := hv.mono hle
  startRecv_step ctx P t γ σ Tn h res hmem γ' σ' rs hEq :=
    (hOk.startRecv_rs ctx P t γ σ Tn h res hmem γ' σ' rs hEq).1.1
  fsRecv_step _ _ _ rs hdr e rec_ h res hVR hmem v' i' m' hEq := by
    rw [hOk.fsRecv_eq] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; injection hEq with hrec
    dsimp only [fsAtomicB, fsAtomic] at hrec
    have hrsTake : RSReach maxForwardJumps _ { rs with skippedKeys := rs.skippedKeys.take B0 } :=
      ⟨hVR.1, fun kv hkv => hVR.2 kv (List.mem_of_mem_take hkv)⟩
    exact (RSReach.receive ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps _ hrsTake hrec).2
  commit_vR ctx P old new h res hmem new' hEq :=
    (hOk.commit_pres ctx P old new h res hmem new' hEq).2.2

/-- `vSend` preserves `LocalVPInv (m + 1)` and produces a bounded `(hdr, e)` ciphertext. -/
private theorem vSend_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} {C : Crypto} {ℓ q B0 m : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks0 tspec HS Γ Pt RSt γV σV ℓ}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (ctx : Ctx0 γV Pt σV ℓ) (P : Party) (s : VP0 γV Pt σV) (hs : LocalVPInv m s)
    (pm : MsgL ℓ) (pair : Option (MsgL ℓ × MsgL ℓ)) (r : Option (BitVec 256)) (h : HS)
    {res : Option (VP0 γV Pt σV × (Header Pt × Ct0)) × HS}
    (hmem : res ∈ support ((vSend hk ctx P s pm pair r).run h))
    {st' : VP0 γV Pt σV} {hdr : Header Pt} {e : Ct0}
    (hEq : res.1 = some (st', (hdr, e))) :
    LocalVPInv (m + 1) st' ∧ hdr.1 < 2 ^ 60 ∧ e.1 < 2 ^ 60 ∧
    (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25 := by
  have hm60 : m + 1 < 2 ^ 60 := by bound_solve
  supp_norm [vSend_eq_bind]
  rename_i s₁? h₁ hmem1 hmem2
  have hs₁Props : ∀ s₁, s₁? = some s₁ → s₁.tcur ≤ m + 1 ∧ (∀ ep > s₁.tcur, s₁.vR ep = none) ∧
      (∀ ss, s₁.vS = some ss → ss.lastIndex ≤ m) ∧
      (∀ ep rs, s₁.vR ep = some rs → RSReachB maxForwardJumps m rs) ∧
      (((List.range (s₁.tcur + 1)).map s₁.vR).map optRsSkipCount).sum ≤ m * maxForwardJumps := by
    unfold vSendStep1 at hmem1
    split_ifs at hmem1
    · supp_norm
      rename_i ssRes h₁' hssMem hmem1
      rcases ssRes with _ | ⟨γ', T', σ', ss₀⟩
      · supp_solve
      · have hss0 := hOk.startSend_ss ctx P (s.tcur + 1) s.γ s.root r h _ hssMem γ' T' σ' ss₀ rfl
        intro s₁ hs₁; supp_norm
        refine ⟨by have := hs.tcur_le; omega, fun ep hep => hs.vr_gt_none ep (by omega),
          fun ss hss => (by supp_solve), hs.vr_reach, ?_⟩
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
        have hNone : s.vR (s.tcur + 1) = none := hs.vr_gt_none (s.tcur + 1) (by omega)
        simp only [List.map_cons, List.map_nil, hNone, optRsSkipCount, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        exact hs.sk_sum_le
    · intro s₁ hs₁; supp_norm
      exact ⟨le_trans hs.tcur_le (Nat.le_succ m), hs.vr_gt_none, hs.vs_le, hs.vr_reach,
        hs.sk_sum_le⟩
  rcases s₁? with _ | s₁
  · supp_solve
  · obtain ⟨htcur₁, hvrGt₁, hvs₁, hvrReach₁, hsk₁⟩ := hs₁Props s₁ rfl
    dsimp only at hmem2
    rcases hvS : s₁.vS with _ | ss
    · rw [hvS] at hmem2; supp_norm
      refine ⟨⟨htcur₁, hvrGt₁, fun _ h => (by rw [hvS] at h; cases h),
        fun ep rs hrs => (hvrReach₁ ep rs hrs).mono (Nat.le_succ m), by bound_solve⟩,
        by omega, by show (0 : ℕ) < 2 ^ 60; bound_solve, encode_some_default_lct_le ℓ 0⟩
    · have hssLe := hvs₁ ss hvS
      have hss60 : ss.lastIndex + 1 < 2 ^ 60 := by omega
      obtain ⟨hLast', he1, heLen⟩ := fsAtomicB_send_wf_bounds C ℓ 0 B0 encT idOf ss
        (s₁.tcur, s₁.curCkaMsg) pm hss60
      supp_norm [hvS, hOk.fsSend_eq]
      refine ⟨⟨htcur₁, hvrGt₁, fun ss' hss' => (by cases hss'; rw [hLast']; omega),
        fun ep rs hrs => (hvrReach₁ ep rs hrs).mono (Nat.le_succ m), by bound_solve⟩,
        by omega, by rw [he1]; exact hss60, heLen⟩

/-- `vRecv` preserves `LocalVPInv (m + 1)` and produces a bounded `(t', i', pm)` plaintext. -/
private theorem vRecv_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} [DecidableEq Pt] {C : Crypto} {ℓ n q B0 m : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks0 tspec HS Γ Pt RSt γV σV ℓ}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q)
    (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (ctx : Ctx0 γV Pt σV ℓ) (P : Party) (s : VP0 γV Pt σV) (hs : LocalVPInv m s)
    (c : Fig8C Pt) (hser : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (rec_ : Option (Record (MsgL ℓ) (Fig8C Pt))) (h : HS)
    {res : Option (Option (VP0 γV Pt σV × ℕ × ℕ × MsgL ℓ)) × HS}
    (hmem : res ∈ support ((vRecv hk ctx P s c rec_).run h))
    {st' : VP0 γV Pt σV} {t' i' : ℕ} {pm : MsgL ℓ}
    (hEq : res.1 = some (some (st', t', i', pm))) :
    LocalVPInv (m + 1) st' ∧ t' < 2 ^ 60 ∧ i' < 2 ^ 60 ∧
    (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  rw [vRecv_eq_bind] at hmem
  split_ifs at hmem with hguard
  · supp_solve
  supp_norm
  rename_i s₁? h₁ hmem1 hmem2
  have hs₁Props : ∀ s₁, s₁? = some (some s₁) → c.1.1 ≤ s₁.tcur ∧ s₁.tcur ≤ m + 1 ∧
      (∀ ep > s₁.tcur, s₁.vR ep = none) ∧
      (∀ ss, s₁.vS = some ss → ss.lastIndex ≤ m) ∧
      (∀ ep rs, s₁.vR ep = some rs → RSReachB maxForwardJumps m rs) ∧
      (((List.range (s₁.tcur + 1)).map s₁.vR).map optRsSkipCount).sum ≤ m * maxForwardJumps := by
    unfold vRecvStep1 at hmem1
    split_ifs at hmem1 with hstep
    · rcases hc2 : c.1.2 with _ | Tn
      · supp_solve [hc2]
      · supp_norm [hc2, HM]
        rename_i srRes h₁' hsrMem hmem1
        rcases srRes with _ | (_ | ⟨γ', σ', rs₀⟩)
        · supp_solve
        · supp_solve
        · obtain ⟨hrs₀R, hrs₀Sk⟩ :=
            hOk.startRecv_rs ctx P c.1.1 s.γ s.root Tn h _ hsrMem γ' σ' rs₀ rfl
          intro s₁ hs₁; supp_norm
          refine ⟨le_rfl, by have := hs.tcur_le; omega,
            fun ep hep => (by
              rw [Function.update_of_ne (by omega)]; exact hs.vr_gt_none ep (by omega)),
            hs.vs_le, fun ep rs hrs => ?_, ?_⟩
          · by_cases hep : ep = c.1.1
            · subst hep; rw [Function.update_self] at hrs; injection hrs with hrs; subst hrs
              exact hrs₀R.mono (Nat.zero_le m)
            · rw [Function.update_of_ne hep] at hrs; exact hs.vr_reach ep rs hrs
          · rw [hstep, range_succ_skipSum_update_zero s.vR s.tcur rs₀ hrs₀Sk]
            exact hs.sk_sum_le
    · have hle1 : ¬ s.tcur + 1 < c.1.1 := by omega
      intro s₁ hs₁; supp_norm
      exact ⟨by omega, le_trans hs.tcur_le (Nat.le_succ m), hs.vr_gt_none, hs.vs_le,
        hs.vr_reach, hs.sk_sum_le⟩
  rcases s₁? with _ | (_ | s₁)
  · supp_solve
  · supp_solve
  · obtain ⟨htle, htcur₁, hvrGt₁, hvs₁, hvrReach₁, hsk₁⟩ := hs₁Props s₁ rfl
    rcases hvRt : s₁.vR c.1.1 with _ | rs
    · supp_solve [HM, hvRt]
    · rcases hrec : (fsAtomicB C ℓ encT idOf B0).receive rs c.1 c.2 with _ | ⟨rs', idx, pm0⟩
      · supp_solve [HM, hvRt, hOk.fsRecv_eq, hrec]
      · have hReach := hvrReach₁ c.1.1 rs hvRt
        have hmB0 : (m + 1) * (maxForwardJumps + 1) ≤ B0 := by bound_solve [maxForwardJumps]
        obtain ⟨hiLe, hrs', hskStep, hmLen⟩ := fsAtomicB_receive_wf_bounds C ℓ n B0 m encT idOf
          hReach hmB0 hser hrec
        have hi60 : idx < 2 ^ 60 := by bound_solve [maxForwardJumps]
        have hUpd := list_sum_map_update_le optRsSkipCount s₁.vR c.1.1 (some rs') maxForwardJumps
          (by simp [optRsSkipCount, hvRt, hskStep]) (l := List.range (s₁.tcur + 1)) List.nodup_range
        supp_norm [HM, hvRt, hOk.fsRecv_eq, hrec]
        refine ⟨⟨htcur₁,
          fun ep hep => (by
            dsimp only at hep ⊢; rw [Function.update_of_ne (by omega)]; exact hvrGt₁ ep hep),
          fun ss hss => le_trans (hvs₁ ss hss) (Nat.le_succ m), fun ep rs1 hrs1 => ?_,
          by bound_solve [maxForwardJumps]⟩, by omega, hi60, hmLen⟩
        dsimp only at hrs1
        by_cases hep : ep = c.1.1
        · subst hep; rw [Function.update_self] at hrs1; injection hrs1 with hrs1; subst hrs1
          exact hrs'
        · rw [Function.update_of_ne hep] at hrs1
          exact (hvrReach₁ ep rs1 hrs1).mono (Nat.le_succ m)

private theorem commitE_preserves_localVPInv {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} [DecidableEq Pt] {C : Crypto} {ℓ B0 m : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks0 tspec HS Γ Pt RSt γV σV ℓ}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (s : Ctx0 γV Pt σV ℓ)
    (hs : ∀ Q, LocalVPInv m (s.st Q)) (P : Party) (old st' : VP0 γV Pt σV)
    (hst' : LocalVPInv (m + 1) st') (pos : Pos) (es : EState0 γV Pt σV ℓ HS)
    {res : Option (Ctx0 γV Pt σV ℓ) × EState0 γV Pt σV ℓ HS}
    (hmem : res ∈ support ((commitE hk s P old st' pos).run es))
    {s₁ : Ctx0 γV Pt σV ℓ} (hEq : res.1 = some s₁) : ∀ Q, LocalVPInv (m + 1) (s₁.st Q) := by
  supp_norm [commitE, abortE, CryptoGames.SM.Engine.EM]
  rename_i cRes h' hcMem hmem
  rcases cRes with _ | new'
  · supp_solve
  · obtain ⟨htcur, hvS, hvR⟩ :=
      hOk.commit_pres (s.accept P st' pos) P old st' es.h (some new', h') hcMem new' rfl
    supp_norm; intro Q
    by_cases hQP : Q = P
    · subst hQP; simp only [Function.update_self]
      exact ⟨htcur ▸ hst'.tcur_le, fun ep hep => hvR ▸ hst'.vr_gt_none ep (htcur ▸ hep),
        fun ss hss => hst'.vs_le ss (hvS ▸ hss), fun ep rs hrs => hst'.vr_reach ep rs (hvR ▸ hrs),
        by rw [htcur, hvR]; exact hst'.sk_sum_le⟩
    · simp only [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete,
        Function.update_of_ne hQP]
      exact (hs Q).mono (Nat.le_succ m)

private theorem commitE_none_g_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} [DecidableEq Pt] {ℓ : ℕ}
    {hk : Hooks0 tspec HS Γ Pt RSt γV σV ℓ}
    {s : Ctx0 γV Pt σV ℓ} {P : Party} {old st' : VP0 γV Pt σV} {pos : Pos}
    {es es₁ : EState0 γV Pt σV ℓ HS}
    (hcMem : (none, es₁) ∈ support ((commitE hk s P old st' pos).run es)) : es₁.g = es.g := by
  supp_norm [commitE, abortE, CryptoGames.SM.Engine.EM]
  rename_i cRes _ _ hmem
  rcases cRes with _ | _ <;> supp_solve

private theorem reveal_sharedWF_df_cr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n qep q m : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m ≤ q) {γV σV : Type}
    (P : Party) (vp : VP0 γV Pt σV) (hvp : LocalVPInv m vp) (st : Fig8St Pt)
    (hEq : st.tcur = vp.tcur ∧ st.vS = vp.vS ∧ st.vR = vp.vR) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some st) := by
  rcases hEq with ⟨htcur, hvS, hvR⟩
  refine sharedWF_df_cr_some hWin hℓ hq32 hW hPt P st (by rw [htcur]; have := hvp.tcur_le; omega)
    (fun ep hep => by rw [hvR]; exact hvp.vr_gt_none ep (by omega))
    (fun ss hss => by rw [hvS] at hss; have := hvp.vs_le ss hss; omega)
    (fun ep rs hrs => by
      rw [hvR] at hrs; have hR := hvp.vr_reach ep rs hrs; have h1 := hR.1.1
      exact ⟨by bound_solve [maxForwardJumps],
        fun p hp => by have := hR.1.2 p hp; bound_solve [maxForwardJumps]⟩)
    (by rw [htcur, hvR]; have := hvp.sk_sum_le; bound_solve [maxForwardJumps])

private theorem record_localVPInv {γV Pt σV : Type} {ℓ m Δ : ℕ}
    {s₁ : Ctx0 γV Pt σV ℓ} {st₀ : Party → VP0 γV Pt σV} {P : Party} {st' : VP0 γV Pt σV}
    {rec_ : Record (MsgL ℓ) (Fig8C Pt)} {isCh : Bool}
    (hstEq : s₁.st = st₀) (hesNext : ∀ Q, LocalVPInv (m + 1) (st₀ Q))
    (hst' : LocalVPInv (m + 1) st') (Q : Party) :
    LocalVPInv (m + 1) ((s₁.record Δ P st' rec_ isCh).st Q) := by
  dsimp only [CryptoGames.SM.GameState.record]
  by_cases hQP : Q = P
  · subst hQP; simpa using hst'
  · simp only [Function.update_of_ne hQP, hstEq]; exact hesNext Q

section EngineSteps

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Pt γV σV : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {ℓ w n qep q B0 m Δ qepE : ℕ}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey}

/-- Shared `vSend` + `record` closure for `transmitE`, `challE`, and `transmitEBucket`. -/
private theorem vSend_record_step
    {hk : Hooks0 tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) γV σV ℓ}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk)
    (hmq : m + 1 ≤ q) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {es : EState0 γV Pt σV ℓ HS} (hes : ∀ P, LocalVPInv m (es.g.st P))
    {s₁ : Ctx0 γV Pt σV ℓ} (hstEq : s₁.st = es.g.st)
    (P : Party) (pm : MsgL ℓ) (pair : Option (MsgL ℓ × MsgL ℓ)) (r : Option (BitVec 256))
    {vsRes : Option (VP0 γV Pt σV × Fig8C Pt)} {h' : HS}
    (hvsMem : (vsRes, h') ∈ support ((vSend hk s₁ P (s₁.st P) pm pair r).run es.h))
    {res : Option (Fig8C Pt) × EState0 γV Pt σV ℓ HS}
    {Out : Option (Fig8C Pt) → Prop} (hNone : Out none)
    (hOut : ∀ hdr e, hdr.1 < 2 ^ 60 → e.1 < 2 ^ 60 →
      (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25 → Out (some (hdr, e)))
    (hNoneEq : vsRes = none → res.1 = none ∧ res.2.g = es.g)
    (hSomeEq : ∀ st' hdr e, vsRes = some (st', hdr, e) → res.1 = some (hdr, e) ∧
      ∃ rec_ isCh, res.2.g = s₁.record Δ P st' rec_ isCh) :
    Out res.1 ∧ ∀ Q, LocalVPInv (m + 1) (res.2.g.st Q) := by
  have hesNext : ∀ Q, LocalVPInv (m + 1) (es.g.st Q) := fun Q => (hes Q).mono (Nat.le_succ m)
  rcases vsRes with _ | ⟨st', hdr, e⟩
  · obtain ⟨h1, h2⟩ := hNoneEq rfl; rw [h1, h2]; exact ⟨hNone, hesNext⟩
  · obtain ⟨h1, rec_, isCh, h2⟩ := hSomeEq st' hdr e rfl
    obtain ⟨hst', hhdr, he60, heLen⟩ := vSend_localVPInv_and_wf hOk hmq hq32 s₁ P
      (s₁.st P) (hstEq ▸ hes P) pm pair r es.h hvsMem rfl
    rw [h1, h2]; exact ⟨hOut hdr e hhdr he60 heLen, record_localVPInv hstEq hesNext hst'⟩

/-- Shared `vRecv` + `commitE` closure for `injectE`, `injectEB1`, `deliverForgeE`, and
`deliverForgeEB1`. -/
private theorem vRecv_commit_ijdf_step
    {hk : Hooks0 tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) γV σV ℓ}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk)
    (hmq : m + 1 ≤ q) (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {es : EState0 γV Pt σV ℓ HS} (hes : ∀ P, LocalVPInv m (es.g.st P))
    (P : Party) (c : Fig8C Pt) (hser : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    {vrRes : Option (Option (VP0 γV Pt σV × ℕ × ℕ × MsgL ℓ))} {h' : HS}
    (hvrMem : (vrRes, h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h))
    {res : Option (RecvResult (MsgL ℓ)) × EState0 γV Pt σV ℓ HS}
    {Out : Option (RecvResult (MsgL ℓ)) → Prop} (hNone : Out none) (hRej : Out (some .rejected))
    (hAcc : ∀ t' i' pm', t' < 2 ^ 60 → i' < 2 ^ 60 →
      (BitCodec.encode (some pm')).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 →
      Out (some (.accepted t' i' (some pm'))))
    (hNoneEq : vrRes = none → res.1 = none ∧ res.2.g = es.g)
    (hRejEq : vrRes = some none → res.1 = some .rejected ∧ res.2.g = es.g)
    (hSomeEq : ∀ st' t' i' pm', vrRes = some (some (st', t', i', pm')) →
      (res.1 = some .rejected ∧ res.2.g.st = es.g.st) ∨
      ∃ cOut es₁,
        (cOut, es₁) ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run
          { es with h := h' }) ∧
        match cOut with
        | none => res.1 = none ∧ res.2.g = es₁.g
        | some s₁ => res.1 = some (.accepted t' i' (some pm')) ∧ res.2.g = s₁) :
    Out res.1 ∧ ∀ Q, LocalVPInv (m + 1) (res.2.g.st Q) := by
  have hesNext : ∀ Q, LocalVPInv (m + 1) (es.g.st Q) := fun Q => (hes Q).mono (Nat.le_succ m)
  rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
  · obtain ⟨h1, h2⟩ := hNoneEq rfl; rw [h1, h2]; exact ⟨hNone, hesNext⟩
  · obtain ⟨h1, h2⟩ := hRejEq rfl; rw [h1, h2]; exact ⟨hRej, hesNext⟩
  · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
      es.g P (es.g.st P) (hes P) c hser none es.h hvrMem rfl
    rcases hSomeEq st' t' i' pm' rfl with ⟨h1, h2⟩ | ⟨cOut, es₁, hcMem, hOut⟩
    · rw [h1, h2]; exact ⟨hRej, hesNext⟩
    · rcases cOut with _ | s₁
      · obtain ⟨h1, h2⟩ := hOut; rw [h1, h2, commitE_none_g_eq hcMem]; exact ⟨hNone, hesNext⟩
      · obtain ⟨h1, h2⟩ := hOut
        rw [h1, h2]
        exact ⟨hAcc t' i' pm' ht60 hi60 hmLen,
          commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
            ⟨P.other, t', i'⟩ { es with h := h' } hcMem rfl⟩

/-- Shared `reveal` closure for `corrEPaper`, `corrEShiftedPaper`, and `corrEPaperBucket`. -/
private theorem reveal_corr_step
    {hk : Hooks0 tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) γV σV ℓ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q)
    {es : EState0 γV Pt σV ℓ HS} (hes : ∀ P, LocalVPInv m (es.g.st P)) (P : Party)
    {revRes : Option (Fig8St Pt)} {h' : HS}
    (hrevMem : (revRes, h') ∈ support ((hk.reveal es.g P (es.g.st P)).run es.h))
    {res : Option (Fig8St Pt) × EState0 γV Pt σV ℓ HS}
    (hNoneEq : revRes = none → res.1 = none ∧ res.2.g = es.g)
    (hSomeEq : ∀ stOut, revRes = some stOut → res.1 = some stOut ∧ res.2.g.st = es.g.st) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) res.1 ∧ ∀ Q, LocalVPInv (m + 1) (res.2.g.st Q) := by
  have hesNext : ∀ Q, LocalVPInv (m + 1) (es.g.st Q) := fun Q => (hes Q).mono (Nat.le_succ m)
  rcases revRes with _ | stOut
  · obtain ⟨h1, h2⟩ := hNoneEq rfl; rw [h1, h2]; exact ⟨sharedWF_df_default ℓ w n q _, hesNext⟩
  · obtain ⟨h1, h2⟩ := hSomeEq stOut rfl
    have hrevEq := hOk.reveal_pres es.g P (es.g.st P) es.h (some stOut, h') hrevMem stOut rfl
    rw [h1, h2]
    exact ⟨reveal_sharedWF_df_cr hWin hℓ hq32 hW hPt (by omega) P (es.g.st P) (hes P) stOut hrevEq,
      hesNext⟩

local macro "close_ijdf_step" hmem:ident hOk:ident hmq:ident hB0:ident hq32:ident hes:ident
    P:ident c:ident hser:term:max hD:term:max hR:term:max hA:term:max : tactic =>
  `(tactic| (
    rw [run_liftH_bind, mem_support_bind_iff] at $hmem:ident
    rcases $hmem:term with ⟨⟨vrRes, h'⟩, hvrMem, $hmem:ident⟩
    refine vRecv_commit_ijdf_step $hOk $hmq $hB0 $hq32 $hes $P $c $hser hvrMem $hD $hR $hA
      (by intro hEq; subst hEq; supp_norm) (by intro hEq; subst hEq; supp_norm) ?_
    intro st' t' i' pm' hEq; subst hEq; dsimp only at $hmem:ident
    split_ifs at $hmem:ident <;> try (left; supp_norm; done)
    right; rw [StateT.run_bind, mem_support_bind_iff] at $hmem:ident
    rcases $hmem:term with ⟨⟨cOut, es₁⟩, hcMem, $hmem:ident⟩
    exact ⟨cOut, es₁, hcMem, by rcases cOut with _ | s₁ <;> supp_norm⟩))

/-- Step theorem for `implEDFPaper` under `LocalFsHooksOk` and `dfQueryFit`. -/
private theorem implEDFPaper_localVPInv_and_wf
    {hk : Hooks0 tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) γV σV ℓ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q)
    (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (cfg : Config (MsgL ℓ)) (π : Policy) (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es : EState0 γV Pt σV ℓ HS) (hes : ∀ P, LocalVPInv m (es.g.st P))
    {res : (Fig8DFG Pt ℓ).Range t × EState0 γV Pt σV ℓ HS}
    (hmem : res ∈ support ((implEDFPaper hk Δ qepE maxForwardJumps cfg π (.inr t)).run es)) :
    sharedWF_df Pt ℓ w n q t res.1 ∧ ∀ P, LocalVPInv (m + 1) (res.2.g.st P) := by
  have hesNext : ∀ P, LocalVPInv (m + 1) (es.g.st P) := fun P => (hes P).mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q t default ∧ ∀ Q, LocalVPInv (m + 1) (es.g.st Q) :=
    ⟨sharedWF_df_default ℓ w n q t, hesNext⟩
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · change res ∈ support ((transmitE hk Δ qepE π (P, pm, r)).run es) at hmem
    supp_norm [transmitE, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem
    · supp_norm; exact hDflt
    · rcases hep : es.g.epMgmt Δ qepE P r.isSome with _ | s₁
      · supp_norm [hep]; exact hDflt
      · rw [hep] at hmem; dsimp only at hmem
        split_ifs at hmem
        · supp_norm; exact hDflt
        · rw [run_liftH_bind, mem_support_bind_iff] at hmem
          rcases hmem with ⟨⟨vsRes, h'⟩, hvsMem, hmem⟩
          exact vSend_record_step (Δ := Δ) hOk hmq hq32 hes (epMgmt_st_eq hep) P pm none r hvsMem
            (sharedWF_df_default ℓ w n q _) (fun hdr e h1 h2 h3 =>
              sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt (P, pm, r) hdr h1 e h2 h3)
            (by rintro rfl; supp_norm)
            (by rintro st' hdr e rfl; supp_norm; exact ⟨_, _, rfl⟩)
  · change res ∈ support ((challE hk Δ qepE cfg π (P, m₀, m₁, r)).run es) at hmem
    supp_norm [challE, abortE, CryptoGames.SM.Engine.EM]
    generalize (if es.g.b = true then m₁ else m₀) = mCh at hmem
    split_ifs at hmem
    · supp_norm; exact hDflt
    · rcases hep : es.g.epMgmt Δ qepE P r.isSome with _ | s₁
      · supp_norm [hep]; exact hDflt
      · rw [hep] at hmem; dsimp only at hmem
        split_ifs at hmem <;> try (supp_norm; exact hDflt)
        rw [run_liftH_bind, mem_support_bind_iff] at hmem
        rcases hmem with ⟨⟨vsRes, h'⟩, hvsMem, hmem⟩
        exact vSend_record_step (Δ := Δ) hOk hmq hq32 hes (epMgmt_st_eq hep) P _ (some (m₀, m₁)) r
          hvsMem (sharedWF_df_default ℓ w n q _) (fun hdr e h1 h2 h3 =>
            sharedWF_df_ch_of_fs_len hWin hℓ hq32 hW hPt (P, m₀, m₁, r) hdr h1 e h2 h3)
          (by rintro rfl; supp_norm)
          (by rintro st' hdr e rfl; supp_norm; exact ⟨_, _, rfl⟩)
  · have hser := dfQueryFit_dl_ser_le ht
    have hRej : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr (P, c))))) (some .rejected) ∧
        ∀ Q, LocalVPInv (m + 1) (es.g.st Q) :=
      ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
    change res ∈ support ((deliverE hk maxForwardJumps cfg (P, c)).run es) at hmem
    supp_norm [deliverE, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem
    · supp_norm; exact hDflt
    · rcases hit : es.g.inTransit P.other c with _ | r
      · supp_norm [hit]; exact hDflt
      · supp_norm [hit]
        rename_i vrRes h' hvrMem hmem
        rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
        · supp_norm; exact hDflt
        · dsimp only at hmem; split_ifs at hmem <;> (supp_norm; exact hRej)
        · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
            es.g P (es.g.st P) (hes P) c hser (some r) es.h hvrMem rfl
          supp_norm
          rename_i cOut es₁ hcMem hmem
          rcases cOut with _ | s₁
          · supp_norm; rw [commitE_none_g_eq hcMem]; exact hDflt
          · have hs₁Inv := commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
              r.pos { es with h := h' } hcMem rfl
            supp_norm
            refine ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt (P, c) _ ⟨ht60, hi60, ?_⟩,
              fun Q => by split_ifs <;> exact hs₁Inv Q⟩
            split_ifs
            · exact Nat.le_of_lt (by change 1 < _; omega)
            · exact hmLen
  · change res ∈ support ((injectE hk Δ qepE cfg (P, c)).run es) at hmem
    supp_norm [injectE, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem
    · supp_norm; exact hDflt
    · close_ijdf_step hmem hOk hmq hB0 hq32 hes P c (dfQueryFit_ij_ser_le ht)
        (sharedWF_df_default ℓ w n q _)
        (sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial)
        (fun t' i' pm' h1 h2 h3 =>
          sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) _ ⟨h1, h2, h3⟩)
  · change res ∈ support ((corrEPaper hk π P).run es) at hmem
    supp_norm [corrEPaper, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem <;> try (supp_norm; exact hDflt)
    rw [run_liftH_bind, mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨revRes, h'⟩, hrevMem, hmem⟩
    exact reveal_corr_step hWin hℓ hq32 hW hPt hOk hmq hes P hrevMem
      (by rintro rfl; supp_norm) (by rintro stOut rfl; supp_norm; rfl)
  · change res ∈ support ((deliverForgeE hk Δ qepE cfg (P, c, c')).run es) at hmem
    supp_norm [deliverForgeE, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem
    · supp_norm; exact hDflt
    · rcases hit : es.g.inTransit P.other c with _ | r
      · supp_norm [hit]; exact hDflt
      · rw [hit] at hmem; dsimp only at hmem
        split_ifs at hmem
        · supp_norm; exact hDflt
        · close_ijdf_step hmem hOk hmq hB0 hq32 hes P c' (dfQueryFit_df_ser_le ht)
            (sharedWF_df_default ℓ w n q _)
            (sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial)
            (fun t' i' pm' h1 h2 h3 =>
              sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') _ ⟨h1, h2, h3⟩)

/-- Step theorem for `implEDFShiftedPaperGen` under `LocalFsHooksOk` and `dfQueryFit`. -/
private theorem implEDFShiftedPaperGen_localVPInv_and_wf {l tStar : ℕ} {b1 : Bool}
    {hk : Hooks0 tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) γV σV ℓ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q)
    (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (cfg : Config (MsgL ℓ)) (π : Policy) (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es : EState0 γV Pt σV ℓ HS) (hes : ∀ P, LocalVPInv m (es.g.st P))
    {res : (Fig8DFG Pt ℓ).Range t × EState0 γV Pt σV ℓ HS}
    (hmem : res ∈ support
      ((implEDFShiftedPaperGen b1 l hk Δ qepE maxForwardJumps tStar cfg π (.inr t)).run es)) :
    sharedWF_df Pt ℓ w n q t res.1 ∧ ∀ P, LocalVPInv (m + 1) (res.2.g.st P) := by
  have hesNext : ∀ P, LocalVPInv (m + 1) (es.g.st P) := fun P => (hes P).mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q t default ∧ ∀ Q, LocalVPInv (m + 1) (es.g.st Q) :=
    ⟨sharedWF_df_default ℓ w n q t, hesNext⟩
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π _ ht es hes hmem
  · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π _ ht es hes hmem
  · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π _ ht es hes hmem
  · cases b1
    · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π _ ht es hes hmem
    · change res ∈ support ((injectEB1 hk qepE tStar cfg (P, c)).run es) at hmem
      supp_norm [injectEB1, abortE, CryptoGames.SM.Engine.EM]
      split_ifs at hmem
      · supp_norm; exact hDflt
      · close_ijdf_step hmem hOk hmq hB0 hq32 hes P c (dfQueryFit_ij_ser_le ht)
          (sharedWF_df_default ℓ w n q _)
          (sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial)
          (fun t' i' pm' h1 h2 h3 =>
            sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) _ ⟨h1, h2, h3⟩)
  · change res ∈ support ((corrEShiftedPaper l hk π P).run es) at hmem
    supp_norm [corrEShiftedPaper, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem <;> try (supp_norm; exact hDflt)
    rw [run_liftH_bind, mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨revRes, h'⟩, hrevMem, hmem⟩
    exact reveal_corr_step hWin hℓ hq32 hW hPt hOk hmq hes P hrevMem
      (by rintro rfl; supp_norm)
      (by rintro stOut rfl; supp_norm; unfold afterCorrShifted; split_ifs <;> rfl)
  · cases b1
    · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π _ ht es hes hmem
    · change res ∈ support ((deliverForgeEB1 hk qepE tStar cfg (P, c, c')).run es) at hmem
      supp_norm [deliverForgeEB1, abortE, CryptoGames.SM.Engine.EM]
      split_ifs at hmem
      · supp_norm; exact hDflt
      · rcases hit : es.g.inTransit P.other c with _ | r
        · supp_norm [hit]; exact hDflt
        · rw [hit] at hmem; dsimp only at hmem
          split_ifs at hmem
          · supp_norm; exact hDflt
          · close_ijdf_step hmem hOk hmq hB0 hq32 hes P c' (dfQueryFit_df_ser_le ht)
              (sharedWF_df_default ℓ w n q _)
              (sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial)
              (fun t' i' pm' h1 h2 h3 =>
                sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') _ ⟨h1, h2, h3⟩)

/-- Step theorem for `implEDFPaperBucketRaw` under `LocalFsHooksOk` and `dfQueryFit`. -/
private theorem implEDFPaperBucketRaw_localVPInv_and_wf
    {hk : Hooks0 tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) γV σV ℓ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q)
    (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (cfg : Config (MsgL ℓ)) (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es : EState0 γV Pt σV ℓ HS) (hes : ∀ P, LocalVPInv m (es.g.st P))
    {res : (Fig8DFG Pt ℓ).Range t × EState0 γV Pt σV ℓ HS}
    (hmem : res ∈ support ((implEDFPaperBucketRaw hk Δ qepE maxForwardJumps cfg (.inr t)).run es)) :
    sharedWF_df Pt ℓ w n q t res.1 ∧ ∀ P, LocalVPInv (m + 1) (res.2.g.st P) := by
  have hesNext : ∀ P, LocalVPInv (m + 1) (es.g.st P) := fun P => (hes P).mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q t default ∧ ∀ Q, LocalVPInv (m + 1) (es.g.st Q) :=
    ⟨sharedWF_df_default ℓ w n q t, hesNext⟩
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · change res ∈ support ((transmitEBucket hk Δ qepE (P, pm, r)).run es) at hmem
    supp_norm [transmitEBucket, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem
    · supp_norm; exact hDflt
    · rcases hep : es.g.epMgmt Δ qepE P r.isSome with _ | s₁
      · supp_norm [hep]; exact hDflt
      · rw [hep] at hmem; dsimp only at hmem
        rw [run_liftH_bind, mem_support_bind_iff] at hmem
        rcases hmem with ⟨⟨vsRes, h'⟩, hvsMem, hmem⟩
        exact vSend_record_step (Δ := Δ) hOk hmq hq32 hes (epMgmt_st_eq hep) P pm none r hvsMem
          (sharedWF_df_default ℓ w n q _) (fun hdr e h1 h2 h3 =>
            sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt (P, pm, r) hdr h1 e h2 h3)
          (by rintro rfl; supp_norm)
          (by rintro st' hdr e rfl; supp_norm; exact ⟨_, _, rfl⟩)
  · change res ∈ support ((challEBucket (P, m₀, m₁, r)).run es) at hmem
    supp_norm [challEBucket]; exact hDflt
  · change res ∈ support
      ((implEDFPaper hk Δ qepE maxForwardJumps cfg ⟨true, none, 0⟩ (.inr (.inl (.inl (.inl (.inr (P, c))))))).run es)
      at hmem
    exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg ⟨true, none, 0⟩
      (.inl (.inl (.inl (.inr (P, c))))) ht es hes hmem
  · change res ∈ support
      ((implEDFPaper hk Δ qepE maxForwardJumps cfg ⟨true, none, 0⟩ (.inr (.inl (.inl (.inr (P, c)))))).run es)
      at hmem
    exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg ⟨true, none, 0⟩
      (.inl (.inl (.inr (P, c)))) ht es hes hmem
  · change res ∈ support ((corrEPaperBucket hk P).run es) at hmem
    supp_norm [corrEPaperBucket, abortE, CryptoGames.SM.Engine.EM]
    split_ifs at hmem
    · supp_norm; exact hDflt
    · rw [run_liftH_bind, mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨revRes, h'⟩, hrevMem, hmem⟩
      exact reveal_corr_step hWin hℓ hq32 hW hPt hOk hmq hes P hrevMem
        (by rintro rfl; supp_norm) (by rintro stOut rfl; supp_norm; rfl)
  · change res ∈ support
      ((implEDFPaper hk Δ qepE maxForwardJumps cfg ⟨true, none, 0⟩ (.inr (.inr (P, c, c')))).run es)
      at hmem
    exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg ⟨true, none, 0⟩
      (.inr (P, c, c')) ht es hes hmem

end EngineSteps

end LocalFsEngine

/-! ## 4. Concrete Hook Instantiations & Shallow Reduction `DslRedWFit` Proofs -/

section HookInstances

section HookOkInstances

variable {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto) (ℓ B0 : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

private theorem initRecv_rsReachB (k : BitVec 256) :
    RSReachB maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver k) ∧
    ((fsAtomicB C ℓ encT idOf B0).initReceiver k).skippedKeys = [] :=
  ⟨RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps k, rfl⟩

private theorem localFsHooksOk_hooksCKA (Δcka : ℕ) (mo : Mode) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksCKA (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka mo) where
  startSend_ss _ _ _ _ _ _ _ _ hmem _ _ _ _ hEq := by
    supp_solve! [hooksCKA, HM, cacheC, fsAtomicB, fsAtomic, fromAEADPRG]
  startRecv_rs ctx P t γv σ Tn h :=
    hooksCKA_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka mo
      (initRecv_rsReachB C ℓ B0 encT idOf) ctx P t γv σ Tn h
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ _ _ _ _ _ hmem _ hEq := by supp_solve! [hooksCKA, HM]
  reveal_pres _ _ _ _ _ hmem _ hEq := by supp_solve! [hooksCKA, HM]

private theorem localFsHooksOk_hooksCKAShifted (l tStarH : ℕ) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
        l tStarH) where
  startSend_ss _ _ _ _ _ _ _ _ hmem _ _ _ _ hEq := by
    supp_solve! [hooksCKAShifted, HM, cacheCShifted, setγPreShifted, fsAtomicB, fsAtomic,
      fromAEADPRG]
  startRecv_rs ctx P t γv σ Tn h :=
    hooksCKAShifted_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
      l tStarH (initRecv_rsReachB C ℓ B0 encT idOf) ctx P t γv σ Tn h
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ _ _ _ _ _ hmem _ hEq := by supp_solve! [hooksCKAShifted, HM, setγPreShifted]
  reveal_pres _ _ _ _ _ hmem _ hEq := by supp_solve! [hooksCKAShifted, HM]

private theorem startRecv_hooksCKABucket_df_eq {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [SampleableType CCoins] (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (tL : Option ℕ) (par : Bool) (ctx : Ctx (Option Γ) T Sig SS RS M E)
    (P : Party) (t : ℕ) (γv : Option Γ) (σ : Sig) (Tn : T) :
    (hooksCKABucket cka prng fs Δcka tL par).startRecv ctx P t γv σ Tn =
      (hooksCKA cka prng fs Δcka
        ⟨true, tL, if inStage2Bucket Δcka tL par t then t else t + 1⟩).startRecv
        ctx P t γv σ Tn := by
  apply StateT.ext; intro h
  dsimp only [hooksCKABucket, hooksCKA, HM]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.cache t with
  | none => cases hb : inStage2Bucket Δcka tL par t <;> simp; rfl
  | some pair =>
    rcases pair with ⟨Tc, Ik⟩
    by_cases hTc : Tc = Tn
    · simp [hTc]
    · cases hb : inStage2Bucket Δcka tL par t <;> simp [hTc]; rfl

private theorem localFsHooksOk_hooksCKABucket (Δcka : ℕ) (tL : Option ℕ) (par : Bool) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksCKABucket (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
        Δcka tL par) where
  startSend_ss := (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka ⟨true, tL, 0⟩).startSend_ss
  startRecv_rs ctx P t γv σ Tn h res hmem γ' σ' rs hEq := by
    rw [startRecv_hooksCKABucket_df_eq] at hmem
    exact (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka _).startRecv_rs
      ctx P t γv σ Tn h res hmem γ' σ' rs hEq
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres := (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka ⟨true, tL, 0⟩).commit_pres
  reveal_pres := (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka ⟨true, tL, 0⟩).reveal_pres

private theorem localFsHooksOk_hooksPRNG (mo : Mode) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksPRNG (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo) where
  startSend_ss _ _ _ _ _ _ _ _ hmem _ _ _ _ hEq := by
    supp_solve! [hooksPRNG, HM, fsAtomicB, fsAtomic, fromAEADPRG]
  startRecv_rs ctx P t γ σv Tn h :=
    hooksPRNG_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo
      (initRecv_rsReachB C ℓ B0 encT idOf) ctx P t γ σv Tn h
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ _ _ _ _ _ hmem _ hEq := by supp_solve [hooksPRNG, HM]
  reveal_pres _ _ _ _ _ hmem _ hEq := by supp_solve! [hooksPRNG, HM]

private theorem localFsHooksOk_hooksPRNGBucketHybrid (Δbucket qepE : ℕ)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksPRNGBucketHybridGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) Δbucket qepE tL par t0) where
  startSend_ss _ _ _ _ _ r0 _ _ hmem _ _ _ _ hEq := by
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem <;> cases r0 <;> supp_solve! [fsAtomicB, fsAtomic, fromAEADPRG]
  startRecv_rs _ _ t0 _ σv0 _ h0 _ hmem _ _ rs hEq := by
    suffices ∃ k, rs = (fsAtomicB C ℓ encT idOf B0).initReceiver k by
      obtain ⟨k, rfl⟩ := this; exact initRecv_rsReachB C ℓ B0 encT idOf k
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hc : h0.cache t0 with _ | ⟨tCached, σc, kVal⟩ <;> simp only [hc] at hmem <;> split_ifs at hmem
    all_goals
      first
      | (simp only [StateT.run_bind, mem_support_bind_iff] at hmem
         rcases hmem with ⟨⟨rOut, _⟩, _, hmem⟩
         rcases rOut with _ | ⟨_, kOut⟩ <;> supp_norm [HM, exists_apply_eq_apply'])
      | (rcases hrc : resolveCorrRoot h0 (t0 - 1) σv0 with _ | _ <;>
          (simp only [hrc] at hmem; supp_norm [HM, exists_apply_eq_apply']))
      | supp_norm [HM, exists_apply_eq_apply']
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ _ _ _ _ _ hmem _ hEq := by supp_solve [hooksPRNGBucketHybridGen, HM]
  reveal_pres _ _ vp h0 _ hmem _ hEq := by
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hrc : resolveCorrRoot h0 vp.tcur vp.root with _ | σ <;>
      simp only [hrc] at hmem <;> split_ifs at hmem <;> supp_solve! [realParty]

private theorem localFsHooksOk_hooksPRNGBucketSplit (Δbucket qepE : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksPRNGBucketSplitGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) Δbucket qepE tL par gMain t0) := by
  have hHyb := localFsHooksOk_hooksPRNGBucketHybrid Dh encPt C ℓ B0 encT idOf Δbucket qepE tL par t0
  unfold hooksPRNGBucketSplitGen
  cases gMain
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hHyb.startSend_ss, hHyb.startRecv_rs, hHyb.fsSend_eq, hHyb.fsRecv_eq,
      hHyb.commit_pres, fun _ _ _ _ _ hmem _ hEq => by
        supp_solve! [hooksPRNGBucketForgedHdrGen, HM]⟩
  · simp only [↓reduceIte]
    refine ⟨hHyb.startSend_ss, fun _ _ _ _ _ _ _ _ hmem _ _ rs hEq => ?_,
      hHyb.fsSend_eq, hHyb.fsRecv_eq, hHyb.commit_pres, hHyb.reveal_pres⟩
    suffices ∃ k, rs = (fsAtomicB C ℓ encT idOf B0).initReceiver k by
      obtain ⟨k, rfl⟩ := this; exact initRecv_rsReachB C ℓ B0 encT idOf k
    supp_solve! [hooksPRNGBucketMainGen, HM]

end HookOkInstances

/-! ### Helper agreement lemmas for `hooksCKABucketParPaperC` and `redPRNGAuthDFPaperBucketSplitProg` -/

private theorem caseOpt_eval_eq {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' (.opt a)) (n : Expr O' Γ' b) (s : Expr O' (a :: Γ') b) (ρ : Env Γ') :
    (Expr.caseOpt e n s).eval ρ =
      match e.eval ρ with | none => n.eval ρ | some x => s.eval (.cons x ρ) := rfl

private theorem mem_support_withWinEpDF_raw {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {St Msg Coins C S' : Type} (ctEpoch : C → ℕ) (hasWin : S' → Bool)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins C) (StateT S' (TComp TSpec)))
    (q : (unifSpec + specDF St Msg Coins C).Domain)
    (s : S') (winEp : Option ℕ) (u : (unifSpec + specDF St Msg Coins C).Range q)
    (s₁ : S') (winEp₁ : Option ℕ)
    (hmem : (u, (s₁, winEp₁)) ∈ support ((withWinEpDF ctEpoch hasWin impl q).run (s, winEp))) :
    (u, s₁) ∈ support ((impl q).run s) := by
  supp_solve [withWinEpDF]

/-! ### Shallow `DslRedWFit` proofs for the 6 CKA / PRNG `Prog` families -/

private theorem fsAtomicB_receive_le_B0 {Pt : Type} (C : Crypto) (ℓ q : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {rs rs' : RS256}
    {hdr : Header Pt} {e : Ct0} {i : ℕ} {m : MsgL ℓ} (hVR : RSReach maxForwardJumps q rs)
    (hrec : (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).receive rs hdr e =
      some (rs', i, m)) : i ≤ (q + 1) * (maxForwardJumps + 1) := by
  dsimp only [fsAtomicB, fsAtomic] at hrec
  have hrsTake : RSReach maxForwardJumps q
      { rs with skippedKeys := rs.skippedKeys.take ((q + 1) * (maxForwardJumps + 1)) } :=
    ⟨hVR.1, fun kv hkv => hVR.2 kv (List.mem_of_mem_take hkv)⟩
  exact (RSReach.receive ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps q hrsTake hrec).1

section DslRedWFitProgs

variable {ℓ w n qep q : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private abbrev ckaIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev prngIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev ckaCd (ℓ : ℕ) (Pt : Type) :=
  ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0

private abbrev SMInv {γV σV HS : Type} (q k : ℕ) (es : EState0 γV Pt σV ℓ HS) : Prop :=
  SMEngineInv (q + 1) q k es.g ∧ SMVRInv (RSReach maxForwardJumps) q k es.g ∧
  ∀ P, LocalVPInv (q - k) (es.g.st P)

/-- Shared support-invariant lift from an abstract state-monad step to `DslRedWFit`. -/
private theorem dslRedWFit_sm_paper_core {S : Sig} {O : Ops S} {ι : Type}
    {Tspec : OracleSpec.{0, 0} ι} {If : Iface S (unifSpec + Tspec)}
    {Cd : GameCodec S (Fig8DFG Pt ℓ)}
    {R0 : CostedReduction O If (Fig8DFG Pt ℓ) Cd .unit .unit .bool .bool}
    {σE : Type} (encS : σE → R0.σ.denote) (inv : ℕ → σE → Prop)
    (initRaw : OracleComp (unifSpec + Tspec) σE)
    (hInitEq : R0.init.eval (.cons () .nil) = (fun es₀ => ((), encS es₀)) <$> initRaw)
    (hInitInv : ∀ es₀ ∈ support initRaw, inv q es₀)
    (stepRaw : ∀ (t : (Fig8DFG Pt ℓ).Domain),
      StateT σE (OracleComp (unifSpec + Tspec)) ((unifSpec + Fig8DFG Pt ℓ).Range (.inr t)))
    (hStepEq : ∀ k < q, ∀ t, dfQueryFit Pt ℓ n t → ∀ es, inv (k + 1) es →
      (R0.impl (.inr t)).run (encS es) =
        (@id ((unifSpec + Fig8DFG Pt ℓ).Range (.inr t) × R0.σ.denote) ∘ Prod.map id encS) <$>
          (stepRaw t).run es)
    (hStepInv : ∀ k < q, ∀ t, dfQueryFit Pt ℓ n t → ∀ es, inv (k + 1) es →
      ∀ ans es', (ans, es') ∈ support ((stepRaw t).run es) →
      sharedWF_df Pt ℓ w n q t ans ∧ inv k es') :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R0 := by
  refine dslRedWFit_of_supportInv (sharedWF_df_default ℓ w n q)
    (fun k sR => ∃ es, sR = encS es ∧ inv k es) ?_ ?_
  · intro p hp; erw [hInitEq, support_map] at hp
    obtain ⟨es₀, hes₀, rfl⟩ := hp; exact ⟨es₀, rfl, hInitInv es₀ hes₀⟩
  · intro k hkLt t ht sR ⟨es, hsR, hI⟩ p hp
    rw [hsR, hStepEq k hkLt t ht es hI, support_map] at hp
    obtain ⟨⟨ans, es'⟩, hmem, rfl⟩ := hp
    obtain ⟨hWF, hI'⟩ := hStepInv k hkLt t ht es hI ans es' hmem
    exact ⟨hWF, es', rfl, hI'⟩

section ConcreteProgs

variable (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

private abbrev B0f (q : ℕ) : ℕ := (q + 1) * (maxForwardJumps + 1)

private theorem initRecv_rsReach (B0 : ℕ) (k : BitVec 256) :
    RSReach maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver k) :=
  RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps k

private theorem ckaStartRecvBucketParPaperC_eval_local (B Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ'
      (@ckaHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0))
    (ctxE pE tE γvE σE tnE) (ρ : Env Γ') (h : CKAState Pt Pt)
    (ctx : Ctx0 (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt)) Pt (BitVec 256) ℓ)
    (P : Party) (hh : hE.eval ρ = ckaHsEnc h) :
    ((hooksCKABucketParPaperC B Δcka (3 + Δcka) tL par :
        CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B)
          (ckaIf ℓ Pt) _ _ _ _ _).startRecv hE ctxE pE tE γvE σE tnE).eval ρ =
      Prod.map id ckaHsEnc <$>
        ((hooksCKABucket (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B)
            Δcka tL par).startRecv ctx P (tE.eval ρ) (γvE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  let OO := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B
  dsimp only [hooksCKABucketParPaperC, ckaStartRecvBucketParPaperAnsE, hooksCKABucket]
  simp only [eval_ret, pair_eval, letE_eval, hh, StateT.run_bind, StateT.run_get, pure_bind]
  set t : ℕ := tE.eval ρ; set γv := γvE.eval ρ; set σ := σE.eval ρ; set Tn := tnE.eval ρ
  set ρ₁ := Env.cons (t := .prod (@ckaHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0)
    (.prod .nat (.prod (.opt (.base CKASort.γ)) (.prod (.base CKASort.sig) (.base CKASort.t)))))
    (ckaHsEnc h, t, γv, σ, Tn) ρ
  change (pure ((Expr.caseOpt _ _ _).eval ρ₁, ckaHsEnc h) :
    TComp (CryptoGames.CKA.spec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt) _) = _
  have hHonest : (Expr.caseOpt (.tget (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))) .none
        (.ite (Expr.op (O := OO) CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
          (.some (.snd .v0)) .none)).eval ρ₁ =
      (match h.cache t with | some (Tc, Ik) => if Tc = Tn then some Ik else none | none => none) := by
    have hGet : (Expr.tget (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))).eval ρ₁ = h.cache t := rfl
    rw [caseOpt_eval_eq, hGet]
    rcases h.cache t with _ | ⟨Tc, Ik⟩
    · rfl
    · simp only [ρ₁, OO, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps, ckaOps, Expr.eval,
        Expr.v0, Expr.v1, BEq.beq]
      by_cases hEq : Tc = Tn <;> simp [hEq]
  rw [caseOpt_eval_eq, hHonest]
  have hCond : (validGuessBucketParPaperE (O' := OO) (3 + Δcka) tL par
      (.fst (.snd (Expr.v0 (O := OO))))).eval ρ₁ = inStage2Bucket Δcka tL par t := by
    have hEq := validGuessBucketParPaperE_eval (O' := OO) (3 + Δcka) tL par
      (.fst (.snd (Expr.v0 (O := OO)))) ρ₁
    have ht₁ : (Expr.fst (.snd (Expr.v0 (O := OO)))).eval ρ₁ = t := rfl
    rw [ht₁] at hEq; simpa [inStage2Bucket, inStage2BucketGen] using hEq
  rcases h.cache t with _ | ⟨Tc, Ik⟩
  on_goal 2 => dsimp only; by_cases hEq : Tc = Tn
  on_goal 2 =>
    simp only [hEq, ↓reduceIte]
    rcases γv with _ | γ <;> (simp only [StateT.run_pure, map_pure, Prod.map, id_eq]; rfl)
  on_goal 2 => simp only [hEq, ↓reduceIte]
  all_goals
    rw [ite_eval, hCond]
    by_cases hAdm : inStage2Bucket Δcka tL par t = true
    · simp only [hAdm, ↓reduceIte]
      rcases γv with _ | γ <;> (simp only [StateT.run_pure, map_pure, Prod.map, id_eq]; rfl)
    · simp only [hAdm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]; rfl

private theorem hooksCKABucketParPaperC_agrees_local (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (hVRHk : HooksVRInv (RSReach maxForwardJumps)
      (hooksCKABucket (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf (B0f q)) Δcka tL par)) :
    HooksCAgrees ckaHsEnc (fun _ => True) (HBoundedPost := fun _ => True)
      (VROk := RSReach maxForwardJumps q)
      (hooksCKABucketParPaperC (B0f q) Δcka (3 + Δcka) tL par :
        CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
          (ckaIf ℓ Pt) _ _ _ _ _)
      (hooksCKABucket (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf (B0f q)) Δcka tL par) where
  hBounded_post _ _ := trivial
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P _ hh _ hp :=
    ckaStartSendC_eval (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q))
      rfl rfl rfl rfl Δcka ⟨true, tL, 0⟩ hE ctxE pE tE γE σE rE ρ h ctx P hh hp
  startSend_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_eval hE ctxE pE tE γvE σE tnE ρ h ctx P _ hh _ _ :=
    ckaStartRecvBucketParPaperC_eval_local C Dh encPt encT idOf lam (B0f q) Δcka tL par
      hE ctxE pE tE γvE σE tnE ρ h ctx P hh
  startRecv_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_vrOk ctx P t γ σ Tn h _ res hmem γ' σ' rs hEq := by
    rw [startRecv_hooksCKABucket_df_eq] at hmem
    exact hooksCKA_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsAtomicB C ℓ encT idOf (B0f q)) Δcka _
      (fun k => hVRHk.mono (Nat.zero_le q) (initRecv_rsReach C encT idOf (B0f q) k))
      ctx P t γ σ Tn h res hmem γ' σ' rs hEq
  fsSend_eval hE _ _ _ ssE hdrE mE _ ρ h _ _ _ hh _ _ := by
    simp only [hooksCKABucketParPaperC, ckaFsSendC, hooksCKABucket, hooksCKA, eval_ret, ckaOps,
      hh, StateT.run_pure, map_pure, Prod.map, id_eq, Expr.eval]
  fsRecv_eval hE _ _ _ rsE hdrE eE _ ρ h _ _ _ _ hVR hh _ _ _ := by
    simp only [hooksCKABucketParPaperC, ckaFsRecvC, hooksCKABucket, hooksCKA, eval_ret, ckaOps,
      hh, StateT.run_pure, map_pure, Prod.map, id_eq, Expr.eval]
    congr 2
    rcases hrc : (fsAtomicB C ℓ encT idOf (B0f q)).receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ)
      with _ | ⟨rs', i, m⟩
    · rfl
    · simp [Nat.min_eq_left (fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR hrc)]
  fsRecv_bounded _ _ _ _ _ _ _ _ _ _ _ := trivial
  commit_eval hE ctxE pE oldE newE ρ h ctx P old new _ hh _ hp hold hnew :=
    ckaCommitC_eval (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q))
      Δcka ⟨true, tL, 0⟩ hE ctxE pE oldE newE ρ h ctx P old new hh hp hold hnew
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh _ hp hvp :=
    ckaRevealC_eval (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q))
      Δcka ⟨true, tL, 0⟩ hE ctxE pE vpE ρ h ctx P vp hh hp hvp

private theorem comp_eval_bind_ret_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t u : Ty S}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind (Comp.ret e) k).eval ρ = k.eval (.cons (e.eval ρ) ρ) := by
  dsimp only [Comp.eval]; exact pure_bind _ _

private theorem comp_eval_caseSum_inl_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    {e : Expr O Γ (.sum t₁ t₂)} {l₁ l₂ : Comp O I (t₁ :: Γ) u} {r₁ r₂ : Comp O I (t₂ :: Γ) u}
    {ρ : Env Γ} {v : t₁.denote} (he : e.eval ρ = .inl v)
    (h : l₁.eval (.cons v ρ) = l₂.eval (.cons v ρ)) :
    (Comp.caseSum e l₁ r₁).eval ρ = (Comp.caseSum e l₂ r₂).eval ρ := by
  dsimp only [Comp.eval]; rw [he]; exact h

private theorem comp_eval_caseSum_inr_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    {e : Expr O Γ (.sum t₁ t₂)} {l₁ l₂ : Comp O I (t₁ :: Γ) u} {r₁ r₂ : Comp O I (t₂ :: Γ) u}
    {ρ : Env Γ} {v : t₂.denote} (he : e.eval ρ = .inr v)
    (h : r₁.eval (.cons v ρ) = r₂.eval (.cons v ρ)) :
    (Comp.caseSum e l₁ r₁).eval ρ = (Comp.caseSum e l₂ r₂).eval ρ := by
  dsimp only [Comp.eval]; rw [he]; exact h

private theorem splitHandle_eq_bucketHandle_nonIjDf (qepE t0 : ℕ) (tL : Option ℕ)
    (par gMain : Bool)
    (s0 : (@prngBucketEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0).denote ×
      Option ℕ)
    (t : (Fig8DFG Pt ℓ).Domain)
    (ht : match t with | .inl (.inl (.inr _)) | .inr _ => False | _ => True) :
    let OOev := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)
    let hkC : CryptoGames.SM.Engine.HooksC OOev (prngIf ℓ Pt) _ _ _ _ _ :=
      hooksPRNGBucketSplitPaperC (q + 1) (B0f q) (3 + 1) qepE tL par gMain t0
    let cfgC : CryptoGames.SM.Engine.ConfigEC OOev := bucketParPaperAuthCfgEC (3 + 1) tL par
    ((redPRNGAuthDFPaperBucketSplitProgGen (q + 1) (B0f q) 1 (3 + 1) qepE maxForwardJumps
        tL par gMain t0 :
      CostedReduction OOev (prngIf ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).handle).eval
        (.cons s0 (.cons ((ckaCd ℓ Pt).qenc t) .nil)) =
      (bucketHandleDFPaperC hkC (q + 1) (2 + 1) qepE maxForwardJumps cfgC .v0 .v1).eval
        (.cons s0 (.cons ((ckaCd ℓ Pt).qenc t) .nil)) := by
  intro OOev hkC cfgC
  dsimp only [hkC, cfgC, redPRNGAuthDFPaperBucketSplitProgGen, bucketHandleDFPaperC,
    bucketHandleDFByCorrC]
  rw [comp_eval_bind_ret_local, comp_eval_bind_ret_local]
  rcases t with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · dsimp only [ckaCd, ckaSMCodecDF, CryptoGames.CKA.ckaSMCodec]
    exact comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inl_eq rfl rfl))
  · dsimp only [ckaCd, ckaSMCodecDF, CryptoGames.CKA.ckaSMCodec]
    exact comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inl_eq rfl rfl))
  · dsimp only [ckaCd, ckaSMCodecDF, CryptoGames.CKA.ckaSMCodec]
    exact comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inl_eq rfl rfl))
  · exact ht.elim
  · dsimp only [ckaCd, ckaSMCodecDF, CryptoGames.CKA.ckaSMCodec]
    exact comp_eval_caseSum_inl_eq rfl (comp_eval_caseSum_inr_eq rfl rfl)
  · exact ht.elim

private theorem rdecDF_splitHandle_fst_eval_local (qepE t0 m : ℕ) (tL : Option ℕ) (par gMain : Bool)
    (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep (q + 1) (m + 1))
      (HBoundedPost := prngBucketHBoundedStep (q + 1) m) (VROk := RSReach maxForwardJumps q)
      (hooksPRNGBucketSplitPaperC (q + 1) (B0f q) (3 + 1) qepE tL par gMain t0 :
        CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
          (prngIf ℓ Pt) _ _ _ _ _)
      (hooksPRNGBucketSplitGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf (B0f q)) (3 + 1) qepE tL par gMain t0))
    (es : EState0 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (Option (BitVec 256)) ℓ
      (PRNGBucketState Pt (BitVec 256) (BitVec 256) Pt))
    (winEp : Option ℕ) (t : (Fig8DFG Pt ℓ).Domain)
    (hHB : prngBucketHBoundedStep (q + 1) (m + 1) es.h)
    (hBound : SMStateBoundedEngine (q + 1) es.g)
    (hVR : ∀ P t₁ v, (es.g.st P).vR t₁ = some v → RSReach maxForwardJumps q v) :
    ((fun p => ((ckaCd ℓ Pt).rdec t p.1, p.2.1)) <$>
      ((redPRNGAuthDFPaperBucketSplitProgGen (q + 1) (B0f q) 1 (3 + 1) qepE maxForwardJumps
        tL par gMain t0 :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt)
            (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).handle).eval
        (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((ckaCd ℓ Pt).qenc t) .nil))) =
      Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
        ((implEDFPaperBucketRaw
            (hooksPRNGBucketSplitGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
              (fsAtomicB C ℓ encT idOf (B0f q)) (3 + 1) qepE tL par gMain t0)
            (2 + 1) qepE maxForwardJumps (bucketAuthCfg (Msg := MsgL ℓ) 1 tL par)) (.inr t)).run es := by
  let OOev := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)
  let hkC : CryptoGames.SM.Engine.HooksC OOev (prngIf ℓ Pt) _ _ _ _ _ :=
    hooksPRNGBucketSplitPaperC (q + 1) (B0f q) (3 + 1) qepE tL par gMain t0
  let hk := hooksPRNGBucketSplitGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
    (fsAtomicB C ℓ encT idOf (B0f q)) (3 + 1) qepE tL par gMain t0
  let cfg := bucketAuthCfg (Msg := MsgL ℓ) 1 tL par
  let cfgC : CryptoGames.SM.Engine.ConfigEC OOev := bucketParPaperAuthCfgEC (3 + 1) tL par
  let splitH := (redPRNGAuthDFPaperBucketSplitProgGen (q + 1) (B0f q) 1 (3 + 1) qepE
    maxForwardJumps tL par gMain t0 :
      CostedReduction OOev (prngIf ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).handle
  let ρ₀ : Env [.prod (@prngBucketEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0)
      (.opt .nat), (ckaCd ℓ Pt).Q] :=
    .cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((ckaCd ℓ Pt).qenc t) .nil)
  have hPaperFst : ((fun p => ((ckaCd ℓ Pt).rdec t p.1, p.2.1)) <$>
        (bucketHandleDFPaperC hkC (q + 1) (2 + 1) qepE maxForwardJumps cfgC .v0 .v1).eval ρ₀) =
      Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
        ((implEDFPaperBucketRaw hk (2 + 1) qepE maxForwardJumps cfg) (.inr t)).run es := by
    have hPaper := congrArg (Functor.map (Prod.map id Prod.fst))
      (rdecDF_bucketHandleDFPaperC_eval rfl prngBucketHsEnc
        (prngBucketHBoundedStep (q + 1) (m + 1)) hkC hk hHk (q + 1) (2 + 1) qepE maxForwardJumps
        cfgC cfg (bucketParPaperAuthCfgEC_agrees 1 tL par) rfl rfl rfl rfl .v0 .v1 ρ₀ es winEp t
        hHB hBound hVR rfl rfl)
    simp only [Functor.map_map, Prod.map, id_eq] at hPaper
    refine hPaper.trans ?_
    unfold implEDFPaperBucket withWinEpDF
    simp only [StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
      Prod.map, id_eq]
  have hVpEnc : @vpTblEnc (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
      Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) SS256 RS256 (MsgL ℓ) Ct0
      (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) = prngVpEnc := rfl
  rcases t with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact (congrArg _ (splitHandle_eq_bucketHandle_nonIjDf C Dh encPt encT idOf lam qepE t0 tL par
      gMain (esEnc prngVpEnc prngBucketHsEnc es, winEp) _ trivial)).trans hPaperFst
  · exact (congrArg _ (splitHandle_eq_bucketHandle_nonIjDf C Dh encPt encT idOf lam qepE t0 tL par
      gMain (esEnc prngVpEnc prngBucketHsEnc es, winEp) _ trivial)).trans hPaperFst
  · exact (congrArg _ (splitHandle_eq_bucketHandle_nonIjDf C Dh encPt encT idOf lam qepE t0 tL par
      gMain (esEnc prngVpEnc prngBucketHsEnc es, winEp) _ trivial)).trans hPaperFst
  · dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, Comp.eval, Expr.eval,
      Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, ρ₀,
      ckaCd, ckaSMCodecDF, CryptoGames.CKA.ckaSMCodec]
    rw [pure_bind]; dsimp only
    rw [injectEC_eval prngBucketHsEnc (prngBucketHBoundedStep (q + 1) (m + 1)) hkC hk hHk
        (q + 1) (2 + 1) qepE cfgC cfg (bucketParPaperAuthCfgEC_agrees 1 tL par) rfl rfl _ _ _
        es P c hHB hBound (hVR P) rfl rfl, hVpEnc]
    change _ = Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
      (injectE hk (2 + 1) qepE cfg (P, c)).run es
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
    refine bind_congr fun ⟨out, es'⟩ => ?_
    have hOut : (ckaCd ℓ Pt).rdec (.inl (.inl (.inr (P, c))))
        (.inl (.inl (.inr (Option.map smRrEnc out)))) = out := by
      rcases out with _ | (_ | ⟨m1, i1, m2⟩) <;> rfl
    exact congrArg pure (Prod.ext hOut rfl)
  · exact (congrArg _ (splitHandle_eq_bucketHandle_nonIjDf C Dh encPt encT idOf lam qepE t0 tL par
      gMain (esEnc prngVpEnc prngBucketHsEnc es, winEp) _ trivial)).trans hPaperFst
  · dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, Comp.eval, Expr.eval,
      Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, ρ₀,
      ckaCd, ckaSMCodecDF, CryptoGames.CKA.ckaSMCodec]
    rw [pure_bind]; dsimp only
    rw [deliverForgeEC_eval prngBucketHsEnc (prngBucketHBoundedStep (q + 1) (m + 1)) hkC hk hHk
        (q + 1) (2 + 1) qepE cfgC cfg (bucketParPaperAuthCfgEC_agrees 1 tL par) rfl rfl _ _ _
        es P c c' hHB hBound (hVR P) rfl rfl, hVpEnc]
    change _ = Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
      (deliverForgeE hk (2 + 1) qepE cfg (P, c, c')).run es
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
    refine bind_congr fun ⟨out, es'⟩ => ?_
    have hOut : (ckaCd ℓ Pt).rdec (.inr (P, c, c')) (.inr (Option.map smRrEnc out)) = out := by
      rcases out with _ | (_ | ⟨m1, i1, m2⟩) <;> rfl
    exact congrArg pure (Prod.ext hOut rfl)

private theorem init_sm_inv_cka (mo : Mode)
    (hVRHk : HooksVRInv (RSReach maxForwardJumps)
      (hooksCKA (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q)) 1 mo))
    {es₀} (hes₀ : es₀ ∈ support (initCKARaw (M := MsgL ℓ)
      (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q)) lam mo false)) :
    SMInv (ℓ := ℓ) (Pt := Pt) q q es₀ :=
  ⟨(initCKARaw_inv _ _ _ lam mo false le_rfl le_rfl
      (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀).1,
    initCKARaw_vrInv (B := q) (qAdv := q) _ _ _ lam mo false
      (fun k => hVRHk.mono (Nat.zero_le _) (initRecv_rsReach C encT idOf (B0f q) k)) es₀ hes₀,
    Nat.sub_self q ▸ by
      supp_norm [initCKARaw]; exact LocalVPInv.init_mkParties C ℓ (B0f q) encT idOf _ _ _ _⟩

private theorem init_sm_inv_prng (mo : Mode)
    (hVRHk : HooksVRInv (RSReach maxForwardJumps)
      (hooksPRNG (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q)) mo))
    {es₀} (hes₀ : es₀ ∈ support (initPRNGRaw (M := MsgL ℓ)
      (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf (B0f q)) lam mo false)) :
    SMInv (ℓ := ℓ) (Pt := Pt) q q es₀ :=
  ⟨(initPRNGRaw_inv _ _ _ lam mo false le_rfl le_rfl
      (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀).1,
    initPRNGRaw_vrInv (B := q) (qAdv := q) _ _ _ lam mo false
      (fun k => hVRHk.mono (Nat.zero_le _) (initRecv_rsReach C encT idOf (B0f q) k)) es₀ hes₀,
    Nat.sub_self q ▸ by
      supp_norm [initPRNGRaw]; rename_i step _ _ _
      rcases step with _ | ⟨σv, k⟩
      · supp_norm; exact LocalVPInv.init_abortedParties _ _
      · supp_norm; exact LocalVPInv.init_mkParties C ℓ (B0f q) encT idOf _ _ _ _⟩

section WithHyp

include hWin hℓ hq32 hW hPt

private theorem dslRedWFit_redCKAAuthDFPaperProg {qepE : ℕ} (tL : Option ℕ) (tStar : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redCKAAuthDFPaperProg (q + 1) (B0f q) 1 qepE maxForwardJumps tL tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (ckaIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf (B0f q); let mo : Mode := ⟨true, tL, tStar⟩
  let hk := hooksCKA cka prng fs 1 mo
  have hOk := localFsHooksOk_hooksCKA Dh encPt C ℓ (B0f q) encT idOf 1 mo; have hVRHk := hOk.vrInv
  refine dslRedWFit_sm_paper_core (esEnc ckaVpEnc ckaHsEnc) (SMInv (ℓ := ℓ) (Pt := Pt) q)
    (initCKARaw cka prng fs lam mo false) ?_
    (fun _ h => init_sm_inv_cka C Dh encPt encT idOf lam mo hVRHk h)
    (fun t => implEDFPaper hk (2 + 1) qepE maxForwardJumps mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit : (initCKAEStateC mo (.bool false) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (ckaIf ℓ Pt) [.unit] _).eval
          (.cons () .nil) = esEnc ckaVpEnc ckaHsEnc <$> initCKARaw cka prng fs lam mo false :=
      initCKAEStateC_eval cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl mo (.bool false)
        (.cons (t := .unit) () .nil)
    dsimp only [redCKAAuthDFPaperProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]
    simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro k _ t _ es ⟨hInv, hVR, _⟩
    have hHk : HooksCAgrees ckaHsEnc (fun _ => True) (HBoundedPost := fun _ => True)
        (VROk := RSReach maxForwardJumps q)
        (hooksCKAC (B0f q) 1 mo :
          CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
            (ckaIf ℓ Pt) _ _ _ _ _) hk :=
      hooksCKAC_agrees_vr cka prng fs (B0f q) 1 mo rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun k0 => hVRHk.mono (Nat.zero_le q) (initRecv_rsReach C encT idOf (B0f q) k0))
        (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFPaper_eval rfl ckaHsEnc (fun _ => True) (hooksCKAC (B0f q) 1 mo) hk hHk
        (q + 1) (2 + 1) qepE maxForwardJumps (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo)
        rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc ckaVpEnc ckaHsEnc es) (.cons ((ckaCd ℓ Pt).qenc t) .nil)) es t trivial
        hInv.toBoundedEngine (fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv))
        rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk
      (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFPaper_inv hk mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFPaper_vrInv hk hVRHk mo.cfg mo.policy es t hInv hVR (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redCKAAuthDFShiftedPaperGenProg {Δcka qepE l tStarH tStar : ℕ} :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redCKAAuthDFShiftedPaperGenProg (q + 1) (B0f q) Δcka qepE maxForwardJumps l tStarH tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (ckaIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf (B0f q); let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let hk := hooksCKAShifted cka prng fs l tStarH
  have hOk := localFsHooksOk_hooksCKAShifted Dh encPt C ℓ (B0f q) encT idOf l tStarH
  have hVRHk := hOk.vrInv
  refine dslRedWFit_sm_paper_core (esEnc ckaVpEnc CryptoGames.SM.Construction.ckaShiftedHsEnc)
    (SMInv (ℓ := ℓ) (Pt := Pt) q) (initCKAShiftedRaw prng fs lam l false) ?_ ?_
    (fun t => implEDFShiftedPaperGen (decide (Δcka = 0)) l hk (2 + Δcka) qepE maxForwardJumps
      tStar mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit : (initCKAShiftedEStateC l (.bool false) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (ckaIf ℓ Pt) [.unit] _).eval
          (.cons () .nil) =
        esEnc ckaVpEnc CryptoGames.SM.Construction.ckaShiftedHsEnc <$>
          initCKAShiftedRaw prng fs lam l false :=
      initCKAShiftedEStateC_eval prng fs rfl rfl rfl rfl rfl l (.bool false)
        (.cons (t := .unit) () .nil)
    dsimp only [redCKAAuthDFShiftedPaperGenProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]
    simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro es₀ hes₀; supp_norm [initCKAShiftedRaw]
    refine ⟨SMEngineInv.init _ false le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)),
      fun P ep rs hrs => ?_,
      Nat.sub_self q ▸ LocalVPInv.init_mkParties C ℓ (B0f q) encT idOf _ _ _ _⟩
    rw [Nat.sub_self]
    exact ((LocalVPInv.init_mkParties C ℓ (B0f q) encT idOf _ _ _ _ P).vr_reach ep rs hrs).1
  · intro k _ t _ es ⟨hInv, hVR, _⟩
    have hHk : HooksCAgrees CryptoGames.SM.Construction.ckaShiftedHsEnc (fun _ => True)
        (HBoundedPost := fun _ => True) (VROk := RSReach maxForwardJumps q)
        (hooksCKAShiftedC (B0f q) l tStarH :
          CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
            (ckaIf ℓ Pt) _ _ _ _ _) hk :=
      hooksCKAShiftedC_agrees_vr cka prng fs (B0f q) l tStarH rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun k0 => hVRHk.mono (Nat.zero_le q) (initRecv_rsReach C encT idOf (B0f q) k0))
        (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFShiftedPaper_eval (decide (Δcka = 0)) rfl
        CryptoGames.SM.Construction.ckaShiftedHsEnc (fun _ => True)
        (hooksCKAShiftedC (B0f q) l tStarH) hk hHk (q + 1) l (2 + Δcka) qepE maxForwardJumps tStar
        (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo) rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc ckaVpEnc CryptoGames.SM.Construction.ckaShiftedHsEnc es)
          (.cons ((ckaCd ℓ Pt).qenc t) .nil)) es t trivial hInv.toBoundedEngine
        (fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)) rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFShiftedPaperGen_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk
      (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFShiftedPaper_inv (decide (Δcka = 0)) hk l mo.cfg mo.policy es t hInv
        (ans, es') hmem,
      implEDFShiftedPaper_vrInv (decide (Δcka = 0)) hk hVRHk l mo.cfg mo.policy es t hInv hVR
        (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redCKAAuthDFPaperBucketProg {qepE : ℕ} (tL : Option ℕ) (par : Bool) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redCKAAuthDFPaperBucketProg (q + 1) (B0f q) 1 qepE maxForwardJumps tL par :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (ckaIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf (B0f q); let hk := hooksCKABucket cka prng fs 1 tL par
  let cfg := bucketAuthCfg (Msg := MsgL ℓ) 1 tL par
  have hOk := localFsHooksOk_hooksCKABucket Dh encPt C ℓ (B0f q) encT idOf 1 tL par
  have hVRHk := hOk.vrInv
  have hVRHk0 := (localFsHooksOk_hooksCKA Dh encPt C ℓ (B0f q) encT idOf 1 ⟨true, tL, 0⟩).vrInv
  refine dslRedWFit_sm_paper_core (Prod.map (esEnc ckaVpEnc ckaHsEnc) id)
    (fun k p => SMInv (ℓ := ℓ) (Pt := Pt) q k p.1)
    ((fun es₀ => (es₀, (none : Option ℕ))) <$> initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false) ?_ ?_
    (fun t => implEDFPaperBucket hk (2 + 1) qepE maxForwardJumps cfg (.inr t)) ?_ ?_
  · have hInit : (initCKAEStateC ⟨true, tL, 0⟩ (.bool false) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (ckaIf ℓ Pt) [.unit] _).eval
          (.cons () .nil) =
        esEnc ckaVpEnc ckaHsEnc <$> initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false :=
      initCKAEStateC_eval cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl ⟨true, tL, 0⟩ (.bool false)
        (.cons (t := .unit) () .nil)
    dsimp only [redCKAAuthDFPaperBucketProg, redCKAAuthDFPaperBucketProgGen, fig8CkaOpsShallow,
      CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]
    simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def, Prod.map, id_eq]
    exact bind_congr fun _ => rfl
  · intro p hp; rw [support_map] at hp; obtain ⟨es₀, hes₀, rfl⟩ := hp
    exact init_sm_inv_cka C Dh encPt encT idOf lam ⟨true, tL, 0⟩ hVRHk0 hes₀
  · intro k _ t _ ⟨es, winEp⟩ ⟨hInv, hVR, _⟩
    have hHk := hooksCKABucketParPaperC_agrees_local C Dh encPt encT idOf lam 1 tL par hVRHk
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_bucketHandleDFPaperC_eval rfl ckaHsEnc (fun _ => True)
        (hooksCKABucketParPaperC (B0f q) 1 (3 + 1) tL par) hk hHk (q + 1) (2 + 1) qepE
        maxForwardJumps (bucketParPaperAuthCfgEC (3 + 1) tL par) cfg
        (bucketParPaperAuthCfgEC_agrees 1 tL par) rfl rfl rfl rfl .v0 .v1
        (.cons (esEnc ckaVpEnc ckaHsEnc es, winEp) (.cons ((ckaCd ℓ Pt).qenc t) .nil)) es winEp t
        trivial hInv.toBoundedEngine
        (fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)) rfl rfl)
  · intro k hkLt t ht ⟨es, winEp⟩ ⟨hInv, hVR, hVP⟩ ans ⟨es', winEp'⟩ hmem
    have hmemRaw := mem_support_withWinEpDF_raw (fun c : Fig8C Pt => c.1.1) (fun s => s.g.win)
      (implEDFPaperBucketRaw hk (2 + 1) qepE maxForwardJumps cfg) (.inr t) es winEp ans es' winEp'
      hmem
    obtain ⟨hWF, hVP'⟩ := implEDFPaperBucketRaw_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk
      (m := q - (k + 1)) (by omega) le_rfl cfg t ht es hVP hmemRaw
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFPaperBucketRaw_inv hk cfg es t hInv (ans, es') hmemRaw,
      implEDFPaperBucketRaw_vrInv hk hVRHk cfg es t hInv hVR (ans, es') hmemRaw, hVP'⟩

private theorem dslRedWFit_redPRNGAuthDFPaperProg {qepE : ℕ} (tL : Option ℕ) (tStar : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redPRNGAuthDFPaperProg (q + 1) (B0f q) 1 qepE maxForwardJumps tL tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf (B0f q); let mo : Mode := ⟨true, tL, tStar⟩
  let hk := hooksPRNG cka prng fs mo
  have hOk := localFsHooksOk_hooksPRNG Dh encPt C ℓ (B0f q) encT idOf mo; have hVRHk := hOk.vrInv
  refine dslRedWFit_sm_paper_core (esEnc prngVpEnc prngHsEnc) (SMInv (ℓ := ℓ) (Pt := Pt) q)
    (initPRNGRaw cka prng fs lam mo false) ?_
    (fun _ h => init_sm_inv_prng C Dh encPt encT idOf lam mo hVRHk h)
    (fun t => implEDFPaper hk (2 + 1) qepE maxForwardJumps mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit : (initPRNGEStateC mo (.bool false) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt) [.unit] _).eval
          (.cons () .nil) = esEnc prngVpEnc prngHsEnc <$> initPRNGRaw cka prng fs lam mo false :=
      initPRNGEStateC_eval cka prng fs rfl rfl rfl rfl rfl rfl mo (.bool false)
        (.cons (t := .unit) () .nil)
    dsimp only [redPRNGAuthDFPaperProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]
    simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro k _ t _ es ⟨hInv, hVR, _⟩
    have hHk : HooksCAgrees prngHsEnc (fun _ => True) (HBoundedPost := fun _ => True)
        (VROk := RSReach maxForwardJumps q)
        (hooksPRNGC (B0f q) mo :
          CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
            (prngIf ℓ Pt) _ _ _ _ _) hk :=
      hooksPRNGC_agrees_vr cka prng fs (B0f q) mo rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun k0 => hVRHk.mono (Nat.zero_le q) (initRecv_rsReach C encT idOf (B0f q) k0))
        (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFPaper_eval rfl prngHsEnc (fun _ => True) (hooksPRNGC (B0f q) mo) hk hHk
        (q + 1) (2 + 1) qepE maxForwardJumps (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo)
        rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc prngVpEnc prngHsEnc es) (.cons ((ckaCd ℓ Pt).qenc t) .nil)) es t trivial
        hInv.toBoundedEngine (fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv))
        rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk
      (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFPaper_inv hk mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFPaper_vrInv hk hVRHk mo.cfg mo.policy es t hInv hVR (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redPRNGAuthDFShiftedPaperGenProg {Δcka qepE l tStar : ℕ}
    {authH : Bool} :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redPRNGAuthDFShiftedPaperGenProg (q + 1) (B0f q) Δcka qepE maxForwardJumps l tStar authH :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf (B0f q)
  let moH : Mode := ⟨authH, some (l - 1), tStar⟩; let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let hk := hooksPRNG cka prng fs moH
  have hOk := localFsHooksOk_hooksPRNG Dh encPt C ℓ (B0f q) encT idOf moH; have hVRHk := hOk.vrInv
  refine dslRedWFit_sm_paper_core (esEnc prngVpEnc prngHsEnc) (SMInv (ℓ := ℓ) (Pt := Pt) q)
    (initPRNGRaw cka prng fs lam moH false) ?_
    (fun _ h => init_sm_inv_prng C Dh encPt encT idOf lam moH hVRHk h)
    (fun t => implEDFShiftedPaperGen (!authH) l hk (2 + Δcka) qepE maxForwardJumps tStar mo.cfg
      mo.policy (.inr t)) ?_ ?_
  · have hInit : (initPRNGEStateC moH (.bool false) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt) [.unit] _).eval
          (.cons () .nil) = esEnc prngVpEnc prngHsEnc <$> initPRNGRaw cka prng fs lam moH false :=
      initPRNGEStateC_eval cka prng fs rfl rfl rfl rfl rfl rfl moH (.bool false)
        (.cons (t := .unit) () .nil)
    dsimp only [redPRNGAuthDFShiftedPaperGenProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]
    simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro k _ t _ es ⟨hInv, hVR, _⟩
    have hHk : HooksCAgrees prngHsEnc (fun _ => True) (HBoundedPost := fun _ => True)
        (VROk := RSReach maxForwardJumps q)
        (hooksPRNGC (B0f q) moH :
          CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
            (prngIf ℓ Pt) _ _ _ _ _) hk :=
      hooksPRNGC_agrees_vr cka prng fs (B0f q) moH rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun k0 => hVRHk.mono (Nat.zero_le q) (initRecv_rsReach C encT idOf (B0f q) k0))
        (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFShiftedPaper_eval (!authH) rfl prngHsEnc (fun _ => True)
        (hooksPRNGC (B0f q) moH) hk hHk (q + 1) l (2 + Δcka) qepE maxForwardJumps tStar
        (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo) rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc prngVpEnc prngHsEnc es) (.cons ((ckaCd ℓ Pt).qenc t) .nil)) es t trivial
        hInv.toBoundedEngine (fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv))
        rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFShiftedPaperGen_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk
      (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFShiftedPaper_inv (!authH) hk l mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFShiftedPaper_vrInv (!authH) hk hVRHk l mo.cfg mo.policy es t hInv hVR (ans, es') hmem,
      hVP'⟩

private theorem dslRedWFit_redPRNGAuthDFPaperBucketSplitProg {qepE t0 : ℕ} {tL : Option ℕ}
    {par gMain : Bool} :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redPRNGAuthDFPaperBucketSplitProg (q + 1) (B0f q) 1 qepE maxForwardJumps tL par gMain t0 :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf (B0f q)
  let hk := hooksPRNGBucketSplitGen cka prng fs (3 + 1) qepE tL par gMain t0
  let cfg := bucketAuthCfg (Msg := MsgL ℓ) 1 tL par
  have hOk := localFsHooksOk_hooksPRNGBucketSplit Dh encPt C ℓ (B0f q) encT idOf (3 + 1) qepE
    tL par gMain t0
  have hVRHkHyb := (localFsHooksOk_hooksPRNGBucketHybrid Dh encPt C ℓ (B0f q) encT idOf (3 + 1)
    qepE tL par t0).vrInv
  have hVRHk := hooksPRNGBucketSplit_vrInv cka prng fs 1 qepE tL par gMain t0 hVRHkHyb
    (initRecv_rsReach C encT idOf (B0f q))
  refine dslRedWFit_of_supportInv (sharedWF_df_default ℓ w n q)
    (fun k sR => ∃ es winEp, sR = (esEnc prngVpEnc prngBucketHsEnc es, winEp) ∧
      prngBucketHBoundedStep (q + 1) k es.h ∧ SMInv (ℓ := ℓ) (Pt := Pt) q k es) ?_ ?_
  · intro p hp
    have hInit : (initPRNGBucketHybridEStateC (q + 1) (3 + 1) tL par t0 (.bool false) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt) [.unit] _).eval
          (.cons () .nil) =
        esEnc prngVpEnc prngBucketHsEnc <$>
          initPRNGBucketRaw cka prng fs lam (3 + 1) tL par t0 false :=
      initPRNGBucketHybridEStateC_eval cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl
        (q + 1) (3 + 1) tL par t0 (.bool false) (.cons (t := .unit) () .nil)
    have hInitEq : ((redPRNGAuthDFPaperBucketSplitProg (q + 1) (B0f q) 1 qepE maxForwardJumps
          tL par gMain t0 :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).init.eval (.cons () .nil)) =
        (fun es₀ => ((), (esEnc prngVpEnc prngBucketHsEnc es₀, none))) <$>
          initPRNGBucketRaw cka prng fs lam (3 + 1) tL par t0 false := by
      dsimp only [redPRNGAuthDFPaperBucketSplitProg, redPRNGAuthDFPaperBucketSplitProgGen,
        fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
      rw [eval_bind, hInit, bind_map_left]
      simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
      exact bind_congr fun _ => rfl
    erw [hInitEq, support_map] at hp; obtain ⟨es₀, hes₀, rfl⟩ := hp
    obtain ⟨hInv₀, _, hHB₀⟩ := initPRNGBucketRaw_inv cka prng fs lam (3 + 1) tL par t0 false
      le_rfl le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀
    refine ⟨es₀, none, rfl, hHB₀, hInv₀,
      initPRNGBucketRaw_vrInv (B := q) (qAdv := q) cka prng fs lam (3 + 1) tL par t0 false
        (fun k => hVRHkHyb.mono (Nat.zero_le _) (initRecv_rsReach C encT idOf (B0f q) k)) es₀ hes₀,
      Nat.sub_self q ▸ ?_⟩
    supp_norm [initPRNGBucketRaw]; rename_i step _ _ _
    rcases step with _ | ⟨σv, k⟩
    · supp_norm; exact LocalVPInv.init_abortedParties _ _
    · supp_norm; exact LocalVPInv.init_mkParties C ℓ (B0f q) encT idOf _ _ _ _
  · intro k hkLt t ht sR ⟨es, winEp, hsR, hHB, hInv, hVR, hVP⟩ p hp
    let R0 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q)) (prngIf ℓ Pt)
        (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redPRNGAuthDFPaperBucketSplitProg (q + 1) (B0f q) 1 qepE maxForwardJumps tL par gMain t0
    have hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep (q + 1) (k + 1))
        (HBoundedPost := prngBucketHBoundedStep (q + 1) k) (VROk := RSReach maxForwardJumps q)
        (hooksPRNGBucketSplitPaperC (q + 1) (B0f q) (3 + 1) qepE tL par gMain t0 :
          CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (B0f q))
            (prngIf ℓ Pt) _ _ _ _ _) hk :=
      hooksPRNGBucketSplitPaperC_agrees_vr cka prng fs (q + 1) (B0f q) (3 + 1) qepE tL par gMain t0
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun k0 => hVRHkHyb.mono (Nat.zero_le q) (initRecv_rsReach C encT idOf (B0f q) k0))
        (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hStepEq := rdecDF_splitHandle_fst_eval_local C Dh encPt encT idOf lam qepE t0 k tL par
      gMain hHk es winEp t hHB hInv.toBoundedEngine
      (fun P t₁ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₁ v hv))
    have hRunEq : (R0.impl (.inr t)).run sR =
        (@id ((unifSpec + Fig8DFG Pt ℓ).Range (.inr t) × R0.σ.denote) ∘
          fun q0 => ((ckaCd ℓ Pt).rdec t q0.1, q0.2)) <$>
          (R0.handle).eval (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp)
            (.cons ((ckaCd ℓ Pt).qenc t) .nil)) :=
      (congrArg (fun s => (R0.impl (.inr t)).run s) hsR).trans
        ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm)
    rw [hRunEq, support_map] at hp; obtain ⟨q0, hq0, hpEq⟩ := hp
    have hp1 : ((ckaCd ℓ Pt).rdec t q0.1, q0.2.1) ∈ support
        ((fun q1 => ((ckaCd ℓ Pt).rdec t q1.1, q1.2.1)) <$>
          (R0.handle).eval (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp)
            (.cons ((ckaCd ℓ Pt).qenc t) .nil))) :=
      by rw [support_map]; exact ⟨q0, hq0, rfl⟩
    rw [hStepEq, support_map] at hp1; obtain ⟨⟨ans, es'⟩, hmemRaw, hAnsEs⟩ := hp1
    dsimp only [Prod.map, id_eq] at hAnsEs; rcases Prod.mk.inj hAnsEs with ⟨hAns, hEs⟩
    obtain ⟨hWF, hVP'⟩ := implEDFPaperBucketRaw_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk
      (m := q - (k + 1)) (by omega) le_rfl cfg t ht es hVP hmemRaw
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨((congrArg Prod.fst hpEq).symm.trans hAns.symm).symm ▸ hWF, es', q0.2.2,
      (congrArg Prod.snd hpEq).symm.trans (Prod.ext hEs.symm rfl),
      implEDFPaperBucketRaw_split_bounded cka prng fs (q + 1) (B0f q) (2 + 1) (3 + 1) qepE
        maxForwardJumps tL par gMain t0 cfg hHk t es hHB (ans, es') hmemRaw,
      implEDFPaperBucketRaw_inv hk cfg es t hInv (ans, es') hmemRaw,
      implEDFPaperBucketRaw_vrInv hk hVRHk cfg es t hInv hVR (ans, es') hmemRaw, hVP'⟩

end WithHyp

end ConcreteProgs

end DslRedWFitProgs

private theorem dslRedWFit_dummyPrngDFShallowProg {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) Q_in q
      (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam) := by
  refine dslRedWFit_const_default Q_in q _ (sharedWF_df_default ℓ w n q) ⟨(), rfl⟩ fun t sR => ?_
  rcases sR with ⟨⟩
  rcases t with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;> rfl

/-! ### Closed `v1SessionRedsHaltedClamped` theorems (`B_cka`, `B_prng`, `B_cka_u`, `B_prng_u`) -/

private theorem dslRedWFit_clamped_branch {ℓ qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (P : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam → Prop)
    (hRaw : ∀ qep0, P (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep0 q))
    (hClamp : q + 4 < qep → P (clampSessionCostedReductions (q + 4)
      (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q))) :
    P (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hle)]
    exact hClamp (Nat.lt_of_not_ge hle)

/-- **`DslRedWFit` for `R.B_cka` on `v1SessionRedsHaltedClamped`** (all `tL, t`, covering both
`B_cka2` and `B_cka3`). -/
theorem v1SessionRedsHaltedClamped_B_cka_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_cka tL t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg]
    refine dslRedWFit_compileCkaDFAtomic C Dh encPt encT (idsOf idA idB) lam _
      (sharedWF_df_default ℓ w n q) _ fun hℓ => ?_
    split_ifs
    · exact dslRedWFit_redCKAAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redCKAAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redCKAAuthDFPaperProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam tL t
  exact dslRedWFit_clamped_branch C K idA idB Dh encPt encT decT lam
    (fun R => DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q (R.B_cka tL t))
    hRaw fun _ => dslRedWFit_clampDFRed _ _ _ tL t (fun _ => hRaw (q + 4))
      (dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q)

/-- **`DslRedWFit` for `R.B_prng` on `v1SessionRedsHaltedClamped`** (all `tL, t`, covering both
`B_prng2` and `B_prng3`). -/
theorem v1SessionRedsHaltedClamped_B_prng_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_prng tL t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg]
    refine dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam _
      (sharedWF_df_default ℓ w n q) _ fun hℓ => ?_
    split_ifs
    · exact dslRedWFit_redPRNGAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redPRNGAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redPRNGAuthDFPaperProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam tL t
  exact dslRedWFit_clamped_branch C K idA idB Dh encPt encT decT lam
    (fun R => DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q (R.B_prng tL t))
    hRaw fun _ => dslRedWFit_clampDFRed _ _ _ tL t (fun _ => hRaw (q + 4))
      (dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q)

/-- **`DslRedWFit` for `R.B_cka_u` on `v1SessionRedsHaltedClamped`** (all `tL, par`). -/
theorem v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (par : Bool) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_cka_u tL par) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper, redCKAAuthDFPaperBucketAtomicProg]
    exact dslRedWFit_compileCkaDFAtomic C Dh encPt encT (idsOf idA idB) lam _
      (sharedWF_df_default ℓ w n q) _ fun hℓ =>
        dslRedWFit_redCKAAuthDFPaperBucketProg hWin hℓ hq32 hW hPt C Dh encPt encT
          (idsOf idA idB) lam tL par
  exact dslRedWFit_clamped_branch C K idA idB Dh encPt encT decT lam
    (fun R => DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q (R.B_cka_u tL par))
    hRaw fun _ => by
      dsimp only [clampSessionCostedReductions]; split_ifs
      · exact hRaw (q + 4)
      · exact dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q

/-- **`DslRedWFit` for `R.B_prng_u` on `v1SessionRedsHaltedClamped`** (all `tL, par, t`). -/
theorem v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_prng_u tL par t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
    split_ifs
    · exact dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam _
        (sharedWF_df_default ℓ w n q) _ fun hℓ =>
          dslRedWFit_redPRNGAuthDFPaperBucketSplitProg hWin hℓ hq32 hW hPt C Dh encPt encT
            (idsOf idA idB) lam
    · exact dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam _
        (sharedWF_df_default ℓ w n q) _ fun hℓ =>
          dslRedWFit_redPRNGAuthDFPaperBucketSplitProg hWin hℓ hq32 hW hPt C Dh encPt encT
            (idsOf idA idB) lam
    · dsimp only [dummyPrngStage2AtomicProg]
      exact dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam 0
        (sharedWF_df_default ℓ w n q) _ fun _ =>
          dslRedWFit_dummyPrngDFShallowProg C Dh encPt encT (idsOf idA idB) lam _
  exact dslRedWFit_clamped_branch C K idA idB Dh encPt encT decT lam
    (fun R => DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q (R.B_prng_u tL par t))
    hRaw fun _ => by
      dsimp only [clampSessionCostedReductions]; split_ifs
      · exact hRaw (q + 4)
      · exact dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q

end HookInstances

end Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
