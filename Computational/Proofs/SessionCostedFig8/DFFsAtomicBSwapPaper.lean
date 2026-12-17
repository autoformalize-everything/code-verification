/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8 -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.FsAtomicBSwap
import Computational.Proofs.SessionCostedFig8.SwapCore
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2 -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux
import Computational.Proofs.Fig8SchemeBridge

/-!
# Atomic Compiler and `FsAtomicBSwap` Bridges for Paper `DeliverForge` Reductions

Defines the 3-way `CasePaper` reduction programs and proves evaluation and advantage
bridges for `compileSmDFAtomic`, `compileCkaDFAtomic`, and `compilePrngDFAtomic`.
-/

open scoped ENNReal
open Computational.Proofs.ReductionDsl.Fig8Atomic (RSReachB aeadAtomic atomicShortPubB
  dhSchemeFb fsAtomicB)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv ckaAdvantage_congr
  prngAdvantage_congr)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow compileSmDFAtomic
  compileCkaDFAtomic compilePrngDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted (badSendMsgDF_query_bind_step
  compileCkaDFAtomic_shiftedPaperGen_advantage compilePrngDFAtomic_shiftedPaperGen_advantage
  initPRNG_vrInv_lFS redCKAAuthDFShiftedPaperGen_one redCKAAuthDFShiftedPaperGen_zero)
open Computational.Proofs.SessionCostedFig8.FsAtomicBSwap (HooksLocalFsAgree
  hooksCKA_localFsAgree hooksCKA_vrInv_lFS hooksPRNG_localFsAgree hooksPRNG_vrInv_lFS
  implE_localFs_eq vRecv_localFs_eq)
open Computational.Proofs.SessionCostedFig8.SwapCore (CkaSyncPkg initCKA_optCKASync
  simulateQ_implEDFPaper_ckaSync_eq vSend_ckaSync_of_step1)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAead lChainPRG lFS lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Config Pos)
open CryptoGames.SM.Construction (CKAState Header Mode PRNGState PartyState cacheC
  hooksCKA initCKA initCKARaw initCKARaw_inv initCKARaw_vrInv initPRNG liftC
  runCKADFPaper_eq_bind_initCKARaw sampleT)
open CryptoGames.SM.Construction.DeliverForge (AdversaryDF AdversaryCompDF
  MakesAtMostQueriesDF SchemeAdversaryDF authSimDFPaper challSimDF'Paper corrEPaper
  deliverForgeE engRunDFPaper implEDFPaper redCKAAuthDFPaper redCKAAuthDFShiftedDir2Paper
  redCKAAuthDFShiftedPaper redPRNGAuthDFPaper redPRNGAuthDFShiftedDir2Paper
  redPRNGAuthDFShiftedPaper redPRNGAuthDFShiftedPaperGen_false redPRNGAuthDFShiftedPaperGen_true)
open CryptoGames.SM.Engine (Ctx EState HM Hooks HooksVRInv Policy RSReach SMEngineInv
  SMVRInv VP abortE coinsE commitE implEDFPaper_inv implEDFPaper_vrInv run_liftH_bind
  vSend vSendStep1)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (ckaAdvantage_dhSchemeFb_eq)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge (AllPartiesInv CkaStateInv
  DdhRoleOk HooksLocalCKAAgree OptCKASync OptPartySync ckaBranch_dhSchemeFb_eq ckaFullImpl
  ckaStateInv_init commitE_localCKA_eq dhSchemeFb_send_of_roleOk hooksPRNG_localCKAAgree
  implE_localCKA_eq liftC_corrQuery_support liftC_receiveQuery_support liftC_sendFamily_support
  localPartyInv_mkParties optPartySync_of_epoch_eq simulateQ_ckaFullImpl_liftProb
  vRecv_hooksCKA_pure_eq vRecv_localCKA_eq)
open CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open ReductionDsl (CostedReduction ckaTargetIface)

public section

namespace Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper

set_option autoImplicit false
set_option linter.dupNamespace false

open OracleSpec OracleComp

section CasePaperDefs

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

/-- 3-way case-split `B_cka` paper reduction program (`ShiftedDir2Paper` / `ShiftedPaper` / `Paper`). -/
@[expose] def redCKAAuthDFCasePaperProg (L B qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction
      (CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E
        sampKR sampKC sampCCoins sampI sampK)
      (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    CryptoGames.SM.Construction.redCKAAuthDFShiftedDir2PaperProg L B qep maxSkip (t - 1) t
  else if 3 ≤ t ∧ tL = some (t - 3) then
    CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg L B 1 qep maxSkip (t - 2) t
  else
    CryptoGames.SM.Construction.redCKAAuthDFPaperProg L B 1 qep maxSkip tL t

/-- 3-way case-split `B_prng` paper reduction program (`ShiftedDir2Paper` / `ShiftedPaper` / `Paper`). -/
@[expose] def redPRNGAuthDFCasePaperProg (L B qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction
      (CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E
        sampKR sampKC sampCCoins sampI sampK)
      (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (CryptoGames.PRFPRNG.prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    CryptoGames.SM.Construction.redPRNGAuthDFShiftedDir2PaperProg L B qep maxSkip (t - 1) t
  else if 3 ≤ t ∧ tL = some (t - 3) then
    CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperProg L B 1 qep maxSkip (t - 2) t
  else
    CryptoGames.SM.Construction.redPRNGAuthDFPaperProg L B 1 qep maxSkip tL t

/-- 3-way case-split `B_fs` paper reduction program (`ShiftedDir2Paper` / `ShiftedPaper` / `Paper`). -/
@[expose] def redFSAuthDFCasePaperProg (L B qep maxSkip j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction
      (CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
        sampKR sampKC sampCCoins sampI sampK)
      (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (CryptoGames.PRFPRNG.prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool :=
  if 2 ≤ t ∧ tL = some (t - 2) then
    CryptoGames.SM.Construction.redFSAuthDFShiftedDir2PaperProg L B qep maxSkip j (t - 1) t
  else if 3 ≤ t ∧ tL = some (t - 3) then
    CryptoGames.SM.Construction.redFSAuthDFShiftedPaperProg L B 1 qep maxSkip j (t - 2) t
  else
    CryptoGames.SM.Construction.redFSAuthDFPaperProg L B 1 qep maxSkip j tL t

end CasePaperDefs

section PaperAtomicBridges

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local instance instInhabitedPtBSwapPaper : Inhabited Pt := ⟨0⟩

local notation "SS256" => RatchetSenderState (BitVec 256)
local notation "RS256" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "Msgℓ" ℓ => (LibsignalMsgPublicPart × Plain ℓ)
local notation "CtSalt" => ℕ × LibsignalCiphertextWithSalt32
local notation "DdhSt" P => CryptoGames.CKA.DDH.State (BitVec 256) P

/-! ## `compileSmDFAtomic` evaluation bridge -/

theorem compileSmDFAtomic_challSimDF'PaperProg_eval
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ)
    (B_adv : AdversaryDF (Fig8St Pt) (Msgℓ ℓ) (BitVec 256) (Fig8C Pt))
    (hqB : MakesAtMostQueriesDF B_adv q) :
    ((compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam
        (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep)).eval (fun _ => B_adv) ()) =
      challSimDF'Paper (2 + 1) qep B_adv := by
  rw [BundlesEval.compileSmDFAtomic_eval ℓ Pt C Dh encPt encT idOf lam hℓ]
  exact CryptoGames.SM.challSimDF'PaperProg_eval
    (Key := Unit) (St := Fig8St Pt) (St₂ := Unit) (RCoins := Unit)
    (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
    (eqMsg := @BEq.beq (Msgℓ ℓ) instBEqOfDecidableEq)
    (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
    (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none)
    (stSort := .st) q (2 + 1) qep rfl B_adv q hqB (Nat.le_refl q)

/-! ## Private shallow evaluation and swap helpers for `Paper` -/

omit [Zero Pt] in
private lemma redCKAAuthDFPaperProg_eval_atomic
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (Msgℓ ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    ((CryptoGames.SM.Construction.redCKAAuthDFPaperProg (q + 1) B0 Δcka qep maxForwardJumps tL t :
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (CryptoGames.CKA.ckaIface (BitVec 256) (DdhSt Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256) SS256 RS256 (Msgℓ ℓ) CtSalt
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
    redCKAAuthDFPaper (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL t A := by
  intro B0
  exact CryptoGames.SM.Construction.redCKAAuthDFPaperProg_eval_vr
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
    (q + 1) B0 q Δcka qep tL t
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (BundlesEval.hooksCKA_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 Δcka ⟨true, tL, t⟩)
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
    (fun _ _ _ _ _ _ hVR hrec =>
      (BundlesEval.fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q))
    A q hqA (Nat.le_refl q)

omit [Zero Pt] in
private lemma redPRNGAuthDFPaperProg_advantage_atomic
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (Msgℓ ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CryptoGames.PRFPRNG.advantage (rootPRNG C.F encPt)
      ((CryptoGames.SM.Construction.redPRNGAuthDFPaperProg (q + 1) B0 Δcka qep maxForwardJumps tL t :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (CryptoGames.PRFPRNG.prngIface (BitVec 256) (DdhSt Pt) (BitVec 256) Pt Pt (BitVec 256)
            (BitVec 256) (BitVec 256) SS256 RS256 (Msgℓ ℓ) CtSalt
            ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
          _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
    CryptoGames.PRFPRNG.advantage (rootPRNG C.F encPt)
      (redPRNGAuthDFPaper (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL t A) := by
  intro B0
  exact CryptoGames.SM.Construction.redPRNGAuthDFPaperProg_advantage_vr
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
    (q + 1) B0 q Δcka qep tL t
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (BundlesEval.hooksPRNG_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 ⟨true, tL, t⟩)
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
    (fun _ _ _ _ _ _ hVR hrec =>
      (BundlesEval.fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q))
    A q hqA (Nat.le_refl q)

private lemma badSendMsgDF_inl_to_badSendMsg {St Msg Coins C : Type} (ok : Msg → Bool)
    (t5 : (CryptoGames.SM.spec St Msg Coins C).Domain)
    (h : badSendMsgDF (St := St) (Coins := Coins) (C := C) ok (.inr (.inl t5)) = false) :
    CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
      (St := St) (Coins := Coins) (C := C) ok (.inr t5) = false := by
  rcases t5 with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P <;> exact h

omit [Zero Pt] [SampleableType Pt] in
private lemma implEDFPaper_localFs_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS Γ RSt CCoins γV σV : Type} {ℓ B0 B_q q' Δ qep : ℕ} {mo : Mode}
    {hk₁ hk₂ : Hooks TSpec HS Γ Pt RSt SS256 RS256 (Msgℓ ℓ) CtSalt CCoins γV σV SS256 RS256}
    (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂) (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (es : EState (VP γV Pt σV SS256 RS256) (Msgℓ ℓ) (Header Pt × CtSalt) HS)
    (t_sm : (CryptoGames.SM.specDF (PartyState Γ Pt RSt SS256 RS256) (Msgℓ ℓ) CCoins
      (Header Pt × CtSalt)).Domain)
    (hBad : badSendMsgDF (St := PartyState Γ Pt RSt SS256 RS256) (Coins := CCoins)
      (C := Header Pt × CtSalt) (fun m => atomicShortPubB m.1) (.inr t_sm) = false)
    (hVR : SMVRInv (RSReachB maxForwardJumps) B_q (q' + 1) es.g) :
    (implEDFPaper hk₁ Δ qep maxForwardJumps mo.cfg mo.policy (.inr t_sm)).run es =
      (implEDFPaper hk₂ Δ qep maxForwardJumps mo.cfg mo.policy (.inr t_sm)).run es := by
  rcases t_sm with t5 | ⟨P, c, c'⟩
  · have hBad5 := badSendMsgDF_inl_to_badSendMsg (fun m => atomicShortPubB m.1) t5 hBad
    rcases t5 with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · exact implE_localFs_eq hAg hVRHk hB0 es (.inl (.inl (.inl (.inl (P, m, r))))) hBad5 hVR
    · exact implE_localFs_eq hAg hVRHk hB0 es (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) hBad5 hVR
    · exact implE_localFs_eq (Δ := Δ) (qep := qep) hAg hVRHk hB0 es (.inl (.inl (.inr (P, c)))) hBad5 hVR
    · exact implE_localFs_eq hAg hVRHk hB0 es (.inl (.inr (P, c))) hBad5 hVR
    · change (corrEPaper hk₁ mo.policy P).run es = (corrEPaper hk₂ mo.policy P).run es
      unfold corrEPaper; rw [hAg.reveal_eq]
  · change (deliverForgeE hk₁ Δ qep mo.cfg (P, c, c')).run es =
      (deliverForgeE hk₂ Δ qep mo.cfg (P, c, c')).run es
    have hkB : (B_q - (q' + 1) + 1) * (maxForwardJumps + 1) ≤ B0 :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB0
    have hCommit : commitE hk₁ = commitE hk₂ := by unfold commitE; rw [hAg.commit_eq]
    unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · rcases es.g.inTransit P.other c with _ | r
      · rfl
      · dsimp only; split_ifs
        · rfl
        · simp only [run_liftH_bind,
            vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c' none es.h (hVR P), hCommit]

omit [Zero Pt] [SampleableType Pt] in
private lemma simulateQ_implEDFPaper_localFs_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS Γ RSt CCoins γV σV α : Type} {ℓ L B0 B_q q Δ qep : ℕ} {mo : Mode}
    {hk₁ hk₂ : Hooks TSpec HS Γ Pt RSt SS256 RS256 (Msgℓ ℓ) CtSalt CCoins γV σV SS256 RS256}
    (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂) (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    {oa : AdversaryCompDF (PartyState Γ Pt RSt SS256 RS256) (Msgℓ ℓ) CCoins (Header Pt × CtSalt) α}
    (hoa : oa.IsQueryBoundP (ReductionDsl.isGameQuery (G := CryptoGames.SM.specDF
      (PartyState Γ Pt RSt SS256 RS256) (Msgℓ ℓ) CCoins (Header Pt × CtSalt))) q)
    (hSendOk : oa.IsQueryBoundP (fun t => badSendMsgDF (St := PartyState Γ Pt RSt SS256 RS256)
      (Coins := CCoins) (C := Header Pt × CtSalt) (fun m => atomicShortPubB m.1) t = true) 0)
    (es : EState (VP γV Pt σV SS256 RS256) (Msgℓ ℓ) (Header Pt × CtSalt) HS)
    (hInv : SMEngineInv L B_q q es.g) (hVR : SMVRInv (RSReachB maxForwardJumps) B_q q es.g) :
    (simulateQ (implEDFPaper hk₁ Δ qep maxForwardJumps mo.cfg mo.policy) oa).run es =
      (simulateQ (implEDFPaper hk₂ Δ qep maxForwardJumps mo.cfg mo.policy) oa).run es := by
  induction oa using OracleComp.inductionOn generalizing q es with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind qy mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa; rcases hoa with ⟨hq0, hmx⟩
    obtain ⟨hBad, hSendMx⟩ := badSendMsgDF_query_bind_step (fun m => atomicShortPubB m.1) qy mx hSendOk
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
        (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    rw [hLift, hLift]; simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rcases qy with n | t_sm
    · simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hmx
      change (coinsE n).run es >>= _ = (coinsE n).run es >>= _
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem => ?_
      simp only [coinsE, StateT.run_lift, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, _, _, rfl⟩ := hmem; exact ih u (hmx u) (hSendMx u) _ hInv hVR
    · simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hq0 hmx
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq0.resolve_left (by decide); omega⟩
      rw [implEDFPaper_localFs_eq hAg hVRHk hB0 es t_sm hBad hVR]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem =>
        ih u (by simpa using hmx u) (hSendMx u) es'
          (implEDFPaper_inv hk₂ mo.cfg mo.policy es t_sm hInv (u, es') hmem)
          (implEDFPaper_vrInv hk₂ hVRHk mo.cfg mo.policy es t_sm hInv hVR (u, es') hmem)

omit [Zero Pt] [SampleableType Pt] in
private lemma runCKADFPaper_fsAtomicB_eq_lFS {KC Γ CCoins I KR RSt : Type} [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : I) (B0 B_q Δcka qep : ℕ) (mo : Mode) (b : Bool)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : SchemeAdversaryDF Γ Pt RSt SS256 RS256 (Msgℓ ℓ) CCoins CtSalt)
    (qAdv : ℕ) (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : SendMsgsOkDF (fun m => atomicShortPubB m.1) A) :
    engRunDFPaper (hooksCKA cka prng (fsAtomicB C ℓ encT idOf B0) Δcka mo)
        (2 + Δcka) qep (fsAtomicB C ℓ encT idOf B0).maxSkip mo.cfg mo.policy
        (initCKA cka prng (fsAtomicB C ℓ encT idOf B0) lam mo) {} b A =
      engRunDFPaper (hooksCKA cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka mo)
        (2 + Δcka) qep (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip mo.cfg mo.policy
        (initCKA cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo) {} b A := by
  have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery (G := CryptoGames.SM.specDF
      (PartyState Γ Pt RSt SS256 RS256) (Msgℓ ℓ) CCoins (Header Pt × CtSalt))) qAdv := by
    refine hA.of_imp fun x hx => ?_; rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
  rw [runCKADFPaper_eq_bind_initCKARaw, runCKADFPaper_eq_bind_initCKARaw]
  have hS : (fsAtomicB C ℓ encT idOf B0).initSender =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender := rfl
  have hR : (fsAtomicB C ℓ encT idOf B0).initReceiver =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver := rfl
  have hInitEq : initCKARaw cka prng (fsAtomicB C ℓ encT idOf B0) lam mo b =
      initCKARaw cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo b := by
    simp only [initCKARaw, hS, hR]
  rw [hInitEq]; refine OracleComp.bind_congr_of_forall_mem_support _ fun es₀ hes₀ => ?_
  have ⟨hInv₀, _⟩ := initCKARaw_inv cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo b hqB le_rfl
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) es₀ hes₀
  have hVRHk := hooksCKA_vrInv_lFS cka prng C ℓ encT idOf Δcka mo
  have hVR₀ := initCKARaw_vrInv (B := B_q) (qAdv := qAdv) cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo b
    (fun k => hVRHk.mono (Nat.zero_le _) (RSReachB.init
      ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps k)) es₀ hes₀
  exact congrArg (· >>= _) (simulateQ_implEDFPaper_localFs_eq
    (hooksCKA_localFsAgree cka prng C ℓ encT idOf B0 Δcka mo) hVRHk hB0 hA' hSendOk es₀ hInv₀ hVR₀)

omit [Zero Pt] [SampleableType Pt] in
private lemma redPRNGAuthDFPaper_fsAtomicB_eq_lFS
    {KC Γ CCoins I KR RSt : Type} [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : I) (B0 B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : SchemeAdversaryDF Γ Pt RSt SS256 RS256 (Msgℓ ℓ) CCoins CtSalt)
    (qAdv : ℕ) (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : SendMsgsOkDF (fun m => atomicShortPubB m.1) A) :
    redPRNGAuthDFPaper cka prng (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL t A =
      redPRNGAuthDFPaper cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
        lam Δcka qep tL t A := by
  let mo : Mode := ⟨true, tL, t⟩
  have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery (G := CryptoGames.SM.specDF
      (PartyState Γ Pt RSt SS256 RS256) (Msgℓ ℓ) CCoins (Header Pt × CtSalt))) qAdv := by
    refine hA.of_imp fun x hx => ?_; rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
  unfold redPRNGAuthDFPaper authSimDFPaper engRunDFPaper
  refine congrArg (· >>= _) ?_
  have hS : (fsAtomicB C ℓ encT idOf B0).initSender =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender := rfl
  have hR : (fsAtomicB C ℓ encT idOf B0).initReceiver =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver := rfl
  have hInitEq : initPRNG cka prng (fsAtomicB C ℓ encT idOf B0) lam mo =
      initPRNG cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo := by
    simp only [initPRNG, hS, hR]
  rw [hInitEq]; refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vs, h⟩ hmem => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · let es₀ : EState (VP Γ Pt (Option RSt) SS256 RS256) (Msgℓ ℓ) (Header Pt × CtSalt)
        (PRNGState Pt RSt (BitVec 256)) :=
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h }
    have hInv₀ : SMEngineInv (B_q + 1) B_q qAdv es₀.g :=
      (SMEngineInv.init _ false le_rfl (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))).mono hqB
    change (simulateQ (implEDFPaper _ (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy) A).run es₀ >>= _ =
      (simulateQ (implEDFPaper _ (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy) A).run es₀ >>= _
    rw [simulateQ_implEDFPaper_localFs_eq
      (hooksPRNG_localFsAgree cka prng C ℓ encT idOf B0 mo)
      (hooksPRNG_vrInv_lFS cka prng C ℓ encT idOf mo) hB0 hA' hSendOk es₀ hInv₀
      (initPRNG_vrInv_lFS cka prng C ℓ encT idOf lam B_q qAdv mo hmem)]

omit [Zero Pt] [SampleableType Pt] in
private lemma implEDFPaper_localCKA_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV : Type} [DecidableEq M] [DecidableEq E] [Inhabited E]
    {hk₁ hk₂ : Hooks TSpec HS (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (DdhSt Pt) σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (es : EState (VP (DdhSt Pt) Pt σV ssV rsV) M (Header Pt × E) HS)
    (t_sm : (CryptoGames.SM.specDF (PartyState (DdhSt Pt) Pt RSt SS RS) M (BitVec 256)
      (Header Pt × E)).Domain)
    (hEs : AllPartiesInv es) :
    (implEDFPaper hk₁ Δ qep maxSkip cfg π (.inr t_sm)).run es =
      (implEDFPaper hk₂ Δ qep maxSkip cfg π (.inr t_sm)).run es ∧
    ∀ res ∈ support ((implEDFPaper hk₂ Δ qep maxSkip cfg π (.inr t_sm)).run es),
      AllPartiesInv res.2 := by
  rcases t_sm with t5 | ⟨P, c, c'⟩
  · rcases t5 with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · exact implE_localCKA_eq hAg Δ qep maxSkip cfg π es (.inl (.inl (.inl (.inl (P, m, r))))) hEs
    · exact implE_localCKA_eq hAg Δ qep maxSkip cfg π es (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) hEs
    · exact implE_localCKA_eq hAg Δ qep maxSkip cfg π es (.inl (.inl (.inr (P, c)))) hEs
    · exact implE_localCKA_eq hAg Δ qep maxSkip cfg π es (.inl (.inr (P, c))) hEs
    · change (corrEPaper hk₁ π P).run es = (corrEPaper hk₂ π P).run es ∧
        ∀ res ∈ support ((corrEPaper hk₂ π P).run es), AllPartiesInv res.2
      unfold corrEPaper abortE
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hAg.reveal_eq]
      refine ⟨trivial, fun res hmem => ?_⟩
      by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
      · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact hEs
      · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
        by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) = true
        · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hEs
        · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind,
            mem_support_bind_iff] at hmem
          obtain ⟨⟨revRes, h'⟩, _, hmem⟩ := hmem
          rcases revRes with _ | stP <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
               support_pure, Set.mem_singleton_iff] at hmem; subst hmem; intro Q; exact hEs Q)
  · change (deliverForgeE hk₁ Δ qep cfg (P, c, c')).run es =
        (deliverForgeE hk₂ Δ qep cfg (P, c, c')).run es ∧
      ∀ res ∈ support ((deliverForgeE hk₂ Δ qep cfg (P, c, c')).run es), AllPartiesInv res.2
    unfold deliverForgeE abortE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact ⟨rfl, fun _ h => by
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; subst h; exact hEs⟩
    · rcases es.g.inTransit P.other c with _ | r
      · exact ⟨rfl, fun _ h => by
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; subst h; exact hEs⟩
      · dsimp only; split_ifs
        · exact ⟨rfl, fun _ h => by
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; subst h; exact hEs⟩
        · have hvr := vRecv_localCKA_eq hAg es.g P (es.g.st P) c' none es.h (hEs P)
          simp only [run_liftH_bind, hvr.1]
          refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vrRes, h'⟩ hvrMem => ?_,
            fun res hmem => ?_⟩
          · rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
            · rfl
            · rfl
            · dsimp only; split_ifs with hqep htriv
              · rfl
              · simp only [StateT.run_bind]
                rw [(commitE_localCKA_eq hAg es.g P (es.g.st P) st'
                  ⟨P.other, t', i'⟩ { es with h := h' } hEs
                  (hvr.2 _ hvrMem st' t' i' m' rfl)).1]
              · rfl
              · rfl
          · rw [mem_support_bind_iff] at hmem
            obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
            rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hEs
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              subst hmem; exact hEs
            · dsimp only at hmem; split_ifs at hmem with hqep htriv
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                subst hmem; exact hEs
              · rw [StateT.run_bind, mem_support_bind_iff] at hmem
                obtain ⟨⟨cmRes, es₁⟩, hcmMem, hmem⟩ := hmem
                have hcm := (commitE_localCKA_eq hAg es.g P (es.g.st P) st'
                  ⟨P.other, t', i'⟩ { es with h := h' } hEs
                  (hvr.2 _ hvrMem st' t' i' m' rfl)).2 _ hcmMem
                rcases cmRes with _ | s₁
                · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                  subst hmem; intro Q; dsimp [AllPartiesInv] at *; rw [hcm.1]; exact hEs Q
                · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hcm.2 s₁ rfl
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hEs
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                subst hmem; exact hEs

omit [Zero Pt] [SampleableType Pt] in
private lemma simulateQ_implEDFPaper_localCKA_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV α : Type} [DecidableEq M] [DecidableEq E] [Inhabited E]
    {hk₁ hk₂ : Hooks TSpec HS (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (DdhSt Pt) σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (oa : AdversaryCompDF (PartyState (DdhSt Pt) Pt RSt SS RS) M (BitVec 256) (Header Pt × E) α)
    (es : EState (VP (DdhSt Pt) Pt σV ssV rsV) M (Header Pt × E) HS) (hEs : AllPartiesInv es) :
    (simulateQ (implEDFPaper hk₁ Δ qep maxSkip cfg π) oa).run es =
      (simulateQ (implEDFPaper hk₂ Δ qep maxSkip cfg π) oa).run es := by
  induction oa using OracleComp.inductionOn generalizing es with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind qy mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
        (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    rw [hLift, hLift]; simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rcases qy with n | t_sm
    · change (coinsE n).run es >>= _ = (coinsE n).run es >>= _
      simp only [coinsE, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u es hEs
    · obtain ⟨hEq, hPost⟩ := implEDFPaper_localCKA_eq hAg Δ qep maxSkip cfg π es t_sm hEs
      rw [hEq]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem =>
        ih u es' (hPost (u, es') hmem)

omit [SampleableType Pt] in
private lemma redPRNGAuthDFPaper_dhSchemeFb_eq
    {KR RSt K SS RS M E : Type} [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType KR]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF (DdhSt Pt) Pt RSt SS RS M (BitVec 256) E) :
    redPRNGAuthDFPaper (dhSchemeFb Dh) prng fs lam Δcka qep tL t A =
      redPRNGAuthDFPaper (dhScheme Dh) prng fs lam Δcka qep tL t A := by
  let mo : Mode := ⟨true, tL, t⟩
  unfold redPRNGAuthDFPaper authSimDFPaper engRunDFPaper
  refine congrArg (· >>= _) ?_
  have hInit : initPRNG (dhSchemeFb Dh) prng fs lam mo = initPRNG (dhScheme Dh) prng fs lam mo := rfl
  rw [hInit]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vs, h⟩ hmem => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · have hAll : AllPartiesInv (M := M) (E := Header Pt × E) (HS := PRNGState Pt RSt K)
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h } := by
      unfold initPRNG at hmem
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨kc, _, ⟨rtRes, _⟩, _, hmem⟩ := hmem
      rcases rtRes with _ | ⟨σ, k⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        cases hmem.1
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
          Option.some.injEq] at hmem
        rcases Prod.mk.inj hmem.1.symm with ⟨rfl, rfl⟩
        exact localPartyInv_mkParties Dh kc σ (fs.initSender k) (fs.initReceiver k)
    dsimp only
    exact congrArg (· >>= fun res => pure (some res))
      (simulateQ_implEDFPaper_localCKA_eq (hooksPRNG_localCKAAgree Dh prng fs mo)
        (2 + Δcka) qep fs.maxSkip (Config.auth t) ⟨true, tL, t⟩ A _ hAll)

private lemma vSend_ckaSync_gen_eq {KR RSt SS RS M E K : Type} [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δgame tStarGame Δcka : ℕ) (mo : Mode)
    (ctx : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E) (P : Party)
    (s : VP (Option (DdhSt Pt)) Pt RSt SS RS) (m : M) (pair : Option (M × M))
    (r : Option (BitVec 256)) (h : CKAState Pt Pt) (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    (hsc : CkaStateInv sc) (hs : OptPartySync sc P s) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo) ctx P s m pair r).run h)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend (hooksCKA (dhScheme Dh) prng fs Δcka mo) ctx P s m pair r).run h)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend (hooksCKA (dhScheme Dh) prng fs Δcka mo) ctx P s m pair r).run h)).run sc),
      CkaStateInv z.2 ∧ ∀ st' ct, z.1.1 = some (st', ct) →
        OptPartySync z.2 P st' ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q := by
  refine vSend_ckaSync_of_step1 (hk₁ := hooksCKA (dhSchemeFb Dh) prng fs Δcka mo)
    (hk₂ := hooksCKA (dhScheme Dh) prng fs Δcka mo) rfl
    (fun _ _ _ ss hdr m' _ => ⟨(fs.send ss hdr m').1, (fs.send ss hdr m').2, rfl⟩) ?_
  by_cases hSend : s.id.sendsIn (s.tcur + 1) = true
  · have hPSend : P.sendsIn (s.tcur + 1) = true := hs.1 ▸ hSend
    rcases hγ : s.γ with _ | γ
    · let K : Option (Pt × Pt) → HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt)
          (CKAState Pt Pt) (Option (VP (Option (DdhSt Pt)) Pt RSt SS RS)) :=
        fun ans => match ans with
          | none => pure none
          | some (T', Ik) => do
            cacheC (s.tcur + 1) (T', Ik); let p := prng.up s.root Ik
            if mo.tH + Δcka ≤ s.tcur + 1 then
              match ← liftC (CryptoGames.CKA.corrQuery P) with
              | none => pure none
              | some γ' => pure (some { s with tcur := s.tcur + 1, γ := some γ', curCkaMsg := some T',
                                                root := p.1, vS := some (fs.initSender p.2) })
            else pure (some { s with tcur := s.tcur + 1, γ := none, curCkaMsg := some T',
                                      root := p.1, vS := some (fs.initSender p.2) })
      have hPull : (vSendStep1 (hooksCKA (dhScheme Dh) prng fs Δcka mo) ctx P s r).run h =
          (((match r with
            | some c => liftC (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
            | none => if s.tcur + 1 = mo.tH then liftC (CryptoGames.CKA.challQuery P)
                      else liftC (CryptoGames.CKA.sendQuery P)) >>= K)).run h := by
        unfold vSendStep1; simp only [hSend, hγ, ↓reduceIte]; dsimp only [hooksCKA, K]
        rcases r with _ | c <;> split_ifs <;> simp only [StateT.run_bind, bind_assoc] <;>
          refine bind_congr fun ⟨a, s'⟩ => ?_ <;> rcases a with _ | ⟨T', Ik⟩
        all_goals first
          | (simp only [StateT.run_pure]; done)
          | (simp only [cacheC, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; done)
          | (simp only [cacheC, StateT.run_bind, StateT.run_modify, pure_bind, bind_assoc]
             refine bind_congr fun ⟨corrAns, s''⟩ => ?_
             rcases corrAns with _ | γ <;> simp only [StateT.run_pure, pure_bind])
      have hEqStart : vSendStep1 (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo) ctx P s r =
          vSendStep1 (hooksCKA (dhScheme Dh) prng fs Δcka mo) ctx P s r := by
        unfold vSendStep1; simp only [hSend, hγ, ↓reduceIte]; rfl
      rw [hEqStart]; refine ⟨rfl, fun w hw => ?_⟩
      rw [hPull, StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
      obtain ⟨⟨⟨ans, h₁⟩, sc₁⟩, hans, hw⟩ := hw
      have ⟨hsc₁, hep₁⟩ := liftC_sendFamily_support Dh Δgame tStarGame mo.tH (s.tcur + 1) P r h sc hsc hans
      have hstcur : s.tcur = sc.epoch P := by have h2 := hs.2; rw [hγ] at h2; exact h2
      rcases ans with _ | ⟨T', Ik⟩
      · dsimp only [K] at hw
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact ⟨hsc₁, fun _ hEq => nomatch hEq⟩
      · have ⟨hepP, hepQ⟩ := hep₁ T' Ik rfl; dsimp only at hsc₁ hepP hepQ; dsimp only [K] at hw
        simp only [cacheC, StateT.run_bind, StateT.run_modify, pure_bind] at hw
        by_cases hfin : mo.tH + Δcka ≤ s.tcur + 1
        · simp only [hfin, ↓reduceIte, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hw
          obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hw⟩ := hw
          have ⟨hsc₂_eq, hRole₂⟩ := liftC_corrQuery_support Dh Δgame tStarGame P _ sc₁ hsc₁ hcorr
          dsimp only at hsc₂_eq hRole₂; subst hsc₂_eq
          rcases corrAns with _ | γ' <;>
            (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw)
          · exact ⟨hsc₁, fun _ hEq => nomatch hEq⟩
          · exact ⟨hsc₁, fun s₁ hs₁ => by
              dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, by rw [hstcur, ← hepP]; exact hRole₂ γ' rfl⟩, hepQ⟩⟩
        · simp only [hfin, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hw
          subst hw; exact ⟨hsc₁, fun s₁ hs₁ => by
            dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, by dsimp; omega⟩, hepQ⟩⟩
    · unfold vSendStep1; simp only [hSend, hγ, ↓reduceIte]; dsimp only [hooksCKA]
      have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
      have hCoinsEq := fun coins => dhSchemeFb_send_of_roleOk Dh hRole hPSend coins
      rcases r with _ | c
      · simp only [StateT.run_bind, StateT.run_lift, cacheC, StateT.run_modify, StateT.run_pure,
          bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
        refine ⟨bind_congr fun p => by rw [(hCoinsEq p.1).1], fun w hw => ?_⟩
        rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hw
        simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨coins, _, hw⟩ := hw; subst hw
        exact ⟨hsc, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, (hCoinsEq coins).2⟩, fun _ _ => rfl⟩⟩
      · simp only [pure_bind, (hCoinsEq c).1, cacheC, StateT.run_bind, StateT.run_modify,
          StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hw => by
          subst hw; exact ⟨hsc, fun s₁ hs₁ => by
            dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, (hCoinsEq c).2⟩, fun _ _ => rfl⟩⟩⟩
  · unfold vSendStep1
    simp only [hSend, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hw => by
      subst hw; exact ⟨hsc, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨hs, fun _ _ => rfl⟩⟩⟩

private lemma commitE_ckaSync_gen {KR RSt SS RS M E K : Type}
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δgame tStarGame Δcka : ℕ) (mo : Mode)
    (s : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E) (P : Party)
    (old new : VP (Option (DdhSt Pt)) Pt RSt SS RS) (pos : Pos)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) (CKAState Pt Pt))
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hsc : CkaStateInv sc)
    (hS : ∀ Q, OptPartySync sc Q (s.st Q))
    (_hEs : es.abort = false → ∀ Q, OptPartySync sc Q (es.g.st Q))
    (hNew : new.id = P ∧
      (((decide (old.tcur < new.tcur) && old.γ.isNone) = false ∧ OptPartySync sc P new) ∨
       ((decide (old.tcur < new.tcur) && old.γ.isNone) = true ∧ new.γ = none ∧ new.tcur = sc.epoch P + 1))) :
    (commitE (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo) s P old new pos).run es =
      (commitE (hooksCKA (dhScheme Dh) prng fs Δcka mo) s P old new pos).run es ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((commitE (hooksCKA (dhScheme Dh) prng fs Δcka mo) s P old new pos).run es)).run sc),
      CkaStateInv z.2 ∧ (z.1.1 = none → OptCKASync z.1.2 z.2) ∧
      (∀ s₁, z.1.1 = some s₁ → z.1.2.abort = es.abort ∧ ∀ Q, OptPartySync z.2 Q (s₁.st Q)) := by
  have hAcc : ∀ (sc₁ : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
      (new' : VP (Option (DdhSt Pt)) Pt RSt SS RS),
      OptPartySync sc₁ P new' → (∀ Q, Q ≠ P → sc₁.epoch Q = sc.epoch Q) →
      ∀ Q, OptPartySync sc₁ Q (Function.update (s.accept P new pos).st P new' Q) := by
    intro sc₁ new' hP hQ Q
    by_cases hQP : Q = P
    · subst hQP; simp only [Function.update_self]; exact hP
    · simp only [Function.update_of_ne hQP, CryptoGames.SM.GameState.accept]
      exact optPartySync_of_epoch_eq (hS Q) (hQ Q hQP)
  refine ⟨rfl, fun z hz => ?_⟩
  unfold commitE abortE at hz; dsimp only [hooksCKA] at hz; rw [run_liftH_bind] at hz
  rcases hNew.2 with ⟨hCond, hSyncNew⟩ | ⟨hCond, hγNone, htcurNew⟩
  · rw [hCond] at hz
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨hsc, (fun hEq => by cases hEq), fun s₁ hs₁ => by
      cases hs₁; exact ⟨rfl, hAcc sc new hSyncNew (fun _ _ => rfl)⟩⟩
  · rw [hCond] at hz; simp only [↓reduceIte] at hz
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨⟨rcvAns, h₁⟩, sc₁⟩, hrcv, hz⟩ := hz
    have ⟨hsc₁, _, hRcvOk⟩ := liftC_receiveQuery_support Dh Δgame tStarGame P es.h sc hsc hrcv
    rcases rcvAns with _ | ⟨⟩
    · simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_modify,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨hsc₁, fun _ => ⟨hsc₁, fun hab => by cases hab⟩, fun _ hEq => by cases hEq⟩
    · have ⟨hepP, hepQ⟩ := hRcvOk rfl; dsimp only at hsc₁ hepP hepQ
      by_cases hfin : mo.tH + Δcka ≤ new.tcur
      · simp only [hfin, ↓reduceIte] at hz
        rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hz⟩ := hz
        have ⟨hsc₂_eq, hRole₂⟩ := liftC_corrQuery_support Dh Δgame tStarGame P h₁ sc₁ hsc₁ hcorr
        dsimp only at hsc₂_eq hRole₂; subst sc₂
        rcases corrAns with _ | γ'
        · simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_modify,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
          exact ⟨hsc₁, fun _ => ⟨hsc₁, fun hab => by cases hab⟩, fun _ hEq => by cases hEq⟩
        · simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hz; subst hz
          exact ⟨hsc₁, (fun hEq => by cases hEq), fun s₁ hs₁ => by
            cases hs₁
            exact ⟨rfl, hAcc sc₁ { new with γ := some γ' }
              ⟨hNew.1, by rw [htcurNew, ← hepP]; exact hRole₂ γ' rfl⟩ hepQ⟩⟩
      · simp only [hfin, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hz; subst hz
        exact ⟨hsc₁, (fun hEq => by cases hEq), fun s₁ hs₁ => by
          cases hs₁
          exact ⟨rfl, hAcc sc₁ new ⟨hNew.1, by rw [hγNone, htcurNew, hepP]⟩ hepQ⟩⟩

private lemma hooksCKA_ckaSyncPkg {KR RSt K SS RS M E : Type}
    [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δgame tStarGame Δcka : ℕ) (mo : Mode) :
    CkaSyncPkg Dh Δgame tStarGame
      (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo)
      (hooksCKA (dhScheme Dh) prng fs Δcka mo) where
  vSend_sync := vSend_ckaSync_gen_eq Dh prng fs Δgame tStarGame Δcka mo
  vRecv_pure := vRecv_hooksCKA_pure_eq Dh prng fs Δcka mo
  commit_sync := commitE_ckaSync_gen Dh prng fs Δgame tStarGame Δcka mo
  reveal_sync := ⟨rfl, fun ctx P vp h sc hsc z hz => by
    dsimp only [hooksCKA] at hz
    rcases hγ : vp.γ with _ | γ
    · simp only [hγ, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hz⟩ := hz
      have ⟨heq, _⟩ := liftC_corrQuery_support Dh Δgame tStarGame P h sc hsc hcorr
      subst heq
      rcases corrAns with _ | γ' <;>
        (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
         exact (Prod.mk.inj hz).2)
    · simp only [hγ, pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hz
      exact (Prod.mk.inj hz).2⟩

private lemma ckaBranch_redCKAAuthDFPaper_dhSchemeFb_eq {KR RSt K SS RS M E : Type}
    [SampleableType KR] [SampleableType K] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (Δgame tStarGame Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (b : Bool)
    (A : SchemeAdversaryDF (DdhSt Pt) Pt RSt SS RS M (BitVec 256) E) :
    CryptoGames.CKA.branch (dhSchemeFb Dh) Δgame tStarGame b
      (redCKAAuthDFPaper (dhSchemeFb Dh) prng fs lam Δcka qep tL t A) =
    CryptoGames.CKA.branch (dhScheme Dh) Δgame tStarGame b
      (redCKAAuthDFPaper (dhScheme Dh) prng fs lam Δcka qep tL t A) := by
  let mo : Mode := ⟨true, tL, t⟩
  rw [ckaBranch_dhSchemeFb_eq]
  unfold CryptoGames.CKA.branch redCKAAuthDFPaper authSimDFPaper engRunDFPaper
  refine bind_congr fun k => ?_; rw [StateT.run'_eq, StateT.run'_eq]
  refine congrArg (Prod.fst <$> ·) ?_
  have hInit : initCKA (dhSchemeFb Dh) prng fs lam mo = initCKA (dhScheme Dh) prng fs lam mo := rfl
  rw [hInit]; simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  let sc := CryptoGames.CKA.initState (dhScheme Dh) k b
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vs, h⟩, sc₁⟩ hmem => ?_
  obtain ⟨hscEq, hSyncInit⟩ := initCKA_optCKASync Dh prng fs lam Δgame tStarGame mo false sc
    (ckaStateInv_init Dh k b) (fun _ => rfl) hmem
  rw [hscEq]
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · dsimp only; simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
    exact congrArg (· >>= _) (simulateQ_implEDFPaper_ckaSync_eq
      (hooksCKA_ckaSyncPkg Dh prng fs Δgame tStarGame Δcka mo)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy A _ sc (hSyncInit vA vB rfl))

/-! ## `CasePaper` advantage bridges -/

theorem compileCkaDFAtomic_casePaper_advantage
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δgame tStarGame qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (Msgℓ ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q)
    (hshA : SendMsgsOkDF (fun m : Msgℓ ℓ => atomicShortPubB m.1) A) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let cka := dhScheme Dh; let prng := rootPRNG C.F encPt
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame
      ((compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
          (redCKAAuthDFCasePaperProg (q + 1) B0 qep maxForwardJumps tL t)).eval (fun _ => A) ()) =
    CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame
      (if 2 ≤ t ∧ tL = some (t - 2) then
        redCKAAuthDFShiftedDir2Paper cka prng fs lam qep (t - 1) t A
      else if 3 ≤ t ∧ tL = some (t - 3) then
        redCKAAuthDFShiftedPaper cka prng fs lam 1 qep (t - 2) t A
      else
        redCKAAuthDFPaper cka prng fs lam 1 qep tL t A) := by
  intro B0 cka prng fs
  unfold redCKAAuthDFCasePaperProg
  split_ifs
  · rw [← redCKAAuthDFShiftedPaperGen_zero cka prng fs lam qep (t - 1) t A]
    exact compileCkaDFAtomic_shiftedPaperGen_advantage Dh encPt C ℓ hℓ encT idOf lam
      Δgame tStarGame 0 qep q (t - 1) 0 t A hqA hshA
  · rw [← redCKAAuthDFShiftedPaperGen_one cka prng fs lam qep (t - 2) t A]
    exact compileCkaDFAtomic_shiftedPaperGen_advantage Dh encPt C ℓ hℓ encT idOf lam
      Δgame tStarGame 1 qep q (t - 2) t t A hqA hshA
  · have hCoin : CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
        ((compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
            (CryptoGames.SM.Construction.redCKAAuthDFPaperProg (q + 1) B0 1 qep
              maxForwardJumps tL t)).eval (fun _ => A) ())
        (redCKAAuthDFPaper (dhSchemeFb Dh) prng (fsAtomicB C ℓ encT idOf B0) lam 1 qep tL t A) := by
      have h := BundlesEval.compileCkaDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0
        (CryptoGames.SM.Construction.redCKAAuthDFPaperProg (q + 1) B0 1 qep
          maxForwardJumps tL t) A
      rwa [redCKAAuthDFPaperProg_eval_atomic Dh encPt C ℓ encT idOf lam 1 qep q tL t A hqA] at h
    have hFs :
        redCKAAuthDFPaper (dhSchemeFb Dh) prng (fsAtomicB C ℓ encT idOf B0) lam 1 qep tL t A =
        redCKAAuthDFPaper (dhSchemeFb Dh) prng fs lam 1 qep tL t A := by
      have hEng := runCKADFPaper_fsAtomicB_eq_lFS (dhSchemeFb Dh) prng C ℓ encT idOf lam B0 q
        1 qep ⟨true, tL, t⟩ false (Nat.le_refl _) A q hqA (Nat.le_refl q) hshA
      simp only [Mode.cfg, ↓reduceIte] at hEng
      unfold redCKAAuthDFPaper; exact congrArg (· >>= _) hEng
    rw [ckaAdvantage_congr (dhScheme Dh) Δgame tStarGame hCoin, ← ckaAdvantage_dhSchemeFb_eq,
      hFs, CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist,
      ckaBranch_redCKAAuthDFPaper_dhSchemeFb_eq Dh prng fs lam Δgame tStarGame 1 qep tL t true A,
      ckaBranch_redCKAAuthDFPaper_dhSchemeFb_eq Dh prng fs lam Δgame tStarGame 1 qep tL t false A]

theorem compilePrngDFAtomic_casePaper_advantage
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (Msgℓ ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q)
    (hshA : SendMsgsOkDF (fun m : Msgℓ ℓ => atomicShortPubB m.1) A) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let cka := dhScheme Dh; let prng := rootPRNG C.F encPt
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    CryptoGames.PRFPRNG.advantage prng
      ((compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
          (redPRNGAuthDFCasePaperProg (q + 1) B0 qep maxForwardJumps tL t)).eval (fun _ => A) ()) =
    CryptoGames.PRFPRNG.advantage prng
      (if 2 ≤ t ∧ tL = some (t - 2) then
        redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep (t - 1) t A
      else if 3 ≤ t ∧ tL = some (t - 3) then
        redPRNGAuthDFShiftedPaper cka prng fs lam 1 qep (t - 2) t A
      else
        redPRNGAuthDFPaper cka prng fs lam 1 qep tL t A) := by
  intro B0 cka prng fs
  unfold redPRNGAuthDFCasePaperProg
  split_ifs
  · rw [← redPRNGAuthDFShiftedPaperGen_false cka prng fs lam qep (t - 1) t A]
    exact compilePrngDFAtomic_shiftedPaperGen_advantage Dh encPt C ℓ hℓ encT idOf lam
      0 qep q (t - 1) t false A hqA hshA
  · rw [← redPRNGAuthDFShiftedPaperGen_true cka prng fs lam 1 qep (t - 2) t A]
    exact compilePrngDFAtomic_shiftedPaperGen_advantage Dh encPt C ℓ hℓ encT idOf lam
      1 qep q (t - 2) t true A hqA hshA
  · rw [prngAdvantage_congr prng
        (BundlesEval.compilePrngDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0
          (CryptoGames.SM.Construction.redPRNGAuthDFPaperProg (q + 1) B0 1 qep
            maxForwardJumps tL t) A),
      redPRNGAuthDFPaperProg_advantage_atomic Dh encPt C ℓ encT idOf lam 1 qep q tL t A hqA,
      redPRNGAuthDFPaper_dhSchemeFb_eq Dh prng (fsAtomicB C ℓ encT idOf B0) lam 1 qep tL t A,
      redPRNGAuthDFPaper_fsAtomicB_eq_lFS cka prng C ℓ encT idOf lam B0 q 1 qep tL t
        (Nat.le_refl _) A q hqA (Nat.le_refl q) hshA]

end PaperAtomicBridges

end Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper
