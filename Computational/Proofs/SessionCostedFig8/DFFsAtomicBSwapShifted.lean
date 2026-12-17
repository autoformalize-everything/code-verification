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
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux
import Computational.Proofs.Fig8SchemeBridge

/-!
# Atomic Compiler and `FsAtomicBSwap` Bridges for Shifted Paper `DeliverForge` Reductions

Proves evaluation, `CoinSimEquiv`, and `FsAtomicBSwap` bridges for
`compile{Cka,Prng}DFAtomic` applied to `red{CKA,PRNG}AuthDFShiftedPaperGenProg`.
-/

open scoped ENNReal
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAead lChainPRG lFS lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Config Pos Record)
open CryptoGames.SM.Construction (CKAState Header Mode PRNGState PartyState
  initPRNG liftC mkParties sampleT)
open CryptoGames.SM.Construction.DeliverForge (AdversaryDF AdversaryCompDF CKAStateShifted
  MakesAtMostQueriesDF SchemeAdversaryDF afterCorrShifted authSimDFShiftedPaperGen
  cacheCShifted corrEShiftedPaper deliverForgeE deliverForgeEB1 engRunDFShiftedPaperGen
  hooksCKAShifted implEDFShiftedPaperGen initCKAShifted injectEB1 liftCShifted
  redCKAAuthDFShiftedDir2Paper redCKAAuthDFShiftedPaper redPRNGAuthDFShiftedPaperGen
  setγPreShifted trivB1)
open CryptoGames.SM.Engine (Ctx EState HM Hooks HooksVRInv Policy RSReach SMEngineInv
  SMVRInv VP abortE coinsE commitE run_liftH_bind vRecv vRecvStep1 vSend vSendStep1)
open CryptoVerification.LibsignalSession (ckaAdvantage_dhSchemeFb_eq)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge (AllPartiesInv CkaStateInv
  DdhRoleOk HooksLocalCKAAgree OptCKASync OptPartySync accept_st_eq ckaBranch_dhSchemeFb_eq
  ckaFullImpl ckaStateInv_init commitE_localCKA_eq dhSchemeFb_receive_of_roleOk
  dhSchemeFb_send_of_roleOk hooksPRNG_localCKAAgree implE_localCKA_eq liftC_corrQuery_support
  liftC_receiveQuery_support liftC_sendFamily_support localPartyInv_mkParties
  optPartySync_of_epoch_eq simulateQ_ckaFullImpl_liftProb vRecv_localCKA_eq)
open CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open ReductionDsl (CostedReduction ckaTargetIface prngTargetIface)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv ckaAdvantage_congr
  prngAdvantage_congr)
open Computational.Proofs.ReductionDsl.Fig8Atomic (RSReachB aeadAtomic atomicShortPubB
  dhSchemeFb fsAtomicB fsAtomicB_receive_eq fsAtomicB_send_eq)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow compileCkaDFAtomic
  compilePrngDFAtomic)
open Computational.Proofs.SessionCostedFig8.FsAtomicBSwap (HooksLocalFsAgree
  hooksPRNG_localFsAgree hooksPRNG_vrInv_lFS hooks_vrInv_lFS_pure implE_localFs_eq
  vRecv_localFs_eq)
open Computational.Proofs.SessionCostedFig8.SwapCore (CkaSyncPkg challE_ckaSync_eq
  corrEShiftedPaper_ckaSync_eq deliverE_ckaSync_eq deliverForgeEGen_ckaSync_eq
  injectEB1_ckaSync_eq injectE_ckaSync_eq simulateQ_ckaSync_of_step transmitE_ckaSync_eq
  vSend_ckaSync_of_step1)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

public section

namespace Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted

set_option autoImplicit false
set_option linter.dupNamespace false

open OracleSpec OracleComp

section ShiftedPaperAtomicBridges

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local instance instInhabitedPtBSwapShifted : Inhabited Pt := ⟨0⟩

local notation "DDHSt" => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "SS256" => RatchetSenderState (BitVec 256)
local notation "RS256" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "MsgPt" => fun (ℓ : ℕ) => LibsignalMsgPublicPart × Plain ℓ
local notation "Ct32" => ℕ × LibsignalCiphertextWithSalt32

/-- Shifted paper CKA reduction wrapper unifying `ShiftedPaper` (`Δcka = 1`, `tStarH = tStar`)
and `ShiftedDir2Paper` (`Δcka = 0`, `tStarH = 0`). -/
abbrev redCKAAuthDFShiftedPaperGen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep l tStarH tStar : ℕ)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    CryptoGames.CKA.Adversary Γ CCoins T I :=
  show CryptoGames.CKA.AdversaryComp Γ CCoins T I Bool from
  authSimDFShiftedPaperGen (decide (Δcka = 0)) l fs Δcka qep
    (hooksCKAShifted cka prng fs l tStarH)
    (initCKAShifted cka prng fs lam l) {} (some (l - 1)) tStar A

omit [Zero Pt] [SampleableType Pt] in
theorem redCKAAuthDFShiftedPaperGen_one {ℓ : ℕ}
    (cka : CKAScheme (BitVec 256) DDHSt (BitVec 256) Pt Pt)
    (prng : PRFPRNG (BitVec 256) (BitVec 256) Pt (BitVec 256))
    (fs : FSAEADScheme (BitVec 256) SS256 RS256 (Header Pt) (MsgPt ℓ) Ct32)
    (lam : Pt) (qep l tStar : ℕ)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt)) :
    redCKAAuthDFShiftedPaperGen cka prng fs lam 1 qep l tStar tStar A =
      redCKAAuthDFShiftedPaper cka prng fs lam 1 qep l tStar A :=
  CryptoGames.SM.Construction.DeliverForge.authSimDFShiftedPaperGen_false l fs 1 qep _ _ _ _ tStar A

omit [Zero Pt] [SampleableType Pt] in
theorem redCKAAuthDFShiftedPaperGen_zero {ℓ : ℕ}
    (cka : CKAScheme (BitVec 256) DDHSt (BitVec 256) Pt Pt)
    (prng : PRFPRNG (BitVec 256) (BitVec 256) Pt (BitVec 256))
    (fs : FSAEADScheme (BitVec 256) SS256 RS256 (Header Pt) (MsgPt ℓ) Ct32)
    (lam : Pt) (qep l tStar : ℕ)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt)) :
    redCKAAuthDFShiftedPaperGen cka prng fs lam 0 qep l 0 tStar A =
      redCKAAuthDFShiftedDir2Paper cka prng fs lam qep l tStar A :=
  CryptoGames.SM.Construction.DeliverForge.authSimDFShiftedPaperGen_true l fs qep _ _ _ _ tStar A

/-! ## Shared DF helpers (also used by `DFFsAtomicBSwapPaper`) -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
lemma badSendMsgDF_query_bind_step {St Msg Coins C α : Type} (ok : Msg → Bool)
    (qy : (unifSpec + CryptoGames.SM.specDF St Msg Coins C).Domain)
    (mx : (unifSpec + CryptoGames.SM.specDF St Msg Coins C).Range qy →
      AdversaryCompDF St Msg Coins C α)
    (h : IsQueryBoundP
      ((liftM (OracleSpec.query qy) :
        OracleComp (unifSpec + CryptoGames.SM.specDF St Msg Coins C) _) >>= mx)
      (fun t => badSendMsgDF (St := St) (Coins := Coins) (C := C) ok t = true) 0) :
    badSendMsgDF (St := St) (Coins := Coins) (C := C) ok qy = false ∧
      ∀ u, IsQueryBoundP (mx u)
        (fun t => badSendMsgDF (St := St) (Coins := Coins) (C := C) ok t = true) 0 := by
  rw [isQueryBoundP_query_bind_iff] at h
  rcases h with ⟨hq0, hmx⟩
  have hbf : badSendMsgDF (St := St) (Coins := Coins) (C := C) ok qy = false :=
    Bool.eq_false_iff.mpr (hq0.resolve_right (by omega))
  refine ⟨hbf, fun u => ?_⟩
  have hu := hmx u; simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hu; exact hu

omit [Zero Pt] [SampleableType Pt] in
private lemma deliverForgeEGen_localCKA_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV : Type} [DecidableEq M] [DecidableEq E] [Inhabited E]
    {hk₁ hk₂ : Hooks TSpec HS DDHSt Pt RSt SS RS M E (BitVec 256) DDHSt σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂)
    (b1 : Bool) (Δ qep tStar : ℕ) (cfg : Config M)
    (P : Party) (c c' : Header Pt × E)
    (es : EState (VP DDHSt Pt σV ssV rsV) M (Header Pt × E) HS)
    (hEs : AllPartiesInv es) :
    (CryptoGames.SM.Engine.deliverForgeEGen b1 hk₁ Δ qep tStar cfg (P, c, c')).run es =
      (CryptoGames.SM.Engine.deliverForgeEGen b1 hk₂ Δ qep tStar cfg (P, c, c')).run es ∧
    ∀ res ∈ support
      ((CryptoGames.SM.Engine.deliverForgeEGen b1 hk₂ Δ qep tStar cfg (P, c, c')).run es),
      AllPartiesInv res.2 := by
  cases b1 <;> [
    unfold CryptoGames.SM.Engine.deliverForgeEGen deliverForgeE abortE;
    unfold CryptoGames.SM.Engine.deliverForgeEGen deliverForgeEB1 abortE] <;>
  (simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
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
               subst hmem; exact hEs)

omit [DecidableEq Pt] [SampleableType Pt] in
private lemma initPRNG_allPartiesInv {KR RSt K SS RS M E : Type}
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (mo : Mode)
    {vA vB : VP DDHSt Pt (Option RSt) SS RS} {h : PRNGState Pt RSt K}
    (hmem : (some (vA, vB), h) ∈ support ((initPRNG (dhScheme Dh) prng fs lam mo).run {})) :
    AllPartiesInv (M := M) (E := Header Pt × E)
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h } := by
  unfold initPRNG at hmem
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
  obtain ⟨kc, _, ⟨rtRes, _⟩, _, hmem⟩ := hmem
  rcases rtRes with _ | ⟨σ, k⟩
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    cases hmem.1
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
      Option.some.injEq] at hmem
    rcases Prod.mk.inj hmem.1.symm with ⟨rfl, rfl⟩
    exact localPartyInv_mkParties Dh kc σ (fs.initSender k) (fs.initReceiver k)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
lemma initPRNG_vrInv_lFS {KC Γ CCoins I KR RSt : Type} [SampleableType KC]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : I) (B_q qAdv : ℕ) (mo : Mode)
    {vA vB : PartyState Γ Pt (Option RSt) SS256 RS256} {h : PRNGState Pt RSt (BitVec 256)}
    (hmem : (some (vA, vB), h) ∈ support
      ((initPRNG cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo).run {})) :
    SMVRInv (RSReachB maxForwardJumps) B_q qAdv
      ({ st := fun P => match P with | .A => vA | .B => vB, b := false } :
        Ctx Γ Pt (Option RSt) SS256 RS256 (MsgPt ℓ) Ct32) := by
  intro P t₀ v hv
  have hmem' := hmem
  unfold initPRNG at hmem'
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem'
  obtain ⟨kc, _, ⟨rtRes, _⟩, _, hmem'⟩ := hmem'
  rcases rtRes with _ | ⟨σ, k⟩
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    cases hmem'.1
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
      Option.some.injEq] at hmem'
    rcases Prod.mk.inj hmem'.1.symm with ⟨rfl, rfl⟩
    cases P
    · dsimp only at hv; split_ifs at hv
      cases hv
      exact (RSReachB.init
        ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k).mono (Nat.zero_le _)
    · dsimp only at hv; cases hv

/-! ## Shallow evaluation and `CoinSimEquiv` bridges -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma hooksCKAShifted_commit_vR {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (l tStar : ℕ)
    (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (old new : VP (Option Γ) T RSt SS RS) (h : CKAStateShifted Γ T I) :
    ∀ res ∈ support (((hooksCKAShifted cka prng fs l tStar).commit ctx P old new).run h),
      ∀ new', res.1 = some new' → new'.vR = new.vR := by
  intro ⟨ans, h'⟩ hmem new' hEq; dsimp only at hEq; subst hEq
  dsimp only [hooksCKAShifted] at hmem
  by_cases h1 : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
  · simp only [h1, ↓reduceIte, liftCShifted, StateT.run_bind, StateT.run_lift,
      mem_support_bind_iff] at hmem
    obtain ⟨rcvRes, _, hmem⟩ := hmem
    rcases rcvRes with _ | ⟨⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      cases hmem.1
    · dsimp only at hmem
      by_cases h2 : l + 2 ≤ new.tcur
      · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at hmem
        obtain ⟨γ?, _, hmem⟩ := hmem
        rcases γ? with _ | γ'
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          cases hmem.1
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
            Option.some.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩; rfl
      · simp only [h2, ↓reduceIte] at hmem
        by_cases h3 : new.tcur + 1 ≤ l
        · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at hmem
          obtain ⟨γ?, _, hmem⟩ := hmem
          rcases γ? with _ | γ'
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            cases hmem.1
          · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
              Option.some.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩; rfl
        · simp only [h3, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq, Option.some.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; rfl

omit [Zero Pt] [SampleableType Pt] in
private lemma hooksCKAShifted_vrInv_fsAtomicB
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 l tStarH : ℕ) :
    HooksVRInv (RSReach maxForwardJumps)
      (hooksCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) l tStarH) where
  mono hle hv := hv.mono hle
  startRecv_step := CryptoGames.SM.Construction.hooksCKAShifted_startRecv_rs
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) l tStarH
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
  fsRecv_step _ _ _ rs hdr e _ _ res hVR hmem v' i' m' hEq := by
    rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq
    dsimp only [hooksCKAShifted] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
      Option.some.injEq] at hmem
    exact (BundlesEval.fsAtomicB_receive_rsReach C ℓ encT idOf B0 _ hVR hmem.1.symm).2
  commit_vR := hooksCKAShifted_commit_vR (dhSchemeFb Dh) (rootPRNG C.F encPt)
    (fsAtomicB C ℓ encT idOf B0) l tStarH

omit [Zero Pt] in
private lemma redCKAAuthDFShiftedPaperGenProg_eval_atomic
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q l tStarH tStar : ℕ)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    ((CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
        maxForwardJumps l tStarH tStar :
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (CryptoGames.CKA.ckaIface (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
          (BitVec 256) SS256 RS256 (MsgPt ℓ) Ct32
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
    redCKAAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l tStarH tStar A := by
  intro B0
  exact CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg_eval_vr
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
    (q + 1) B0 q Δcka qep l tStarH tStar
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hooksCKAShifted_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 l tStarH)
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
    (fun _ _ _ _ _ _ hVR hrec =>
      (BundlesEval.fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q))
    A q hqA (Nat.le_refl q)

omit [Zero Pt] in
private lemma redPRNGAuthDFShiftedPaperGenProg_advantage_atomic
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q l t : ℕ) (useSafeCh : Bool)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CryptoGames.PRFPRNG.advantage (rootPRNG C.F encPt)
      ((CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
          maxForwardJumps l t useSafeCh :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (CryptoGames.PRFPRNG.prngIface (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256)
            (BitVec 256) (BitVec 256) SS256 RS256 (MsgPt ℓ) Ct32
            ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
          _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
    CryptoGames.PRFPRNG.advantage (rootPRNG C.F encPt)
      (redPRNGAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l t useSafeCh A) := by
  intro B0
  exact CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperProg_advantage_vr
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
    (q + 1) B0 q Δcka qep l t useSafeCh
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (BundlesEval.hooksPRNG_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 ⟨useSafeCh, some (l - 1), t⟩)
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
    (fun _ _ _ _ _ _ hVR hrec =>
      (BundlesEval.fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q))
    A q hqA (Nat.le_refl q)

theorem compileCkaDFAtomic_shiftedPaperGen_coinSimEquiv
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q l tStarH tStar : ℕ)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      ((compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
            maxForwardJumps l tStarH tStar)).eval (fun _ => A) ())
      (redCKAAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l tStarH tStar A) := by
  intro B0
  rw [← redCKAAuthDFShiftedPaperGenProg_eval_atomic Dh encPt C ℓ encT idOf lam
    Δcka qep q l tStarH tStar A hqA]
  exact BundlesEval.compileCkaDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem compilePrngDFAtomic_shiftedPaperGen_coinSimEquiv
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q l t : ℕ) (useSafeCh : Bool)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (prngTargetIface ℓ Pt).fwdU
      ((compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
          (CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
            maxForwardJumps l t useSafeCh)).eval (fun _ => A) ())
      ((CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
          maxForwardJumps l t useSafeCh :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (CryptoGames.PRFPRNG.prngIface (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256)
            (BitVec 256) (BitVec 256) SS256 RS256 (MsgPt ℓ) Ct32
            ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
          _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0
  exact BundlesEval.compilePrngDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

/-! ## Local FS and local CKA swap bridges -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma badSendMsgDF_to_badSendMsg {St Msg Coins C : Type} (ok : Msg → Bool)
    (t3 : (((Party × Msg × Option Coins →ₒ Option C) +
        (Party × Msg × Msg × Option Coins →ₒ Option C)) +
        (Party × C →ₒ Option (CryptoGames.SM.RecvResult Msg))).Domain)
    (h : badSendMsgDF (St := St) (Coins := Coins) (C := C) ok
      (.inr (.inl (.inl (.inl t3)))) = false) :
    CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
      (St := St) (Coins := Coins) (C := C) ok (.inr (.inl (.inl t3))) = false := by
  rcases t3 with (⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩ <;> exact h

omit [Zero Pt] [SampleableType Pt] in
private lemma hooksCKAShifted_vrInv_lFS
    {KC Γ CCoins I KR RSt : Type} [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (l tStarH : ℕ) :
    HooksVRInv (RSReachB maxForwardJumps)
      (hooksCKAShifted cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) l tStarH) :=
  hooks_vrInv_lFS_pure C ℓ encT idOf _
    (CryptoGames.SM.Construction.hooksCKAShifted_startRecv_rs cka prng
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) l tStarH
      (RSReachB.init
        ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps))
    (fun _ _ _ _ _ _ _ => rfl)
    (hooksCKAShifted_commit_vR cka prng
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) l tStarH)

omit [Zero Pt] [SampleableType Pt] in
private lemma hooksCKAShifted_localFsAgree
    {KC Γ CCoins I KR RSt : Type} [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 l tStarH : ℕ) :
    HooksLocalFsAgree ℓ B0
      (hooksCKAShifted cka prng (fsAtomicB C ℓ encT idOf B0) l tStarH)
      (hooksCKAShifted cka prng
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) l tStarH) where
  startSend_eq := by unfold hooksCKAShifted fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
  startRecv_eq := by unfold hooksCKAShifted fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
  fsSend_eq _ _ _ ss hdr m _ hm := by
    dsimp only [hooksCKAShifted]; rw [fsAtomicB_send_eq C ℓ encT idOf B0 ss hdr m hm]
  fsRecv_eq _ _ _ rs hdr e _ hlen := by
    dsimp only [hooksCKAShifted]; rw [fsAtomicB_receive_eq C ℓ encT idOf B0 rs hdr e hlen]
  commit_eq := by unfold hooksCKAShifted; rfl
  reveal_eq := by unfold hooksCKAShifted; rfl

omit [Zero Pt] [SampleableType Pt] in
private lemma implEDFShiftedPaper_localFs_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS Γ RSt CCoins γV σV : Type}
    {ℓ B0 B_q q' l Δ qep tStar : ℕ} {b1 : Bool} {mo' : Mode}
    {hk₁ hk₂ : Hooks TSpec HS Γ Pt RSt SS256 RS256 (MsgPt ℓ) Ct32 CCoins γV σV SS256 RS256}
    (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂)
    (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (es : EState (VP γV Pt σV SS256 RS256) (MsgPt ℓ) (Header Pt × Ct32) HS)
    (t : (CryptoGames.SM.specDF (PartyState Γ Pt RSt SS256 RS256) (MsgPt ℓ) CCoins
      (Header Pt × Ct32)).Domain)
    (hBad : badSendMsgDF (St := PartyState Γ Pt RSt SS256 RS256) (Coins := CCoins)
      (C := Header Pt × Ct32) (fun m => atomicShortPubB m.1) (.inr t) = false)
    (hVR : SMVRInv (RSReachB maxForwardJumps) B_q (q' + 1) es.g) :
    (implEDFShiftedPaperGen b1 l hk₁ Δ qep maxForwardJumps tStar
      mo'.cfg mo'.policy (.inr t)).run es =
    (implEDFShiftedPaperGen b1 l hk₂ Δ qep maxForwardJumps tStar
      mo'.cfg mo'.policy (.inr t)).run es := by
  have hkB : (B_q - (q' + 1) + 1) * (maxForwardJumps + 1) ≤ B0 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB0
  have hCommit : commitE hk₁ = commitE hk₂ := by unfold commitE; rw [hAg.commit_eq]
  rcases t with ((t3 | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact implE_localFs_eq hAg hVRHk hB0 es (.inl (.inl t3))
      (badSendMsgDF_to_badSendMsg (fun m => atomicShortPubB m.1) t3 hBad) hVR
  · cases b1
    · exact implE_localFs_eq hAg hVRHk hB0 es (.inl (.inr (P, c))) rfl hVR
    · change (injectEB1 hk₁ qep tStar mo'.cfg (P, c)).run es =
        (injectEB1 hk₂ qep tStar mo'.cfg (P, c)).run es
      unfold injectEB1; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · rfl
      · simp only [run_liftH_bind,
          vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c none es.h (hVR P), hCommit]
  · change (corrEShiftedPaper l hk₁ mo'.policy P).run es =
      (corrEShiftedPaper l hk₂ mo'.policy P).run es
    unfold corrEShiftedPaper; rw [hAg.reveal_eq]
  · cases b1 <;> [
      (change (deliverForgeE hk₁ Δ qep mo'.cfg (P, c, c')).run es =
         (deliverForgeE hk₂ Δ qep mo'.cfg (P, c, c')).run es; unfold deliverForgeE);
      (change (deliverForgeEB1 hk₁ qep tStar mo'.cfg (P, c, c')).run es =
         (deliverForgeEB1 hk₂ qep tStar mo'.cfg (P, c, c')).run es; unfold deliverForgeEB1)] <;>
    (simp only [StateT.run_bind, StateT.run_get, pure_bind]
     split_ifs
     · rfl
     · rcases es.g.inTransit P.other c with _ | r
       · rfl
       · dsimp only; split_ifs
         · rfl
         · simp only [run_liftH_bind,
             vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c' none es.h (hVR P), hCommit])

omit [Zero Pt] [SampleableType Pt] in
private lemma simulateQ_implEDFShiftedPaper_localFs_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS Γ RSt CCoins γV σV α : Type}
    {ℓ L B0 B_q q l Δ qep tStar : ℕ} {b1 : Bool} {mo' : Mode}
    {hk₁ hk₂ : Hooks TSpec HS Γ Pt RSt SS256 RS256 (MsgPt ℓ) Ct32 CCoins γV σV SS256 RS256}
    (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂)
    (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    {oa : AdversaryCompDF (PartyState Γ Pt RSt SS256 RS256) (MsgPt ℓ) CCoins (Header Pt × Ct32) α}
    (hoa : oa.IsQueryBoundP (ReductionDsl.isGameQuery
      (G := CryptoGames.SM.specDF (PartyState Γ Pt RSt SS256 RS256) (MsgPt ℓ) CCoins
        (Header Pt × Ct32))) q)
    (hSendOk : oa.IsQueryBoundP (fun t => badSendMsgDF (St := PartyState Γ Pt RSt SS256 RS256)
      (Coins := CCoins) (C := Header Pt × Ct32) (fun m => atomicShortPubB m.1) t = true) 0)
    (es : EState (VP γV Pt σV SS256 RS256) (MsgPt ℓ) (Header Pt × Ct32) HS)
    (hInv : SMEngineInv L B_q q es.g)
    (hVR : SMVRInv (RSReachB maxForwardJumps) B_q q es.g) :
    (simulateQ (implEDFShiftedPaperGen b1 l hk₁ Δ qep maxForwardJumps tStar
      mo'.cfg mo'.policy) oa).run es =
    (simulateQ (implEDFShiftedPaperGen b1 l hk₂ Δ qep maxForwardJumps tStar
      mo'.cfg mo'.policy) oa).run es := by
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
      rw [implEDFShiftedPaper_localFs_eq hAg hVRHk hB0 es t_sm hBad hVR]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem =>
        ih u (by simpa using hmx u) (hSendMx u) es'
          (CryptoGames.SM.Engine.implEDFShiftedPaper_inv b1 hk₂ l mo'.cfg mo'.policy es t_sm hInv
            (u, es') hmem)
          (CryptoGames.SM.Engine.implEDFShiftedPaper_vrInv b1 hk₂ hVRHk l mo'.cfg mo'.policy es t_sm
            hInv hVR (u, es') hmem)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma afterCorrShifted_st_eq {St Msg C : Type} (l : ℕ)
    (s : CryptoGames.SM.GameState St Msg C) (P : Party) :
    (afterCorrShifted l s P).st = s.st := by
  unfold afterCorrShifted CryptoGames.SM.GameState.leak; split_ifs <;> rfl

omit [Zero Pt] [SampleableType Pt] in
private lemma implEDFShiftedPaper_localCKA_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV : Type} [DecidableEq M] [DecidableEq E] [Inhabited E]
    {hk₁ hk₂ : Hooks TSpec HS DDHSt Pt RSt SS RS M E (BitVec 256) DDHSt σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂)
    (b1 : Bool) (l Δ qep maxSkip tStar : ℕ) (cfg : Config M) (π : Policy)
    (es : EState (VP DDHSt Pt σV ssV rsV) M (Header Pt × E) HS)
    (t : (CryptoGames.SM.specDF (PartyState DDHSt Pt RSt SS RS) M (BitVec 256)
      (Header Pt × E)).Domain)
    (hEs : AllPartiesInv es) :
    (implEDFShiftedPaperGen b1 l hk₁ Δ qep maxSkip tStar cfg π (.inr t)).run es =
      (implEDFShiftedPaperGen b1 l hk₂ Δ qep maxSkip tStar cfg π (.inr t)).run es ∧
    ∀ res ∈ support
      ((implEDFShiftedPaperGen b1 l hk₂ Δ qep maxSkip tStar cfg π (.inr t)).run es),
      AllPartiesInv res.2 := by
  rcases t with ((t3 | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact implE_localCKA_eq hAg Δ qep maxSkip cfg π es (.inl (.inl t3)) hEs
  · cases b1
    · exact implE_localCKA_eq hAg Δ qep maxSkip cfg π es (.inl (.inr (P, c))) hEs
    · change (injectEB1 hk₁ qep tStar cfg (P, c)).run es =
          (injectEB1 hk₂ qep tStar cfg (P, c)).run es ∧
        ∀ res ∈ support ((injectEB1 hk₂ qep tStar cfg (P, c)).run es), AllPartiesInv res.2
      unfold injectEB1 abortE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · exact ⟨rfl, fun _ h => by
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; subst h; exact hEs⟩
      · have hvr := vRecv_localCKA_eq hAg es.g P (es.g.st P) c none es.h (hEs P)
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
  · change (corrEShiftedPaper l hk₁ π P).run es = (corrEShiftedPaper l hk₂ π P).run es ∧
      ∀ res ∈ support ((corrEShiftedPaper l hk₂ π P).run es), AllPartiesInv res.2
    refine ⟨by unfold corrEShiftedPaper; rw [hAg.reveal_eq], fun res hmem => ?_⟩
    unfold corrEShiftedPaper abortE at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P))
    · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact hEs
    · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
      by_cases hdoom : (π.leakDoom es.g (afterCorrShifted l es.g P) || π.corrDoom es.g P)
      · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hEs
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind,
          mem_support_bind_iff] at hmem
        obtain ⟨⟨revRes, h'⟩, _, hmem⟩ := hmem
        rcases revRes with _ | stP <;>
          (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
             support_pure, Set.mem_singleton_iff] at hmem; subst hmem)
        · exact hEs
        · intro Q; simpa [AllPartiesInv, afterCorrShifted_st_eq] using hEs Q
  · exact deliverForgeEGen_localCKA_eq hAg b1 Δ qep tStar cfg P c c' es hEs

omit [Zero Pt] [SampleableType Pt] in
private lemma simulateQ_implEDFShiftedPaper_localCKA_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {HS RSt SS RS M E σV ssV rsV α : Type} [DecidableEq M] [DecidableEq E] [Inhabited E]
    {hk₁ hk₂ : Hooks TSpec HS DDHSt Pt RSt SS RS M E (BitVec 256) DDHSt σV ssV rsV}
    (hAg : HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ) hk₁ hk₂)
    (b1 : Bool) (l Δ qep maxSkip tStar : ℕ) (cfg : Config M) (π : Policy)
    (oa : AdversaryCompDF (PartyState DDHSt Pt RSt SS RS) M (BitVec 256) (Header Pt × E) α)
    (es : EState (VP DDHSt Pt σV ssV rsV) M (Header Pt × E) HS)
    (hEs : AllPartiesInv es) :
    (simulateQ (implEDFShiftedPaperGen b1 l hk₁ Δ qep maxSkip tStar cfg π) oa).run es =
      (simulateQ (implEDFShiftedPaperGen b1 l hk₂ Δ qep maxSkip tStar cfg π) oa).run es := by
  induction oa using OracleComp.inductionOn generalizing es with
  | pure _ => rfl
  | query_bind qy mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rcases qy with n | t_sm
    · change (coinsE n).run es >>= _ = (coinsE n).run es >>= _
      simp only [coinsE, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u es hEs
    · obtain ⟨hEq, hInv⟩ := implEDFShiftedPaper_localCKA_eq hAg b1 l Δ qep maxSkip tStar cfg π
        es t_sm hEs
      change (implEDFShiftedPaperGen b1 l hk₁ Δ qep maxSkip tStar cfg π (.inr t_sm)).run es >>= _ =
        (implEDFShiftedPaperGen b1 l hk₂ Δ qep maxSkip tStar cfg π (.inr t_sm)).run es >>= _
      rw [hEq]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem =>
        ih u es' (hInv _ hmem)

theorem redPRNGAuthDFShiftedPaperGen_atomic_eq
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 B_q Δcka qep l t : ℕ) (useSafeCh : Bool)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (qAdv : ℕ) (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : SendMsgsOkDF (fun m : MsgPt ℓ => atomicShortPubB m.1) A) :
    redPRNGAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l t useSafeCh A =
      redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t useSafeCh A := by
  have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery
      (G := CryptoGames.SM.specDF (PartyState DDHSt Pt (BitVec 256) SS256 RS256)
        (MsgPt ℓ) (BitVec 256) (Header Pt × Ct32))) qAdv := by
    refine hA.of_imp fun x hx => ?_; rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
  let mo : Mode := ⟨useSafeCh, some (l - 1), t⟩
  let mo' : Mode := ⟨true, some (l - 1), t⟩
  have hStep1 :
      redPRNGAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l t useSafeCh A =
      redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l t useSafeCh A := by
    unfold redPRNGAuthDFShiftedPaperGen authSimDFShiftedPaperGen engRunDFShiftedPaperGen
    refine congrArg (· >>= _) ?_
    change (initPRNG (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo).run {} >>= _ =
      (initPRNG (dhScheme Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo).run {} >>= _
    have hInit :
        initPRNG (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo =
        initPRNG (dhScheme Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo := rfl
    rw [hInit]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vs, h⟩ hmem => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · rfl
    · dsimp only
      exact congrArg (· >>= fun res => pure (some res))
        (simulateQ_implEDFShiftedPaper_localCKA_eq
          (hooksPRNG_localCKAAgree Dh (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo)
          (!useSafeCh) l (2 + Δcka) qep (fsAtomicB C ℓ encT idOf B0).maxSkip t
          (Config.auth t) mo'.policy A _
          (initPRNG_allPartiesInv Dh (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo hmem))
  rw [hStep1]
  unfold redPRNGAuthDFShiftedPaperGen authSimDFShiftedPaperGen engRunDFShiftedPaperGen
  refine congrArg (· >>= _) ?_
  have hInitEq :
      initPRNG (dhScheme Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo =
      initPRNG (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo := by
    unfold initPRNG fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
  change (initPRNG (dhScheme Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo).run {} >>= _ =
    (initPRNG (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo).run {} >>= _
  rw [hInitEq]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vs, h⟩ hmem => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · let es₀ : EState (VP DDHSt Pt (Option (BitVec 256)) SS256 RS256) (MsgPt ℓ) (Header Pt × Ct32)
        (PRNGState Pt (BitVec 256) (BitVec 256)) :=
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h }
    have hInv₀ : SMEngineInv (B_q + 1) B_q qAdv es₀.g :=
      (SMEngineInv.init _ false le_rfl (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))).mono hqB
    dsimp only
    exact congrArg (· >>= fun res => pure (some res))
      (simulateQ_implEDFShiftedPaper_localFs_eq (mo' := mo')
        (hooksPRNG_localFsAgree (dhScheme Dh) (rootPRNG C.F encPt) C ℓ encT idOf B0 mo)
        (hooksPRNG_vrInv_lFS (dhScheme Dh) (rootPRNG C.F encPt) C ℓ encT idOf mo)
        hB0 hA' hSendOk es₀ hInv₀
        (initPRNG_vrInv_lFS (dhScheme Dh) (rootPRNG C.F encPt) C ℓ encT idOf lam B_q qAdv mo hmem))

/-! ## CKA-sync swap for shifted paper CKA reductions -/

omit [DecidableEq Pt] in
private lemma liftCShifted_mem_to_liftC {α : Type}
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar : ℕ)
    (x : CryptoGames.CKA.AdversaryComp DDHSt (BitVec 256) Pt Pt α)
    (h : CKAStateShifted DDHSt Pt Pt) (sc : CryptoGames.CKA.GameState DDHSt Pt)
    {z : (α × CKAStateShifted DDHSt Pt Pt) × CryptoGames.CKA.GameState DDHSt Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((liftCShifted x).run h)).run sc)) :
    ((z.1.1, ({} : CKAState Pt Pt)), z.2) ∈
      support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar) ((liftC x).run {})).run sc) := by
  simp only [liftCShifted, liftC, StateT.run_lift, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz ⊢
  obtain ⟨⟨a, sc'⟩, ha, hz⟩ := hz
  rcases Prod.mk.inj hz with ⟨h1, rfl⟩
  rcases Prod.mk.inj h1 with ⟨rfl, _⟩
  exact ⟨_, ha, rfl⟩

omit [DecidableEq Pt] in
private lemma liftCShifted_corrQuery_support
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar : ℕ) (P : Party)
    (h : CKAStateShifted DDHSt Pt Pt) (sc : CryptoGames.CKA.GameState DDHSt Pt)
    (hsc : CkaStateInv sc)
    {z : (Option DDHSt × CKAStateShifted DDHSt Pt Pt) × CryptoGames.CKA.GameState DDHSt Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((liftCShifted (CryptoGames.CKA.corrQuery P)).run h)).run sc)) :
    z.2 = sc ∧ ∀ γ, z.1.1 = some γ → DdhRoleOk P (sc.epoch P) γ :=
  liftC_corrQuery_support Dh Δ tStar P {} sc hsc (liftCShifted_mem_to_liftC Dh Δ tStar _ h sc hz)

omit [DecidableEq Pt] in
private lemma liftCShifted_receiveQuery_support
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar : ℕ) (P : Party)
    (h : CKAStateShifted DDHSt Pt Pt) (sc : CryptoGames.CKA.GameState DDHSt Pt)
    (hsc : CkaStateInv sc)
    {z : (Option Unit × CKAStateShifted DDHSt Pt Pt) × CryptoGames.CKA.GameState DDHSt Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((liftCShifted (CryptoGames.CKA.receiveQuery P)).run h)).run sc)) :
    CkaStateInv z.2 ∧
    (z.1.1 = none → z.2 = sc) ∧
    (z.1.1 = some () → z.2.epoch P = sc.epoch P + 1 ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q) :=
  liftC_receiveQuery_support Dh Δ tStar P {} sc hsc (liftCShifted_mem_to_liftC Dh Δ tStar _ h sc hz)

omit [DecidableEq Pt] in
private lemma liftCShifted_sendFamily_support
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar tH t : ℕ) (P : Party) (r : Option (BitVec 256))
    (h : CKAStateShifted DDHSt Pt Pt) (sc : CryptoGames.CKA.GameState DDHSt Pt)
    (hsc : CkaStateInv sc)
    {z : (Option (Pt × Pt) × CKAStateShifted DDHSt Pt Pt) × CryptoGames.CKA.GameState DDHSt Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((match r with
        | some c => liftCShifted (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
        | none =>
          if t = tH then liftCShifted (CryptoGames.CKA.challQuery P)
          else liftCShifted (CryptoGames.CKA.sendQuery P)).run h)).run sc)) :
    CkaStateInv z.2 ∧
    (∀ T' Ik, z.1.1 = some (T', Ik) →
      z.2.epoch P = sc.epoch P + 1 ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q) := by
  have hz' : ((z.1.1, ({} : CKAState Pt Pt)), z.2) ∈
      support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
        ((match r with
          | some c => liftC (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
          | none =>
            if t = tH then liftC (CryptoGames.CKA.challQuery P)
            else liftC (CryptoGames.CKA.sendQuery P)).run {})).run sc) := by
    rcases r with _ | c
    · by_cases ht : t = tH <;> simp only [ht, ↓reduceIte] at hz ⊢ <;>
        exact liftCShifted_mem_to_liftC Dh Δ tStar _ h sc hz
    · exact liftCShifted_mem_to_liftC Dh Δ tStar _ h sc hz
  exact liftC_sendFamily_support Dh Δ tStar tH t P r {} sc hsc hz'

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private def startSendContShifted {KR RSt K SS RS M E : Type}
    (prng : PRFPRNG KR RSt Pt K) (fs : FSAEADScheme K SS RS (Header Pt) M E)
    (l : ℕ) (P : Party) (t : ℕ) (σ : RSt) :
    Option (Pt × Pt) →
      HM (CryptoGames.CKA.spec DDHSt (BitVec 256) Pt Pt) (CKAStateShifted DDHSt Pt Pt)
        (Option (Option DDHSt × Pt × RSt × SS))
  | none => pure none
  | some (T', Ik) => do
    cacheCShifted t (T', Ik)
    let p := prng.up σ Ik
    if l + 2 ≤ t then
      match ← liftCShifted (CryptoGames.CKA.corrQuery P) with
      | none => pure none
      | some γ => pure (some (some γ, T', p.1, fs.initSender p.2))
    else if t + 1 ≤ l then
      match ← liftCShifted (CryptoGames.CKA.corrQuery P) with
      | none => pure none
      | some γ => do
        setγPreShifted P (some γ)
        pure (some (none, T', p.1, fs.initSender p.2))
    else pure (some (none, T', p.1, fs.initSender p.2))

omit [SampleableType Pt] in
private lemma startSend_hooksCKAShifted_none_eq {KR RSt K SS RS M E : Type}
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (l tStarH : ℕ)
    (ctx : Ctx (Option DDHSt) Pt RSt SS RS M E) (P : Party) (t : ℕ) (σ : RSt)
    (r : Option (BitVec 256)) :
    (hooksCKAShifted (dhScheme Dh) prng fs l tStarH).startSend
        ctx P t (none : Option DDHSt) σ r =
      ((match r with
        | some c => liftCShifted (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
        | none =>
          if t = l + 1 then liftCShifted (CryptoGames.CKA.challQuery P)
          else liftCShifted (CryptoGames.CKA.sendQuery P)) >>=
        startSendContShifted prng fs l P t σ) := by
  apply StateT.ext; intro h₀
  rcases r with _ | c <;> dsimp only [hooksCKAShifted]
  · by_cases ht : t = l + 1 <;>
      (simp only [ht, ↓reduceIte, StateT.run_bind]
       congr 1; funext ⟨ans, s'⟩; rcases ans with _ | ⟨T', Ik⟩
       · rfl
       · dsimp only [startSendContShifted]
         simp only [cacheCShifted, StateT.run_bind, StateT.run_modify, pure_bind]
         split_ifs
         · simp only [StateT.run_bind]; congr 1; funext ⟨cA, s''⟩
           rcases cA with _ | γ <;> simp only [StateT.run_pure]
         · simp only [StateT.run_bind]; congr 1; funext ⟨cA, s''⟩
           rcases cA with _ | γ
           · simp only [StateT.run_pure]
           · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, StateT.run_pure,
               pure_bind]
         · simp only [StateT.run_pure])
  · simp only [StateT.run_bind]
    congr 1; funext ⟨ans, s'⟩; rcases ans with _ | ⟨T', Ik⟩
    · rfl
    · dsimp only [startSendContShifted]
      simp only [cacheCShifted, StateT.run_bind, StateT.run_modify, pure_bind]
      split_ifs
      · simp only [StateT.run_bind]; congr 1; funext ⟨cA, s''⟩
        rcases cA with _ | γ <;> simp only [StateT.run_pure]
      · simp only [StateT.run_bind]; congr 1; funext ⟨cA, s''⟩
        rcases cA with _ | γ
        · simp only [StateT.run_pure]
        · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            pure_bind]
      · simp only [StateT.run_pure]

private lemma vSend_ckaSync_shifted {KR RSt K SS RS M E : Type} [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δgame tStarGame l tStarH : ℕ)
    (ctx : Ctx (Option DDHSt) Pt RSt SS RS M E) (P : Party)
    (s : VP (Option DDHSt) Pt RSt SS RS) (m : M)
    (pair : Option (M × M)) (r : Option (BitVec 256))
    (h : CKAStateShifted DDHSt Pt Pt) (sc : CryptoGames.CKA.GameState DDHSt Pt)
    (hsc : CkaStateInv sc) (hs : OptPartySync sc P s) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH) ctx P s m pair r).run h)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) ctx P s m pair r).run h)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) ctx P s m pair r).run h)).run sc),
      CkaStateInv z.2 ∧
      (∀ st' ct, z.1.1 = some (st', ct) →
        OptPartySync z.2 P st' ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q) := by
  refine vSend_ckaSync_of_step1 (hk₁ := hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH)
    (hk₂ := hooksCKAShifted (dhScheme Dh) prng fs l tStarH) rfl
    (fun _ _ _ ss hdr m' _ => ⟨(fs.send ss hdr m').1, (fs.send ss hdr m').2, rfl⟩) ?_
  unfold vSendStep1
  by_cases hSend : s.id.sendsIn (s.tcur + 1) = true
  · have hPSend : P.sendsIn (s.tcur + 1) = true := hs.1 ▸ hSend
    simp only [hSend, ↓reduceIte]
    rcases hγ : s.γ with _ | γ
    · have hPull := startSend_hooksCKAShifted_none_eq Dh prng fs l tStarH ctx P (s.tcur + 1) s.root r
      have hEqStart :
          (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH).startSend ctx P (s.tcur + 1) none s.root r =
          (hooksCKAShifted (dhScheme Dh) prng fs l tStarH).startSend ctx P (s.tcur + 1) none s.root r := rfl
      rw [hEqStart]; refine ⟨rfl, fun w hw => ?_⟩
      rw [hPull, bind_assoc, StateT.run_bind, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hw
      obtain ⟨⟨⟨ans, h₁⟩, sc₁⟩, hans, hw⟩ := hw
      have ⟨hsc₁, hep₁⟩ :=
        liftCShifted_sendFamily_support Dh Δgame tStarGame (l + 1) (s.tcur + 1) P r h sc hsc hans
      have hstcur : s.tcur = sc.epoch P := by have h2 := hs.2; rw [hγ] at h2; exact h2
      rcases ans with _ | ⟨T', Ik⟩
      · dsimp only [startSendContShifted] at hw
        simp only [pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw; exact ⟨hsc₁, fun _ hEq => nomatch hEq⟩
      · have ⟨hepP, hepQ⟩ := hep₁ T' Ik rfl
        dsimp only at hsc₁ hepP hepQ; dsimp only [startSendContShifted] at hw
        simp only [cacheCShifted, bind_assoc, StateT.run_bind, StateT.run_modify, pure_bind] at hw
        by_cases hfin : l + 2 ≤ s.tcur + 1
        · simp only [hfin, ↓reduceIte] at hw
          rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind,
            mem_support_bind_iff] at hw
          obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hw⟩ := hw
          have ⟨hsc₂_eq, hRole₂⟩ :=
            liftCShifted_corrQuery_support Dh Δgame tStarGame P _ sc₁ hsc₁ hcorr
          dsimp only at hsc₂_eq hRole₂; subst hsc₂_eq
          rcases corrAns with _ | γ' <;>
            (simp only [pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
               Set.mem_singleton_iff] at hw; subst hw)
          · exact ⟨hsc₁, fun _ hEq => nomatch hEq⟩
          · exact ⟨hsc₁, fun s₁ hs₁ => by
              dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, by rw [hstcur, ← hepP]; exact hRole₂ γ' rfl⟩, hepQ⟩⟩
        · simp only [hfin, ↓reduceIte] at hw
          by_cases hpre : (s.tcur + 1) + 1 ≤ l
          · simp only [hpre, ↓reduceIte] at hw
            rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind,
              mem_support_bind_iff] at hw
            obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hw⟩ := hw
            have ⟨hsc₂_eq, _⟩ :=
              liftCShifted_corrQuery_support Dh Δgame tStarGame P _ sc₁ hsc₁ hcorr
            dsimp only at hsc₂_eq; subst hsc₂_eq
            rcases corrAns with _ | γ'
            · simp only [pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hw
              subst hw; exact ⟨hsc₁, fun _ hEq => nomatch hEq⟩
            · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, pure_bind,
                StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
              subst hw; exact ⟨hsc₁, fun s₁ hs₁ => by
                dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, by dsimp; omega⟩, hepQ⟩⟩
          · simp only [hpre, ↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hw
            subst hw; exact ⟨hsc₁, fun s₁ hs₁ => by
              dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, by dsimp; omega⟩, hepQ⟩⟩
    · dsimp only [hooksCKAShifted]
      have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
      have hCoinsEq := fun coins => dhSchemeFb_send_of_roleOk Dh hRole hPSend coins
      rcases r with _ | c
      · simp only [StateT.run_bind, StateT.run_lift, cacheCShifted, StateT.run_modify,
          StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
        refine ⟨bind_congr fun p => by rw [(hCoinsEq p.1).1], fun w hw => ?_⟩
        rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hw
        simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hw
        obtain ⟨coins, _, hw⟩ := hw; subst hw
        exact ⟨hsc, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, (hCoinsEq coins).2⟩, fun _ _ => rfl⟩⟩
      · simp only [pure_bind, (hCoinsEq c).1, cacheCShifted, StateT.run_bind, StateT.run_modify,
          StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hw => by
          subst hw; exact ⟨hsc, fun s₁ hs₁ => by
            dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, (hCoinsEq c).2⟩, fun _ _ => rfl⟩⟩⟩
  · simp only [hSend, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hw => by
      subst hw; exact ⟨hsc, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨hs, fun _ _ => rfl⟩⟩⟩

omit [SampleableType Pt] in
private lemma vRecv_hooksCKAShifted_pure_eq {KR RSt K SS RS M E : Type}
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (l tStarH : ℕ)
    (ctx : Ctx (Option DDHSt) Pt RSt SS RS M E) (P : Party)
    (s : VP (Option DDHSt) Pt RSt SS RS) (c : Header Pt × E)
    (rec_ : Option (Record M (Header Pt × E))) (h : CKAStateShifted DDHSt Pt Pt)
    (sc : CryptoGames.CKA.GameState DDHSt Pt) (hs : OptPartySync sc P s) :
    (vRecv (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH) ctx P s c rec_).run h =
      (vRecv (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) ctx P s c rec_).run h ∧
    ∃ out,
      (vRecv (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) ctx P s c rec_).run h = pure out ∧
      ∀ st' t' i' m', out.1 = some (some (st', t', i', m')) →
        st'.id = P ∧
        (((s.tcur < st'.tcur && s.γ.isNone) = false ∧ OptPartySync sc P st') ∨
         ((s.tcur < st'.tcur && s.γ.isNone) = true ∧ st'.γ = none ∧ st'.tcur = sc.epoch P + 1)) := by
  rw [CryptoGames.SM.Engine.vRecv_eq_bind, CryptoGames.SM.Engine.vRecv_eq_bind]
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure]
    exact ⟨trivial, _, rfl, fun _ _ _ _ hEq => by cases hEq⟩
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    have hNotSend : s.id.sendsIn c.1.1 = false :=
      (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr href)).1
    have hStep1 :
        ∃ out1,
          (vRecvStep1 (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH) ctx P s c).run h = pure out1 ∧
          (vRecvStep1 (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) ctx P s c).run h = pure out1 ∧
          ∀ s₁, out1.1 = some (some s₁) →
            s₁.id = P ∧
            (((s.tcur < s₁.tcur && s.γ.isNone) = false ∧ OptPartySync sc P s₁) ∨
             ((s.tcur < s₁.tcur && s.γ.isNone) = true ∧ s₁.γ = none ∧ s₁.tcur = sc.epoch P + 1)) := by
      unfold vRecvStep1
      by_cases ht : c.1.1 = s.tcur + 1
      · simp only [ht, ↓reduceIte]
        rcases hTn : c.1.2 with _ | Tn
        · exact ⟨_, StateT.run_pure _ _, StateT.run_pure _ _, fun _ hEq => by cases hEq⟩
        · have hPRecv : P.sendsIn (s.tcur + 1) = false := by rw [← hs.1, ← ht]; exact hNotSend
          dsimp only [hooksCKAShifted]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
          have hMapEq : (s.γ.map fun γ => ((dhSchemeFb Dh).receive γ Tn).1) =
              (s.γ.map fun γ => ((dhScheme Dh).receive γ Tn).1) := by
            rcases hγ : s.γ with _ | γ
            · rfl
            · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
              exact congrArg (fun p => some p.1) (dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn).1
          rcases hcache : h.base.cache (s.tcur + 1) with _ | ⟨Tc, Ik⟩
          · dsimp only
            by_cases hauth : s.tcur + 1 = tStarH
            · simp only [hauth, ↓reduceIte]
              rcases hγ : s.γ with _ | γ
              · simp only [StateT.run_pure, pure_bind]; exact ⟨_, rfl, rfl, fun _ hEq => nomatch hEq⟩
              · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
                have ⟨hEq, hRole'⟩ := dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn
                simp only [hEq, StateT.run_pure, pure_bind]
                exact ⟨_, rfl, rfl, fun s₁ hs₁ => by
                  dsimp at hs₁; cases hs₁; exact ⟨hs.1, Or.inl ⟨by simp, ⟨hs.1, hauth ▸ hRole'⟩⟩⟩⟩
            · simp only [hauth, ↓reduceIte, StateT.run_pure, pure_bind]
              exact ⟨_, rfl, rfl, fun _ hEq => nomatch hEq⟩
          · dsimp only
            by_cases hTc : Tc = Tn
            · simp only [hTc, ↓reduceIte, hMapEq, StateT.run_pure, pure_bind]
              refine ⟨_, rfl, rfl, fun s₁ hs₁ => ?_⟩; dsimp at hs₁; cases hs₁
              rcases hγ : s.γ with _ | γ
              · refine ⟨hs.1, Or.inr ⟨by simp, rfl, ?_⟩⟩
                have h2 := hs.2; rw [hγ] at h2; dsimp; omega
              · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
                exact ⟨hs.1, Or.inl ⟨by simp, ⟨hs.1, (dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn).2⟩⟩⟩
            · simp only [hTc, ↓reduceIte]
              by_cases hauth : s.tcur + 1 = tStarH
              · simp only [hauth, ↓reduceIte]
                rcases hγ : s.γ with _ | γ
                · simp only [StateT.run_pure, pure_bind]; exact ⟨_, rfl, rfl, fun _ hEq => nomatch hEq⟩
                · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
                  have ⟨hEq, hRole'⟩ := dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn
                  simp only [hEq, StateT.run_pure, pure_bind]
                  exact ⟨_, rfl, rfl, fun s₁ hs₁ => by
                    dsimp at hs₁; cases hs₁; exact ⟨hs.1, Or.inl ⟨by simp, ⟨hs.1, hauth ▸ hRole'⟩⟩⟩⟩
              · simp only [hauth, ↓reduceIte, StateT.run_pure, pure_bind]
                exact ⟨_, rfl, rfl, fun _ hEq => nomatch hEq⟩
      · simp only [ht, ↓reduceIte, StateT.run_pure]
        exact ⟨_, rfl, rfl, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨hs.1, Or.inl ⟨by simp, hs⟩⟩⟩
    obtain ⟨⟨s₁?, h₁⟩, hPureFb, hPureDh, hPost1⟩ := hStep1
    rw [hPureFb, hPureDh, pure_bind, pure_bind]
    rcases s₁? with _ | (_ | s₁)
    · exact ⟨rfl, _, StateT.run_pure _ _, fun _ _ _ _ hEq => nomatch hEq⟩
    · exact ⟨rfl, _, StateT.run_pure _ _, fun _ _ _ _ hEq => nomatch hEq⟩
    · dsimp only
      rcases hvR : s₁.vR c.1.1 with _ | v
      · rw [StateT.run_pure]; exact ⟨rfl, _, rfl, fun _ _ _ _ hEq => nomatch hEq⟩
      · dsimp only [hooksCKAShifted]; rw [pure_bind]
        rcases hrc : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
        · exact ⟨rfl, _, StateT.run_pure _ _, fun _ _ _ _ hEq => nomatch hEq⟩
        · exact ⟨rfl, _, StateT.run_pure _ _, fun st' _ _ _ hEq => by
            dsimp at hEq; cases hEq; exact hPost1 s₁ rfl⟩

private lemma commitE_ckaSync_shifted {KR RSt K SS RS M E : Type}
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δgame tStarGame l tStarH : ℕ)
    (s : Ctx (Option DDHSt) Pt RSt SS RS M E) (P : Party)
    (old new : VP (Option DDHSt) Pt RSt SS RS) (pos : Pos)
    (es : EState (VP (Option DDHSt) Pt RSt SS RS) M (Header Pt × E) (CKAStateShifted DDHSt Pt Pt))
    (sc : CryptoGames.CKA.GameState DDHSt Pt) (hsc : CkaStateInv sc)
    (hS : ∀ Q, OptPartySync sc Q (s.st Q))
    (_hEs : es.abort = false → ∀ Q, OptPartySync sc Q (es.g.st Q))
    (hNew : new.id = P ∧
      (((old.tcur < new.tcur && old.γ.isNone) = false ∧ OptPartySync sc P new) ∨
       ((old.tcur < new.tcur && old.γ.isNone) = true ∧ new.γ = none ∧ new.tcur = sc.epoch P + 1))) :
    (commitE (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH) s P old new pos).run es =
    (commitE (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) s P old new pos).run es ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((commitE (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) s P old new pos).run es)).run sc),
      CkaStateInv z.2 ∧
      (z.1.1 = none → OptCKASync z.1.2 z.2) ∧
      (∀ s₁, z.1.1 = some s₁ → z.1.2.abort = es.abort ∧ ∀ Q, OptPartySync z.2 Q (s₁.st Q)) := by
  have hAcc : ∀ (sc₁ : CryptoGames.CKA.GameState DDHSt Pt) (new' : VP (Option DDHSt) Pt RSt SS RS),
      OptPartySync sc₁ P new' → (∀ Q, Q ≠ P → sc₁.epoch Q = sc.epoch Q) →
      ∀ Q, OptPartySync sc₁ Q (Function.update (s.accept P new pos).st P new' Q) := by
    intro sc₁ new' hP hQ Q
    by_cases hQP : Q = P
    · subst hQP; simp only [Function.update_self]; exact hP
    · simp only [Function.update_of_ne hQP, accept_st_eq]
      exact optPartySync_of_epoch_eq (hS Q) (hQ Q hQP)
  refine ⟨rfl, fun z hz => ?_⟩
  unfold commitE abortE at hz; dsimp only [hooksCKAShifted] at hz; rw [run_liftH_bind] at hz
  rcases hNew.2 with ⟨hCond, hSyncNew⟩ | ⟨hCond, hγNone, htcurNew⟩
  · rw [hCond] at hz
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨hsc, (fun hEq => by cases hEq), fun s₁ hs₁ => by
      cases hs₁; exact ⟨rfl, hAcc sc new hSyncNew (fun _ _ => rfl)⟩⟩
  · rw [hCond] at hz; simp only [↓reduceIte] at hz
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨⟨rcvAns, h₁⟩, sc₁⟩, hrcv, hz⟩ := hz
    have ⟨hsc₁, _, hRcvOk⟩ :=
      liftCShifted_receiveQuery_support Dh Δgame tStarGame P es.h sc hsc hrcv
    rcases rcvAns with _ | ⟨⟩
    · simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_modify,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨hsc₁, fun _ => ⟨hsc₁, fun hab => by cases hab⟩, fun _ hEq => by cases hEq⟩
    · have ⟨hepP, hepQ⟩ := hRcvOk rfl; dsimp only at hsc₁ hepP hepQ
      by_cases hfin : l + 2 ≤ new.tcur
      · simp only [hfin, ↓reduceIte] at hz
        rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind,
          mem_support_bind_iff] at hz
        obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hz⟩ := hz
        have ⟨hsc₂_eq, hRole₂⟩ :=
          liftCShifted_corrQuery_support Dh Δgame tStarGame P h₁ sc₁ hsc₁ hcorr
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
      · simp only [hfin, ↓reduceIte] at hz
        by_cases hpre : new.tcur + 1 ≤ l
        · simp only [hpre, ↓reduceIte] at hz
          rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind,
            mem_support_bind_iff] at hz
          obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hz⟩ := hz
          have ⟨hsc₂_eq, _⟩ :=
            liftCShifted_corrQuery_support Dh Δgame tStarGame P h₁ sc₁ hsc₁ hcorr
          dsimp only at hsc₂_eq; subst sc₂
          rcases corrAns with _ | γ'
          · simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_modify,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
            exact ⟨hsc₁, fun _ => ⟨hsc₁, fun hab => by cases hab⟩, fun _ hEq => by cases hEq⟩
          · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, StateT.run_pure,
              pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz
            exact ⟨hsc₁, (fun hEq => by cases hEq), fun s₁ hs₁ => by
              cases hs₁
              exact ⟨rfl, hAcc sc₁ new ⟨hNew.1, by rw [hγNone, htcurNew, hepP]⟩ hepQ⟩⟩
        · simp only [hpre, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hz; subst hz
          exact ⟨hsc₁, (fun hEq => by cases hEq), fun s₁ hs₁ => by
            cases hs₁
            exact ⟨rfl, hAcc sc₁ new ⟨hNew.1, by rw [hγNone, htcurNew, hepP]⟩ hepQ⟩⟩

private lemma hooksCKAShifted_ckaSyncPkg {KR RSt K SS RS M E : Type}
    [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δgame tStarGame l tStarH : ℕ) :
    CkaSyncPkg Dh Δgame tStarGame
      (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH)
      (hooksCKAShifted (dhScheme Dh) prng fs l tStarH) where
  vSend_sync := vSend_ckaSync_shifted Dh prng fs Δgame tStarGame l tStarH
  vRecv_pure := vRecv_hooksCKAShifted_pure_eq Dh prng fs l tStarH
  commit_sync := commitE_ckaSync_shifted Dh prng fs Δgame tStarGame l tStarH
  reveal_sync := ⟨rfl, fun ctx P vp h sc hsc z hz => by
    dsimp only [hooksCKAShifted] at hz
    rcases hγ : vp.γ with _ | γ
    · by_cases hpre : vp.tcur + 1 ≤ l
      · simp only [hγ, hpre, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hz
        rcases hγPre : h.γPre P with _ | γ' <;>
          (simp only [hγPre, StateT.run_pure, simulateQ_pure, support_pure,
             Set.mem_singleton_iff] at hz
           exact (Prod.mk.inj hz).2)
      · simp only [hγ, hpre, ↓reduceIte, StateT.run_bind, simulateQ_bind,
          mem_support_bind_iff] at hz
        obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hz⟩ := hz
        have ⟨heq, _⟩ := liftCShifted_corrQuery_support Dh Δgame tStarGame P h sc hsc hcorr
        dsimp only at heq; subst heq
        rcases corrAns with _ | γ' <;>
          (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
           exact (Prod.mk.inj hz).2)
    · simp only [hγ, pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hz
      exact (Prod.mk.inj hz).2⟩

private lemma simulateQ_implEDFShiftedPaper_ckaSync_eq {KR RSt K SS RS M E α : Type}
    [SampleableType K] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (b1 : Bool) (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E)
    (Δgame tStarGame Δcka l tStarH qep maxSkip tStar : ℕ)
    (cfg : Config M) (π : Policy)
    (oa : AdversaryCompDF (PartyState DDHSt Pt RSt SS RS) M (BitVec 256) (Header Pt × E) α)
    (es : EState (VP (Option DDHSt) Pt RSt SS RS) M (Header Pt × E) (CKAStateShifted DDHSt Pt Pt))
    (sc : CryptoGames.CKA.GameState DDHSt Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ (implEDFShiftedPaperGen b1 l
        (hooksCKAShifted (dhSchemeFb Dh) prng fs l tStarH)
        (2 + Δcka) qep maxSkip tStar cfg π) oa).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ (implEDFShiftedPaperGen b1 l
        (hooksCKAShifted (dhScheme Dh) prng fs l tStarH)
        (2 + Δcka) qep maxSkip tStar cfg π) oa).run es)).run sc := by
  let pkg := hooksCKAShifted_ckaSyncPkg Dh prng fs Δgame tStarGame l tStarH
  refine simulateQ_ckaSync_of_step _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun es' sc' t_sm hS => ?_) oa es sc hSync
  rcases t_sm with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact transmitE_ckaSync_eq pkg (2 + Δcka) qep π P m r es' sc' hS
  · exact challE_ckaSync_eq pkg (2 + Δcka) qep cfg π P m₀ m₁ r es' sc' hS
  · exact deliverE_ckaSync_eq pkg maxSkip cfg P c es' sc' hS
  · cases b1
    · exact injectE_ckaSync_eq pkg (2 + Δcka) qep cfg P c es' sc' hS
    · exact injectEB1_ckaSync_eq pkg qep tStar cfg P c es' sc' hS
  · exact corrEShiftedPaper_ckaSync_eq pkg l π P es' sc' hS
  · cases b1
    · exact deliverForgeEGen_ckaSync_eq pkg qep cfg (fun s pos => s.trivial (2 + Δcka) pos)
        P c c' es' sc' hS
    · exact deliverForgeEGen_ckaSync_eq pkg qep cfg (fun s pos => trivB1 tStar s pos)
        P c c' es' sc' hS

theorem ckaBranch_authSimDFShiftedPaperGen_atomic_eq
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 B_q Δgame tStarGame Δcka qep l tStarH tStar : ℕ) (b : Bool)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (qAdv : ℕ) (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : SendMsgsOkDF (fun m : MsgPt ℓ => atomicShortPubB m.1) A) :
    CryptoGames.CKA.branch (dhSchemeFb Dh) Δgame tStarGame b
      (redCKAAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l tStarH tStar A) =
    CryptoGames.CKA.branch (dhScheme Dh) Δgame tStarGame b
      (redCKAAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
        lam Δcka qep l tStarH tStar A) := by
  let fsL := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  let mo' : Mode := ⟨true, some (l - 1), tStar⟩
  have hFsSwap :
      redCKAAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam Δcka qep l tStarH tStar A =
      redCKAAuthDFShiftedPaperGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        fsL lam Δcka qep l tStarH tStar A := by
    have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery
        (G := CryptoGames.SM.specDF (PartyState DDHSt Pt (BitVec 256) SS256 RS256)
          (MsgPt ℓ) (BitVec 256) (Header Pt × Ct32))) qAdv := by
      refine hA.of_imp fun x hx => ?_; rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
    unfold redCKAAuthDFShiftedPaperGen authSimDFShiftedPaperGen engRunDFShiftedPaperGen
    refine congrArg (· >>= _) ?_
    have hInitEq :
        initCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam l =
        initCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) fsL lam l := by
      unfold initCKAShifted fsAtomicB fsL lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
    change (initCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam l).run {} >>= _ =
      (initCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) fsL lam l).run {} >>= _
    rw [hInitEq]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vs, h₁⟩ hmem => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · rfl
    · let es₀ : EState (VP (Option DDHSt) Pt (BitVec 256) SS256 RS256) (MsgPt ℓ)
          (Header Pt × Ct32) (CKAStateShifted DDHSt Pt Pt) :=
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₁ }
      have hInv₀ : SMEngineInv (B_q + 1) B_q qAdv es₀.g :=
        (SMEngineInv.init _ false le_rfl (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))).mono hqB
      have hMk : ∃ σ k, (vA, vB) = mkParties (T := Pt) none none σ
          (fsL.initSender k) (fsL.initReceiver k) := by
        unfold initCKAShifted at hmem
        simp only [liftCShifted, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
          mem_support_bind_iff] at hmem
        obtain ⟨kr, _, hmem⟩ := hmem
        let p := (rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam
        by_cases hl : 1 ≤ l
        · simp only [hl, ↓reduceIte, setγPreShifted, StateT.run_bind, StateT.run_lift,
            StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
          obtain ⟨_, _, _, _, hEq, _⟩ := hmem; exact ⟨p.1, p.2, hEq⟩
        · simp only [hl, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq, Option.some.injEq] at hmem
          exact ⟨p.1, p.2, hmem.1⟩
      have hVR₀ : SMVRInv (RSReachB maxForwardJumps) B_q qAdv es₀.g := by
        intro P t₀ v hv; obtain ⟨σ, k, hEq⟩ := hMk; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        cases P <;> simp only [es₀] at hv
        · split_ifs at hv
          · cases hv
            exact (RSReachB.init
              ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
              (lChainPRG C.F) maxForwardJumps k).mono (Nat.zero_le _)
        · cases hv
      dsimp only
      exact congrArg (· >>= fun res => pure (some res))
        (simulateQ_implEDFShiftedPaper_localFs_eq (mo' := mo')
          (hooksCKAShifted_localFsAgree (dhSchemeFb Dh) (rootPRNG C.F encPt) C ℓ encT idOf B0
            l tStarH)
          (hooksCKAShifted_vrInv_lFS (dhSchemeFb Dh) (rootPRNG C.F encPt) C ℓ encT idOf l tStarH)
          hB0 hA' hSendOk es₀ hInv₀ hVR₀)
  rw [hFsSwap, ckaBranch_dhSchemeFb_eq]
  unfold CryptoGames.CKA.branch redCKAAuthDFShiftedPaperGen authSimDFShiftedPaperGen
    engRunDFShiftedPaperGen
  refine bind_congr fun k => ?_; rw [StateT.run'_eq, StateT.run'_eq]
  refine congrArg (Prod.fst <$> ·) ?_
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  let sc₀ := CryptoGames.CKA.initState (dhScheme Dh) k b
  have hsc₀ : CkaStateInv sc₀ := ckaStateInv_init Dh k b
  have hep₀ : ∀ P, sc₀.epoch P = 0 := fun _ => rfl
  have hInit :
      initCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) fsL lam l =
      initCKAShifted (dhScheme Dh) (rootPRNG C.F encPt) fsL lam l := rfl
  change ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((initCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) fsL lam l).run {})).run sc₀ >>= _) =
    ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((initCKAShifted (dhScheme Dh) (rootPRNG C.F encPt) fsL lam l).run {})).run sc₀ >>= _)
  rw [hInit]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vs, h₁⟩, sc₁⟩ hmem => ?_
  have hSyncInit : sc₁ = sc₀ ∧ ∀ vA vB, vs = some (vA, vB) →
      OptCKASync (M := MsgPt ℓ) (E := Fig8C Pt)
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₁ } sc₀ := by
    unfold initCKAShifted at hmem
    have hPureLift : ∀ h₀ : CKAStateShifted DDHSt Pt Pt,
        (liftCShifted (pure () : CryptoGames.CKA.AdversaryComp DDHSt (BitVec 256) Pt Pt Unit)).run h₀ =
          pure ((), h₀) := fun h₀ => by simp [liftCShifted]
    simp only [StateT.run_bind, hPureLift, simulateQ_bind, pure_bind] at hmem
    rw [sampleT, StateT.run_lift] at hmem
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      simulateQ_ckaFullImpl_liftProb, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
    obtain ⟨kr, _, hmem⟩ := hmem
    by_cases hl : 1 ≤ l
    · simp only [hl, ↓reduceIte, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨⟨γA?, hA₁⟩, scA⟩, hcorrA, ⟨⟨⟨γB?, hB₁⟩, scB⟩, hcorrB, hmem⟩⟩ := hmem
      have ⟨hscA, _⟩ := liftCShifted_corrQuery_support Dh Δgame tStarGame .A _ sc₀ hsc₀ hcorrA
      dsimp only at hscA; subst hscA
      have ⟨hscB, _⟩ := liftCShifted_corrQuery_support Dh Δgame tStarGame .B _ sc₀ hsc₀ hcorrB
      dsimp only at hscB; subst hscB
      simp only [setγPreShifted, StateT.run_modify, StateT.run_pure, simulateQ_pure,
        support_pure, Set.mem_singleton_iff, exists_eq_left] at hmem
      rcases Prod.mk.inj hmem with ⟨hEq1, hscEq⟩
      rcases Prod.mk.inj hEq1 with ⟨hvs, _⟩
      refine ⟨hscEq, fun vA vB hEq => ?_⟩; rw [hvs, Option.some.injEq] at hEq; cases hEq
      exact ⟨hsc₀, fun _ P => by cases P <;> exact ⟨rfl, (hep₀ _).symm⟩⟩
    · simp only [hl, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨hEq1, hscEq⟩
      rcases Prod.mk.inj hEq1 with ⟨hvs, _⟩
      refine ⟨hscEq, fun vA vB hEq => ?_⟩; rw [hvs, Option.some.injEq] at hEq; cases hEq
      exact ⟨hsc₀, fun _ P => by cases P <;> exact ⟨rfl, (hep₀ _).symm⟩⟩
  obtain ⟨hscEq, hSyncInit⟩ := hSyncInit; rw [hscEq]
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · dsimp only
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
    exact congrArg (· >>= _) (simulateQ_implEDFShiftedPaper_ckaSync_eq (decide (Δcka = 0)) Dh
      (rootPRNG C.F encPt) fsL Δgame tStarGame Δcka l tStarH qep fsL.maxSkip tStar
      (Config.auth tStar) ⟨true, some (l - 1), tStar⟩ A _ sc₀ (hSyncInit vA vB rfl))

/-! ## Advantage bridges -/

theorem compileCkaDFAtomic_shiftedPaperGen_advantage
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δgame tStarGame Δcka qep q l tStarH tStar : ℕ)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q)
    (hshA : SendMsgsOkDF (fun m : MsgPt ℓ => atomicShortPubB m.1) A) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame
      ((compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
            maxForwardJumps l tStarH tStar)).eval (fun _ => A) ()) =
    CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame
      (redCKAAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
        lam Δcka qep l tStarH tStar A) := by
  intro B0
  rw [ckaAdvantage_congr (dhScheme Dh) Δgame tStarGame
      (compileCkaDFAtomic_shiftedPaperGen_coinSimEquiv Dh encPt C ℓ hℓ encT idOf lam
        Δcka qep q l tStarH tStar A hqA),
    ← ckaAdvantage_dhSchemeFb_eq,
    CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist,
    ckaBranch_authSimDFShiftedPaperGen_atomic_eq Dh encPt C ℓ encT idOf lam B0 q Δgame tStarGame
      Δcka qep l tStarH tStar true (Nat.le_refl _) A q hqA (Nat.le_refl q) hshA,
    ckaBranch_authSimDFShiftedPaperGen_atomic_eq Dh encPt C ℓ encT idOf lam B0 q Δgame tStarGame
      Δcka qep l tStarH tStar false (Nat.le_refl _) A q hqA (Nat.le_refl q) hshA]

theorem compilePrngDFAtomic_shiftedPaperGen_advantage
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka qep q l t : ℕ) (useSafeCh : Bool)
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : MakesAtMostQueriesDF A q)
    (hshA : SendMsgsOkDF (fun m : MsgPt ℓ => atomicShortPubB m.1) A) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CryptoGames.PRFPRNG.advantage (rootPRNG C.F encPt)
      ((compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
          (CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep
            maxForwardJumps l t useSafeCh)).eval (fun _ => A) ()) =
    CryptoGames.PRFPRNG.advantage (rootPRNG C.F encPt)
      (redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t useSafeCh A) := by
  intro B0
  rw [prngAdvantage_congr (rootPRNG C.F encPt)
      (compilePrngDFAtomic_shiftedPaperGen_coinSimEquiv Dh encPt C ℓ hℓ encT idOf lam
        Δcka qep q l t useSafeCh A),
    redPRNGAuthDFShiftedPaperGenProg_advantage_atomic Dh encPt C ℓ encT idOf lam
      Δcka qep q l t useSafeCh A hqA,
    redPRNGAuthDFShiftedPaperGen_atomic_eq Dh encPt C ℓ encT idOf lam B0 q Δcka qep l t
      useSafeCh (Nat.le_refl _) A q hqA (Nat.le_refl q) hshA]

end ShiftedPaperAtomicBridges

end Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted
