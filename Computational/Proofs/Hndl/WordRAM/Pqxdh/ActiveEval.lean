/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import VCVio.EvalDist.Monad.Basic

/-!
# Semantic Evaluation of Active Native `pqAtomicOps` HNDL Reductions (`ActiveEval`)

Untrusted, proof-side only (`std3` axioms only). Bridges the native `pqAtomicOps` DSL reductions
`hndlKemCcaActiveRed` and `hndlHkdfPrfActiveRed` (`ActiveProgs.lean`) to clean, DSL-free
creation-order `ProbComp` hybrid challenger games (`activeKemChalRun` and `activePrfChalRun`)
over `ActiveCoreState S`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr FinT Iface PB PTag
  PU32 Ty Var bundleOfV bundleT bundleV drKeyOfV drKeyT drKeyV handlerImpl
  hdrOfV hdrT hdrV keyIndQenc keyIndQT keyIndRdec keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec
  sampleIndex sidOfV sidT sidV)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey HandshakeHdr
  KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput PrimBaseSpec Primitives
  QueryBudget SessionId Setup buildSecrets encodeEC encodeKEM
  isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndSendQuery keyIndSpec
  kyberCtLen kyberPkLen primBaseImpl primImpl sampleBytes32 sampleCoins32 sampleDRKey96
  sampleKemKeyGen sampleRandom64)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Hndl (HkdfPrfAdv HkdfPrfQuery KemIndCcaAdv
  hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hkdfPrfExp hkdfPrfSpec kemCcaSpec kemIndCcaExp)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformBool_beq)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_bind_swap evalDistEq_bind_const)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (sampleFin length_of_mem_support_sampleBytes32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (bv256ToVec32 bv256ToVec32_toList hkdfPrfOracle
  kemCcaOracle pqHkdfPrfIface word256ToBytes_bytesToKey32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt acceptCoreC activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSess activeMSpk bindV buIkB buOpkB? buPqspkB
  buPqspkId buPqspkSig buSpkB buSpkId buSpkSig caseOptV corruptIKArm deriveRealHkdfC
  eAllTestedClean eAllTestedCleanMode eBoolEq eBuildSecrets3 eBuildSecrets4 eCheckBundleProv
  eEmptyPb eEncodeEC1569 eEncodeKEM1569 eFinVal eFindHonestPrin eFindPrfCache eFirstSlot
  eFirstSlotBelow eIsAdvReg eIsHonestUncorrupted eIsSpkRevealed eKoskBundleOk eKoskSenderOk
  eNat2Eq eNat3Eq eOptPb32Eq eOptU32Eq eOr ePartnerKeysEq ePbEq ePbLen eResolveSigPk eSidEq
  eU32Eq eU32OfNat eZero32 evalSlotKdfPrfC genChalSlotsC genNormalSlotsC genOPKArm genSpkArm
  guardOnline hdEkAPk hdIkAPk hdKemCt hdOpkId? hdPqspkId hdSpkId hkdfPrfDecPlug
  hkdfPrfInitPlug hndlFinishC hndlHkdfPrfActiveRed hndlKemCcaActiveRed hndlStateT hv
  incOnCtrl incOnState initPrinArm initSessT initiateCoreC isDkRand isDkReal isEkSk isFresh
  isOpkHon isPKeys isPqHon isRev isSid isSpkHon isTested kemCcaDecPlug kemCcaInitPlug
  kemChalInT kemSlotT ksCt ksRandSs ksSIdx ksSs0 letV mkState oeCons oeOpkPk oeOpkPkP8
  oeOpkSk opkEntryT partnerKeysT peCorr peIk peIkP8 peSec pkEkA pkIkAP8 pkKemCt pkOpkP8?
  pkPeerIkP8 pkPqspk pkSpkP8 pqOp prfCacheEntryT prinEntryT qPrim rAcceptFresh rBundle rCorr
  rDhSecrets rDrKey rHdr rInitPrin rInitUnfresh rNone rPk rSpkSk registerKeyArm respSessT
  revealDhSecretsArm revealSessionKeyArm revealSpkSkArm roQueryArm rsDkRand rsDkReal rsPKeys
  rsRev rsSenderHon rsSid rsTested sampBool sampBytes32 sampDRKey96 sampIndex sampRandom64
  seBIdx sePqPk sePqSk seRev seSlots seSpkPkP8 seSpkSk spkEntryT stAdv stBStar stChalIn
  stCtrl stCtrs stInitSess stKeys stOnCnt stOpks stPrfCache stPrins stRecvCnt stRemChal
  stReplay stRespSess stSStar stSecb stSeenTriples stSendCnt stSess stSpkCnt stSpks
  stUsedNoOpk stUsedOpk testSessionArm wkE wkV)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_eval exprRename
  exprRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)

/-! ## §1. Clean Lean Mirror Types, Encodings (`toV`), and Unbounded Lookup Helpers -/

structure ActivePrin where
  secIKA0   : Bytes
  ikAPk     : Bytes
  ikAPkP8   : Bytes
  corrupted : Bool
  deriving DecidableEq

structure ActiveKemSlot where
  sIdx   : Nat
  ct     : Bytes
  ss0    : Bytes
  randSs : Bytes
  deriving DecidableEq

structure ActiveSpk where
  bIdx     : Nat
  spkSk    : Bytes
  spkPk    : Bytes
  spkPkP8  : Bytes
  pqSk     : Bytes
  pqPk     : Bytes
  revealed : Bool
  revSlots : List ActiveKemSlot
  deriving DecidableEq

structure ActiveOpk where
  opkSk    : Bytes
  opkPk    : Bytes
  opkPkP8  : Bytes
  consumed : Bool
  deriving DecidableEq

structure ActivePKeys where
  ikAP8      : Bytes
  peerIkP8   : Bytes
  peerSpkP8  : Bytes
  peerOpkP8? : Option Bytes
  ekAPk      : Bytes
  peerPqspk  : Bytes
  kemCt      : Bytes
  deriving DecidableEq

structure ActiveInitSess (S : Setup) where
  sid       : SessionId S
  fresh     : Bool
  spkHon    : Bool
  opkHon    : Bool
  pqspkHon  : Bool
  tested    : Bool
  revealed  : Bool
  pKeys     : ActivePKeys
  ekASk     : Bytes
  drKeyReal : DRKey
  drKeyRand : DRKey
  deriving DecidableEq

structure ActiveRespSess (S : Setup) where
  sid       : SessionId S
  senderHon : Bool
  tested    : Bool
  revealed  : Bool
  pKeys     : ActivePKeys
  drKeyReal : DRKey
  drKeyRand : DRKey
  deriving DecidableEq

abbrev DhTuple := Bytes × Bytes × Bytes × Option Bytes
abbrev ActivePrfEntry := (Nat × Nat) × DhTuple × DRKey

structure ActiveCoreState (S : Setup) where
  principals    : List (Nat × ActivePrin)
  spkBundles    : List ((Nat × Nat) × ActiveSpk)
  opkEntries    : List ((Nat × Nat × Nat) × ActiveOpk)
  advKeysP8     : List Bytes
  sessions      : List (ActiveInitSess S)
  respSessions  : List (ActiveRespSess S)
  usedRecvOPK   : List (Nat × Nat × Nat)
  usedRecvNoOPK : List (Nat × Nat × Nat)
  seenTriples   : List (Nat × UInt32 × UInt32 × Bytes)
  secb          : Bool
  spkCnt        : Nat
  sendCnt       : Nat
  recvCnt       : Nat
  prfCache      : List ActivePrfEntry

@[expose] def ActiveCoreState.empty (S : Setup) (secb : Bool) : ActiveCoreState S where
  principals := []; spkBundles := []; opkEntries := []; advKeysP8 := []
  sessions := []; respSessions := []; usedRecvOPK := []; usedRecvNoOPK := []
  seenTriples := []; secb := secb; spkCnt := 0; sendCnt := 0; recvCnt := 0; prfCache := []

@[expose] def ActivePrin.toV (e : ActivePrin) : prinEntryT.denote :=
  (e.secIKA0, (e.ikAPk, (e.ikAPkP8, e.corrupted)))

@[expose] def ActiveKemSlot.toV (sl : ActiveKemSlot) : kemSlotT.denote :=
  (sl.sIdx, (sl.ct, (sl.ss0, sl.randSs)))

@[expose] def ActiveSpk.toV (e : ActiveSpk) : spkEntryT.denote :=
  ((e.bIdx, (e.spkSk, (e.spkPk, e.spkPkP8))),
    (e.pqSk, (e.pqPk, (e.revealed, e.revSlots.map ActiveKemSlot.toV))))

@[expose] def ActiveOpk.toV (e : ActiveOpk) : opkEntryT.denote :=
  (e.opkSk, (e.opkPk, (e.opkPkP8, e.consumed)))

@[expose] def ActivePKeys.toV (p : ActivePKeys) : partnerKeysT.denote :=
  (p.ikAP8, (p.peerIkP8, (p.peerSpkP8, (p.peerOpkP8?, (p.ekAPk, (p.peerPqspk, p.kemCt))))))

@[expose] def ActiveInitSess.toV {S : Setup} (s : ActiveInitSess S) : (initSessT S).denote :=
  ((sidV s.sid, (s.fresh, (s.spkHon, (s.opkHon, (s.pqspkHon, (s.tested, s.revealed)))))),
    (s.pKeys.toV, (s.ekASk, (drKeyV s.drKeyReal, drKeyV s.drKeyRand))))

@[expose] def ActiveRespSess.toV {S : Setup} (r : ActiveRespSess S) : (respSessT S).denote :=
  ((sidV r.sid, (r.senderHon, (r.tested, r.revealed))),
    (r.pKeys.toV, (drKeyV r.drKeyReal, drKeyV r.drKeyRand)))

@[expose] def activePrfEntryToV (e : ActivePrfEntry) : prfCacheEntryT.denote :=
  (e.1, (e.2.1, drKeyV e.2.2))

@[expose] def ActiveCoreState.toV {S : Setup} (st : ActiveCoreState S)
    (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes) (onCnt remChal : Nat) :
    (hndlStateT S).denote :=
  (((st.principals.map fun p => (p.1, p.2.toV),
     (st.spkBundles.map fun p => (p.1, p.2.toV),
      (st.opkEntries.map fun p => (p.1, p.2.toV), st.advKeysP8))),
    (st.sessions.map ActiveInitSess.toV, st.respSessions.map ActiveRespSess.toV)),
   ((st.usedRecvOPK, (st.usedRecvNoOPK, st.seenTriples)),
    (st.secb, (bStar, (sStar, (chalIn,
      ((onCnt, (st.spkCnt, (st.sendCnt, (st.recvCnt, remChal)))),
       st.prfCache.map activePrfEntryToV)))))))

@[expose] def activeFindHonestPrin (prins : List (Nat × ActivePrin)) (pkP8 : Bytes) :
    Option (Nat × ActivePrin) :=
  prins.find? fun (_, e) => pkP8 == e.ikAPkP8

@[expose] def activeIsHonestUncorrupted (prins : List (Nat × ActivePrin)) (pkP8 : Bytes) : Bool :=
  match activeFindHonestPrin prins pkP8 with | none => false | some (_, e) => !e.corrupted

@[expose] def activeResolveSigPk (prins : List (Nat × ActivePrin)) (ikB ikBP8 : Bytes) : Bytes :=
  match activeFindHonestPrin prins ikBP8 with | none => ikB | some (_, e) => e.ikAPk

@[expose] def activeIsAdvReg (advP8 : List Bytes) (pkP8 : Bytes) : Bool :=
  advP8.any fun p => pkP8 == p

@[expose] def activeKoskBundleOk (prins : List (Nat × ActivePrin))
    (spks : List ((Nat × Nat) × ActiveSpk)) (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (advP8 : List Bytes) (ikBP8 spkBP8 : Bytes) (opkBP8? : Option Bytes) : Bool :=
  ((activeFindHonestPrin prins ikBP8).isSome || activeIsAdvReg advP8 ikBP8) &&
  (spks.any (fun (_, b) => spkBP8 == b.spkPkP8) || activeIsAdvReg advP8 spkBP8) &&
  match opkBP8? with
  | none => true
  | some p8 => opks.any (fun (_, o) => p8 == o.opkPkP8) || activeIsAdvReg advP8 p8

@[expose] def activeKoskSenderOk (prins : List (Nat × ActivePrin)) (advP8 : List Bytes)
    (ikAP8 : Bytes) : Bool :=
  (activeFindHonestPrin prins ikAP8).isSome || activeIsAdvReg advP8 ikAP8

@[expose] def activeCheckBundleProv (prins : List (Nat × ActivePrin))
    (spks : List ((Nat × Nat) × ActiveSpk)) (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (ikBP8 spkBP8 : Bytes) (opkBP8? : Option Bytes) (pqspkB : Bytes) : Bool × Bool × Bool :=
  match activeFindHonestPrin prins ikBP8 with
  | none => (false, false, false)
  | some (k, _) =>
      let spkH := spks.any fun ((u, _), b) => u == k && spkBP8 == b.spkPkP8
      let pqH := spks.any fun ((u, _), b) => u == k && pqspkB == b.pqPk
      let opkH := match opkBP8? with
        | none => false
        | some p8 => opks.any fun ((u, _, _), o) => u == k && p8 == o.opkPkP8
      (spkH, opkH, pqH)

@[expose] def activeIsSpkRevealed (spks : List ((Nat × Nat) × ActiveSpk)) (pkP8 : Bytes) : Bool :=
  spks.any fun (_, b) => b.revealed && pkP8 == b.spkPkP8

@[expose] def activeFirstSlotBelow (M_send : Nat) (revSlots : List ActiveKemSlot)
    (bIdx kCutoff : Nat) (ct : Bytes) : Option ActiveKemSlot :=
  revSlots.reverse.find? fun sl => decide (bIdx * M_send + sl.sIdx < kCutoff) && (ct == sl.ct)

@[expose] def activeFirstSlot (revSlots : List ActiveKemSlot) (ct : Bytes) : Option ActiveKemSlot :=
  revSlots.reverse.find? fun sl => ct == sl.ct

@[expose] def activeFindPrfCache (cache : List ActivePrfEntry) (bIdx sIdx : Nat)
    (dh : DhTuple) : Option DRKey :=
  (cache.find? fun e => e.1 == (bIdx, sIdx) && e.2.1 == dh).map (fun e => e.2.2)

@[expose] def activeAllTestedCleanMode {S : Setup} (useRo : Bool) (st : ActiveCoreState S) : Bool :=
  let initOk := !st.sessions.any fun s =>
    s.tested &&
      !(let corr :=
          if useRo then
            s.fresh && (activeIsHonestUncorrupted st.principals s.pKeys.peerIkP8 ||
              (s.spkHon && !activeIsSpkRevealed st.spkBundles s.pKeys.peerSpkP8) || s.opkHon)
          else s.fresh && s.pqspkHon
        corr && !s.revealed &&
          !st.respSessions.any fun r => (s.pKeys == r.pKeys) && !(r.senderHon && !r.revealed))
  let respOk := !st.respSessions.any fun r =>
    r.tested &&
      !(!r.revealed && r.senderHon &&
        if st.sessions.any fun s => s.pKeys == r.pKeys then
          !st.sessions.any fun s =>
            (s.pKeys == r.pKeys) &&
              !(!s.revealed &&
                if useRo then
                  s.fresh && (activeIsHonestUncorrupted st.principals s.pKeys.peerIkP8 ||
                    (s.spkHon && !activeIsSpkRevealed st.spkBundles s.pKeys.peerSpkP8) || s.opkHon)
                else s.fresh && s.pqspkHon)
        else if useRo then
          activeIsHonestUncorrupted st.principals r.pKeys.ikAP8 &&
            !activeIsSpkRevealed st.spkBundles r.pKeys.peerSpkP8
        else false)
  initOk && respOk

@[expose] def activeAllTestedClean {S : Setup} (hybridCheck : Bool) (st : ActiveCoreState S) : Bool :=
  if hybridCheck then activeAllTestedCleanMode true st && activeAllTestedCleanMode false st
  else activeAllTestedCleanMode false st

@[expose] def dhTupleToPrfQuery (dh : DhTuple) : HkdfPrfQuery :=
  match dh.2.2.2 with
  | none =>
      .eval3 (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.2.1.map UInt8.toBitVec)))
  | some dh4 =>
      .eval4 (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh.2.2.1.map UInt8.toBitVec)))
             (bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (dh4.map UInt8.toBitVec)))

theorem dhTupleToPrfQuery_buildIkm {dh : DhTuple}
    (h1 : dh.1.length = 32) (h2 : dh.2.1.length = 32) (h3 : dh.2.2.1.length = 32)
    (h4 : ∀ d, dh.2.2.2 = some d → d.length = 32) (ss : Bytes) :
    (dhTupleToPrfQuery dh).buildIkm ss = buildSecrets dh.1 dh.2.1 dh.2.2.1 dh.2.2.2 ss := by
  rcases dh with ⟨d1, d2, d3, _ | d4⟩ <;>
    simp only [dhTupleToPrfQuery, HkdfPrfQuery.buildIkm, bv256ToVec32_toList]
  · rw [word256ToBytes_bytesToKey32 d1 h1, word256ToBytes_bytesToKey32 d2 h2,
      word256ToBytes_bytesToKey32 d3 h3]
  · rw [word256ToBytes_bytesToKey32 d1 h1, word256ToBytes_bytesToKey32 d2 h2,
      word256ToBytes_bytesToKey32 d3 h3, word256ToBytes_bytesToKey32 d4 (h4 d4 rfl)]

theorem dhTupleToPrfQuery_inj {a b : DhTuple}
    (ha1 : a.1.length = 32) (ha2 : a.2.1.length = 32) (ha3 : a.2.2.1.length = 32)
    (ha4 : ∀ d, a.2.2.2 = some d → d.length = 32)
    (hb1 : b.1.length = 32) (hb2 : b.2.1.length = 32) (hb3 : b.2.2.1.length = 32)
    (hb4 : ∀ d, b.2.2.2 = some d → d.length = 32)
    (heq : dhTupleToPrfQuery a = dhTupleToPrfQuery b) : a = b := by
  have hB : ∀ {x y : Bytes}, x.length = 32 → y.length = 32 →
      bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (x.map UInt8.toBitVec)) =
      bv256ToVec32 (CryptoGames.HKDF.bytesToKey32 (y.map UInt8.toBitVec)) → x = y := by
    intro x y hx hy h
    have h' := congrArg List.Vector.toList h; simp only [bv256ToVec32_toList] at h'
    rwa [word256ToBytes_bytesToKey32 x hx, word256ToBytes_bytesToKey32 y hy] at h'
  rcases a with ⟨a1, a2, a3, _ | a4⟩ <;> rcases b with ⟨b1, b2, b3, _ | b4⟩ <;>
    simp only [dhTupleToPrfQuery, HkdfPrfQuery.eval3.injEq, HkdfPrfQuery.eval4.injEq,
      reduceCtorEq] at heq
  · dsimp only at ha1 ha2 ha3 hb1 hb2 hb3
    rw [hB ha1 hb1 heq.1, hB ha2 hb2 heq.2.1, hB ha3 hb3 heq.2.2]
  · dsimp only at ha1 ha2 ha3 hb1 hb2 hb3
    rw [hB ha1 hb1 heq.1, hB ha2 hb2 heq.2.1, hB ha3 hb3 heq.2.2.1,
      hB (ha4 a4 rfl) (hb4 b4 rfl) heq.2.2.2]

/-! ## §2. Pure `Expr.eval` & List Mapping Lemmas -/

private theorem wkE_eval {Γ : List (Ty pqAtomicSig)} {σ τ : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ τ) (x : σ.denote) (ρ : Env Γ) :
    (wkE e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e (fun v => .succ v) ρ (.cons x ρ) (fun _ => rfl)

private theorem eOr_eval {Γ : List (Ty pqAtomicSig)} (a b : Expr pqAtomicOps Γ .bool) (ρ : Env Γ) :
    (eOr a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  simp only [eOr, Expr.eval]; cases a.eval ρ <;> rfl

private theorem eBoolEq_eval {Γ : List (Ty pqAtomicSig)} (a b : Expr pqAtomicOps Γ .bool) (ρ : Env Γ) :
    (eBoolEq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eBoolEq, Expr.eval]; cases a.eval ρ <;> cases b.eval ρ <;> rfl

private theorem eNat2Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.prod .nat .nat)) (ρ : Env Γ) :
    (eNat2Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eNat2Eq, Expr.eval]
  suffices ∀ x y : Nat × Nat, (decide (x.1 = y.1) && decide (x.2 = y.2)) = (x == y) from
    this (a.eval ρ) (b.eval ρ)
  intro ⟨a1, a2⟩ ⟨b1, b2⟩; by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]

private theorem eNat3Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))) (ρ : Env Γ) :
    (eNat3Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eNat3Eq, Expr.eval, eNat2Eq_eval]
  suffices ∀ x y : Nat × Nat × Nat, (decide (x.1 = y.1) && (x.2 == y.2)) = (x == y) from
    this (a.eval ρ) (b.eval ρ)
  intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3]

private theorem eOptPb32Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ) :
    (eOptPb32Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eOptPb32Eq, Expr.eval]
  cases a.eval ρ <;> [skip; (dsimp only; rw [wkE_eval])] <;> cases b.eval ρ <;> rfl

private theorem eOptU32Eq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (.opt PU32)) (ρ : Env Γ) :
    (eOptU32Eq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [eOptU32Eq, Expr.eval]
  cases a.eval ρ <;> [skip; (dsimp only; rw [wkE_eval])] <;> cases b.eval ρ <;> rfl

private theorem eEncodeEC1569_eval {Γ : List (Ty pqAtomicSig)} (pk : Expr pqAtomicOps Γ (PB 32))
    (ρ : Env Γ) : (eEncodeEC1569 pk).eval ρ = encodeEC (pk.eval ρ) := rfl

private theorem eEncodeKEM1569_eval {Γ : List (Ty pqAtomicSig)} (pk : Expr pqAtomicOps Γ (PB 1568))
    (ρ : Env Γ) : (eEncodeKEM1569 pk).eval ρ = encodeKEM (pk.eval ρ) := rfl

private theorem eBuildSecrets3_eval {Γ : List (Ty pqAtomicSig)}
    (dh1 dh2 dh3 ss : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    (eBuildSecrets3 dh1 dh2 dh3 ss).eval ρ =
      buildSecrets (dh1.eval ρ) (dh2.eval ρ) (dh3.eval ρ) none (ss.eval ρ) := rfl

private theorem eBuildSecrets4_eval {Γ : List (Ty pqAtomicSig)}
    (dh1 dh2 dh3 dh4 ss : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    (eBuildSecrets4 dh1 dh2 dh3 dh4 ss).eval ρ =
      buildSecrets (dh1.eval ρ) (dh2.eval ρ) (dh3.eval ρ) (some (dh4.eval ρ)) (ss.eval ρ) := rfl

private theorem eSidEq_eval {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ (sidT S)) (ρ : Env Γ) :
    (eSidEq S a b).eval ρ = (sidOfV (a.eval ρ) == sidOfV (b.eval ρ)) := by
  simp only [eSidEq, Expr.eval]
  rcases a.eval ρ with ⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩)) <;>
    (simp only [Env.get, wkE_eval];
     rcases b.eval ρ with ⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩)) <;>
     first | rfl | (
       simp only [sidOfV, pqOp, Expr.eval, Env.get, pqAtomicOps, AtomicPureOp.eval, BEq.beq]
       apply Bool.eq_iff_iff.mpr; simp))

private theorem sidOfV_sidV {S : Setup} (s : SessionId S) :
    @sidOfV 0 Empty S (@sidV 0 Empty S s) = s := by cases s <;> rfl

private theorem drKeyOfV_drKeyV (dk : DRKey) :
    @drKeyOfV 0 Empty (@drKeyV 0 Empty dk) = dk := by cases dk; rfl

private theorem ePartnerKeysEq_eval {Γ : List (Ty pqAtomicSig)}
    (a b : Expr pqAtomicOps Γ partnerKeysT) (ρ : Env Γ) (pa pb : ActivePKeys)
    (ha : a.eval ρ = pa.toV) (hb : b.eval ρ = pb.toV) :
    (ePartnerKeysEq a b).eval ρ = (pa == pb) := by
  simp only [ePartnerKeysEq, ePbEq, pqOp, pkIkAP8, pkPeerIkP8, pkSpkP8, pkOpkP8?, pkEkA, pkPqspk,
    pkKemCt, Expr.eval, eOptPb32Eq_eval, ha, hb, ActivePKeys.toV, pqAtomicOps, AtomicPureOp.eval]
  rcases pa with ⟨_, _, _, _, _, _, _⟩; rcases pb with ⟨_, _, _, _, _, _, _⟩
  apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]

private theorem list_find?_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? fun x => p (f x)).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.find?_cons]; cases p (f x) <;> simp [ih]

private theorem list_any_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).any p = l.any fun x => p (f x) := by
  induction l with | nil => rfl | cons x xs ih => simp [ih]

private theorem list_take_map_len {α β : Type} {M : Nat} {L : List α} (f : α → β)
    (hLen : L.length ≤ M) : (L.map f).take M = L.map f :=
  List.take_of_length_le (by simpa using hLen)

private theorem list_take_map_eq {α β : Type} {M : Nat} {L : List α} (hLen : L.length ≤ M)
    (toV : α → β) (fV : β → β) (fA : α → α) (h : ∀ a, fV (toV a) = toV (fA a)) :
    ((L.map toV).take M).map fV = (L.map fA).map toV := by
  rw [list_take_map_len toV hLen, List.map_map, List.map_map]; congr 1; funext a; exact h a

private theorem list_map_fst_update {α β : Type} [BEq α] (L : List (α × β)) (k : α) (upd : β → β) :
    (L.map fun (idx, v) => if idx == k then (idx, upd v) else (idx, v)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map]; congr 1; funext ⟨idx, _⟩; dsimp only [Function.comp_def]; cases idx == k <;> rfl

private def foldrFirstStep {α : Type} (p : α → Bool) (x : α) (acc : Option α) : Option α :=
  match acc with | none => if p x then some x else none | some y => some y

private theorem foldr_first_eq_reverse_find? {α : Type} (p : α → Bool) (l : List α) :
    l.foldr (foldrFirstStep p) none = l.reverse.find? p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, ih, List.reverse_cons, List.find?_append, foldrFirstStep]
      cases xs.reverse.find? p with
      | some _ => rfl
      | none => simp only [Option.none_or, List.find?_cons, List.find?_nil]; cases p x <;> rfl

private theorem foldr_first_slots_eval {M_send : Nat} {revSlots : List ActiveKemSlot}
    (hLen : revSlots.length ≤ M_send) (step : kemSlotT.denote → Option kemSlotT.denote → Option kemSlotT.denote)
    (pV : kemSlotT.denote → Bool) (hStep : ∀ x acc, step x acc = foldrFirstStep pV x acc) :
    ((revSlots.map ActiveKemSlot.toV).take M_send).foldr step none =
      (revSlots.reverse.find? fun sl => pV sl.toV).map ActiveKemSlot.toV := by
  rw [list_take_map_len ActiveKemSlot.toV hLen]
  rw [show step = foldrFirstStep pV from funext fun x => funext fun acc => hStep x acc,
    foldr_first_eq_reverse_find?, ← List.map_reverse, list_find?_map]

private theorem eFirstSlotBelow_eval {Γ : List (Ty pqAtomicSig)} (M_send : Nat)
    (revSlotsE : Expr pqAtomicOps Γ (.list kemSlotT))
    (bIdxE kCutoffE : Expr pqAtomicOps Γ .nat) (ctE : Expr pqAtomicOps Γ (PB 1568))
    (ρ : Env Γ) (revSlots : List ActiveKemSlot)
    (hSlots : revSlotsE.eval ρ = revSlots.map ActiveKemSlot.toV) (hLen : revSlots.length ≤ M_send) :
    (eFirstSlotBelow M_send revSlotsE bIdxE kCutoffE ctE).eval ρ =
      (activeFirstSlotBelow M_send revSlots (bIdxE.eval ρ) (kCutoffE.eval ρ) (ctE.eval ρ)).map
        ActiveKemSlot.toV := by
  simp only [eFirstSlotBelow, Expr.eval, hSlots]
  exact foldr_first_slots_eval hLen _ (fun x => decide (bIdxE.eval ρ * M_send + x.1 < kCutoffE.eval ρ) && (ctE.eval ρ == x.2.1))
    fun x acc => by
      cases acc with
      | some _ => rfl
      | none => simp only [foldrFirstStep, ePbEq, pqOp, ksSIdx, ksCt, Expr.eval, Env.get,
          wkE_eval, pqAtomicOps, AtomicPureOp.eval, Nat.mul_comm M_send]

private theorem eFirstSlot_eval {Γ : List (Ty pqAtomicSig)} (M_send : Nat)
    (revSlotsE : Expr pqAtomicOps Γ (.list kemSlotT)) (ctE : Expr pqAtomicOps Γ (PB 1568))
    (ρ : Env Γ) (revSlots : List ActiveKemSlot)
    (hSlots : revSlotsE.eval ρ = revSlots.map ActiveKemSlot.toV) (hLen : revSlots.length ≤ M_send) :
    (eFirstSlot M_send revSlotsE ctE).eval ρ =
      (activeFirstSlot revSlots (ctE.eval ρ)).map ActiveKemSlot.toV := by
  simp only [eFirstSlot, Expr.eval, hSlots]
  exact foldr_first_slots_eval hLen _ (fun x => ctE.eval ρ == x.2.1) fun x acc => by
    cases acc with
    | some _ => rfl
    | none => simp only [foldrFirstStep, ePbEq, pqOp, ksCt, Expr.eval, Env.get,
        wkE_eval, pqAtomicOps, AtomicPureOp.eval]

private theorem eFindHonestPrin_eval {Γ : List (Ty pqAtomicSig)} (M_id : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV)) (hLen : prins.length ≤ M_id) :
    (eFindHonestPrin M_id prinsE pkP8E).eval ρ =
      (activeFindHonestPrin prins (pkP8E.eval ρ)).map fun p => (p.1, p.2.toV) := by
  simp only [eFindHonestPrin, ePbEq, pqOp, peIkP8, Expr.eval, hPrins,
    list_take_map_len _ hLen, wkE_eval, list_find?_map]; rfl

private theorem eIsHonestUncorrupted_eval {Γ : List (Ty pqAtomicSig)} (M_id : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV)) (hLen : prins.length ≤ M_id) :
    (eIsHonestUncorrupted M_id prinsE pkP8E).eval ρ =
      activeIsHonestUncorrupted prins (pkP8E.eval ρ) := by
  simp only [eIsHonestUncorrupted, peCorr, Expr.eval,
    eFindHonestPrin_eval M_id prinsE pkP8E ρ prins hPrins hLen, activeIsHonestUncorrupted]
  cases activeFindHonestPrin prins (pkP8E.eval ρ) <;> rfl

private theorem eResolveSigPk_eval {Γ : List (Ty pqAtomicSig)} (M_id : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (ikBE ikBP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) (prins : List (Nat × ActivePrin))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV)) (hLen : prins.length ≤ M_id) :
    (eResolveSigPk M_id prinsE ikBE ikBP8E).eval ρ =
      activeResolveSigPk prins (ikBE.eval ρ) (ikBP8E.eval ρ) := by
  simp only [eResolveSigPk, peIk, Expr.eval,
    eFindHonestPrin_eval M_id prinsE ikBP8E ρ prins hPrins hLen, activeResolveSigPk]
  cases activeFindHonestPrin prins (ikBP8E.eval ρ) <;> rfl

private theorem eIsAdvReg_eval {Γ : List (Ty pqAtomicSig)} (M_on : Nat)
    (advE : Expr pqAtomicOps Γ (.list (PB 32))) (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (hLen : (advE.eval ρ).length ≤ M_on) :
    (eIsAdvReg M_on advE pkP8E).eval ρ = activeIsAdvReg (advE.eval ρ) (pkP8E.eval ρ) := by
  simp only [eIsAdvReg, ePbEq, pqOp, Expr.eval, List.take_of_length_le hLen, wkE_eval]; rfl

private theorem eKoskBundleOk_eval {Γ : List (Ty pqAtomicSig)} (M_id M_spk M_opk M_on : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (advE : Expr pqAtomicOps Γ (.list (PB 32))) (ikBP8E spkBP8E : Expr pqAtomicOps Γ (PB 32))
    (opkBP8E : Expr pqAtomicOps Γ (.opt (PB 32))) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin)) (spks : List ((Nat × Nat) × ActiveSpk))
    (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (adv : List Bytes) (ikP8 spkP8 : Bytes) (opkP8? : Option Bytes)
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hSpks : spksE.eval ρ = spks.map fun p => (p.1, p.2.toV))
    (hOpks : opksE.eval ρ = opks.map fun p => (p.1, p.2.toV))
    (hAdv : advE.eval ρ = adv) (hIk : ikBP8E.eval ρ = ikP8)
    (hSpk : spkBP8E.eval ρ = spkP8) (hOpk : opkBP8E.eval ρ = opkP8?)
    (hLenP : prins.length ≤ M_id) (hLenS : spks.length ≤ M_spk)
    (hLenO : opks.length ≤ M_opk) (hLenA : adv.length ≤ M_on) :
    (eKoskBundleOk M_id M_spk M_opk M_on prinsE spksE opksE advE ikBP8E spkBP8E opkBP8E).eval ρ =
      activeKoskBundleOk prins spks opks adv ikP8 spkP8 opkP8? := by
  have hLenA' : (advE.eval ρ).length ≤ M_on := hAdv ▸ hLenA
  simp only [eKoskBundleOk, activeKoskBundleOk, Expr.eval, eOr_eval,
    eFindHonestPrin_eval M_id prinsE ikBP8E ρ prins hPrins hLenP, eIsAdvReg_eval M_on advE _ ρ hLenA',
    hAdv, hIk, hSpk]
  rw [← Bool.and_assoc]; congr 1
  · congr 1
    · congr 1; cases activeFindHonestPrin prins ikP8 <;> rfl
    · congr 1; rw [hSpks, List.take_of_length_le (by simpa using hLenS), list_any_map]
      congr 1; funext ⟨_, _⟩; simp only [ePbEq, pqOp, seSpkPkP8, Expr.eval, wkE_eval, hSpk]; rfl
  · rw [hOpk]; cases opkP8? with
    | none => rfl
    | some p8 =>
        dsimp only
        rw [eIsAdvReg_eval M_on (wkE advE) (.var .zero) (.cons p8 ρ) (by rw [wkE_eval]; exact hLenA'),
          wkE_eval, wkE_eval, hAdv, hOpks, List.take_of_length_le (by simpa using hLenO), list_any_map]; rfl

private theorem eKoskSenderOk_eval {Γ : List (Ty pqAtomicSig)} (M_id M_on : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (advE : Expr pqAtomicOps Γ (.list (PB 32))) (ikAP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin)) (adv : List Bytes) (ikAP8 : Bytes)
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hAdv : advE.eval ρ = adv) (hIk : ikAP8E.eval ρ = ikAP8)
    (hLenP : prins.length ≤ M_id) (hLenA : adv.length ≤ M_on) :
    (eKoskSenderOk M_id M_on prinsE advE ikAP8E).eval ρ =
      activeKoskSenderOk prins adv ikAP8 := by
  have hLenA' : (advE.eval ρ).length ≤ M_on := hAdv ▸ hLenA
  simp only [eKoskSenderOk, activeKoskSenderOk, Expr.eval, eOr_eval,
    eFindHonestPrin_eval M_id prinsE ikAP8E ρ prins hPrins hLenP, eIsAdvReg_eval M_on advE ikAP8E ρ hLenA',
    hAdv, hIk]
  cases activeFindHonestPrin prins ikAP8 <;> rfl

private theorem eCheckBundleProv_eval {Γ : List (Ty pqAtomicSig)} (M_id M_spk M_opk : Nat)
    (prinsE : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (ikBP8E spkBP8E : Expr pqAtomicOps Γ (PB 32)) (opkBP8E : Expr pqAtomicOps Γ (.opt (PB 32)))
    (pqspkBE : Expr pqAtomicOps Γ (PB 1568)) (ρ : Env Γ)
    (prins : List (Nat × ActivePrin)) (spks : List ((Nat × Nat) × ActiveSpk))
    (opks : List ((Nat × Nat × Nat) × ActiveOpk))
    (hPrins : prinsE.eval ρ = prins.map fun p => (p.1, p.2.toV))
    (hSpks : spksE.eval ρ = spks.map fun p => (p.1, p.2.toV))
    (hOpks : opksE.eval ρ = opks.map fun p => (p.1, p.2.toV))
    (hLenP : prins.length ≤ M_id) (hLenS : spks.length ≤ M_spk) (hLenO : opks.length ≤ M_opk) :
    (eCheckBundleProv M_id M_spk M_opk prinsE spksE opksE ikBP8E spkBP8E opkBP8E pqspkBE).eval ρ =
      activeCheckBundleProv prins spks opks (ikBP8E.eval ρ) (spkBP8E.eval ρ) (opkBP8E.eval ρ) (pqspkBE.eval ρ) := by
  simp only [eCheckBundleProv, activeCheckBundleProv, Expr.eval,
    eFindHonestPrin_eval M_id prinsE ikBP8E ρ prins hPrins hLenP]
  cases activeFindHonestPrin prins (ikBP8E.eval ρ) with
  | none => rfl
  | some p =>
      rcases p with ⟨k, _⟩
      simp only [Option.map_some, wkE_eval, hSpks, list_take_map_len _ hLenS, list_any_map]
      congr 1
      · congr 1; funext ⟨⟨_, _⟩, _⟩; simp only [ePbEq, pqOp, seSpkPkP8, Expr.eval, wkE_eval]; rfl
      · congr 1
        · cases opkBP8E.eval ρ with
          | none => rfl
          | some _ => simp only [hOpks, list_take_map_len _ hLenO, list_any_map]; rfl
        · congr 1; funext ⟨⟨_, _⟩, _⟩; simp only [ePbEq, pqOp, sePqPk, Expr.eval, wkE_eval]; rfl

private theorem eIsSpkRevealed_eval {Γ : List (Ty pqAtomicSig)} (M_spk : Nat)
    (spksE : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (pkP8E : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) (spks : List ((Nat × Nat) × ActiveSpk))
    (hSpks : spksE.eval ρ = spks.map fun p => (p.1, p.2.toV)) (hLenS : spks.length ≤ M_spk) :
    (eIsSpkRevealed M_spk spksE pkP8E).eval ρ = activeIsSpkRevealed spks (pkP8E.eval ρ) := by
  simp only [eIsSpkRevealed, activeIsSpkRevealed, Expr.eval, hSpks, list_take_map_len _ hLenS, list_any_map]
  congr 1; funext ⟨_, _⟩; simp only [ePbEq, pqOp, seRev, seSpkPkP8, Expr.eval, wkE_eval]; rfl

private theorem eFindPrfCache_eval {Γ : List (Ty pqAtomicSig)} (M_sess : Nat)
    (cacheE : Expr pqAtomicOps Γ (.list prfCacheEntryT)) (bIdxE sIdxE : Expr pqAtomicOps Γ .nat)
    (dh1E dh2E dh3E : Expr pqAtomicOps Γ (PB 32)) (dh4E : Expr pqAtomicOps Γ (.opt (PB 32)))
    (ρ : Env Γ) (cache : List ActivePrfEntry)
    (hCache : cacheE.eval ρ = cache.map activePrfEntryToV) (hLen : cache.length ≤ M_sess) :
    (eFindPrfCache M_sess cacheE bIdxE sIdxE dh1E dh2E dh3E dh4E).eval ρ =
      (activeFindPrfCache cache (bIdxE.eval ρ) (sIdxE.eval ρ)
        (dh1E.eval ρ, dh2E.eval ρ, dh3E.eval ρ, dh4E.eval ρ)).map drKeyV := by
  dsimp only [eFindPrfCache, activeFindPrfCache, Expr.eval]
  rw [hCache, list_take_map_len activePrfEntryToV hLen, list_find?_map]
  suffices hFind : (cache.find? _) = cache.find? fun e => e.1 == (bIdxE.eval ρ, sIdxE.eval ρ) &&
      e.2.1 == (dh1E.eval ρ, dh2E.eval ρ, dh3E.eval ρ, dh4E.eval ρ) by
    rw [hFind]; cases cache.find? _ <;> rfl
  refine congrArg (List.find? · cache) (funext fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩, _⟩ => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Expr.eval, Env.get, eNat2Eq_eval, eOptPb32Eq_eval, ePbEq, pqOp,
    wkE_eval, activePrfEntryToV, pqAtomicOps, AtomicPureOp.eval, beq_iff_eq, Prod.mk.injEq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ => ⟨⟨h1, h2⟩, h3.symm, h4.symm, h5.symm, h6.symm⟩,
    fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ => ⟨⟨h1, h2⟩, h3.symm, h4.symm, h5.symm, h6.symm⟩⟩

private theorem eInitCorr_eval {S : Setup} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)}
    (useRo : Bool) (stE : Expr pqAtomicOps Γ (hndlStateT S)) (sE : Expr pqAtomicOps Γ (initSessT S))
    (ρ : Env Γ) (st : ActiveCoreState S) (s : ActiveInitSess S) (bStar sStar : Nat)
    (chalIn : Bytes × Bytes × Bytes) (onCnt remChal : Nat)
    (hSt : stE.eval ρ = st.toV bStar sStar chalIn onCnt remChal) (hS : sE.eval ρ = s.toV)
    (hLenP : st.principals.length ≤ activeMId S b) (hLenS : st.spkBundles.length ≤ activeMSpk S b) :
    ((if useRo then
        (isFresh sE).and
          (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins stE) (pkPeerIkP8 (isPKeys sE)))
            (eOr ((isSpkHon sE).and
                (eIsSpkRevealed (activeMSpk S b) (stSpks stE) (pkSpkP8 (isPKeys sE))).not)
              (isOpkHon sE)))
      else (isFresh sE).and (isPqHon sE)).eval ρ) =
    (if useRo then
      s.fresh && (activeIsHonestUncorrupted st.principals s.pKeys.peerIkP8 ||
        (s.spkHon && !activeIsSpkRevealed st.spkBundles s.pKeys.peerSpkP8) || s.opkHon)
    else s.fresh && s.pqspkHon) := by
  have hP : (stPrins stE).eval ρ = st.principals.map fun p => (p.1, p.2.toV) := by
    simp [stPrins, stKeys, Expr.eval, hSt, ActiveCoreState.toV]
  have hS' : (stSpks stE).eval ρ = st.spkBundles.map fun p => (p.1, p.2.toV) := by
    simp [stSpks, stKeys, Expr.eval, hSt, ActiveCoreState.toV]
  cases useRo
  · simp [isFresh, isPqHon, Expr.eval, hS, ActiveInitSess.toV]
  · simp only [↓reduceIte, Expr.eval, eOr_eval]
    rw [eIsHonestUncorrupted_eval (activeMId S b) _ _ _ st.principals hP hLenP,
      eIsSpkRevealed_eval (activeMSpk S b) _ _ _ st.spkBundles hS' hLenS]
    simp only [isFresh, isSpkHon, isOpkHon, isPKeys, pkPeerIkP8, pkSpkP8, Expr.eval, hS,
      ActiveInitSess.toV, ActivePKeys.toV, Bool.or_assoc]

private theorem eAllTestedCleanMode_eval {S : Setup} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)}
    (useRo : Bool) (stE : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ)
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal : Nat) (hSt : stE.eval ρ = st.toV bStar sStar chalIn onCnt remChal)
    (hLenP : st.principals.length ≤ activeMId S b) (hLenS : st.spkBundles.length ≤ activeMSpk S b)
    (hLenI : st.sessions.length ≤ activeMSend S b) (hLenR : st.respSessions.length ≤ activeMRecv S b) :
    (eAllTestedCleanMode S b useRo stE).eval ρ = activeAllTestedCleanMode useRo st := by
  have hI : (stInitSess stE).eval ρ = st.sessions.map ActiveInitSess.toV := by simp [stInitSess, stSess, Expr.eval, hSt, ActiveCoreState.toV]
  have hR : (stRespSess stE).eval ρ = st.respSessions.map ActiveRespSess.toV := by simp [stRespSess, stSess, Expr.eval, hSt, ActiveCoreState.toV]
  unfold eAllTestedCleanMode activeAllTestedCleanMode; dsimp only [Expr.eval]; congr 1
  · congr 1; rw [hI, list_take_map_len ActiveInitSess.toV hLenI, list_any_map]
    congr 1; funext s; rw [wkE_eval, hSt]
    rw [eInitCorr_eval (b := b) useRo (.var .zero) (.var (.succ .zero)) _ st s bStar sStar chalIn onCnt remChal rfl rfl hLenP hLenS]
    simp only [stRespSess, stSess, Expr.eval, Env.get, ActiveCoreState.toV, isTested, isRev, rsSenderHon, rsRev,
      ActiveInitSess.toV, ActiveRespSess.toV, Bool.and_assoc, list_take_map_len ActiveRespSess.toV hLenR, list_any_map]
    congr 3; refine congrArg (!s.revealed && ! ·) (congrArg (List.any st.respSessions) (funext fun r => ?_))
    rw [ePartnerKeysEq_eval _ _ _ s.pKeys r.pKeys (by simp [isPKeys, wkE_eval, Expr.eval, Env.get]) (by simp [rsPKeys, Expr.eval, Env.get])]
  · congr 1; rw [hR, list_take_map_len ActiveRespSess.toV hLenR, list_any_map]
    congr 1; funext r; rw [wkE_eval, hSt]
    let ρr : Env (hndlStateT S :: respSessT S :: Γ) := .cons (st.toV bStar sStar chalIn onCnt remChal) (.cons r.toV ρ)
    have hPK : ∀ s : ActiveInitSess S,
        (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval (.cons s.toV ρr) = (s.pKeys == r.pKeys) := fun s =>
      ePartnerKeysEq_eval _ _ _ s.pKeys r.pKeys
        (by simp [isPKeys, Expr.eval, Env.get, ActiveInitSess.toV])
        (by simp [rsPKeys, wkE_eval, Expr.eval, Env.get, ActiveRespSess.toV, ρr])
    have hHasM : (List.any ((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)) fun x =>
        (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval (.cons x ρr)) =
        st.sessions.any fun s => s.pKeys == r.pKeys := by
      rw [list_take_map_len ActiveInitSess.toV hLenI, list_any_map]; exact congrArg (List.any _) (funext hPK)
    simp only [rsTested, rsRev, rsSenderHon, Expr.eval, Env.get, ActiveRespSess.toV, Bool.and_assoc]
    change (r.tested && !(!r.revealed && (r.senderHon &&
      (if (List.any ((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)) fun x =>
          (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval (.cons x ρr)) = true
       then _ else _)))) = _
    rw [hHasM]; congr 4
    cases st.sessions.any fun s => s.pKeys == r.pKeys with
    | true =>
        simp only [↓reduceIte]; change (!(List.any ((st.sessions.map ActiveInitSess.toV).take (activeMSend S b)) _)) = _
        rw [list_take_map_len ActiveInitSess.toV hLenI, list_any_map]
        refine congrArg (! ·) (congrArg (List.any st.sessions) (funext fun s => ?_))
        have hC := eInitCorr_eval (b := b) useRo (wkE (.var .zero)) (.var .zero) (.cons s.toV ρr)
          st s bStar sStar chalIn onCnt remChal (by simp [wkE_eval, Expr.eval, Env.get, ρr]) rfl hLenP hLenS
        dsimp only [ρr, ActiveRespSess.toV] at hPK hC; rw [hPK s, hC]; rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; cases useRo with
        | false => rfl
        | true =>
            change ((eIsHonestUncorrupted (activeMId S b) (stPrins (.var .zero)) (pkIkAP8 (rsPKeys (.var (.succ .zero))))).eval ρr &&
              !(eIsSpkRevealed (activeMSpk S b) (stSpks (.var .zero)) (pkSpkP8 (rsPKeys (.var (.succ .zero))))).eval ρr) = _
            rw [eIsHonestUncorrupted_eval (activeMId S b) _ _ _ st.principals rfl hLenP,
              eIsSpkRevealed_eval (activeMSpk S b) _ _ _ st.spkBundles rfl hLenS]; rfl

private theorem eAllTestedClean_eval {S : Setup} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)}
    (hybridCheck : Bool) (stE : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ)
    (st : ActiveCoreState S) (bStar sStar : Nat) (chalIn : Bytes × Bytes × Bytes)
    (onCnt remChal : Nat) (hSt : stE.eval ρ = st.toV bStar sStar chalIn onCnt remChal)
    (hLenP : st.principals.length ≤ activeMId S b) (hLenS : st.spkBundles.length ≤ activeMSpk S b)
    (hLenI : st.sessions.length ≤ activeMSend S b) (hLenR : st.respSessions.length ≤ activeMRecv S b) :
    (eAllTestedClean S b hybridCheck stE).eval ρ = activeAllTestedClean hybridCheck st := by
  cases hybridCheck <;>
    simp only [eAllTestedClean, activeAllTestedClean, Bool.false_eq_true, ↓reduceIte, Expr.eval,
      eAllTestedCleanMode_eval _ stE ρ st bStar sStar chalIn onCnt remChal hSt hLenP hLenS hLenI hLenR]

/-! ## §3. Polymorphic `StateT σ ProbComp` Simulation & Eager Slot Generation -/

@[expose] def chalFullImpl {ιC : Type} {SC : OracleSpec ιC} {σ : Type} (P : Primitives)
    (cImpl : QueryImpl SC (StateT σ ProbComp)) :
    QueryImpl (PrimBaseSpec + SC) (StateT σ ProbComp) :=
  (primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl

private theorem sim_unif_stateT {C : ChallengerOracle} {σ α : Type} (P : Primitives)
    (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (mx : ProbComp α) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (simulateQ (fun n => (pqAuthChalIface C).fwdU n) mx)).run s =
    (mx >>= fun a => pure (a, s)) := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [StateT.run_pure]
  | query_bind n k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      change (((chalFullImpl P cImpl) (.inl (.inl n))).run s >>= fun p =>
        (simulateQ (chalFullImpl P cImpl) (simulateQ (fun n => (pqAuthChalIface C).fwdU n) (k p.1))).run p.2) = _
      have hq : ((chalFullImpl P cImpl) (.inl (.inl n))).run s =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s)) := rfl
      rw [hq, bind_assoc, bind_assoc]
      refine congrArg ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= ·) (funext fun u => ?_)
      rw [pure_bind]; exact ih u

private theorem sim_sampBool {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampBool.eval ρ)).run s = (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b, s)) :=
  sim_unif_stateT P cImpl ($ᵗ Bool) s

private theorem sim_sampIndex {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (N : Nat) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((sampIndex N).eval ρ)).run s = (sampleIndex N >>= fun x => pure (x, s)) :=
  sim_unif_stateT P cImpl (sampleIndex N) s

private theorem sim_sampBytes32 {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampBytes32.eval ρ)).run s = (sampleBytes32 >>= fun bs => pure (bs, s)) := by
  simp only [sampBytes32, bindV, hv, pqOp, Comp.eval, Expr.eval, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, pqAtomicOps, AtomicPureOp.eval, Iface.liftP]
  rw [sim_unif_stateT P cImpl]; simp only [sampleBytes32, bind_map_left, bind_assoc, pure_bind]; rfl

private theorem sim_sampRandom64 {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampRandom64.eval ρ)).run s = (sampleRandom64 >>= fun bs => pure (bs, s)) := by
  simp only [sampRandom64, bindV, hv, pqOp, Comp.eval, Expr.eval, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, pqAtomicOps, AtomicPureOp.eval, Env.get, HExt.wk]
  rw [sim_sampBytes32 P cImpl]; simp only [sampleRandom64, bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun _ => ?_)
  rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]

private theorem sim_sampDRKey96 {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) (sampDRKey96.eval ρ)).run s = (sampleDRKey96 >>= fun dk => pure (drKeyV dk, s)) := by
  simp only [sampDRKey96, bindV, hv, Comp.eval, Expr.eval, simulateQ_bind,
    StateT.run_bind, simulateQ_pure, StateT.run_pure, Env.get, HExt.wk]
  rw [sim_sampBytes32 P cImpl]; simp only [sampleDRKey96, bind_assoc, pure_bind, drKeyV]
  refine congrArg (sampleBytes32 >>= ·) (funext fun _ => ?_)
  rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun _ => ?_)
  rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]

private theorem sim_qPrim {C : ChallengerOracle} {σ : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (g : PTag) (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((qPrim g e).eval ρ)).run s =
      (primImpl P (g.enc (e.eval ρ)) >>= fun r => pure (g.dec (e.eval ρ) r, s)) := by
  simp only [qPrim, Comp.eval, map_eq_bind_pure_comp, Function.comp_def]
  change ((((primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl) (.inl (.inr (g.enc (e.eval ρ))))).run s >>=
    fun p => pure (g.dec (e.eval ρ) p.1, p.2)) = _
  have hq : (((primBaseImpl P).liftTarget (StateT σ ProbComp) + cImpl) (.inl (.inr (g.enc (e.eval ρ))))).run s =
      (primImpl P (g.enc (e.eval ρ)) >>= fun r => pure (r, s)) := rfl
  rw [hq, bind_assoc]; simp only [pure_bind]

private theorem sim_deriveRealHkdfC {C : ChallengerOracle} {σ : Type}
    {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((deriveRealHkdfC dh1 dh2 dh3 ss dh4?).eval ρ)).run s =
      pure (drKeyV (P.hkdfDerive96 (buildSecrets (ρ.get (hExt.wk dh1)) (ρ.get (hExt.wk dh2))
        (ρ.get (hExt.wk dh3)) (ρ.get (hExt.wk dh4?)) (ρ.get (hExt.wk ss)))), s) := by
  simp only [deriveRealHkdfC, caseOptV, hv, Comp.eval, Expr.eval]
  cases ρ.get (hExt.wk dh4?) with
  | none => rw [sim_qPrim P cImpl]; simp [primImpl, PTag.enc, PTag.dec, eBuildSecrets3_eval, Expr.eval]
  | some _ => dsimp only; rw [sim_qPrim P cImpl]; simp [primImpl, PTag.enc, PTag.dec, eBuildSecrets4_eval, Expr.eval, Env.get, HExt.wk]

@[expose] def genNormalSlotsLean (P : Primitives) (M_send : Nat) (pqPk : Bytes) :
    ProbComp (List ActiveKemSlot) :=
  let rec go : Nat → Nat → List ActiveKemSlot → ProbComp (List ActiveKemSlot)
    | 0, _, acc => pure acc
    | k + 1, idx, acc => do
        let coins ← sampleBytes32
        let randSs ← sampleBytes32
        match P.kemEncaps pqPk coins with
        | none => go k (idx + 1) acc
        | some (ss0, ct) => go k (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc)
  go M_send 0 []

@[expose] def genChalSlotsLean (P : Primitives) (M_send : Nat)
    (pkStar ctStar ssStar : Bytes) (sStar : Nat) : ProbComp (List ActiveKemSlot) :=
  let rec go : Nat → Nat → List ActiveKemSlot → ProbComp (List ActiveKemSlot)
    | 0, _, acc => pure acc
    | k + 1, idx, acc =>
        if idx = sStar then
          go k (idx + 1) (⟨idx, ctStar, ssStar, ssStar⟩ :: acc)
        else do
          let coins ← sampleBytes32
          let randSs ← sampleBytes32
          match P.kemEncaps pkStar coins with
          | none => go k (idx + 1) acc
          | some (ss0, ct) => go k (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc)
  go M_send 0 []

private def SlotsWf (bound : Nat) (slots : List ActiveKemSlot) : Prop :=
  slots.length = bound ∧
  (∀ sl ∈ slots, sl.sIdx < bound ∧ sl.ct.length = kyberCtLen ∧ sl.ss0.length = 32 ∧ sl.randSs.length = 32) ∧
  (∀ i < bound, ∃ sl ∈ slots, sl.sIdx = i) ∧
  (slots.map (·.sIdx)).Nodup

private theorem slotsWf_nil : SlotsWf 0 [] :=
  ⟨rfl, (fun _ h => nomatch h), (fun _ h => by omega), List.nodup_nil⟩

private theorem slotsWf_cons {idx : Nat} {acc : List ActiveKemSlot} (h : SlotsWf idx acc)
    {ct ss0 randSs : Bytes} (hCt : ct.length = kyberCtLen) (hSs : ss0.length = 32) (hR : randSs.length = 32) :
    SlotsWf (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc) := by
  have hNotMem : idx ∉ acc.map (·.sIdx) := fun hm => by
    rcases List.mem_map.mp hm with ⟨sl, hsl, hEq⟩; have := (h.2.1 sl hsl).1; omega
  refine ⟨by simp [h.1], fun sl hsl => ?_, fun i hi => ?_, List.nodup_cons.mpr ⟨hNotMem, h.2.2.2⟩⟩
  · rcases List.mem_cons.mp hsl with rfl | hsl'
    · exact ⟨Nat.lt_succ_self _, hCt, hSs, hR⟩
    · have h1 := h.2.1 sl hsl'; exact ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
  · by_cases hEq : i = idx
    · exact ⟨⟨idx, ct, ss0, randSs⟩, List.mem_cons_self, hEq.symm⟩
    · obtain ⟨sl, hsl, he⟩ := h.2.2.1 i (by omega); exact ⟨sl, List.mem_cons_of_mem _ hsl, he⟩

private theorem genNormalSlotsLean_length_le {P : Primitives} {M_send : Nat} {pqPk : Bytes}
    {slots : List ActiveKemSlot} (hs : slots ∈ support (genNormalSlotsLean P M_send pqPk)) :
    slots.length ≤ M_send := by
  suffices ∀ k idx acc out, out ∈ support (genNormalSlotsLean.go P pqPk k idx acc) → out.length ≤ acc.length + k by
    simpa using this M_send 0 [] slots hs
  intro k; induction k with
  | zero => intro _ _ _ h; simp only [genNormalSlotsLean.go, mem_support_pure_iff] at h; subst h; simp
  | succ k ih =>
      intro idx acc out h; simp only [genNormalSlotsLean.go, mem_support_bind_iff] at h
      rcases h with ⟨coins, _, randSs, _, h⟩
      cases hEnc : P.kemEncaps pqPk coins with
      | none => rw [hEnc] at h; have := ih (idx + 1) _ out h; omega
      | some _ => rw [hEnc] at h; have := ih (idx + 1) _ out h; simp only [List.length_cons] at this; omega

private theorem genChalSlotsLean_length_le {P : Primitives} {M_send sStar : Nat}
    {pkStar ctStar ssStar : Bytes} {slots : List ActiveKemSlot}
    (hs : slots ∈ support (genChalSlotsLean P M_send pkStar ctStar ssStar sStar)) :
    slots.length ≤ M_send := by
  suffices ∀ k idx acc out, out ∈ support (genChalSlotsLean.go P pkStar ctStar ssStar sStar k idx acc) →
      out.length ≤ acc.length + k by simpa using this M_send 0 [] slots hs
  intro k; induction k with
  | zero => intro _ _ _ h; simp only [genChalSlotsLean.go, mem_support_pure_iff] at h; subst h; simp
  | succ k ih =>
      intro idx acc out h; simp only [genChalSlotsLean.go] at h
      by_cases hEq : idx = sStar
      · simp only [hEq, ↓reduceIte] at h; have := ih (sStar + 1) _ out h; simp only [List.length_cons] at this; omega
      · simp only [hEq, ↓reduceIte, mem_support_bind_iff] at h; rcases h with ⟨coins, _, randSs, _, h⟩
        cases hEnc : P.kemEncaps pkStar coins with
        | none => rw [hEnc] at h; have := ih (idx + 1) _ out h; omega
        | some _ => rw [hEnc] at h; have := ih (idx + 1) _ out h; simp only [List.length_cons] at this; omega

theorem genNormalSlotsLean_support {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {M_send : Nat} {pqPk : Bytes} (hPk : pqPk.length = kyberPkLen)
    {slots : List ActiveKemSlot} (hs : slots ∈ support (genNormalSlotsLean P M_send pqPk)) :
    slots.length = M_send ∧
    (∀ sl ∈ slots, sl.sIdx < M_send ∧ sl.ct.length = kyberCtLen ∧ sl.ss0.length = 32 ∧ sl.randSs.length = 32) ∧
    (∀ i < M_send, ∃ sl ∈ slots, sl.sIdx = i) ∧
    (slots.map (·.sIdx)).Nodup := by
  have hGo : ∀ k idx acc out, SlotsWf idx acc →
      out ∈ support (genNormalSlotsLean.go P pqPk k idx acc) → SlotsWf (idx + k) out := by
    intro k; induction k with
    | zero => intro _ _ _ hw hout; simp only [genNormalSlotsLean.go, mem_support_pure_iff] at hout; subst hout; exact hw
    | succ k ih =>
        intro idx acc out hw hout; simp only [genNormalSlotsLean.go, mem_support_bind_iff] at hout
        rcases hout with ⟨coins, hC, randSs, hR, hout⟩
        have hSome := hP.kemEncaps_isSome pqPk coins hPk (length_of_mem_support_sampleBytes32 hC)
        cases hEnc : P.kemEncaps pqPk coins with
        | none => simp [hEnc] at hSome
        | some p =>
            rcases p with ⟨ss0, ct⟩; rw [hEnc] at hout
            have hL := hP.kemEncaps_len pqPk coins ss0 ct hEnc
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              ih (idx + 1) _ out (slotsWf_cons hw hL.2 hL.1 (length_of_mem_support_sampleBytes32 hR)) hout
  simpa [SlotsWf] using hGo M_send 0 [] slots slotsWf_nil hs

private theorem sim_encaps_step {C : ChallengerOracle} {σ : Type}
    {Γ : List (Ty pqAtomicSig)} (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (pkE : Expr pqAtomicOps (.prod .nat (.list kemSlotT) :: Γ) (PB 1568))
    (ρ : Env Γ) (pk : Bytes) (idx : Nat) (acc : List ActiveKemSlot) (s₀ : σ)
    (hPk : ∀ randSs coins, (exprRename (fun v => v.succ.succ) pkE).eval
      (.cons (t := PB 32) randSs (.cons (t := PB 32) coins (.cons (t := .prod .nat (.list kemSlotT)) (idx, acc.map ActiveKemSlot.toV) ρ))) = pk) :
    (simulateQ (chalFullImpl P cImpl)
      ((let accV : Var (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) := .zero
        bindV sampBytes32 fun coins => bindV sampBytes32 fun randSs =>
        bindV (qPrim (C := C) .kemEncaps (.pair (exprRename (fun v => HExt.wk v) pkE) (hv coins))) fun enc? =>
        caseOptV (hv enc?) (.ret (.pair (.add (.fst (hv accV)) (.nat 1)) (.snd (hv accV)))) fun p =>
          .ret (.pair (.add (.fst (hv accV)) (.nat 1))
            (.cons (.pair (.fst (hv accV)) (.pair (.snd (hv p)) (.pair (.fst (hv p)) (hv randSs)))) (.snd (hv accV))))).eval
        (.cons (t := .prod .nat (.list kemSlotT)) (idx, acc.map ActiveKemSlot.toV) ρ))).run s₀ =
    ((do let coins ← sampleBytes32; let randSs ← sampleBytes32
         match P.kemEncaps pk coins with
         | none => pure acc
         | some (ss0, ct) => pure (⟨idx, ct, ss0, randSs⟩ :: acc)) >>= fun acc' =>
      pure ((idx + 1, acc'.map ActiveKemSlot.toV), s₀)) := by
  simp only [bindV, caseOptV, Comp.eval, simulateQ_bind, StateT.run_bind]
  rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun coins => ?_)
  rw [sim_sampBytes32 P cImpl]; simp only [bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun randSs => ?_)
  rw [sim_qPrim P cImpl]
  simp only [primImpl, PTag.enc, PTag.dec, hv, Expr.eval, Env.get, HExt.wk, hPk randSs coins, pure_bind]
  cases P.kemEncaps pk coins <;>
    simp [ActiveKemSlot.toV, simulateQ_pure, StateT.run_pure]

private theorem sim_iterM_slots {C : ChallengerOracle} {σ : Type}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (stepDSL : (ℕ × List kemSlotT.denote) → OracleComp (PrimBaseSpec + C.spec) (ℕ × List kemSlotT.denote))
    (stepLean : ℕ → List ActiveKemSlot → ProbComp (List ActiveKemSlot))
    (goLean : ℕ → ℕ → List ActiveKemSlot → ProbComp (List ActiveKemSlot))
    (h0 : ∀ idx acc, goLean 0 idx acc = pure acc)
    (hS : ∀ k idx acc, goLean (k + 1) idx acc = (stepLean idx acc >>= fun acc' => goLean k (idx + 1) acc'))
    (hStep : ∀ idx acc s₀,
      (simulateQ (chalFullImpl P cImpl) (stepDSL (idx, acc.map ActiveKemSlot.toV))).run s₀ =
      (stepLean idx acc >>= fun acc' => pure ((idx + 1, acc'.map ActiveKemSlot.toV), s₀))) :
    ∀ k idx acc s₀,
      (simulateQ (chalFullImpl P cImpl) (ReductionDsl.iterM stepDSL k (idx, acc.map ActiveKemSlot.toV))).run s₀ =
      (goLean k idx acc >>= fun slots => pure ((idx + k, slots.map ActiveKemSlot.toV), s₀)) := by
  intro k; induction k with
  | zero => intro _ _ _; simp [ReductionDsl.iterM, h0, StateT.run_pure]
  | succ k ih =>
      intro idx acc s₀
      rw [ReductionDsl.iterM, hS, simulateQ_bind, StateT.run_bind, hStep, bind_assoc, bind_assoc]
      refine congrArg (stepLean idx acc >>= ·) (funext fun acc' => ?_)
      rw [pure_bind, ih, show idx + 1 + k = idx + (k + 1) by omega]

private abbrev encapsStepLean (P : Primitives) (pk : Bytes) (idx : Nat) (acc : List ActiveKemSlot) :
    ProbComp (List ActiveKemSlot) := do
  let coins ← sampleBytes32; let randSs ← sampleBytes32
  match P.kemEncaps pk coins with | none => pure acc | some (ss0, ct) => pure (⟨idx, ct, ss0, randSs⟩ :: acc)

private theorem sim_genNormalSlotsC {C : ChallengerOracle} {σ : Type}
    {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (M_send : Nat) (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((genNormalSlotsC M_send pqPk).eval ρ)).run s =
      (genNormalSlotsLean P M_send (ρ.get (hExt.wk pqPk)) >>= fun slots =>
        pure (slots.map ActiveKemSlot.toV, s)) := by
  dsimp only [genNormalSlotsC, bindV, Comp.eval, Expr.eval]; rw [simulateQ_bind, StateT.run_bind]
  rw [show (0, ([] : List kemSlotT.denote)) = (0, ([] : List ActiveKemSlot).map ActiveKemSlot.toV) from rfl,
    sim_iterM_slots P cImpl _ (encapsStepLean P (ρ.get (hExt.wk pqPk))) (genNormalSlotsLean.go P (ρ.get (hExt.wk pqPk)))
      (fun _ _ => rfl)
      (fun k idx acc => by simp only [genNormalSlotsLean.go, encapsStepLean, bind_assoc]; refine congrArg (sampleBytes32 >>= ·) (funext fun c => congrArg (sampleBytes32 >>= ·) (funext fun r => by cases P.kemEncaps _ c <;> simp)))
      (fun idx acc s₀ => sim_encaps_step P cImpl (hv pqPk) ρ (ρ.get (hExt.wk pqPk)) idx acc s₀ (fun _ _ => rfl))]
  simp only [genNormalSlotsLean, hv, Expr.eval, HExt.wk, Env.get, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]

private theorem sim_genChalSlotsC {C : ChallengerOracle} {σ : Type}
    {Γ₀ Γ : List (Ty pqAtomicSig)} [hExt : HExt Γ₀ Γ]
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (M_send : Nat) (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32))
    (sStar : Var Γ₀ .nat) (ρ : Env Γ) (s : σ) :
    (simulateQ (chalFullImpl P cImpl) ((genChalSlotsC M_send pkStar ctStar ssStar sStar).eval ρ)).run s =
      (genChalSlotsLean P M_send (ρ.get (hExt.wk pkStar)) (ρ.get (hExt.wk ctStar))
        (ρ.get (hExt.wk ssStar)) (ρ.get (hExt.wk sStar)) >>= fun slots =>
          pure (slots.map ActiveKemSlot.toV, s)) := by
  dsimp only [genChalSlotsC, bindV, Comp.eval, Expr.eval]; rw [simulateQ_bind, StateT.run_bind]
  let stepL (idx : Nat) (acc : List ActiveKemSlot) : ProbComp (List ActiveKemSlot) :=
    if idx = ρ.get (hExt.wk sStar) then pure (⟨idx, ρ.get (hExt.wk ctStar), ρ.get (hExt.wk ssStar), ρ.get (hExt.wk ssStar)⟩ :: acc)
    else encapsStepLean P (ρ.get (hExt.wk pkStar)) idx acc
  rw [show (0, ([] : List kemSlotT.denote)) = (0, ([] : List ActiveKemSlot).map ActiveKemSlot.toV) from rfl,
    sim_iterM_slots P cImpl _ stepL (genChalSlotsLean.go P (ρ.get (hExt.wk pkStar)) (ρ.get (hExt.wk ctStar)) (ρ.get (hExt.wk ssStar)) (ρ.get (hExt.wk sStar)))
      (fun _ _ => rfl)
      (fun k idx acc => by
        dsimp only [genChalSlotsLean.go, stepL, encapsStepLean]; by_cases hEq : idx = ρ.get (hExt.wk sStar)
        · simp [hEq]
        · simp only [hEq, ↓reduceIte, bind_assoc]; refine congrArg (sampleBytes32 >>= ·) (funext fun c => congrArg (sampleBytes32 >>= ·) (funext fun r => by cases P.kemEncaps _ c <;> simp)))
      (fun idx acc s₀ => by
        dsimp only [stepL]; by_cases hEq : idx = ρ.get (hExt.wk sStar)
        · simp [Expr.eval, hv, Env.get, HExt.wk, hEq, ActiveKemSlot.toV, simulateQ_pure, StateT.run_pure]
        · simp only [Expr.eval, hv, Env.get, HExt.wk, hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact sim_encaps_step P cImpl (hv pkStar) ρ (ρ.get (hExt.wk pkStar)) idx acc s₀ (fun _ _ => rfl))]
  simp only [genChalSlotsLean, hv, Expr.eval, HExt.wk, Env.get, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]

/-! ## §4. Clean Lean-Level Challenger Handlers & Adversary Wrappers -/

@[expose] def activeInitiateCore {S : Setup} {σ : Type} (P : Primitives) (isOpk : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (kdfPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (st : ActiveCoreState S) : StateT σ ProbComp (KeyIndResponse × ActiveCoreState S) := do
  let opkModeOk := if isOpk then bu.opkB?.isSome else bu.opkB?.isNone
  let lenOk :=
    (bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == kyberPkLen) &&
    match bu.opkB? with | none => true | some (_, opk) => opk.length == 32
  if !(opkModeOk && lenOk && !st.sessions.any fun s => s.sid == sid) then return (.noneResp, st)
  let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, st)
  let ikBP8 := P.pow8 bu.ikB
  let spkBP8 := P.pow8 bu.spkB
  let opkBP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk
  if !activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8 ikBP8 spkBP8 opkBP8? then
    return (.noneResp, st)
  let sigPkB := activeResolveSigPk st.principals bu.ikB ikBP8
  if !(P.sigVerify sigPkB (encodeEC bu.spkB) bu.spkSig &&
       P.sigVerify sigPkB (encodeKEM bu.pqspkB) bu.pqspkSig) then return (.noneResp, st)
  let ekASk ← StateT.lift sampleBytes32
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
  let dh2 := P.x25519 ekASk bu.ikB
  let dh3 := P.x25519 ekASk bu.spkB
  let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
  let some (kemCt, drKeyReal, prfCache') ← kdfPlug st bu dh1 dh2 dh3 dh4? | return (.noneResp, st)
  let pKeys : ActivePKeys :=
    { ikAP8 := uEntry.ikAPkP8, peerIkP8 := ikBP8, peerSpkP8 := spkBP8, peerOpkP8? := opkBP8?,
      ekAPk := ekAPk, peerPqspk := bu.pqspkB, kemCt := kemCt }
  let drKeyRand ← StateT.lift (match st.respSessions.find? fun r => pKeys == r.pKeys with
    | none => sampleDRKey96 | some r => pure r.drKeyRand)
  let fresh := activeIsHonestUncorrupted st.principals ikBP8
  let (spkHon, opkHon, pqspkHon) :=
    activeCheckBundleProv st.principals st.spkBundles st.opkEntries ikBP8 spkBP8 opkBP8? bu.pqspkB
  let sess : ActiveInitSess S :=
    { sid, fresh, spkHon, opkHon, pqspkHon, tested := false, revealed := false, pKeys, ekASk, drKeyReal, drKeyRand }
  let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1, prfCache := prfCache' }
  let hdr : HandshakeHdr :=
    { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bu.spkId,
      opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
  match activeFindHonestPrin st.principals ikBP8 with
  | none => return (.initUnfreshResp drKeyReal hdr, st')
  | some _ => return (.hdrResp hdr, st')

@[expose] def activeAcceptCore {S : Setup} {σ : Type} (P : Primitives) (isOpk : Bool)
    (sid : SessionId S) (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (decKdfPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry))
    (st : ActiveCoreState S) : StateT σ ProbComp (KeyIndResponse × ActiveCoreState S) := do
  let opkIdOk := if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none
  let hdrOk := (hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
    opkIdOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == kyberCtLen)
  let usedOk :=
    if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
    else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol)
  if !(hdrOk && usedOk) then return (.noneResp, st)
  let ikAP8 := P.pow8 hdr.ikAPk
  if !activeKoskSenderOk st.principals st.advKeysP8 ikAP8 then return (.noneResp, st)
  let some (_, kEntry) := st.principals.find? fun p => p.1 == k.val | return (.noneResp, st)
  let some (_, bEntry) := st.spkBundles.find? fun p => p.1 == (k.val, j.val) | return (.noneResp, st)
  let some oEntry :=
    (if isOpk then
       match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol) with
       | none => none | some (_, o) => if o.consumed then none else some o
     else some ⟨[], [], [], false⟩) | return (.noneResp, st)
  let replayOk := !st.seenTriples.any fun t =>
    t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2
  if !replayOk then return (.noneResp, st)
  if !P.isCanonical hdr.ekAPk then return (.noneResp, st)
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
  let z32 := List.replicate 32 (0 : UInt8)
  let dhOk := (dh1 != z32) && (dh2 != z32) && (dh3 != z32) && dh4?.elim true (fun d4 => d4 != z32)
  if !dhOk then return (.noneResp, st)
  let (dk?, prfCache') ← decKdfPlug st bEntry hdr dh1 dh2 dh3 dh4?
  match dk? with
  | none => return (.noneResp, { st with prfCache := prfCache' })
  | some dk =>
      let opkP8? := if isOpk then some oEntry.opkPkP8 else none
      let pKeys : ActivePKeys :=
        { ikAP8 := ikAP8, peerIkP8 := kEntry.ikAPkP8, peerSpkP8 := bEntry.spkPkP8,
          peerOpkP8? := opkP8?, ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt }
      let drKeyRand ← StateT.lift (match st.sessions.find? fun s => s.pKeys == pKeys with
        | none => sampleDRKey96 | some s => pure s.drKeyRand)
      let senderHon := (activeFindHonestPrin st.principals ikAP8).isSome
      let respEntry : ActiveRespSess S :=
        { sid, senderHon, tested := false, revealed := false, pKeys, drKeyReal := dk, drKeyRand }
      let opks' :=
        if isOpk then
          st.opkEntries.map fun (idx, o) =>
            if idx == (k.val, j.val, ol) then (idx, { o with consumed := true }) else (idx, o)
        else st.opkEntries
      let uOpk' := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK
      let uNoOpk' := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK
      let triple' := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
      let st' := { st with
        opkEntries := opks', respSessions := respEntry :: st.respSessions,
        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
        recvCnt := st.recvCnt + 1, prfCache := prfCache' }
      return (if senderHon then .acceptFreshResp else .drKeyResp dk, st')

@[expose] def activeDispatch {S : Setup} {σ : Type} (P : Primitives)
    (roMode allowRevealDh : Bool)
    (genKem : ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry))
    (q : KeyIndQuery S) (st : ActiveCoreState S) : StateT σ ProbComp (KeyIndResponse × ActiveCoreState S) :=
  match q with
  | .initPrin u => do
      if st.principals.any fun p => p.1 == u.val then return (.noneResp, st)
      let sk ← StateT.lift sampleBytes32
      let ik := P.x25519Base sk
      let p8 := P.pow8 ik
      return (.initPrinResp ik ik, { st with principals := (u.val, ⟨sk, ik, p8, false⟩) :: st.principals })
  | .corruptIK u => do
      match st.principals.find? fun p => p.1 == u.val with
      | none => return (.noneResp, st)
      | some (_, hit) =>
          let prins' := st.principals.map fun (idx, e) =>
            if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
          return (.corrResp hit.secIKA0 hit.secIKA0, { st with principals := prins' })
  | .genSPK u j => do
      if st.spkBundles.any fun p => p.1 == (u.val, j.val) then return (.noneResp, st)
      let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, st)
      let spkSk ← StateT.lift sampleBytes32
      let spkPk := P.x25519Base spkSk
      let spkP8 := P.pow8 spkPk
      let rSpk ← StateT.lift sampleRandom64
      let spkSig := P.sigSign uEntry.secIKA0 (encodeEC spkPk) rSpk
      let (pqPk, pqSk, slots) ← genKem st
      let rPq ← StateT.lift sampleRandom64
      let pqSig := P.sigSign uEntry.secIKA0 (encodeKEM pqPk) rPq
      let bEntry : ActiveSpk :=
        { bIdx := st.spkCnt, spkSk, spkPk, spkPkP8 := spkP8, pqSk, pqPk, revealed := false, revSlots := slots }
      let buOut : PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig,
          opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqPk, pqspkSig := pqSig }
      return (.bundleResp buOut,
        { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles, spkCnt := st.spkCnt + 1 })
  | .genOPK u j o => do
      if st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val) then return (.noneResp, st)
      let sk ← StateT.lift sampleBytes32
      let pk := P.x25519Base sk
      let p8 := P.pow8 pk
      return (.pkResp pk, { st with opkEntries := ((u.val, j.val, o.val), ⟨sk, pk, p8, false⟩) :: st.opkEntries })
  | .initiateOPK u i bu => activeInitiateCore P true (.sendOPK u i) u bu initPlug st
  | .initiateNoOPK u i bu => activeInitiateCore P false (.sendNoOPK u i) u bu initPlug st
  | .acceptOPK k j o hdr => activeAcceptCore P true (.recvOPK k j o) k j o.val hdr decPlug st
  | .acceptNoOPK k j l hdr => activeAcceptCore P false (.recvNoOPK k j l) k j l.val hdr decPlug st
  | .testSession sid => do
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.fresh && !e.tested && !e.revealed then
            let init' := st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s
            return (.drKeyResp (if st.secb then e.drKeyReal else e.drKeyRand), { st with sessions := init' })
          else return (.noneResp, st)
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => return (.noneResp, st)
          | some r =>
              if r.senderHon && !r.tested && !r.revealed then
                let resp' := st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x
                return (.drKeyResp (if st.secb then r.drKeyReal else r.drKeyRand), { st with respSessions := resp' })
              else return (.noneResp, st)
  | .roQuery sec =>
      if roMode then return (.drKeyResp (P.hkdfDerive96 sec), st) else return (.noneResp, st)
  | .revealDhSecrets =>
      if allowRevealDh then
        return (.dhSecretsResp (st.principals.map fun p => p.2.secIKA0)
          (st.spkBundles.map fun p => p.2.spkSk) (st.opkEntries.map fun p => p.2.opkSk)
          (st.sessions.map fun s => s.ekASk), st)
      else return (.noneResp, st)
  | .revealSessionKey sid => do
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.tested then return (.noneResp, st)
          let init' := st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s
          return (.drKeyResp e.drKeyReal, { st with sessions := init' })
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => return (.noneResp, st)
          | some r =>
              if r.tested then return (.noneResp, st)
              let resp' := st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x
              return (.drKeyResp r.drKeyReal, { st with respSessions := resp' })
  | .registerKey sk => do
      if sk.length == 32 then
        let pk := P.x25519Base sk
        return (.pkResp pk, { st with advKeysP8 := P.pow8 pk :: st.advKeysP8 })
      else return (.noneResp, st)
  | .revealSpkSk u j => do
      match st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none => return (.noneResp, st)
      | some (_, hit) =>
          let spks' := st.spkBundles.map fun (idx, b) =>
            if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)
          return (.spkSkResp hit.spkSk, { st with spkBundles := spks' })

abbrev kemInitPlugLean (S : Setup) (P : Primitives) (M_send bStar sStar : Nat) :
    ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) := fun st bu d1 d2 d3 d4? => do
  match st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
  | none =>
      let coins ← StateT.lift sampleBytes32
      match P.kemEncaps bu.pqspkB coins with
      | none => return none
      | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache)
  | some (_, bE) =>
      match bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
      | none => return none
      | some slot =>
          let ss := match activeFirstSlotBelow M_send bE.revSlots bE.bIdx (bStar * M_send + sStar + 1) slot.ct with
            | none => slot.ss0 | some hit => hit.randSs
          return some (slot.ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache)

abbrev kemDecPlugLean (S : Setup) (P : Primitives) (M_send bStar sStar : Nat)
    (skStar ctStar : Bytes) :
    ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes → Option Bytes →
      StateT Unit ProbComp (Option DRKey × List ActivePrfEntry) := fun st bE hdr d1 d2 d3 d4? => do
  match activeFirstSlotBelow M_send bE.revSlots bE.bIdx (bStar * M_send + sStar + 1) hdr.kemCt with
  | some hit => return (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? hit.randSs)), st.prfCache)
  | none =>
      let ss? := if bE.bIdx == bStar then
        if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none else P.kemDecaps skStar hdr.kemCt
      else P.kemDecaps bE.pqSk hdr.kemCt
      match ss? with
      | none => return (none, st.prfCache)
      | some ss => return (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)

@[expose] def activeKemChalStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (pkStar skStar ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : ActiveCoreState S) : ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let genKem : ActiveCoreState S → StateT Unit ProbComp (Bytes × Bytes × List ActiveKemSlot) := fun st' => do
    if st'.spkCnt == bStar then
      let slots ← StateT.lift (genChalSlotsLean P M_send pkStar ctStar ssStar sStar)
      return (pkStar, [], slots)
    else
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  Prod.fst <$> (activeDispatch P roMode allowRevealDh genKem
    (kemInitPlugLean S P M_send bStar sStar) (kemDecPlugLean S P M_send bStar sStar skStar ctStar) q st).run ()

@[expose] def activeKemChalImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (pkStar skStar ctStar ssStar : Bytes) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) +
    ((fun q => StateT.mk fun st =>
        activeKemChalStep P M_send roMode allowRevealDh bStar sStar pkStar skStar ctStar ssStar q st) :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))

@[expose] def activeKemChalRun (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    (bStar sStar : Nat) (bBit : Bool) : ProbComp Bool := do
  let (pkStar, skStar) ← sampleKemKeyGen P
  let rStar ← sampleCoins32
  match P.kemEncaps pkStar rStar with
  | none => $ᵗ Bool
  | some (ss0, ctStar) =>
      let ss1 ← sampleBytes32
      let ssStar := if bBit then ss0 else ss1
      let secb ← $ᵗ Bool
      let (b', finalSt) ←
        (simulateQ (activeKemChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar
          pkStar skStar ctStar ssStar) A.run).run (ActiveCoreState.empty S secb)
      if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

private abbrev prfEvalSlotLean (S : Setup) (P : Primitives) (M_send bStar sStar : Nat)
    (bBit : Bool) (ssChal : Bytes) (st : ActiveCoreState S) (bIdx sMin : Nat) (randSs d1 d2 d3 : Bytes)
    (d4? : Option Bytes) : StateT (List (HkdfPrfQuery × DRKey)) ProbComp (DRKey × List ActivePrfEntry) := do
  let pairIdx := bIdx * M_send + sMin
  let kStar := bStar * M_send + sStar
  if pairIdx < kStar then
    match activeFindPrfCache st.prfCache bIdx sMin (d1, d2, d3, d4?) with
    | some dk => return (dk, st.prfCache)
    | none =>
        let dk ← StateT.lift sampleDRKey96
        return (dk, ((bIdx, sMin), ((d1, d2, d3, d4?), dk)) :: st.prfCache)
  else if pairIdx == kStar then
    let qPrf := dhTupleToPrfQuery (d1, d2, d3, d4?)
    if bBit then return (P.hkdfDerive96 (qPrf.buildIkm ssChal), st.prfCache)
    else
      let cache ← get
      match cache.find? fun (q', _) => q' == qPrf with
      | some (_, dk) => return (dk, st.prfCache)
      | none => let dk ← StateT.lift sampleDRKey96; set ((qPrf, dk) :: cache); return (dk, st.prfCache)
  else return (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? randSs), st.prfCache)

private abbrev prfInitPlugLean (S : Setup) (P : Primitives) (M_send bStar sStar : Nat)
    (bBit : Bool) (ssChal : Bytes) :
    ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
  fun st bu d1 d2 d3 d4? => do
    match st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
    | none =>
        let coins ← StateT.lift sampleBytes32
        match P.kemEncaps bu.pqspkB coins with
        | none => return none
        | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache)
    | some (_, bE) =>
        match bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
        | none => return none
        | some slot =>
            match activeFirstSlot bE.revSlots slot.ct with
            | none => return none
            | some slotMin =>
                let (dk, cache') ← prfEvalSlotLean S P M_send bStar sStar bBit ssChal st bE.bIdx slotMin.sIdx slotMin.randSs d1 d2 d3 d4?
                return some (slot.ct, dk, cache')

private abbrev prfDecPlugLean (S : Setup) (P : Primitives) (M_send bStar sStar : Nat)
    (bBit : Bool) (ssChal : Bytes) :
    ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes → Option Bytes →
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Option DRKey × List ActivePrfEntry) :=
  fun st bE hdr d1 d2 d3 d4? => do
    match activeFirstSlot bE.revSlots hdr.kemCt with
    | none =>
        match P.kemDecaps bE.pqSk hdr.kemCt with
        | none => return (none, st.prfCache)
        | some ss => return (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)
    | some slotMin =>
        let (dk, cache') ← prfEvalSlotLean S P M_send bStar sStar bBit ssChal st bE.bIdx slotMin.sIdx slotMin.randSs d1 d2 d3 d4?
        return (some dk, cache')

@[expose] def activePrfChalStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (bBit : Bool) (ssChal : Bytes)
    (q : KeyIndQuery S) (st : ActiveCoreState S) :
    StateT (List (HkdfPrfQuery × DRKey)) ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let kStar := bStar * M_send + sStar
  let evalSlot (st' : ActiveCoreState S) (bIdx sMin : Nat) (randSs dh1 dh2 dh3 : Bytes)
      (dh4? : Option Bytes) : StateT (List (HkdfPrfQuery × DRKey)) ProbComp (DRKey × List ActivePrfEntry) := do
    let pairIdx := bIdx * M_send + sMin
    if pairIdx < kStar then
      match activeFindPrfCache st'.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
      | some dk => return (dk, st'.prfCache)
      | none =>
          let dk ← StateT.lift sampleDRKey96
          return (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
    else if pairIdx == kStar then
      let qPrf := dhTupleToPrfQuery (dh1, dh2, dh3, dh4?)
      if bBit then return (P.hkdfDerive96 (qPrf.buildIkm ssChal), st'.prfCache)
      else
        let cache ← get
        match cache.find? fun (q', _) => q' == qPrf with
        | some (_, dk) => return (dk, st'.prfCache)
        | none => let dk ← StateT.lift sampleDRKey96; set ((qPrf, dk) :: cache); return (dk, st'.prfCache)
    else return (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs), st'.prfCache)
  let genKem : ActiveCoreState S → StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun _ => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              match activeFirstSlot bE.revSlots slot.ct with
              | none => return none
              | some slotMin =>
                  let (dk, cache') ← evalSlot st' bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
                  return some (slot.ct, dk, cache')
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes → Option Bytes →
      StateT (List (HkdfPrfQuery × DRKey)) ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bE hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlot bE.revSlots hdr.kemCt with
      | none =>
          match P.kemDecaps bE.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
      | some slotMin =>
          let (dk, cache') ← evalSlot st' bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
          return (some dk, cache')
  activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st

@[expose] def activePrfChalImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar sStar : Nat) (bBit : Bool) (ssChal : Bytes) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) ProbComp) +
    ((fun q => StateT.mk fun (st, cCache) => do
        let ((resp, st'), cCache') ←
          (activePrfChalStep P M_send roMode allowRevealDh bStar sStar bBit ssChal q st).run cCache
        return (resp, (st', cCache'))) :
      QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) ProbComp))

@[expose] def activePrfChalRun (S : Setup) (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    (bStar sStar : Nat) (bBit : Bool) : ProbComp Bool := do
  let ssChal ← sampleBytes32
  let secb ← $ᵗ Bool
  let (b', finalSt, _) ←
    (simulateQ (activePrfChalImpl P (activeMSend S b) roMode allowRevealDh bStar sStar bBit ssChal)
      A.run).run (ActiveCoreState.empty S secb, [])
  if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool

@[expose] def dslKemCcaAdv (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) : KemIndCcaAdv where
  run pk ct ss :=
    (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).eval (fun _ => A.run) (pk, ct, ss)
  q_dec := hndlKemDecQueryBudget S b
  q_prim := SignalPqxdh.primQueryBudget S b

@[expose] def dslHkdfPrfAdv (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) : HkdfPrfAdv where
  run := (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval (fun _ => A.run) ()
  q_prf := hndlHkdfPrfQueryBudget S b
  q_prim := SignalPqxdh.primQueryBudget S b

/-! ## §5. `CoreCapInv`, `secb` Preservation, & Unified Step Simulation -/

private structure CoreCapInv (S : Setup) (b : QueryBudget) (st : ActiveCoreState S) (onCnt : Nat) : Prop where
  onLe     : onCnt ≤ activeMOn S b
  prinsLe  : st.principals.length ≤ onCnt
  prinsLt  : ∀ p ∈ st.principals, p.1 < S.N_id
  prinsNd  : (st.principals.map Prod.fst).Nodup
  spksEq   : st.spkBundles.length = st.spkCnt
  spkLeOn  : st.spkCnt ≤ onCnt
  spksLt   : ∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  spksNd   : (st.spkBundles.map Prod.fst).Nodup
  slotsLen : ∀ p ∈ st.spkBundles, p.2.revSlots.length ≤ activeMSend S b
  opksLe   : st.opkEntries.length ≤ onCnt
  opksLt   : ∀ p ∈ st.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk
  opksNd   : (st.opkEntries.map Prod.fst).Nodup
  advLe    : st.advKeysP8.length ≤ onCnt
  sendEq   : st.sessions.length = st.sendCnt
  recvEq   : st.respSessions.length = st.recvCnt
  uOpkLe   : st.usedRecvOPK.length ≤ st.recvCnt
  uNoOpkLe : st.usedRecvNoOPK.length ≤ st.recvCnt
  seenLe   : st.seenTriples.length ≤ st.recvCnt
  srLeOn   : st.sendCnt + st.recvCnt ≤ onCnt
  prfLe    : st.prfCache.length ≤ st.sendCnt + st.recvCnt
  sendLe   : st.sendCnt ≤ activeMSend S b
  recvLe   : st.recvCnt ≤ activeMRecv S b

private theorem nodup_length_le_card {α : Type} [DecidableEq α] {L : List α} {F : Finset α}
    (hNd : L.Nodup) (hSub : ∀ x ∈ L, x ∈ F) : L.length ≤ F.card := by
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hNd).symm
    _ ≤ F.card := Finset.card_le_card fun x hx => hSub x (List.mem_toFinset.mp hx)

private theorem nodup_length_lt_of_not_mem {α : Type} [DecidableEq α] {L : List α} {F : Finset α}
    (hNd : L.Nodup) (hSub : ∀ x ∈ L, x ∈ F) {x : α} (hx : x ∈ F) (hNot : x ∉ L) : L.length < F.card := by
  have h := nodup_length_le_card (L := x :: L) (List.nodup_cons.mpr ⟨hNot, hNd⟩) fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'; exact hx; exact hSub y hy'
  simp only [List.length_cons] at h; omega

private theorem not_mem_fst_of_any_false {α β : Type} [BEq α] [LawfulBEq α] {L : List (α × β)} {k : α}
    (h : (L.any fun p => p.1 == k) = false) : k ∉ L.map Prod.fst := fun hm => by
  rcases List.mem_map.mp hm with ⟨p, hp, hEq⟩
  have : (L.any fun p => p.1 == k) = true := List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
  rw [h] at this; exact Bool.false_ne_true this

private theorem nodup_map_fst_le {α β : Type} [DecidableEq α] {L : List (α × β)} {F : Finset α}
    (hNd : (L.map Prod.fst).Nodup) (hSub : ∀ p ∈ L, p.1 ∈ F) : L.length ≤ F.card := by
  have := nodup_length_le_card (F := F) hNd fun x hx => by rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hSub p hp
  simpa using this

private theorem nodup_map_fst_lt {α β : Type} [DecidableEq α] {L : List (α × β)} {F : Finset α}
    (hNd : (L.map Prod.fst).Nodup) (hSub : ∀ p ∈ L, p.1 ∈ F) {x : α} (hx : x ∈ F) (hNot : x ∉ L.map Prod.fst) :
    L.length < F.card := by
  have := nodup_length_lt_of_not_mem (F := F) hNd
    (fun y hy => by rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩; exact hSub p hp) hx hNot
  simpa using this

private abbrev fSpk (S : Setup) := Finset.range S.N_id ×ˢ Finset.range S.N_recv
private abbrev fOpk (S : Setup) := Finset.range S.N_id ×ˢ (Finset.range S.N_recv ×ˢ Finset.range S.N_opk)

private theorem mem_fSpk {S : Setup} {p : Nat × Nat} (h : p.1 < S.N_id ∧ p.2 < S.N_recv) : p ∈ fSpk S :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩

private theorem mem_fOpk {S : Setup} {p : Nat × Nat × Nat} (h : p.1 < S.N_id ∧ p.2.1 < S.N_recv ∧ p.2.2 < S.N_opk) :
    p ∈ fOpk S :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.2.1, Finset.mem_range.mpr h.2.2⟩⟩

private theorem CoreCapInv.prins_le_MId {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.principals.length ≤ activeMId S b :=
  Nat.le_min.mpr ⟨le_trans h.prinsLe h.onLe, by
    simpa [Finset.card_range] using nodup_map_fst_le (F := Finset.range S.N_id) h.prinsNd fun p hp => Finset.mem_range.mpr (h.prinsLt p hp)⟩

private theorem CoreCapInv.spks_le_MSpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.spkBundles.length ≤ activeMSpk S b :=
  Nat.le_min.mpr ⟨by have := h.spksEq; have := h.spkLeOn; have := h.onLe; omega, by
    simpa [fSpk, Setup.N_spk_tot, Finset.card_product, Finset.card_range] using
      nodup_map_fst_le (F := fSpk S) h.spksNd fun p hp => mem_fSpk (h.spksLt p hp)⟩

private theorem CoreCapInv.opks_le_MOpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.opkEntries.length ≤ activeMOpk S b :=
  Nat.le_min.mpr ⟨le_trans h.opksLe h.onLe, by
    simpa [fOpk, Setup.N_opk_tot, Setup.N_spk_tot, Finset.card_product, Finset.card_range, Nat.mul_assoc] using
      nodup_map_fst_le (F := fOpk S) h.opksNd fun p hp => mem_fOpk (h.opksLt p hp)⟩

private theorem CoreCapInv.prins_lt_MId {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (u : Fin S.N_id) (hNot : u.val ∉ st.principals.map Prod.fst) : st.principals.length < activeMId S b :=
  Nat.lt_min.mpr ⟨lt_of_le_of_lt h.prinsLe hOn, by
    simpa [Finset.card_range] using nodup_map_fst_lt (F := Finset.range S.N_id) h.prinsNd
      (fun p hp => Finset.mem_range.mpr (h.prinsLt p hp)) (Finset.mem_range.mpr u.isLt) hNot⟩

private theorem CoreCapInv.spks_lt_MSpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hNot : (u.val, j.val) ∉ st.spkBundles.map Prod.fst) :
    st.spkCnt < activeMSpk S b :=
  Nat.lt_min.mpr ⟨lt_of_le_of_lt h.spkLeOn hOn, by
    rw [← h.spksEq]; simpa [fSpk, Setup.N_spk_tot, Finset.card_product, Finset.card_range] using
      nodup_map_fst_lt (F := fSpk S) h.spksNd (fun p hp => mem_fSpk (h.spksLt p hp)) (mem_fSpk ⟨u.isLt, j.isLt⟩) hNot⟩

private theorem CoreCapInv.opks_lt_MOpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hNot : (u.val, j.val, o.val) ∉ st.opkEntries.map Prod.fst) : st.opkEntries.length < activeMOpk S b :=
  Nat.lt_min.mpr ⟨lt_of_le_of_lt h.opksLe hOn, by
    simpa [fOpk, Setup.N_opk_tot, Setup.N_spk_tot, Finset.card_product, Finset.card_range, Nat.mul_assoc] using
      nodup_map_fst_lt (F := fOpk S) h.opksNd (fun p hp => mem_fOpk (h.opksLt p hp)) (mem_fOpk ⟨u.isLt, j.isLt, o.isLt⟩) hNot⟩

private theorem list_map_upd_prop {α β : Type} [BEq α] {L : List (α × β)} {P : α → Prop}
    (hP : ∀ p ∈ L, P p.1) (k : α) (upd : β → β) :
    ∀ p ∈ L.map (fun (idx, e) => if idx == k then (idx, upd e) else (idx, e)), P p.1 := fun p hp => by
  rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hM, rfl⟩
  have h0 := hP (idx, e) hM; dsimp only; cases idx == k <;> exact h0

private theorem CoreCapInv.prf_le_MSess {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) : st.prfCache.length ≤ activeMSess S b := by
  refine Nat.le_min.mpr ⟨le_trans h.prfLe (le_trans h.srLeOn h.onLe), ?_⟩
  have := le_trans h.sendLe (Nat.min_le_right _ _); have := le_trans h.recvLe (Nat.min_le_right _ _)
  have := h.prfLe; unfold Setup.N_sess_tot; omega

private theorem CoreCapInv.empty (S : Setup) (b : QueryBudget) (secb : Bool) :
    CoreCapInv S b (ActiveCoreState.empty S secb) 0 where
  onLe := Nat.zero_le _; prinsLe := le_rfl; prinsLt _ h := nomatch h; prinsNd := List.nodup_nil
  spksEq := rfl; spkLeOn := le_rfl; spksLt _ h := nomatch h; spksNd := List.nodup_nil; slotsLen _ h := nomatch h
  opksLe := le_rfl; opksLt _ h := nomatch h; opksNd := List.nodup_nil; advLe := le_rfl
  sendEq := rfl; recvEq := rfl; uOpkLe := le_rfl; uNoOpkLe := le_rfl; seenLe := le_rfl
  srLeOn := le_rfl; prfLe := le_rfl; sendLe := Nat.zero_le _; recvLe := Nat.zero_le _

private theorem CoreCapInv.incOn {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b) :
    CoreCapInv S b st (onCnt + 1) :=
  { h with onLe := hOn, prinsLe := Nat.le_succ_of_le h.prinsLe,
           spkLeOn := Nat.le_succ_of_le h.spkLeOn, opksLe := Nat.le_succ_of_le h.opksLe,
           advLe := Nat.le_succ_of_le h.advLe, srLeOn := Nat.le_succ_of_le h.srLeOn }

private theorem CoreCapInv.addPrin {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (u : Fin S.N_id) (hNot : u.val ∉ st.principals.map Prod.fst) (e : ActivePrin) :
    CoreCapInv S b { st with principals := (u.val, e) :: st.principals } (onCnt + 1) :=
  { h.incOn hOn with
    prinsLe := Nat.succ_le_succ h.prinsLe,
    prinsLt := fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ u.isLt) (h.prinsLt p),
    prinsNd := List.nodup_cons.mpr ⟨hNot, h.prinsNd⟩ }

private theorem CoreCapInv.mapPrins {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (k : Nat) (upd : ActivePrin → ActivePrin) :
    CoreCapInv S b { st with principals := st.principals.map fun (idx, e) =>
      if idx == k then (idx, upd e) else (idx, e) } (onCnt + 1) :=
  { h.incOn hOn with
    prinsLe := by simp only [List.length_map]; exact Nat.le_succ_of_le h.prinsLe,
    prinsLt := list_map_upd_prop (P := fun x => x < S.N_id) h.prinsLt k upd,
    prinsNd := list_map_fst_update st.principals k upd ▸ h.prinsNd }

private theorem CoreCapInv.addSpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hNot : (u.val, j.val) ∉ st.spkBundles.map Prod.fst)
    (e : ActiveSpk) (hSLen : e.revSlots.length ≤ activeMSend S b) :
    CoreCapInv S b { st with spkBundles := ((u.val, j.val), e) :: st.spkBundles, spkCnt := st.spkCnt + 1 } (onCnt + 1) :=
  { h.incOn hOn with
    spksEq := congrArg Nat.succ h.spksEq, spkLeOn := Nat.succ_le_succ h.spkLeOn,
    spksLt := fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ ⟨u.isLt, j.isLt⟩) (h.spksLt p),
    spksNd := List.nodup_cons.mpr ⟨hNot, h.spksNd⟩,
    slotsLen := fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ hSLen) (h.slotsLen p) }

private theorem CoreCapInv.mapSpks {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (k : Nat × Nat) (upd : ActiveSpk → ActiveSpk) (hUpd : ∀ e, (upd e).revSlots = e.revSlots) :
    CoreCapInv S b { st with spkBundles := st.spkBundles.map fun (idx, e) =>
      if idx == k then (idx, upd e) else (idx, e) } (onCnt + 1) :=
  { h.incOn hOn with
    spksEq := by simp only [List.length_map, h.spksEq],
    spksLt := list_map_upd_prop (P := fun x => x.1 < S.N_id ∧ x.2 < S.N_recv) h.spksLt k upd,
    spksNd := list_map_fst_update st.spkBundles k upd ▸ h.spksNd,
    slotsLen := fun p hp => by
      rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hM, rfl⟩
      have h0 := h.slotsLen (idx, e) hM; dsimp only; cases idx == k <;> simpa [hUpd] using h0 }

private theorem CoreCapInv.addOpk {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hNot : (u.val, j.val, o.val) ∉ st.opkEntries.map Prod.fst) (e : ActiveOpk) :
    CoreCapInv S b { st with opkEntries := ((u.val, j.val, o.val), e) :: st.opkEntries } (onCnt + 1) :=
  { h.incOn hOn with
    opksLe := Nat.succ_le_succ h.opksLe,
    opksLt := fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ ⟨u.isLt, j.isLt, o.isLt⟩) (h.opksLt p),
    opksNd := List.nodup_cons.mpr ⟨hNot, h.opksNd⟩ }

private theorem CoreCapInv.addAdv {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b) (pk : Bytes) :
    CoreCapInv S b { st with advKeysP8 := pk :: st.advKeysP8 } (onCnt + 1) :=
  { h.incOn hOn with advLe := Nat.succ_le_succ h.advLe }

private theorem CoreCapInv.addInit {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (hSend : st.sendCnt < activeMSend S b) (sess : ActiveInitSess S)
    (prf' : List ActivePrfEntry) (hPrf : prf'.length ≤ st.prfCache.length + 1) :
    CoreCapInv S b { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1, prfCache := prf' } (onCnt + 1) :=
  { h.incOn hOn with
    sendEq := congrArg Nat.succ h.sendEq,
    srLeOn := by dsimp only; have := h.srLeOn; omega,
    prfLe := by dsimp only; have := h.prfLe; omega, sendLe := hSend }

private theorem CoreCapInv.setPrf {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (prf' : List ActivePrfEntry) (hPrf : prf'.length ≤ st.prfCache.length) :
    CoreCapInv S b { st with prfCache := prf' } (onCnt + 1) :=
  { h.incOn hOn with prfLe := le_trans hPrf h.prfLe }

private theorem CoreCapInv.addResp {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (hRecv : st.recvCnt < activeMRecv S b) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat)
    (respEntry : ActiveRespSess S) (tr : Nat × UInt32 × UInt32 × Bytes)
    (prf' : List ActivePrfEntry) (hPrf : prf'.length ≤ st.prfCache.length + 1) :
    CoreCapInv S b { st with
      opkEntries := if isOpk then st.opkEntries.map fun (idx, o) =>
        if idx == (k.val, j.val, ol) then (idx, { o with consumed := true }) else (idx, o) else st.opkEntries,
      respSessions := respEntry :: st.respSessions,
      usedRecvOPK := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK,
      usedRecvNoOPK := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK,
      seenTriples := tr :: st.seenTriples, recvCnt := st.recvCnt + 1, prfCache := prf' } (onCnt + 1) :=
  { h.incOn hOn with
    opksLe := by cases isOpk <;> simp [Nat.le_succ_of_le h.opksLe],
    opksLt := by
      cases isOpk
      · exact h.opksLt
      · exact list_map_upd_prop (P := fun x => x.1 < S.N_id ∧ x.2.1 < S.N_recv ∧ x.2.2 < S.N_opk)
          h.opksLt (k.val, j.val, ol) (fun o => { o with consumed := true }),
    opksNd := by
      cases isOpk
      · exact h.opksNd
      · exact list_map_fst_update st.opkEntries (k.val, j.val, ol) (fun o => { o with consumed := true }) ▸ h.opksNd,
    recvEq := congrArg Nat.succ h.recvEq,
    uOpkLe := by cases isOpk <;> simp [Nat.succ_le_succ h.uOpkLe, Nat.le_succ_of_le h.uOpkLe],
    uNoOpkLe := by cases isOpk <;> simp [Nat.succ_le_succ h.uNoOpkLe, Nat.le_succ_of_le h.uNoOpkLe],
    seenLe := Nat.succ_le_succ h.seenLe,
    srLeOn := by dsimp only; have := h.srLeOn; omega,
    prfLe := by dsimp only; have := h.prfLe; omega, recvLe := hRecv }

private theorem CoreCapInv.mapSess {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (f : ActiveInitSess S → ActiveInitSess S) :
    CoreCapInv S b { st with sessions := st.sessions.map f } (onCnt + 1) :=
  { h.incOn hOn with sendEq := by simp only [List.length_map, h.sendEq] }

private theorem CoreCapInv.mapResp {S : Setup} {b : QueryBudget} {st : ActiveCoreState S}
    {onCnt : Nat} (h : CoreCapInv S b st onCnt) (hOn : onCnt < activeMOn S b)
    (f : ActiveRespSess S → ActiveRespSess S) :
    CoreCapInv S b { st with respSessions := st.respSessions.map f } (onCnt + 1) :=
  { h.incOn hOn with recvEq := by simp only [List.length_map, h.recvEq] }

theorem evalDistEq_sampleIndex_prod {α : Type} {M1 M2 : Nat} (h1 : 0 < M1) (h2 : 0 < M2)
    (f : Nat → Nat → ProbComp α) :
    (do let bStar ← sampleIndex M1; let sStar ← sampleIndex M2; f bStar sStar) =ᵈ
    (letI : NeZero (M1 * M2) := ⟨Nat.ne_of_gt (Nat.mul_pos h1 h2)⟩
     do let k ← sampleFin (M1 * M2); f (k.val / M2) (k.val % M2)) := by
  have : NeZero M1 := ⟨Nat.ne_of_gt h1⟩; have : NeZero M2 := ⟨Nat.ne_of_gt h2⟩
  have : NeZero (M1 * M2) := ⟨Nat.ne_of_gt (Nat.mul_pos h1 h2)⟩
  let : MeasurableSpace α := ⊤; let : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  apply EvalDistEq.of_evalDist_eq; ext s hs
  have hUnif : ∀ (N : Nat) [NeZero N] (g : Fin N → ProbComp α),
      𝒟[($ᵗ Fin N : ProbComp (Fin N)) >>= g] s = ∑ x : Fin N, (N : ℝ≥0∞)⁻¹ * 𝒟[g x] s := fun N _ g => by
    rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      MeasureTheory.lintegral_fintype]; congr 1; funext x; simp [Fintype.card_fin, mul_comm]
  simp only [sampleIndex, sampleFin, h1, h2, ↓reduceDIte, bind_assoc, pure_bind, hUnif, Finset.mul_sum]
  rw [← Finset.sum_product']
  let e : Fin M1 × Fin M2 ≃ Fin (M1 * M2) :=
    { toFun := fun p => ⟨p.1.val * M2 + p.2.val, by
        have := p.1.isLt; have := p.2.isLt
        calc p.1.val * M2 + p.2.val < p.1.val * M2 + M2 := Nat.add_lt_add_left ‹_› _
          _ = (p.1.val + 1) * M2 := by ring
          _ ≤ M1 * M2 := Nat.mul_le_mul_right M2 ‹_›⟩
      invFun := fun k => (⟨k.val / M2, Nat.div_lt_of_lt_mul (Nat.mul_comm M1 M2 ▸ k.isLt)⟩, ⟨k.val % M2, Nat.mod_lt _ h2⟩)
      left_inv := fun ⟨_, x⟩ => Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt x.isLt, Nat.add_zero]))
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]))
      right_inv := fun _ => Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]) }
  refine Fintype.sum_equiv e _ _ fun ⟨b, x⟩ => ?_
  have hL := e.left_inv (b, x)
  have hDiv : (e (b, x)).val / M2 = b.val := congrArg (fun p => p.1.val) hL
  have hMod : (e (b, x)).val % M2 = x.val := congrArg (fun p => p.2.val) hL
  rw [hDiv, hMod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne M1))) (Or.inl (ENNReal.natCast_ne_top M1))]
  ring

theorem activeDispatch_preserves_secb {S : Setup} {σ : Type} {P : Primitives}
    {roMode allowRevealDh : Bool}
    {genKem : ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot)}
    {initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))}
    {decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry)}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {s₀ : σ}
    {res : (KeyIndResponse × ActiveCoreState S) × σ}
    (h : res ∈ support ((activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st).run s₀)) :
    res.1.2.secb = st.secb := by
  cases q <;> (
    dsimp only [activeDispatch, activeInitiateCore, activeAcceptCore] at h
    repeat first
      | (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h])
      | (simp only [StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at h; rcases h with ⟨⟨_, _⟩, _, h⟩)
      | split at h)

private abbrev DArm {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (S : Setup) (σT qT R : Ty pqAtomicSig) := Comp pqAtomicOps I [qT, σT, keyIndQT S] R

private theorem dispatchKeyIndQ_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {σT R : Ty pqAtomicSig}
    (a1 : DArm I S σT (FinT S.N_id) R) (a2 : DArm I S σT (FinT S.N_id) R)
    (a3 : DArm I S σT (.prod (FinT S.N_id) (FinT S.N_recv)) R)
    (a4 : DArm I S σT (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) R)
    (a5 : DArm I S σT (.prod (FinT S.N_id) (.prod (FinT S.N_send_opk) bundleT)) R)
    (a6 : DArm I S σT (.prod (FinT S.N_id) (.prod (FinT S.N_send_no_opk) bundleT)) R)
    (a7 : DArm I S σT (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_opk) hdrT))) R)
    (a8 : DArm I S σT (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_no_opk) hdrT))) R)
    (a9 : DArm I S σT (sidT S) R) (a10 : DArm I S σT (PB 192) R)
    (a11 : DArm I S σT .unit R) (a12 : DArm I S σT (sidT S) R)
    (a13 : DArm I S σT (PB 32) R) (a14 : DArm I S σT (.prod (FinT S.N_id) (FinT S.N_recv)) R)
    (s : σT.denote) (q : KeyIndQuery S) :
    let ρ : Env [σT, keyIndQT S] := .cons s (.cons (keyIndQenc q) .nil)
    (dispatchKeyIndQ S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval ρ =
      match q with
      | .initPrin u => a1.eval (.cons u ρ) | .corruptIK u => a2.eval (.cons u ρ)
      | .genSPK u j => a3.eval (.cons (u, j) ρ) | .genOPK u j o => a4.eval (.cons (u, (j, o)) ρ)
      | .initiateOPK u i bu => a5.eval (.cons (u, (i, bundleV bu)) ρ)
      | .initiateNoOPK u i bu => a6.eval (.cons (u, (i, bundleV bu)) ρ)
      | .acceptOPK k j o hdr => a7.eval (.cons (k, (j, (o, hdrV hdr))) ρ)
      | .acceptNoOPK k j l hdr => a8.eval (.cons (k, (j, (l, hdrV hdr))) ρ)
      | .testSession sid => a9.eval (.cons (sidV sid) ρ) | .roQuery sec => a10.eval (.cons sec ρ)
      | .revealDhSecrets => a11.eval (.cons () ρ) | .revealSessionKey sid => a12.eval (.cons (sidV sid) ρ)
      | .registerKey sk => a13.eval (.cons sk ρ) | .revealSpkSk u j => a14.eval (.cons (u, j) ρ) := by
  have hWk : ∀ {Γ' : List (Ty pqAtomicSig)} {A B R' : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I (A :: Γ') R') (x : A.denote) (y : B.denote) (ρ' : Env Γ'),
      (compRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1 c).eval
        (.cons x (.cons y ρ')) = c.eval (.cons x ρ') := fun c x y ρ' =>
    compRename_eval c _ (.cons x ρ') (.cons x (.cons y ρ')) fun v => by cases v <;> rfl
  cases q <;> simp only [dispatchKeyIndQ, keyIndQenc, Comp.eval, Expr.eval, Env.get, Expr.v0, hWk]

private theorem envGet_succ {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem expr_eval_ite_bool {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Bool) (e1 e2 : Expr pqAtomicOps Γ t) (ρ : Env Γ) :
    (if c then e1 else e2).eval ρ = if c then e1.eval ρ else e2.eval ρ := by cases c <;> rfl

private theorem eval_caseOpt_opkLookup {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (.prod (.prod .nat (.prod .nat .nat)) opkEntryT))) (ρ : Env Γ) :
    (Expr.caseOpt e .none (.ite (oeCons (.snd (.var .zero))) .none (.some (.snd (.var .zero))))).eval ρ =
      (e.eval ρ).bind fun p => if p.2.2.2.2 then none else some p.2 := by
  simp only [Expr.eval, Env.get, oeCons]; cases e.eval ρ <;> rfl

private abbrev InitPlugDSL (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : List (Ty pqAtomicSig)},
    Var Δ (hndlStateT S) → Var Δ bundleT → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) →
    Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))

private abbrev DecPlugDSL (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : List (Ty pqAtomicSig)},
    Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT → Var Δ (PB 32) → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))

private abbrev InitPlugLean (S : Setup) (σ : Type) :=
  ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
    StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))

private abbrev DecPlugLean (S : Setup) (σ : Type) :=
  ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes → Option Bytes →
    StateT σ ProbComp (Option DRKey × List ActivePrfEntry)

/-- Bundled fixed parameters for single-step DSL vs Lean simulation. -/
private structure StepCtx (C : ChallengerOracle) (σ : Type) where
  S : Setup
  P : Primitives
  b : QueryBudget
  cImpl : QueryImpl C.spec (StateT σ ProbComp)
  bStar : Nat
  sStar : Nat
  chalIn : Bytes × Bytes × Bytes

private abbrev ContSim {C : ChallengerOracle} {σ α : Type} (X : StepCtx C σ)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt dOn dSend dRecv : Nat)
    (contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α) : Prop :=
  ∀ resp st' rem' s₁, CoreCapInv X.S X.b st' (onCnt + dOn) →
    st'.sendCnt ≤ st.sendCnt + dSend → st'.recvCnt ≤ st.recvCnt + dRecv → remChal - decAmt ≤ rem' →
    contDSL resp (st'.toV X.bStar X.sStar X.chalIn (onCnt + dOn) rem') s₁ = contLean resp st' s₁

private abbrev GenKemSim {C : ChallengerOracle} {σ : Type} (X : StepCtx C σ) (embedChal : Bool)
    (st : ActiveCoreState X.S) (s₀ : σ)
    (genKemLean : ActiveCoreState X.S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot)) : Prop :=
  (if embedChal && decide (st.spkCnt = X.bStar) then
     genChalSlotsLean X.P (activeMSend X.S X.b) X.chalIn.1 X.chalIn.2.1 X.chalIn.2.2 X.sStar >>= fun slots =>
       pure ((X.chalIn.1, ([], slots.map ActiveKemSlot.toV)), s₀)
   else
     sampleKemKeyGen X.P >>= fun kp => genNormalSlotsLean X.P (activeMSend X.S X.b) kp.1 >>= fun slots =>
       pure ((kp.1, (kp.2, slots.map ActiveKemSlot.toV)), s₀)) =
  ((genKemLean st).run s₀ >>= fun ((pqPk, pqSk, slots), s₁) => pure ((pqPk, (pqSk, slots.map ActiveKemSlot.toV)), s₁))

private abbrev InitPlugSim {C : ChallengerOracle} {σ : Type} (X : StepCtx C σ)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (initPlugDSL : InitPlugDSL C X.S) (initPlugLean : InitPlugLean X.S σ) (α : Type) : Prop :=
  ∀ {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
    (stv : Var Δ (hndlStateT X.S)) (buv : Var Δ bundleT)
    (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
    (bu : PreKeyBundleInput) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
    (fD : Option (Bytes × drKeyT.denote × Nat × List prfCacheEntryT.denote) × σ → ProbComp α)
    (fL : Option (Bytes × DRKey × List ActivePrfEntry) × σ → ProbComp α),
    ρ.get stv = st.toV X.bStar X.sStar X.chalIn onCnt remChal → ρ.get buv = bundleV bu →
    ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
    (∀ res rem' s₁, remChal - decAmt ≤ rem' →
      (∀ ct dk c', res = some (ct, dk, c') → c'.length ≤ st.prfCache.length + 1) →
      fD (res.map fun (ct, dk, c') => (ct, (drKeyV dk, (rem', c'.map activePrfEntryToV))), s₁) = fL (res, s₁)) →
    ((simulateQ (chalFullImpl X.P X.cImpl) ((initPlugDSL stv buv d1v d2v d3v d4v).eval ρ)).run s₀ >>= fD) =
      ((initPlugLean st bu d1 d2 d3 d4?).run s₀ >>= fL)

private abbrev DecPlugSim {C : ChallengerOracle} {σ : Type} (X : StepCtx C σ)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (decPlugDSL : DecPlugDSL C X.S) (decPlugLean : DecPlugLean X.S σ) (α : Type) : Prop :=
  ∀ {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
    (stv : Var Δ (hndlStateT X.S)) (bEv : Var Δ spkEntryT) (hv_ : Var Δ hdrT)
    (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
    (bE : ActiveSpk) (hdr : HandshakeHdr) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
    (fD : (Option drKeyT.denote × Nat × List prfCacheEntryT.denote) × σ → ProbComp α)
    (fL : (Option DRKey × List ActivePrfEntry) × σ → ProbComp α),
    ρ.get stv = st.toV X.bStar X.sStar X.chalIn onCnt remChal → ρ.get bEv = bE.toV → ρ.get hv_ = hdrV hdr →
    ρ.get d1v = d1 → ρ.get d2v = d2 → ρ.get d3v = d3 → ρ.get d4v = d4? →
    bE.revSlots.length ≤ activeMSend X.S X.b →
    (∀ res rem' s₁, remChal - decAmt ≤ rem' →
      (res.1 = none → res.2.length ≤ st.prfCache.length) →
      (∀ dk, res.1 = some dk → res.2.length ≤ st.prfCache.length + 1) →
      fD ((res.1.map drKeyV, (rem', res.2.map activePrfEntryToV)), s₁) = fL (res, s₁)) →
    ((simulateQ (chalFullImpl X.P X.cImpl) ((decPlugDSL stv bEv hv_ d1v d2v d3v d4v).eval ρ)).run s₀ >>= fD) =
      ((decPlugLean st bE hdr d1 d2 d3 d4?).run s₀ >>= fL)

local macro "st_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Expr.eval, Env.get, mkState, keyIndRdec, stKeys, stSess, stReplay, stCtrl,
    stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess, stUsedOpk, stUsedNoOpk,
    stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs, stPrfCache, stOnCnt, stSpkCnt,
    stSendCnt, stRecvCnt, stRemChal, ActiveCoreState.toV, simulateQ_pure, StateT.run_pure,
    pure_bind, $ts,*])

local macro "rnone_exit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Expr.eval, Env.get, rNone, incOnState, incOnCtrl, stKeys, stSess, stReplay,
    stCtrl, stSecb, stBStar, stSStar, stChalIn, stCtrs, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt,
    stRemChal, stPrfCache, ActiveCoreState.toV, keyIndRdec, simulateQ_pure, StateT.run_pure,
    pure_bind, $ts,*])

local macro "arm_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [activeDispatch, guardOnline, hv, HExt.wk, Comp.eval, Expr.eval, Env.get,
    stOnCnt, stCtrs, stCtrl, ActiveCoreState.toV, decide_true, ↓reduceIte, $ts,*])

local macro "qprim_step" x:term "," "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (rw [sim_qPrim ($x).P ($x).cImpl]
             simp only [primImpl, PTag.enc, PTag.dec, Expr.eval, Env.get, pure_bind, $ts,*]))

private theorem envGet_zero {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem sim_rnone_ret {C : ChallengerOracle} {σ α : Type} {Γ : List (Ty pqAtomicSig)}
    (X : StepCtx C σ) {st : ActiveCoreState X.S} {onCnt remChal : Nat} {s₀ : σ}
    {ρ : Env Γ} {stE : Expr pqAtomicOps Γ (hndlStateT X.S)}
    (hSt : stE.eval ρ = st.toV X.bStar X.sStar X.chalIn onCnt remChal)
    {contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α}
    {contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α}
    (hC : contDSL .noneResp (st.toV X.bStar X.sStar X.chalIn (onCnt + 1) remChal) s₀ =
          contLean .noneResp st s₀) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
      ((Comp.ret (I := pqAuthChalIface C) (.pair rNone (incOnState stE))).eval ρ)).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    contLean .noneResp st s₀ := by
  simp only [Comp.eval, simulateQ_pure, StateT.run_pure, pure_bind, rNone, keyIndRdec, incOnState,
    incOnCtrl, stReplay, stCtrl, Expr.eval, hSt, ActiveCoreState.toV]
  exact hC

private theorem sim_qPrim_bind {C : ChallengerOracle} {σ α : Type} {Γ : List (Ty pqAtomicSig)}
    (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (t : PTag) {e : Expr pqAtomicOps Γ t.dom} {ρ : Env Γ} (x : t.dom.denote) (hx : e.eval ρ = x)
    {r : SignalPqxdh.primSpec.Range (t.enc x)} (hr : primImpl P (t.enc x) = pure r)
    (y : t.cod.denote) (hy : t.dec x r = y)
    (s : σ) (k : t.cod.denote × σ → ProbComp α) :
    ((simulateQ (chalFullImpl P cImpl) ((qPrim t e).eval ρ)).run s >>= k) = k (y, s) := by
  rw [sim_qPrim P cImpl, hx, hr, bind_assoc]; simp only [pure_bind, hy]

private theorem sim_bind_qPrim {C : ChallengerOracle} {σ α : Type} {Γ : List (Ty pqAtomicSig)}
    (X : StepCtx C σ) (t : PTag) {e : Expr pqAtomicOps Γ t.dom}
    {f : Var (t.cod :: Γ) t.cod → Comp pqAtomicOps (pqAuthChalIface C) (t.cod :: Γ) (.prod keyIndRT (hndlStateT X.S))}
    {ρ : Env Γ} (x : t.dom.denote) (hx : e.eval ρ = x)
    {r : SignalPqxdh.primSpec.Range (t.enc x)} (hr : primImpl X.P (t.enc x) = pure r)
    (y : t.cod.denote) (hy : t.dec x r = y) (s : σ)
    {contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α} {rhs : ProbComp α}
    (hk : ((simulateQ (chalFullImpl X.P X.cImpl) ((f .zero).eval (.cons y ρ))).run s >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) = rhs) :
    ((simulateQ (chalFullImpl X.P X.cImpl) ((bindV (qPrim t e) f).eval ρ)).run s >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) = rhs := by
  rw [bindV, Comp.eval, simulateQ_bind, StateT.run_bind, bind_assoc]
  exact (sim_qPrim_bind X.P X.cImpl t x hx hr y hy s _).trans hk

private theorem sim_ite_guard {C : ChallengerOracle} {σ α : Type} {Γ : List (Ty pqAtomicSig)}
    (X : StepCtx C σ) {st : ActiveCoreState X.S} {s₀ : σ}
    {b : Expr pqAtomicOps Γ .bool}
    {cT cF : Comp pqAtomicOps (pqAuthChalIface C) Γ (.prod keyIndRT (hndlStateT X.S))}
    {ρ : Env Γ} (cond : Bool) {mT : StateT σ ProbComp (KeyIndResponse × ActiveCoreState X.S)}
    {contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α}
    {contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α}
    (hb : b.eval ρ = cond)
    (hF : ((simulateQ (chalFullImpl X.P X.cImpl) (cF.eval ρ)).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) = contLean .noneResp st s₀)
    (hT : cond = true → ((simulateQ (chalFullImpl X.P X.cImpl) (cT.eval ρ)).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
      (mT.run s₀ >>= fun ((r, st'), s₁) => contLean r st' s₁)) :
    ((simulateQ (chalFullImpl X.P X.cImpl) ((Comp.ite b cT cF).eval ρ)).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    (((if !cond then pure (.noneResp, st) else mT) : StateT σ ProbComp _).run s₀ >>=
      fun ((r, st'), s₁) => contLean r st' s₁) := by
  cases cond with
  | false => simpa [Comp.eval, hb, StateT.run_pure, pure_bind] using hF
  | true => simpa [Comp.eval, hb] using hT rfl

private theorem sim_caseOpt_guard {C : ChallengerOracle} {σ α β : Type} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (X : StepCtx C σ) {st : ActiveCoreState X.S} {s₀ : σ}
    {e : Expr pqAtomicOps Γ (.opt t)}
    {cN : Comp pqAtomicOps (pqAuthChalIface C) Γ (.prod keyIndRT (hndlStateT X.S))}
    {cS : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) (.prod keyIndRT (hndlStateT X.S))}
    {ρ : Env Γ} (opt : Option β) (toV : β → t.denote)
    {m : StateT σ ProbComp (KeyIndResponse × ActiveCoreState X.S)}
    {contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α}
    {contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α}
    (he : e.eval ρ = opt.map toV) (hMNone : opt = none → m = pure (.noneResp, st))
    (hN : ((simulateQ (chalFullImpl X.P X.cImpl) (cN.eval ρ)).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) = contLean .noneResp st s₀)
    (hS : ∀ x, opt = some x → ((simulateQ (chalFullImpl X.P X.cImpl) ((cS .zero).eval (.cons (toV x) ρ))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
      (m.run s₀ >>= fun ((r, st'), s₁) => contLean r st' s₁)) :
    ((simulateQ (chalFullImpl X.P X.cImpl) ((caseOptV e cN cS).eval ρ)).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    (m.run s₀ >>= fun ((r, st'), s₁) => contLean r st' s₁) := by
  cases h : opt with
  | none => rw [hMNone h]; simpa [caseOptV, Comp.eval, he, h, StateT.run_pure, pure_bind] using hN
  | some x => simpa [caseOptV, Comp.eval, he, h] using hS x h

private theorem bind_eq_of_eq {α β : Type} {m₁ m₂ : ProbComp α} {f₁ f₂ : α → ProbComp β}
    (hm : m₁ = m₂) (hf : ∀ x, f₁ x = f₂ x) : (m₁ >>= f₁) = (m₂ >>= f₂) := by
  rw [hm, funext hf]

private theorem list_take_map_find? {α β : Type} {M : Nat} {L : List α} (hLen : L.length ≤ M)
    (toV : α → β) (pV : β → Bool) (pL : α → Bool) (hp : ∀ a, pV (toV a) = pL a) :
    ((L.map toV).take M).find? pV = (L.find? pL).map toV := by
  rw [list_take_map_len toV hLen, list_find?_map]; congr 1; congr 1; funext a; exact hp a

private theorem eval_letV_eq {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (f : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u)
    (ρ : Env Γ) (v : t.denote) (hv : e.eval ρ = v) :
    (letV e f).eval ρ = (f .zero).eval (.cons v ρ) := by
  simp [letV, Comp.eval, hv]

private theorem eval_iteC_eq {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool) (cT cF : Comp pqAtomicOps (pqAuthChalIface C) Γ u)
    (ρ : Env Γ) (v : Bool) (hv : b.eval ρ = v) :
    (Comp.ite b cT cF).eval ρ = if v = true then cT.eval ρ else cF.eval ρ := by
  simp [Comp.eval, hv]

private theorem eval_letV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (f : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u)
    (ρ : Env Γ) : (letV e f).eval ρ = (f .zero).eval (.cons (e.eval ρ) ρ) := by
  simp [letV, Comp.eval]

private theorem eval_bindV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (f : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u)
    (ρ : Env Γ) : (bindV c f).eval ρ = c.eval ρ >>= fun x => (f .zero).eval (.cons x ρ) := by
  simp [bindV, Comp.eval]

private theorem eval_caseOptV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt t)) (cN : Comp pqAtomicOps (pqAuthChalIface C) Γ u)
    (cS : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u) (ρ : Env Γ) :
    (caseOptV e cN cS).eval ρ = match e.eval ρ with
      | none => cN.eval ρ | some x => (cS .zero).eval (.cons x ρ) := by
  cases h : e.eval ρ <;> simp [caseOptV, Comp.eval, h]

private theorem sim_opt_qPrim {C : ChallengerOracle} {σ α : Type} {Γ : List (Ty pqAtomicSig)}
    {t : PTag} {u : Ty pqAtomicSig} (X : StepCtx C σ) (eOpt : Expr pqAtomicOps Γ (.opt u))
    (eArg : Expr pqAtomicOps (u :: Γ) t.dom) (ρ : Env Γ) (opt : Option u.denote)
    (argFn : u.denote → t.dom.denote) (resFn : u.denote → t.cod.denote)
    (hOpt : eOpt.eval ρ = opt) (hArg : ∀ p, eArg.eval (.cons p ρ) = argFn p)
    (hPrim : ∀ p, ∃ r, primImpl X.P (t.enc (argFn p)) = pure r ∧ t.dec (argFn p) r = resFn p)
    (s₀ : σ) (k : Option t.cod.denote × σ → ProbComp α) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
      ((caseOptV eOpt (.ret .none) fun _ => bindV (qPrim t eArg) fun y => .ret (.some (hv y))).eval ρ)).run s₀ >>= k) =
    k (opt.map resFn, s₀) := by
  rw [eval_caseOptV, hOpt]
  cases opt with
  | none => simp only [Option.map_none, Comp.eval, Expr.eval, simulateQ_pure, StateT.run_pure, pure_bind]
  | some p =>
      obtain ⟨r, hr, hy⟩ := hPrim p
      simp only [Option.map_some, eval_bindV, Comp.eval, simulateQ_bind, StateT.run_bind, bind_assoc]
      exact (sim_qPrim_bind X.P X.cImpl t (argFn p) (hArg p) hr (resFn p) hy s₀ _).trans
        (by simp [hv, HExt.wk, Expr.eval, Env.get, simulateQ_pure, StateT.run_pure, pure_bind])

private theorem sim_drKeyRand_lookup {C : ChallengerOracle} {σ β : Type} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (X : StepCtx C σ) (M : Nat) (L : List β) (toV : β → t.denote)
    (eList : Expr pqAtomicOps Γ (.list t)) (ePred : Expr pqAtomicOps (t :: Γ) .bool)
    (eDk : Expr pqAtomicOps (t :: Γ) drKeyT) (ρ : Env Γ) (pL : β → Bool) (getDk : β → DRKey) (s₁ : σ)
    (hLen : L.length ≤ M) (hList : eList.eval ρ = L.map toV)
    (hPred : ∀ x, ePred.eval (.cons (toV x) ρ) = pL x)
    (hDk : ∀ x, eDk.eval (.cons (toV x) ρ) = drKeyV (getDk x)) :
    (simulateQ (chalFullImpl X.P X.cImpl)
      ((caseOptV (.findB M eList ePred) sampDRKey96 fun _ => .ret eDk).eval ρ)).run s₁ =
    ((match L.find? pL with | none => sampleDRKey96 | some x => pure (getDk x)) >>= fun dk => pure (drKeyV dk, s₁)) := by
  rw [eval_caseOptV]; simp only [Expr.eval, hList]
  rw [list_take_map_find? hLen toV _ pL hPred]
  cases L.find? pL with
  | none => exact sim_sampDRKey96 X.P X.cImpl _ s₁
  | some x => simp [Comp.eval, hDk, simulateQ_pure, StateT.run_pure]

private theorem sim_initiateCoreC {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) (isOpk : Bool) {nI : Nat} (q : KeyIndQuery X.S) (iVal : Fin nI)
    (sid : SessionId X.S) (u : Fin X.S.N_id) (bu : PreKeyBundleInput)
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ (.prod (FinT X.S.N_id) (.prod (FinT nI) bundleT)) → Expr pqAtomicOps Δ (sidT X.S))
    (hSidE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ (.prod (FinT X.S.N_id) (.prod (FinT nI) bundleT))),
      e.eval ρ = (u, (iVal, bundleV bu)) → (mkSid e).eval ρ = sidV sid)
    (initPlugDSL : InitPlugDSL C X.S) (initPlugLean : InitPlugLean X.S σ)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv X.S X.b st onCnt) (hOn : onCnt < activeMOn X.S X.b)
    (hSend : st.sendCnt < activeMSend X.S X.b)
    (contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α)
    (hCont : ContSim X st onCnt remChal decAmt 1 1 0 contDSL contLean)
    (hPlug : InitPlugSim X st onCnt remChal decAmt s₀ initPlugDSL initPlugLean α) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
        ((initiateCoreC (C := C) X.S X.b isOpk mkSid (fun q => .fst q) (fun q => .snd (.snd q)) initPlugDSL).eval
          (.cons (u, (iVal, bundleV bu)) (.cons (st.toV X.bStar X.sStar X.chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    ((activeInitiateCore X.P isOpk sid u bu initPlugLean st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenP := hInv.prins_le_MId; have hLenS := hInv.spks_le_MSpk; have hLenO := hInv.opks_le_MOpk
  have hLenA : st.advKeysP8.length ≤ activeMOn X.S X.b := le_trans hInv.advLe hInv.onLe
  have hLenI : st.sessions.length ≤ activeMSend X.S X.b := hInv.sendEq ▸ hInv.sendLe
  have hLenR : st.respSessions.length ≤ activeMRecv X.S X.b := hInv.recvEq ▸ hInv.recvLe
  have hInc := hInv.incOn hOn; have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  have hNone := hCont .noneResp st remChal s₀ hInc (Nat.le_succ _) le_rfl hRemLe
  have hD : ∀ (a b : Nat), decide (a = b) = (a == b) := fun a b => by by_cases h : a = b <;> simp [h]
  rw [initiateCoreC, activeInitiateCore, guardOnline]
  rw [eval_iteC_eq _ _ _ _ true (by
    simp only [Expr.eval, hv, HExt.wk, Env.get, stOnCnt, stCtrs, stCtrl, ActiveCoreState.toV, hOn, decide_true])]
  simp only [↓reduceIte]
  rw [eval_letV_eq _ _ _ (sidV sid) (hSidE _ _ rfl), eval_letV_eq _ _ _ (bundleV bu) rfl]
  refine sim_ite_guard X _ (by
    simp only [expr_eval_ite_bool, hv, HExt.wk, Expr.eval, Env.get, stSendCnt, stCtrs, stCtrl,
      stInitSess, stSess, ActiveCoreState.toV, hSend, decide_true, buOpkB?, buIkB, buSpkB, buPqspkB,
      ePbLen, pqOp, pqAtomicOps, AtomicPureOp.eval, bundleV, Bool.true_and,
      list_take_map_len ActiveInitSess.toV hLenI, list_any_map]
    have hSidEq : ∀ (bV : bundleT.denote) (qV : (Fin X.S.N_id × Fin nI × bundleT.denote)) (stV : (hndlStateT X.S).denote),
        (fun s : ActiveInitSess X.S => (eSidEq X.S (isSid (.var .zero)) (wkE (.var (.succ .zero)))).eval
          (.cons s.toV (.cons bV (.cons (sidV sid) (.cons (t := .prod (FinT X.S.N_id) (.prod (FinT nI) bundleT))
            qV (.cons stV (.cons (keyIndQenc q) .nil))))))) =
        (fun s => s.sid == sid) := fun _ _ _ => funext fun s => by
      rw [eSidEq_eval, wkE_eval]; simp [isSid, Expr.eval, Env.get, ActiveInitSess.toV, sidOfV_sidV]
    simp only [hSidEq, hD, Bool.and_assoc]; cases bu.opkB? <;> simp) (sim_rnone_ret X rfl hNone) fun _ => ?_
  refine sim_caseOpt_guard X (st.principals.find? fun p => p.1 == u.val) (fun p => (p.1, p.2.toV)) (by
    simp only [hv, HExt.wk, Expr.eval, Env.get, stPrins, stKeys, ActiveCoreState.toV,
      list_take_map_len _ hLenP, list_find?_map, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval, hD])
    (fun h => by simp [h]) (sim_rnone_ret X rfl hNone) fun ⟨_, uEntry⟩ hU => ?_
  simp only [hU]
  refine sim_bind_qPrim X .pow8 bu.ikB rfl rfl (X.P.pow8 bu.ikB) rfl s₀ ?_
  refine sim_bind_qPrim X .pow8 bu.spkB rfl rfl (X.P.pow8 bu.spkB) rfl s₀ ?_
  rw [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine Eq.trans (sim_opt_qPrim X (t := .pow8) (u := .prod PU32 (PB 32)) _ _ _ bu.opkB? (fun p => p.2) (fun p => X.P.pow8 p.2)
    (by simp only [buOpkB?, hv, HExt.wk, Expr.eval, envGet_zero, envGet_succ, bundleV]) (fun _ => rfl) (fun p => ⟨_, rfl, rfl⟩) s₀ _) ?_
  refine sim_ite_guard X _ (eKoskBundleOk_eval (activeMId X.S X.b) (activeMSpk X.S X.b) (activeMOpk X.S X.b)
    (activeMOn X.S X.b) _ _ _ _ _ _ _ _ st.principals st.spkBundles st.opkEntries st.advKeysP8
    (X.P.pow8 bu.ikB) (X.P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => X.P.pow8 opk)
    rfl rfl rfl rfl rfl rfl rfl hLenP hLenS hLenO hLenA) (sim_rnone_ret X rfl hNone) fun _ => ?_
  rw [eval_letV, eResolveSigPk_eval (activeMId X.S X.b) _ _ _ _ st.principals rfl hLenP]
  refine sim_bind_qPrim X (.sigVerify 1569)
    (activeResolveSigPk st.principals bu.ikB (X.P.pow8 bu.ikB), encodeEC bu.spkB, bu.spkSig)
    (by simp only [Expr.eval, eEncodeEC1569_eval, hv, HExt.wk, envGet_zero, envGet_succ, buIkB, buSpkB, buSpkSig, bundleV])
    rfl _ rfl s₀ ?_
  refine sim_bind_qPrim X (.sigVerify 1569)
    (activeResolveSigPk st.principals bu.ikB (X.P.pow8 bu.ikB), encodeKEM bu.pqspkB, bu.pqspkSig)
    (by simp only [Expr.eval, eEncodeKEM1569_eval, hv, HExt.wk, envGet_zero, envGet_succ, buIkB, buPqspkB, buPqspkSig, bundleV])
    rfl _ rfl s₀ ?_
  refine sim_ite_guard X _ rfl (sim_rnone_ret X rfl hNone) fun _ => ?_
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rw [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine Eq.trans (congrArg (· >>= _) (sim_sampBytes32 X.P X.cImpl _ s₀)) ?_
  simp only [bind_assoc, pure_bind]
  refine congrArg (sampleBytes32 >>= ·) (funext fun ekASk => ?_)
  refine sim_bind_qPrim X .x25519Base ekASk rfl rfl (X.P.x25519Base ekASk) rfl s₀ ?_
  refine sim_bind_qPrim X .x25519 (uEntry.secIKA0, bu.spkB) rfl rfl (X.P.x25519 uEntry.secIKA0 bu.spkB) rfl s₀ ?_
  refine sim_bind_qPrim X .x25519 (ekASk, bu.ikB) rfl rfl (X.P.x25519 ekASk bu.ikB) rfl s₀ ?_
  refine sim_bind_qPrim X .x25519 (ekASk, bu.spkB) rfl rfl (X.P.x25519 ekASk bu.spkB) rfl s₀ ?_
  rw [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine Eq.trans (sim_opt_qPrim X (t := .x25519) (u := .prod PU32 (PB 32)) _ _ _ bu.opkB? (fun p => (ekASk, p.2)) (fun p => X.P.x25519 ekASk p.2)
    (by simp only [buOpkB?, hv, HExt.wk, Expr.eval, envGet_zero, envGet_succ, bundleV]) (fun _ => rfl) (fun p => ⟨_, rfl, rfl⟩) s₀ _) ?_
  rw [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine hPlug _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl fun res rem' s₁ hRem' hPrfLen => ?_
  rw [eval_caseOptV]; simp only [hv, HExt.wk, Expr.eval, envGet_zero]
  cases res with
  | none =>
      simp only [Option.map_none, StateT.run_pure, pure_bind]
      exact sim_rnone_ret X rfl (hCont .noneResp st remChal s₁ hInc (Nat.le_succ _) le_rfl hRemLe)
  | some r =>
      rcases r with ⟨kemCt, drKeyReal, prfCache'⟩
      let pKeys : ActivePKeys :=
        { ikAP8 := uEntry.ikAPkP8, peerIkP8 := X.P.pow8 bu.ikB, peerSpkP8 := X.P.pow8 bu.spkB,
          peerOpkP8? := bu.opkB?.map fun (_, opk) => X.P.pow8 opk,
          ekAPk := X.P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt }
      let prov := activeCheckBundleProv st.principals st.spkBundles st.opkEntries
        (X.P.pow8 bu.ikB) (X.P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => X.P.pow8 opk) bu.pqspkB
      let hdr : HandshakeHdr :=
        { ikAPk := uEntry.ikAPk, ekAPk := X.P.x25519Base ekASk, spkId := bu.spkId,
          opkId? := bu.opkB?.map Prod.fst, pqspkId := bu.pqspkId, kemCt := kemCt }
      simp only [Option.map_some, letV, bindV, Comp.eval, StateT.run_bind, StateT.run_lift,
        simulateQ_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      refine Eq.trans (congrArg (· >>= _) (sim_drKeyRand_lookup X (activeMRecv X.S X.b) st.respSessions ActiveRespSess.toV
        _ _ _ _ (fun r => pKeys == r.pKeys) (fun r => r.drKeyRand) s₁ hLenR
        (by simp only [Expr.eval, envGet_zero, envGet_succ, stRespSess, stSess, ActiveCoreState.toV])
        (fun r => ePartnerKeysEq_eval _ _ _ pKeys r.pKeys
          (by simp only [wkE_eval, Expr.eval, envGet_zero, envGet_succ, peIkP8, buPqspkB, ActivePrin.toV, bundleV, ActivePKeys.toV, pKeys])
          (by simp [rsPKeys, Expr.eval, Env.get, ActiveRespSess.toV]))
        (fun _ => rfl))) ?_
      simp only [bind_assoc, pure_bind]
      refine bind_eq_of_eq (by cases st.respSessions.find? _ <;> rfl) fun drKeyRand => ?_
      rw [eIsHonestUncorrupted_eval (activeMId X.S X.b) _ _ _ st.principals rfl hLenP,
        eCheckBundleProv_eval (activeMId X.S X.b) (activeMSpk X.S X.b) (activeMOpk X.S X.b)
          _ _ _ _ _ _ _ _ st.principals st.spkBundles st.opkEntries rfl rfl rfl hLenP hLenS hLenO]
      let sess : ActiveInitSess X.S :=
        { sid, fresh := activeIsHonestUncorrupted st.principals (X.P.pow8 bu.ikB),
          spkHon := prov.1, opkHon := prov.2.1, pqspkHon := prov.2.2,
          tested := false, revealed := false, pKeys, ekASk, drKeyReal, drKeyRand }
      simp only [Expr.eval, envGet_zero, envGet_succ, peIkP8, buPqspkB, stRespSess,
        stSess, ActivePrin.toV, ActiveCoreState.toV, bundleV] at *
      refine Eq.trans (congrArg₂ (fun r v => contDSL r v s₁) ?_ ?_)
        ((hCont (match activeFindHonestPrin st.principals (X.P.pow8 bu.ikB) with
            | none => .initUnfreshResp drKeyReal hdr | some _ => .hdrResp hdr) _ rem' s₁
          (hInv.addInit hOn hSend sess prfCache' (hPrfLen _ _ _ rfl)) le_rfl le_rfl hRem').trans
          (by cases activeFindHonestPrin st.principals (X.P.pow8 bu.ikB) <;> (simp only [StateT.run_pure, pure_bind]; rfl)))
      · rw [eFindHonestPrin_eval (activeMId X.S X.b) _ _ _ st.principals rfl hLenP]
        simp only [Expr.eval, envGet_zero, envGet_succ]
        cases activeFindHonestPrin st.principals (X.P.pow8 bu.ikB) <;> (
          simp only [Option.map_none, Option.map_some, rInitUnfresh, rHdr, wkE_eval, keyIndRdec, Expr.eval,
            envGet_zero, envGet_succ, peIk, buSpkId, buPqspkId, buOpkB?,
            drKeyOfV_drKeyV, hdrOfV, ActivePrin.toV, hdr]; cases bu.opkB? <;> rfl)
      · simp only [mkState, Expr.eval, envGet_zero, envGet_succ, stPrins,
          stSpks, stOpks, stAdv, stInitSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb,
          stBStar, stSStar, stChalIn, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stKeys, stSess, stReplay,
          stCtrl, stCtrs, ActiveInitSess.toV, ActivePKeys.toV, ActivePrin.toV, ActiveCoreState.toV,
          List.map_cons, pKeys, prov, sess]

private theorem sim_acceptCoreC {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) (isOpk : Bool) {nOL : Nat} (q : KeyIndQuery X.S)
    (sid : SessionId X.S) (k : Fin X.S.N_id) (j : Fin X.S.N_recv) (ol : Fin nOL) (hdr : HandshakeHdr)
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ (.prod (FinT X.S.N_id) (.prod (FinT X.S.N_recv) (.prod (FinT nOL) hdrT))) →
      Expr pqAtomicOps Δ (sidT X.S))
    (hSidE : ∀ {Δ} (ρ : Env Δ) (e : Expr pqAtomicOps Δ (.prod (FinT X.S.N_id) (.prod (FinT X.S.N_recv) (.prod (FinT nOL) hdrT)))),
      e.eval ρ = (k, (j, (ol, hdrV hdr))) → (mkSid e).eval ρ = sidV sid)
    (decPlugDSL : DecPlugDSL C X.S) (decPlugLean : DecPlugLean X.S σ)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv X.S X.b st onCnt) (hOn : onCnt < activeMOn X.S X.b)
    (hRecv : st.recvCnt < activeMRecv X.S X.b)
    (contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α)
    (hCont : ContSim X st onCnt remChal decAmt 1 0 1 contDSL contLean)
    (hPlug : DecPlugSim X st onCnt remChal decAmt s₀ decPlugDSL decPlugLean α) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
        ((acceptCoreC (C := C) X.S X.b isOpk mkSid (fun q => .fst q) (fun q => .fst (.snd q))
            (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) decPlugDSL).eval
          (.cons (k, (j, (ol, hdrV hdr))) (.cons (st.toV X.bStar X.sStar X.chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    ((activeAcceptCore X.P isOpk sid k j ol.val hdr decPlugLean st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenP := hInv.prins_le_MId; have hLenS := hInv.spks_le_MSpk; have hLenO := hInv.opks_le_MOpk
  have hLenA : st.advKeysP8.length ≤ activeMOn X.S X.b := le_trans hInv.advLe hInv.onLe
  have hLenI : st.sessions.length ≤ activeMSend X.S X.b := hInv.sendEq ▸ hInv.sendLe
  have hLenUO : st.usedRecvOPK.length ≤ activeMRecv X.S X.b := le_trans hInv.uOpkLe hInv.recvLe
  have hLenUN : st.usedRecvNoOPK.length ≤ activeMRecv X.S X.b := le_trans hInv.uNoOpkLe hInv.recvLe
  have hLenSeen : st.seenTriples.length ≤ activeMRecv X.S X.b := le_trans hInv.seenLe hInv.recvLe
  have hInc := hInv.incOn hOn; have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  have hNone := hCont .noneResp st remChal s₀ hInc le_rfl (Nat.le_succ _) hRemLe
  have hD : ∀ (a b : Nat), decide (a = b) = (a == b) := fun a b => by by_cases h : a = b <;> simp [h]
  rw [acceptCoreC, activeAcceptCore, guardOnline]
  rw [eval_iteC_eq _ _ _ _ true (by
    simp only [Expr.eval, hv, HExt.wk, Env.get, stOnCnt, stCtrs, stCtrl, ActiveCoreState.toV, hOn, decide_true])]
  simp only [↓reduceIte]
  rw [eval_letV_eq _ _ _ (sidV sid) (hSidE _ _ rfl), eval_letV_eq _ _ _ k.val rfl,
    eval_letV_eq _ _ _ j.val rfl, eval_letV_eq _ _ _ ol.val rfl, eval_letV_eq _ _ _ (hdrV hdr) rfl]
  refine sim_ite_guard X _ (by
    simp only [expr_eval_ite_bool, eOptU32Eq_eval, eNat3Eq_eval, wkE_eval,
      hv, HExt.wk, Expr.eval, Env.get, stRecvCnt, stCtrs, stCtrl, stUsedOpk, stUsedNoOpk, stReplay,
      ActiveCoreState.toV, hRecv, decide_true, eU32Eq, eU32OfNat, ePbLen, pqOp, pqAtomicOps,
      AtomicPureOp.eval, hdSpkId, hdPqspkId, hdOpkId?, hdIkAPk, hdEkAPk, hdKemCt, hdrV,
      List.take_of_length_le hLenUO, List.take_of_length_le hLenUN, Bool.and_true]
    cases isOpk <;> simp [hD, Bool.and_assoc]) (sim_rnone_ret X rfl hNone) fun _ => ?_
  refine sim_bind_qPrim X .pow8 hdr.ikAPk rfl rfl (X.P.pow8 hdr.ikAPk) rfl s₀ ?_
  refine sim_ite_guard X _ (eKoskSenderOk_eval (activeMId X.S X.b) (activeMOn X.S X.b) _ _ _ _
    st.principals st.advKeysP8 (X.P.pow8 hdr.ikAPk) rfl rfl rfl hLenP hLenA) (sim_rnone_ret X rfl hNone) fun _ => ?_
  refine sim_caseOpt_guard X (st.principals.find? fun p => p.1 == k.val) (fun p => (p.1, p.2.toV)) (by
    simp only [hv, HExt.wk, Expr.eval, Env.get, stPrins, stKeys, ActiveCoreState.toV,
      list_take_map_len _ hLenP, list_find?_map, wkE_eval, hD]) (fun h => by rw [h])
    (sim_rnone_ret X rfl hNone) fun ⟨_, kEntry⟩ hK => ?_
  rw [hK]; dsimp only
  refine sim_caseOpt_guard X (st.spkBundles.find? fun p => p.1 == (k.val, j.val)) (fun p => (p.1, p.2.toV)) (by
    simp only [hv, HExt.wk, Expr.eval, Env.get, stSpks, stKeys, ActiveCoreState.toV,
      list_take_map_len _ hLenS, list_find?_map, eNat2Eq_eval, wkE_eval]) (fun h => by rw [h])
    (sim_rnone_ret X rfl hNone) fun ⟨bKey, bEntry⟩ hFindB => ?_
  rw [hFindB]; dsimp only
  have hbSlots : bEntry.revSlots.length ≤ activeMSend X.S X.b := hInv.slotsLen (bKey, bEntry) (List.mem_of_find?_eq_some hFindB)
  rw [eval_letV_eq _ _ _ bEntry.toV rfl]
  refine sim_caseOpt_guard X
    (if isOpk then match st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol.val) with
      | none => none | some (_, o) => if o.consumed then none else some o
     else some ⟨[], [], [], false⟩) ActiveOpk.toV (by
    cases isOpk with
    | false => rfl
    | true =>
        simp only [↓reduceIte, eval_caseOpt_opkLookup, Expr.eval, hv, HExt.wk, Env.get,
          stOpks, stKeys, ActiveCoreState.toV, list_take_map_len _ hLenO, list_find?_map, eNat3Eq_eval, wkE_eval]
        cases st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol.val) with
        | none => rfl | some oP => rcases oP with ⟨_, ⟨_, _, _, cons⟩⟩; cases cons <;> rfl)
    (fun h => by rw [h]) (sim_rnone_ret X rfl hNone) fun oEntry hO => ?_
  rw [hO]; dsimp only
  refine sim_ite_guard X _ (by
    simp only [Expr.eval, hv, HExt.wk, Env.get, stSeenTriples, stReplay, ActiveCoreState.toV,
      List.take_of_length_le hLenSeen, wkE_eval, eU32Eq, ePbEq, pqOp, pqAtomicOps,
      AtomicPureOp.eval, hdPqspkId, hdSpkId, hdEkAPk, hdrV]
    congr 1; congr 1; funext x; simp [hD, Bool.and_assoc]) (sim_rnone_ret X rfl hNone) fun _ => ?_
  refine sim_bind_qPrim X .isCanonical hdr.ekAPk rfl rfl (X.P.isCanonical hdr.ekAPk) rfl s₀ ?_
  refine sim_ite_guard X _ rfl (sim_rnone_ret X rfl hNone) fun _ => ?_
  refine sim_bind_qPrim X .x25519 (bEntry.spkSk, hdr.ikAPk) rfl rfl (X.P.x25519 bEntry.spkSk hdr.ikAPk) rfl s₀ ?_
  refine sim_bind_qPrim X .x25519 (kEntry.secIKA0, hdr.ekAPk) rfl rfl (X.P.x25519 kEntry.secIKA0 hdr.ekAPk) rfl s₀ ?_
  refine sim_bind_qPrim X .x25519 (bEntry.spkSk, hdr.ekAPk) rfl rfl (X.P.x25519 bEntry.spkSk hdr.ekAPk) rfl s₀ ?_
  rw [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine Eq.trans (congrArg (· >>= _)
    (a₂ := pure (if isOpk then some (X.P.x25519 oEntry.opkSk hdr.ekAPk) else none, s₀)) (by
      cases isOpk with
      | false => simp [Comp.eval, Expr.eval, simulateQ_pure, StateT.run_pure]
      | true =>
          simp only [↓reduceIte, eval_bindV, Comp.eval, simulateQ_bind, StateT.run_bind]
          exact (sim_qPrim_bind X.P X.cImpl .x25519 (oEntry.opkSk, hdr.ekAPk) rfl rfl (X.P.x25519 oEntry.opkSk hdr.ekAPk) rfl s₀ _).trans
            (by simp [hv, HExt.wk, Expr.eval, Env.get, simulateQ_pure, StateT.run_pure]))) ?_
  rw [pure_bind]
  refine sim_ite_guard X _ (by
    simp only [Expr.eval, hv, HExt.wk, Env.get, ePbEq, eZero32, pqOp, pqAtomicOps, AtomicPureOp.eval]
    cases isOpk <;> simp [bne, Bool.and_assoc]) (sim_rnone_ret X rfl hNone) fun _ => ?_
  simp only [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine hPlug _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl hbSlots
    fun ⟨dk?, prfCache'⟩ rem' s₁ hRem' hPrfNone hPrfSome => ?_
  rw [eval_letV_eq _ _ _ rem' rfl, eval_letV_eq _ _ _ (prfCache'.map activePrfEntryToV) rfl, eval_caseOptV]
  simp only [Expr.eval, hv, HExt.wk, envGet_zero, envGet_succ]
  cases dk? with
  | none =>
      simp only [Option.map_none, Comp.eval, simulateQ_pure, StateT.run_pure, pure_bind]
      refine Eq.trans (congrArg (fun v => contDSL .noneResp v s₁) ?_)
        (hCont .noneResp { st with prfCache := prfCache' } rem' s₁
          (hInv.setPrf hOn prfCache' (hPrfNone rfl)) le_rfl (Nat.le_succ _) hRem')
      st_simp [envGet_zero, envGet_succ]
  | some dk =>
      let opkP8? : Option Bytes := if isOpk then some oEntry.opkPkP8 else none
      let pKeys : ActivePKeys :=
        { ikAP8 := X.P.pow8 hdr.ikAPk, peerIkP8 := kEntry.ikAPkP8, peerSpkP8 := bEntry.spkPkP8,
          peerOpkP8? := opkP8?, ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt }
      simp only [Option.map_some, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      rw [eval_letV_eq _ _ _ pKeys.toV (by
        cases isOpk <;> simp [Expr.eval, envGet_zero, envGet_succ, peIkP8, seSpkPkP8,
          sePqPk, oeOpkPkP8, hdEkAPk, hdKemCt, ActivePrin.toV, ActiveSpk.toV, ActiveOpk.toV, hdrV,
          ActivePKeys.toV, pKeys, opkP8?])]
      rw [eval_bindV, simulateQ_bind, StateT.run_bind, bind_assoc]
      refine Eq.trans (congrArg (· >>= _) (sim_drKeyRand_lookup X (activeMSend X.S X.b) st.sessions ActiveInitSess.toV
        _ _ _ _ (fun s => s.pKeys == pKeys) (fun s => s.drKeyRand) s₁ hLenI
        (by simp only [Expr.eval, envGet_zero, envGet_succ, stInitSess, stSess, ActiveCoreState.toV])
        (fun s => ePartnerKeysEq_eval _ _ _ s.pKeys pKeys (by simp [isPKeys, Expr.eval, Env.get, ActiveInitSess.toV]) (by rw [wkE_eval]; rfl))
        (fun _ => rfl))) ?_
      simp only [bind_assoc, pure_bind]
      refine bind_eq_of_eq (by cases st.sessions.find? _ <;> rfl) fun drKeyRand => ?_
      let senderHon := (activeFindHonestPrin st.principals (X.P.pow8 hdr.ikAPk)).isSome
      rw [eval_letV_eq _ _ _ senderHon (by
        dsimp only [Expr.eval, senderHon]
        rw [eFindHonestPrin_eval (activeMId X.S X.b) _ _ _ st.principals rfl hLenP]
        simp only [Expr.eval, envGet_zero, envGet_succ]
        cases activeFindHonestPrin st.principals (X.P.pow8 hdr.ikAPk) <;> rfl)]
      simp only [Comp.eval, simulateQ_pure, StateT.run_pure, pure_bind]
      let respEntry : ActiveRespSess X.S :=
        { sid, senderHon, tested := false, revealed := false, pKeys, drKeyReal := dk, drKeyRand }
      have hInvR := hInv.addResp hOn hRecv isOpk k j ol.val respEntry
        (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) prfCache' (hPrfSome dk rfl)
      have hOpksMap :
          (if isOpk = true then
            ((st.opkEntries.map fun p => (p.1, p.2.toV)).take (activeMOpk X.S X.b)).map fun x =>
              if (x.1 == (k.val, j.val, ol.val)) = true then (x.1, (x.2.1, (x.2.2.1, (x.2.2.2.1, true)))) else x
           else st.opkEntries.map fun p => (p.1, p.2.toV)) =
          (if isOpk then st.opkEntries.map fun (idx, o) =>
            if idx == (k.val, j.val, ol.val) then (idx, { o with consumed := true }) else (idx, o)
           else st.opkEntries).map fun p => (p.1, p.2.toV) := by
        cases isOpk with
        | false => rfl
        | true =>
            exact list_take_map_eq hLenO (fun p => (p.1, p.2.toV)) _ _ fun ⟨idx, _⟩ => by
              dsimp only [ActiveOpk.toV]; cases idx == (k.val, j.val, ol.val) <;> rfl
      refine Eq.trans (congrArg₂ (fun r v => contDSL r v s₁) ?_ ?_)
        (hCont (if senderHon then .acceptFreshResp else .drKeyResp dk) _ rem' s₁ hInvR le_rfl le_rfl hRem')
      · cases senderHon <;> simp [Expr.eval, envGet_zero, envGet_succ,
          rAcceptFresh, rDrKey, keyIndRdec, drKeyOfV_drKeyV]
      · dsimp only [ActiveCoreState.toV]; rw [← hOpksMap]
        cases isOpk <;> (simp only [↓reduceIte, Bool.false_eq_true, mkState, Expr.eval,
          envGet_zero, envGet_succ, eNat3Eq_eval, wkE_eval, oeOpkSk, oeOpkPk, oeOpkPkP8,
          hdPqspkId, hdSpkId, hdEkAPk, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
          stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stOnCnt,
          stSpkCnt, stSendCnt, stRecvCnt, stKeys, stSess, stReplay, stCtrl, stCtrs,
          ActiveRespSess.toV, hdrV, List.map_cons]; rfl)

private abbrev dummyDispatch {C : ChallengerOracle} {σ : Type} (X : StepCtx C σ)
    (genKem : ActiveCoreState X.S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot)) :=
  activeDispatch X.P false false genKem (fun _ _ _ _ _ _ => pure none) (fun _ _ _ _ _ _ _ => pure (none, []))

private theorem sim_genSpkArm {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) (embedChal : Bool)
    (genKemLean : ActiveCoreState X.S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (u : Fin X.S.N_id) (j : Fin X.S.N_recv)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv X.S X.b st onCnt) (hOn : onCnt < activeMOn X.S X.b)
    (hGenKem : GenKemSim X embedChal st s₀ genKemLean)
    (hGenSlotsLen : ∀ p ∈ support ((genKemLean st).run s₀), p.1.2.2.length ≤ activeMSend X.S X.b)
    (contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α)
    (hCont : ContSim X st onCnt remChal decAmt 1 0 0 contDSL contLean) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
        ((genSpkArm (C := C) X.S X.b embedChal).eval
          (.cons (u, j) (.cons (st.toV X.bStar X.sStar X.chalIn onCnt remChal)
            (.cons (keyIndQenc (.genSPK u j)) .nil))))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    ((dummyDispatch X genKemLean (.genSPK u j) st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenP := hInv.prins_le_MId; have hLenS := hInv.spks_le_MSpk
  have hInc := hInv.incOn hOn; have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  arm_simp [genSpkArm, caseOptV, bindV, letV, stSpks, stSpkCnt, stPrins, stKeys, hOn, eOr_eval,
    list_take_map_len _ hLenS, list_any_map, eNat2Eq_eval, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
  cases hHasB : st.spkBundles.any fun p => p.1 == (u.val, j.val) with
  | true =>
      rnone_exit [Bool.true_or, ↓reduceIte]
      exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
  | false =>
      have hNotMem := not_mem_fst_of_any_false hHasB
      have hLtSpk := hInv.spks_lt_MSpk hOn u j hNotMem
      simp only [Bool.false_or, hLtSpk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        list_take_map_len _ hLenP, list_find?_map]
      cases st.principals.find? fun p => p.1 == u.val with
      | none =>
          rnone_exit [Option.map_none]
          exact hCont .noneResp st remChal s₀ hInc le_rfl le_rfl hRemLe
      | some uPair =>
          rcases uPair with ⟨_, uEntry⟩
          simp only [Option.map_some, simulateQ_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [sim_sampBytes32 X.P X.cImpl]; simp only [bind_assoc, pure_bind]
          refine congrArg (sampleBytes32 >>= ·) (funext fun spkSk => ?_)
          qprim_step X, []; qprim_step X, []
          rw [sim_sampRandom64 X.P X.cImpl]; simp only [bind_assoc, pure_bind]
          refine congrArg (sampleRandom64 >>= ·) (funext fun rSpk => ?_)
          qprim_step X, [peSec, eEncodeEC1569_eval, ActivePrin.toV]
          refine Eq.trans (congrArg (· >>= _) (?_ : _ =
              ((genKemLean st).run s₀ >>= fun ((pqPk, pqSk, slots), s₁) => pure ((pqPk, (pqSk, slots.map ActiveKemSlot.toV)), s₁)))) ?_
          · rw [← hGenKem]
            have hNorm : ∀ {Δ : List (Ty pqAtomicSig)} (ρ' : Env Δ),
                (simulateQ (chalFullImpl X.P X.cImpl)
                  ((bindV (C := C) sampRandom64 fun seed => bindV (qPrim .kemKeyGen (hv seed)) fun kp =>
                    letV (.fst (hv kp)) fun pqPk => bindV (genNormalSlotsC (activeMSend X.S X.b) pqPk) fun slots =>
                    .ret (.pair (hv pqPk) (.pair (.snd (hv kp)) (hv slots)))).eval ρ')).run s₀ =
                (sampleKemKeyGen X.P >>= fun kp => genNormalSlotsLean X.P (activeMSend X.S X.b) kp.1 >>= fun slots =>
                  pure ((kp.1, (kp.2, slots.map ActiveKemSlot.toV)), s₀)) := fun ρ' => by
              simp only [bindV, letV, Comp.eval, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
              rw [sim_sampRandom64 X.P X.cImpl]; simp only [sampleKemKeyGen, bind_assoc, pure_bind]
              refine congrArg (sampleRandom64 >>= ·) (funext fun seed => ?_)
              qprim_step X, [hv, HExt.wk]; rw [sim_genNormalSlotsC X.P X.cImpl]; simp [Env.get, HExt.wk]
            cases embedChal with
            | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hNorm _
            | true =>
                simp only [Bool.true_and, ↓reduceIte]
                rw [Comp.eval]
                by_cases hEqB : st.spkCnt = X.bStar
                · simp only [Expr.eval, Env.get, stBStar, stChalIn, stSStar, stCtrl,
                    hEqB, decide_true, ↓reduceIte, Comp.eval, simulateQ_bind, StateT.run_bind,
                    simulateQ_pure, StateT.run_pure, pure_bind]
                  rw [sim_genChalSlotsC X.P X.cImpl]
                  simp [wkV, eEmptyPb, pqOp, pqAtomicOps, AtomicPureOp.eval, Expr.eval, Env.get, HExt.wk]
                · simp only [Expr.eval, Env.get, stBStar, stCtrl, hEqB, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact hNorm _
          simp only [bind_assoc, pure_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨pqPk, pqSk, slots⟩, s₁⟩ hMemG => ?_
          have hSLen : slots.length ≤ activeMSend X.S X.b := hGenSlotsLen _ hMemG
          rw [sim_sampRandom64 X.P X.cImpl]; simp only [bind_assoc, pure_bind]
          refine congrArg (sampleRandom64 >>= ·) (funext fun rPq => ?_)
          qprim_step X, [eEncodeKEM1569_eval]
          let bEntry : ActiveSpk :=
            { bIdx := st.spkCnt, spkSk, spkPk := X.P.x25519Base spkSk,
              spkPkP8 := X.P.pow8 (X.P.x25519Base spkSk), pqSk, pqPk, revealed := false, revSlots := slots }
          st_simp [rBundle, bundleOfV, peIk, eU32OfNat, pqOp, pqAtomicOps, AtomicPureOp.eval, ActiveSpk.toV, bEntry]
          exact hCont _ _ remChal s₁ (hInv.addSpk hOn u j hNotMem bEntry hSLen) le_rfl le_rfl hRemLe

private theorem list_take_map_sidI {S : Setup} {K : Nat} {L : List (ActiveInitSess S)}
    (hLen : L.length ≤ K) (sid : SessionId S) (isTest : Bool) :
    ((L.map ActiveInitSess.toV).take K).map (fun x =>
      if (sidOfV x.1.1 == sid) = true then
        if isTest then ((x.1.1, (x.1.2.1, (x.1.2.2.1, (x.1.2.2.2.1, (x.1.2.2.2.2.1, (true, x.1.2.2.2.2.2.2)))))), x.2)
        else ((x.1.1, (x.1.2.1, (x.1.2.2.1, (x.1.2.2.2.1, (x.1.2.2.2.2.1, (x.1.2.2.2.2.2.1, true)))))), x.2) else x) =
    (L.map fun s => if s.sid == sid then (if isTest then { s with tested := true } else { s with revealed := true }) else s).map
      ActiveInitSess.toV :=
  list_take_map_eq hLen ActiveInitSess.toV _ _ fun s => by
    simp only [ActiveInitSess.toV, sidOfV_sidV]; cases s.sid == sid <;> cases isTest <;> rfl

private theorem list_take_map_sidR {S : Setup} {K : Nat} {L : List (ActiveRespSess S)}
    (hLen : L.length ≤ K) (sid : SessionId S) (isTest : Bool) :
    ((L.map ActiveRespSess.toV).take K).map (fun x =>
      if (sidOfV x.1.1 == sid) = true then
        if isTest then ((x.1.1, (x.1.2.1, (true, x.1.2.2.2))), x.2)
        else ((x.1.1, (x.1.2.1, (x.1.2.2.1, true))), x.2) else x) =
    (L.map fun r => if r.sid == sid then (if isTest then { r with tested := true } else { r with revealed := true }) else r).map
      ActiveRespSess.toV :=
  list_take_map_eq hLen ActiveRespSess.toV _ _ fun r => by
    simp only [ActiveRespSess.toV, sidOfV_sidV]; cases r.sid == sid <;> cases isTest <;> rfl

private theorem sim_sess_arm {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) (isTest : Bool) (sid : SessionId X.S) (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv X.S X.b st onCnt) (hOn : onCnt < activeMOn X.S X.b)
    (contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α)
    (hCont : ContSim X st onCnt remChal decAmt 1 0 0 contDSL contLean) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
        (((if isTest then testSessionArm (C := C) X.S X.b else revealSessionKeyArm (C := C) X.S X.b)).eval
          (.cons (sidV sid) (.cons (st.toV X.bStar X.sStar X.chalIn onCnt remChal)
            (.cons (keyIndQenc (if isTest then .testSession sid else .revealSessionKey sid)) .nil))))).run s₀ >>=
      fun ((rV, stV'), s₁) => contDSL (keyIndRdec rV) stV' s₁) =
    ((dummyDispatch X (fun _ => pure ([], [], [])) (if isTest then .testSession sid else .revealSessionKey sid) st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenI : st.sessions.length ≤ activeMSend X.S X.b := hInv.sendEq ▸ hInv.sendLe
  have hLenR : st.respSessions.length ≤ activeMRecv X.S X.b := hInv.recvEq ▸ hInv.recvLe
  have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  have hNone := hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
  cases isTest with
  | true =>
      arm_simp [testSessionArm, caseOptV, stInitSess, stRespSess, stSess, hOn,
        list_take_map_len ActiveInitSess.toV hLenI, list_find?_map, eSidEq_eval, wkE_eval, isSid, ActiveInitSess.toV, sidOfV_sidV]
      cases st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [Option.map_some, Expr.eval, Env.get, isFresh, isTested, isRev, ActiveInitSess.toV]
          cases hOk : (e.fresh && !e.tested && !e.revealed) with
          | false => rw [show (e.fresh && (!e.tested && !e.revealed)) = false by simpa [Bool.and_assoc] using hOk]; rnone_exit [Bool.false_eq_true, ↓reduceIte]; exact hNone
          | true =>
              rw [show (e.fresh && (!e.tested && !e.revealed)) = true by simpa [Bool.and_assoc] using hOk]
              have hM := list_take_map_sidI hLenI sid true; simp only [↓reduceIte] at hM
              st_simp [↓reduceIte, rDrKey, isSpkHon, isOpkHon, isPqHon, isDkReal, isDkRand, eSidEq_eval, wkE_eval, sidOfV_sidV, hM]
              rw [apply_ite (@drKeyOfV 0 Empty), drKeyOfV_drKeyV, drKeyOfV_drKeyV]
              exact hCont _ _ remChal s₀ (hInv.mapSess hOn _) le_rfl le_rfl hRemLe
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get, list_take_map_len ActiveRespSess.toV hLenR,
            list_find?_map, rsSid, ActiveRespSess.toV, sidOfV_sidV]
          cases st.respSessions.find? fun r => r.sid == sid with
          | none => rnone_exit [Option.map_none]; exact hNone
          | some r =>
              simp only [Option.map_some, Expr.eval, Env.get, rsSenderHon, rsTested, rsRev, ActiveRespSess.toV]
              cases hOk : (r.senderHon && !r.tested && !r.revealed) with
              | false => rw [show (r.senderHon && (!r.tested && !r.revealed)) = false by simpa [Bool.and_assoc] using hOk]; rnone_exit [Bool.false_eq_true, ↓reduceIte]; exact hNone
              | true =>
                  rw [show (r.senderHon && (!r.tested && !r.revealed)) = true by simpa [Bool.and_assoc] using hOk]
                  have hM := list_take_map_sidR hLenR sid true; simp only [↓reduceIte] at hM
                  st_simp [↓reduceIte, rDrKey, rsDkReal, rsDkRand, eSidEq_eval, wkE_eval, sidOfV_sidV, hM]
                  rw [apply_ite (@drKeyOfV 0 Empty), drKeyOfV_drKeyV, drKeyOfV_drKeyV]
                  exact hCont _ _ remChal s₀ (hInv.mapResp hOn _) le_rfl le_rfl hRemLe
  | false =>
      arm_simp [Bool.false_eq_true, revealSessionKeyArm, caseOptV, stInitSess, stRespSess, stSess, hOn,
        list_take_map_len ActiveInitSess.toV hLenI, list_find?_map, eSidEq_eval, wkE_eval, isSid, ActiveInitSess.toV, sidOfV_sidV]
      cases st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [Option.map_some, Expr.eval, Env.get, isTested, ActiveInitSess.toV]
          cases e.tested with
          | true => rnone_exit [↓reduceIte]; exact hNone
          | false =>
              have hM := list_take_map_sidI hLenI sid false; simp only [Bool.false_eq_true, ↓reduceIte] at hM
              st_simp [Bool.false_eq_true, ↓reduceIte, rDrKey, isFresh, isSpkHon, isOpkHon, isPqHon,
                isDkReal, eSidEq_eval, wkE_eval, sidOfV_sidV, hM, drKeyOfV_drKeyV]
              exact hCont _ _ remChal s₀ (hInv.mapSess hOn _) le_rfl le_rfl hRemLe
      | none =>
          simp only [Option.map_none, Expr.eval, Env.get, list_take_map_len ActiveRespSess.toV hLenR,
            list_find?_map, rsSid, ActiveRespSess.toV, sidOfV_sidV]
          cases st.respSessions.find? fun r => r.sid == sid with
          | none => rnone_exit [Option.map_none]; exact hNone
          | some r =>
              simp only [Option.map_some, Expr.eval, Env.get, rsTested, ActiveRespSess.toV]
              cases r.tested with
              | true => rnone_exit [↓reduceIte]; exact hNone
              | false =>
                  have hM := list_take_map_sidR hLenR sid false; simp only [Bool.false_eq_true, ↓reduceIte] at hM
                  st_simp [Bool.false_eq_true, ↓reduceIte, rDrKey, rsSenderHon, rsDkReal, eSidEq_eval,
                    wkE_eval, sidOfV_sidV, hM, drKeyOfV_drKeyV]
                  exact hCont _ _ remChal s₀ (hInv.mapResp hOn _) le_rfl le_rfl hRemLe

private abbrev genericHandleC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh embedChal : Bool) (initPlugDSL : InitPlugDSL C S) (decPlugDSL : DecPlugDSL C S) :
    Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b embedChal) (genOPKArm S b)
    (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q)))) (fun q => .fst q) (fun q => .snd (.snd q)) initPlugDSL)
    (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q))))) (fun q => .fst q) (fun q => .snd (.snd q)) initPlugDSL)
    (acceptCoreC S b true
      (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) decPlugDSL)
    (acceptCoreC S b false
      (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) decPlugDSL)
    (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b)

private theorem sim_active_dispatch_step {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) (roMode allowRevealDh embedChal : Bool)
    (initPlugDSL : InitPlugDSL C X.S) (decPlugDSL : DecPlugDSL C X.S)
    (genKemLean : ActiveCoreState X.S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (initPlugLean : InitPlugLean X.S σ) (decPlugLean : DecPlugLean X.S σ)
    (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (q : KeyIndQuery X.S) (s₀ : σ)
    (hInv : CoreCapInv X.S X.b st onCnt)
    (hOnLt : ∀ (_ : isKeyIndOnlineQuery (.inr q)), onCnt < activeMOn X.S X.b)
    (hSendLt : ∀ (_ : isKeyIndSendQuery (.inr q)), st.sendCnt < activeMSend X.S X.b)
    (hRecvLt : ∀ (_ : isKeyIndRecvQuery (.inr q)), st.recvCnt < activeMRecv X.S X.b)
    (hGenKem : GenKemSim X embedChal st s₀ genKemLean)
    (hGenSlotsLen : ∀ p ∈ support ((genKemLean st).run s₀), p.1.2.2.length ≤ activeMSend X.S X.b)
    (contDSL : KeyIndResponse → (hndlStateT X.S).denote → σ → ProbComp α)
    (contLean : KeyIndResponse → ActiveCoreState X.S → σ → ProbComp α)
    (hCont : ContSim X st onCnt remChal decAmt
      (if isKeyIndOnlineQuery (.inr q) then 1 else 0)
      (if isKeyIndSendQuery (.inr q) then 1 else 0)
      (if isKeyIndRecvQuery (.inr q) then 1 else 0) contDSL contLean)
    (hInitPlug : isKeyIndSendQuery (.inr q) → InitPlugSim X st onCnt remChal decAmt s₀ initPlugDSL initPlugLean α)
    (hDecPlug : isKeyIndRecvQuery (.inr q) → DecPlugSim X st onCnt remChal decAmt s₀ decPlugDSL decPlugLean α) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
        ((handlerImpl (C := pqKeyIndCodec X.S)
          (genericHandleC X.S X.b roMode allowRevealDh embedChal initPlugDSL decPlugDSL) (.inr q)).run
          (st.toV X.bStar X.sStar X.chalIn onCnt remChal))).run s₀ >>=
      fun ((resp, stV'), s₁) => contDSL resp stV' s₁) =
    ((activeDispatch X.P roMode allowRevealDh genKemLean initPlugLean decPlugLean q st).run s₀ >>=
      fun ((resp, st'), s₁) => contLean resp st' s₁) := by
  have hLenP := hInv.prins_le_MId; have hLenS := hInv.spks_le_MSpk; have hLenO := hInv.opks_le_MOpk
  have hLenI : st.sessions.length ≤ activeMSend X.S X.b := hInv.sendEq ▸ hInv.sendLe
  have hRemLe : remChal - decAmt ≤ remChal := Nat.sub_le _ _
  change ((simulateQ (chalFullImpl X.P X.cImpl)
      (do let p ← (genericHandleC X.S X.b roMode allowRevealDh embedChal initPlugDSL decPlugDSL).eval
            (.cons (st.toV X.bStar X.sStar X.chalIn onCnt remChal) (.cons (keyIndQenc q) .nil))
          pure (keyIndRdec p.1, p.2))).run s₀ >>= fun ((resp, stV'), s₁) => contDSL resp stV' s₁) = _
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  dsimp only [genericHandleC]; rw [dispatchKeyIndQ_eval]
  cases q with
  | initPrin u =>
      have hOn := hOnLt trivial
      arm_simp [initPrinArm, bindV, stPrins, stKeys, hOn, eOr_eval, list_take_map_len _ hLenP,
        list_any_map, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval, List.length_map]
      cases hHasU : st.principals.any fun p => p.1 == u.val with
      | true => rnone_exit [Bool.true_or, ↓reduceIte]; exact hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
      | false =>
          have hNotMem := not_mem_fst_of_any_false hHasU
          simp only [Bool.false_or, hInv.prins_lt_MId hOn u hNotMem, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, simulateQ_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [sim_sampBytes32 X.P X.cImpl]; simp only [bind_assoc, pure_bind]
          refine congrArg (sampleBytes32 >>= ·) (funext fun sk => ?_)
          qprim_step X, []; qprim_step X, []
          st_simp [rInitPrin, pqAtomicOps, AtomicPureOp.eval, ActivePrin.toV]
          exact hCont _ _ remChal s₀ (hInv.addPrin hOn u hNotMem ⟨sk, X.P.x25519Base sk, X.P.pow8 (X.P.x25519Base sk), false⟩) le_rfl le_rfl hRemLe
  | corruptIK u =>
      have hOn := hOnLt trivial
      arm_simp [corruptIKArm, caseOptV, stPrins, stKeys, hOn, list_take_map_len _ hLenP,
        list_find?_map, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
      cases st.principals.find? fun p => p.1 == u.val with
      | none => rnone_exit [Option.map_none]; exact hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
      | some p =>
          rcases p with ⟨_, _⟩
          have hMapP : ∀ (d : ∀ x : Nat × prinEntryT.denote, Decidable (x.1 = u.val)),
              (((st.principals.map fun p => (p.1, p.2.toV)).take (activeMId X.S X.b)).map fun x =>
                if @decide (x.1 = u.val) (d x) = true then (x.1, (x.2.1, (x.2.2.1, (x.2.2.2.1, true)))) else x) =
              (st.principals.map fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)).map
                fun p => (p.1, p.2.toV) := fun _ =>
            list_take_map_eq hLenP (fun p => (p.1, p.2.toV)) _ _ fun ⟨idx, _⟩ => by
              dsimp only [ActivePrin.toV]; by_cases hEq : idx = u.val <;> simp [hEq]
          st_simp [Option.map_some, rCorr, peSec, peIk, peIkP8, wkE_eval, pqAtomicOps, AtomicPureOp.eval]
          rw [hMapP]; exact hCont _ _ remChal s₀ (hInv.mapPrins hOn u.val fun e => { e with corrupted := true }) le_rfl le_rfl hRemLe
  | genSPK u j =>
      exact sim_genSpkArm X embedChal genKemLean u j st onCnt remChal decAmt s₀ hInv (hOnLt trivial) hGenKem hGenSlotsLen contDSL contLean hCont
  | genOPK u j o =>
      have hOn := hOnLt trivial
      arm_simp [genOPKArm, bindV, stOpks, stKeys, hOn, eOr_eval, list_take_map_len _ hLenO,
        list_any_map, eNat3Eq_eval, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval, List.length_map]
      cases hHasO : st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val) with
      | true => rnone_exit [Bool.true_or, ↓reduceIte]; exact hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
      | false =>
          have hNotMem := not_mem_fst_of_any_false hHasO
          simp only [Bool.false_or, hInv.opks_lt_MOpk hOn u j o hNotMem, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, simulateQ_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          rw [sim_sampBytes32 X.P X.cImpl]; simp only [bind_assoc, pure_bind]
          refine congrArg (sampleBytes32 >>= ·) (funext fun sk => ?_)
          qprim_step X, []; qprim_step X, []
          st_simp [rPk, pqAtomicOps, AtomicPureOp.eval, ActiveOpk.toV]
          exact hCont _ _ remChal s₀ (hInv.addOpk hOn u j o hNotMem ⟨sk, X.P.x25519Base sk, X.P.pow8 (X.P.x25519Base sk), false⟩) le_rfl le_rfl hRemLe
  | initiateOPK u i bu =>
      exact sim_initiateCoreC X true (.initiateOPK u i bu) i (.sendOPK u i) u bu _ (fun _ _ h => by simp [Expr.eval, h, sidV])
        initPlugDSL initPlugLean st onCnt remChal decAmt s₀ hInv (hOnLt trivial) (hSendLt trivial) contDSL contLean hCont (hInitPlug trivial)
  | initiateNoOPK u i bu =>
      exact sim_initiateCoreC X false (.initiateNoOPK u i bu) i (.sendNoOPK u i) u bu _ (fun _ _ h => by simp [Expr.eval, h, sidV])
        initPlugDSL initPlugLean st onCnt remChal decAmt s₀ hInv (hOnLt trivial) (hSendLt trivial) contDSL contLean hCont (hInitPlug trivial)
  | acceptOPK k j o hdr =>
      exact sim_acceptCoreC X true (.acceptOPK k j o hdr) (.recvOPK k j o) k j o hdr _ (fun _ _ h => by simp [Expr.eval, h, sidV])
        decPlugDSL decPlugLean st onCnt remChal decAmt s₀ hInv (hOnLt trivial) (hRecvLt trivial) contDSL contLean hCont (hDecPlug trivial)
  | acceptNoOPK k j l hdr =>
      exact sim_acceptCoreC X false (.acceptNoOPK k j l hdr) (.recvNoOPK k j l) k j l hdr _ (fun _ _ h => by simp [Expr.eval, h, sidV])
        decPlugDSL decPlugLean st onCnt remChal decAmt s₀ hInv (hOnLt trivial) (hRecvLt trivial) contDSL contLean hCont (hDecPlug trivial)
  | testSession sid =>
      exact sim_sess_arm X true sid st onCnt remChal decAmt s₀ hInv (hOnLt trivial) contDSL contLean hCont
  | roQuery _ =>
      cases roMode with
      | false =>
          simp only [roQueryArm, activeDispatch, Bool.false_eq_true, ↓reduceIte, Comp.eval,
            Expr.eval, rNone, hv, keyIndRdec, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hCont .noneResp st remChal s₀ hInv le_rfl le_rfl hRemLe
      | true =>
          simp only [roQueryArm, activeDispatch, ↓reduceIte, bindV, Comp.eval, simulateQ_bind, StateT.run_bind]
          qprim_step X, [hv, HExt.wk, rDrKey, keyIndRdec, drKeyOfV_drKeyV, simulateQ_pure, StateT.run_pure]
          exact hCont _ st remChal s₀ hInv le_rfl le_rfl hRemLe
  | revealDhSecrets =>
      have hOn := hOnLt trivial
      cases allowRevealDh with
      | false =>
          rnone_exit [revealDhSecretsArm, activeDispatch, guardOnline, Bool.false_eq_true, ↓reduceIte, Comp.eval, hOn, decide_true, hv, HExt.wk]
          exact hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
      | true =>
          st_simp [revealDhSecretsArm, activeDispatch, guardOnline, ↓reduceIte, Comp.eval, hOn, decide_true,
            rDhSecrets, incOnState, incOnCtrl, hv, HExt.wk, peSec, seSpkSk, oeOpkSk, isEkSk,
            list_take_map_len _ hLenP, list_take_map_len _ hLenS, list_take_map_len _ hLenO, list_take_map_len ActiveInitSess.toV hLenI, List.map_map]
          exact hCont _ st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
  | revealSessionKey sid =>
      exact sim_sess_arm X false sid st onCnt remChal decAmt s₀ hInv (hOnLt trivial) contDSL contLean hCont
  | registerKey sk =>
      have hOn := hOnLt trivial
      arm_simp [registerKeyArm, bindV, hOn, ePbLen, pqOp, pqAtomicOps, AtomicPureOp.eval]
      by_cases hLen : sk.length = 32
      · simp only [hLen, decide_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
        qprim_step X, []; qprim_step X, []; st_simp [rPk]
        exact hCont _ _ remChal s₀ (hInv.addAdv hOn _) le_rfl le_rfl hRemLe
      · rnone_exit [hLen, decide_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        exact hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
  | revealSpkSk u j =>
      have hOn := hOnLt trivial
      arm_simp [revealSpkSkArm, caseOptV, stSpks, stKeys, hOn, list_take_map_len _ hLenS,
        list_find?_map, eNat2Eq_eval, wkE_eval, eFinVal, pqOp, pqAtomicOps, AtomicPureOp.eval]
      cases st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none => rnone_exit [Option.map_none]; exact hCont .noneResp st remChal s₀ (hInv.incOn hOn) le_rfl le_rfl hRemLe
      | some p =>
          rcases p with ⟨_, _⟩
          have hMapS := list_take_map_eq hLenS (fun p => (p.1, p.2.toV))
            (fun x => if (x.1 == (u.val, j.val)) = true then (x.1, (x.2.1, (x.2.2.1, (x.2.2.2.1, (true, x.2.2.2.2.2))))) else x)
            (fun (idx, bE) => if idx == (u.val, j.val) then (idx, { bE with revealed := true }) else (idx, bE))
            fun ⟨idx, _⟩ => by dsimp only [ActiveSpk.toV]; cases idx == (u.val, j.val) <;> rfl
          st_simp [Option.map_some, rSpkSk, seSpkSk, sePqSk, sePqPk, seSlots, eNat2Eq_eval, wkE_eval, pqAtomicOps, AtomicPureOp.eval]
          rw [hMapS]; exact hCont _ _ remChal s₀ (hInv.mapSpks hOn (u.val, j.val) (fun bE => { bE with revealed := true }) fun _ => rfl) le_rfl le_rfl hRemLe

/-! ## §6. Polymorphic Challenger Loop, Per-Plug Lemmas, & Exact `evalDist` Bridges -/

private theorem simulateQ_sum_eq_stateT_unit {ιC : Type} {SC : OracleSpec ιC} {α : Type}
    (P : Primitives) (cImpl : QueryImpl SC ProbComp) (m : OracleComp (PrimBaseSpec + SC) α) :
    simulateQ (primBaseImpl P + cImpl) m =
      Prod.fst <$> (simulateQ (chalFullImpl P (fun q => StateT.lift (cImpl q))) m).run () := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp [StateT.run_pure]
  | query_bind q k ih =>
      simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
      cases q <;> (
        change _ >>= (fun a => simulateQ (primBaseImpl P + cImpl) (k a)) =
          (_ >>= fun a => pure (a, ())) >>=
            fun p => Prod.fst <$> (simulateQ (chalFullImpl P (fun q => StateT.lift (cImpl q))) (k p.1)).run p.2
        rw [bind_assoc]
        refine congrArg (_ >>= ·) (funext fun a => by rw [pure_bind]; exact ih a))

private structure LeanLoopSpec (S : Setup) (σ leanSt : Type) where
  P : Primitives
  roMode : Bool
  allowRevealDh : Bool
  genKemLean : ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot)
  initPlugLean : InitPlugLean S σ
  decPlugLean : DecPlugLean S σ
  mkLS : ActiveCoreState S → σ → leanSt
  projSt : leanSt → ActiveCoreState S
  projS : leanSt → σ
  hProj : ∀ st s, projSt (mkLS st s) = st ∧ projS (mkLS st s) = s
  hMk : ∀ ls, mkLS (projSt ls) (projS ls) = ls
  leanImpl : QueryImpl (unifSpec + keyIndSpec S) (StateT leanSt ProbComp)
  hLeanInl : ∀ (u : unifSpec.Domain) (st : ActiveCoreState S) (s : σ),
    (leanImpl (.inl u)).run (mkLS st s) =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, mkLS st s))
  hLeanInr : ∀ (kq : KeyIndQuery S) (st : ActiveCoreState S) (s : σ),
    (leanImpl (.inr kq)).run (mkLS st s) =
      ((activeDispatch P roMode allowRevealDh genKemLean initPlugLean decPlugLean kq st).run s >>=
        fun ((resp, st'), s') => pure (resp, mkLS st' s'))

private theorem isKeyIndSendQuery_online {S : Setup} {kq : KeyIndQuery S}
    (h : isKeyIndSendQuery (.inr kq)) : isKeyIndOnlineQuery (.inr kq) := by
  cases kq <;> simp [isKeyIndSendQuery, isKeyIndOnlineQuery] at h ⊢

private theorem isKeyIndRecvQuery_online {S : Setup} {kq : KeyIndQuery S}
    (h : isKeyIndRecvQuery (.inr kq)) : isKeyIndOnlineQuery (.inr kq) := by
  cases kq <;> simp [isKeyIndRecvQuery, isKeyIndOnlineQuery] at h ⊢

private theorem isKeyIndSendQuery_not_recv {S : Setup} {kq : KeyIndQuery S}
    (h : isKeyIndSendQuery (.inr kq)) : ¬ isKeyIndRecvQuery (.inr kq) := by
  cases kq <;> simp [isKeyIndSendQuery, isKeyIndRecvQuery] at h ⊢

private structure RemSched (S : Setup) where
  remNeed : Nat → Nat → Nat → Nat → Nat
  decAmtFn : KeyIndQuery S → Nat
  hRemStep : ∀ (kq : KeyIndQuery S) (qOn qTot qSend qRecv remChal rem' : Nat),
    (¬ isKeyIndOnlineQuery (.inr kq) ∨ 0 < qOn) → 0 < qTot →
    (¬ isKeyIndSendQuery (.inr kq) ∨ 0 < qSend) → (¬ isKeyIndRecvQuery (.inr kq) ∨ 0 < qRecv) →
    remNeed qOn qTot qSend qRecv ≤ remChal → remChal - decAmtFn kq ≤ rem' →
    remNeed (if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn) (qTot - 1)
      (if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend)
      (if isKeyIndRecvQuery (.inr kq) then qRecv - 1 else qRecv) ≤ rem'

private structure LoopPlugs {C : ChallengerOracle} {σ leanSt : Type}
    (X : StepCtx C σ) (L : LeanLoopSpec X.S σ leanSt) (embedChal : Bool)
    (initPlugDSL : InitPlugDSL C X.S) (decPlugDSL : DecPlugDSL C X.S) (RS : RemSched X.S) where
  hGenKem : ∀ st s₀, GenKemSim X embedChal st s₀ L.genKemLean
  hGenSlotsLen : ∀ st s₀ p, p ∈ support ((L.genKemLean st).run s₀) → p.1.2.2.length ≤ activeMSend X.S X.b
  hInitPlug : ∀ st onCnt remChal qOn qTot qSend qRecv s₀ kq,
    CoreCapInv X.S X.b st onCnt → isKeyIndSendQuery (.inr kq) →
    0 < qOn → 0 < qTot → 0 < qSend → RS.remNeed qOn qTot qSend qRecv ≤ remChal →
    InitPlugSim X st onCnt remChal (RS.decAmtFn kq) s₀ initPlugDSL L.initPlugLean (Bool × σ)
  hDecPlug : ∀ st onCnt remChal qOn qTot qSend qRecv s₀ kq,
    CoreCapInv X.S X.b st onCnt → isKeyIndRecvQuery (.inr kq) →
    0 < qOn → 0 < qTot → 0 < qRecv → RS.remNeed qOn qTot qSend qRecv ≤ remChal →
    DecPlugSim X st onCnt remChal (RS.decAmtFn kq) s₀ decPlugDSL L.decPlugLean (Bool × σ)

private theorem min_step_le {c qOn qTot qX M : Nat} {isOn isX : Prop} [Decidable isOn] [Decidable isX]
    (hB : c + min (min qOn qTot) qX ≤ M)
    (hOn : isX → isOn) (hOnPos : isOn → 0 < qOn) (hTotPos : 0 < qTot) (hXPos : isX → 0 < qX)
    {c' : Nat} (hc' : c' ≤ c + if isX then 1 else 0) :
    c' + min (min (if isOn then qOn - 1 else qOn) (qTot - 1)) (if isX then qX - 1 else qX) ≤ M := by
  by_cases hx : isX
  · have ho := hOn hx; have := hOnPos ho; have := hXPos hx; simp only [ho, hx, ↓reduceIte] at hc' ⊢; omega
  · simp only [hx, ↓reduceIte] at hc' ⊢; by_cases ho : isOn <;> simp only [ho, ↓reduceIte] <;> omega

private theorem sim_active_chal_loop {C : ChallengerOracle} {σ leanSt : Type}
    (X : StepCtx C σ) (L : LeanLoopSpec X.S σ leanSt) (hP : L.P = X.P)
    (hybridCheck embedChal : Bool)
    (initPlugDSL : InitPlugDSL C X.S) (decPlugDSL : DecPlugDSL C X.S)
    (RS : RemSched X.S) (LP : LoopPlugs X L embedChal initPlugDSL decPlugDSL RS) :
    let dslImpl := handlerImpl (C := pqKeyIndCodec X.S)
      (genericHandleC X.S X.b L.roMode L.allowRevealDh embedChal initPlugDSL decPlugDSL)
    let runD (oa : OracleComp (unifSpec + keyIndSpec X.S) Bool) (stV : (hndlStateT X.S).denote) (s₀ : σ) :=
      (simulateQ (chalFullImpl X.P X.cImpl)
        (do let (b', stV') ← (simulateQ dslImpl oa).run stV
            (hndlFinishC (C := C) X.S X.b hybridCheck).eval (.cons stV' (.cons b' .nil)))).run s₀
    let runL (oa : OracleComp (unifSpec + keyIndSpec X.S) Bool) (st : ActiveCoreState X.S) (s₀ : σ) :=
      (simulateQ L.leanImpl oa).run (L.mkLS st s₀) >>= fun (b', ls) =>
        (if activeAllTestedClean hybridCheck (L.projSt ls) then pure (b' == (L.projSt ls).secb) else $ᵗ Bool) >>=
          fun out => pure (out, L.projS ls)
    ∀ (oa : OracleComp (unifSpec + keyIndSpec X.S) Bool) (qOn qTot qSend qRecv : Nat)
      (st : ActiveCoreState X.S) (onCnt remChal : Nat) (s₀ : σ),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn → oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
      oa.IsQueryBoundP isKeyIndSendQuery qSend → oa.IsQueryBoundP isKeyIndRecvQuery qRecv →
      CoreCapInv X.S X.b st onCnt → onCnt + min qOn qTot ≤ activeMOn X.S X.b →
      st.sendCnt + min (min qOn qTot) qSend ≤ activeMSend X.S X.b →
      st.recvCnt + min (min qOn qTot) qRecv ≤ activeMRecv X.S X.b →
      RS.remNeed qOn qTot qSend qRecv ≤ remChal →
      runD oa (st.toV X.bStar X.sStar X.chalIn onCnt remChal) s₀ = runL oa st s₀ := by
  intro dslImpl runD runL oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro _ _ _ _ st onCnt remChal s₀ _ _ _ _ hInv _ _ _ _
      dsimp only [runD, runL]
      rw [simulateQ_pure (impl := dslImpl), simulateQ_pure (impl := L.leanImpl),
        StateT.run_pure (m := OracleComp (PrimBaseSpec + C.spec)), StateT.run_pure (m := ProbComp),
        pure_bind, pure_bind]
      dsimp only; rw [(L.hProj st s₀).1, (L.hProj st s₀).2]
      dsimp only [hndlFinishC, Comp.eval]
      rw [eAllTestedClean_eval hybridCheck (.var .zero)
        (.cons (st.toV X.bStar X.sStar X.chalIn onCnt remChal) (.cons (t := .bool) a .nil))
        st X.bStar X.sStar X.chalIn onCnt remChal rfl hInv.prins_le_MId hInv.spks_le_MSpk
        (hInv.sendEq ▸ hInv.sendLe) (hInv.recvEq ▸ hInv.recvLe)]
      cases activeAllTestedClean hybridCheck st with
      | false =>
          change (simulateQ (chalFullImpl X.P X.cImpl) ((sampBool (C := C)).eval _)).run s₀ = _
          simpa only [Bool.false_eq_true, ↓reduceIte] using sim_sampBool (C := C) X.P X.cImpl _ s₀
      | true =>
          change (simulateQ (chalFullImpl X.P X.cImpl) (pure ((eBoolEq (.var (.succ .zero)) (stSecb (.var .zero))).eval _))).run s₀ = _
          rw [eBoolEq_eval]
          simp only [Expr.eval, Env.get, stSecb, stCtrl, ActiveCoreState.toV, simulateQ_pure, StateT.run_pure, ↓reduceIte, pure_bind]
  | query_bind q k ih =>
      intro qOn qTot qSend qRecv st onCnt remChal s₀ hBOn hBTot hBSend hBRecv hInv hOnB hSendB hRecvB hRemB
      rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend hBRecv
      dsimp only [runD, runL]
      cases q with
      | inl u =>
          rw [simulateQ_bind (impl := dslImpl), simulateQ_query (impl := dslImpl),
            simulateQ_bind (impl := L.leanImpl), simulateQ_query (impl := L.leanImpl)]
          dsimp only [OracleQuery.input_query, OracleQuery.cont_query, dslImpl, handlerImpl, QueryImpl.add_apply_inl]
          rw [id_map, id_map, StateT.run_bind, StateT.run_bind, L.hLeanInl u st s₀]
          change ((simulateQ (chalFullImpl X.P X.cImpl)
            (((liftM (OracleSpec.query (spec := PrimBaseSpec + C.spec) (.inl (.inl u))) : OracleComp (PrimBaseSpec + C.spec) _) >>=
              fun v => (simulateQ dslImpl (k v)).run (st.toV X.bStar X.sStar X.chalIn onCnt remChal)) >>=
              fun p => (hndlFinishC (C := C) X.S X.b hybridCheck).eval (.cons p.2 (.cons p.1 .nil)))).run s₀) = _
          rw [bind_assoc, simulateQ_bind, StateT.run_bind]
          have hF : (simulateQ (chalFullImpl X.P X.cImpl)
              (liftM (OracleSpec.query (spec := PrimBaseSpec + C.spec) (.inl (.inl u))))).run s₀ =
              ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, s₀)) := rfl
          rw [hF]; simp only [bind_assoc, pure_bind]
          refine congrArg ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= ·) (funext fun v => ?_)
          have hOn' := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at hOn'
          have hTot' := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hTot'
          have hSend' := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at hSend'
          have hRecv' := hBRecv.2 v; simp only [isKeyIndRecvQuery, ↓reduceIte] at hRecv'
          exact ih v qOn qTot qSend qRecv st onCnt remChal s₀ hOn' hTot' hSend' hRecv' hInv hOnB hSendB hRecvB hRemB
      | inr kq =>
          have hTotPos : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
          have hOnP : isKeyIndOnlineQuery (.inr kq) → 0 < qOn := fun h => hBOn.1.resolve_left (not_not.mpr h)
          have hSendP : isKeyIndSendQuery (.inr kq) → 0 < qSend := fun h => hBSend.1.resolve_left (not_not.mpr h)
          have hRecvP : isKeyIndRecvQuery (.inr kq) → 0 < qRecv := fun h => hBRecv.1.resolve_left (not_not.mpr h)
          rw [simulateQ_bind (impl := dslImpl), simulateQ_query (impl := dslImpl),
            simulateQ_bind (impl := L.leanImpl), simulateQ_query (impl := L.leanImpl)]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, dslImpl, StateT.run_bind, bind_assoc]
          rw [simulateQ_bind, StateT.run_bind, L.hLeanInr kq st s₀, hP, bind_assoc]; simp only [pure_bind]
          exact sim_active_dispatch_step X L.roMode L.allowRevealDh embedChal initPlugDSL decPlugDSL
            L.genKemLean L.initPlugLean L.decPlugLean st onCnt remChal (RS.decAmtFn kq) kq s₀ hInv
            (fun h => by have := hOnP h; omega) (fun h => by have := hOnP (isKeyIndSendQuery_online h); have := hSendP h; omega)
            (fun h => by have := hOnP (isKeyIndRecvQuery_online h); have := hRecvP h; omega)
            (LP.hGenKem st s₀) (LP.hGenSlotsLen st s₀) (fun r => runD (k r)) (fun r => runL (k r))
            (fun resp st' rem' s₁ hInv' hSendLe' hRecvLe' hRem' => by
              have hOnB' : (onCnt + if isKeyIndOnlineQuery (.inr kq) then 1 else 0) +
                  min (if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn) (qTot - 1) ≤ activeMOn X.S X.b := by
                by_cases hO : isKeyIndOnlineQuery (.inr kq)
                · have := hOnP hO; simp only [hO, ↓reduceIte]; omega
                · simp only [hO, ↓reduceIte]; omega
              exact ih resp _ _ _ _ st' (onCnt + if isKeyIndOnlineQuery (.inr kq) then 1 else 0) rem' s₁
                (hBOn.2 resp) (hBTot.2 resp) (hBSend.2 resp) (hBRecv.2 resp) hInv' hOnB'
                (min_step_le hSendB isKeyIndSendQuery_online hOnP hTotPos hSendP hSendLe')
                (min_step_le hRecvB isKeyIndRecvQuery_online hOnP hTotPos hRecvP hRecvLe')
                (RS.hRemStep kq qOn qTot qSend qRecv remChal rem' hBOn.1 hTotPos hBSend.1 hBRecv.1 hRemB hRem'))
            (fun hS => LP.hInitPlug st onCnt remChal qOn qTot qSend qRecv s₀ kq hInv hS (hOnP (isKeyIndSendQuery_online hS)) hTotPos (hSendP hS) hRemB)
            (fun hR => LP.hDecPlug st onCnt remChal qOn qTot qSend qRecv s₀ kq hInv hR (hOnP (isKeyIndRecvQuery_online hR)) hTotPos (hRecvP hR) hRemB)

private theorem leanImpl_preserves_secb {S : Setup} {σ leanSt : Type} (L : LeanLoopSpec S σ leanSt) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (ls : leanSt) (p : Bool × leanSt),
      p ∈ support ((simulateQ L.leanImpl oa).run ls) → (L.projSt p.2).secb = (L.projSt ls).secb := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ hp; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
  | query_bind q k ih =>
      intro ls p hp
      rw [simulateQ_bind, simulateQ_query] at hp
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hp
      rcases hp with ⟨⟨r, ls₁⟩, h1, h2⟩
      rw [← L.hMk ls] at h1
      have hStep : (L.projSt ls₁).secb = (L.projSt ls).secb := by
        cases q with
        | inl u =>
            rw [L.hLeanInl] at h1; simp only [mem_support_bind_iff, mem_support_pure_iff] at h1
            rcases h1 with ⟨_, _, hEq⟩; cases hEq; rw [(L.hProj _ _).1]
        | inr kq =>
            rw [L.hLeanInr] at h1; simp only [mem_support_bind_iff, mem_support_pure_iff] at h1
            rcases h1 with ⟨⟨⟨resp', st'⟩, s'⟩, hD, hEq⟩; cases hEq
            rw [(L.hProj st' s').1]
            exact activeDispatch_preserves_secb (S := S) (σ := σ) (P := L.P) (roMode := L.roMode)
              (allowRevealDh := L.allowRevealDh) (genKem := L.genKemLean) (initPlug := L.initPlugLean)
              (decPlug := L.decPlugLean) (q := kq) (st := L.projSt ls) (s₀ := L.projS ls)
              (res := ((resp', st'), s')) hD
      exact (ih r ls₁ p h2).trans hStep

private theorem evalDistEq_secb_index_swap {M1 M2 : Nat} (h1 : 0 < M1) (h2 : 0 < M2)
    (fBody : Nat → Nat → Bool → ProbComp Bool) :
    (do let secb ← $ᵗ Bool; let bStar ← sampleIndex M1; let sStar ← sampleIndex M2; fBody bStar sStar secb) =ᵈ
    (letI : NeZero (M1 * M2) := ⟨Nat.ne_of_gt (Nat.mul_pos h1 h2)⟩
     do let k ← sampleFin (M1 * M2); let secb ← $ᵗ Bool; fBody (k.val / M2) (k.val % M2) secb) :=
  ((evalDistEq_bind_bind_swap ($ᵗ Bool : ProbComp Bool) (sampleIndex M1) fun secb bStar =>
      sampleIndex M2 >>= fun sStar => fBody bStar sStar secb).trans
    (EvalDistEq.bind_right (sampleIndex M1) fun bStar =>
      evalDistEq_bind_bind_swap ($ᵗ Bool : ProbComp Bool) (sampleIndex M2) fun secb sStar => fBody bStar sStar secb)).trans
    (evalDistEq_sampleIndex_prod h1 h2 fun bStar sStar => ($ᵗ Bool : ProbComp Bool) >>= fun secb => fBody bStar sStar secb)

private theorem sim_init_samples {C : ChallengerOracle} {σ : Type} {S : Setup} {b : QueryBudget}
    {Γ : List (Ty pqAtomicSig)} (P : Primitives) (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b)
    (chalInE : Expr pqAtomicOps (.nat :: .nat :: .bool :: Γ) kemChalInT)
    (chalInV : Bytes × Bytes × Bytes) (remInit : Nat) (ρ : Env Γ) (s₀ : σ)
    (hChal : ∀ secb bStar sStar, chalInE.eval (.cons sStar (.cons bStar (.cons secb ρ))) = chalInV) :
    (simulateQ (chalFullImpl P cImpl)
      ((bindV (C := C) sampBool fun secb =>
        bindV (sampIndex (max (activeMSpk S b) 1)) fun bStar =>
        bindV (sampIndex (max (activeMSend S b) 1)) fun sStar =>
        .ret (.pair .unit (mkState .nil .nil .nil .nil .nil .nil .nil .nil .nil
          (hv secb) (hv bStar) (hv sStar) chalInE (.nat 0) (.nat 0) (.nat 0) (.nat 0) (.nat remInit) .nil))).eval ρ)).run s₀ =
    (do let secb ← $ᵗ Bool; let bStar ← sampleIndex (activeMSpk S b); let sStar ← sampleIndex (activeMSend S b)
        pure (((), (ActiveCoreState.empty S secb).toV bStar sStar chalInV 0 remInit), s₀)) := by
  simp only [bindV, Comp.eval, simulateQ_bind, StateT.run_bind]
  refine Eq.trans (congrArg (· >>= _) (sim_sampBool (C := C) P cImpl ρ s₀)) ?_
  simp only [bind_assoc, pure_bind]
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun secb => ?_)
  refine Eq.trans (congrArg (· >>= _) (sim_sampIndex (C := C) P cImpl _ _ s₀)) ?_
  rw [Nat.max_eq_left hSpkPos]; simp only [bind_assoc, pure_bind]
  refine congrArg (sampleIndex (activeMSpk S b) >>= ·) (funext fun bStar => ?_)
  refine Eq.trans (congrArg (· >>= _) (sim_sampIndex (C := C) P cImpl _ _ s₀)) ?_
  rw [Nat.max_eq_left hSendPos]; simp only [bind_assoc, pure_bind]
  refine congrArg (sampleIndex (activeMSend S b) >>= ·) (funext fun sStar => ?_)
  simp only [mkState, hv, Expr.eval, Env.get, HExt.wk, hChal, ActiveCoreState.empty,
    ActiveCoreState.toV, List.map_nil, simulateQ_pure, StateT.run_pure]

private theorem sim_initPlug_lookup {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) (st : ActiveCoreState X.S) (onCnt remChal decAmt : Nat) (s₀ : σ)
    (hInv : CoreCapInv X.S X.b st onCnt)
    {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
    (stv : Var Δ (hndlStateT X.S)) (buv : Var Δ bundleT)
    (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
    (bu : PreKeyBundleInput) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
    (hStv : ρ.get stv = st.toV X.bStar X.sStar X.chalIn onCnt remChal) (hBuv : ρ.get buv = bundleV bu)
    (hD1 : ρ.get d1v = d1) (hD2 : ρ.get d2v = d2) (hD3 : ρ.get d3v = d3) (hD4 : ρ.get d4v = d4?)
    (slotBodyDSL : Comp pqAtomicOps (pqAuthChalIface C)
      (PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ)
      (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))))
    (slotBodyLean : ActiveSpk → ActiveKemSlot → StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)))
    (fD : Option (Bytes × drKeyT.denote × Nat × List prfCacheEntryT.denote) × σ → ProbComp α)
    (fL : Option (Bytes × DRKey × List ActivePrfEntry) × σ → ProbComp α)
    (hk : ∀ res rem' s₁, remChal - decAmt ≤ rem' →
      (∀ ct dk c', res = some (ct, dk, c') → c'.length ≤ st.prfCache.length + 1) →
      fD (res.map fun (ct, dk, c') => (ct, (drKeyV dk, (rem', c'.map activePrfEntryToV))), s₁) = fL (res, s₁))
    (hSlot : ∀ (bKey : Nat × Nat) (bE : ActiveSpk) (slot : ActiveKemSlot),
      bE.revSlots.length ≤ activeMSend X.S X.b →
      ((simulateQ (chalFullImpl X.P X.cImpl)
          (slotBodyDSL.eval (.cons slot.ct (.cons slot.toV (.cons bE.toV (.cons (bKey, bE.toV) ρ)))))).run s₀ >>= fD) =
      ((slotBodyLean bE slot).run s₀ >>= fL)) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
      ((caseOptV (.findB (activeMSpk X.S X.b) (stSpks (hv stv))
          (ePbEq 1568 1568 (wkE (buPqspkB (hv buv))) (sePqPk (.snd (.var .zero)))))
        (bindV sampBytes32 fun coins =>
         bindV (qPrim (C := C) .kemEncaps (.pair (buPqspkB (hv buv)) (hv coins))) fun enc? =>
         caseOptV (hv enc?) (.ret .none) fun p =>
         letV (.fst (hv p)) fun ss =>
         bindV (deriveRealHkdfC (wkV d1v) (wkV d2v) (wkV d3v) ss (wkV d4v)) fun dk =>
         .ret (.some (.pair (.snd (hv p)) (.pair (hv dk) (.pair (stRemChal (hv stv)) (stPrfCache (hv stv)))))))
        fun bHit =>
        letV (.snd (hv bHit)) fun bE =>
        caseOptV (.findB (activeMSend X.S X.b) (seSlots (hv bE)) (.eqN (ksSIdx (.var .zero)) (wkE (stSendCnt (hv stv)))))
          (.ret .none) fun slot =>
        letV (ksCt (hv slot)) fun _ => slotBodyDSL).eval ρ)).run s₀ >>= fD) =
    (((match st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
       | none => do
           let coins ← StateT.lift sampleBytes32
           match X.P.kemEncaps bu.pqspkB coins with
           | none => return none
           | some (ss, ct) => return some (ct, X.P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache)
       | some (_, bE) =>
           match bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
           | none => return none
           | some slot => slotBodyLean bE slot : StateT σ ProbComp _).run s₀) >>= fL) := by
  have hLenS := hInv.spks_le_MSpk
  simp only [caseOptV, Comp.eval, Expr.eval, Env.get, hv, HExt.wk, hStv, hBuv, stSpks, stKeys,
    ActiveCoreState.toV, buPqspkB, bundleV, ePbEq, pqOp, sePqPk, wkE_eval, pqAtomicOps, AtomicPureOp.eval]
  rw [list_take_map_len _ hLenS, list_find?_map]
  rw [show (List.find? (fun p : (Nat × Nat) × ActiveSpk => bu.pqspkB == p.2.toV.2.2.1) st.spkBundles) =
      st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk from rfl]
  cases hFindB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
  | none =>
      simp only [Option.map_none, bindV, letV, Comp.eval, simulateQ_bind, StateT.run_bind, StateT.run_lift, bind_assoc]
      rw [sim_sampBytes32 X.P X.cImpl]; simp only [bind_assoc, pure_bind]
      refine congrArg (sampleBytes32 >>= ·) (funext fun coins => ?_)
      qprim_step X, [buPqspkB, HExt.wk, hBuv, bundleV]
      cases X.P.kemEncaps bu.pqspkB coins with
      | none =>
          simp only [simulateQ_pure, StateT.run_pure, pure_bind]
          exact hk none remChal s₀ (Nat.sub_le _ _) (by simp)
      | some p =>
          rcases p with ⟨ss, ct⟩
          simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
          rw [sim_deriveRealHkdfC X.P X.cImpl]
          simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv, stRemChal, stPrfCache,
            stCtrs, stCtrl, ActiveCoreState.toV, pure_bind]
          exact hk (some (ct, X.P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss), st.prfCache))
            remChal s₀ (Nat.sub_le _ _) (fun _ _ _ h => by cases h; exact Nat.le_succ _)
  | some bPair =>
      rcases bPair with ⟨bKey, bE⟩
      have hSlotsLen : bE.revSlots.length ≤ activeMSend X.S X.b := hInv.slotsLen (bKey, bE) (List.mem_of_find?_eq_some hFindB)
      simp only [Option.map_some, letV, Comp.eval, Expr.eval, Env.get, seSlots, pure_bind, ksSIdx]
      rw [show (bE.toV.2.2.2.2.take (activeMSend X.S X.b)).find? _ =
          (bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt).map ActiveKemSlot.toV from
        list_take_map_find? hSlotsLen ActiveKemSlot.toV _ (fun sl => sl.sIdx == st.sendCnt) fun sl => by
          simp only [wkE_eval, stSendCnt, stCtrs, stCtrl, Expr.eval, Env.get, hStv, ActiveCoreState.toV, ActiveKemSlot.toV]
          by_cases h : sl.sIdx = st.sendCnt <;> simp [h]]
      cases bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
      | none =>
          simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
          exact hk none remChal s₀ (Nat.sub_le _ _) (by simp)
      | some slot =>
          simp only [Option.map_some, Expr.eval, Env.get, ksCt, ActiveKemSlot.toV]
          exact hSlot bKey bE slot hSlotsLen

private theorem sim_kemDecaps_hkdf {C : ChallengerOracle} {σ α : Type}
    (X : StepCtx C σ) {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
    (stv : Var Δ (hndlStateT X.S)) (bEv : Var Δ spkEntryT) (hv_ : Var Δ hdrT)
    (d1v d2v d3v : Var Δ (PB 32)) (d4v : Var Δ (.opt (PB 32)))
    (st : ActiveCoreState X.S) (onCnt remChal : Nat) (s₀ : σ)
    (bE : ActiveSpk) (hdr : HandshakeHdr) (d1 d2 d3 : Bytes) (d4? : Option Bytes)
    (hStv : ρ.get stv = st.toV X.bStar X.sStar X.chalIn onCnt remChal)
    (hBEv : ρ.get bEv = bE.toV) (hHv : ρ.get hv_ = hdrV hdr)
    (hD1 : ρ.get d1v = d1) (hD2 : ρ.get d2v = d2) (hD3 : ρ.get d3v = d3) (hD4 : ρ.get d4v = d4?)
    (fD : (Option drKeyT.denote × Nat × List prfCacheEntryT.denote) × σ → ProbComp α)
    (fL : (Option DRKey × List ActivePrfEntry) × σ → ProbComp α)
    (hk : ∀ res rem' s₁, remChal - 1 ≤ rem' →
      (res.1 = none → res.2.length ≤ st.prfCache.length) →
      (∀ dk, res.1 = some dk → res.2.length ≤ st.prfCache.length + 1) →
      fD ((res.1.map drKeyV, (rem', res.2.map activePrfEntryToV)), s₁) = fL (res, s₁)) :
    ((simulateQ (chalFullImpl X.P X.cImpl)
      ((bindV (C := C) (qPrim .kemDecaps (.pair (sePqSk (hv bEv)) (hdKemCt (hv hv_)))) fun ss? =>
        caseOptV (hv ss?) (.ret (.pair .none (.pair (stRemChal (hv stv)) (stPrfCache (hv stv))))) fun ss =>
        bindV (deriveRealHkdfC (wkV d1v) (wkV d2v) (wkV d3v) ss (wkV d4v)) fun dk =>
        .ret (.pair (.some (hv dk)) (.pair (stRemChal (hv stv)) (stPrfCache (hv stv))))).eval ρ)).run s₀ >>= fD) =
    (((match X.P.kemDecaps bE.pqSk hdr.kemCt with
        | none => return (none, st.prfCache)
        | some ss => return (some (X.P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache) :
        StateT σ ProbComp _).run s₀) >>= fL) := by
  simp only [bindV, caseOptV, hv, Comp.eval, simulateQ_bind, StateT.run_bind]
  qprim_step X, [sePqSk, hdKemCt, HExt.wk, hBEv, hHv, ActiveSpk.toV, hdrV]
  cases X.P.kemDecaps bE.pqSk hdr.kemCt with
  | none =>
      simp only [Expr.eval, Env.get, hStv, stRemChal, stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV,
        simulateQ_pure, StateT.run_pure, pure_bind]
      exact hk (none, st.prfCache) remChal s₀ (Nat.sub_le _ _) (fun _ => le_rfl) (by simp)
  | some ss =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      rw [sim_deriveRealHkdfC X.P X.cImpl]
      simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv, stRemChal, stPrfCache,
        stCtrs, stCtrl, ActiveCoreState.toV, pure_bind]
      exact hk (some (X.P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)
        remChal s₀ (Nat.sub_le _ _) (by simp) (fun _ _ => Nat.le_succ _)

private abbrev kemDecImplS (P : Primitives) (skStar ctStar : Bytes) :
    QueryImpl kemCcaOracle.spec (StateT Unit ProbComp) := fun q => StateT.lift
  (if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1))

private theorem sim_kemCcaInitPlug {S : Setup} {α : Type}
    (P : Primitives) (b : QueryBudget) (pkStar skStar ctStar ssStar : Bytes) (bStar sStar : Nat)
    (st : ActiveCoreState S) (onCnt remChal decAmt : Nat) (hInv : CoreCapInv S b st onCnt) :
    InitPlugSim (C := kemCcaOracle) ⟨S, P, b, kemDecImplS P skStar ctStar, bStar, sStar, (pkStar, ctStar, ssStar)⟩
      st onCnt remChal decAmt () (kemCcaInitPlug S b) (kemInitPlugLean S P (activeMSend S b) bStar sStar) α := by
  intro Δ ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? kD kL hStv hBuv hD1 hD2 hD3 hD4 hk
  let X : StepCtx kemCcaOracle Unit := ⟨S, P, b, kemDecImplS P skStar ctStar, bStar, sStar, (pkStar, ctStar, ssStar)⟩
  refine sim_initPlug_lookup X st onCnt remChal decAmt () hInv ρ stv buv d1v d2v d3v d4v
    bu d1 d2 d3 d4? hStv hBuv hD1 hD2 hD3 hD4 _ _ kD kL hk fun bKey bE slot hSlotsLen => ?_
  let ρ4 : Env (PB 1568 :: kemSlotT :: spkEntryT :: (.prod (.prod .nat .nat) spkEntryT) :: Δ) :=
    .cons slot.ct (.cons slot.toV (.cons bE.toV (.cons (bKey, bE.toV) ρ)))
  simp only [letV, bindV, Comp.eval, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
  rw [bind_assoc]
  refine Eq.trans (congrArg (· >>= _) (sim_deriveRealHkdfC (C := kemCcaOracle) P (kemDecImplS P skStar ctStar) _ _ _ _ _ _ ())) ?_
  rw [pure_bind]
  have hCase : ((eFirstSlotBelow (activeMSend S b) (seSlots (.var (.succ (.succ .zero))))
      (seBIdx (.var (.succ (.succ .zero))))
      (.add (.add (.mulK (activeMSend S b) (stBStar (.var (.succ (.succ (.succ (.succ stv)))))))
        (stSStar (.var (.succ (.succ (.succ (.succ stv))))))) (.nat 1))
      (.var .zero)).caseOpt (ksSs0 (.var (.succ .zero))) (ksRandSs (.var .zero))).eval ρ4 =
      match activeFirstSlotBelow (activeMSend S b) bE.revSlots bE.bIdx (bStar * activeMSend S b + sStar + 1) slot.ct with
      | none => slot.ss0 | some hit => hit.randSs := by
    dsimp only [Expr.eval]
    rw [eFirstSlotBelow_eval (activeMSend S b) _ _ _ _ ρ4 bE.revSlots (by simp [ρ4, seSlots, Expr.eval, Env.get, ActiveSpk.toV]) hSlotsLen]
    simp only [ρ4, Expr.eval, Env.get, seBIdx, stBStar, stSStar, stCtrl, hStv, ActiveSpk.toV, ActiveCoreState.toV, Nat.mul_comm]
    cases activeFirstSlotBelow (activeMSend S b) bE.revSlots bE.bIdx (bStar * activeMSend S b + sStar + 1) slot.ct <;> rfl
  dsimp only [hv, wkV, HExt.wk, Env.get]; dsimp only [ρ4] at hCase; rw [hCase]
  simp only [Expr.eval, Env.get, hD1, hD2, hD3, hD4, hStv, stRemChal, stPrfCache, stCtrs, stCtrl, ActiveCoreState.toV]
  exact hk (some (slot.ct, P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? _), st.prfCache))
    remChal () (Nat.sub_le _ _) (fun _ _ _ h => by cases h; exact Nat.le_succ _)

private theorem sim_kemCca_dec_query (P : Primitives) (skStar ctStar ct : Bytes) :
    (simulateQ (chalFullImpl (SC := kemCcaOracle.spec) P (kemDecImplS P skStar ctStar))
      ((fun x => kemCcaOracle.dec () ct x) <$>
        (liftM ((SignalPqxdh.PrimBaseSpec + kemCcaOracle.spec).query (.inr (kemCcaOracle.enc () ct))) :
          OracleComp (SignalPqxdh.PrimBaseSpec + kemCcaOracle.spec) _))).run () =
    pure (if (ct == ctStar || ct.length != kyberCtLen) = true then none else P.kemDecaps skStar ct, ()) := by
  rw [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_query]
  simp only [Function.comp_def, OracleQuery.input_query, OracleQuery.cont_query,
    StateT.run_bind, id_map, simulateQ_pure, StateT.run_pure]
  have hq : ((chalFullImpl (SC := kemCcaOracle.spec) P (kemDecImplS P skStar ctStar))
      (.inr (kemCcaOracle.enc () ct))).run () =
      ((if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)) >>=
        fun r => pure (r, ())) := rfl
  rw [hq]
  cases ct == ctStar || ct.length != kyberCtLen <;> simp [kemCcaOracle]

private theorem sim_kemCcaDecPlug {S : Setup} {α : Type}
    (P : Primitives) (b : QueryBudget) (pkStar skStar ctStar ssStar : Bytes) (bStar sStar : Nat)
    (st : ActiveCoreState S) (onCnt remChal : Nat) (hRPos : 0 < remChal) :
    DecPlugSim (C := kemCcaOracle) ⟨S, P, b, kemDecImplS P skStar ctStar, bStar, sStar, (pkStar, ctStar, ssStar)⟩
      st onCnt remChal 1 () (kemCcaDecPlug S b) (kemDecPlugLean S P (activeMSend S b) bStar sStar skStar ctStar) α := by
  intro Δ ρ stv bEv hv_ d1v d2v d3v d4v bE hdr d1 d2 d3 d4? kD kL hStv hBEv hHv hD1 hD2 hD3 hD4 hbSlots hk
  let X : StepCtx kemCcaOracle Unit := ⟨S, P, b, kemDecImplS P skStar ctStar, bStar, sStar, (pkStar, ctStar, ssStar)⟩
  dsimp only [kemCcaDecPlug, kemDecPlugLean, caseOptV, Comp.eval, hv, HExt.wk]
  rw [eFirstSlotBelow_eval (activeMSend S b) _ _ _ _ ρ bE.revSlots (by simp [seSlots, Expr.eval, hBEv, ActiveSpk.toV]) hbSlots]
  have hBIdxV : (seBIdx (.var bEv)).eval ρ = bE.bIdx := by simp [seBIdx, Expr.eval, hBEv, ActiveSpk.toV]
  have hCtV : (hdKemCt (.var hv_)).eval ρ = hdr.kemCt := by simp [hdKemCt, Expr.eval, hHv, hdrV]
  simp only [Expr.eval, stBStar, stSStar, stCtrl, hStv, ActiveCoreState.toV, Nat.mul_comm, hBIdxV, hCtV]
  cases activeFirstSlotBelow (activeMSend S b) bE.revSlots bE.bIdx (bStar * activeMSend S b + sStar + 1) hdr.kemCt with
  | some hit =>
      simp only [Option.map_some, letV, bindV, Comp.eval, Expr.eval, Env.get, ksRandSs,
        ActiveKemSlot.toV, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
        (sim_deriveRealHkdfC (C := kemCcaOracle) P (kemDecImplS P skStar ctStar) _ _ _ _ _ _ ()))) ?_
      simp only [wkV, Expr.eval, Env.get, HExt.wk, hD1, hD2, hD3, hD4, hStv, stRemChal, stPrfCache,
        stCtrs, stCtrl, ActiveCoreState.toV, pure_bind]
      exact hk (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? hit.randSs)), st.prfCache)
        remChal () (Nat.sub_le _ _) (by simp) (fun _ _ => Nat.le_succ _)
  | none =>
      simp only [Option.map_none]
      by_cases hBStar : bE.bIdx = bStar
      · simp only [hBStar, decide_true, beq_self_eq_true, ↓reduceIte, hRPos, letV, bindV,
          Comp.eval, simulateQ_bind, StateT.run_bind, pure_bind,
          Expr.eval, stRemChal, stCtrs, stCtrl, hStv, ActiveCoreState.toV]
        have hCt2 : (hdKemCt (.var (.succ hv_))).eval (.cons (t := .nat) (remChal - 1) ρ) = hdr.kemCt := by
          simpa [hdKemCt, Expr.eval, Env.get] using hCtV
        refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
          ((sim_kemCca_dec_query P skStar ctStar _).trans (congrArg (fun ct =>
            pure (if (ct == ctStar || ct.length != kyberCtLen) = true then none else P.kemDecaps skStar ct, ())) hCt2)))) ?_
        refine Eq.trans (congrArg (· >>= _) (pure_bind _ _)) ?_
        cases (if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none else P.kemDecaps skStar hdr.kemCt) with
        | none =>
            refine Eq.trans (congrArg (· >>= _) (congrArg (fun m => StateT.run m ()) (simulateQ_pure _ _))) ?_
            simp only [StateT.run_pure, pure_bind, Expr.eval, stPrfCache, stCtrl]
            change kD ((none, remChal - 1, (ρ.get stv).2.2.2.2.2.2.2), ()) = _
            rw [hStv]; exact hk (none, st.prfCache) (remChal - 1) () le_rfl (fun _ => le_rfl) (by simp)
        | some ss =>
            refine Eq.trans (congrArg (· >>= _) ((congrArg (fun m => StateT.run m ()) (simulateQ_bind _ _ _)).trans (by
              rw [StateT.run_bind, sim_deriveRealHkdfC (C := kemCcaOracle) P (kemDecImplS P skStar ctStar)]))) ?_
            simp only [pure_bind, simulateQ_pure, StateT.run_pure, Expr.eval, stPrfCache, stCtrl]
            change kD ((some (drKeyV (P.hkdfDerive96 (buildSecrets (ρ.get d1v) (ρ.get d2v) (ρ.get d3v) (ρ.get d4v) ss))),
              remChal - 1, (ρ.get stv).2.2.2.2.2.2.2), ()) = _
            rw [hD1, hD2, hD3, hD4, hStv]
            exact hk (some (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? ss)), st.prfCache)
              (remChal - 1) () le_rfl (by simp) (fun _ _ => Nat.le_succ _)
      · have hBF : (bE.bIdx == bStar) = false := beq_false_of_ne hBStar
        simp only [hBStar, hBF, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact sim_kemDecaps_hkdf X ρ stv bEv hv_ d1v d2v d3v d4v st onCnt remChal () bE hdr d1 d2 d3 d4?
          hStv hBEv hHv hD1 hD2 hD3 hD4 kD kL hk

private theorem sim_active_red_run {C : ChallengerOracle} {σ leanSt : Type}
    {S : Setup} {P : Primitives} {b : QueryBudget} {Γ : List (Ty pqAtomicSig)}
    (cImpl : QueryImpl C.spec (StateT σ ProbComp))
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b)
    (roMode allowRevealDh hybridCheck embedChal bBit : Bool) (A : BoundedAdv (KeyIndAdversary S) b)
    (chalInE : Expr pqAtomicOps (.nat :: .nat :: .bool :: Γ) kemChalInT)
    (chalInV : Bytes × Bytes × Bytes) (remInit : Nat) (ρ : Env Γ) (s₀ : σ)
    (hChal : ∀ secb bStar sStar, chalInE.eval (.cons sStar (.cons bStar (.cons secb ρ))) = chalInV)
    (initPlugDSL : InitPlugDSL C S) (decPlugDSL : DecPlugDSL C S)
    (L : Nat → Nat → LeanLoopSpec S σ leanSt)
    (hLP : ∀ bStar sStar, (L bStar sStar).P = P)
    (hLRo : ∀ bStar sStar, (L bStar sStar).roMode = roMode)
    (hLRev : ∀ bStar sStar, (L bStar sStar).allowRevealDh = allowRevealDh)
    (RS : RemSched S) (hRemInit : RS.remNeed b.q_on b.q_total S.N_send_tot S.N_recv_tot ≤ remInit)
    (LP : ∀ bStar sStar, LoopPlugs ⟨S, P, b, cImpl, bStar, sStar, chalInV⟩ (L bStar sStar) embedChal initPlugDSL decPlugDSL RS) :
    let initC : Comp pqAtomicOps (pqAuthChalIface C) Γ (.prod .unit (hndlStateT S)) :=
      bindV sampBool fun secb => bindV (sampIndex (max (activeMSpk S b) 1)) fun bStar =>
      bindV (sampIndex (max (activeMSend S b) 1)) fun sStar =>
      .ret (.pair .unit (mkState .nil .nil .nil .nil .nil .nil .nil .nil .nil
        (hv secb) (hv bStar) (hv sStar) chalInE (.nat 0) (.nat 0) (.nat 0) (.nat 0) (.nat remInit) .nil))
    let dslImpl := handlerImpl (C := pqKeyIndCodec S)
      (genericHandleC S b roMode allowRevealDh embedChal initPlugDSL decPlugDSL)
    ((simulateQ (chalFullImpl P cImpl)
      (do let (_, st0) ← initC.eval ρ
          let (b', st') ← (simulateQ dslImpl A.1.run).run st0
          (hndlFinishC (C := C) S b hybridCheck).eval (.cons st' (.cons b' .nil)))).run s₀ >>=
      fun p => pure (p.1 == bBit)) =ᵈ
    (letI : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
     sampleFin (activeMSpk S b * activeMSend S b) >>= fun k =>
       ($ᵗ Bool : ProbComp Bool) >>= fun secb =>
         (simulateQ (L (k.val / activeMSend S b) (k.val % activeMSend S b)).leanImpl A.1.run).run
           ((L (k.val / activeMSend S b) (k.val % activeMSend S b)).mkLS (ActiveCoreState.empty S secb) s₀) >>= fun p =>
             (if activeAllTestedClean hybridCheck ((L (k.val / activeMSend S b) (k.val % activeMSend S b)).projSt p.2)
               then pure (p.1 == secb) else $ᵗ Bool) >>= fun z => pure (z == bBit)) := by
  intro initC dslImpl
  let fBody : Nat → Nat → Bool → ProbComp Bool := fun bStar sStar secb =>
    (simulateQ (L bStar sStar).leanImpl A.1.run).run ((L bStar sStar).mkLS (ActiveCoreState.empty S secb) s₀) >>=
    fun p => (if activeAllTestedClean hybridCheck ((L bStar sStar).projSt p.2) then pure (p.1 == secb) else $ᵗ Bool) >>=
      fun z => pure (z == bBit)
  have hUnfold :
      ((simulateQ (chalFullImpl P cImpl)
        (do let (_, st0) ← initC.eval ρ
            let (b', st') ← (simulateQ dslImpl A.1.run).run st0
            (hndlFinishC (C := C) S b hybridCheck).eval (.cons st' (.cons b' .nil)))).run s₀ >>=
        fun p => pure (p.1 == bBit)) =
      (do let secb ← $ᵗ Bool; let bStar ← sampleIndex (activeMSpk S b); let sStar ← sampleIndex (activeMSend S b); fBody bStar sStar secb) := by
    rw [simulateQ_bind, StateT.run_bind, sim_init_samples (C := C) P cImpl hSpkPos hSendPos chalInE chalInV remInit ρ s₀ hChal]
    simp only [bind_assoc, pure_bind]
    refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun secb => ?_)
    refine congrArg (sampleIndex (activeMSpk S b) >>= ·) (funext fun bStar => ?_)
    refine congrArg (sampleIndex (activeMSend S b) >>= ·) (funext fun sStar => ?_)
    let X : StepCtx C σ := ⟨S, P, b, cImpl, bStar, sStar, chalInV⟩
    have hRun := sim_active_chal_loop X (L bStar sStar) (hLP bStar sStar) hybridCheck embedChal
      initPlugDSL decPlugDSL RS (LP bStar sStar)
      A.1.run b.q_on b.q_total S.N_send_tot S.N_recv_tot (ActiveCoreState.empty S secb) 0 remInit s₀
      A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (CoreCapInv.empty S b secb)
      (by simp [X, activeMOn]) (by simp [X, ActiveCoreState.empty, activeMSend, activeMOn])
      (by simp [X, ActiveCoreState.empty, activeMRecv, activeMOn]) hRemInit
    rw [hLRo bStar sStar, hLRev bStar sStar] at hRun
    have hEq1 := congrArg (fun m => m >>= fun p => pure (p.1 == bBit)) hRun
    simp only [bind_assoc, pure_bind] at hEq1
    refine Eq.trans hEq1 (bind_congr_of_forall_mem_support _ fun p hp => ?_)
    have hP := leanImpl_preserves_secb (L bStar sStar) A.1.run ((L bStar sStar).mkLS (ActiveCoreState.empty S secb) s₀) p hp
    rw [((L bStar sStar).hProj _ _).1] at hP; rw [hP]; rfl
  rw [hUnfold]; exact evalDistEq_secb_index_swap hSpkPos hSendPos fBody

theorem evalDist_kemIndCcaExp_dslKemCcaAdv {S : Setup} {P : Primitives} {b : QueryBudget}
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b)
    (roMode allowRevealDh hybridCheck : Bool) (A : BoundedAdv (KeyIndAdversary S) b) :
    letI : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
    kemIndCcaExp P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) =ᵈ
      (do let bBit ← $ᵗ Bool
          let k ← sampleFin (activeMSpk S b * activeMSend S b)
          let z ← activeKemChalRun S P b roMode allowRevealDh hybridCheck A.1
            (k.val / activeMSend S b) (k.val % activeMSend S b) bBit
          pure (z == bBit)) := by
  let : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
  let Ms := activeMSend S b; let M := activeMSpk S b * Ms
  let R := hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck
  unfold kemIndCcaExp dslKemCcaAdv CostedReduction.eval activeKemChalRun; dsimp only
  refine EvalDistEq.bind_right ($ᵗ Bool) fun bBit => ?_
  have hStepInner : ∀ (pkStar skStar rStar : Bytes),
      (match P.kemEncaps pkStar rStar with
       | some (ss0, ctStar) => do
           let ss1 ← sampleBytes32
           let decImpl : QueryImpl kemCcaSpec ProbComp := fun q =>
             if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1)
           let b' ← simulateQ (primBaseImpl P + decImpl)
             (do let initR ← R.init.eval (.cons (pkStar, ctStar, if bBit then ss0 else ss1) .nil)
                 let runR ← (simulateQ R.impl A.1.run).run initR.2
                 R.finish.eval (.cons runR.2 (.cons runR.1 .nil)))
           return (b' == bBit)
       | _ => $ᵗ Bool) =ᵈ
      (do let k ← sampleFin M
          match P.kemEncaps pkStar rStar with
          | none => do let z ← $ᵗ Bool; pure (z == bBit)
          | some (ss0, ctStar) =>
              sampleBytes32 >>= fun ss1 => ($ᵗ Bool : ProbComp Bool) >>= fun secb =>
                (simulateQ (activeKemChalImpl P Ms roMode allowRevealDh (k.val / Ms) (k.val % Ms)
                  pkStar skStar ctStar (if bBit then ss0 else ss1)) A.1.run).run
                  (ActiveCoreState.empty S secb) >>= fun p =>
                    (if activeAllTestedClean hybridCheck p.2 then pure (p.1 == secb) else $ᵗ Bool) >>= fun z => pure (z == bBit)) := by
    intro pkStar skStar rStar
    cases P.kemEncaps pkStar rStar with
    | none =>
        simpa [map_eq_bind_pure_comp, bind_pure] using
          ((evalDistEq_uniformBool_beq bBit).symm).trans
            ((evalDistEq_bind_const (sampleFin M) (do let z ← $ᵗ Bool; pure (z == bBit))).symm)
    | some p =>
        rcases p with ⟨ss0, ctStar⟩
        refine (EvalDistEq.bind_right sampleBytes32 fun ss1 => ?_).trans
          (evalDistEq_bind_bind_swap sampleBytes32 (sampleFin M) _)
        let ssStar := if bBit then ss0 else ss1
        let decImpl : QueryImpl kemCcaSpec ProbComp := fun q =>
          if q.1 == ctStar || q.1.length != kyberCtLen then pure none else pure (P.kemDecaps skStar q.1)
        dsimp only; rw [simulateQ_sum_eq_stateT_unit P decImpl]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        let L : Nat → Nat → LeanLoopSpec S Unit (ActiveCoreState S) := fun bStar sStar =>
          { P, roMode, allowRevealDh,
            genKemLean := fun st =>
              if st.spkCnt == bStar then do
                let slots ← StateT.lift (genChalSlotsLean P Ms pkStar ctStar ssStar sStar); return (pkStar, [], slots)
              else do
                let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
                let slots ← StateT.lift (genNormalSlotsLean P Ms pqPk); return (pqPk, pqSk, slots),
            initPlugLean := kemInitPlugLean S P Ms bStar sStar,
            decPlugLean := kemDecPlugLean S P Ms bStar sStar skStar ctStar,
            mkLS := fun st _ => st, projSt := id, projS := fun _ => (),
            hProj := fun _ _ => ⟨rfl, rfl⟩, hMk := fun _ => rfl,
            leanImpl := activeKemChalImpl P Ms roMode allowRevealDh bStar sStar pkStar skStar ctStar ssStar,
            hLeanInl := fun _ _ _ => rfl,
            hLeanInr := fun _ _ _ => by
              simp only [activeKemChalImpl, activeKemChalStep, QueryImpl.add_apply_inr, StateT.run_mk,
                map_eq_bind_pure_comp, Function.comp_def] }
        let RS : RemSched S :=
          { remNeed := fun qOn qTot _ qRecv => min (min qOn qTot) qRecv,
            decAmtFn := fun kq => if isKeyIndRecvQuery (.inr kq) then 1 else 0,
            hRemStep := fun kq qOn qTot _ qRecv remChal rem' hO hT _ hR hB hRm => by
              have h := min_step_le (c := 0) (M := remChal) (by omega : 0 + min (min qOn qTot) qRecv ≤ remChal)
                isKeyIndRecvQuery_online (fun h => hO.resolve_left (not_not.mpr h)) hT (fun h => hR.resolve_left (not_not.mpr h))
                (c' := if isKeyIndRecvQuery (.inr kq) then 1 else 0) (by omega)
              by_cases hr : isKeyIndRecvQuery (.inr kq) <;> simp only [hr, ↓reduceIte] at h hRm ⊢ <;> omega }
        exact sim_active_red_run (C := kemCcaOracle) (kemDecImplS P skStar ctStar) hSpkPos hSendPos
          roMode allowRevealDh hybridCheck true bBit A
          (hv (.zero : Var [kemChalInT] kemChalInT)) (pkStar, ctStar, ssStar) (hndlKemDecQueryBudget S b)
          (.cons (t := kemChalInT) (pkStar, ctStar, ssStar) .nil) () (fun _ _ _ => rfl)
          (kemCcaInitPlug S b) (kemCcaDecPlug S b) L (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          RS (by simp [RS, hndlKemDecQueryBudget]) fun bStar sStar =>
          { hGenKem := fun st _ => by simp only [L, Ms, GenKemSim, Bool.true_and, beq_iff_eq]; by_cases hEq : st.spkCnt = bStar <;> simp [hEq, StateT.run_bind, StateT.run_lift],
            hGenSlotsLen := fun st _ p hp => by
              dsimp only [L] at hp; by_cases hEq : st.spkCnt = bStar
              · simp only [hEq, beq_self_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨⟨_, _⟩, hS, rfl⟩
                exact genChalSlotsLean_length_le (by simpa [mem_support_bind_iff, mem_support_pure_iff] using hS)
              · have hF : (st.spkCnt == bStar) = false := beq_false_of_ne hEq
                simp only [hF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨⟨_, _⟩, _, ⟨_, _⟩, hS, rfl⟩
                exact genNormalSlotsLean_length_le (by simpa [mem_support_bind_iff, mem_support_pure_iff] using hS),
            hInitPlug := fun st onCnt remChal _ _ _ _ _ _ hInv _ _ _ _ _ =>
              sim_kemCcaInitPlug P b pkStar skStar ctStar ssStar bStar sStar st onCnt remChal _ hInv,
            hDecPlug := fun st onCnt remChal _ _ _ _ _ _ _ hR _ _ _ hRm => by
              simp only [RS, hR, ↓reduceIte] at hRm ⊢
              exact sim_kemCcaDecPlug P b pkStar skStar ctStar ssStar bStar sStar st onCnt remChal (by omega) }
  exact (EvalDistEq.bind_right (sampleKemKeyGen P) fun kp =>
    (EvalDistEq.bind_right sampleCoins32 fun rStar => hStepInner kp.1 kp.2 rStar).trans
      (evalDistEq_bind_bind_swap sampleCoins32 (sampleFin M) _)).trans
    ((evalDistEq_bind_bind_swap (sampleKemKeyGen P) (sampleFin M) _).trans
      (EvalDistEq.bind_right (sampleFin M) fun k => by
        simp only [bind_assoc]
        refine EvalDistEq.bind_right (sampleKemKeyGen P) fun kp => EvalDistEq.bind_right sampleCoins32 fun rStar => ?_
        cases P.kemEncaps kp.1 rStar with | none => rfl | some _ => simp only [bind_assoc]; rfl))

private abbrev prfChalImpl (P : Primitives) (bBit : Bool) (ssChal : Bytes) :
    QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) := fun q => do
  if bBit then return P.hkdfDerive96 (q.buildIkm ssChal)
  else
    let cache ← get
    match cache.find? fun (q', _) => q' == q with
    | some (_, dk) => return dk
    | none => let dk ← liftM sampleDRKey96; set ((q, dk) :: cache); return dk

private theorem sim_evalSlotKdfPrfC {S : Setup} {α : Type}
    (P : Primitives) (b : QueryBudget) (bBit : Bool) (ssChal : Bytes) {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ)
    (stv : Var Δ (hndlStateT S)) (bIdxv sMinv : Var Δ .nat) (randSsv d1v d2v d3v : Var Δ (PB 32))
    (d4v : Var Δ (.opt (PB 32))) (st : ActiveCoreState S) (bStar sStar onCnt remChal bIdx sMin : Nat)
    (randSs d1 d2 d3 : Bytes) (d4? : Option Bytes) (cCache : List (HkdfPrfQuery × DRKey))
    (hStv : ρ.get stv = st.toV bStar sStar ([], [], []) onCnt remChal)
    (hBIdx : ρ.get bIdxv = bIdx) (hSMin : ρ.get sMinv = sMin) (hRandSs : ρ.get randSsv = randSs)
    (hD1 : ρ.get d1v = d1) (hD2 : ρ.get d2v = d2) (hD3 : ρ.get d3v = d3) (hD4 : ρ.get d4v = d4?)
    (hPrfLen : st.prfCache.length ≤ activeMSess S b) (hRemPos : 0 < remChal)
    (kD : (drKeyT.denote × Nat × List prfCacheEntryT.denote) → List (HkdfPrfQuery × DRKey) → ProbComp α)
    (kL : (DRKey × List ActivePrfEntry) → List (HkdfPrfQuery × DRKey) → ProbComp α)
    (hk : ∀ dk cache' rem' cCache', remChal - 1 ≤ rem' → cache'.length ≤ st.prfCache.length + 1 →
      kD (drKeyV dk, (rem', cache'.map activePrfEntryToV)) cCache' = kL (dk, cache') cCache') :
    ((simulateQ (chalFullImpl P (prfChalImpl P bBit ssChal))
      ((evalSlotKdfPrfC S b stv bIdxv sMinv randSsv d1v d2v d3v d4v).eval ρ)).run cCache >>= fun p => kD p.1 p.2) =
    ((prfEvalSlotLean S P (activeMSend S b) bStar sStar bBit ssChal st bIdx sMin randSs d1 d2 d3 d4?).run cCache >>= fun p => kL p.1 p.2) := by
  let qPrf := dhTupleToPrfQuery (d1, d2, d3, d4?)
  simp only [evalSlotKdfPrfC, prfEvalSlotLean, caseOptV, bindV, letV, hv, Comp.eval, Expr.eval,
    Env.get, HExt.wk, hStv, hBIdx, hSMin, stBStar, stSStar, stRemChal, stPrfCache, stCtrs, stCtrl,
    ActiveCoreState.toV, Nat.mul_comm]
  by_cases hLt : bIdx * activeMSend S b + sMin < bStar * activeMSend S b + sStar
  · simp only [hLt, decide_true, ↓reduceIte]
    rw [eFindPrfCache_eval (activeMSess S b) _ _ _ _ _ _ _ ρ st.prfCache (by simp [Expr.eval, hStv, ActiveCoreState.toV]) hPrfLen]
    simp only [Expr.eval, hBIdx, hSMin, hD1, hD2, hD3, hD4]
    cases activeFindPrfCache st.prfCache bIdx sMin (d1, d2, d3, d4?) with
    | some dk =>
        simp only [Option.map_some, simulateQ_pure, StateT.run_pure, pure_bind]
        exact hk dk st.prfCache remChal cCache (Nat.sub_le _ _) (Nat.le_succ _)
    | none =>
        simp only [Option.map_none]; rw [simulateQ_bind, StateT.run_bind]
        refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _) (sim_sampDRKey96 (C := hkdfPrfOracle) P (prfChalImpl P bBit ssChal) ρ cCache))) ?_
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
        refine congrArg (sampleDRKey96 >>= ·) (funext fun dk => ?_)
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hk dk (((bIdx, sMin), ((d1, d2, d3, d4?), dk)) :: st.prfCache) remChal cCache (Nat.sub_le _ _) (by simp)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hEq : bIdx * activeMSend S b + sMin = bStar * activeMSend S b + sStar
    · simp only [hEq, decide_true, beq_self_eq_true, ↓reduceIte, hRemPos, simulateQ_bind, StateT.run_bind,
        simulateQ_pure, StateT.run_pure, pure_bind]
      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
        (a₂ := (prfChalImpl P bBit ssChal qPrf).run cCache >>= fun (dk, cCache') => pure (drKeyV dk, cCache')) (by
        rw [hD4]; cases d4? <;> (
          dsimp only [hkdfPrfOracle, pqHkdfPrfIface, pqAuthChalIface, pqOp, Expr.eval, Env.get, pqAtomicOps, AtomicPureOp.eval]
          simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, simulateQ_pure,
            StateT.run_pure, chalFullImpl, QueryImpl.add_apply_inr, bind_assoc, pure_bind, envGet_succ]
          rw [hD1, hD2, hD3]; rfl)))) ?_
      cases bBit with
      | true =>
          simp only [prfChalImpl, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk (P.hkdfDerive96 (qPrf.buildIkm ssChal)) st.prfCache (remChal - 1) cCache le_rfl (Nat.le_succ _)
      | false =>
          simp only [prfChalImpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
          cases cCache.find? fun (q', _) => q' == qPrf with
          | some hit =>
              simp only [StateT.run_pure, pure_bind]; exact hk hit.2 st.prfCache (remChal - 1) cCache le_rfl (Nat.le_succ _)
          | none =>
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
              exact congrArg (sampleDRKey96 >>= ·) (funext fun dk =>
                hk dk st.prfCache (remChal - 1) ((qPrf, dk) :: cCache) le_rfl (Nat.le_succ _))
    · have hEqF : (bIdx * activeMSend S b + sMin == bStar * activeMSend S b + sStar) = false := beq_false_of_ne hEq
      simp only [hEq, hEqF, decide_false, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
      refine Eq.trans (congrArg (· >>= _) (congrArg (· >>= _)
        (sim_deriveRealHkdfC (C := hkdfPrfOracle) P (prfChalImpl P bBit ssChal) d1v d2v d3v randSsv d4v ρ cCache))) ?_
      simp only [HExt.wk, hD1, hD2, hD3, hD4, hRandSs, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hk (P.hkdfDerive96 (buildSecrets d1 d2 d3 d4? randSs)) st.prfCache remChal cCache (Nat.sub_le _ _) (Nat.le_succ _)

local macro "wkg" h:ident : term => `(by simpa [wkV, Env.get, HExt.wk] using $h)

private theorem sim_hkdfPrfInitPlug {S : Setup} {α : Type}
    (P : Primitives) (b : QueryBudget) (bBit : Bool) (ssChal : Bytes) (bStar sStar : Nat)
    (st : ActiveCoreState S) (onCnt remChal : Nat) (cCache : List (HkdfPrfQuery × DRKey))
    (hInv : CoreCapInv S b st onCnt) (hRPos : 0 < remChal) :
    InitPlugSim (C := hkdfPrfOracle) ⟨S, P, b, prfChalImpl P bBit ssChal, bStar, sStar, ([], [], [])⟩
      st onCnt remChal 1 cCache (hkdfPrfInitPlug S b) (prfInitPlugLean S P (activeMSend S b) bStar sStar bBit ssChal) α := by
  intro Δ ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? kD kL hStv hBuv hD1 hD2 hD3 hD4 hk
  refine sim_initPlug_lookup (⟨S, P, b, prfChalImpl P bBit ssChal, bStar, sStar, ([], [], [])⟩ : StepCtx hkdfPrfOracle _) st onCnt remChal 1 cCache hInv
    ρ stv buv d1v d2v d3v d4v bu d1 d2 d3 d4? hStv hBuv hD1 hD2 hD3 hD4 _ _ kD kL hk fun bKey bE slot hSlotsLen => ?_
  dsimp only [caseOptV, Comp.eval, hv, HExt.wk]
  rw [eFirstSlot_eval (activeMSend S b) _ _ _ bE.revSlots (by simp [seSlots, Expr.eval, Env.get, ActiveSpk.toV]) hSlotsLen]
  simp only [Expr.eval, Env.get]
  cases activeFirstSlot bE.revSlots slot.ct with
  | none =>
      simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hk none remChal cCache (Nat.sub_le _ _) (by simp)
  | some slotMin =>
      simp only [Option.map_some, letV, bindV, Comp.eval, Expr.eval, Env.get, seBIdx, ksSIdx, ksRandSs,
        ActiveSpk.toV, ActiveKemSlot.toV, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
      exact sim_evalSlotKdfPrfC P b bBit ssChal _ _ _ _ _ _ _ _ _ st bStar sStar onCnt remChal bE.bIdx slotMin.sIdx
        slotMin.randSs d1 d2 d3 d4? cCache (wkg hStv) rfl rfl rfl (wkg hD1) (wkg hD2) (wkg hD3) (wkg hD4)
        hInv.prf_le_MSess hRPos (fun res cc' => kD (some (slot.ct, res), cc'))
        (fun res cc' => kL (some (slot.ct, res.1, res.2), cc'))
        (fun dk cache' rem' cc' hRm hCLen =>
          hk (some (slot.ct, dk, cache')) rem' cc' hRm (fun _ _ _ h => by cases h; exact hCLen))

private theorem sim_hkdfPrfDecPlug {S : Setup} {α : Type}
    (P : Primitives) (b : QueryBudget) (bBit : Bool) (ssChal : Bytes) (bStar sStar : Nat)
    (st : ActiveCoreState S) (onCnt remChal : Nat) (cCache : List (HkdfPrfQuery × DRKey))
    (hInv : CoreCapInv S b st onCnt) (hRPos : 0 < remChal) :
    DecPlugSim (C := hkdfPrfOracle) ⟨S, P, b, prfChalImpl P bBit ssChal, bStar, sStar, ([], [], [])⟩
      st onCnt remChal 1 cCache (hkdfPrfDecPlug S b) (prfDecPlugLean S P (activeMSend S b) bStar sStar bBit ssChal) α := by
  intro Δ ρ stv bEv hv_ d1v d2v d3v d4v bE hdr d1 d2 d3 d4? kD kL hStv hBEv hHv hD1 hD2 hD3 hD4 hbSlots hk
  dsimp only [hkdfPrfDecPlug, prfDecPlugLean, caseOptV, Comp.eval, hv, HExt.wk]
  rw [eFirstSlot_eval (activeMSend S b) _ _ _ bE.revSlots (by simp [seSlots, Expr.eval, hBEv, ActiveSpk.toV]) hbSlots]
  simp only [hdKemCt, Expr.eval, hHv, hdrV]
  cases activeFirstSlot bE.revSlots hdr.kemCt with
  | none =>
      simp only [Option.map_none]
      exact sim_kemDecaps_hkdf (⟨S, P, b, prfChalImpl P bBit ssChal, bStar, sStar, ([], [], [])⟩ : StepCtx hkdfPrfOracle _)
        ρ stv bEv hv_ d1v d2v d3v d4v st onCnt remChal cCache bE hdr d1 d2 d3 d4? hStv hBEv hHv hD1 hD2 hD3 hD4 kD kL hk
  | some slotMin =>
      simp only [Option.map_some, letV, bindV, Comp.eval, Expr.eval, Env.get, seBIdx, ksSIdx, ksRandSs,
        hBEv, ActiveSpk.toV, ActiveKemSlot.toV, simulateQ_bind, StateT.run_bind, simulateQ_pure,
        StateT.run_pure, pure_bind, bind_assoc]
      exact sim_evalSlotKdfPrfC P b bBit ssChal _ _ _ _ _ _ _ _ _ st bStar sStar onCnt remChal bE.bIdx slotMin.sIdx
        slotMin.randSs d1 d2 d3 d4? cCache (wkg hStv) rfl rfl rfl (wkg hD1) (wkg hD2) (wkg hD3) (wkg hD4)
        hInv.prf_le_MSess hRPos (fun res cc' => kD ((some res.1, res.2), cc'))
        (fun res cc' => kL ((some res.1, res.2), cc'))
        (fun dk cache' rem' cc' hRm hCLen => hk (some dk, cache') rem' cc' hRm (by simp) (fun _ _ => hCLen))

theorem evalDist_hkdfPrfExp_dslHkdfPrfAdv {S : Setup} {P : Primitives} {b : QueryBudget}
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b)
    (roMode allowRevealDh hybridCheck : Bool) (A : BoundedAdv (KeyIndAdversary S) b) :
    letI : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
    hkdfPrfExp P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) =ᵈ
      (do let bBit ← $ᵗ Bool
          let k ← sampleFin (activeMSpk S b * activeMSend S b)
          let z ← activePrfChalRun S P b roMode allowRevealDh hybridCheck A.1
            (k.val / activeMSend S b) (k.val % activeMSend S b) bBit
          pure (z == bBit)) := by
  let : NeZero (activeMSpk S b * activeMSend S b) := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
  let Ms := activeMSend S b; let M := activeMSpk S b * Ms
  unfold hkdfPrfExp dslHkdfPrfAdv CostedReduction.eval activePrfChalRun; dsimp only
  refine EvalDistEq.bind_right ($ᵗ Bool) fun bBit => ?_
  refine (EvalDistEq.bind_right sampleBytes32 fun ssChal => ?_).trans
    ((evalDistEq_bind_bind_swap sampleBytes32 (sampleFin M) _).trans
      (EvalDistEq.bind_right (sampleFin M) fun _ => by simp only [bind_assoc]; rfl))
  let L : Nat → Nat → LeanLoopSpec S (List (HkdfPrfQuery × DRKey)) (ActiveCoreState S × List (HkdfPrfQuery × DRKey)) :=
    fun bStar sStar =>
      { P, roMode, allowRevealDh,
        genKemLean := fun _ => do
          let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
          let slots ← StateT.lift (genNormalSlotsLean P Ms pqPk); return (pqPk, pqSk, slots),
        initPlugLean := prfInitPlugLean S P Ms bStar sStar bBit ssChal,
        decPlugLean := prfDecPlugLean S P Ms bStar sStar bBit ssChal,
        mkLS := Prod.mk, projSt := Prod.fst, projS := Prod.snd,
        hProj := fun _ _ => ⟨rfl, rfl⟩, hMk := fun _ => rfl,
        leanImpl := activePrfChalImpl P Ms roMode allowRevealDh bStar sStar bBit ssChal,
        hLeanInl := fun _ _ _ => rfl, hLeanInr := fun _ _ _ => rfl }
  let RS : RemSched S :=
    { remNeed := fun qOn qTot qSend qRecv => min (min qOn qTot) (qSend + qRecv),
      decAmtFn := fun kq => if isKeyIndSendQuery (.inr kq) ∨ isKeyIndRecvQuery (.inr kq) then 1 else 0,
      hRemStep := fun kq qOn qTot qSend qRecv remChal rem' hO hT hS hR hB hRm => by
        by_cases hs : isKeyIndSendQuery (.inr kq)
        · have ho := isKeyIndSendQuery_online hs; have hnr := isKeyIndSendQuery_not_recv hs
          have := hO.resolve_left (not_not.mpr ho); have := hS.resolve_left (not_not.mpr hs)
          simp only [ho, hs, hnr, true_or, ↓reduceIte] at hRm ⊢; omega
        · by_cases hr : isKeyIndRecvQuery (.inr kq)
          · have ho := isKeyIndRecvQuery_online hr
            have := hO.resolve_left (not_not.mpr ho); have := hR.resolve_left (not_not.mpr hr)
            simp only [ho, hs, hr, or_true, ↓reduceIte] at hRm ⊢; omega
          · simp only [hs, hr, or_self, ↓reduceIte] at hRm ⊢
            by_cases ho : isKeyIndOnlineQuery (.inr kq) <;> simp only [ho, ↓reduceIte] <;> omega }
  exact sim_active_red_run (C := hkdfPrfOracle) (prfChalImpl P bBit ssChal) hSpkPos hSendPos
    roMode allowRevealDh hybridCheck false bBit A
    (.pair (eEmptyPb 1568) (.pair (eEmptyPb 1568) (eEmptyPb 32))) ([], [], []) (hndlHkdfPrfQueryBudget S b)
    (.cons (t := .unit) () .nil) [] (fun _ _ _ => by simp [eEmptyPb, pqOp, pqAtomicOps, AtomicPureOp.eval, Expr.eval])
    (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b) L (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    RS (by simp [RS, hndlHkdfPrfQueryBudget, Setup.N_sess_tot]) fun bStar sStar =>
    { hGenKem := fun _ _ => by simp [L, Ms, GenKemSim, StateT.run_bind, StateT.run_lift],
      hGenSlotsLen := fun _ _ p hp => by
        simp only [L, StateT.run_bind, StateT.run_lift, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨⟨_, _⟩, _, ⟨_, _⟩, hS, rfl⟩
        exact genNormalSlotsLean_length_le (And.left (by simpa [mem_support_bind_iff, mem_support_pure_iff] using hS)),
      hInitPlug := fun st onCnt remChal _ _ _ _ cc _ hInv hS _ _ _ hRm => by
        simp only [RS, hS, true_or, ↓reduceIte] at hRm ⊢
        exact sim_hkdfPrfInitPlug P b bBit ssChal bStar sStar st onCnt remChal cc hInv (by omega),
      hDecPlug := fun st onCnt remChal _ _ _ _ cc _ hInv hR _ _ _ hRm => by
        simp only [RS, hR, or_true, ↓reduceIte] at hRm ⊢
        exact sim_hkdfPrfDecPlug P b bBit ssChal bStar sStar st onCnt remChal cc hInv (by omega) }

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval
