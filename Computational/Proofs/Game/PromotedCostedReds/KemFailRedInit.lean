/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import

/-!
# Atomic Initializer and State Encodings for `KemFailRed`

Defines the `atomicSessionOps` state encodings (`fig8GsT`, `kemTrackT`, `kemFailStateT`),
initializer expressions (`initSimCAtomicE`, `initV1BraidStAtomicE`, `initKemTrackAtomicE`),
and exact `.eval` relations.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit

open _root_.ReductionDsl (Ty Env Ops Expr bytesToWordLE
  atomicSig atomicSessionOps B U32 U64 BV256 BV512 PlainT
  lpubT lpubV fig8CtT fig8CtV fig8StT fig8StV)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (SimKemCoins SimKemFailTrack
  simInitKemFailTrack Fig8St Fig8C kemTrackEnc)
open CryptoGames.Ratchet.LibsignalSimC (initSimC)
open CryptoGames.LibsignalSM.Proofs.Refinement (initKemFailTrack)
open CryptoGames.SM (Record GameState posTy posEnc)
open CryptoGames.LibsignalSession (Crypto ShaCompress PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem V1State spqrV1Init)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp sessSpqrKemOp
  eval_sessPureOp eval_sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet eval_eLet)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT simFullEnc
  initSimCE eval_initSimCE atomicSpqrV1InitOp_lossless)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost (kemCandVecToBv)

/-! ## State types and encodings -/

@[expose, reducible] def fig8RecT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod posTy
    (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
      (fig8CtT (ℓ := ℓ) (Pt := Pt)))

@[expose, reducible] def fig8MirT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool
    (.prod .bool
      (.prod (.prod .nat .nat)
        (.prod (.prod .nat .nat)
          (.prod (.opt .nat)
            (.prod (.list (fig8RecT ℓ Pt))
              (.prod (.list posTy)
                (.prod (.list posTy)
                  (.prod (.prod (.tbl .nat) (.tbl .nat))
                    (.prod (.list .nat)
                      (.list (.prod .bool .nat)))))))))))

/-- Full `Fig8` mirror `GameState` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def fig8GsT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8StT (ℓ := ℓ) (Pt := Pt))) (fig8MirT ℓ Pt)

@[expose, reducible] def kemCoinsT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum .unit (.sum (BV512 (ℓ := ℓ) (Pt := Pt)) (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))

@[expose, reducible] def kemSentEntryT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (B (ℓ := ℓ) (Pt := Pt) 64)) (U32 (ℓ := ℓ) (Pt := Pt))

/-- `SimKemFailTrack` state encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def kemTrackT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (U64 (ℓ := ℓ) (Pt := Pt))
    (.prod (kemCoinsT ℓ Pt)
      (.prod (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32))
        (.prod (.list (kemSentEntryT ℓ Pt))
          (.prod (.prod (.tbl .nat) (.tbl .nat))
            (.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))))))

/-- Combined `KemFailRed` state `(sC, (gFig, tr))` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def kemFailStateT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod (fig8GsT ℓ Pt) (kemTrackT ℓ Pt))

section StateEncodings

variable {ℓ : ℕ} {Pt : Type}

@[expose] def fig8RecEnc (r : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) :
    (fig8RecT ℓ Pt).denote :=
  (posEnc r.pos, ((lpubV r.msg.1, r.msg.2), fig8CtV r.ct))

@[expose] def fig8GsEnc (g : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) :
    (fig8GsT ℓ Pt).denote :=
  ((fig8StV (g.st .A), fig8StV (g.st .B)),
   (g.b,
    (g.win,
     ((g.epoch .A, g.epoch .B),
      ((g.idx .A, g.idx .B),
       (g.tL,
        (g.trans.map fig8RecEnc,
         (g.chall.map posEnc,
          (g.comp.map posEnc,
           ((g.maxAcc .A, g.maxAcc .B),
            (g.leaks,
             g.corrs.map fun (p, e) => (CryptoGames.SM.partyEnc p, e))))))))))))

@[expose] def kemCoinsAtomicEnc : SimKemCoins → (kemCoinsT ℓ Pt).denote
  | .init => .inl ()
  | .seed s => .inr (.inl (bytesToWordLE 512 s.toList))
  | .both s r => .inr (.inr (bytesToWordLE 512 s.toList, bytesToWordLE 256 r.toList))

@[expose] def kemTrackAtomicEnc {F : ShaCompress} (tr : SimKemFailTrack F) : (kemTrackT ℓ Pt).denote :=
  (tr.e,
   (kemCoinsAtomicEnc tr.c,
    ((V1State.encodeRaw (tr.st .A).into_pb, V1State.encodeRaw (tr.st .B).into_pb),
     (tr.sentB.map (fun (m, ctr) => ((m.epoch, _root_.ReductionDsl.spqrMsgPayloadSuffix m), ctr)),
      ((tr.sendCtr .A, tr.sendCtr .B),
       tr.cand.map kemCandVecToBv)))))

end StateEncodings

/-! ## Atomic initializer expressions -/

section AtomicInit

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def initSimCAtomicE {Γ : List (Ty ASig)} (pqrKeyE : Expr AOps Γ BV256) :
    Expr AOps Γ (simFullT ℓ Pt) :=
  eLet pqrKeyE
    (initSimCE
      (sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero)))
      (sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))))

@[expose] def initV1BraidStAtomicE (isAlice : Bool) {Γ : List (Ty ASig)}
    (pqrKeyE : Expr AOps Γ BV256) : Expr AOps Γ (B 32) :=
  let ver1 := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.u8Lit 1#8) .unit
  let dirE := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.u32Lit (if isAlice then 0#32 else 1#32)) .unit
  let authKeyE := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) .bv256ToBytes32 pqrKeyE
  .caseOpt (.snd (sessSpqrKemOp .spqrNegotiateInit (.pair ver1 (.pair dirE authKeyE))))
    (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesLit 32 []) .unit)
    (.caseOpt (.var .zero)
      (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesLit 32 []) .unit)
      (.var .zero))

@[expose] def initKemTrackAtomicE {Γ : List (Ty ASig)} (pqrKeyE : Expr AOps Γ BV256) :
    Expr AOps Γ (kemTrackT ℓ Pt) :=
  eLet pqrKeyE
    (let e1 := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
       (decT := decT) (lam := lam) (.u64Lit 1#64) .unit
     let c0 : Expr AOps (BV256 :: Γ) (kemCoinsT ℓ Pt) := .inl .unit
     let v1A := initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
       (encT := encT) (decT := decT) (lam := lam) true (.var .zero)
     let v1B := initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
       (encT := encT) (decT := decT) (lam := lam) false (.var .zero)
     .pair e1
       (.pair c0
         (.pair (.pair v1A v1B)
           (.pair .nil
             (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0)))
               .none)))))

end AtomicInit

/-! ## Evaluation relations -/

section EvalAndEncodings

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem kemTrackEnc_initKemFailTrack (F : ShaCompress) (pqrKey : BitVec 256) :
    kemTrackEnc (initKemFailTrack F pqrKey) = simInitKemFailTrack F pqrKey :=
  rfl

omit [SampleableType Pt] in
theorem initSimCAtomicE_eval {Γ : List (Ty ASig)} (pqrKeyE : Expr AOps Γ BV256) (ρ : Env Γ) :
    (initSimCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) pqrKeyE).eval ρ =
    simFullEnc (ℓ := ℓ) (Pt := Pt)
      (initSimC (spqrV1Init C.F K .a2b (pqrKeyE.eval ρ))
                (spqrV1Init C.F K .b2a (pqrKeyE.eval ρ))) := by
  rw [initSimCAtomicE, eval_eLet, eval_initSimCE, eval_sessSpqrKemOp, eval_sessSpqrKemOp]
  dsimp only [Expr.eval, Env.get, _root_.ReductionDsl.AtomicSpqrKemOp.eval]
  rw [atomicSpqrV1InitOp_lossless C K true, atomicSpqrV1InitOp_lossless C K false]
  rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem eval_caseOpt_snd_some_some {O' : Ops ASig} {Γ : List (Ty ASig)} {τ : Ty ASig}
    (e : Expr O' Γ (.prod .bool (.opt (.opt τ))))
    (d1 : Expr O' Γ τ) (d2 : Expr O' (.opt τ :: Γ) τ)
    (ρ : Env Γ) (b : Bool) (v : τ.denote) (he : e.eval ρ = (b, some (some v))) :
    (Expr.caseOpt (.snd e) d1 (.caseOpt (.var .zero) d2 (.var .zero))).eval ρ = v := by
  dsimp only [Expr.eval]; rw [he]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem eval_pair_eq {O' : Ops ASig} {Γ : List (Ty ASig)} {α β : Ty ASig}
    (a : Expr O' Γ α) (b : Expr O' Γ β) (ρ : Env Γ) :
    (Expr.pair a b).eval ρ = (a.eval ρ, b.eval ρ) := rfl

omit [SampleableType Pt] in
theorem initV1BraidStAtomicE_eval (isAlice : Bool) {Γ : List (Ty ASig)}
    (pqrKeyE : Expr AOps Γ BV256) (ρ : Env Γ) :
    (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) isAlice pqrKeyE).eval ρ =
    V1State.encodeRaw
      (((simInitKemFailTrack C.F (pqrKeyE.eval ρ)).st (if isAlice then .A else .B)).into_pb) := by
  refine eval_caseOpt_snd_some_some _ _ _ ρ false _ ?_
  rw [eval_sessSpqrKemOp, eval_pair_eq, eval_pair_eq, eval_sessPureOp, eval_sessPureOp,
    eval_sessPureOp]
  dsimp only [_root_.ReductionDsl.AtomicSpqrKemOp.eval, _root_.ReductionDsl.AtomicPureOp.eval]
  change CryptoVerification.E2E.Costed.spqrNegotiateInitEval (ℓ := ℓ) C.F K 1#8
      (if isAlice then 0#32 else 1#32) (keyToBytes32 (pqrKeyE.eval ρ)) = _
  rw [Computational.Proofs.E2E.Dsl.ClampsLossless.spqrNegotiateInitEval_clamp_lossless]
  unfold Computational.Proofs.E2E.Dsl.ClampsLossless.spqrNegotiateInitRaw
  have hv : CryptoVerification.LibsignalSpqrV1.Version.fromU8? 1#8 = some .v1 := rfl
  cases isAlice
  · have hd : CryptoVerification.LibsignalSpqrV1.Direction.fromI32?
        (if false = true then 0#32 else 1#32) = some .b2a := rfl
    have hdec : CryptoVerification.LibsignalSpqrV1.spqrPolyApi.decoder_new 96 =
        .ok (.ok (CryptoVerification.SpqrV1Sync.InSync.freshDec 96)) := by
      simp only [CryptoVerification.LibsignalSpqrV1.spqrPolyApi,
        LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.decoderNew_eq 96 (by decide), Except.mapError]
    have hinit : CryptoVerification.LibsignalSpqrV1.initInner
        (CryptoVerification.LibsignalSpqrV1.spqrDeps C.F K) .v1 .b2a
        (keyToBytes32 (pqrKeyE.eval ρ)) =
        .ok (some (((simInitKemFailTrack C.F (pqrKeyE.eval ρ)).st .B).into_pb)) := by
      unfold CryptoVerification.LibsignalSpqrV1.initInner
      dsimp only [CryptoVerification.LibsignalSpqrV1.spqrDeps,
        CryptoVerification.LibsignalSpqrV1.spqrAuthApi,
        CryptoVerification.LibsignalSpqrV1.States.init_b,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new,
        CryptoVerification.LibsignalSpqrV1.HEADER_SIZE,
        CryptoVerification.LibsignalSpqrV1.AUTHENTICATOR_MACSIZE]
      rw [hdec]; rfl
    rw [hv, hd]; dsimp only; rw [hinit]; rfl
  · have hd : CryptoVerification.LibsignalSpqrV1.Direction.fromI32?
        (if true = true then 0#32 else 1#32) = some .a2b := rfl
    have hinit : CryptoVerification.LibsignalSpqrV1.initInner
        (CryptoVerification.LibsignalSpqrV1.spqrDeps C.F K) .v1 .a2b
        (keyToBytes32 (pqrKeyE.eval ρ)) =
        .ok (some (((simInitKemFailTrack C.F (pqrKeyE.eval ρ)).st .A).into_pb)) := rfl
    rw [hv, hd]; dsimp only; rw [hinit]; rfl

omit [SampleableType Pt] in
theorem initKemTrackAtomicE_eval {Γ : List (Ty ASig)}
    (pqrKeyE : Expr AOps Γ BV256) (ρ : Env Γ) :
    (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) pqrKeyE).eval ρ =
    kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt) (simInitKemFailTrack C.F (pqrKeyE.eval ρ)) := by
  rw [initKemTrackAtomicE, eval_eLet, eval_pair_eq, eval_pair_eq, eval_pair_eq,
    eval_pair_eq, eval_pair_eq, eval_pair_eq, eval_pair_eq,
    eval_sessPureOp, initV1BraidStAtomicE_eval, initV1BraidStAtomicE_eval]
  have hv0 : (Expr.var (O := AOps) .zero).eval (Env.cons (pqrKeyE.eval ρ) ρ) = pqrKeyE.eval ρ := rfl
  rw [hv0]
  dsimp only [Expr.eval, _root_.ReductionDsl.AtomicPureOp.eval, kemTrackAtomicEnc, kemCoinsAtomicEnc]
  simp only [ite_true, Bool.false_eq_true, ite_false, simInitKemFailTrack, List.map_nil, Option.map_none]

end EvalAndEncodings

end Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
