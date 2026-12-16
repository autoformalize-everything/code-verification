/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SessionIoFacts
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort -- proof-setup: allow-public-import
import Computational.Proofs.SpqrV1Sync.SendTotal
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC
public import Computational.Proofs.LegacySpec.Session.StatementComposed  -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.GameHop.CompDedup
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.SessionCostedBase

/-!
# Game Loop, Cost Bounds, and Clamping Equivalence for `simFig8`

Defines `atomicSig` state encodings, loop assembly (`simFig8ProgOfStep`), syntactic description-bit
and `GRedBounded` bounds, and clamping-equivalence theorems (`simFig8ClampTG`) for
`SessionCostedReductions.simFig8`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Samplers Iface Expr Comp GameCodec CostedReduction
  UniformSamplerTag bits bits_mono reductionSizeBudget handlerImpl isGameQuery
  atomicSig atomicSamplers atomicSessionOps fig8SmIface e2eSessionCodec
  B U32 BV256 BV512 PK IdKey PlainT PtT GhostStT smQT smRT
  partyToBool boolToParty fig8CtT fig8CtV fig8CtOfV fig8StT fig8StV fig8StOfV
  fsSendStT fsSendStV fsSendStOfV fsRecvStT fsRecvStV fsRecvStOfV ckaStOfV)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (RootKey keyToBytesVec32)
open CryptoGames.Ratchet.LibsignalInst (lFS lFig8 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C Fig8Comp GhostChain SimState initSim)
open CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC)
open CryptoGames.SM (Pos Record GameState RecvResult partyEnc partyDec posTy posEnc posDec)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalSession (ratchetCostBudget ratchetCostBudget_pos GRedBounded)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mul_le)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1Init)
open CryptoVerification.E2E (Bytes idsOf paramsV1)
open Computational.Proofs.E2E.Dsl.ClampsLossless (spqrV1Init_length_le_158)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSamplers_sizeHonest atomicSessionOps_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (sessPureOp sessSpqrKemOp atomicDraw256 eval_sessSpqrKemOp
   atomicDraw256_eval atomicDraw256_cost atomicDraw256_queries_zero)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (session_cost_le_ratchetCostBudget dummyBoolSessionRed
   dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le)

/-! ## State encodings -/

/-- `SM.Record (Plain ℓ) Bytes` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def simRecT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod posTy (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B (ℓ := ℓ) (Pt := Pt) 32))

/-- `GameState Unit (Plain ℓ) Bytes` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def simMirT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool
    (.prod .bool
      (.prod (.prod .nat .nat)
        (.prod (.prod .nat .nat)
          (.prod (.opt .nat)
            (.prod (.list (simRecT ℓ Pt))
              (.prod (.list posTy)
                (.prod (.list posTy)
                  (.prod (.prod (.tbl .nat) (.tbl .nat))
                    (.prod (.list .nat)
                      (.list (.prod .bool .nat)))))))))))

/-- `GhostChain` encoded in `atomicSig ℓ Pt`: `(key?, (epoch, (last, skipped)))`. -/
@[expose, reducible] def ghostChainT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (PK (ℓ := ℓ) (Pt := Pt))) (.prod .nat (.prod .nat (.list .nat)))

/-- `SimState Bytes Pt ℓ` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def simBaseT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simMirT ℓ Pt)
    (.prod (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32))
      (.prod (.prod (U32 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))
        (.prod .bool
          (.prod (.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
            (.prod (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)))
              (.prod .nat .bool))))))

/-- `Kept Pt` encoded in `atomicSig ℓ Pt`: `(full?, rsTbl)`. -/
@[expose, reducible] def keptT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))))

/-- Corruption snapshot `(Party × ℕ × GhostState Bytes)` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def snapT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod .nat (GhostStT (ℓ := ℓ) (Pt := Pt)))

/-- Sent entry `(Fig8C Pt × RatchetSenderState)` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def sentEntryT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fsSendStT (ℓ := ℓ) (Pt := Pt))

/-- Full `LibsignalToModularSchemeSimState Bytes Pt ℓ` encoded in `atomicSig ℓ Pt`. -/
@[expose, reducible] def simFullT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simBaseT ℓ Pt)
    (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt))
      (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt))))

section StateEncodings

variable {ℓ : ℕ} {Pt : Type}

@[expose] def simRecEnc (r : Record (Plain ℓ) Bytes) : (simRecT ℓ Pt).denote :=
  (posEnc r.pos, (r.msg, r.ct))

@[expose] def simRecDec (v : (simRecT ℓ Pt).denote) : Record (Plain ℓ) Bytes :=
  ⟨posDec v.1, v.2.1, v.2.2⟩

@[simp] theorem simRecDec_simRecEnc (r : Record (Plain ℓ) Bytes) :
    simRecDec (Pt := Pt) (simRecEnc r) = r := by
  cases r; simp [simRecEnc, simRecDec]

@[simp] theorem simRecEnc_simRecDec (v : (simRecT ℓ Pt).denote) :
    simRecEnc (simRecDec (Pt := Pt) v) = v := by
  rcases v with ⟨p, m, c⟩; simp [simRecEnc, simRecDec]

@[expose] def simMirEnc (s : GameState Unit (Plain ℓ) Bytes) : (simMirT ℓ Pt).denote :=
  (s.b,
   (s.win,
    ((s.epoch .A, s.epoch .B),
     ((s.idx .A, s.idx .B),
      (s.tL,
       (s.trans.map simRecEnc,
        (s.chall.map posEnc,
         (s.comp.map posEnc,
          ((s.maxAcc .A, s.maxAcc .B),
           (s.leaks,
            s.corrs.map (fun pe => (partyEnc pe.1, pe.2))))))))))))

@[expose] def simMirDec (v : (simMirT ℓ Pt).denote) : GameState Unit (Plain ℓ) Bytes :=
  let (b, (win, (epAB, (idxAB, (tL, (trs, (chall, (comp, (maAB, (leaks, corrs)))))))))) := v
  { st := fun _ => ()
    epoch := fun | .A => epAB.1 | .B => epAB.2
    idx := fun | .A => idxAB.1 | .B => idxAB.2
    tL := tL
    trans := trs.map (simRecDec (Pt := Pt))
    chall := chall.map posDec
    comp := comp.map posDec
    maxAcc := fun | .A => maAB.1 | .B => maAB.2
    b := b
    win := win
    leaks := leaks
    corrs := corrs.map (fun pe => (partyDec pe.1, pe.2)) }

@[simp] theorem simMirDec_simMirEnc (s : GameState Unit (Plain ℓ) Bytes) :
    simMirDec (Pt := Pt) (simMirEnc s) = s := by
  cases s
  simp only [simMirEnc, simMirDec, List.map_map]
  congr 1
  · funext p; cases p <;> rfl
  · funext p; cases p <;> rfl
  · rw [show (simRecDec (Pt := Pt) ∘ simRecEnc : _ → _) = id by funext r; simp, List.map_id]
  · rw [show (posDec ∘ posEnc : _ → _) = id by funext p; simp, List.map_id]
  · rw [show (posDec ∘ posEnc : _ → _) = id by funext p; simp, List.map_id]
  · funext p; cases p <;> rfl
  · rw [show ((fun pe : Bool × ℕ => (partyDec pe.1, pe.2)) ∘
        fun pe : Party × ℕ => (partyEnc pe.1, pe.2)) = id by funext ⟨_, _⟩; simp, List.map_id]

@[expose] def ghostChainEnc (g : GhostChain) : (ghostChainT ℓ Pt).denote :=
  (g.key, (g.epoch, (g.last, g.skipped)))

@[expose] def ghostChainDec (v : (ghostChainT ℓ Pt).denote) : GhostChain :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

@[simp] theorem ghostChainDec_ghostChainEnc (g : GhostChain) :
    ghostChainDec (ℓ := ℓ) (Pt := Pt) (ghostChainEnc g) = g := by
  cases g; rfl

@[expose] def honestPairEnc (wc : Bytes × Fig8C Pt) : Bytes × (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote :=
  (wc.1, fig8CtV wc.2)

@[expose] def honestPairDec (v : Bytes × (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Bytes × Fig8C Pt :=
  (v.1, fig8CtOfV v.2)

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : ℕ)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [bytesToKey32, hi, show i < 256 by omega]
    | succ j =>
      have hstep : ((bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
          (bytesToKey32 rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb : b.getLsbD (8 * (j + 1) + i) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        simp [show ¬ (8 * (j + 1) + i < 8) by omega, show 8 * (j + 1) + i < 256 by omega,
          show 8 * (j + 1) + i - 8 = 8 * j + i by omega, hb]
      rw [show bytesToKey32 (b :: rest) = (bytesToKey32 rest <<< 8) ||| b.zeroExtend 256 from rfl,
        hstep, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

@[simp] theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    bytesToKey32 (keyToBytes32 k) = k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (extractLsb'_bytesToKey32 (keyToBytes32 k) (i / 8) (by simp [keyToBytes32, hj]) hj)
  simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and, Nat.div_add_mod] at hbyte
  exact hbyte

theorem keyToBytes32_bytesToKey32 (bs : List (BitVec 8)) (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [keyToBytes32, h]) fun j _ h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToKey32 bs j h2 (by omega)

@[simp] theorem fig8CtOfV_fig8CtV (c : Fig8C Pt) :
    fig8CtOfV (ℓ := ℓ) (Pt := Pt) (fig8CtV c) = c := by
  rcases c with ⟨⟨t, T⟩, ⟨i, ⟨⟨ser, tag⟩, ⟨xs, hxs⟩⟩⟩⟩
  simp only [fig8CtV, fig8CtOfV, ReductionDsl.lctV, ReductionDsl.lctOfV,
    ReductionDsl.wireSaltCtV, ReductionDsl.wireSaltCtOfV, ReductionDsl.salt32V,
    ReductionDsl.salt32OfV]
  congr 3
  apply List.Vector.eq
  simp [keyToBytesVec32, keyToBytes32_bytesToKey32 xs hxs]

@[simp] theorem honestPairDec_honestPairEnc (wc : Bytes × Fig8C Pt) :
    honestPairDec (ℓ := ℓ) (Pt := Pt) (honestPairEnc wc) = wc := by
  rcases wc with ⟨w, c⟩; simp [honestPairEnc, honestPairDec]

@[expose] def simBaseEnc (s : SimState Bytes Pt ℓ) : (simBaseT ℓ Pt).denote :=
  (simMirEnc s.mir,
   ((s.pq .A, s.pq .B),
    ((s.pn .A, s.pn .B),
     (s.unackA,
      (s.honest.map honestPairEnc,
       (((s.chains .A).map ghostChainEnc, (s.chains .B).map ghostChainEnc),
        (s.amb, s.stopped)))))))

@[expose] def simBaseDec (v : (simBaseT ℓ Pt).denote) : SimState Bytes Pt ℓ :=
  let (mir, (pqAB, (pnAB, (unackA, (honest, (chainsAB, (amb, stopped))))))) := v
  { mir := simMirDec mir
    pq := fun | .A => pqAB.1 | .B => pqAB.2
    pn := fun | .A => pnAB.1 | .B => pnAB.2
    unackA := unackA
    honest := honest.map honestPairDec
    chains := fun
      | .A => chainsAB.1.map ghostChainDec
      | .B => chainsAB.2.map ghostChainDec
    amb := amb
    stopped := stopped }

@[simp] theorem simBaseDec_simBaseEnc (s : SimState Bytes Pt ℓ) :
    simBaseDec (simBaseEnc s) = s := by
  cases s
  simp only [simBaseEnc, simBaseDec, simMirDec_simMirEnc, List.map_map]
  congr 1
  · funext p; cases p <;> rfl
  · funext p; cases p <;> rfl
  · rw [show (honestPairDec (ℓ := ℓ) (Pt := Pt) ∘ honestPairEnc) = id by funext _; simp, List.map_id]
  · funext p; cases p <;>
      simp [show (ghostChainDec (ℓ := ℓ) (Pt := Pt) ∘ ghostChainEnc) = id by funext _; simp]

@[expose] def keptEnc (k : Kept Pt) : (keptT ℓ Pt).denote :=
  (k.full.map fig8StV, fun t => (k.rs t).map fsRecvStV)

@[expose] def keptDec (v : (keptT ℓ Pt).denote) : Kept Pt :=
  ⟨v.1.map fig8StOfV, fun t => (v.2 t).map fsRecvStOfV⟩

@[simp] theorem fsSendStOfV_fsSendStV (s : CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) :
    fsSendStOfV (ℓ := ℓ) (Pt := Pt) (fsSendStV s) = s := by
  cases s; rfl

@[simp] theorem fsRecvStOfV_fsRecvStV
    (r : CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) :
    fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (fsRecvStV r) = r := by
  cases r; rfl

@[simp] theorem fig8StOfV_fig8StV (st : Fig8St Pt) :
    fig8StOfV (ℓ := ℓ) (Pt := Pt) (fig8StV st) = st := by
  rcases st with ⟨idP, rk, vs?, vr, γ, cur?, tc⟩
  simp only [fig8StV, fig8StOfV]
  congr 1
  · cases idP <;> rfl
  · cases vs? <;> simp
  · funext t; cases vr t <;> simp
  · cases γ <;> rfl

@[simp] theorem keptDec_keptEnc (k : Kept Pt) :
    keptDec (ℓ := ℓ) (Pt := Pt) (keptEnc k) = k := by
  rcases k with ⟨full, rs⟩
  simp only [keptEnc, keptDec]
  congr 1
  · cases full <;> simp
  · funext t; cases rs t <;> simp

@[expose] def snapEnc (e : Party × ℕ × GhostState Bytes) : (snapT ℓ Pt).denote :=
  (partyEnc e.1, (e.2.1, e.2.2))

@[expose] def snapDec (v : (snapT ℓ Pt).denote) : Party × ℕ × GhostState Bytes :=
  (partyDec v.1, (v.2.1, v.2.2))

@[simp] theorem snapDec_snapEnc (e : Party × ℕ × GhostState Bytes) :
    snapDec (ℓ := ℓ) (Pt := Pt) (snapEnc e) = e := by
  rcases e with ⟨p, ep, g⟩; simp [snapEnc, snapDec]

@[expose] def sentEntryEnc (e : Fig8C Pt × CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) :
    (sentEntryT ℓ Pt).denote :=
  (fig8CtV e.1, fsSendStV e.2)

@[expose] def sentEntryDec (v : (sentEntryT ℓ Pt).denote) :
    Fig8C Pt × CryptoGames.FSAEAD.RatchetSenderState (BitVec 256) :=
  (fig8CtOfV v.1, fsSendStOfV v.2)

@[simp] theorem sentEntryDec_sentEntryEnc
    (e : Fig8C Pt × CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) :
    sentEntryDec (ℓ := ℓ) (Pt := Pt) (sentEntryEnc e) = e := by
  rcases e with ⟨c, v⟩; simp [sentEntryEnc, sentEntryDec]

@[expose] def simFullEnc (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) : (simFullT ℓ Pt).denote :=
  (simBaseEnc sC.base,
   ((keptEnc (sC.kept .A), keptEnc (sC.kept .B)),
    (sC.sent.map sentEntryEnc, sC.snaps.map snapEnc)))

@[expose] def simFullDec (v : (simFullT ℓ Pt).denote) : LibsignalToModularSchemeSimState Bytes Pt ℓ :=
  let (base, (keptAB, (sent, snaps))) := v
  { base := simBaseDec base
    kept := fun | .A => keptDec keptAB.1 | .B => keptDec keptAB.2
    sent := sent.map sentEntryDec
    snaps := snaps.map snapDec }

@[simp] theorem simFullDec_simFullEnc (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) :
    simFullDec (simFullEnc sC) = sC := by
  cases sC
  simp only [simFullEnc, simFullDec, simBaseDec_simBaseEnc, List.map_map]
  congr 1
  · funext p; cases p <;> simp
  · rw [show (sentEntryDec (ℓ := ℓ) (Pt := Pt) ∘ sentEntryEnc) = id by funext _; simp, List.map_id]
  · rw [show (snapDec (ℓ := ℓ) (Pt := Pt) ∘ snapEnc) = id by funext _; simp, List.map_id]

end StateEncodings

/-! ## Loop assembly -/

section LoopAndCost

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "ASig" => atomicSig ℓ Pt

theorem atomicSpqrV1InitOp_lossless (C : Crypto) (K : MlKem)
    (isAlice : Bool) (pqrKey : BitVec 256) :
    (spqrV1Init C.F K (if isAlice then .a2b else .b2a) pqrKey).take 512 =
      spqrV1Init C.F K (if isAlice then .a2b else .b2a) pqrKey :=
  List.take_of_length_le
    (Nat.le_trans (spqrV1Init_length_le_158 C.F K _ pqrKey) (by decide))

@[expose] def initSimMirE {O' : Ops ASig} {Γ : List (Ty ASig)} : Expr O' Γ (simMirT ℓ Pt) :=
  .pair (.bool false)
    (.pair (.bool false)
      (.pair (.pair (.nat 0) (.nat 0))
        (.pair (.pair (.nat 0) (.nat 0))
          (.pair .none
            (.pair .nil
              (.pair .nil
                (.pair .nil
                  (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0)))
                    (.pair .nil .nil)))))))))

@[expose] def keptUnknownE {O' : Ops ASig} {Γ : List (Ty ASig)} : Expr O' Γ (keptT ℓ Pt) :=
  .pair .none (.tconst .none)

@[expose] def initSimCE {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty ASig)}
    (pqA pqB : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt) :=
  let zero32 := sessPureOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.u32Lit 0) .unit
  let initChainA : Expr _ Γ (ghostChainT ℓ Pt) :=
    .pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))
  let baseE : Expr _ Γ (simBaseT ℓ Pt) :=
    .pair initSimMirE
      (.pair (.pair pqA pqB)
        (.pair (.pair zero32 zero32)
          (.pair (.bool true)
            (.pair .nil
              (.pair (.pair (.cons initChainA .nil) .nil)
                (.pair (.nat 0) (.bool false)))))))
  .pair baseE (.pair (.pair keptUnknownE keptUnknownE) (.pair .nil .nil))

omit [SampleableType Pt] in
@[simp] theorem eval_initSimCE {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty ASig)}
    (pqA pqB : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) (ρ : Env Γ) :
    (initSimCE pqA pqB).eval ρ = simFullEnc (initSimC (pqA.eval ρ) (pqB.eval ρ)) := by
  simp only [initSimCE, initSimMirE, keptUnknownE, Expr.eval, simFullEnc, initSimC, simBaseEnc,
    initSim, simMirEnc, keptEnc, Kept.unknown, List.map_nil]
  rfl

omit [SampleableType Pt] in
theorem cost_initSimCE {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty ASig)}
    (pqA pqB : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) :
    (initSimCE pqA pqB).cost ≤ pqA.cost + pqB.cost + 80 := by
  have hb0 : bits 0 = 1 := rfl
  have hd : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (ReductionDsl.AtomicPureOp.u32Lit 0))))) = 1 := rfl
  simp only [initSimCE, initSimMirE, keptUnknownE, Expr.cost, hb0, hd]; omega

/-- Concrete `init` computation for `simFig8` over `atomicSessionOps` and `fig8SmIface`. -/
@[expose] def simFig8InitC (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [.unit] (.prod .unit (simFullT ℓ Pt)) :=
  .bind (atomicDraw256 (I := fig8SmIface ℓ Pt) rfl)
    (.ret (.pair .unit
      (initSimCE
        (sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero)))
        (sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))))))

private theorem simFig8InitC_cost_le (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simFig8InitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 600 := by
  let pqA : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit] (B 32) :=
    sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero))
  let pqB : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit] (B 32) :=
    sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))
  have hc := cost_initSimCE pqA pqB
  have hcA : pqA.cost = 213 := rfl
  have hcB : pqB.cost = 213 := rfl
  have hdraw := atomicDraw256_cost (ℓ := ℓ) (Pt := Pt)
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := fig8SmIface ℓ Pt) (Γ := [.unit]) rfl
  dsimp only [simFig8InitC, Comp.cost, Expr.cost]; dsimp only [pqA, pqB] at hc hcA hcB
  rw [hdraw]; omega

@[expose] def simFig8InitImpl (C : Crypto) (K : MlKem) :
    Fig8Comp Pt ℓ (Unit × LibsignalToModularSchemeSimState Bytes Pt ℓ) := do
  let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256))
  return ((), initSimC (spqrV1Init C.F K .a2b pqrKey) (spqrV1Init C.F K .b2a pqrKey))

theorem simFig8InitC_eval (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simFig8InitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).eval (.cons () .nil) =
      Prod.map id simFullEnc <$> simFig8InitImpl (ℓ := ℓ) (Pt := Pt) C K := by
  unfold simFig8InitC simFig8InitImpl
  rw [SessionProgCommon.comp_eval_bind, atomicDraw256_eval]
  have hlift : (fig8SmIface ℓ Pt).liftP ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) =
      (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256)) := by
    induction ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind n mx ih =>
      dsimp only [Iface.liftP] at ih ⊢; rw [simulateQ_bind, simulateQ_query]; exact bind_congr ih
  rw [hlift]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  rw [SessionProgCommon.comp_eval_ret]
  change pure ((), (initSimCE _ _).eval (.cons pqrKey (.cons () .nil) : Env [BV256, .unit])) = _
  rw [eval_initSimCE, eval_sessSpqrKemOp, eval_sessSpqrKemOp]
  dsimp only [ReductionDsl.AtomicSpqrKemOp.eval, Expr.eval]
  rw [atomicSpqrV1InitOp_lossless, atomicSpqrV1InitOp_lossless]; rfl

@[expose] def simFig8FinishC (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, .bool] .bool :=
  .ret (.var (.succ .zero))

@[simp] theorem simFig8FinishC_eval (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (s : (simFullT ℓ Pt).denote) (b : Bool) :
    (simFig8FinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).eval
      (.cons s (.cons b .nil)) = pure b :=
  rfl

/-- Assemble `simFig8` as a `CostedReduction` from any step handler `step` on `simFullT ℓ Pt`,
with automatic fallback to `dummyBoolSessionRed` when `¬ (ℓ < 10 ^ 6)`. -/
@[expose] def simFig8ProgOfStep (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt))) :
    CostedReduction
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
  if _hℓ : ℓ < 10 ^ 6 then
    { σ := simFullT ℓ Pt
      init := simFig8InitC C K Dh encPt encT decT lam
      handle := step
      finish := simFig8FinishC C K Dh encPt encT decT lam }
  else
    dummyBoolSessionRed (fig8SmIface ℓ Pt) .unit

private theorem simFig8ProgOfStep_totalQueries_le (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : ℕ)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1) :
    (simFig8ProgOfStep C K Dh encPt encT decT lam step).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  unfold simFig8ProgOfStep
  split_ifs
  · have hi : (simFig8InitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).queries
        (fun _ => 1) (fun _ => 0) = 0 := by simp [simFig8InitC, Comp.queries, atomicDraw256_queries_zero]
    have hf : (simFig8FinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).queries
        (fun _ => 1) (fun _ => 0) = 0 := rfl
    simp only [CostedReduction.totalQueries, hi, hf, zero_add, add_zero]
    exact (Nat.mul_le_mul_left q hstep_q).trans (by omega)
  · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le q

private theorem simFig8ProgOfStep_totalCost_le (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep_c : ℓ < 10 ^ 6 → step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1)) :
    (simFig8ProgOfStep C K Dh encPt encT decT lam step).totalCost q ≤
      ratchetCostBudget q (qep + 1) := by
  unfold simFig8ProgOfStep
  split_ifs with hℓ
  · have hi := simFig8InitC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf : (simFig8FinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4 := by
      simp [simFig8FinishC, Comp.cost, Expr.cost]
    have hs := hstep_c hℓ
    have hmul := Nat.mul_le_mul_left q (show max 1 (step.cost + 16) ≤
      199000020 + 100000000 * q + 4096 * bits (qep + 1) by omega)
    exact (show (CostedReduction.mk (σ := simFullT ℓ Pt)
        (simFig8InitC C K Dh encPt encT decT lam) step
        (simFig8FinishC C K Dh encPt encT decT lam) :
          CostedReduction _ _ _ (e2eSessionCodec ℓ Pt) _ _ _ _).totalCost q ≤
        600 + q * (199000020 + 100000000 * q + 4096 * bits (qep + 1)) + 4 by
      dsimp only [CostedReduction.totalCost]; omega).trans
      (session_cost_le_ratchetCostBudget q (qep + 1) 600 4 199000020 100000000 4096
        (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact dummyBoolSessionRed_totalCost_le (fig8SmIface ℓ Pt) rfl .unit q (qep + 1)

end LoopAndCost

/-! ## `descBits` and `ratchetDescBudget` bounds -/

section DescBits

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSortDescBits atomicTyDescBits varIdx atomicPureOpDescBits atomicSymOpDescBits
   atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits
   descBitBudget ratchetDescBudget)

/-- Total syntactic description bit-length of a session-level `CostedReduction` over
`atomicSessionOps` and `fig8SmIface` (charging `8` bits per sampler and oracle tag). -/
@[expose] def atomicFig8RedDescBits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {GC : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIface ℓ Pt) G GC rIn aIn aOut out) : ℕ :=
  atomicTyDescBits R.σ + atomicTyDescBits rIn + atomicTyDescBits aIn +
    atomicTyDescBits aOut + atomicTyDescBits out +
    (atomicTyDescBits GC.Q + atomicTyDescBits GC.R) +
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.init +
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.handle +
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.finish

theorem simFullT_descBits_le (ℓ : ℕ) (Pt : Type) :
    atomicTyDescBits (simFullT ℓ Pt) ≤ 2000 := by
  have hb32 : bits ((32 : ℕ+) : ℕ) = 6 := by decide
  dsimp only [simFullT, simBaseT, simMirT, simRecT, ghostChainT, keptT, snapT, sentEntryT,
    fig8CtT, ReductionDsl.fig8HdrT, fig8StT, fsSendStT, fsRecvStT, ReductionDsl.ckaStT,
    ReductionDsl.lctT, ReductionDsl.wireSaltCtT, ReductionDsl.B, ReductionDsl.PB,
    ReductionDsl.BV128, ReductionDsl.U64, PK, U32, BV256, PlainT, PtT, GhostStT, posTy,
    atomicTyDescBits, atomicSortDescBits]
  rw [hb32]; omega

private theorem simFig8ProgOfStep_descBits_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep_d : ℓ < 10 ^ 6 →
      atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
        2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1))) :
    atomicFig8RedDescBits (simFig8ProgOfStep C K Dh encPt encT decT lam step) ≤
      ratchetDescBudget q (qep + 1) := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb32 : bits ((32 : ℕ+) : ℕ) = 6 := by decide
  have hQ : atomicTyDescBits (e2eSessionCodec ℓ Pt).Q ≤ 200 := by
    dsimp only [e2eSessionCodec, ReductionDsl.smQT, ReductionDsl.B, atomicTyDescBits,
      atomicSortDescBits]; rw [hb32]; omega
  have hR : atomicTyDescBits (e2eSessionCodec ℓ Pt).R ≤ 200 := by
    dsimp only [e2eSessionCodec, ReductionDsl.smRT, atomicTyDescBits, atomicSortDescBits]; omega
  have hu : atomicTyDescBits (.unit : Ty (atomicSig ℓ Pt)) = 4 := rfl
  have hb : atomicTyDescBits (.bool : Ty (atomicSig ℓ Pt)) = 4 := rfl
  unfold simFig8ProgOfStep
  split_ifs with hℓ
  · unfold atomicFig8RedDescBits ratchetDescBudget descBitBudget
    have hσ := simFullT_descBits_le ℓ Pt
    have hi : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (simFig8InitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 2000 := by
      dsimp only [simFig8InitC, atomicDraw256, initSimCE, initSimMirE, keptUnknownE,
        sessPureOp, sessSpqrKemOp, simRecT, ghostChainT, posTy, PlainT, PK,
        ReductionDsl.B, ReductionDsl.PB, fig8CtT, ReductionDsl.fig8HdrT, fsRecvStT,
        ReductionDsl.lctT, ReductionDsl.wireSaltCtT, ReductionDsl.BV128, ReductionDsl.U64,
        BV256, PtT, varIdx, atomicCompDescBits, atomicExprDescBits, atomicSessionOpDescBits,
        atomicPureOpDescBits, atomicTyDescBits, atomicSortDescBits]
      rw [hb0, hb32]; omega
    have hf : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (simFig8FinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 50 := by
      dsimp only [simFig8FinishC, varIdx, atomicCompDescBits, atomicExprDescBits]; rw [hb1]; omega
    have hs := hstep_d hℓ; dsimp only at *; omega
  · unfold atomicFig8RedDescBits ratchetDescBudget descBitBudget
    have hh : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIface ℓ Pt) .unit).handle ≤ 300 := by
      dsimp only [dummyBoolSessionRed, e2eSessionCodec, ReductionDsl.smRT,
        atomicCompDescBits, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits]; omega
    have hi : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIface ℓ Pt) .unit).init ≤ 50 := by
      dsimp only [dummyBoolSessionRed, atomicCompDescBits, atomicExprDescBits]; omega
    have hf : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIface ℓ Pt) .unit).finish ≤ 50 := by
      dsimp only [dummyBoolSessionRed, atomicCompDescBits, atomicExprDescBits]; omega
    have hσ : atomicTyDescBits (dummyBoolSessionRed
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (fig8SmIface ℓ Pt) .unit).σ = 4 := rfl
    omega

private theorem two_mul_atomicSessionOps_opSize_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    2 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).opSize o ≤
      KemFailRedLoopAndCost.atomicSessionOpDescBits o := by
  rcases o with (((o | (_ | _)) | _) | (_ | _)) | _
  · cases o <;>
      dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
        _root_.ReductionDsl.atomicFsOps, _root_.ReductionDsl.atomicPureOps,
        Ops.sum, Sum.elim, _root_.ReductionDsl.AtomicPureOp.opSize,
        KemFailRedLoopAndCost.atomicSessionOpDescBits,
        KemFailRedLoopAndCost.atomicPureOpDescBits] <;> omega
  all_goals dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
    _root_.ReductionDsl.atomicFsOps, Ops.sum, Sum.elim,
    KemFailRedLoopAndCost.atomicSessionOpDescBits]; omega

theorem two_mul_expr_size_le_atomicExprDescBits {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (opBits : O.Op → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t)
    (hop : ∀ o, 2 * O.opSize o ≤ opBits o :=
      by intro o; exact two_mul_atomicSessionOps_opSize_le_local o) :
    2 * e.size ≤ KemFailRedLoopAndCost.atomicExprDescBits opBits e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [Expr.size, KemFailRedLoopAndCost.atomicExprDescBits]; omega
  | add _ _ ha hb | sub _ _ ha hb | lt _ _ ha hb | eqN _ _ ha hb | and _ _ ha hb
  | pair _ _ ha hb | cons _ _ ha hb | take _ _ ha hb | tget _ _ ha hb
  | appendL _ _ _ ha hb | findB _ _ _ ha hb | anyB _ _ _ ha hb | mapB _ _ _ ha hb
  | letE _ _ ha hb =>
    simp only [Expr.size, KemFailRedLoopAndCost.atomicExprDescBits]; omega
  | mulK _ _ ha | divK _ _ ha | modK _ _ ha | not _ ha | fst _ ha | snd _ ha
  | inl _ ha | inr _ ha | some _ ha | len _ ha | tconst _ ha =>
    simp only [Expr.size, KemFailRedLoopAndCost.atomicExprDescBits]; omega
  | ite _ _ _ hc ha hb | tset _ _ _ hc ha hb | caseOpt _ _ _ hc ha hb
  | caseSum _ _ _ hc ha hb | foldrB _ _ _ _ hc ha hb =>
    simp only [Expr.size, KemFailRedLoopAndCost.atomicExprDescBits]; omega
  | op o _ ha =>
    have ho := hop o
    simp only [Expr.size, KemFailRedLoopAndCost.atomicExprDescBits]; omega

theorem two_mul_comp_size_le_atomicCompDescBits {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (opBits : O.Op → ℕ) (sBits : I.smp.Samp → ℕ) (qBits : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t)
    (hop : ∀ o, 2 * O.opSize o ≤ opBits o :=
      by intro o; exact two_mul_atomicSessionOps_opSize_le_local o) :
    2 * c.size ≤ KemFailRedLoopAndCost.atomicCompDescBits opBits sBits qBits c := by
  induction c with
  | bind _ _ _ _ => simp only [Comp.size, KemFailRedLoopAndCost.atomicCompDescBits]; omega
  | ret e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _
  | sample _ e | query _ e | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
    have := two_mul_expr_size_le_atomicExprDescBits opBits e hop
    simp only [Comp.size, KemFailRedLoopAndCost.atomicCompDescBits]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := two_mul_expr_size_le_atomicExprDescBits opBits l hop
    have := two_mul_expr_size_le_atomicExprDescBits opBits mk hop
    simp only [Comp.size, KemFailRedLoopAndCost.atomicCompDescBits]; omega

theorem simFig8ProgOfStep_gRedBounded_of_clamp_linear {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep₀ qep q : ℕ)
    (hqep₀ : qep₀ ≤ qep)
    (hClamp : qep₀ ≤ ratchetCostBudget q (qep + 1))
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hstep_c : ℓ < 10 ^ 6 →
      step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep₀ + 1))
    (hstep_d : ℓ < 10 ^ 6 →
      KemFailRedLoopAndCost.atomicCompDescBits KemFailRedLoopAndCost.atomicSessionOpDescBits
        (fun _ => 8) (fun _ => 8) step ≤
        2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep₀ + 1) + (qep₀ + 1))) :
    GRedBounded (simFig8ProgOfStep C K Dh encPt encT decT lam step)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) := by
  have hBmono : ratchetCostBudget q (qep₀ + 1) ≤ ratchetCostBudget q (qep + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (bits_mono (Nat.add_le_add_right hqep₀ 1)) _)
  refine gRedBounded_of_bounds _ (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1))
    ((simFig8ProgOfStep_totalCost_le C K Dh encPt encT decT lam qep₀ q step hstep_c).trans hBmono)
    ?_ (simFig8ProgOfStep_totalQueries_le C K Dh encPt encT decT lam q step hstep_q)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.fig8SmIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)
  have h2R : ∀ R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIface ℓ Pt) (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool, 2 * R.size ≤ atomicFig8RedDescBits R := fun R => by
    have hi := two_mul_comp_size_le_atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.init
    have hh := two_mul_comp_size_le_atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.handle
    have hf := two_mul_comp_size_le_atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.finish
    calc 2 * R.size = 2 * R.init.size + 2 * R.handle.size + 2 * R.finish.size := by
          dsimp only [CostedReduction.size]; omega
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hi hh) hf
      _ ≤ atomicFig8RedDescBits R := by dsimp only [atomicFig8RedDescBits]; omega
  have h2 := (h2R _).trans (simFig8ProgOfStep_descBits_le C K Dh encPt encT decT lam qep₀ q step hstep_d)
  dsimp only [ratchetDescBudget, descBitBudget] at h2
  set B := ratchetCostBudget q (qep + 1)
  have hBpos : 16777216 * (q + 1) ≤ B := ratchetCostBudget_pos q (qep + 1)
  have hbits : bits (ratchetCostBudget q (qep₀ + 1) + (qep₀ + 1)) ≤ 3 + bits B := by
    have hm1 := bits_mono (show ratchetCostBudget q (qep₀ + 1) + (qep₀ + 1) ≤ 4 * B by omega)
    have hm2 := bits_mul_le 4 B
    have hb4 : bits 4 = 3 := by decide
    omega
  have hred : 2 ^ 22 + 3 * 2 ^ 12 ≤ reductionSizeBudget := by decide
  omega

end DescBits

/-! ## Semantic loop and `comp`-canonicalization equivalence -/

section SemanticCoupling

open CryptoGames.SM (noBobSendInEpoch0 noAliceCorrWhileAliceBelowEpoch10)
open CryptoGames.LibsignalSession (Params LengthsOk)
open CryptoGames.Ratchet.LibsignalSim
  (inReceiveOnlyEpoch onAcceptPure onAnswerPure scPostSendPure
   SimStateInv SimCStateInv SimCStateBounded evalCKClamp evalCKClamp_eq_evalCK
   SemHook semSendHook semFwdAnswerHook semResyncHook semFwdEvictHook semFwdHook semRecvHook
   semCorrHook semCorrHookDedup semHandleHook semHandleHookDedup
   semHandleHookDedup_preserves_sC_inv simStateCanon simStateCanon_idem
   simStateCCanon simStateCCanon_idem)
open Computational.Proofs.GameHop.CompDedup
  (afterCorrDedup canonComp canonComp_epMgmt canonComp_record canonComp_accept
   canonComp_trivial canonComp_corrAllowed canonComp_afterCorr canonComp_afterCorrDedup
   countLe_nil run'_simulateQ_eq_of_idem_proj)

/-- Truncate each receiver chain's `skippedKeys` list in `Fig8St Pt` to at most `B_skip` entries. -/
@[expose] def fig8StTruncSk {Pt : Type} (B_skip : ℕ) (st : Fig8St Pt) : Fig8St Pt :=
  { st with
    vR := fun t => (st.vR t).map fun v => { v with skippedKeys := v.skippedKeys.take B_skip } }

@[expose] def fig8StTruncSkOpt {Pt : Type} (B_skip? : Option ℕ) (st : Fig8St Pt) : Fig8St Pt :=
  match B_skip? with
  | none => st
  | some B_skip => fig8StTruncSk B_skip st

@[simp] theorem fig8StTruncSkOpt_none {Pt : Type} (st : Fig8St Pt) :
    fig8StTruncSkOpt none st = st := rfl

/-- Identity `SemHook` forwarding `SM.spec` queries to the underlying `Fig8Spec Pt ℓ` game
(with optional `B_skip?` truncation on `corrQuery` outputs). -/
@[expose] def fig8IdSemHook {PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ}
    (B_skip? : Option ℕ := none) :
    SemHook PQC Pt ℓ
      (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (Fig8C Pt))
      Unit where
  sampleBv256 := liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
  samplePqc := liftM ($ᵗ PQC : ProbComp PQC)
  onSendCoins _ _ _ := pure ((), ())
  onTr Q m rc _ := do
    let res ← CryptoGames.SM.transmitQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q m rc
    return (res, ())
  onCh Q m₀ m₁ rc _ := do
    let res ← CryptoGames.SM.challQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q m₀ m₁ rc
    return (res, ())
  onDl Q c _ := do
    let res ← CryptoGames.SM.deliverQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q c
    return (res, ())
  onIj Q c _ := do
    let res ← CryptoGames.SM.injectQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q c
    return (res, ())
  onCr Q _ := do
    let res ← CryptoGames.SM.corrQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q
    return (res.map (fig8StTruncSkOpt B_skip?), ())
  onProbe _ _ _ := pure ()
  onDeliverPost _ _ _ _ := pure ()

section CanonComm

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

omit [DecidableEq Pt] [Zero Pt] in
private theorem onAcceptPure_simStateCanon' (qep : ℕ) (Q : Party) (w : Bytes)
    (isDel : Bool) (t i : ℕ) (msg : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (s : SimState PQ Pt ℓ) :
    Prod.map id simStateCanon (onAcceptPure qep Q w isDel t i msg ci? T pq' s) =
      Prod.map id simStateCanon (onAcceptPure qep Q w isDel t i msg ci? T pq' (simStateCanon s)) := by
  unfold onAcceptPure; dsimp only [Prod.map, id_eq, simStateCanon]
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hqep : qep + 1 < t
    · simp [hqep, canonComp, List.dedup_idem]
    · simp only [hqep, ↓reduceIte, canonComp_trivial]
      cases s.mir.trivial 3 ⟨Q.other, t, i⟩
      · simp [canonComp, List.dedup_idem]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [← canonComp_accept s.mir Q () ⟨Q.other, t, i⟩]
        simp [canonComp, List.dedup_idem]
  · simp only [↓reduceIte, show (canonComp s.mir).inTransit Q.other w = s.mir.inTransit Q.other w from rfl]
    rcases s.mir.inTransit Q.other w with _ | r
    · simp [canonComp, List.dedup_idem]
    · simp only [show (canonComp s.mir).chall = s.mir.chall from rfl, Prod.mk.injEq, true_and]
      rw [← canonComp_accept s.mir Q () r.pos]
      simp [canonComp, List.dedup_idem]

omit [DecidableEq Pt] in
private theorem semSendHook_simStateCCanon' {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semSendHook P Dh encPt encT lam sh qep sC ex Q m₀ chal r =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semSendHook P Dh encPt encT lam sh qep (simStateCCanon sC) ex Q m₀ chal r := by
  unfold semSendHook
  have h1 : ((simStateCCanon sC).base.stopped || (simStateCCanon sC).base.mir.win ||
      !(noBobSendInEpoch0 (simStateCCanon sC).base.mir Q)) =
      (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) := rfl
  rw [h1]
  by_cases hc1 : (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) = true
  · simp [hc1, Prod.map, simStateCCanon_idem]
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    rw [show (simStateCCanon sC).base.mir.epMgmt 3 qep Q r.isSome =
        Option.map canonComp (sC.base.mir.epMgmt 3 qep Q r.isSome) from
      (canonComp_epMgmt sC.base.mir 3 qep Q r.isSome).symm]
    rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · simp [Prod.map, simStateCCanon_idem]
    · dsimp only [Option.map]
      rw [show (chal.isSome && !(canonComp s₁).safeCh 3 Q) = (chal.isSome && !(s₁.safeCh 3 Q)) from rfl]
      by_cases hc2 : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · simp [hc2, Prod.map, simStateCCanon_idem]
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte, map_bind]
        refine bind_congr fun ⟨rq, rc⟩ => bind_congr fun ⟨exOk, exFail⟩ => ?_
        dsimp only []
        simp only [show ∀ Q rq pn, CryptoGames.Ratchet.LibsignalSim.mkPub (P := P) (simStateCCanon sC).base Q rq pn =
            CryptoGames.Ratchet.LibsignalSim.mkPub (P := P) sC.base Q rq pn from fun _ _ _ => rfl,
          show (canonComp s₁).epoch = s₁.epoch from rfl,
          show (simStateCCanon sC).base.mir.epoch = sC.base.mir.epoch from rfl,
          show (simStateCCanon sC).base.mir.idx = sC.base.mir.idx from rfl,
          show (simStateCCanon sC).base.pn = sC.base.pn from rfl]
        rcases CryptoGames.Ratchet.LibsignalSim.mkPub (P := P) sC.base Q rq
            (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1)
             else sC.base.pn Q) with _ | ⟨pq', pub⟩
        · simp [Prod.map, simStateCCanon_idem]
        · simp only [map_bind]
          refine bind_congr fun ⟨res, ex₂⟩ => ?_
          rcases res with _ | c
          · simp [Prod.map, simStateCCanon_idem]
          · simp only [map_pure, Prod.map, id_eq]
            congr 1; refine Prod.ext rfl (Prod.ext ?_ rfl)
            simp only [simStateCCanon, simStateCanon, scPostSendPure]
            congr 2; exact canonComp_record s₁ 3 Q () _ chal.isSome

private theorem semFwdAnswerHook_simStateCCanon' {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : Fig8C Pt) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semFwdAnswerHook P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c' =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semFwdAnswerHook P Dh encPt encT lam sh qep (simStateCCanon sC) ex Q w isDel ci? Tpk pq' c' := by
  unfold semFwdAnswerHook; dsimp only []
  rw [show ((simStateCCanon sC).base.honest.any fun wc =>
        decide (wc.2 = c') && ((simStateCCanon sC).base.mir.inTransit Q.other wc.1).isSome) =
      (sC.base.honest.any fun wc =>
        decide (wc.2 = c') && (sC.base.mir.inTransit Q.other wc.1).isSome) from rfl,
    map_bind, map_bind]
  refine bind_congr fun ⟨res, ex₁⟩ => ?_
  have hon : Prod.map id simStateCanon (onAnswerPure qep Q w isDel ci? Tpk pq' res sC.base) =
      Prod.map id simStateCanon (onAnswerPure qep Q w isDel ci? Tpk pq' res (simStateCanon sC.base)) := by
    rcases res with _ | (_ | ⟨t, i, pm⟩)
    · simp [onAnswerPure, Prod.map, simStateCanon_idem]
    · simp [onAnswerPure, Prod.map, simStateCanon_idem]
    · exact onAcceptPure_simStateCanon' qep Q w isDel t i ((pm.map (·.2)).getD default) ci? Tpk pq' sC.base
  have hrr := congrArg Prod.fst hon; have hst := congrArg Prod.snd hon
  dsimp only [Prod.map, id_eq] at hrr hst
  simp only [map_pure, Prod.map, id_eq, simStateCCanon]; rw [← hrr, ← hst]
  rcases res with _ | (_ | ⟨t, i, pm⟩) <;> rfl

private theorem semFwdHook_simStateCCanon' {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semFwdHook P Dh encPt encT lam sh qep B sC ex Q w isDel ci? Tpk pq' honestC c' =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semFwdHook P Dh encPt encT lam sh qep B (simStateCCanon sC) ex Q w isDel ci? Tpk pq' honestC c' := by
  unfold semFwdHook
  rcases honestC with _ | c
  · exact semFwdAnswerHook_simStateCCanon' P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c'
  · dsimp only []
    rw [show (simStateCCanon sC).base.mir.safeInj 3 = sC.base.mir.safeInj 3 from rfl,
        show evalCKClamp P Dh encPt encT lam B (simStateCCanon sC) Q w c c' =
          evalCKClamp P Dh encPt encT lam B sC Q w c c' from rfl]
    split_ifs
    · rcases evalCKClamp P Dh encPt encT lam B sC Q w c c' with _ | r
      · simp [Prod.map, simStateCCanon_idem]
      · unfold semResyncHook
        rcases r with _ | ⟨t, i, ⟨pub, m'⟩⟩
        · simp [Prod.map, simStateCCanon_idem]
        · simp only [map_bind]; refine bind_congr fun ⟨res, ex₁⟩ => ?_
          rcases res with _ | (_ | ⟨t_dl, i_dl, pm_dl⟩)
          · simp [Prod.map, simStateCCanon_idem]
          · simp [Prod.map, simStateCCanon_idem]
          · have hon := onAcceptPure_simStateCanon' qep Q w true t i m' ci? Tpk pq' sC.base
            have hrr := congrArg Prod.fst hon; have hst := congrArg Prod.snd hon
            dsimp only [Prod.map, id_eq] at hrr hst
            simp only [map_pure, Prod.map, id_eq, simStateCCanon]; rw [← hrr, ← hst]
    · exact semFwdAnswerHook_simStateCCanon' P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c'

private theorem semRecvHook_simStateCCanon' {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w isDel =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semRecvHook P Dh encPt encT decT lam sh qep B (simStateCCanon sC) ex Q w isDel := by
  unfold semRecvHook; dsimp only []
  rw [show (simStateCCanon sC).base.stopped = sC.base.stopped from rfl,
      show (simStateCCanon sC).base.mir.win = sC.base.mir.win from rfl,
      show (simStateCCanon sC).base.mir.inTransit Q.other w = sC.base.mir.inTransit Q.other w from rfl,
      show (simStateCCanon sC).base.mir.safeInj 3 = sC.base.mir.safeInj 3 from rfl,
      show (simStateCCanon sC).base.pq = sC.base.pq from rfl,
      show (simStateCCanon sC).base.honest = sC.base.honest from rfl,
      show (simStateCCanon sC).base.chains = sC.base.chains from rfl,
      show (simStateCCanon sC).base.mir.epoch = sC.base.mir.epoch from rfl,
      show inReceiveOnlyEpoch (simStateCCanon sC).base.mir Q = inReceiveOnlyEpoch sC.base.mir Q from rfl,
      show (simStateCCanon sC).base.amb = sC.base.amb from rfl]
  by_cases hr :
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
          !(CryptoGames.Ratchet.LibsignalInst.ratchetKeyAdmissible P.codec decT encT w)))) = true
  · simp [hr, Prod.map, simStateCCanon_idem]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rcases CryptoGames.Ratchet.LibsignalSim.simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩
    · simp [Prod.map, simStateCCanon_idem]
    · dsimp only []
      rcases hci : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci
      · rw [hci]; dsimp only []
        set honestC := (sC.base.honest.find? fun wc =>
          wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
        set evicted := (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true
        set saltEq := (honestC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true
        set amb := inReceiveOnlyEpoch sC.base.mir Q ||
          (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
        set sCAmb : LibsignalToModularSchemeSimState PQ Pt ℓ :=
          { sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }
        set sCAmbRhs : LibsignalToModularSchemeSimState PQ Pt ℓ :=
          { base := if amb then
              { mir := (simStateCCanon sC).base.mir
                pq := sC.base.pq
                pn := (simStateCCanon sC).base.pn
                unackA := (simStateCCanon sC).base.unackA
                honest := sC.base.honest
                chains := sC.base.chains
                amb := sC.base.amb + 1
                stopped := sC.base.stopped }
            else (simStateCCanon sC).base
            kept := (simStateCCanon sC).kept
            sent := (simStateCCanon sC).sent
            snaps := (simStateCCanon sC).snaps }
        have hsCAmb : sCAmbRhs = simStateCCanon sCAmb := by
          dsimp only [sCAmbRhs, sCAmb, simStateCCanon, simStateCanon]; split_ifs <;> rfl
        by_cases h1 : (evicted && saltEq) = true
        · simp [h1, Prod.map, simStateCCanon_idem]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (T? == some 0) = true
          · simp [h2, Prod.map, simStateCCanon_idem]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : (inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < i - 1) ||
                decide (2 ^ 32 ≤ i)) = true
            · simp only [h3, ↓reduceIte]; rw [hsCAmb]; simp [Prod.map, simStateCCanon_idem]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              rcases T? with _ | T
              · dsimp only []; rw [hsCAmb]; simp [Prod.map, simStateCCanon_idem]
              · dsimp only []; rw [hsCAmb]
                by_cases h4 : evicted = true
                · simp only [h4, ↓reduceIte]; unfold semFwdEvictHook
                  rw [show (simStateCCanon sCAmb).base.mir.safeInj 3 = sCAmb.base.mir.safeInj 3 from rfl]
                  split_ifs
                  · simp [Prod.map, simStateCCanon_idem]
                  · exact semFwdAnswerHook_simStateCCanon' P Dh encPt encT lam sh qep sCAmb ex Q w isDel none pk pq' _
                · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                  exact semFwdHook_simStateCCanon' P Dh encPt encT lam sh qep B sCAmb ex Q w isDel none pk pq' _ _
      · rw [hci]; dsimp only []
        by_cases hrej : (((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i) = true
        · simp only [hrej, ↓reduceIte]; simp [Prod.map, simStateCCanon_idem]
        · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
          exact semFwdHook_simStateCCanon' P Dh encPt encT lam sh qep B sC ex Q w isDel (some ci) pk pq' _ _

omit [DecidableEq Pt] [Zero Pt] in
private theorem semCorr_canon_cond (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    ((simStateCCanon sC).base.stopped || (simStateCCanon sC).base.mir.win ||
     !((simStateCCanon sC).base.mir.corrAllowed Q) ||
     inReceiveOnlyEpoch (simStateCCanon sC).base.mir Q ||
     !(noAliceCorrWhileAliceBelowEpoch10 (simStateCCanon sC).base.mir Q)) =
    (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
     inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) := by
  dsimp only [simStateCCanon, simStateCanon]; rw [canonComp_corrAllowed sC.base.mir Q]; rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem semCorrHook_canon_both {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (Q : Party) :
    (Prod.map id (Prod.map simStateCCanon id) <$>
        semCorrHookDedup P Dh encT sh sC ex Q =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semCorrHook P Dh encT sh (simStateCCanon sC) ex Q) ∧
    (Prod.map id (Prod.map simStateCCanon id) <$>
        semCorrHook P Dh encT sh sC ex Q =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semCorrHook P Dh encT sh (simStateCCanon sC) ex Q) := by
  have hgo : ∀ (f : GameState Unit (Plain ℓ) Bytes → Party → GameState Unit (Plain ℓ) Bytes)
      (hf : canonComp (f sC.base.mir Q) = canonComp ((canonComp sC.base.mir).afterCorr Q)),
      Prod.map id (Prod.map simStateCCanon id) <$>
        (if (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
              inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) then
          pure (none, (sC, ex))
        else do
          let (res, ex₁) ← sh.onCr Q ex
          match res with
          | none => pure (none, (sC, ex₁))
          | some fig8st =>
            let chains' : Party → List GhostChain :=
              if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
                match fig8st.γ with
                | .exp x => Function.update sC.base.chains Party.A
                    ((sC.base.chains Party.A).map fun g =>
                      if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
                | _ => sC.base.chains
              else sC.base.chains
            let ghostOut := CryptoGames.Ratchet.LibsignalSim.toGhost P { sC.base with chains := chains' } Q fig8st
            pure (some ghostOut, ({
              base := { sC.base with mir := f sC.base.mir Q, chains := chains' }
              kept := Function.update sC.kept Q (Kept.ofSt fig8st)
              sent := sC.sent
              snaps := (Q, sC.base.mir.epoch Q, ghostOut) :: sC.snaps }, ex₁))) =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semCorrHook P Dh encT sh (simStateCCanon sC) ex Q := by
    intro f hf; unfold semCorrHook; rw [semCorr_canon_cond sC Q]
    by_cases hc :
        (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
         inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
    · simp [hc, Prod.map, simStateCCanon_idem]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, map_bind]
      refine bind_congr fun ⟨res, ex₁⟩ => ?_
      rcases res with _ | fig8st
      · simp [Prod.map, simStateCCanon_idem]
      · simp only [map_pure, Prod.map, id_eq,
          show (simStateCCanon sC).base.mir.epoch = sC.base.mir.epoch from rfl,
          show (simStateCCanon sC).base.chains = sC.base.chains from rfl,
          show (simStateCCanon sC).kept = sC.kept from rfl,
          show (simStateCCanon sC).sent = sC.sent from rfl,
          show (simStateCCanon sC).snaps = sC.snaps from rfl,
          show ∀ cs, CryptoGames.Ratchet.LibsignalSim.toGhost (P := P)
            { (simStateCCanon sC).base with chains := cs } Q fig8st =
            CryptoGames.Ratchet.LibsignalSim.toGhost (P := P)
              { sC.base with chains := cs } Q fig8st from fun _ => rfl]
        congr 1; refine Prod.ext rfl (Prod.ext ?_ rfl)
        simp only [simStateCCanon, simStateCanon]; congr 2
  exact ⟨hgo afterCorrDedup (canonComp_afterCorrDedup sC.base.mir Q),
         hgo GameState.afterCorr (canonComp_afterCorr sC.base.mir Q)⟩

private theorem semHandleHook_canon_both {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) :
    (Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHookDedup P Dh encPt encT decT lam sh qep B t sC ex =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHook P Dh encPt encT decT lam sh qep B t (simStateCCanon sC) ex) ∧
    (Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHook P Dh encPt encT decT lam sh qep B t sC ex =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHook P Dh encPt encT decT lam sh qep B t (simStateCCanon sC) ex) := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact ⟨semSendHook_simStateCCanon' P Dh encPt encT lam sh qep sC ex Q m₀ none r,
           semSendHook_simStateCCanon' P Dh encPt encT lam sh qep sC ex Q m₀ none r⟩
  · exact ⟨semSendHook_simStateCCanon' P Dh encPt encT lam sh qep sC ex Q m₀ (some m₁) r,
           semSendHook_simStateCCanon' P Dh encPt encT lam sh qep sC ex Q m₀ (some m₁) r⟩
  · have hdel :
        Prod.map id (Prod.map simStateCCanon id) <$>
          semHandleHook P Dh encPt encT decT lam sh qep B (.inl (.inl (.inr (Q, w)))) sC ex =
        Prod.map id (Prod.map simStateCCanon id) <$>
          semHandleHook P Dh encPt encT decT lam sh qep B (.inl (.inl (.inr (Q, w)))) (simStateCCanon sC) ex := by
      unfold semHandleHook; dsimp only []
      rw [show (simStateCCanon sC).base.honest = sC.base.honest from rfl]
      have hrec := semRecvHook_simStateCCanon' P Dh encPt encT decT lam sh qep B sC ex Q w true
      set j? := sC.base.honest.reverse.findIdx? (fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
      have hpost : ∀ oa : OracleComp T
          (Option (RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState PQ Pt ℓ × Ex)),
          Prod.map id (Prod.map simStateCCanon id) <$>
            (oa >>= fun ⟨rr, sC₁, ex₁⟩ =>
              sh.onDeliverPost Q j? rr ex₁ >>= fun ex₂ => pure (rr, (sC₁, ex₂))) =
          (Prod.map id (Prod.map simStateCCanon id) <$> oa) >>= fun ⟨rr, sC₁, ex₁⟩ =>
            sh.onDeliverPost Q j? rr ex₁ >>= fun ex₂ => pure (rr, (sC₁, ex₂)) := fun oa => by
        rw [map_bind, bind_map_left]; exact bind_congr fun ⟨_, _, _⟩ => by simp [Prod.map]
      rw [hpost, hrec, ← hpost]
    exact ⟨hdel, hdel⟩
  · exact ⟨semRecvHook_simStateCCanon' P Dh encPt encT decT lam sh qep B sC ex Q w false,
           semRecvHook_simStateCCanon' P Dh encPt encT decT lam sh qep B sC ex Q w false⟩
  · exact semCorrHook_canon_both P Dh encT sh sC ex Q

theorem semHandleHookDedup_simStateCCanon' {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHookDedup P Dh encPt encT decT lam sh qep B t sC ex =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHook P Dh encPt encT decT lam sh qep B t (simStateCCanon sC) ex :=
  (semHandleHook_canon_both P Dh encPt encT decT lam sh qep B t sC ex).1

theorem semHandleHook_simStateCCanon' {ι : Type} {T : OracleSpec ι} {Ex : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (qep B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHook P Dh encPt encT decT lam sh qep B t sC ex =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semHandleHook P Dh encPt encT decT lam sh qep B t (simStateCCanon sC) ex :=
  (semHandleHook_canon_both P Dh encPt encT decT lam sh qep B t sC ex).2

end CanonComm

theorem simCStateInv_initSimC {PQ Pt : Type} {ℓ L q : ℕ} (hqL : q ≤ L) (pqA pqB : PQ) :
    SimCStateInv L q (initSimC (Pt := Pt) (ℓ := ℓ) pqA pqB) := by
  refine ⟨?_, by simp [initSimC, hqL], by simp [initSimC, hqL]⟩
  simp only [SimStateInv, initSimC, initSim, List.length_nil, zero_add]
  exact ⟨hqL, hqL, hqL, ⟨[], by simp [hqL], countLe_nil [], fun _ h => nomatch h⟩,
    by decide, by decide⟩

theorem lengthsOk_paramsIdsWithSpqr_v1 (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) {ℓ : ℕ} (hℓ : ℓ < 2 ^ 31) :
    CryptoGames.LibsignalSession.LengthsOk (paramsV1 C K idA idB) ℓ := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro st rq st' salt msg h
    exact Nat.lt_of_le_of_lt
      (CryptoVerification.SpqrV1Sync.SendTotal.spqrV1Send_msg_len_le C.F K st rq st' salt msg h)
      (by decide)
  · intro a h
    exact Nat.lt_of_le_of_lt
      (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 _ .A .B a h)
      (by decide)
  · intro a h
    exact Nat.lt_of_le_of_lt
      (Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 _ .B .A a h)
      (by decide)

theorem fig8StTruncSk_eq_self {Pt : Type} (B_skip : ℕ) (st : Fig8St Pt)
    (h : ∀ t v, st.vR t = some v → v.skippedKeys.length ≤ B_skip) :
    fig8StTruncSk B_skip st = st := by
  rcases st with ⟨id₀, root, vS, vR, γ, curCkaMsg, tcur⟩
  simp only [fig8StTruncSk, CryptoGames.SM.Construction.PartyState.mk.injEq, true_and, and_true]
  funext t; rcases hv : vR t with _ | ⟨ck, li, sk⟩
  · rfl
  · simp only [Option.map, Option.some.injEq, CryptoGames.FSAEAD.RatchetReceiverState.mk.injEq,
      true_and]
    exact List.take_of_length_le (h t ⟨ck, li, sk⟩ hv)

theorem fig8StTruncSkOpt_eq_self {Pt : Type} (B_skip? : Option ℕ) (st : Fig8St Pt)
    (h : ∀ B_skip, B_skip? = some B_skip →
      ∀ t v, st.vR t = some v → v.skippedKeys.length ≤ B_skip) :
    fig8StTruncSkOpt B_skip? st = st := by
  cases B_skip? with
  | none => rfl
  | some B_skip => exact fig8StTruncSk_eq_self B_skip st (h B_skip rfl)

/-- Semantic corruption hook matching `SimFig8State.toGhostE` + `keptUpdateCorrE` directly:
`toGhost` receives `fig8StTruncSkOpt B_skip? fig8st` while `Kept.ofSt` keeps `fig8st` untruncated. -/
@[expose] def semCorrHookTG {PQ PQC Pt : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (B_skip? : Option ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    Fig8Comp Pt ℓ (Option (GhostState PQ) × LibsignalToModularSchemeSimState PQ Pt ℓ) := do
  if sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
     inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) then
    return (none, sC)
  else
    let res ← CryptoGames.SM.corrQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q
    match res with
    | none => return (none, sC)
    | some fig8st =>
      let chains' : Party → List GhostChain :=
        if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
          match fig8st.γ with
          | .exp x => Function.update sC.base.chains Party.A
              ((sC.base.chains Party.A).map fun g =>
                if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => sC.base.chains
        else sC.base.chains
      let base' : SimState PQ Pt ℓ :=
        { sC.base with mir := sC.base.mir.afterCorr Q, chains := chains' }
      let ghostOut := CryptoGames.Ratchet.LibsignalSim.toGhost P
        { sC.base with chains := chains' } Q (fig8StTruncSkOpt B_skip? fig8st)
      let sC' : LibsignalToModularSchemeSimState PQ Pt ℓ :=
        { base := base'
          kept := Function.update sC.kept Q (Kept.ofSt fig8st)
          sent := sC.sent
          snaps := (Q, sC.base.mir.epoch Q, ghostOut) :: sC.snaps }
      return (some ghostOut, sC')

@[expose] def semCorrHookTGDedup {PQ PQC Pt : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (B_skip? : Option ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    Fig8Comp Pt ℓ (Option (GhostState PQ) × LibsignalToModularSchemeSimState PQ Pt ℓ) := do
  if sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
     inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) then
    return (none, sC)
  else
    let res ← CryptoGames.SM.corrQuery
      (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256)
      (C := Fig8C Pt) Q
    match res with
    | none => return (none, sC)
    | some fig8st =>
      let chains' : Party → List GhostChain :=
        if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
          match fig8st.γ with
          | .exp x => Function.update sC.base.chains Party.A
              ((sC.base.chains Party.A).map fun g =>
                if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => sC.base.chains
        else sC.base.chains
      let base' : SimState PQ Pt ℓ :=
        { sC.base with mir := afterCorrDedup sC.base.mir Q, chains := chains' }
      let ghostOut := CryptoGames.Ratchet.LibsignalSim.toGhost P
        { sC.base with chains := chains' } Q (fig8StTruncSkOpt B_skip? fig8st)
      let sC' : LibsignalToModularSchemeSimState PQ Pt ℓ :=
        { base := base'
          kept := Function.update sC.kept Q (Kept.ofSt fig8st)
          sent := sC.sent
          snaps := (Q, sC.base.mir.epoch Q, ghostOut) :: sC.snaps }
      return (some ghostOut, sC')

@[expose] def simFig8OracleTG {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
      (StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ))
  | .inl n => StateT.lift
    (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n))
  | .inr (.inr Q) => StateT.mk fun sC => semCorrHookTG P Dh encT B_skip? sC Q
  | .inr t => StateT.mk fun sC =>
    Prod.map id Prod.fst <$>
      semHandleHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B t sC ()

@[expose] def simFig8OracleTGDedup {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
      (StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ))
  | .inl n => StateT.lift
    (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n))
  | .inr (.inr Q) => StateT.mk fun sC => semCorrHookTGDedup P Dh encT B_skip? sC Q
  | .inr t => StateT.mk fun sC =>
    Prod.map id Prod.fst <$>
      semHandleHookDedup P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B t sC ()

/-- `B`-clamped semantic counterpart of `Refine.libsignalToModularSchemeSim` using `simFig8OracleTG`. -/
@[expose] def simFig8ClampTG {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    CryptoGames.SM.Adversary (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt) :=
  show Fig8Comp Pt ℓ Bool from do
    let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256))
    let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    (simulateQ (simFig8OracleTG P Dh encPt encT decT lam qep B B_skip?) A).run' sC₀

theorem semCorrHookTG_canon_both {PQ PQC Pt : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (B_skip? : Option ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    (Prod.map id simStateCCanon <$> semCorrHookTGDedup P Dh encT B_skip? sC Q =
      Prod.map id simStateCCanon <$> semCorrHookTG P Dh encT B_skip? (simStateCCanon sC) Q) ∧
    (Prod.map id simStateCCanon <$> semCorrHookTG P Dh encT B_skip? sC Q =
      Prod.map id simStateCCanon <$> semCorrHookTG P Dh encT B_skip? (simStateCCanon sC) Q) := by
  have hgo : ∀ (f : GameState Unit (Plain ℓ) Bytes → Party → GameState Unit (Plain ℓ) Bytes)
      (hf : canonComp (f sC.base.mir Q) = canonComp ((canonComp sC.base.mir).afterCorr Q)),
      Prod.map id simStateCCanon <$>
        (if sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
            inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) then
          pure (none, sC)
        else do
          let res ← CryptoGames.SM.corrQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
            (Coins := BitVec 256) (C := Fig8C Pt) Q
          match res with
          | none => pure (none, sC)
          | some fig8st =>
            let chains' : Party → List GhostChain :=
              if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
                match fig8st.γ with
                | .exp x => Function.update sC.base.chains Party.A
                    ((sC.base.chains Party.A).map fun g =>
                      if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
                | _ => sC.base.chains
              else sC.base.chains
            let ghostOut := CryptoGames.Ratchet.LibsignalSim.toGhost P
              { sC.base with chains := chains' } Q (fig8StTruncSkOpt B_skip? fig8st)
            pure (some ghostOut, {
              base := { sC.base with mir := f sC.base.mir Q, chains := chains' }
              kept := Function.update sC.kept Q (Kept.ofSt fig8st)
              sent := sC.sent
              snaps := (Q, sC.base.mir.epoch Q, ghostOut) :: sC.snaps })) =
      Prod.map id simStateCCanon <$> semCorrHookTG P Dh encT B_skip? (simStateCCanon sC) Q := by
    intro f hf; unfold semCorrHookTG; rw [semCorr_canon_cond sC Q]
    by_cases hc :
        (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
         inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
    · simp [hc, Prod.map, simStateCCanon_idem]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, map_bind]
      refine bind_congr fun res => ?_
      rcases res with _ | fig8st
      · simp [Prod.map, simStateCCanon_idem]
      · simp only [map_pure, Prod.map, id_eq,
          show (simStateCCanon sC).base.mir.epoch = sC.base.mir.epoch from rfl,
          show (simStateCCanon sC).base.chains = sC.base.chains from rfl,
          show (simStateCCanon sC).kept = sC.kept from rfl,
          show (simStateCCanon sC).sent = sC.sent from rfl,
          show (simStateCCanon sC).snaps = sC.snaps from rfl,
          show ∀ cs st₀, CryptoGames.Ratchet.LibsignalSim.toGhost (P := P)
            { (simStateCCanon sC).base with chains := cs } Q st₀ =
            CryptoGames.Ratchet.LibsignalSim.toGhost (P := P)
              { sC.base with chains := cs } Q st₀ from fun _ _ => rfl]
        congr 1; refine Prod.ext rfl ?_
        simp only [simStateCCanon, simStateCanon]; congr 2
  exact ⟨hgo afterCorrDedup (canonComp_afterCorrDedup sC.base.mir Q),
         hgo GameState.afterCorr (canonComp_afterCorr sC.base.mir Q)⟩

theorem run'_simulateQ_simFig8OracleTGDedup_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    (simulateQ (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?) A).run' sC =
      (simulateQ (simFig8OracleTG P Dh encPt encT decT lam qep B B_skip?) A).run' sC := by
  have hmc : ∀ {α : Type} (oa : Fig8Comp Pt ℓ (α × (LibsignalToModularSchemeSimState PQ Pt ℓ × Unit))),
      Prod.map id simStateCCanon <$> (Prod.map id Prod.fst <$> oa) =
        Prod.map id Prod.fst <$> (Prod.map id (Prod.map simStateCCanon id) <$> oa) :=
    fun _ => by simp [Functor.map_map, Prod.map]
  refine run'_simulateQ_eq_of_idem_proj
    (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?)
    (simFig8OracleTG P Dh encPt encT decT lam qep B B_skip?) simStateCCanon ?_ ?_ A rfl
  · rintro (n | (t₀ | Q)) sC₀
    · simp [simFig8OracleTGDedup, simFig8OracleTG, StateT.run_lift, Prod.map, simStateCCanon_idem]
    · dsimp only [simFig8OracleTGDedup, simFig8OracleTG, StateT.run, StateT.mk]
      exact (hmc _).trans ((congrArg (Functor.map (Prod.map id Prod.fst))
        (semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam
          (fig8IdSemHook (PQC := PQC) none) qep B (.inl t₀) sC₀ ())).trans (hmc _).symm)
    · exact (semCorrHookTG_canon_both P Dh encT B_skip? sC₀ Q).1
  · rintro (n | (t₀ | Q)) sC₀
    · simp [simFig8OracleTG, StateT.run_lift, Prod.map, simStateCCanon_idem]
    · dsimp only [simFig8OracleTG, StateT.run, StateT.mk]
      exact (hmc _).trans ((congrArg (Functor.map (Prod.map id Prod.fst))
        (semHandleHook_simStateCCanon' P Dh encPt encT decT lam
          (fig8IdSemHook (PQC := PQC) none) qep B (.inl t₀) sC₀ ())).trans (hmc _).symm)
    · exact (semCorrHookTG_canon_both P Dh encT B_skip? sC₀ Q).2

/-! ## Clamping equivalence -/

section IdHookAndGameEquiv

open CryptoGames (AEADScheme SMScheme)
open CryptoGames.SM (partyDec_partyEnc)
open CryptoGames.LibsignalSession (SignalMessageProtoCodec signalWireCodec)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim
  (simSend semDrawSendCoins liftQ putS mkPub fwd onAnswer onAccept
   fwd_run_eq onAnswer_run_eq_pure onAccept_run_eq_pure
   simParseRecvC pushChain fig8Clamp fsClampSim simKDecryptFig8)
open CryptoGames.Ratchet.LibsignalSimC
  (idHook runOnBaseState liftC simSendC fwdAnswerC resyncC fwdC fwdEvictC simRecvC simCorrC
   guardC simImplC simRunCWith runLibsignalToModularSchemeSim predictReceiveWithSnapshots
   predictReceive sentEval)

private abbrev FSpec (Pt : Type) (ℓ : ℕ) :=
  unifSpec + CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

private abbrev Fig8G (Pt : Type) (ℓ : ℕ) :=
  GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)

@[simp] private theorem monadLift_prob_run {σ : Type} {M : Type → Type} [Monad M] {α : Type}
    (mx : M α) (s : σ) :
    (liftM mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

private def runIdM {PQ Pt : Type} {ℓ : ℕ} {α : Type}
    (x : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    Fig8Comp Pt ℓ (α × (LibsignalToModularSchemeSimState PQ Pt ℓ × Unit)) := do
  let (a, sC') ← x.run sC
  return (a, (sC', ()))

@[simp] private theorem runIdM_pure {PQ Pt : Type} {ℓ : ℕ} {α : Type}
    (a : α) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    runIdM (pure a) sC = pure (a, (sC, ())) := rfl

private theorem runIdM_get_bind {PQ Pt : Type} {ℓ : ℕ} {α : Type}
    (f : LibsignalToModularSchemeSimState PQ Pt ℓ →
      StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    runIdM (get >>= f) sC = runIdM (f sC) sC := rfl

private theorem runIdM_ite_modify {PQ Pt : Type} {ℓ : ℕ} {α : Type} (c : Bool)
    (k : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    runIdM (if c then
        (modify (fun sC : LibsignalToModularSchemeSimState PQ Pt ℓ =>
          { sC with base := { sC.base with amb := sC.base.amb + 1 } }) >>= fun _ => k)
      else k) sC =
      runIdM k { sC with base := if c then { sC.base with amb := sC.base.amb + 1 } else sC.base } := by
  cases c <;> rfl

@[simp] private theorem stateT_lift_run_id {σ : Type} {M : Type → Type} [Monad M] {α : Type}
    (mx : M α) (s : σ) :
    (StateT.lift mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

@[simp] private theorem runOnBaseState_idHook_run {PQ Pt : Type} {ℓ : ℕ} {α : Type}
    (x : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    (runOnBaseState (H := idHook) x).run sC =
      (x.run sC.base >>= fun (a, s') => pure (a, { sC with base := s' })) := rfl

@[simp] private theorem liftC_idHook_run {PQ Pt : Type} {ℓ : ℕ} {α : Type}
    (x : Fig8Comp Pt ℓ α) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) :
    (liftC (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (H := idHook) x).run sC =
      (x >>= fun a => pure (a, sC)) := rfl

private theorem mem_st_pure {σ α : Type} {x a : α} {s s' : σ}
    (h : (x, s') ∈ support ((pure a : StateT σ ProbComp α).run s)) : x = a ∧ s' = s := by
  simpa [StateT.run_pure, support_pure] using h

private theorem mem_st_set_pure {σ α : Type} {x a : α} {s s₁ s' : σ}
    (h : (x, s') ∈ support ((set s₁ >>= fun _ => pure a : StateT σ ProbComp α).run s)) :
    x = a ∧ s' = s₁ := by
  simpa [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure] using h

private theorem mem_sim_pure_fst {Pt α β σ : Type} {ℓ : ℕ} {fg : QueryImpl (FSpec Pt ℓ) (StateT σ ProbComp)}
    {x a : α} {s₁ s₂ : β} {u u' : Unit} {gs gs' : σ}
    (h : ((x, s₁, u), gs') ∈ support ((simulateQ fg (pure (a, (s₂, u')))).run gs)) :
    s₁ = s₂ ∧ gs' = gs := by
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact ⟨h.1.2.1, h.2⟩

private theorem semSendHook_idHook_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    semSendHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep sC () Q m₀ chal r =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      runIdM (guardC (simSendC (P := P) (qep := qep) (fig := fig) (H := idHook) Q m₀ chal r)) sC := by
  dsimp only []
  by_cases hstop : sC.base.stopped = true
  · unfold semSendHook runIdM guardC; simp [hstop]
  · unfold semSendHook runIdM guardC simSendC simSend semDrawSendCoins
      CryptoGames.Ratchet.LibsignalSim.coin liftQ scPostSendPure putS
    simp only [hstop, Bool.false_or, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, runOnBaseState_idHook_run, pure_bind, bind_assoc]
    by_cases href : (sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) = true
    · simp [href]
    · simp only [href, Bool.false_eq_true, ↓reduceIte]
      rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
      · simp
      · dsimp only []
        by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true
        · simp [hch]
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, fig8IdSemHook]
          rcases r with _ | rq <;>
            simp only [bind_map_left, StateT.run_bind, stateT_lift_run_id, pure_bind, bind_assoc] <;>
            refine bind_congr fun x => ?_
          all_goals
            rcases mkPub (P := P) sC.base Q _
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1)
               else sC.base.pn Q) with _ | ⟨pq', pub⟩
            · simp
            · dsimp only []
              cases chal <;>
                simp only [StateT.run_bind, stateT_lift_run_id, pure_bind, bind_assoc]
              all_goals
                refine bind_congr fun res => ?_
                rcases res with _ | c
                · simp
                · rcases hkept : (sC.kept Q).full with _ | st <;> simp [hkept]; rfl

private theorem semFwdAnswerHook_idHook_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt]
    [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : Fig8C Pt) :
    semFwdAnswerHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep sC () Q w isDel ci? Tpk pq' c' =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let fs := lFS P.C P.codec ℓ encT idOf 25000
      runIdM (fwdAnswerC (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel ci? Tpk pq' c') sC := by
  unfold semFwdAnswerHook runIdM fwdAnswerC
  simp only [StateT.run_bind, runOnBaseState_idHook_run, fwd_run_eq, bind_assoc]
  split_ifs <;> simp only [fig8IdSemHook, pure_bind, bind_assoc] <;>
    (refine bind_congr fun res => ?_;
     rcases res with _ | (_ | ⟨t, i, pm⟩) <;> simp [onAnswer_run_eq_pure])

private theorem semFwdHook_idHook_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt]
    [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt)
    (hc' : ∀ c, honestC = some c → c ≠ c' → c'.1.1 ≤ B ∧ c'.2.1 ≤ B) :
    semFwdHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep B sC () Q w isDel ci? Tpk pq'
      honestC c' =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let fs := lFS P.C P.codec ℓ encT idOf 25000
      runIdM (fwdC (P := P) (qep := qep) (fig := fig) (fs := fs) (H := idHook)
        Q w isDel ci? Tpk pq' honestC c') sC := by
  unfold semFwdHook fwdC
  rcases honestC with _ | c
  · dsimp only []; rw [semFwdAnswerHook_idHook_eq]; simp [runIdM]
  · dsimp only []
    rw [show (!(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3))) =
      (decide (c ≠ c') && isDel && !(sC.base.mir.safeInj 3)) by rw [decide_not, Bool.and_assoc]]
    by_cases h : (decide (c ≠ c') && isDel && !(sC.base.mir.safeInj 3)) = true
    · obtain ⟨ht, hi⟩ := hc' c rfl (of_decide_eq_true (by revert h; cases decide (c ≠ c') <;> simp))
      simp only [h, ↓reduceIte, evalCKClamp_eq_evalCK P Dh encPt encT lam B sC Q w c c' ht hi]
      rcases heval : predictReceiveWithSnapshots
          (fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam)
          (fs := lFS P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000)
          P sC Q w c c' with _ | r
      · simp only [idHook, fig8IdSemHook, runIdM, StateT.run_bind, StateT.run_get, pure_bind,
          h, ↓reduceIte, heval, stateT_lift_run_id, StateT.run_pure]
      · simp only [runIdM, StateT.run_bind, StateT.run_get, pure_bind, h, ↓reduceIte, heval]
        unfold semResyncHook resyncC
        rcases r with _ | ⟨t, i, pub, m'⟩
        · simp
        · simp only [fig8IdSemHook, StateT.run_bind, liftC_idHook_run, pure_bind, bind_assoc]
          refine bind_congr fun res => ?_
          rcases res with _ | (_ | ⟨t', i', pm'⟩) <;>
            simp [runOnBaseState_idHook_run, onAccept_run_eq_pure]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [semFwdAnswerHook_idHook_eq]
      simp only [runIdM, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ↓reduceIte]

theorem semRecvHook_idHook_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt]
    [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (h232 : 2 ^ 32 ≤ B)
    (hep : sC.base.mir.epoch Q + 1 ≤ B)
    (hch : ∀ g ∈ sC.base.chains Q, g.epoch ≤ B) :
    Prod.map id Prod.fst <$>
        semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC () Q w isDel =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let fs := lFS P.C P.codec ℓ encT idOf 25000
      (guardC (simRecvC (P := P) (encT := encT) (decT := decT)
        (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel)).run sC := by
  suffices h : semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC () Q w isDel =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let fs := lFS P.C P.codec ℓ encT idOf 25000
      runIdM (guardC (simRecvC (P := P) (encT := encT) (decT := decT)
        (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel)) sC by
    rw [h]; simp [runIdM, map_eq_bind_pure_comp]
  dsimp only []
  by_cases hstop : sC.base.stopped = true
  · unfold semRecvHook runIdM guardC; simp [hstop]
  · have hgn : ∀ {α : Type} (x : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option α)),
        runIdM (guardC x) sC = runIdM x sC := fun _ => by unfold runIdM guardC; simp [hstop]
    rw [hgn]; unfold semRecvHook simRecvC
    rw [show (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome ||
          !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w)))) =
      (sC.base.mir.win || (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome ||
          !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w)))) by simp [hstop],
      runIdM_get_bind]
    by_cases hwin : sC.base.mir.win = true
    · simp [hwin, runIdM_pure]
    · simp only [hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases hdel : (isDel && (sC.base.mir.inTransit Q.other w).isNone) = true
      · simp [hdel, runIdM_pure]
      · simp only [hdel, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        by_cases hinj : (!isDel && ((sC.base.mir.inTransit Q.other w).isSome ||
            !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w))) = true
        · simp [hinj, runIdM_pure]
        · simp only [hinj, Bool.false_eq_true, ↓reduceIte]; unfold simParseRecvC; rw [partyDec_partyEnc]
          by_cases hlen : w.length < 9
          · simp [hlen, runIdM_pure]
          · simp only [hlen, ↓reduceIte]
            rcases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, rest⟩
            · simp [runIdM_pure]
            · cases haddr : CryptoGames.LibsignalAead.addressCheckPasses h.addresses (P.expectedAddrs Q)
              · simp [haddr, runIdM_pure]
              · cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet
                · dsimp only []
                  simp only [haddr, hpan, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                  rcases P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩
                  · simp [runIdM_pure]
                  · have hlt : h.counter.toNat < 2 ^ 32 := h.counter.isLt
                    dsimp only []; simp only [Nat.min_eq_left (show h.counter.toNat + 1 ≤ 2 ^ 32 by omega)]
                    rcases hfind : (sC.base.chains Q).findIdx?
                        (fun g => g.key == some h.senderRatchetKey) with _ | ci <;> simp only [hfind]
                    · by_cases hev : (((sC.base.honest.find? fun wc =>
                          wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                            (fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true &&
                        ((sC.base.honest.find? fun wc =>
                          wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                            (fun c => decide (c.2.2.2 = CryptoGames.effectiveHkdfSalt32 salt)) == some true) = true
                      · simp only [hev, ↓reduceIte, runIdM_pure]
                      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
                        by_cases hT0 : (decT h.senderRatchetKey == some 0) = true
                        · simp [hT0, runIdM_pure]
                        · simp only [hT0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                            runIdM_ite_modify]
                          by_cases hexit : (inReceiveOnlyEpoch sC.base.mir Q ||
                              decide (25000 < h.counter.toNat) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true
                          · simp only [hexit, ↓reduceIte, runIdM_pure]
                          · simp only [hexit, Bool.false_eq_true, ↓reduceIte]
                            rcases decT h.senderRatchetKey with _ | T
                            · simp only [runIdM_pure]
                            · dsimp only []
                              by_cases hev1 : (((sC.base.honest.find? fun wc =>
                                  wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                                    (fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true
                              · simp only [hev1, ↓reduceIte]; unfold semFwdEvictHook fwdEvictC
                                rw [runIdM_get_bind]
                                by_cases hfe : (isDel && !((if (inReceiveOnlyEpoch sC.base.mir Q ||
                                    (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))) = true
                                    then { sC.base with amb := sC.base.amb + 1 } else sC.base).mir.safeInj 3)) = true
                                · dsimp only [idHook, fig8IdSemHook]
                                  simp only [runIdM, hfe, ↓reduceIte, StateT.run_bind, pure_bind,
                                    stateT_lift_run_id, StateT.run_pure]
                                · simp only [hfe, Bool.false_eq_true, ↓reduceIte]
                                  rw [semFwdAnswerHook_idHook_eq]
                              · simp only [hev1, Bool.false_eq_true, ↓reduceIte]
                                refine (semFwdHook_idHook_eq P Dh encPt encT lam qep B _ Q w isDel none
                                  h.senderRatchetKey pq' _ _ ?_)
                                intro c hc hne; rw [hc] at hne ⊢
                                by_cases hs : c.2.2.2 = CryptoGames.effectiveHkdfSalt32 salt
                                · simp [hs] at hne
                                · simp only [hs, ↓reduceIte]; exact ⟨hep, by omega⟩
                    · by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects
                          (h.counter.toNat + 1) = true
                      · simp only [hrej, ↓reduceIte, runIdM_pure]
                      · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
                        have hgep : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch ≤ B := by
                          rw [List.getD_eq_getElem?_getD]
                          rcases h : (sC.base.chains Q)[ci]? with _ | g
                          · exact Nat.zero_le B
                          · exact hch g (List.mem_of_getElem? h)
                        refine semFwdHook_idHook_eq P Dh encPt encT lam qep B sC Q w isDel (some ci)
                          h.senderRatchetKey pq' _ _ ?_
                        intro c hc hne; rw [hc] at hne ⊢
                        by_cases hs : c.2.2.2 = CryptoGames.effectiveHkdfSalt32 salt
                        · simp [hs] at hne
                        · simp only [hs, ↓reduceIte]; exact ⟨hgep, by omega⟩
                · simp [haddr, hpan, runIdM_pure]

theorem epMgmt_epoch_trans {St Msg C : Type}
    (s s₁ : GameState St Msg C) (Δ qep : ℕ) (Q : Party) (bad : Bool)
    (h : s.epMgmt Δ qep Q bad = some s₁) :
    (∀ R : Party, s₁.epoch R ≤ s.epoch R + 1) ∧ s₁.trans = s.trans ∧ s₁.st = s.st := by
  unfold GameState.epMgmt at h
  split_ifs at h <;> injection h with h <;> subst h
  · exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR, GameState.leak], rfl, rfl⟩
  · exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR], rfl, rfl⟩
  · exact ⟨fun _ => Nat.le_add_right _ 1, rfl, rfl⟩

theorem lFig8_receive_bounds_skip {Pt : Type} [Zero Pt] {ℓ : ℕ}
    (C : Crypto) (codec : SignalMessageProtoCodec) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (st st' : Fig8St Pt) (c : Fig8C Pt) (t i : ℕ) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (h : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive st c = some (st', t, i, pm)) :
    t = c.1.1 ∧ i = c.2.1 ∧ t ≤ st.tcur + 1 ∧ st'.tcur ≤ st.tcur + 1 ∧
      ∀ t₀ v', st'.vR t₀ = some v' →
        v'.skippedKeys.length ≤ 25000 ∨
          ∃ v, st.vR t₀ = some v ∧ v'.skippedKeys.length ≤ v.skippedKeys.length + 25000 := by
  have hskLen : ∀ {CK MK : Type} (G : ℕ → PRGScheme CK (CK × MK)) (n : ℕ) w p acc,
      (CryptoGames.FSAEAD.skipKeys G n w p acc).2.length = acc.length + n := by
    intro CK MK G n; induction n with
    | zero => intros; rfl
    | succ n ih => intro w p acc; dsimp only [CryptoGames.FSAEAD.skipKeys]; rw [ih, List.length_cons]; omega
  dsimp only [lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.receive] at h
  split at h
  · cases h
  · rename_i h1
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1
    split at h
    · cases h
    · rename_i s₁ hs₁
      have hs₁_b : s₁.tcur ≤ st.tcur + 1 ∧
          ∀ t₀ v, s₁.vR t₀ = some v → v.skippedKeys = [] ∨ st.vR t₀ = some v := by
        split_ifs at hs₁
        · rcases hc12 : c.1.2 with _ | Tn <;> rw [hc12] at hs₁
          · cases hs₁
          · injection hs₁ with hs₁; subst hs₁
            refine ⟨h1.2, fun t₀ v hv => ?_⟩; dsimp only [] at hv
            by_cases ht : t₀ = c.1.1
            · subst ht; simp only [Function.update_self, Option.some.injEq] at hv; subst hv; exact Or.inl rfl
            · simp only [Function.update_of_ne ht] at hv; exact Or.inr hv
        · injection hs₁ with hs₁; subst hs₁; exact ⟨Nat.le_add_right _ 1, fun _ _ hv => Or.inr hv⟩
      split at h
      · cases h
      · rename_i v hv_s1
        rcases hfs : (lFS C codec ℓ encT idOf 25000).receive v c.1 c.2 with _ | ⟨v₁, i₁, pm₁⟩ <;>
          rw [hfs] at h
        · cases h
        · injection h with h; rcases Prod.mk.inj h with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, _⟩
          have hfs_b : i₁ = c.2.1 ∧ v₁.skippedKeys.length ≤ v.skippedKeys.length + 25000 := by
            dsimp only [lFS, CryptoGames.FSAEAD.fromAEADPRG] at hfs
            rcases hl : v.skippedKeys.lookup c.2.1 with _ | key <;> simp only [hl] at hfs
            · split_ifs at hfs
              obtain ⟨m', _, hm⟩ := Option.map_eq_some_iff.mp hfs
              rcases Prod.mk.inj hm with ⟨rfl, hm2⟩; rcases Prod.mk.inj hm2 with ⟨rfl, _⟩
              exact ⟨rfl, by dsimp only []; rw [hskLen]; omega⟩
            · obtain ⟨m', _, hm⟩ := Option.map_eq_some_iff.mp hfs
              rcases Prod.mk.inj hm with ⟨rfl, hm2⟩; rcases Prod.mk.inj hm2 with ⟨rfl, _⟩
              exact ⟨rfl, (List.length_filter_le _ _).trans (Nat.le_add_right _ _)⟩
          refine ⟨rfl, hfs_b.1, h1.2, hs₁_b.1, fun t₀ v' hv' => ?_⟩
          dsimp only [] at hv'
          by_cases ht₀ : t₀ = c.1.1
          · subst ht₀; simp only [Function.update_self, Option.some.injEq] at hv'; subst hv'
            rcases hs₁_b.2 c.1.1 v hv_s1 with hnil | hstv
            · rw [hnil] at hfs_b; exact Or.inl (by simpa using hfs_b.2)
            · exact Or.inr ⟨v, hstv, hfs_b.2⟩
          · simp only [Function.update_of_ne ht₀] at hv'
            rcases hs₁_b.2 t₀ v' hv' with hnil | hstv
            · rw [hnil]; exact Or.inl (Nat.zero_le _)
            · exact Or.inr ⟨v', hstv, Nat.le_add_right _ _⟩

theorem lFig8_send_bounds_skip {Pt : Type} [Zero Pt] {ℓ : ℕ}
    (C : Crypto) (codec : SignalMessageProtoCodec) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (st : Fig8St Pt) (m : LibsignalMsgPublicPart × Plain ℓ) (coins : BitVec 256) :
    let out := (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).send st m coins
    out.1.tcur ≤ st.tcur + 1 ∧ out.2.1.1 ≤ st.tcur + 1 ∧ out.1.vR = st.vR := by
  dsimp only [lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.send]
  by_cases hs : st.id.sendsIn (st.tcur + 1) = true
  · simp [hs, lFS, CryptoGames.FSAEAD.fromAEADPRG]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases st.vS <;> exact ⟨Nat.le_add_right _ 1, Nat.le_add_right _ 1, rfl⟩

private structure SimEpochClampInv {PQ Pt : Type} {ℓ : ℕ} (B m : ℕ) (s : SimState PQ Pt ℓ) : Prop where
  hep : ∀ Q : Party, s.mir.epoch Q + m + 1 ≤ B
  htrans : ∀ r ∈ s.mir.trans, r.pos.epoch + m + 1 ≤ B
  hch : ∀ Q : Party, ∀ g ∈ s.chains Q, g.epoch + m + 1 ≤ B

private theorem SimEpochClampInv.mono {PQ Pt : Type} {ℓ : ℕ} {B m₁ m₂ : ℕ} {s : SimState PQ Pt ℓ}
    (hle : m₁ ≤ m₂) (h : SimEpochClampInv B m₂ s) : SimEpochClampInv B m₁ s where
  hep Q := by have := h.hep Q; omega
  htrans r hr := by have := h.htrans r hr; omega
  hch Q g hg := by have := h.hch Q g hg; omega

private structure Fig8RunClampInv {Pt : Type} {ℓ : ℕ} (B : ℕ) (B_skip? : Option ℕ) (m : ℕ)
    (gs : Fig8G Pt ℓ) : Prop where
  htcur : ∀ Q : Party, (gs.st Q).tcur + m + 1 ≤ B
  hskip : ∀ B_skip, B_skip? = some B_skip →
    m * 25000 ≤ B_skip ∧
    ∀ Q : Party, ∀ t v, (gs.st Q).vR t = some v → v.skippedKeys.length + m * 25000 ≤ B_skip

private theorem Fig8RunClampInv.mono {Pt : Type} {ℓ : ℕ} {B : ℕ} {B_skip? : Option ℕ}
    {m₁ m₂ : ℕ} {gs : Fig8G Pt ℓ} (hle : m₁ ≤ m₂) (h : Fig8RunClampInv B B_skip? m₂ gs) :
    Fig8RunClampInv B B_skip? m₁ gs where
  htcur Q := by have := h.htcur Q; omega
  hskip B_skip hBs := by
    obtain ⟨hm, hvR⟩ := h.hskip B_skip hBs
    have hmul : m₁ * 25000 ≤ m₂ * 25000 := Nat.mul_le_mul_right 25000 hle
    exact ⟨hmul.trans hm, fun Q t v hv => (Nat.add_le_add_left hmul _).trans (hvR Q t v hv)⟩

private def fig8GameImpl {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) :
    QueryImpl (FSpec Pt ℓ) (StateT (Fig8G Pt ℓ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8G Pt ℓ) ProbComp) +
    CryptoGames.SM.oracleImpl fig 3 (qep + 1) cfg

private theorem simulateQ_fig8GameImpl_liftProb {Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (p : ProbComp α) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg) (liftM p : Fig8Comp Pt ℓ α)).run gs =
      (p >>= fun a => pure (a, gs)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (fig8GameImpl fig qep cfg)
      (query (spec := FSpec Pt ℓ) (.inl t) >>= fun u => liftM (mx u))).run gs = _
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    have hinl : (simulateQ (fig8GameImpl fig qep cfg) (query (spec := FSpec Pt ℓ) (.inl t))).run gs =
        (query t >>= fun u => pure (u, gs)) := by
      simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl
    rw [hinl]; simp only [bind_assoc, pure_bind]; exact bind_congr ih

private theorem onAcceptPure_epochClampInv {PQ Pt : Type} {ℓ : ℕ}
    (qep B m : ℕ) (Q : Party) (w : Bytes) (isDel : Bool) (t i : ℕ) (msg : Plain ℓ)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (st : SimState PQ Pt ℓ) (hInv : SimEpochClampInv B m st) (ht : t + m + 1 ≤ B) :
    SimEpochClampInv B m (onAcceptPure qep Q w isDel t i msg ci? T pq' st).2 := by
  have hgep : ∀ (g : GhostChain), (g.accept i).epoch = g.epoch :=
    fun g => by unfold GhostChain.accept; split_ifs <;> rfl
  have hmod : ∀ (cs : List GhostChain) (ci : ℕ) {g' : GhostChain},
      g' ∈ cs.modify ci (·.accept i) → ∃ g ∈ cs, g'.epoch = g.epoch := by
    intro cs; induction cs with
    | nil => intro _ _ h; simp at h
    | cons g gs ih =>
      intro ci g' h; cases ci with
      | zero =>
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨g, List.mem_cons_self, hgep g⟩
        · exact ⟨g', List.mem_cons_of_mem g h, rfl⟩
      | succ ci =>
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨g', List.mem_cons_self, rfl⟩
        · obtain ⟨g₀, hg₀, heq⟩ := ih ci h; exact ⟨g₀, List.mem_cons_of_mem g hg₀, heq⟩
  have hacc : ∀ (pos : Pos), pos.epoch + m + 1 ≤ B →
      SimEpochClampInv B m { st with
        chains := Function.update st.chains Q (match ci? with
          | some ci => (st.chains Q).modify ci (·.accept i)
          | none => pushChain (st.chains Q) (GhostChain.accept ⟨some T, t, 0, []⟩ i)),
        pq := Function.update st.pq Q pq', unackA := st.unackA && Q != Party.A,
        mir := st.mir.accept Q () pos } := fun pos hpos => {
    hep R := by
      dsimp only [GameState.accept, GameState.delete]
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; have := hInv.hep R; omega
      · simp only [Function.update_of_ne hR]; exact hInv.hep R
    htrans r hr := hInv.htrans r (List.mem_of_mem_filter hr)
    hch R g' hg' := by
      dsimp only [] at hg'
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self] at hg'
        rcases ci? with _ | ci
        · rcases List.mem_append.mp (List.mem_of_mem_drop hg') with hmem | hmem
          · exact hInv.hch R g' hmem
          · rw [List.mem_singleton] at hmem; subst hmem; rw [hgep]; exact ht
        · obtain ⟨g, hg, heq⟩ := hmod (st.chains R) ci hg'; rw [heq]; exact hInv.hch R g hg
      · simp only [Function.update_of_ne hR] at hg'; exact hInv.hch R g' hg' }
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact hInv
    · exact hacc ⟨Q.other, t, i⟩ ht
    · exact ⟨hInv.hep, hInv.htrans, hInv.hch⟩
  · simp only [↓reduceIte]
    rcases hin : st.mir.inTransit Q.other w with _ | r
    · exact hInv
    · exact hacc r.pos (hInv.htrans r (List.mem_of_find?_eq_some hin))

section RunClampSection

set_option linter.unusedSectionVars false

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt)

private abbrev lFigP := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam

private theorem fig8RunClampInv_sendImpl {B m qep : ℕ} {B_skip? : Option ℕ}
    {cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : Fig8G Pt ℓ} {Q : Party} {m₀ : LibsignalMsgPublicPart × Plain ℓ}
    {chal : Option (LibsignalMsgPublicPart × Plain ℓ)} {rc : Option (BitVec 256)}
    {res : Option (Fig8C Pt)} (hfg : Fig8RunClampInv B B_skip? (m + 1) gs)
    (hmem : (res, gs') ∈ support (match chal with
      | none => (CryptoGames.SM.transmitImpl (lFigP P Dh encPt encT idOf lam) 3 (qep + 1) (Q, m₀, rc)).run gs
      | some m₁ => (CryptoGames.SM.challImpl (lFigP P Dh encPt encT idOf lam) 3 (qep + 1) cfg (Q, m₀, m₁, rc)).run gs)) :
    Fig8RunClampInv B B_skip? m gs' := by
  have hfg0 := hfg.mono (Nat.le_succ m)
  have hRec : ∀ {s₁ : Fig8G Pt ℓ} {msg : LibsignalMsgPublicPart × Plain ℓ} {coins : BitVec 256}
      {bad isCh : Bool}, gs.epMgmt 3 (qep + 1) Q bad = some s₁ →
      let out := (lFigP P Dh encPt encT idOf lam).send (s₁.st Q) msg coins
      Fig8RunClampInv B B_skip? m (s₁.record 3 Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, msg, out.2⟩ isCh) := by
    intro s₁ msg coins bad isCh hep
    obtain ⟨_, _, hst⟩ := epMgmt_epoch_trans gs s₁ 3 (qep + 1) Q bad hep
    obtain ⟨htcur', _, hvR'⟩ := lFig8_send_bounds_skip P.C P.codec Dh encPt encT idOf lam (s₁.st Q) msg coins
    refine ⟨fun R => by
      dsimp only [GameState.record, lFigP]; by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; rw [hst] at htcur' ⊢; have := hfg.htcur R; omega
      · simp only [Function.update_of_ne hR, hst]; exact hfg0.htcur R,
      fun B_skip hEq => by
      obtain ⟨hm0, hvR0⟩ := hfg0.hskip B_skip hEq
      refine ⟨hm0, fun R t v hv => ?_⟩; dsimp only [GameState.record, lFigP] at hv
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self] at hv; rw [hvR', hst] at hv; exact hvR0 R t v hv
      · simp only [Function.update_of_ne hR, hst] at hv; exact hvR0 R t v hv⟩
  rcases chal with _ | m₁ <;>
    (dsimp only [CryptoGames.SM.transmitImpl, CryptoGames.SM.challImpl] at hmem
     by_cases hw : gs.win = true <;>
       simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
     · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
     · simp only [monadLift_prob_run, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
       obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
       rcases hep : gs.epMgmt 3 (qep + 1) Q bad with _ | s₁ <;> simp only [hep] at hmem
       · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
       · first
         | (rcases mem_st_set_pure hmem with ⟨_, rfl⟩; exact hRec hep)
         | (by_cases hch : (!(s₁.safeCh 3 Q) || !(cfg.challAllowedIn (s₁.epoch Q))) = true <;>
              simp only [hch, ↓reduceIte, Bool.false_eq_true] at hmem
            · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
            · rcases mem_st_set_pure hmem with ⟨_, rfl⟩; exact hRec hep))

private theorem fig8RunClampInv_recvImpl {B m qep : ℕ} {B_skip? : Option ℕ}
    {cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : Fig8G Pt ℓ} {Q : Party} {c : Fig8C Pt} (isDel : Bool)
    {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hfg : Fig8RunClampInv B B_skip? (m + 1) gs)
    (hmem : (res, gs') ∈ support (if isDel then
        (CryptoGames.SM.deliverImpl (lFigP P Dh encPt encT idOf lam) cfg (Q, c)).run gs
      else (CryptoGames.SM.injectImpl (lFigP P Dh encPt encT idOf lam) 3 (qep + 1) cfg (Q, c)).run gs)) :
    Fig8RunClampInv B B_skip? m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B := by
  have hfg0 := hfg.mono (Nat.le_succ m)
  have hAcc : ∀ {st' : Fig8St Pt} {t i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ} (pos : Pos),
      (lFigP P Dh encPt encT idOf lam).receive (gs.st Q) c = some (st', t, i, pm) →
      ∀ {pm' : Option (LibsignalMsgPublicPart × Plain ℓ)},
        res = some (.accepted t i pm') → gs'.st = (gs.accept Q st' pos).st →
      Fig8RunClampInv B B_skip? m gs' ∧ ∀ t' i' pm'', res = some (.accepted t' i' pm'') → t' + m + 1 ≤ B := by
    intro st' t i pm pos hrcv pm' hr hg; subst hr
    obtain ⟨_, _, ht_le, hst'_tcur, hst'_vR⟩ :=
      lFig8_receive_bounds_skip P.C P.codec Dh encPt encT idOf lam (gs.st Q) st' c t i pm hrcv
    have htQ := hfg.htcur Q
    refine ⟨⟨fun R => by
      rw [hg]; dsimp only [GameState.accept, GameState.delete]
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hR]; exact hfg0.htcur R,
      fun B_skip hEq => by
      obtain ⟨hm1, hvR1⟩ := hfg.hskip B_skip hEq
      have hm1' : m * 25000 + 25000 ≤ B_skip := by rw [← Nat.succ_mul]; exact hm1
      refine ⟨(Nat.le_add_right _ 25000).trans hm1', fun R t₀ v' hv' => ?_⟩
      rw [hg] at hv'; dsimp only [GameState.accept, GameState.delete] at hv'
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self] at hv'
        rcases hst'_vR t₀ v' hv' with hle25 | ⟨v, hv, hle⟩
        · exact (Nat.add_le_add_right hle25 _).trans ((Nat.add_comm _ _).trans_le hm1')
        · have hvB := hvR1 R t₀ v hv
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at hvB
          exact (Nat.add_le_add_right hle _).trans hvB
      · simp only [Function.update_of_ne hR] at hv'; exact (hfg0.hskip B_skip hEq).2 R t₀ v' hv'⟩,
      fun _ _ _ hc => by injection hc with hc; injection hc with rfl _ _; omega⟩
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmem; unfold CryptoGames.SM.injectImpl at hmem
    by_cases hw : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3)) = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
    · rcases hrcv : (lFigP P Dh encPt encT idOf lam).receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩ <;>
        (rw [hrcv] at hmem; dsimp only at hmem)
      · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
      · split_ifs at hmem
        · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
        · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact hAcc ⟨Q.other, t', i'⟩ hrcv rfl rfl
        · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
          exact ⟨⟨hfg0.htcur, hfg0.hskip⟩, fun _ _ _ hc => nomatch hc⟩
        · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
  · simp only [↓reduceIte] at hmem; unfold CryptoGames.SM.deliverImpl at hmem
    by_cases hw : gs.win = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
    · rcases htr : gs.inTransit Q.other c with _ | r <;> simp only [htr] at hmem
      · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
      · rcases hrcv : (lFigP P Dh encPt encT idOf lam).receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩ <;>
          (rw [hrcv] at hmem; dsimp only at hmem)
        · split_ifs at hmem
          · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩
            exact ⟨⟨hfg0.htcur, hfg0.hskip⟩, fun _ _ _ hc => nomatch hc⟩
          · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hc => nomatch hc⟩
        · split_ifs at hmem <;> (rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact hAcc r.pos hrcv rfl rfl)

private theorem evalCKClamp_epoch_le' (B : ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (Q : Party) (w : Bytes) (c c' : Fig8C Pt) (t i : ℕ) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (h : evalCKClamp P Dh encPt encT lam B sC Q w c c' = some (some (t, i, pm))) :
    t ≤ c'.1.1 := by
  unfold evalCKClamp predictReceive at h; dsimp only [Option.orElse] at h
  rcases hk : Kept.eval (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
      (fs := fsClampSim B (lFS P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000))
      c' (sC.kept Q) with _ | r <;> rw [hk] at h
  · rcases hs : sentEval (fs := fsClampSim B (lFS P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000)) sC.sent c c' with _ | r' <;>
      rw [hs] at h
    · rcases hks : CryptoGames.Ratchet.LibsignalSimC.snapshotMessageKeySeed P sC.snaps Q c.1.1 w with _ | seed <;>
        rw [hks] at h
      · cases h
      · injection h with h; dsimp only [simKDecryptFig8] at h
        split at h <;> simp at h; omega
    · have h1 := hs.trans h; unfold sentEval at h1
      simp only [Option.map_eq_some_iff] at h1
      obtain ⟨_, _, _, _, hx⟩ := h1; exact (Prod.mk.inj hx).1 ▸ Nat.le_refl _
  · have h1 := hk.trans h; unfold Kept.eval at h1
    rcases hfull : (sC.kept Q).full with _ | st <;> simp only [hfull] at h1
    · simp only [Option.map_eq_some_iff] at h1
      obtain ⟨_, _, _, _, hx⟩ := h1; exact (Prod.mk.inj hx).1 ▸ Nat.le_refl _
    · dsimp only [fig8Clamp] at h1
      rcases hfig : (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam).receive st c' with
        _ | ⟨st', t_out, i_out, pm'⟩ <;> simp only [hfig, Option.map] at h1
      · cases h1
      · obtain ⟨rfl, _⟩ := lFig8_receive_bounds_skip P.C P.codec Dh encPt encT _ lam
          st st' c' t_out i_out pm' hfig
        injection h1 with h1; injection h1 with h1; injection h1 with ht _; omega

private theorem semFwdAnswerHook_fig8Game_inv (B : ℕ) (B_skip? : Option ℕ) (m qep : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs₀ : Fig8G Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : Fig8C Pt)
    (hEp : SimEpochClampInv B m sC₀.base) (hFg : Fig8RunClampInv B B_skip? (m + 1) gs₀) :
    ∀ x ∈ support ((simulateQ (fig8GameImpl (lFigP P Dh encPt encT idOf lam) qep cfg)
        (semFwdAnswerHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep sC₀ ()
          Q w isDel ci? Tpk pq' c')).run gs₀),
      SimEpochClampInv B m x.1.2.1.base ∧ Fig8RunClampInv B B_skip? m x.2 := by
  rintro ⟨⟨_, sC₁, _⟩, gs₁⟩ hx; unfold semFwdAnswerHook at hx
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨res, _⟩, gs₂⟩, hq, ⟨_, rfl, _⟩, rfl⟩ := hx
  have hq' : Fig8RunClampInv B B_skip? m gs₁ ∧ ∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B := by
    split_ifs at hq <;>
      (dsimp only [fig8IdSemHook] at hq
       simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
         CryptoGames.SM.deliverQuery, CryptoGames.SM.injectQuery, query, simulateQ_query,
         OracleQuery.input_query, OracleQuery.cont_query, id_map, mem_support_bind_iff,
         support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
       obtain ⟨⟨res', gs'⟩, hr, ⟨rfl, _⟩, rfl⟩ := hq)
    · exact fig8RunClampInv_recvImpl P Dh encPt encT idOf lam (qep := qep) (cfg := cfg) true hFg hr
    · exact fig8RunClampInv_recvImpl P Dh encPt encT idOf lam (qep := qep) (cfg := cfg) false hFg hr
  refine ⟨?_, hq'.1⟩
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · exact hEp
  · exact hEp
  · exact onAcceptPure_epochClampInv qep B m Q w isDel t i ((pm.map (·.2)).getD default)
      ci? Tpk pq' sC₀.base hEp (hq'.2 t i pm rfl)

private theorem semFwdHook_fig8Game_inv (B : ℕ) (B_skip? : Option ℕ) (m qep : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs₀ : Fig8G Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt)
    (hc' : ∀ c, honestC = some c → c ≠ c' → c'.1.1 + m + 1 ≤ B)
    (hEp : SimEpochClampInv B m sC₀.base) (hFg : Fig8RunClampInv B B_skip? (m + 1) gs₀) :
    ∀ x ∈ support ((simulateQ (fig8GameImpl (lFigP P Dh encPt encT idOf lam) qep cfg)
        (semFwdHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep B sC₀ ()
          Q w isDel ci? Tpk pq' honestC c')).run gs₀),
      SimEpochClampInv B m x.1.2.1.base ∧ Fig8RunClampInv B B_skip? m x.2 := by
  rintro ⟨⟨_, sC₁, _⟩, gs₁⟩ hx; unfold semFwdHook at hx
  rcases hhc : honestC with _ | c <;> simp only [hhc] at hx
  · exact semFwdAnswerHook_fig8Game_inv P Dh encPt encT idOf lam B B_skip? m qep cfg
      sC₀ gs₀ Q w isDel ci? Tpk pq' c' hEp hFg _ hx
  · by_cases hcnd : (!(decide (c = c')) && (isDel && !(sC₀.base.mir.safeInj 3))) = true <;>
      simp only [hcnd, ↓reduceIte, Bool.false_eq_true] at hx
    · have hc'ep := hc' c hhc (of_decide_eq_false (by revert hcnd; cases decide (c = c') <;> simp))
      rcases hev : evalCKClamp P Dh encPt encT lam B sC₀ Q w c c' with _ | r <;> simp only [hev] at hx
      · dsimp only [fig8IdSemHook] at hx; rw [pure_bind] at hx
        rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp, hFg.mono (Nat.le_succ m)⟩
      · unfold semResyncHook at hx
        rcases r with _ | ⟨t, i, pub, m'⟩
        · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp, hFg.mono (Nat.le_succ m)⟩
        · dsimp only [fig8IdSemHook] at hx
          simp only [simulateQ_bind, StateT.run_bind, CryptoGames.SM.deliverQuery, query,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            pure_bind, bind_assoc, mem_support_bind_iff] at hx
          obtain ⟨⟨res, gs₂⟩, hdl, hx⟩ := hx
          have hFg' := (fig8RunClampInv_recvImpl P Dh encPt encT idOf lam (qep := qep) (cfg := cfg) true hFg hdl).1
          rcases res with _ | (_ | ⟨t', i', pm'⟩) <;> (rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩)
          · exact ⟨hEp, hFg'⟩
          · exact ⟨hEp, hFg'⟩
          · have htle := evalCKClamp_epoch_le' P Dh encPt encT lam B sC₀ Q w c c' t i (pub, m') hev
            exact ⟨onAcceptPure_epochClampInv qep B m Q w true t i m' ci? Tpk pq' sC₀.base hEp (by omega), hFg'⟩
    · exact semFwdAnswerHook_fig8Game_inv P Dh encPt encT idOf lam B B_skip? m qep cfg
        sC₀ gs₀ Q w isDel ci? Tpk pq' c' hEp hFg _ hx

private theorem semRecvHook_fig8Game_inv (B : ℕ) (B_skip? : Option ℕ) (m qep : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs₀ : Fig8G Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (hEp : SimEpochClampInv B (m + 1) sC₀.base) (hFg : Fig8RunClampInv B B_skip? (m + 1) gs₀) :
    ∀ x ∈ support ((simulateQ (fig8GameImpl (lFigP P Dh encPt encT idOf lam) qep cfg)
        (semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B
          sC₀ () Q w isDel)).run gs₀),
      SimEpochClampInv B m x.1.2.1.base ∧ Fig8RunClampInv B B_skip? m x.2 := by
  have hEp0 := hEp.mono (Nat.le_succ m); have hFg0 := hFg.mono (Nat.le_succ m)
  rintro ⟨⟨_, sC₁, _⟩, gs₁⟩ hx; unfold semRecvHook at hx
  by_cases href :
      (sC₀.base.stopped || sC₀.base.mir.win || (isDel && (sC₀.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC₀.base.mir.inTransit Q.other w).isSome ||
          !(sC₀.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w)))) = true <;>
    simp only [href, ↓reduceIte, Bool.false_eq_true] at hx
  · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
  · rcases hparse : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩ <;> simp only [hparse] at hx
    · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
    · have hmkC : ∀ (honestC : Option (Fig8C Pt)) (ep : ℕ) (T1 : Option Pt), ep + m + 1 ≤ B →
          ∀ c, honestC = some c →
            c ≠ (match honestC with
              | some c => if c.2.2.2 = lct.2.2 then c else ((ep, T1), lct)
              | none => ((ep, T1), lct)) →
            (match honestC with
              | some c => if c.2.2.2 = lct.2.2 then c else ((ep, T1), lct)
              | none => ((ep, T1), lct)).1.1 + m + 1 ≤ B := by
        intro _ ep T1 hep c hhc hne; subst hhc
        by_cases hs : c.2.2.2 = lct.2.2
        · simp [hs] at hne
        · simp [hs, hep]
      rcases hidx : (sC₀.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hidx] at hx
      · let sCAmb : LibsignalToModularSchemeSimState PQ Pt ℓ :=
          { sC₀ with base :=
              if inReceiveOnlyEpoch sC₀.base.mir Q ||
                  (Q == Party.A && (sC₀.base.chains Q).any (·.key.isNone))
              then { sC₀.base with amb := sC₀.base.amb + 1 } else sC₀.base }
        have hEpAmb : SimEpochClampInv B m sCAmb.base := by
          dsimp only [sCAmb]; split_ifs
          · exact ⟨hEp0.hep, hEp0.htrans, hEp0.hch⟩
          · exact hEp0
        by_cases hc1 :
            ((((sC₀.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.1.1 ≠ sC₀.base.mir.epoch Q + 1)) == some true &&
             (((sC₀.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.2.2.2 = lct.2.2)) == some true) = true <;>
          simp only [hc1, ↓reduceIte, Bool.false_eq_true] at hx
        · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
        · by_cases hz : (T? == some 0) = true <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at hx
          · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
          · by_cases hc2 : (inReceiveOnlyEpoch sC₀.base.mir Q ||
                decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true <;>
              simp only [hc2, ↓reduceIte, Bool.false_eq_true] at hx
            · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEpAmb, hFg0⟩
            · rcases hT : T? with _ | T <;> simp only [hT] at hx
              · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEpAmb, hFg0⟩
              · by_cases hev_b :
                    ((((sC₀.base.honest.find? fun wc =>
                        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                      fun c => decide (c.1.1 ≠ sC₀.base.mir.epoch Q + 1)) == some true) = true <;>
                  simp only [hev_b, ↓reduceIte, Bool.false_eq_true] at hx
                · change _ ∈ support ((simulateQ (fig8GameImpl (lFigP P Dh encPt encT idOf lam) qep cfg)
                    (semFwdEvictHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep
                      sCAmb () Q w isDel pk pq' _)).run gs₀) at hx
                  unfold semFwdEvictHook at hx
                  by_cases hfe : (isDel && !(sCAmb.base.mir.safeInj 3)) = true <;>
                    simp only [hfe, ↓reduceIte, Bool.false_eq_true] at hx
                  · dsimp only [fig8IdSemHook] at hx; rw [pure_bind] at hx
                    rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEpAmb, hFg0⟩
                  · exact semFwdAnswerHook_fig8Game_inv P Dh encPt encT idOf lam B B_skip? m qep cfg
                      sCAmb gs₀ Q w isDel none pk pq' _ hEpAmb hFg _ hx
                · exact semFwdHook_fig8Game_inv P Dh encPt encT idOf lam B B_skip? m qep cfg
                    sCAmb gs₀ Q w isDel none pk pq' _ _
                    (hmkC _ (sC₀.base.mir.epoch Q + 1) (some T) (by have := hEp.hep Q; omega))
                    hEpAmb hFg _ hx
      · by_cases hrej : ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true <;>
          simp only [hrej, ↓reduceIte, Bool.false_eq_true] at hx
        · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
        · have hgep : ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch + m + 1 ≤ B := by
            rw [List.getD_eq_getElem?_getD]
            rcases h : (sC₀.base.chains Q)[ci]? with _ | g
            · dsimp only [Option.getD]; have := hEp.hep Q; omega
            · dsimp only [Option.getD]; have := hEp.hch Q g (List.mem_of_getElem? h); omega
          exact semFwdHook_fig8Game_inv P Dh encPt encT idOf lam B B_skip? m qep cfg
            sC₀ gs₀ Q w isDel (some ci) pk pq' _ _
            (hmkC _ ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch T? hgep) hEp0 hFg _ hx

private theorem simFig8OracleTG_step_inv (B : ℕ) (B_skip? : Option ℕ) (m qep : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs₀ : Fig8G Pt ℓ)
    (hEp : SimEpochClampInv B (m + 1) sC₀.base) (hFg : Fig8RunClampInv B B_skip? (m + 1) gs₀) :
    ∀ x ∈ support ((simulateQ (fig8GameImpl (lFigP P Dh encPt encT idOf lam) qep cfg)
        ((simFig8OracleTG P Dh encPt encT decT lam qep B B_skip? (.inr t)).run sC₀)).run gs₀),
      SimEpochClampInv B m x.1.2.base ∧ Fig8RunClampInv B B_skip? m x.2 := by
  have hEp0 := hEp.mono (Nat.le_succ m); have hFg0 := hFg.mono (Nat.le_succ m)
  let fg := fig8GameImpl (lFigP P Dh encPt encT idOf lam) qep cfg
  have hSend : ∀ Q m₀ (chal : Option (Plain ℓ)) r,
      ∀ x ∈ support ((simulateQ fg (Prod.map id Prod.fst <$>
        semSendHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep sC₀ () Q m₀ chal r)).run gs₀),
      SimEpochClampInv B m x.1.2.base ∧ Fig8RunClampInv B B_skip? m x.2 := by
    intro Q m₀ chal r ⟨⟨_, sC₁⟩, gs₁⟩ hx
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨⟨⟨_, sC', _⟩, gs'⟩, hmem, hEq⟩ := hx
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨_, rfl⟩, rfl⟩
    unfold semSendHook at hmem
    by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || !(noBobSendInEpoch0 sC₀.base.mir Q)) = true <;>
      simp only [href, ↓reduceIte, Bool.false_eq_true] at hmem
    · rcases mem_sim_pure_fst hmem with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
    · rcases hep : sC₀.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;> simp only [hep] at hmem
      · rcases mem_sim_pure_fst hmem with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
      · by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true <;>
          simp only [hch, ↓reduceIte, Bool.false_eq_true] at hmem
        · rcases mem_sim_pure_fst hmem with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
        · simp only [show (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none).onSendCoins =
              fun _ _ _ => pure ((), ()) from rfl,
            pure_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨⟨rq, rc⟩, gs_c⟩, hcoins, hmem⟩ := hmem
          have hgs_c : gs_c = gs₀ := by
            rcases r with _ | _ <;> dsimp only [semDrawSendCoins, fig8IdSemHook] at hcoins <;>
              simp only [fg, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                simulateQ_fig8GameImpl_liftProb, pure_bind, bind_assoc, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcoins <;>
              (obtain ⟨_, -, _, rfl⟩ := hcoins; rfl)
          rw [hgs_c] at hmem
          rcases hpub : mkPub P sC₀.base Q rq (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then
              BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with _ | ⟨pq', pub⟩ <;>
            simp only [hpub] at hmem
          · rcases mem_sim_pure_fst hmem with ⟨rfl, rfl⟩; exact ⟨hEp0, hFg0⟩
          · have hFg2_and : ∀ {res : Option (Fig8C Pt)} {gs₂ : Fig8G Pt ℓ},
                ((res, ()), gs₂) ∈ support ((simulateQ fg (match chal with
                  | none => (fig8IdSemHook (PQC := PQC) none).onTr Q (pub, m₀) rc ()
                  | some m₁ => (fig8IdSemHook (PQC := PQC) none).onCh Q (pub, m₀) (pub, m₁) rc ())).run gs₀) →
                Fig8RunClampInv B B_skip? m gs₂ := by
              intro res gs₂ hq
              rcases chal with _ | m₁ <;>
                (dsimp only [fg, fig8IdSemHook] at hq
                 simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                   CryptoGames.SM.transmitQuery, CryptoGames.SM.challQuery, query, simulateQ_query,
                   OracleQuery.input_query, OracleQuery.cont_query, id_map, mem_support_bind_iff,
                   support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
                 obtain ⟨⟨res', gs'⟩, htr, ⟨rfl, _⟩, rfl⟩ := hq)
              · exact fig8RunClampInv_sendImpl P Dh encPt encT idOf lam (chal := none) (cfg := cfg) hFg htr
              · exact fig8RunClampInv_sendImpl P Dh encPt encT idOf lam (chal := some (pub, m₁)) (cfg := cfg) hFg htr
            simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨⟨res, _⟩, gs₂⟩, hq, hmem⟩ := hmem
            have hFg2 := hFg2_and hq
            rcases res with _ | c <;> (rcases mem_sim_pure_fst hmem with ⟨rfl, rfl⟩)
            · exact ⟨hEp0, hFg2⟩
            · obtain ⟨hep_le, htr_eq, _⟩ := epMgmt_epoch_trans sC₀.base.mir s₁ 3 qep Q r.isSome hep
              exact ⟨⟨fun R => by dsimp [scPostSendPure, GameState.record]; have := hep_le R; have := hEp.hep R; omega,
                fun rec₀ hr => by
                  dsimp [scPostSendPure, GameState.record] at hr
                  rcases List.mem_cons.mp hr with rfl | hr
                  · dsimp only []; have := hep_le Q; have := hEp.hep Q; omega
                  · rw [htr_eq] at hr; exact hEp0.htrans rec₀ hr,
                hEp0.hch⟩, hFg2⟩
  rintro ⟨⟨ans, sC₁⟩, gs₁⟩ hx
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hSend Q m₀ none r _ hx
  · exact hSend Q m₀ (some m₁) r _ hx
  · change _ ∈ support ((simulateQ fg (Prod.map id Prod.fst <$>
      semHandleHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B
        (.inl (.inl (.inr (Q, w)))) sC₀ ())).run gs₀) at hx
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨⟨⟨_, sC', _⟩, gs'⟩, hmem, hEq⟩ := hx
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨_, rfl⟩, rfl⟩
    rw [show semHandleHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B
        (.inl (.inl (.inr (Q, w)))) sC₀ () =
      semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC₀ () Q w true by
        unfold semHandleHook; dsimp only [fig8IdSemHook]; simp only [pure_bind]; exact bind_pure _] at hmem
    exact semRecvHook_fig8Game_inv P Dh encPt encT decT idOf lam B B_skip? m qep cfg sC₀ gs₀ Q w true hEp hFg _ hmem
  · change _ ∈ support ((simulateQ fg (Prod.map id Prod.fst <$>
      semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC₀ () Q w false)).run gs₀) at hx
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨⟨⟨_, sC', _⟩, gs'⟩, hmem, hEq⟩ := hx
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨_, rfl⟩, rfl⟩
    exact semRecvHook_fig8Game_inv P Dh encPt encT decT idOf lam B B_skip? m qep cfg sC₀ gs₀ Q w false hEp hFg _ hmem
  · change _ ∈ support ((simulateQ fg (semCorrHookTG P Dh encT B_skip? sC₀ Q)).run gs₀) at hx
    unfold semCorrHookTG at hx
    by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || !(sC₀.base.mir.corrAllowed Q) ||
        inReceiveOnlyEpoch sC₀.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC₀.base.mir Q)) = true <;>
      simp only [href, ↓reduceIte, Bool.false_eq_true] at hx
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact ⟨hEp0, hFg0⟩
    · simp only [simulateQ_bind, StateT.run_bind, CryptoGames.SM.corrQuery, query, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, mem_support_bind_iff] at hx
      obtain ⟨⟨res, gs₂⟩, hcr, hx⟩ := hx
      have hFg' : Fig8RunClampInv B B_skip? m gs₂ := by
        dsimp only [fg, fig8GameImpl, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inr,
          CryptoGames.SM.oracleImpl] at hcr
        unfold CryptoGames.SM.corrImpl at hcr
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr
        split_ifs at hcr
        · rcases mem_st_pure hcr with ⟨_, rfl⟩; exact hFg0
        · rcases mem_st_set_pure hcr with ⟨_, rfl⟩; exact ⟨hFg0.htcur, hFg0.hskip⟩
      rcases res with _ | fig8st <;>
        (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, rfl⟩, rfl⟩)
      · exact ⟨hEp0, hFg'⟩
      · refine ⟨⟨hEp0.hep, hEp0.htrans, fun R g' hg' => ?_⟩, hFg'⟩
        dsimp only [] at hg'; split_ifs at hg'
        · rcases hγ : fig8st.γ with _ | _ <;> simp only [hγ] at hg'
          · exact hEp0.hch R g' hg'
          · by_cases hR : R = Party.A
            · subst hR; simp only [Function.update_self, List.mem_map] at hg'
              obtain ⟨g, hg, hge⟩ := hg'
              have : g'.epoch = g.epoch := by split_ifs at hge <;> (subst hge; rfl)
              rw [this]; exact hEp0.hch Party.A g hg
            · simp only [Function.update_of_ne hR] at hg'; exact hEp0.hch R g' hg'
        · exact hEp0.hch R g' hg'

private theorem simFig8OracleTG_step_eq_simImpl [Inhabited PQ]
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (B : ℕ) (B_skip? : Option ℕ) (m qep : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (h232 : 2 ^ 32 ≤ B)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ)
    (hEp : SimEpochClampInv B (m + 1) sC.base) (hFg : Fig8RunClampInv B B_skip? (m + 1) gs) :
    let fig := lFigP P Dh encPt encT idOf lam
    let fs := lFS P.C P.codec ℓ encT idOf 25000
    (simulateQ (fig8GameImpl fig qep cfg)
      ((simFig8OracleTG P Dh encPt encT decT lam qep B B_skip? (.inr t)).run sC)).run gs =
    (simulateQ (fig8GameImpl fig qep cfg)
      ((simImplC (P := P) (encT := encT) (decT := decT) (qep := qep)
        (fig := fig) (fs := fs) (H := idHook) Dh (.inr t)).run sC)).run gs := by
  have hid' : (fun R : Party => if R == Party.A then P.idA else P.idB) = idOf := funext hid
  subst hid'
  have hep : ∀ Q, sC.base.mir.epoch Q + 1 ≤ B := fun Q => by have := hEp.hep Q; omega
  have hch : ∀ Q g, g ∈ sC.base.chains Q → g.epoch ≤ B := fun Q g hg => by have := hEp.hch Q g hg; omega
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · congr 2; dsimp only [simFig8OracleTG, simImplC, Sum.elim_inl, Sum.elim_inr]
    change Prod.map id Prod.fst <$> semSendHook P Dh encPt encT lam (fig8IdSemHook none) qep sC () Q m₀ none r = _
    rw [semSendHook_idHook_eq]; simp [runIdM, map_eq_bind_pure_comp]
  · congr 2; dsimp only [simFig8OracleTG, simImplC, Sum.elim_inl, Sum.elim_inr]
    change Prod.map id Prod.fst <$> semSendHook P Dh encPt encT lam (fig8IdSemHook none) qep sC () Q m₀ (some m₁) r = _
    rw [semSendHook_idHook_eq]; simp [runIdM, map_eq_bind_pure_comp]
  · congr 2; dsimp only [simFig8OracleTG, simImplC, Sum.elim_inl, Sum.elim_inr]
    change Prod.map id Prod.fst <$> semHandleHook P Dh encPt encT decT lam (fig8IdSemHook none) qep B
      (.inl (.inl (.inr (Q, w)))) sC () = _
    rw [show semHandleHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B
        (.inl (.inl (.inr (Q, w)))) sC () =
      semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC () Q w true by
        unfold semHandleHook; dsimp only [fig8IdSemHook]; simp only [pure_bind]; exact bind_pure _]
    exact semRecvHook_idHook_eq P Dh encPt encT decT lam qep B sC Q w true h232 (hep Q) (hch Q)
  · congr 2; dsimp only [simFig8OracleTG, simImplC, Sum.elim_inl, Sum.elim_inr]
    exact semRecvHook_idHook_eq P Dh encPt encT decT lam qep B sC Q w false h232 (hep Q) (hch Q)
  · have htrunc : fig8StTruncSkOpt B_skip? (gs.st Q) = gs.st Q :=
      fig8StTruncSkOpt_eq_self B_skip? (gs.st Q) fun B_skip hBs t₀ v hv => by
        have := (hFg.hskip B_skip hBs).2 Q t₀ v hv; omega
    let fg := fig8GameImpl (lFigP P Dh encPt encT (fun R => if R == Party.A then P.idA else P.idB) lam) qep cfg
    dsimp only [simFig8OracleTG, simImplC, Sum.elim_inr]
    change (simulateQ fg (semCorrHookTG P Dh encT B_skip? sC Q)).run gs =
      (simulateQ fg ((guardC (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q)).run sC)).run gs
    by_cases hstop : sC.base.stopped = true
    · unfold semCorrHookTG guardC; simp [hstop]
    · unfold semCorrHookTG guardC simCorrC
      simp only [hstop, Bool.false_or, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind]
      by_cases href : (sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
          inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true <;>
        simp only [href, ↓reduceIte, Bool.false_eq_true]
      · rfl
      · simp only [liftC_idHook_run, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
          CryptoGames.SM.corrQuery, query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        dsimp only [fg, fig8GameImpl, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inr,
          CryptoGames.SM.oracleImpl]
        unfold CryptoGames.SM.corrImpl
        by_cases hw : (gs.win || !(gs.corrAllowed Q)) = true <;>
          simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get,
            StateT.run_set, StateT.run_pure, pure_bind, htrunc]
        cases (gs.st Q).γ <;> rfl

end RunClampSection

/-- Running `simFig8ClampTG` in the real Fig. 8 `SM.run` game is syntactically identical to running
`Refine.libsignalToModularSchemeSim` whenever `2 ^ 32 ≤ B`, `q + 2 ≤ B`, and `q * 25000 ≤ B_skip`. -/
theorem sm_run_simFig8ClampTG_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hBs : ∀ B_skip, B_skip? = some B_skip → q * 25000 ≤ B_skip) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampTG P ℓ Dh encPt encT decT lam qep B B_skip? A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (CryptoGames.LibsignalSM.Refine.libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf
        lam qep A) := by
  intro fig
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  have hmain : ∀ {α : Type} (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
      (m : ℕ), oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m →
      ∀ sC gs, SimEpochClampInv B m sC.base → Fig8RunClampInv B B_skip? m gs →
      (simulateQ (fig8GameImpl fig qep cfg)
        ((simulateQ (simFig8OracleTG P Dh encPt encT decT lam qep B B_skip?) oa).run sC)).run gs =
      (simulateQ (fig8GameImpl fig qep cfg)
        ((simulateQ (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep)
          (fig := fig) (fs := fs) (H := idHook) Dh) oa).run sC)).run gs := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _ _ _ _; rfl
    | query_bind qry mx ih =>
      intro m hqm sC gs hEp hFg
      have hq' := (isQueryBoundP_query_bind_iff _ qry mx m).mp hqm
      rw [simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind, simulateQ_bind]
      dsimp only [liftM, monadLift, MonadLiftT.monadLift]
      rcases qry with n | t
      · have hqu : ∀ u, (mx u).IsQueryBoundP
            (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m :=
          fun u => by simpa [isGameQuery] using hq'.2 u
        have hinl : (simulateQ (fig8GameImpl fig qep cfg)
            ((StateT.lift (query (spec := FSpec Pt ℓ) (.inl n)) :
              StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC)).run gs =
            (query (spec := unifSpec) n >>= fun u => pure ((u, sC), gs)) := by
          have h1 : (StateT.lift (query (spec := FSpec Pt ℓ) (.inl n)) :
              StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC =
              (liftM ((query (spec := unifSpec) n : ProbComp _) >>= fun u => pure (u, sC)) : Fig8Comp Pt ℓ _) := by
            change (query (spec := FSpec Pt ℓ) (.inl n) >>= fun u => pure (u, sC)) = _
            rw [liftM_bind]; exact bind_congr fun _ => rfl
          rw [h1, simulateQ_fig8GameImpl_liftProb, bind_assoc]; exact bind_congr fun _ => by simp
        change (simulateQ (fig8GameImpl fig qep cfg)
            ((StateT.lift (query (spec := FSpec Pt ℓ) (.inl n)) :
              StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC)).run gs >>= _ =
          (simulateQ (fig8GameImpl fig qep cfg)
            ((StateT.lift (query (spec := FSpec Pt ℓ) (.inl n)) :
              StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC)).run gs >>= _
        rw [hinl]; simp only [bind_assoc, pure_bind]
        exact bind_congr fun u => ih u m (hqu u) sC gs hEp hFg
      · rcases m with _ | m'
        · have : 0 < 0 := by simpa [isGameQuery] using hq'.1
          omega
        · have hqu : ∀ u, (mx u).IsQueryBoundP
              (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m' :=
            fun u => by simpa [isGameQuery] using hq'.2 u
          rw [← simFig8OracleTG_step_eq_simImpl P Dh encPt encT decT idOf lam hid B B_skip? m' qep
            cfg h232 t sC gs hEp hFg]
          exact bind_congr_of_forall_mem_support _ fun x hx =>
            have hInv := simFig8OracleTG_step_inv P Dh encPt encT decT idOf lam B B_skip? m' qep cfg
              t sC gs hEp hFg x hx
            ih x.1.1 m' (hqu x.1.1) x.1.2 x.2 hInv.1 hInv.2
  have hq' := (CryptoGames.Ratchet.LibsignalSim.makesAtMostQueries_iff_isGameQuery A q).mp hq
  dsimp only [CryptoGames.SM.run, simFig8ClampTG,
    CryptoGames.LibsignalSM.Refine.libsignalToModularSchemeSim, runLibsignalToModularSchemeSim, simRunCWith, idHook]
  refine bind_congr fun k => ?_
  change (simulateQ (fig8GameImpl fig qep cfg) _).run (CryptoGames.SM.initState fig k b) =
    (simulateQ (fig8GameImpl fig qep cfg) _).run (CryptoGames.SM.initState fig k b)
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb, bind_assoc,
    pure_bind, StateT.run'_eq, simulateQ_map, StateT.run_map]
  refine bind_congr fun pqrKey => congrArg (Functor.map (Prod.map Prod.fst id)) ?_
  refine hmain A q hq' (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
    (CryptoGames.SM.initState fig k b)
    ⟨fun _ => by dsimp [initSimC, initSim]; omega,
     fun _ hr => by simp [initSimC, initSim] at hr,
     fun Q g hg => by cases Q <;> simp [initSimC, initSim] at hg; subst hg; dsimp; omega⟩
    ⟨fun Q => by cases Q <;> dsimp [CryptoGames.SM.initState, fig, lFig8,
        CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.initParty] <;> omega,
     fun B_skip hEq => ⟨hBs B_skip hEq, fun Q t v hv => by
       dsimp only [CryptoGames.SM.initState, fig, lFig8, CryptoGames.SM.Construction.scheme,
         CryptoGames.SM.Construction.initParty, lFS, CryptoGames.FSAEAD.fromAEADPRG] at hv
       cases Q
       · dsimp only [] at hv; split_ifs at hv; injection hv with hv; subst hv; simpa using hBs B_skip hEq
       · cases hv⟩⟩

end IdHookAndGameEquiv

end SemanticCoupling

/-! ## `SimFig8` reduction specification -/

section SimFig8Contract

/-- Type of the `simFig8` costed reduction program in `SessionCostedReductions`. -/
abbrev SimFig8RedProg (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : Type :=
  CostedReduction
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fig8SmIface ℓ Pt)
    (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (e2eSessionCodec ℓ Pt)
    .unit .unit .bool .bool

/-- Semantic evaluation contract for a `SimFig8RedProg` against `Refine.libsignalToModularSchemeSim`
at `(idA, idB, qep, q)` when `ℓ < 10 ^ 6`. -/
structure SimFig8EvalOk (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (prog : SimFig8RedProg Pt ℓ C K Dh encPt encT decT lam) : Prop where
  queries : ℓ < 10 ^ 6 →
    ∀ (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes),
      CryptoGames.SM.MakesAtMostQueries A q →
      CryptoGames.SM.MakesAtMostQueries (prog.eval (fun _ => A) ()) q
  equalPub : ℓ < 10 ^ 6 →
    ∀ (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes),
      CryptoGames.SM.MakesAtMostQueries A q →
      CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
        (prog.eval (fun _ => A) ())
  sendShort : ℓ < 10 ^ 6 →
    ∀ (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes),
      CryptoGames.SM.MakesAtMostQueries A q →
      CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
        (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB)
        (prog.eval (fun _ => A) ())
  sm_game_eq : ℓ < 10 ^ 6 →
    ∀ cfg (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes),
      CryptoGames.SM.MakesAtMostQueries A q →
      CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam)
          3 (qep + 1) cfg (prog.eval (fun _ => A) ()) =
        CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam)
          3 (qep + 1) cfg
          (CryptoGames.LibsignalSM.Refine.libsignalToModularSchemeSim (paramsV1 C K idA idB) ℓ
            Dh encPt encT decT (idsOf idA idB) lam qep A)
  simCNoneWinEvent_eq : ℓ < 10 ^ 6 →
    ∀ (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes),
      CryptoGames.SM.MakesAtMostQueries A q →
      CryptoGames.LibsignalSM.Proofs.Refinement.simCNoneWinEvent (paramsV1 C K idA idB) ℓ
          Dh encPt encT decT (idsOf idA idB) lam qep A =
        (do
          let b ← $ᵗ Bool
          let (_, s) ← CryptoGames.SM.run
            (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam)
            3 (qep + 1) CryptoGames.SM.Config.h1 b (prog.eval (fun _ => A) ())
          return s.win)

end SimFig8Contract

end Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
