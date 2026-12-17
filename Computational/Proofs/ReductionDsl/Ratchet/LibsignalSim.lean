/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalSimShallow -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
public import Computational.Proofs.GameHop.CompDedup -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.Tables
import Computational.Proofs.ReductionDsl.Notation

/-!
# Costed `LibsignalSim` Reduction

Defines the costed `ReductionDsl.CostedReduction` programs `simRunProg` and `simProg` for
`LibsignalSim.simRun` and `Refine.sim` over `simSig`, `simCodec`, `simOps`, and `simIface`.
Establishes size honesty, evaluation agreement under `SimStateBounded K` for adversaries making at
most `q ≤ K` queries, target query bounds, and static cost bounds.
-/

public section

namespace CryptoGames.Ratchet.LibsignalSim

set_option exponentiation.threshold 1024

open ReductionDsl OracleSpec OracleComp
open HMAC HKDF CBC LibsignalAead SM SM.Construction CKA LibsignalSession LibsignalInst
open Computational.Proofs.GameHop.CompDedup
  (CountLe countLe_nil countLe_cons_cons countLe_cons_right countLe_filter_left
   countLe_length_le countLe_dedupPrepend dedupPrepend foldr_dedup_map_eq afterCorrDedup canonComp
   canonComp_idem canonComp_trivial canonComp_corrAllowed canonComp_epMgmt canonComp_record
   canonComp_accept canonComp_afterCorr canonComp_afterCorrDedup run'_simulateQ_eq_of_idem_proj)
open scoped Computational.Proofs.ReductionDsl.Notation

local macro_rules
  | `(rdsl_pat| .transmit $p:term)  => `(rdsl_pat| .inl (.inl (.inl (.inl $p))))
  | `(rdsl_pat| .challenge $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inr $p))))
  | `(rdsl_pat| .deliver $p:term)   => `(rdsl_pat| .inl (.inl (.inr $p)))
  | `(rdsl_pat| .inject $p:term)    => `(rdsl_pat| .inl (.inr $p))
  | `(rdsl_pat| .corrupt $p:term)   => `(rdsl_pat| .inr $p)

/-! ## `SimState` representation and pure mirror bookkeeping -/

section StateAndBookkeeping

variable {PQ PQC Pt : Type} {ℓ : ℕ}

local notation "S" => simSig PQ PQC Pt ℓ

@[expose] def ghostChainEnc (g : GhostChain) : Option PublicKey × (ℕ × (ℕ × List ℕ)) :=
  (g.key, (g.epoch, (g.last, g.skipped)))

@[expose] def ghostChainDec (v : Option PublicKey × (ℕ × (ℕ × List ℕ))) : GhostChain :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

@[simp] theorem ghostChainDec_ghostChainEnc (g : GhostChain) :
    ghostChainDec (ghostChainEnc g) = g := by
  cases g; rfl

@[simp] theorem ghostChainEnc_ghostChainDec (v : Option PublicKey × (ℕ × (ℕ × List ℕ))) :
    ghostChainEnc (ghostChainDec v) = v := by
  rcases v with ⟨k, ep, last, sk⟩; rfl

@[expose] def simRecEnc (r : Record (Plain ℓ) (List (BitVec 8))) :
    (Bool × ℕ × ℕ) × Plain ℓ × List (BitVec 8) :=
  (posEnc r.pos, r.msg, r.ct)

@[expose] def simRecDec (v : (Bool × ℕ × ℕ) × Plain ℓ × List (BitVec 8)) :
    Record (Plain ℓ) (List (BitVec 8)) :=
  ⟨posDec v.1, v.2.1, v.2.2⟩

@[simp] theorem simRecDec_simRecEnc (r : Record (Plain ℓ) (List (BitVec 8))) :
    simRecDec (simRecEnc r) = r := by
  cases r; simp [simRecEnc, simRecDec]

@[simp] theorem simRecEnc_simRecDec (v : (Bool × ℕ × ℕ) × Plain ℓ × List (BitVec 8)) :
    simRecEnc (simRecDec v) = v := by
  rcases v with ⟨p, m, c⟩; simp [simRecEnc, simRecDec]

@[expose] def simMirEnc (s : GameState Unit (Plain ℓ) (List (BitVec 8))) :
    (@simMirTy PQ PQC Pt ℓ).denote :=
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

@[expose] def simMirDec (v : (@simMirTy PQ PQC Pt ℓ).denote) :
    GameState Unit (Plain ℓ) (List (BitVec 8)) :=
  let (b, (win, (epAB, (idxAB, (tL, (trs, (chall, (comp, (maAB, (leaks, corrs)))))))))) := v
  { st := fun _ => ()
    epoch := fun | .A => epAB.1 | .B => epAB.2
    idx := fun | .A => idxAB.1 | .B => idxAB.2
    tL := tL
    trans := trs.map simRecDec
    chall := chall.map posDec
    comp := comp.map posDec
    maxAcc := fun | .A => maAB.1 | .B => maAB.2
    b := b
    win := win
    leaks := leaks
    corrs := corrs.map (fun pe => (partyDec pe.1, pe.2)) }

@[simp] theorem simMirDec_simMirEnc (s : GameState Unit (Plain ℓ) (List (BitVec 8))) :
    simMirDec (PQ := PQ) (PQC := PQC) (Pt := Pt) (simMirEnc s) = s := by
  cases s
  simp only [simMirEnc, simMirDec, List.map_map]
  congr 1
  · funext p; cases p <;> rfl
  · funext p; cases p <;> rfl
  · rw [show (simRecDec ∘ simRecEnc :
        Record (Plain ℓ) (List (BitVec 8)) → Record (Plain ℓ) (List (BitVec 8))) = id by
      funext r; simp, List.map_id]
  · rw [show (posDec ∘ posEnc : Pos → Pos) = id by funext p; simp, List.map_id]
  · rw [show (posDec ∘ posEnc : Pos → Pos) = id by funext p; simp, List.map_id]
  · funext p; cases p <;> rfl
  · rw [show ((fun pe : Bool × ℕ => (partyDec pe.1, pe.2)) ∘
        (fun pe : Party × ℕ => (partyEnc pe.1, pe.2))) = id by
      funext ⟨p, e⟩; simp, List.map_id]

@[simp] theorem simMirEnc_simMirDec (v : (@simMirTy PQ PQC Pt ℓ).denote) :
    simMirEnc (PQ := PQ) (PQC := PQC) (Pt := Pt) (simMirDec v) = v := by
  rcases v with ⟨b, win, ⟨epA, epB⟩, ⟨idxA, idxB⟩, tL, trs, chall, comp,
    ⟨maA, maB⟩, leaks, corrs⟩
  simp [simMirEnc, simMirDec, List.map_map, Function.comp_def]

@[expose] def simStateEnc (s : SimState PQ Pt ℓ) : (@simStateTy PQ PQC Pt ℓ).denote :=
  (simMirEnc s.mir,
   ((s.pq .A, s.pq .B),
    ((s.pn .A, s.pn .B),
     (s.unackA,
      (s.honest,
       (((s.chains .A).map ghostChainEnc, (s.chains .B).map ghostChainEnc),
        (s.amb, s.stopped)))))))

@[expose] def simStateDec (v : (@simStateTy PQ PQC Pt ℓ).denote) : SimState PQ Pt ℓ :=
  let (mir, (pqAB, (pnAB, (unackA, (honest, (chainsAB, (amb, stopped))))))) := v
  { mir := simMirDec mir
    pq := fun | .A => pqAB.1 | .B => pqAB.2
    pn := fun | .A => pnAB.1 | .B => pnAB.2
    unackA := unackA
    honest := honest
    chains := fun
      | .A => chainsAB.1.map ghostChainDec
      | .B => chainsAB.2.map ghostChainDec
    amb := amb
    stopped := stopped }

@[simp] theorem simStateDec_simStateEnc (s : SimState PQ Pt ℓ) :
    simStateDec (PQC := PQC) (simStateEnc s) = s := by
  cases s
  simp only [simStateEnc, simStateDec, simMirDec_simMirEnc, List.map_map]
  congr 1
  · funext p; cases p <;> rfl
  · funext p; cases p <;> rfl
  · funext p; cases p <;>
    simp [show (ghostChainDec ∘ ghostChainEnc : GhostChain → GhostChain) = id by
      funext g; simp]

@[simp] theorem simStateEnc_simStateDec (v : (@simStateTy PQ PQC Pt ℓ).denote) :
    simStateEnc (PQC := PQC) (simStateDec v) = v := by
  rcases v with ⟨mir, ⟨pqA, pqB⟩, ⟨pnA, pnB⟩, unackA, honest, ⟨csA, csB⟩, amb, stopped⟩
  simp [simStateEnc, simStateDec, List.map_map, Function.comp_def]

variable {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}

local notation "OO" => simOps (ℓ := ℓ) P Dh encT decT

@[expose] def mInTransitE [DecidableEq Pt] [Zero Pt] {Γ} (K : ℕ) (s : Expr OO Γ simMirTy)
    (qParty : Expr OO Γ .bool) (w : Expr OO Γ (.base .wire)) : Expr OO Γ (.opt simRecTy) :=
  rdslExpr =>
    letE (s, (qParty, w)) fun (s0, (qp0, w0)) =>
      findB K (mTrans s0) fun recElem =>
        boolEq (posSender (srecPos recElem)) qp0 &&
          Expr.op (O := OO) SimOp.eqWire (srecCt recElem, w0)

@[expose, reducible] def mirEncGen {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (s : GameState St Msg C) :
    (mirTy (Ty.prod posTy rRest)).denote :=
  (s.b,
   (s.win,
    ((s.epoch .A, s.epoch .B),
     ((s.idx .A, s.idx .B),
      (s.tL,
       (s.trans.map recEnc,
        (s.chall.map posEnc,
         ((compFn s.comp).map posEnc,
          ((s.maxAcc .A, s.maxAcc .B),
           (s.leaks,
            s.corrs.map (fun pe => (partyEnc pe.1, pe.2))))))))))))

theorem mSafeChE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (p : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState St Msg C) (Q : Party)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : p.eval ρ = partyEnc Q) :
    (mSafeChE s p).eval ρ = st.safeCh 3 Q := by
  simp only [mSafeChE, Expr.eval, hs, hp, healedByE_eval]
  cases Q <;> simp [GameState.safeCh, mTL, mEpoch, pGet, Expr.eval, Expr.v0, mirEncGen, partyEnc]

theorem mSafeInjE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (ρ : Env Γ) (st : GameState St Msg C)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) :
    (mSafeInjE s).eval ρ = st.safeInj 3 := by
  simp only [mSafeInjE, Expr.eval, hs, healedByE_eval, minN_eval]
  simp [GameState.safeInj, mTL, mEpoch, Expr.eval, Expr.v0, mirEncGen]

theorem mLeakE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (l : Expr O' Γ .nat) (ρ : Env Γ)
    (st : GameState St Msg C) (hs : s.eval ρ = mirEncGen recEnc compFn st) :
    (mLeakE s l).eval ρ = mirEncGen recEnc compFn (st.leak (l.eval ρ)) := by
  simp only [mLeakE, mMk, Expr.eval, hs, maxOptE_eval]
  simp [GameState.leak, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall,
    mComp, mMaxAcc, mLeaks, mCorrs, Expr.eval, Expr.v0, mirEncGen]

theorem mSetWin_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (w : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState St Msg C) (hs : s.eval ρ = mirEncGen recEnc compFn st) :
    (mSetWin s w).eval ρ = mirEncGen recEnc compFn { st with win := w.eval ρ } := by
  simp [mSetWin, mMk, mB, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
    mMaxAcc, mLeaks, mCorrs, hs, mirEncGen, Expr.eval, Expr.v0]

theorem mEpMgmtE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (qep : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (p : Expr O' Γ .bool) (bad : Expr O' Γ .bool)
    (ρ : Env Γ) (st : GameState St Msg C) (Q : Party)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : p.eval ρ = partyEnc Q) :
    (mEpMgmtE qep s p bad).eval ρ =
      (st.epMgmt 3 qep Q (bad.eval ρ)).map (mirEncGen recEnc compFn) := by
  unfold mEpMgmtE GameState.epMgmt
  rw [letE_eval]
  have h0 : (Expr.pair s (.pair p bad)).eval ρ =
      (mirEncGen recEnc compFn st, partyEnc Q, bad.eval ρ) := by
    simp [Expr.eval, hs, hp]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := .prod (mirTy (.prod posTy rRest)) (.prod .bool .bool))
    (mirEncGen recEnc compFn st, partyEnc Q, bad.eval ρ) ρ
  rw [ite_eval]
  have hSends : (sendsInE (.fst (.snd (Expr.v0 (O := O'))))
      (.add (pGet (mEpoch (.fst (Expr.v0 (O := O')))) (.fst (.snd (Expr.v0 (O := O')))))
        (.nat 1))).eval ρ₁ = Q.sendsIn (st.epoch Q + 1) := by
    rw [sendsInE_eval _ _ ρ₁ Q rfl]
    congr 1
    cases Q <;> simp [ρ₁, pGet, mEpoch, mirEncGen, partyEnc, Expr.eval, Expr.v0]
  rw [hSends]
  by_cases h1 : Q.sendsIn (st.epoch Q + 1)
  · simp only [h1, ↓reduceIte]
    rw [ite_eval]
    have hlt1 : (Expr.lt (.nat qep) (.add (pGet (mEpoch (.fst (Expr.v0 (O := O'))))
        (.fst (.snd (Expr.v0 (O := O'))))) (.nat 1))).eval ρ₁ =
        decide (qep < st.epoch Q + 1) := by
      cases Q <;> simp [ρ₁, pGet, mEpoch, mirEncGen, partyEnc, Expr.eval, Expr.v0]
    rw [hlt1]
    by_cases h2 : qep < st.epoch Q + 1
    · simp [h2, Expr.eval]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      rw [letE_eval, ite_eval]
      have hCond : (Expr.and (.snd (.snd (Expr.v0 (O := O'))))
          (.not (mSafeChE (.fst (Expr.v0 (O := O')))
            (.fst (.snd (Expr.v0 (O := O'))))))).eval ρ₁ =
          (bad.eval ρ && !(st.safeCh 3 Q)) := by
        have hsafe := mSafeChE_gen_eval recEnc compFn (.fst (Expr.v0 (O := O')))
          (.fst (.snd (Expr.v0 (O := O')))) ρ₁ st Q rfl rfl
        simp only [Expr.eval, hsafe]; rfl
      have hLeak : (mLeakE (.fst (Expr.v0 (O := O')))
          (.add (pGet (mEpoch (.fst (Expr.v0 (O := O')))) (.fst (.snd (Expr.v0 (O := O')))))
            (.nat 1))).eval ρ₁ = mirEncGen recEnc compFn (st.leak (st.epoch Q + 1)) := by
        rw [mLeakE_gen_eval recEnc compFn (.fst (Expr.v0 (O := O'))) _ ρ₁ st rfl]
        congr 2
        cases Q <;> simp [ρ₁, pGet, mEpoch, mirEncGen, partyEnc, Expr.eval, Expr.v0]
      have hBase : (Expr.fst (Expr.v0 (O := O'))).eval ρ₁ = mirEncGen recEnc compFn st := rfl
      rw [hCond, hLeak, hBase]
      set st₁ := if (bad.eval ρ && !(st.safeCh 3 Q)) = true then st.leak (st.epoch Q + 1) else st
      have hst₁ : (if (bad.eval ρ && !(st.safeCh 3 Q)) = true
          then (mirEncGen recEnc compFn (st.leak (st.epoch Q + 1)) :
            (mirTy (Ty.prod posTy rRest)).denote)
          else mirEncGen recEnc compFn st) = mirEncGen recEnc compFn st₁ := by
        dsimp only [st₁]; split_ifs <;> rfl
      rw [hst₁]
      cases Q <;>
        simp [ρ₁, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
          mMaxAcc, mLeaks, mCorrs, pGet, pSet, mirEncGen, partyEnc, Function.update,
          Expr.eval, Expr.v0, Expr.v1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eval]
    have hlt2 : (Expr.lt (.nat qep) (pGet (mEpoch (.fst (Expr.v0 (O := O'))))
        (.fst (.snd (Expr.v0 (O := O')))))).eval ρ₁ = decide (qep < st.epoch Q) := by
      cases Q <;> simp [ρ₁, pGet, mEpoch, mirEncGen, partyEnc, Expr.eval, Expr.v0]
    rw [hlt2]
    by_cases h2 : qep < st.epoch Q <;> simp [ρ₁, h2, Expr.eval, Expr.v0]

theorem mRecordE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (p : Expr O' Γ .bool)
    (r : Expr O' Γ (.prod posTy rRest)) (isChall : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState St Msg C) (Q : Party) (st' : St) (rec_ : Record Msg C)
    (hrecPos : (recEnc rec_).1 = posEnc rec_.pos)
    (hCompCons : compFn (rec_.pos :: st.comp) = rec_.pos :: compFn st.comp)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : p.eval ρ = partyEnc Q)
    (hr : r.eval ρ = recEnc rec_) :
    (mRecordE s p r isChall).eval ρ =
      mirEncGen recEnc compFn (st.record 3 Q st' rec_ (isChall.eval ρ)) := by
  unfold mRecordE
  rw [letE_eval]
  have h0 : (Expr.pair s (.pair p (.pair r isChall))).eval ρ =
      (mirEncGen recEnc compFn st, partyEnc Q, recEnc rec_, isChall.eval ρ) := by
    simp [Expr.eval, hs, hp, hr]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := .prod (mirTy (.prod posTy rRest)) (.prod .bool (.prod (.prod posTy rRest) .bool)))
    (mirEncGen recEnc compFn st, partyEnc Q, recEnc rec_, isChall.eval ρ) ρ
  have hSafe : (mSafeChE (.fst (Expr.v0 (O := O'))) (.fst (.snd (Expr.v0 (O := O'))))).eval ρ₁ =
      st.safeCh 3 Q :=
    mSafeChE_gen_eval recEnc compFn (.fst .v0) (.fst (.snd .v0)) ρ₁ st Q rfl rfl
  simp only [mMk, Expr.eval, hSafe]
  cases Q <;> cases hch : isChall.eval ρ <;>
  by_cases hsafeA : st.safeCh 3 .A <;> by_cases hsafeB : st.safeCh 3 .B <;>
  simp [ρ₁, GameState.record, mB, mWin, mEpoch, mIdx, mTL, mTrans,
    mChall, mComp, mMaxAcc, mLeaks, mCorrs, posIdx, pSet,
    hch, hsafeA, hsafeB, hrecPos, hCompCons, mirEncGen, posEnc, partyEnc, Function.update,
    Expr.eval, Expr.v0]

theorem mDeleteE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState St Msg C) (p : Pos)
    (hrecPos : ∀ r, (recEnc r).1 = posEnc r.pos)
    (hCompFilt : compFn (st.comp.filter (· != p)) = (compFn st.comp).filter (· != p))
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hComp : (compFn st.comp).length ≤ K)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : pos.eval ρ = posEnc p) :
    (mDeleteE K s pos).eval ρ = mirEncGen recEnc compFn (st.delete p) := by
  have ht1 : (st.trans.map recEnc).take K = st.trans.map recEnc :=
    List.take_of_length_le (by simpa using hTrans)
  have ht2 : (st.chall.map posEnc).take K = st.chall.map posEnc :=
    List.take_of_length_le (by simpa using hChall)
  have ht3 : ((compFn st.comp).map posEnc).take K = (compFn st.comp).map posEnc :=
    List.take_of_length_le (by simpa using hComp)
  simp only [mDeleteE, GameState.delete, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans,
    mChall, mComp, mMaxAcc, mLeaks, mCorrs, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, posEq_eval, hs, hp, mirEncGen, ht1, ht2, ht3]
  rw [foldr_filter_map, foldr_filter_map, foldr_filter_map]
  simp only [bne] at hCompFilt
  simp [hrecPos, posDec_posEnc, bne, hCompFilt]

theorem mAcceptE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (p : Expr O' Γ .bool) (pos : Expr O' Γ posTy)
    (ρ : Env Γ) (st : GameState St Msg C) (Q : Party) (st' : St) (pos₀ : Pos)
    (hrecPos : ∀ r, (recEnc r).1 = posEnc r.pos)
    (hCompFilt : compFn (st.comp.filter (· != pos₀)) = (compFn st.comp).filter (· != pos₀))
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hComp : (compFn st.comp).length ≤ K)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : p.eval ρ = partyEnc Q)
    (hpos : pos.eval ρ = posEnc pos₀) :
    (mAcceptE K s p pos).eval ρ = mirEncGen recEnc compFn (st.accept Q st' pos₀) := by
  have hdel := mDeleteE_gen_eval recEnc compFn K s pos ρ st pos₀ hrecPos hCompFilt
    hTrans hChall hComp hs hpos
  simp only [mAcceptE, mMk, Expr.eval, hdel, hp, hpos]
  cases Q <;>
  · simp [GameState.accept, mB, mWin, mEpoch, mIdx, mTL, mTrans,
      mChall, mComp, mMaxAcc, mLeaks, mCorrs, posEpoch, posIdx, pGet, pSet,
      maxAccGet, maxAccSet, maxN_eval, mirEncGen, posEnc, partyEnc,
      Function.update, Expr.eval, Expr.v0]
    funext j; split_ifs with hj <;> simp [hj]

theorem mCompContainsE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState St Msg C) (pos₀ : Pos)
    (hCompMem : (compFn st.comp).contains pos₀ = st.comp.contains pos₀)
    (hComp : (compFn st.comp).length ≤ K)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mCompContainsE K s pos).eval ρ = st.comp.contains pos₀ := by
  have ht : ((compFn st.comp).map posEnc).take K = (compFn st.comp).map posEnc :=
    List.take_of_length_le (by simpa using hComp)
  simp only [mCompContainsE, mComp, Expr.eval, Expr.v0, Expr.v1,
    Env.get_cons_zero, Env.get_cons_succ, posEq_eval, hs, hpos, mirEncGen, ht]
  rw [any_map_eq]
  simp only [posDec_posEnc]
  exact (any_beq_eq_contains pos₀ (compFn st.comp)).trans hCompMem

theorem mChallContainsE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState St Msg C) (pos₀ : Pos) (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mChallContainsE K s pos).eval ρ = st.chall.contains pos₀ := by
  have ht : (st.chall.map posEnc).take K = st.chall.map posEnc :=
    List.take_of_length_le (by simpa using hChall)
  simp only [mChallContainsE, mChall, Expr.eval, Expr.v0, Expr.v1,
    Env.get_cons_zero, Env.get_cons_succ, posEq_eval, hs, hpos, mirEncGen, ht]
  rw [any_map_eq]
  simp only [posDec_posEnc]
  exact any_beq_eq_contains pos₀ st.chall

theorem mTrivialE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState St Msg C) (pos₀ : Pos)
    (hrecPos : ∀ r, (recEnc r).1 = posEnc r.pos)
    (hCompMem : (compFn st.comp).contains pos₀ = st.comp.contains pos₀)
    (hTrans : st.trans.length ≤ K) (hComp : (compFn st.comp).length ≤ K)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mTrivialE K s pos).eval ρ = st.trivial 3 pos₀ := by
  have ht : (st.trans.map recEnc).take K = st.trans.map recEnc :=
    List.take_of_length_le (by simpa using hTrans)
  simp only [mTrivialE, Expr.eval, hs, hpos, orE_eval, healedByE_eval]
  rw [mCompContainsE_gen_eval recEnc compFn K _ _ _ st pos₀ hCompMem hComp rfl rfl]
  simp only [GameState.trivial, mTrans, mTL, posEpoch,
    Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ,
    posEq_eval, mirEncGen, ht]
  rw [any_map_eq]
  simp [hrecPos, posEnc, posDec]

theorem mCorrAllowedE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (p : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState St Msg C) (Q : Party)
    (hrecPos : ∀ r, (recEnc r).1 = posEnc r.pos)
    (hCompMem : ∀ p₀, (compFn st.comp).contains p₀ = st.comp.contains p₀)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hComp : (compFn st.comp).length ≤ K)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : p.eval ρ = partyEnc Q) :
    (mCorrAllowedE K s p).eval ρ = st.corrAllowed Q := by
  unfold mCorrAllowedE GameState.corrAllowed
  rw [letE_eval]
  have h0 : (Expr.pair s p).eval ρ = (mirEncGen recEnc compFn st, partyEnc Q) := by
    simp [Expr.eval, hs, hp]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := .prod (mirTy (.prod posTy rRest)) .bool)
    (mirEncGen recEnc compFn st, partyEnc Q) ρ
  have htCh : (st.chall.map posEnc).take K = st.chall.map posEnc :=
    List.take_of_length_le (by simpa using hChall)
  have htTr : (st.trans.map recEnc).take K = st.trans.map recEnc :=
    List.take_of_length_le (by simpa using hTrans)
  have hCh0 : (mChall (.fst (Expr.v0 (O := O')))).eval ρ₁ = st.chall.map posEnc := rfl
  have hTr0 : (mTrans (.fst (Expr.v0 (O := O')))).eval ρ₁ = st.trans.map recEnc := rfl
  simp only [Expr.eval, hCh0, hTr0, htCh, htTr]
  congr 1
  · congr 1
    rw [any_map_eq]
    congr 1; funext pos
    simp [ρ₁, posSender, otherE, posEnc, ← partyEnc_other, partyEnc_beq, Expr.eval,
      Expr.v0, Expr.v1]
  · congr 1
    rw [any_map_eq]
    congr 1; funext r
    have hcomp := mCompContainsE_gen_eval (O' := O') recEnc compFn K (.fst .v1) (.fst .v0)
      (Env.cons (t := .prod posTy rRest) (recEnc r) ρ₁) st r.pos (hCompMem r.pos) hComp rfl
      (by simp [Expr.eval, Expr.v0, hrecPos])
    rw [hcomp]
    simp [ρ₁, posSender, otherE, hrecPos, posEnc, ← partyEnc_other, partyEnc_beq,
      Expr.eval, Expr.v0, Expr.v1]

theorem mAfterCorrE_gen_eval {O' : Ops S} {Γ} {St Msg C : Type} {rRest : Ty S}
    (recEnc : Record Msg C → (Ty.prod posTy rRest).denote)
    (compFn : List Pos → List Pos) (K : ℕ)
    (s : Expr O' Γ (mirTy (.prod posTy rRest))) (p : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState St Msg C) (Q : Party) (compRes : List Pos)
    (hrecPos : ∀ r, (recEnc r).1 = posEnc r.pos)
    (hCompRes : compFn compRes =
      dedupPrepend ((st.trans.filter fun r => r.pos.sender == Q.other).map Record.pos)
        (compFn st.comp))
    (hTrans : st.trans.length ≤ K)
    (hCompU : ∃ U : List Pos, U.length ≤ K ∧ CountLe (compFn st.comp) U ∧ ∀ r ∈ st.trans, r.pos ∈ U)
    (hs : s.eval ρ = mirEncGen recEnc compFn st) (hp : p.eval ρ = partyEnc Q) :
    (mAfterCorrE K s p).eval ρ =
      mirEncGen recEnc compFn
        { st.leak (max (st.epoch .A) (st.epoch .B)) with
            comp := compRes, corrs := (Q, st.epoch Q) :: st.corrs } := by
  rcases hCompU with ⟨U, hUK, haccU, htransU⟩
  simp only [mAfterCorrE, mLeakE, maxOptE, mMk, mB, mWin, mEpoch, mIdx, mTL,
    mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs, posSender, otherE,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ,
    boolEq_eval, posEq_eval, maxN_eval, hs, hp, mirEncGen]
  have hfold := foldr_dedup_map_eq (K := K) (encR := recEnc) (encP := posEnc)
    (posOf := Record.pos)
    (keep := fun r : Record Msg C => r.pos.sender == Q.other)
    (keepE := fun rE => rE.1.1 == !partyEnc Q)
    (posE := fun rE => rE.1)
    (eqP := fun p₁ p₂ => posDec p₁ == posDec p₂)
    (rs := st.trans) (acc := compFn st.comp) (U := U)
    (by intro r; simp [hrecPos, posEnc, ← partyEnc_other, partyEnc_beq])
    (by intro r; exact hrecPos r)
    (by intro p₁ p₂; simp [posDec_posEnc])
    hTrans hUK haccU (fun r hr _ => htransU r hr)
  rw [hfold, ← hCompRes]
  cases Q <;>
  · simp only [GameState.leak, maxOpt, pGet, partyEnc, Expr.eval, Expr.v0, Env.get_cons_zero]
    cases st.tL <;> rfl

@[simp] theorem mSafeChE_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy) (p : Expr O' Γ .bool)
    (ρ : Env Γ) (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mSafeChE s p).eval ρ = st.safeCh 3 Q :=
  mSafeChE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id s p ρ st Q hs hp

@[simp] theorem mSafeInjE_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy)
    (ρ : Env Γ) (st : GameState Unit (Plain ℓ) (List (BitVec 8)))
    (hs : s.eval ρ = simMirEnc st) :
    (mSafeInjE s).eval ρ = st.safeInj 3 :=
  mSafeInjE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id s ρ st hs

@[simp] theorem mLeakE_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy) (l : Expr O' Γ .nat)
    (ρ : Env Γ) (st : GameState Unit (Plain ℓ) (List (BitVec 8)))
    (hs : s.eval ρ = simMirEnc st) :
    (mLeakE s l).eval ρ = simMirEnc (st.leak (l.eval ρ)) :=
  mLeakE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id s l ρ st hs

@[simp] theorem mEpMgmtE_eval {O' : Ops S} {Γ} (qep : ℕ) (s : Expr O' Γ simMirTy)
    (p : Expr O' Γ .bool) (bad : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mEpMgmtE qep s p bad).eval ρ = (st.epMgmt 3 qep Q (bad.eval ρ)).map simMirEnc :=
  mEpMgmtE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id qep s p bad ρ st Q hs hp

@[simp] theorem mRecordE_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy) (p : Expr O' Γ .bool)
    (r : Expr O' Γ simRecTy) (isChall : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (rec_ : Record (Plain ℓ) (List (BitVec 8)))
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) (hr : r.eval ρ = simRecEnc rec_) :
    (mRecordE s p r isChall).eval ρ =
      simMirEnc (st.record 3 Q () rec_ (isChall.eval ρ)) :=
  mRecordE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id s p r isChall ρ st Q ()
    rec_ rfl rfl hs hp hr

@[simp] theorem mInTransitE_eval [DecidableEq Pt] [Zero Pt] {Γ} (K : ℕ) (s : Expr OO Γ simMirTy)
    (qParty : Expr OO Γ .bool) (w : Expr OO Γ (.base .wire)) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hK : st.trans.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hq : qParty.eval ρ = partyEnc Q) :
    (mInTransitE K s qParty w).eval ρ = (st.inTransit Q (w.eval ρ)).map simRecEnc := by
  have htake : ((st.trans.map simRecEnc).take K) = st.trans.map simRecEnc :=
    List.take_of_length_le (by simpa using hK)
  simp only [mInTransitE, GameState.inTransit, mTrans, srecPos, posSender, srecCt,
    Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ,
    boolEq_eval, simOps, hs, hq, simMirEnc, htake]
  rw [find?_map_eq]
  congr 2
  funext ⟨⟨sender, ep, idx⟩, msg, ct⟩
  cases sender <;> cases Q <;> by_cases h : ct = w.eval ρ <;>
    simp [simRecEnc, posEnc, partyEnc, h]

@[simp] theorem mDeleteE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (p : Pos)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hComp : st.comp.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hp : pos.eval ρ = posEnc p) :
    (mDeleteE K s pos).eval ρ = simMirEnc (st.delete p) :=
  mDeleteE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s pos ρ st p
    (fun _ => rfl) rfl hTrans hChall hComp hs hp

@[simp] theorem mAcceptE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (p : Expr O' Γ .bool) (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party) (pos₀ : Pos)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hComp : st.comp.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q)
    (hpos : pos.eval ρ = posEnc pos₀) :
    (mAcceptE K s p pos).eval ρ = simMirEnc (st.accept Q () pos₀) :=
  mAcceptE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s p pos ρ st Q ()
    pos₀ (fun _ => rfl) rfl hTrans hChall hComp hs hp hpos

@[simp] theorem mCompContainsE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (pos₀ : Pos)
    (hComp : st.comp.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mCompContainsE K s pos).eval ρ = st.comp.contains pos₀ :=
  mCompContainsE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s pos ρ st
    pos₀ rfl hComp hs hpos

@[simp] theorem mChallContainsE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (pos₀ : Pos)
    (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mChallContainsE K s pos).eval ρ = st.chall.contains pos₀ :=
  mChallContainsE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s pos ρ st
    pos₀ hChall hs hpos

@[simp] theorem mTrivialE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (pos : Expr O' Γ posTy) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (pos₀ : Pos)
    (hTrans : st.trans.length ≤ K) (hComp : st.comp.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hpos : pos.eval ρ = posEnc pos₀) :
    (mTrivialE K s pos).eval ρ = st.trivial 3 pos₀ :=
  mTrivialE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s pos ρ st pos₀
    (fun _ => rfl) rfl hTrans hComp hs hpos

@[simp] theorem mCorrAllowedE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (p : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hComp : st.comp.length ≤ K)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mCorrAllowedE K s p).eval ρ = st.corrAllowed Q :=
  mCorrAllowedE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s p ρ st Q
    (fun _ => rfl) (fun _ => rfl) hTrans hChall hComp hs hp

@[simp] theorem mAfterCorrE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ simMirTy)
    (p : Expr O' Γ .bool) (ρ : Env Γ)
    (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hTrans : st.trans.length ≤ K)
    (hCompU : ∃ U : List Pos, U.length ≤ K ∧ CountLe st.comp U ∧ ∀ r ∈ st.trans, r.pos ∈ U)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mAfterCorrE K s p).eval ρ = simMirEnc (afterCorrDedup st Q) :=
  mAfterCorrE_gen_eval (rRest := .prod (.base .plain) (.base .wire)) simRecEnc id K s p ρ st Q _
    (fun _ => rfl) rfl hTrans hCompU hs hp

@[simp] theorem mInWinE_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy) (p : Expr O' Γ .bool)
    (ρ : Env Γ) (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mInWinE s p).eval ρ = inReceiveOnlyEpoch st Q := by
  cases Q <;> simp [mInWinE, inReceiveOnlyEpoch, sendsInE, pGet, mEpoch, hs, hp, simMirEnc, partyEnc,
    Party.sendsIn, BEq.beq, Expr.eval, Expr.v0]

@[simp] theorem mNoBobEpoch0E_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy) (p : Expr O' Γ .bool)
    (ρ : Env Γ) (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mNoBobEpoch0E s p).eval ρ = noBobSendInEpoch0 st Q := by
  cases Q <;> simp [mNoBobEpoch0E, noBobSendInEpoch0, mEpoch, hs, hp, simMirEnc, partyEnc,
    BEq.beq, Expr.eval, Expr.v0]

@[simp] theorem mNoSpkCorrE_eval {O' : Ops S} {Γ} (s : Expr O' Γ simMirTy) (p : Expr O' Γ .bool)
    (ρ : Env Γ) (st : GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (hs : s.eval ρ = simMirEnc st) (hp : p.eval ρ = partyEnc Q) :
    (mNoSpkCorrE s p).eval ρ = noAliceCorrWhileAliceBelowEpoch10 st Q := by
  cases Q <;> simp [mNoSpkCorrE, noAliceCorrWhileAliceBelowEpoch10, mEpoch, hs, hp, simMirEnc, partyEnc,
    BEq.beq, Expr.eval, Expr.v0]

end StateAndBookkeeping

/-! ## Costed `LibsignalSim` handlers and reductions -/

section HandlersAndProg

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)

local notation "S" => simSig PQ PQC Pt ℓ
local notation "OO" => simOps (ℓ := ℓ) P Dh encT decT
local notation "SIface" => simIface PQ PQC Pt ℓ

@[expose] def simToGhost {PQ PQC Pt : Type} (P : Params PQ PQC) (qB : Bool) (st : SimFig8St Pt)
    (pn : BitVec 32) (cs : List (Option PublicKey × (ℕ × (ℕ × List ℕ))))
    (unackA : Bool) (pq : PQ) (ep : ℕ) : GhostState PQ :=
  let Q := partyDec qB
  let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  let sender : Option SenderChain :=
    match st.γ, st.vS with
    | .exp x, some v => some ⟨KeyPair.generate P.C x, ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩⟩
    | _, _ => none
  let recv : (Option PublicKey × (ℕ × (ℕ × List ℕ))) → ReceiverChain := fun g =>
    simMkRecvChain g.1 g.2.2 (st.vR g.2.1)
  ⟨Q, { sessionVersion := BitVec.ofNat 32 currentVersion.toNat, localIdentity := idOf Q,
        remoteIdentity := some (idOf Q.other), rootKey := st.root, previousCounter := pn,
        senderChain := sender, receiverChains := cs.map recv,
        pendingPreKey := Q == Party.A && unackA, pqRatchetState := pq },
    ep, cs.map (·.2.1)⟩

@[expose] def initChainAE {Γ} : Expr OO Γ (ghostChainTy PQ PQC Pt ℓ) :=
  .pair .none (.pair (.nat 0) (Expr.op (O := OO) SimOp.emptyChainSt .unit))

@[expose] def hasUnknownKeyE {Γ}
    (cs : Expr OO Γ (.list (ghostChainTy PQ PQC Pt ℓ))) : Expr OO Γ .bool :=
  rdslExpr =>
    anyB 5 cs fun (optPk, _) =>
      match optPk with
      | none => true
      | some _ => false

@[expose] def findChainE {Γ}
    (arg : Expr OO Γ (.prod (.list (ghostChainTy PQ PQC Pt ℓ)) (.base .pk))) :
    Expr OO Γ (.opt (.prod .nat (ghostChainTy PQ PQC Pt ℓ))) :=
  rdslExpr =>
    letE arg fun (cs, pk) =>
      foldrB 5 cs none fun g@(optPk, _) acc =>
        if (match optPk with
            | none => false
            | some gPk => Expr.op (O := OO) SimOp.eqPk (gPk, pk)) then
          some (0, g)
        else
          match acc with
          | none => none
          | some (idx, found) => some (idx + 1, found)

@[expose] def modifyChainAcceptE {Γ}
    (arg : Expr OO Γ (.prod (.list (ghostChainTy PQ PQC Pt ℓ)) (.prod .nat .nat))) :
    Expr OO Γ (.list (ghostChainTy PQ PQC Pt ℓ)) :=
  rdslExpr =>
    letE arg fun (cs, (ci, i)) =>
      foldrB 5 cs [] fun g@(optPk, (ep, chSt)) acc =>
        cons
          (if len acc + (ci + 1) == len cs then
             (optPk, (ep, Expr.op (O := OO) SimOp.chainAccept (chSt, i)))
           else
             g)
          acc

@[expose] def pushChainE {Γ}
    (arg : Expr OO Γ
      (.prod (.list (ghostChainTy PQ PQC Pt ℓ)) (.prod (.base .pk) (.prod .nat .nat)))) :
    Expr OO Γ (.list (ghostChainTy PQ PQC Pt ℓ)) :=
  rdslExpr =>
    letE arg fun (cs0, (T0, (t0, i0))) =>
      let g :=
        (some T0,
          (t0,
            Expr.op (O := OO) SimOp.chainAccept
              (Expr.op (O := OO) SimOp.emptyChainSt (), i0)))
      foldrB 5 cs0 [g] fun elem acc =>
        if len acc < 5 then cons elem acc else acc

@[expose] def revealSpkChainsE {Γ}
    (arg : Expr OO Γ (.prod (.list (ghostChainTy PQ PQC Pt ℓ)) (.base .fig8st))) :
    Expr OO Γ (.list (ghostChainTy PQ PQC Pt ℓ)) :=
  rdslExpr =>
    letE arg fun (csA, fig8st) =>
      match Expr.op (O := OO) SimOp.fig8GammaExp fig8st with
      | none => csA
      | some x =>
        mapB 5 csA fun g@(optPk, rest) =>
          match optPk with
          | none =>
            (some
              (Expr.op (O := OO) SimOp.encT
                (Expr.op (O := OO) SimOp.dh
                  (x, Expr.op (O := OO) SimOp.dhBase ()))),
             rest)
          | some _ => g

@[expose] def spqrSendPubE {Γ}
    (arg : Expr OO Γ
      (.prod .bool (.prod .bool (.prod (.base .pq) (.prod (.base .pqc) (.base .u32)))))) :
    Expr OO Γ (.opt (.prod (.base .pq) (.base .lpub))) :=
  rdslExpr =>
    letE arg fun (qB, (unackA, (pq, (rq, pn)))) =>
      match Expr.op (O := OO) SimOp.spqrSend (pq, rq) with
      | none => none
      | some (pq', (salt?, pqm)) =>
        let addr := if (!qB) && unackA then Expr.op (O := OO) SimOp.addrAB () else none
        some
          (pq',
            Expr.op (O := OO) SimOp.mkLPub
              (pn, (pqm, (Expr.op (O := OO) SimOp.effectiveHkdfSalt32 salt?, addr))))

@[expose] def parseRecvE (B : ℕ) {Γ}
    (arg : Expr OO Γ (.prod .bool (.prod (.base .pq) (.base .wire)))) :
    Expr OO Γ
      (.opt (.prod (.base .pq)
        (.prod .nat (.prod (.base .pk) (.prod (.opt (.base .pt)) (.base .lct)))))) :=
  rdslExpr =>
    letE arg fun (qB, (pq, wire)) =>
      match Expr.op (O := OO) SimOp.splitWireTag wire with
      | none => none
      | some serTag@(ser, _tag) =>
        match Expr.op (O := OO) SimOp.parseWire ser with
        | none => none
        | some (srk, (cnt, (pqm, addrs))) =>
          if (if qB then
                Expr.op (O := OO) SimOp.addrsOkB addrs
              else
                Expr.op (O := OO) SimOp.addrsOkA addrs) then
            match Expr.op (O := OO) SimOp.spqrRecv (pq, pqm) with
            | none => none
            | some (pq', salt?) =>
              some
                (pq',
                  (Expr.op (O := OO) (raw (SimOp.u32IncToNat B)) cnt,
                    (srk,
                      (Expr.op (O := OO) SimOp.decT srk,
                        Expr.op (O := OO) SimOp.mkLCt
                          (cnt, (serTag, Expr.op (O := OO) SimOp.effectiveHkdfSalt32 salt?))))))
          else
            none

@[expose] def toGhostE {Γ}
    (arg : Expr OO Γ
      (.prod .bool
        (.prod (.base .fig8st)
          (.prod (.base .u32)
            (.prod (.list (ghostChainTy PQ PQC Pt ℓ))
              (.prod .bool (.prod (.base .pq) .nat))))))) :
    Expr OO Γ (.base .ghostSt) :=
  rdslExpr =>
    letE arg fun (qB, (st, (pn, (cs, (unackA, (pq, ep)))))) =>
      let sender :=
        match Expr.op (O := OO) SimOp.fig8GammaExp st with
        | none => none
        | some x =>
          match Expr.op (O := OO) SimOp.fig8VS st with
          | none => none
          | some vs =>
            some (Expr.op (O := OO) SimOp.mkSenderChain (Expr.op (O := OO) SimOp.keyPairGen x, vs))
      let rcs :=
        mapB 5 cs fun (optPk, (epG, chSt)) =>
          Expr.op (O := OO) SimOp.mkRecvChain
            (optPk, (chSt, Expr.op (O := OO) SimOp.fig8VR (st, epG)))
      let eps := mapB 5 cs fun (_, (epG, _)) => epG
      Expr.op (O := OO) SimOp.mkGhostState
        (qB,
          (Expr.op (O := OO) SimOp.fig8Root st,
            (pn, (sender, (rcs, (((!qB) && unackA), (pq, (ep, eps))))))))

@[expose] def guardC {Γ t} (s : Expr OO Γ simStateTy)
    (body : Comp OO SIface Γ (.prod (.opt t) simStateTy)) :
    Comp OO SIface Γ (.prod (.opt t) simStateTy) :=
  rdsl do
    if ssStopped s then
      return (none, s)
    else
      raw body

@[expose] def simDrawSendCoinsC {Γ} (r : Expr OO Γ (.opt (.base .pqc))) :
    Comp OO SIface Γ (.prod (.base .pqc) (.opt (.base .bv256))) :=
  rdsl do
    match r with
    | none =>
      rq ← sample (I := SIface) (UniformSamplerTag.base SimBaseSamp.pqc) ()
      return (rq, none)
    | some rq =>
      rc ← sample (I := SIface) (UniformSamplerTag.base SimBaseSamp.bv256) ()
      return (rq, some rc)

@[expose] def simSendPostQueryC {Γ} :
    Comp OO SIface
      (.opt (fig8CTy PQ PQC Pt ℓ) ::
       .prod (.base .pq) (.base .lpub) ::
       .prod (.base .pqc) (.opt (.base .bv256)) ::
       simMirTy ::
       .prod simStateTy
         (.prod .bool (.prod (.base .plain)
           (.prod (.opt (.base .plain)) (.opt (.base .pqc))))) ::
       Γ)
      (.prod (.opt (.base .wire)) simStateTy) :=
  rdsl [res, (pq', _pub), (_rq, _rc), s1, (s0, (q0, (m0, (chal0, _r0))))] do
    match res with
    | none => return (none, s0)
    | some c =>
      let pn5 :=
        if !(pGet (mEpoch s1) q0 == pGet (mEpoch (ssMir s0)) q0) then
          Expr.op (O := OO) SimOp.natToU32 (pGet (mIdx (ssMir s0)) q0 - 1)
        else
          pGet (ssPn s0) q0
      let w := Expr.op (O := OO) SimOp.toWire c
      let rec' := ((q0, (pGet (mEpoch s1) q0, pGet (mIdx s1) q0 + 1)), (m0, w))
      let mir' := mRecordE s1 q0 rec' (isSomeE chal0)
      let nextSt :=
        ssMk mir'
          (pSet (ssPq s0) q0 pq')
          (pSet (ssPn s0) q0 pn5)
          (ssUnackA s0)
          (cons (w, c) (ssHonest s0))
          (ssChains s0)
          (ssAmb s0)
          (ssStopped s0)
      return (some w, nextSt)

@[expose] def simSendPostCoinsC {Γ} :
    Comp OO SIface
      (.prod (.base .pqc) (.opt (.base .bv256)) ::
       simMirTy ::
       .prod simStateTy
         (.prod .bool (.prod (.base .plain)
           (.prod (.opt (.base .plain)) (.opt (.base .pqc))))) ::
       Γ)
      (.prod (.opt (.base .wire)) simStateTy) :=
  rdsl [(rq, rc), s1, (s0, (q0, (m0, (chal0, _r0))))] do
    let pn :=
      if !(pGet (mEpoch s1) q0 == pGet (mEpoch (ssMir s0)) q0) then
        Expr.op (O := OO) SimOp.natToU32 (pGet (mIdx (ssMir s0)) q0 - 1)
      else
        pGet (ssPn s0) q0
    match spqrSendPubE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
        (q0, (ssUnackA s0, (pGet (ssPq s0) q0, (rq, pn)))) with
    | none => return (none, s0)
    | some (_pq', pub) =>
      _res ←
        match chal0 with
        | none => query (I := SIface) SM.SMTag.tr (q0, ((pub, m0), rc))
        | some m1 => query (I := SIface) SM.SMTag.ch (q0, ((pub, m0), ((pub, m1), rc)))
      simSendPostQueryC (P := P) (Dh := Dh) (encT := encT) (decT := decT)

/-- `LibsignalSim.simSend` in `ReductionDsl`, handling `transmit` (`chal = .none`) and `challenge`
(`chal = .some m₁`). -/
@[expose] def simSendC (qep : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (m₀ : Expr OO Γ (.base .plain)) (chal : Expr OO Γ (.opt (.base .plain)))
    (r : Expr OO Γ (.opt (.base .pqc))) :
    Comp OO SIface Γ (.prod (.opt (.base .wire)) simStateTy) :=
  rdsl do
    (s0, (q0, (_m0, (chal0, r0)))) ← return (s, (qParty, (m₀, (chal, r))))
    let refuse := orE (mWin (ssMir s0)) (!(mNoBobEpoch0E (ssMir s0) q0))
    if refuse then
      return (none, s0)
    else
      match mEpMgmtE qep (ssMir s0) q0 (isSomeE r0) with
      | none => return (none, s0)
      | some s1 =>
        if isSomeE chal0 && !(mSafeChE s1 q0) then
          return (none, s0)
        else
          _coins ← simDrawSendCoinsC (P := P) (Dh := Dh) (encT := encT) (decT := decT) r0
          simSendPostCoinsC (P := P) (Dh := Dh) (encT := encT) (decT := decT)

@[expose] def inTE (K : ℕ) {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (c : Expr OO Γ (fig8CTy PQ PQC Pt ℓ)) : Expr OO Γ .bool :=
  rdslExpr =>
    letE (s, (qParty, c)) fun (s0, (qp0, c0)) =>
      anyB K (ssHonest s0) fun (wH, cH) =>
        Expr.op (O := OO) SimOp.eqFig8C (cH, c0) &&
          isSomeE (mInTransitE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
            K (ssMir s0) (otherE qp0) wH)

@[expose] def fwdC (K : ℕ) {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (c : Expr OO Γ (fig8CTy PQ PQC Pt ℓ)) :
    Comp OO SIface Γ (.opt (fig8RrTy PQ PQC Pt ℓ)) :=
  rdsl do
    if inTE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s qParty c then
      query (I := SIface) SM.SMTag.dl (qParty, c)
    else
      query (I := SIface) SM.SMTag.ij (qParty, c)

@[expose] def onAcceptPreE {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (t i : Expr OO Γ .nat) (ciOpt : Expr OO Γ (.opt .nat))
    (T : Expr OO Γ (.base .pk)) (pq' : Expr OO Γ (.base .pq)) :
    Expr OO Γ simStateTy :=
  rdslExpr =>
    letE (s, (qParty, (t, (i, (ciOpt, (T, pq'))))))
      fun (s0, (q0, (t0, (i0, (ci0, (T0, pq0)))))) =>
      let cs :=
        match ci0 with
        | none =>
          pushChainE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
            (pGet (ssChains s0) q0, (T0, (t0, i0)))
        | some ci =>
          modifyChainAcceptE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
            (pGet (ssChains s0) q0, (ci, i0))
      ssMk (ssMir s0) (pSet (ssPq s0) q0 pq0) (ssPn s0) (ssUnackA s0 && q0)
        (ssHonest s0) (pSet (ssChains s0) q0 cs) (ssAmb s0) (ssStopped s0)

@[expose] def onAcceptE (K qep : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (w : Expr OO Γ (.base .wire)) (isDel : Expr OO Γ .bool)
    (t i : Expr OO Γ .nat) (m : Expr OO Γ (.base .plain))
    (ciOpt : Expr OO Γ (.opt .nat)) (T : Expr OO Γ (.base .pk))
    (pq' : Expr OO Γ (.base .pq)) :
    Expr OO Γ (.prod (.opt (simRrTy PQ PQC Pt ℓ)) simStateTy) :=
  rdslExpr =>
    letE (s, (onAcceptPreE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
        s qParty t i ciOpt T pq',
      (qParty, (w, (isDel, (t, (i, m)))))))
      fun (s0, (s'0, (q0, (w0, (del0, (t0, (i0, m0))))))) =>
      if del0 then
        match mInTransitE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
            K (ssMir s0) (otherE q0) w0 with
        | none => (none, s0)
        | some recFound =>
          let rPos := srecPos recFound
          let mOut := if mChallContainsE K (ssMir s0) rPos then none else some m0
          (some (.inr (t0, (i0, mOut))),
            ssSetMir s'0 (mAcceptE K (ssMir s0) q0 rPos))
      else if nat (qep + 1) < t0 then
        (some (.inl ()), s0)
      else
        let pos := (otherE q0, (t0, i0))
        if mTrivialE K (ssMir s0) pos then
          (some (.inr (t0, (i0, some m0))),
            ssSetMir s'0 (mAcceptE K (ssMir s0) q0 pos))
        else
          (some (.inl ()), ssSetMirWin s0)

@[expose] def onAnswerE (K qep : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (w : Expr OO Γ (.base .wire)) (isDel : Expr OO Γ .bool)
    (ciOpt : Expr OO Γ (.opt .nat)) (T : Expr OO Γ (.base .pk))
    (pq' : Expr OO Γ (.base .pq))
    (res : Expr OO Γ (.opt (fig8RrTy PQ PQC Pt ℓ))) :
    Expr OO Γ (.prod (.opt (simRrTy PQ PQC Pt ℓ)) simStateTy) :=
  rdslExpr =>
    letE (s, (qParty, (w, (isDel, (ciOpt, (T, (pq', res)))))))
      fun (s0, (q0, (w0, (del0, (ci0, (T0, (pq0, res0))))))) =>
      match res0 with
      | none => (some (.inl ()), s0)
      | some rr =>
        match rr with
        | .inl _ => (some (.inl ()), s0)
        | .inr (t0, (i0, pm)) =>
          let m :=
            match pm with
            | none => Expr.op (O := OO) SimOp.defaultPlain ()
            | some (_pub, plain) => plain
          onAcceptE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep
            s0 q0 w0 del0 t0 i0 m ci0 T0 pq0

@[expose] def honestCE (K : ℕ) {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (w : Expr OO Γ (.base .wire)) : Expr OO Γ (.opt (fig8CTy PQ PQC Pt ℓ)) :=
  rdslExpr =>
    letE (s, (qParty, w)) fun (s0, (qp0, w0)) =>
      match findB K (ssHonest s0) (fun (wH, ((epH, _), _)) =>
          Expr.op (O := OO) SimOp.eqWire (wH, w0) &&
            boolEq (senderOfE epH) (otherE qp0)) with
      | none => none
      | some (_wH, cH) => some cH

@[expose] def mkCE {Γ} (honestC : Expr OO Γ (.opt (fig8CTy PQ PQC Pt ℓ)))
    (lct : Expr OO Γ (.base .lct)) (t : Expr OO Γ .nat) (T? : Expr OO Γ (.opt (.base .pt))) :
    Expr OO Γ (fig8CTy PQ PQC Pt ℓ) :=
  rdslExpr =>
    letE (honestC, (lct, (t, T?))) fun (hc, (lct0, (t0, T0))) =>
      let dflt := ((t0, T0), lct0)
      match hc with
      | none => dflt
      | some c@(_hdr, cLct) =>
        if Expr.op (O := OO) SimOp.lctSaltEq (cLct, lct0) then c else dflt

@[expose] def spkAmbE {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool) : Expr OO Γ .bool :=
  .and (.not qParty)
    (hasUnknownKeyE (P := P) (Dh := Dh) (encT := encT) (decT := decT) (pGet (ssChains s) qParty))

@[expose] def ambCondE {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool) : Expr OO Γ .bool :=
  orE (mInWinE (ssMir s) qParty)
    (spkAmbE (P := P) (Dh := Dh) (encT := encT) (decT := decT) s qParty)

@[expose] def sAmbE {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool) : Expr OO Γ simStateTy :=
  .ite (ambCondE (P := P) (Dh := Dh) (encT := encT) (decT := decT) s qParty)
    (ssSetAmb s (.add (ssAmb s) (.nat 1)))
    s

@[expose] def evictedHonestE {Γ} (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (honestC : Expr OO Γ (.opt (fig8CTy PQ PQC Pt ℓ))) : Expr OO Γ .bool :=
  rdslExpr =>
    letE (s, (qParty, honestC)) fun (s0, (qp0, hc0)) =>
      match hc0 with
      | none => false
      | some ((epH, _), _) =>
        !(epH == pGet (mEpoch (ssMir s0)) qp0 + 1)

@[expose, reducible] def parsedRecvTy : Ty S :=
  .prod (.base .pq) (.prod .nat (.prod (.base .pk) (.prod (.opt (.base .pt)) (.base .lct))))

@[expose] def simRecvNewChainNormalC (K qep : ℕ) {Γ} :
    Comp OO SIface
      (parsedRecvTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ) ::
        .prod simStateTy (.prod .bool (.prod (.base .wire) .bool)) :: Γ)
      (.prod (.opt (simRrTy PQ PQC Pt ℓ)) simStateTy) :=
  rdsl [(pq', (i0, (pk, (T?0, lct)))), (s1, (q1, (w1, del1)))] do
    let sAmb := sAmbE (P := P) (Dh := Dh) (encT := encT) (decT := decT) s1 q1
    if orE (mInWinE (ssMir s1) q1)
        (orE (25000 < i0 - 1) (leN (nat (2 ^ 32)) i0)) then
      return (some (.inl ()), sAmb)
    else
      match T?0 with
      | none => return (some (.inl ()), sAmb)
      | some pt =>
        let hc := honestCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s1 q1 w1
        let epNext := pGet (mEpoch (ssMir s1)) q1 + 1
        res ← fwdC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s1 q1
          (mkCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) hc lct epNext (some pt))
        return onAnswerE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep
          sAmb q1 w1 del1 none pk pq' res

@[expose] def simRecvNewChainStopC (K : ℕ) {Γ} :
    Comp OO SIface
      (parsedRecvTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ) ::
        .prod simStateTy (.prod .bool (.prod (.base .wire) .bool)) :: Γ)
      (.prod (.opt (simRrTy PQ PQC Pt ℓ)) simStateTy) :=
  rdsl [(_pq', (i0, (_pk, (T?0, lct)))), (s1, (q1, (w1, _del1)))] do
    let sStop :=
      ssSetStopped (sAmbE (P := P) (Dh := Dh) (encT := encT) (decT := decT) s1 q1) true
    if !(mInWinE (ssMir s1) q1) then
      if !(orE (25000 < i0 - 1) (leN (nat (2 ^ 32)) i0)) then
        match T?0 with
        | none => return (none, sStop)
        | some pt =>
          let hc := honestCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s1 q1 w1
          let epNext := pGet (mEpoch (ssMir s1)) q1 + 1
          _res ← fwdC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s1 q1
            (mkCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) hc lct epNext (some pt))
          return (none, sStop)
      else
        return (none, sStop)
    else
      _tr ← query (I := SIface) SM.SMTag.tr
        (q1, ((Expr.op (O := OO) SimOp.emptyLPub (),
          Expr.op (O := OO) SimOp.defaultPlain ()), none))
      match T?0 with
      | none => return (none, sStop)
      | some pt =>
        let hc := honestCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s1 q1 w1
        let epPlus2 := pGet (mEpoch (ssMir s1)) q1 + 2
        _res ← fwdC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s1 q1
          (mkCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) hc lct epPlus2 (some pt))
        return (none, sStop)

/-- `LibsignalSim.simRecv` in `ReductionDsl` with list-scan bound `K`; meta-level matching on `k`
keeps static query weight `1` when `k = none`. -/
@[expose] def simRecvC (K qep : ℕ) (k : Option ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (w : Expr OO Γ (.base .wire)) (isDel : Expr OO Γ .bool) :
    Comp OO SIface Γ (.prod (.opt (simRrTy PQ PQC Pt ℓ)) simStateTy) :=
  let newChainBranch :
      Comp OO SIface
        (parsedRecvTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ) ::
          .prod simStateTy (.prod .bool (.prod (.base .wire) .bool)) :: Γ)
        (.prod (.opt (simRrTy PQ PQC Pt ℓ)) simStateTy) :=
    match k with
    | none =>
      simRecvNewChainNormalC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep
    | some k₀ =>
      rdsl [_, (s1, (q1, _))] do
        if ambCondE (P := P) (Dh := Dh) (encT := encT) (decT := decT) s1 q1 &&
            ssAmb s1 == nat k₀ then
          simRecvNewChainStopC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K
        else
          simRecvNewChainNormalC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep
  rdsl do
    (s0, (q0, (w0, del0))) ← return (s, (qParty, (w, isDel)))
    let inTrOpt :=
      mInTransitE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K (ssMir s0) (otherE q0) w0
    let refuse :=
      orE (mWin (ssMir s0))
        (orE (del0 && !(isSomeE inTrOpt))
          ((!del0) &&
            (orE (isSomeE inTrOpt)
              (orE (!(mSafeInjE (ssMir s0)))
                (!(Expr.op (O := OO) SimOp.injOK w0))))))
    if refuse then
      return (none, s0)
    else
      match parseRecvE (P := P) (Dh := Dh) (encT := encT) (decT := decT) (raw (2 ^ 32))
          (q0, (pGet (ssPq s0) q0, w0)) with
      | none => return (some (.inl ()), s0)
      | some (pq', (i1, (pk0, (T?0, lct1)))) =>
        let hc := honestCE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s0 q0 w0
        match findChainE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
            (pGet (ssChains s0) q0, pk0) with
        | none =>
          if evictedHonestE (P := P) (Dh := Dh) (encT := encT) (decT := decT) s0 q0 hc then
            return (some (.inl ()), s0)
          else if Expr.op (O := OO) SimOp.isZeroPt T?0 then
            return (some (.inl ()), s0)
          else
            raw newChainBranch
        | some (ci1, g0) =>
          if Expr.op (O := OO) SimOp.chainRejects (g0.2.2, i1) then
            return (some (.inl ()), s0)
          else
            res ← fwdC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s0 q0
              (mkCE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
                hc lct1 g0.2.1 T?0)
            return onAnswerE (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep
              s0 q0 w0 del0 (some ci1) pk0 pq' res

@[expose] def simCorrC (K : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool) :
    Comp OO SIface Γ (.prod (.opt (.base .ghostSt)) simStateTy) :=
  rdsl do
    (s0, q0) ← return (s, qParty)
    let refuse :=
      orE (mWin (ssMir s0))
        (orE (!(mCorrAllowedE K (ssMir s0) q0))
          (orE (mInWinE (ssMir s0) q0)
            (!(mNoSpkCorrE (ssMir s0) q0))))
    if refuse then
      return (none, s0)
    else
      crOpt ← query (I := SIface) SM.SMTag.cr q0
      match crOpt with
      | none => return (none, s0)
      | some st =>
        let chains' :=
          if q0 && (mEpoch (ssMir s0)).2 == 0 then
            (revealSpkChainsE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
              ((ssChains s0).1, st),
             (ssChains s0).2)
          else
            ssChains s0
        let nextSt :=
          ssMk (mAfterCorrE K (ssMir s0) q0)
            (ssPq s0) (ssPn s0) (ssUnackA s0) (ssHonest s0) chains'
            (ssAmb s0) (ssStopped s0)
        let ghostOut :=
          toGhostE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
            (q0,
              (st,
                (pGet (ssPn s0) q0,
                  (pGet chains' q0,
                    (ssUnackA s0,
                      (pGet (ssPq s0) q0,
                        pGet (mEpoch (ssMir s0)) q0))))))
        return (some ghostOut, nextSt)

/-- Combined 5-oracle dispatcher for `LibsignalSim.simImpl` in `ReductionDsl`. -/
@[expose] def simHandleC (K qep : ℕ) (k : Option ℕ) :
    Comp OO SIface
      [simStateTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ),
       (simCodec PQ PQC Pt ℓ).Q]
      (.prod (simCodec PQ PQC Pt ℓ).R
        (simStateTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ))) :=
  rdsl [s, qry] do
    match qry with
    | .transmit (qp, (m₀, r)) =>
      (out, s') ← guardC (P := P) (Dh := Dh) (encT := encT) (decT := decT) s
        (simSendC (P := P) (Dh := Dh) (encT := encT) (decT := decT) qep s qp m₀ none r)
      return (.inl (.inl (.inl (.inl out))), s')
    | .challenge (qp, (m₀, (m₁, r))) =>
      (out, s') ← guardC (P := P) (Dh := Dh) (encT := encT) (decT := decT) s
        (simSendC (P := P) (Dh := Dh) (encT := encT) (decT := decT) qep s qp m₀ (some m₁) r)
      return (.inl (.inl (.inl (.inr out))), s')
    | .deliver (qp, w) =>
      (out, s') ← guardC (P := P) (Dh := Dh) (encT := encT) (decT := decT) s
        (simRecvC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep (raw k) s qp w true)
      return (.inl (.inl (.inr out)), s')
    | .inject (qp, w) =>
      (out, s') ← guardC (P := P) (Dh := Dh) (encT := encT) (decT := decT) s
        (simRecvC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K qep (raw k) s qp w false)
      return (.inl (.inr out), s')
    | .corrupt qp =>
      (out, s') ← guardC (P := P) (Dh := Dh) (encT := encT) (decT := decT) s
        (simCorrC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s qp)
      return (.inr out, s')

@[expose] def initSimE {Γ} (pqA pqB : Expr OO Γ (.base .pq)) : Expr OO Γ simStateTy :=
  ssMk initSimMirE
    (.pair pqA pqB)
    (.pair (Expr.op (O := OO) SimOp.zeroU32 .unit) (Expr.op (O := OO) SimOp.zeroU32 .unit))
    (.bool true)
    .nil
    (.pair (.cons (initChainAE (P := P) (Dh := Dh) (encT := encT) (decT := decT)) .nil) .nil)
    (.nat 0)
    (.bool false)

@[expose] def simInitC :
    Comp OO SIface [.unit]
      (.prod .unit (simStateTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ))) :=
  rdsl [_] do
    pqrKey ← sample (I := SIface) (UniformSamplerTag.base SimBaseSamp.bv256) ()
    return ((),
      initSimE (P := P) (Dh := Dh) (encT := encT) (decT := decT)
        (Expr.op (O := OO) SimOp.spqrInitA pqrKey)
        (Expr.op (O := OO) SimOp.spqrInitB pqrKey))

@[expose] def simFinishC (k : Option ℕ) :
    Comp OO SIface
      [simStateTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ), .bool] .bool :=
  match k with
  | none => rdsl [_, b'] do return b'
  | some _ => rdsl [_, _] do sample (I := SIface) UniformSamplerTag.bool ()

/-- Costed `CostedReduction` for `LibsignalSim.simRun` with list-scan bound `K`. -/
@[expose, reducible] def simRunProg (K qep : ℕ) (k : Option ℕ) :
    CostedReduction OO SIface
      (SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (simCodec PQ PQC Pt ℓ) .unit .unit .bool .bool where
  σ := simStateTy (PQ := PQ) (PQC := PQC) (Pt := Pt) (ℓ := ℓ)
  init := simInitC P Dh encT decT
  handle := simHandleC P Dh encT decT K qep k
  finish := simFinishC P Dh encT decT k

/-- Costed `CostedReduction` for `Refine.sim` (`simRunProg` at `k = none`). -/
@[expose, reducible] def simProg (K qep : ℕ) :
    CostedReduction OO SIface
      (SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (simCodec PQ PQC Pt ℓ) .unit .unit .bool .bool :=
  simRunProg P Dh encT decT K qep none

end HandlersAndProg

/-! ## Step-level and full reduction evaluation agreement -/

section EvalAgreement

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)

local notation "S" => simSig PQ PQC Pt ℓ
local notation "OO" => simOps (ℓ := ℓ) P Dh encT decT
local notation "SIface" => simIface PQ PQC Pt ℓ

theorem comp_eval_bind_ret {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι} {I : Iface S' T}
    {Γ} {t u : Ty S'} (e : Expr O' Γ t) (k : Comp O' I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind (.ret e) k).eval ρ = k.eval (Env.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => k.eval (Env.cons x ρ))

theorem comp_eval_ite {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι} {I : Iface S' T}
    {Γ} {t : Ty S'} (c : Expr O' Γ .bool) (th el : Comp O' I Γ t) (ρ : Env Γ) :
    (Comp.ite c th el).eval ρ = if c.eval ρ then th.eval ρ else el.eval ρ := rfl

theorem comp_eval_bind {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι} {I : Iface S' T}
    {Γ} {t u : Ty S'} (m : Comp O' I Γ t) (k : Comp O' I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind m k).eval ρ = (m.eval ρ >>= fun x => k.eval (Env.cons x ρ)) := rfl

theorem comp_eval_caseOpt {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι} {I : Iface S' T}
    {Γ} {t u : Ty S'} (e : Expr O' Γ (.opt t))
    (noneB : Comp O' I Γ u) (someB : Comp O' I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.caseOpt e noneB someB).eval ρ =
      match e.eval ρ with
      | none => noneB.eval ρ
      | some x => someB.eval (Env.cons x ρ) := by
  rcases h : e.eval ρ with _ | x <;> simp [Comp.eval, h]

theorem comp_eval_ret {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι} {I : Iface S' T}
    {Γ} {t : Ty S'} (e : Expr O' Γ t) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

/-- List-length bounds on `SimState PQ Pt ℓ` required for `K`-bounded `LibsignalSim` handlers. -/
structure SimStateBounded (K : ℕ) (s : SimState PQ Pt ℓ) : Prop where
  trans_le : s.mir.trans.length ≤ K
  chall_le : s.mir.chall.length ≤ K
  honest_le : s.honest.length ≤ K
  comp_u : ∃ U : List Pos, U.length ≤ K ∧ CountLe s.mir.comp U ∧ ∀ r ∈ s.mir.trans, r.pos ∈ U
  chainsA_le : (s.chains .A).length ≤ 5
  chainsB_le : (s.chains .B).length ≤ 5

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimStateBounded.comp_le {K : ℕ} {s : SimState PQ Pt ℓ}
    (h : SimStateBounded K s) : s.mir.comp.length ≤ K := by
  rcases h.comp_u with ⟨U, hUK, hCU, -⟩
  exact (countLe_length_le hCU).trans hUK

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimStateBounded.chains_le {K : ℕ} {s : SimState PQ Pt ℓ}
    (h : SimStateBounded K s) (Q : Party) : (s.chains Q).length ≤ 5 := by
  cases Q
  · exact h.chainsA_le
  · exact h.chainsB_le

/-- Query-budget invariant on `simStateTy.denote` with `m` adversary game queries remaining. -/
@[expose] def SimBoundInv (K m : ℕ) (v : (@simStateTy PQ PQC Pt ℓ).denote) : Prop :=
  let s := simStateDec v
  s.mir.trans.length + m ≤ K ∧ s.mir.chall.length + m ≤ K ∧
  s.honest.length + m ≤ K ∧
  (∃ U : List Pos, U.length + m ≤ K ∧ CountLe s.mir.comp U ∧ ∀ r ∈ s.mir.trans, r.pos ∈ U) ∧
  (s.chains .A).length ≤ 5 ∧ (s.chains .B).length ≤ 5

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimBoundInv.mono {K m₁ m₂ : ℕ} {v : (@simStateTy PQ PQC Pt ℓ).denote}
    (hle : m₁ ≤ m₂) (h : SimBoundInv K m₂ v) : SimBoundInv K m₁ v := by
  rcases h.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
  exact ⟨by have := h.1; omega, by have := h.2.1; omega, by have := h.2.2.1; omega,
    ⟨U, by omega, hCU, htrU⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimBoundInv.toBounded {K m : ℕ} {v : (@simStateTy PQ PQC Pt ℓ).denote}
    (h : SimBoundInv K m v) : SimStateBounded K (simStateDec v) := by
  rcases h.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
  exact ⟨by have := h.1; omega, by have := h.2.1; omega,
    by have := h.2.2.1; omega, ⟨U, by omega, hCU, htrU⟩,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

@[simp] theorem query_tr_eval {Γ}
    (e : Expr OO Γ (.prod .bool (.prod (lpubPlainTy PQ PQC Pt ℓ) (.opt (.base .bv256)))))
    (ρ : Env Γ) :
    (Comp.query (I := SIface) SM.SMTag.tr e).eval ρ =
      SM.transmitQuery (St := Fig8St Pt)
        (partyDec (e.eval ρ).1) (e.eval ρ).2.1 (e.eval ρ).2.2 := by
  simp [Comp.eval, simIface, simParamIface, SM.transmitQuery]

@[simp] theorem query_ch_eval {Γ}
    (e : Expr OO Γ (.prod .bool
      (.prod (lpubPlainTy PQ PQC Pt ℓ)
        (.prod (lpubPlainTy PQ PQC Pt ℓ) (.opt (.base .bv256))))))
    (ρ : Env Γ) :
    (Comp.query (I := SIface) SM.SMTag.ch e).eval ρ =
      SM.challQuery (St := Fig8St Pt)
        (partyDec (e.eval ρ).1) (e.eval ρ).2.1 (e.eval ρ).2.2.1 (e.eval ρ).2.2.2 := by
  simp [Comp.eval, simIface, simParamIface, SM.challQuery]

@[simp] theorem query_dl_eval {Γ}
    (e : Expr OO Γ (.prod .bool (fig8CTy PQ PQC Pt ℓ))) (ρ : Env Γ) :
    (Comp.query (I := SIface) SM.SMTag.dl e).eval ρ =
      Option.map SM.smRrEnc <$>
        SM.deliverQuery (St := Fig8St Pt) (Coins := BitVec 256)
          (partyDec (e.eval ρ).1) (e.eval ρ).2 := by
  simp [Comp.eval, simIface, simParamIface, SM.deliverQuery]

@[simp] theorem query_ij_eval {Γ}
    (e : Expr OO Γ (.prod .bool (fig8CTy PQ PQC Pt ℓ))) (ρ : Env Γ) :
    (Comp.query (I := SIface) SM.SMTag.ij e).eval ρ =
      Option.map SM.smRrEnc <$>
        SM.injectQuery (St := Fig8St Pt) (Coins := BitVec 256)
          (partyDec (e.eval ρ).1) (e.eval ρ).2 := by
  simp [Comp.eval, simIface, simParamIface, SM.injectQuery]

@[simp] theorem query_cr_eval {Γ}
    (e : Expr OO Γ .bool) (ρ : Env Γ) :
    (Comp.query (I := SIface) SM.SMTag.cr e).eval ρ =
      SM.corrQuery (St := Fig8St Pt)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt)
        (partyDec (e.eval ρ)) := by
  simp [Comp.eval, simIface, simParamIface, SM.corrQuery]

@[simp] theorem sample_pqc_eval {Γ} (e : Expr OO Γ .unit) (ρ : Env Γ) :
    (Comp.sample (I := SIface) (UniformSamplerTag.base SimBaseSamp.pqc) e).eval ρ =
      (liftM ($ᵗ PQC : ProbComp PQC) : Fig8Comp Pt ℓ PQC) := rfl

@[simp] theorem sample_bv256_eval {Γ} (e : Expr OO Γ .unit) (ρ : Env Γ) :
    (Comp.sample (I := SIface) (UniformSamplerTag.base SimBaseSamp.bv256) e).eval ρ =
      (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256)) := rfl

@[simp] theorem sample_bool_eval {Γ} (e : Expr OO Γ .unit) (ρ : Env Γ) :
    (Comp.sample (I := SIface) UniformSamplerTag.bool e).eval ρ =
      (liftM ($ᵗ Bool : ProbComp Bool) : Fig8Comp Pt ℓ Bool) := rfl

@[simp] theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

@[simp] theorem ghostChainEnc_accept (g : GhostChain) (i : ℕ) :
    ghostChainEnc (g.accept i) =
      ((ghostChainEnc g).1, ((ghostChainEnc g).2.1, simChainAccept (ghostChainEnc g).2.2 i)) := by
  unfold GhostChain.accept simChainAccept ghostChainEnc
  split_ifs <;> rfl

@[simp] theorem simChainRejects_ghostChainEnc (g : GhostChain) (i : ℕ) :
    simChainRejects (ghostChainEnc g).2.2 i = g.rejects i := rfl

private theorem findIdx?_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).findIdx? p = xs.findIdx? (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.findIdx?_cons, ih]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem simToGhost_eq (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt) :
    simToGhost P (partyEnc Q) st (s.pn Q) ((s.chains Q).map ghostChainEnc)
      s.unackA (s.pq Q) (s.mir.epoch Q) =
    toGhost P s Q st := by
  unfold simToGhost toGhost
  simp only [partyDec_partyEnc, List.map_map, Function.comp_def]
  have hfn :
      (fun x : GhostChain =>
        simMkRecvChain (ghostChainEnc x).1 (ghostChainEnc x).2.2
          (st.vR (ghostChainEnc x).2.1)) =
      (fun g : GhostChain =>
        match st.vR g.epoch with
        | some v =>
          ⟨g.key.getD dummyKey, some ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩,
            g.skipped.filterMap fun j =>
              (v.skippedKeys.lookup j).map fun mk =>
                ⟨keyToBytes32 mk, BitVec.ofNat 32 (j - 1)⟩⟩
        | none => ⟨g.key.getD dummyKey, none, []⟩) := by
    funext g; rcases g with ⟨_ | k, ep, ls, sk⟩ <;> rfl
  rw [hfn]; rfl

omit [SampleableType PQC] in
@[simp] theorem initChainAE_eval {Γ : List (Ty S)} (ρ : Env Γ) :
    (initChainAE (ℓ := ℓ) (P := P) (Dh := Dh) (encT := encT) (decT := decT)).eval ρ =
      ghostChainEnc ⟨none, 0, 0, []⟩ :=
  rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem pGet_eval {S' : Sig} {O' : Ops S'} {Γ} {t : Ty S'}
    (pr : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) :
    (pGet pr p).eval ρ = if p.eval ρ then (pr.eval ρ).2 else (pr.eval ρ).1 := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem pSet_eval {S' : Sig} {O' : Ops S'} {Γ} {t : Ty S'}
    (pr : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (v : Expr O' Γ t) (ρ : Env Γ) :
    (pSet pr p v).eval ρ =
      if p.eval ρ then ((pr.eval ρ).1, v.eval ρ) else (v.eval ρ, (pr.eval ρ).2) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem expr_caseOpt_eval {S' : Sig} {O' : Ops S'} {Γ} {t u : Ty S'}
    (e : Expr O' Γ (.opt t)) (noneB : Expr O' Γ u) (someB : Expr O' (t :: Γ) u) (ρ : Env Γ) :
    (Expr.caseOpt e noneB someB).eval ρ =
      match e.eval ρ with
      | none => noneB.eval ρ
      | some x => someB.eval (Env.cons x ρ) := by
  rcases h : e.eval ρ with _ | x <;> simp [Expr.eval, h]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem expr_pair_eval {S' : Sig} {O' : Ops S'} {Γ} {t u : Ty S'}
    (a : Expr O' Γ t) (b : Expr O' Γ u) (ρ : Env Γ) :
    (Expr.pair a b).eval ρ = (a.eval ρ, b.eval ρ) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem expr_some_eval {S' : Sig} {O' : Ops S'} {Γ} {t : Ty S'}
    (a : Expr O' Γ t) (ρ : Env Γ) :
    (Expr.some a).eval ρ = some (a.eval ρ) := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem ssSetMir_eval {O' : Ops S} {Γ}
    (s : Expr O' Γ simStateTy) (m : Expr O' Γ simMirTy) (ρ : Env Γ)
    (st : SimState PQ Pt ℓ) (mir' : GameState Unit (Plain ℓ) (List (BitVec 8)))
    (hs : s.eval ρ = simStateEnc st) (hm : m.eval ρ = simMirEnc mir') :
    (ssSetMir s m).eval ρ = simStateEnc { st with mir := mir' } := by
  simp [ssSetMir, ssMk, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped,
    hs, hm, simStateEnc, Expr.eval, Expr.v0]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem ssSetAmb_eval {O' : Ops S} {Γ}
    (s : Expr O' Γ simStateTy) (a : Expr O' Γ .nat) (ρ : Env Γ)
    (st : SimState PQ Pt ℓ) (hs : s.eval ρ = simStateEnc st) :
    (ssSetAmb s a).eval ρ = simStateEnc { st with amb := a.eval ρ } := by
  simp [ssSetAmb, ssMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssStopped,
    hs, simStateEnc, Expr.eval, Expr.v0]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem ssSetStopped_eval {O' : Ops S} {Γ}
    (s : Expr O' Γ simStateTy) (stp : Expr O' Γ .bool) (ρ : Env Γ)
    (st : SimState PQ Pt ℓ) (hs : s.eval ρ = simStateEnc st) :
    (ssSetStopped s stp).eval ρ = simStateEnc { st with stopped := stp.eval ρ } := by
  simp [ssSetStopped, ssMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb,
    hs, simStateEnc, Expr.eval, Expr.v0]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem ssSetMirWin_eval {O' : Ops S} {Γ}
    (s : Expr O' Γ simStateTy) (ρ : Env Γ)
    (st : SimState PQ Pt ℓ) (hs : s.eval ρ = simStateEnc st) :
    (ssSetMirWin s).eval ρ = simStateEnc { st with mir := { st.mir with win := true } } := by
  simp [ssSetMirWin, mSetWin, ssMk, mMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains,
    ssAmb, ssStopped, mB, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs,
    hs, simStateEnc, simMirEnc, Expr.eval, Expr.v0]

omit [Zero Pt] [SampleableType PQC] in
theorem fwd_run_eq (Q : Party) (c₀ : Fig8C Pt) (st : SimState PQ Pt ℓ) :
    (fwd Q c₀).run st =
      ((if (st.honest.any fun wc => decide (wc.2 = c₀) && (st.mir.inTransit Q.other wc.1).isSome)
        then SM.deliverQuery (St := Fig8St Pt) Q c₀
        else SM.injectQuery (St := Fig8St Pt) Q c₀) >>= fun res => pure (res, st)) := by
  unfold fwd
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> rfl

/-- Query-budget invariant on `SimState PQ Pt ℓ` with `m` adversary game queries remaining. -/
@[expose] def SimStateInv (K m : ℕ) (st : SimState PQ Pt ℓ) : Prop :=
  st.mir.trans.length + m ≤ K ∧ st.mir.chall.length + m ≤ K ∧
  st.honest.length + m ≤ K ∧
  (∃ U : List Pos, U.length + m ≤ K ∧ CountLe st.mir.comp U ∧ ∀ r ∈ st.mir.trans, r.pos ∈ U) ∧
  (st.chains .A).length ≤ 5 ∧ (st.chains .B).length ≤ 5

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimStateInv.mono {K m₁ m₂ : ℕ} {st : SimState PQ Pt ℓ}
    (hle : m₁ ≤ m₂) (h : SimStateInv K m₂ st) : SimStateInv K m₁ st := by
  rcases h.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
  exact ⟨by have := h.1; omega, by have := h.2.1; omega, by have := h.2.2.1; omega,
    ⟨U, by omega, hCU, htrU⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimStateInv.toBounded {K m : ℕ} {st : SimState PQ Pt ℓ}
    (h : SimStateInv K m st) : SimStateBounded K st := by
  rcases h.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
  exact ⟨by have := h.1; omega, by have := h.2.1; omega,
    by have := h.2.2.1; omega, ⟨U, by omega, hCU, htrU⟩,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem SimStateInv.init {K q : ℕ} (hqK : q ≤ K) (pqA pqB : PQ) :
    SimStateInv K q (initSim (Pt := Pt) (ℓ := ℓ) pqA pqB) := by
  simp only [SimStateInv, initSim, List.length_nil, zero_add]
  exact ⟨hqK, hqK, hqK, ⟨[], by simp [hqK], countLe_nil [], fun _ h => nomatch h⟩,
    by decide, by decide⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[simp] theorem simBoundInv_simStateEnc (K m : ℕ) (st : SimState PQ Pt ℓ) :
    SimBoundInv (PQC := PQC) K m (simStateEnc st) ↔ SimStateInv K m st := by
  simp [SimBoundInv, SimStateInv]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
private theorem epMgmt_lists (st s₁ : GameState Unit (Plain ℓ) (List (BitVec 8)))
    (Δ qep : ℕ) (Q : Party) (bad : Bool) (h : st.epMgmt Δ qep Q bad = some s₁) :
    s₁.trans = st.trans ∧ s₁.chall = st.chall ∧ s₁.comp = st.comp := by
  unfold GameState.epMgmt at h
  split_ifs at h
  all_goals
    simp only [Option.some.injEq] at h
    subst h
    simp [GameState.leak]

private theorem pushChain_length_le (cs : List GhostChain) (c : GhostChain) :
    (pushChain cs c).length ≤ 5 := by
  dsimp only [pushChain]
  rw [List.length_drop, List.length_append, List.length_singleton]
  omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem onAccept_preserves_inv (qep K m : ℕ) (Q : Party) (w : List (BitVec 8))
    (isDel : Bool) (t i : ℕ) (msg : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (st : SimState PQ Pt ℓ) (hInv : SimStateInv K m st) :
    ∀ r ∈ support ((onAccept qep Q w isDel t i msg ci? T pq').run st),
      SimStateInv K m r.2 := by
  have hacc : ∀ pos : Pos,
      SimStateInv K m
        { st with
          chains := Function.update st.chains Q
            (match ci? with
             | some ci => (st.chains Q).modify ci (·.accept i)
             | none => pushChain (st.chains Q) (GhostChain.accept ⟨some T, t, 0, []⟩ i)),
          pq := Function.update st.pq Q pq',
          unackA := st.unackA && Q != Party.A,
          mir := st.mir.accept Q () pos } := by
    intro pos
    have hch_len : ∀ P₀ : Party,
        (Function.update st.chains Q
          (match ci? with
           | some ci => (st.chains Q).modify ci (·.accept i)
           | none => pushChain (st.chains Q) (GhostChain.accept ⟨some T, t, 0, []⟩ i))
          P₀).length ≤ 5 := by
      intro P₀
      by_cases hP : P₀ = Q
      · subst hP
        simp only [Function.update_self]
        cases ci? with
        | some ci =>
          rw [List.length_modify]
          cases P₀
          · exact hInv.2.2.2.2.1
          · exact hInv.2.2.2.2.2
        | none => exact pushChain_length_le _ _
      · rw [Function.update_of_ne hP]
        cases P₀
        · exact hInv.2.2.2.2.1
        · exact hInv.2.2.2.2.2
    refine ⟨?_, ?_, hInv.2.2.1, ?_, hch_len .A, hch_len .B⟩
    · simp only [GameState.accept, GameState.delete]
      have hle := List.length_filter_le
        (fun r : Record (Plain ℓ) (List (BitVec 8)) => r.pos != pos) st.mir.trans
      have := hInv.1; omega
    · simp only [GameState.accept, GameState.delete]
      have hle := List.length_filter_le (fun p : Pos => p != pos) st.mir.chall
      have := hInv.2.1; omega
    · rcases hInv.2.2.2.1 with ⟨U, hUlen, hCU, htrU⟩
      refine ⟨U, hUlen, ?_, ?_⟩
      · simp only [GameState.accept, GameState.delete]
        exact countLe_filter_left (· != pos) hCU
      · intro r' hr'
        simp only [GameState.accept, GameState.delete] at hr'
        exact htrU r' (List.mem_of_mem_filter hr')
  intro r hr
  unfold onAccept at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr
    split_ifs at hr with h1 h2
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact hInv
    · simp only [putS, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact hacc ⟨Q.other, t, i⟩
    · simp only [putS, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact hInv
  · simp only [↓reduceIte] at hr
    rcases hin : st.mir.inTransit Q.other w with _ | rec_
    · simp only [hin, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact hInv
    · simp only [hin, putS, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact hacc rec_.pos

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem onAnswer_preserves_inv (qep K m : ℕ) (Q : Party) (w : List (BitVec 8))
    (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)))
    (st : SimState PQ Pt ℓ) (hInv : SimStateInv K m st) :
    ∀ r ∈ support ((onAnswer qep Q w isDel ci? T pq' res).run st),
      SimStateInv K m r.2 := by
  intro r hr
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · simp only [onAnswer, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hInv
  · simp only [onAnswer, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hInv
  · dsimp only [onAnswer] at hr
    exact onAccept_preserves_inv (PQ := PQ) (Pt := Pt) (ℓ := ℓ) qep K m Q w isDel t i
      ((pm.map Prod.snd).getD default) ci? T pq' st hInv r hr

private theorem isQueryBoundP_congr {ι : Type} {G : OracleSpec ι} {α : Type}
    (oa : OracleComp G α) {P₁ P₂ : ι → Prop} [d₁ : DecidablePred P₁] [d₂ : DecidablePred P₂]
    (h : P₁ = P₂) (q : ℕ) :
    oa.IsQueryBoundP P₁ q ↔ oa.IsQueryBoundP P₂ q := by
  subst h
  rw [Subsingleton.elim d₁ d₂]

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem makesAtMostQueries_iff_isGameQuery {St Msg Coins C : Type}
    (oa : SM.Adversary St Msg Coins C) (q : ℕ) :
    SM.MakesAtMostQueries oa q ↔
      oa.IsQueryBoundP
        (isGameQuery (G := SM.spec St Msg Coins C)) q :=
  isQueryBoundP_congr oa (by funext x; cases x <;> simp [isGameQuery]) q

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
@[expose] def simStateCanon (s : SimState PQ Pt ℓ) : SimState PQ Pt ℓ :=
  { s with mir := canonComp s.mir }

omit [DecidableEq Pt] [Zero Pt] [SampleableType PQC] in
theorem simStateCanon_idem (s : SimState PQ Pt ℓ) :
    simStateCanon (simStateCanon s) = simStateCanon s := by
  simp [simStateCanon, canonComp_idem]

end EvalAgreement

/-! ## Static query bounds and total cost -/

section CostAndQueries

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)

local notation "S" => simSig PQ PQC Pt ℓ
local notation "OO" => simOps (ℓ := ℓ) P Dh encT decT
local notation "SIface" => simIface PQ PQC Pt ℓ

@[simp] theorem guardC_queries {Γ t} (s : Expr OO Γ simStateTy)
    (body : Comp OO SIface Γ (.prod (.opt t) simStateTy))
    (w : SM.SMTag → ℕ) (wU : UniformSamplerTag SimBaseSamp → ℕ) :
    (guardC (P := P) (Dh := Dh) (encT := encT) (decT := decT) s body).queries w wU =
      body.queries w wU := by
  simp [guardC, Comp.queries]

@[simp] theorem simDrawSendCoinsC_queries {Γ} (r : Expr OO Γ (.opt (.base .pqc))) :
    (simDrawSendCoinsC (P := P) (Dh := Dh) (encT := encT) (decT := decT) r).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  simp [simDrawSendCoinsC, Comp.queries]

@[simp] theorem simSendC_queries (qep : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (m₀ : Expr OO Γ (.base .plain)) (chal : Expr OO Γ (.opt (.base .plain)))
    (r : Expr OO Γ (.opt (.base .pqc))) :
    (simSendC P Dh encT decT qep s qParty m₀ chal r).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [simSendC, simSendPostCoinsC, simSendPostQueryC, Comp.queries]

@[simp] theorem fwdC_queries (K : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (c : Expr OO Γ (fig8CTy PQ PQC Pt ℓ)) :
    (fwdC (P := P) (Dh := Dh) (encT := encT) (decT := decT) K s qParty c).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [fwdC, Comp.queries]

@[simp] theorem simRecvNewChainNormalC_queries (K qep : ℕ) {Γ} :
    (simRecvNewChainNormalC (P := P) (Dh := Dh) (encT := encT) (decT := decT) (ℓ := ℓ)
      (Γ := Γ) K qep).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [simRecvNewChainNormalC, Comp.queries]

@[simp] theorem simRecvNewChainStopC_queries (K : ℕ) {Γ} :
    (simRecvNewChainStopC (P := P) (Dh := Dh) (encT := encT) (decT := decT) (ℓ := ℓ)
      (Γ := Γ) K).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [simRecvNewChainStopC, Comp.queries]

@[simp] theorem simRecvC_queries (K qep : ℕ) (k : Option ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool)
    (w : Expr OO Γ (.base .wire)) (isDel : Expr OO Γ .bool) :
    (simRecvC P Dh encT decT K qep k s qParty w isDel).queries
      (fun _ => 1) (fun _ => 0) =
      match k with | none => 1 | some _ => 2 := by
  cases k <;> simp [simRecvC, Comp.queries]

@[simp] theorem simCorrC_queries (K : ℕ) {Γ}
    (s : Expr OO Γ simStateTy) (qParty : Expr OO Γ .bool) :
    (simCorrC P Dh encT decT K s qParty).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [simCorrC, Comp.queries]

@[simp] theorem simHandleC_queries (K qep : ℕ) (k : Option ℕ) :
    (simHandleC (ℓ := ℓ) P Dh encT decT K qep k).queries (fun _ => 1) (fun _ => 0) =
      match k with | none => 1 | some _ => 2 := by
  cases k <;> simp [simHandleC, Comp.queries]

@[simp] theorem simInitC_queries :
    (simInitC (ℓ := ℓ) P Dh encT decT).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [simInitC, Comp.queries]

@[simp] theorem simFinishC_queries (k : Option ℕ) :
    (simFinishC (ℓ := ℓ) P Dh encT decT k).queries (fun _ => 1) (fun _ => 0) = 0 := by
  cases k <;> simp [simFinishC, Comp.queries]

@[simp] theorem simProg_totalQueries (K qep q : ℕ) :
    (simProg (ℓ := ℓ) P Dh encT decT K qep).totalQueries (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, simProg, simRunProg]

@[simp] theorem simInitC_cost :
    (simInitC (ℓ := ℓ) P Dh encT decT).cost = 66 := by
  simp [simInitC, initSimE, initChainAE, initSimMirE, ssMk, mMk, simIface, simParamIface,
    simParamSamplers, simBaseSampCost, simOps, simOpCost,
    Comp.cost, Expr.cost, Expr.v0, bits]

@[simp] theorem simFinishC_cost (k : Option ℕ) :
    (simFinishC (ℓ := ℓ) P Dh encT decT k).cost = 2 := by
  cases k <;>
    simp [simFinishC, simIface, simParamIface, simParamSamplers,
      Comp.cost, Expr.cost, Expr.v1]

end CostAndQueries

end CryptoGames.Ratchet.LibsignalSim

