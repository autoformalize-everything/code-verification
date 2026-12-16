/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.Notation
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core
import Computational.Proofs.ReductionDsl.SM.GameCosted

/-!
# Costed `redPRNGAuth` and `redPRNGPriv` Reductions

Defines the ACD19 `B2` reductions (`redPRNGAuthProg`, `redPRNGPrivProg`, and
`redPRNGAuthStage2Prog`) from Fig. 8 SM authenticity and privacy to PRF-PRNG security as
`ReductionDsl.CostedReduction` programs, with evaluation agreement, query bounds, and cost bounds.
-/

public section

open ReductionDsl OracleSpec OracleComp

namespace CryptoGames.SM.Construction

open Engine CKA PRFPRNG
open scoped Computational.Proofs.ReductionDsl.Notation

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E

/-! ## `PRNGState` representation and `hooksPRNGC` -/

@[expose, reducible] def prngHsTy : Ty S :=
  .tbl (.opt (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .k))))

@[expose] def prngHsEnc (s : PRNGState T RSt K) :
    (@prngHsTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  s.cache

@[expose, reducible] def prngVpTy : Ty S :=
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)

@[expose, reducible] def prngVpEnc (p : VP Γ T (Option RSt) SS RS) :
    (@prngVpTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (RSt := RSt)
    (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs) p

@[expose, reducible] def prngEsTy : Ty S :=
  esTy prngVpTy prngHsTy

section HooksPRNGC

variable {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "CG" => cGsTy prngVpTy
local notation "VPP" => VP Γ T (Option RSt) SS RS
local notation "CtxP" => Ctx Γ T (Option RSt) SS RS M E
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "withOps" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) $args*)
local macro "withAll" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "opE" o:term:max a:term:max : term => `(Expr.op (O := OO) $o $a)

@[expose] def prngProcessCorrC {Γ'} (ikOptE : Expr OO Γ' (.opt (.base .i))) :
    Comp OO II Γ' (.opt (.prod (.opt (.base .sig)) (.base .k))) :=
  rdsl do
    kOpt ← query (O := OO) (I := II) PRNGTag.process ikOptE
    match kOpt with
    | none => return none
    | some kOut =>
      σOpt ← query (O := OO) (I := II) PRNGTag.corr ()
      match σOpt with
      | none => return none
      | some σOut => return (some (some σOut, kOut))

@[expose] def rootPRNGC (mo : Mode) {Γ'} (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i))
    (σvE : Expr OO Γ' (.opt (.base .sig))) :
    Comp OO II Γ' (.opt (.prod (.opt (.base .sig)) (.base .k))) :=
  rdsl do
    (t0, ik0, σv0) ← return (tE, ikE, σvE)
    if nat mo.tStar < t0 then
      match σv0 with
      | none => return none
      | some σ =>
        let p := Expr.op (O := OO) CKAOp.prngUp (σ, ik0)
        return (some (some p.1, p.2))
    else if t0 == nat mo.tStar then
      if bool mo.tL.isSome && (t0 == nat mo.tH) then
        kOpt ← query (O := OO) (I := II) PRNGTag.challPrng none
        match kOpt with
        | none => return none
        | some kOut =>
          σOpt ← query (O := OO) (I := II) PRNGTag.corr ()
          match σOpt with
          | none => return none
          | some σOut => return (some (some σOut, kOut))
      else
        skOpt ← query (O := OO) (I := II) PRNGTag.challPrf ik0
        match skOpt with
        | none => return none
        | some (σOut, kOut) => return (some (some σOut, kOut))
    else if bool mo.tL.isSome && (t0 == nat mo.tH) then
      kOpt ← query (O := OO) (I := II) PRNGTag.process none
      match kOpt with
      | none => return none
      | some kOut => return (some (none, kOut))
    else if bool mo.tL.isSome && (t0 < nat mo.tH) then prngProcessCorrC (some ik0)
    else
      kOpt ← query (O := OO) (I := II) PRNGTag.process (some ik0)
      match kOpt with
      | none => return none
      | some kOut => return (some (none, kOut))

@[expose] def prngStartSendC (mo : Mode) {Γ'} (hE : Expr OO Γ' prngHsTy)
    (_ctxE : Expr OO Γ' (cGsTy prngVpTy)) (_pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σvE : Expr OO Γ' (.opt (.base .sig)))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) :
    Comp OO II Γ'
      (.prod (.opt (.prod (.base .γ) (.prod (.base .t) (.prod (.opt (.base .sig)) (.base .ss)))))
        prngHsTy) :=
  rdsl do
    (h0, t0, γ0, σv0, r0) ← return (hE, tE, γE, σvE, rE)
    coins ← match r0 with
      | none => sample (O := OO) (I := II) CKASamp.ccoins ()
      | some c => return c
    let cOut := Expr.op (O := OO) CKAOp.ckaSend (γ0, coins)
    stepOpt ← rootPRNGC mo t0 cOut.2.2 σv0
    match stepOpt with
    | none => return (none, h0)
    | some (σ', kVal) =>
      let tMsg := cOut.2.1
      let h1 := tset h0 t0 (some (tMsg, σ', kVal))
      let ss := Expr.op (O := OO) CKAOp.fsInitSender kVal
      return (some (cOut.1, tMsg, σ', ss), h1)

@[expose] def prngStartRecvC (mo : Mode) {Γ'} (hE : Expr OO Γ' prngHsTy)
    (_ctxE : Expr OO Γ' (cGsTy prngVpTy)) (_pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (_σvE : Expr OO Γ' (.opt (.base .sig)))
    (tnE : Expr OO Γ' (.base .t)) :
    Comp OO II Γ' (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs)))))
      prngHsTy) :=
  rdsl do
    (h0, t0, γ0, tn0) ← return (hE, tE, γE, tnE)
    let honest :=
      match tget h0 t0 with
      | none => none
      | some (tCached, entry) =>
        if Expr.op (O := OO) CKAOp.eqT (tCached, tn0) then some entry else none
    match honest with
    | none =>
      if bool mo.auth && (t0 == nat mo.tStar) then
        let kk := Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)
        skOpt ← query (O := OO) (I := II) PRNGTag.challPrf kk.2
        match skOpt with
        | none => return (none, h0)
        | some (σOut, kOut) =>
          let rs := Expr.op (O := OO) CKAOp.fsInitReceiver kOut
          return (some (some (kk.1, some σOut, rs)), h0)
      else return (some none, h0)
    | some (σc, kVal) =>
      let γ' := (Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)).1
      let rs := Expr.op (O := OO) CKAOp.fsInitReceiver kVal
      return (some (some (γ', σc, rs)), h0)

@[expose] def prngFsSendC {Γ'} (hE : Expr OO Γ' prngHsTy) (_ctxE : Expr OO Γ' (cGsTy prngVpTy))
    (_pE : Expr OO Γ' .bool) (_tE : Expr OO Γ' .nat) (ssE : Expr OO Γ' (.base .ss))
    (hdrE : Expr OO Γ' hdrTy) (mE : Expr OO Γ' (.base .msg))
    (_pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    Comp OO II Γ' (.prod (.opt (.prod (.base .ss) (.base .ct))) prngHsTy) :=
  rdsl do return (some (Expr.op (O := OO) CKAOp.fsSend (ssE, hdrE, mE)), hE)

@[expose] def prngFsRecvC (B : ℕ) {Γ'} (hE : Expr OO Γ' prngHsTy)
    (_ctxE : Expr OO Γ' (cGsTy prngVpTy)) (_pE : Expr OO Γ' .bool) (_tE : Expr OO Γ' .nat)
    (rsE : Expr OO Γ' (.base .rs)) (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct))
    (_recE : Expr OO Γ' (.opt cRecTy)) :
    Comp OO II Γ' (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) prngHsTy) :=
  rdsl do return (some (Expr.op (O := OO) (CKAOp.fsReceive B) (rsE, hdrE, eE)), hE)

@[expose] def prngCommitC {Γ'} (hE : Expr OO Γ' prngHsTy) (_ctxE : Expr OO Γ' (cGsTy prngVpTy))
    (_pE : Expr OO Γ' .bool) (_oldE newE : Expr OO Γ' prngVpTy) :
    Comp OO II Γ' (.prod (.opt prngVpTy) prngHsTy) :=
  rdsl do return (some newE, hE)

@[expose] def prngRevealC {Γ'} (hE : Expr OO Γ' prngHsTy) (_ctxE : Expr OO Γ' (cGsTy prngVpTy))
    (_pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' prngVpTy) :
    Comp OO II Γ' (.prod (.opt psTy) prngHsTy) :=
  rdsl do
    (h0, vp0) ← return (hE, vpE)
    match vpRoot vp0 with
    | none => return (none, h0)
    | some σ => return (some (realPartyE vp0 (vpΓ vp0) σ (vpVS vp0) (vpVR vp0)), h0)

@[expose] def hooksPRNGC (B : ℕ) (mo : Mode) :
    HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) prngHsTy where
  startSend := prngStartSendC mo
  startRecv := prngStartRecvC mo
  fsSend := prngFsSendC
  fsRecv := prngFsRecvC B
  commit := prngCommitC
  reveal := prngRevealC

/-! ## Hook-level evaluation agreement -/

@[simp] theorem query_process_eval {Γ'} (ikOptE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II _ PRNGTag.process ikOptE).eval ρ =
      PRFPRNG.processQuery (State := RSt) (Output := K) (ikOptE.eval ρ) := rfl

@[simp] theorem query_challPrng_eval {Γ'} (ikOptE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II _ PRNGTag.challPrng ikOptE).eval ρ =
      PRFPRNG.challPrngQuery (State := RSt) (Output := K) (ikOptE.eval ρ) := rfl

@[simp] theorem query_challPrf_eval {Γ'} (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II _ PRNGTag.challPrf ikE).eval ρ =
      PRFPRNG.challPrfQuery (State := RSt) (Output := K) (ikE.eval ρ) := rfl

@[simp] theorem query_prngCorr_eval {Γ'} (uE : Expr OO Γ' .unit) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II _ PRNGTag.corr uE).eval ρ =
      PRFPRNG.corrQuery (State := RSt) (Input := I) (Output := K) := rfl

private theorem prngProcessCorrC_eval {Γ'} (ikOptE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ')
    (ikOpt : Option I) (hik : ikOptE.eval ρ = ikOpt) (h : PRNGState T RSt K) :
    ((processCorr (T := T) (Sig := RSt) (K := K) ikOpt).run h) =
      (fun ans => (ans, h)) <$> (withSmps prngProcessCorrC ikOptE).eval ρ := by
  unfold processCorr prngProcessCorrC liftP
  simp only [eval_bind, query_process_eval, hik, StateT.run_bind, StateT.run_lift,
    bind_assoc, pure_bind, map_bind]
  refine bind_congr fun k? => ?_
  rcases k? with _ | k
  · simp [Comp.eval, StateT.run_pure, Expr.eval, Expr.v0]
  · simp only [eval_caseOpt, Expr.eval, Expr.v0, Env.get_cons_zero, eval_bind,
      query_prngCorr_eval, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    refine bind_congr fun σ? => ?_
    rcases σ? with _ | σ' <;> simp [Comp.eval, StateT.run_pure, Expr.eval, Expr.v2]

private theorem rootPRNGC_eval (prng : PRFPRNG KR RSt I K) (hPrngUp : prngUp = prng.up)
    (mo : Mode) {Γ'} (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (ρ : Env Γ') (h : PRNGState T RSt K) :
    ((rootPRNG (T := T) prng mo (tE.eval ρ) (ikE.eval ρ) (σvE.eval ρ)).run h) =
      (fun ans => (ans, h)) <$> (withSmps rootPRNGC mo tE ikE σvE).eval ρ := by
  unfold rootPRNG rootPRNGC; rw [eval_bind_ret]
  set t := tE.eval ρ; set Ik := ikE.eval ρ; set σv := σvE.eval ρ
  rw [show (Expr.pair tE (.pair ikE σvE)).eval ρ = (t, Ik, σv) from rfl]
  set ρ₁ := Env.cons (t := (.prod .nat (.prod (.base .i) (.opt (.base .sig))) : Ty S)) (t, Ik, σv) ρ
  rw [eval_ite, show (Expr.lt (.nat mo.tStar) (.fst (Expr.v0 (O := OO)))).eval ρ₁ =
    decide (mo.tStar < t) from rfl]
  by_cases hgt : mo.tStar < t
  · simp only [hgt, decide_true, ↓reduceIte]
    rcases σv with _ | σ <;>
      simp [ρ₁, Comp.eval, StateT.run_pure, hPrngUp, Expr.eval, Expr.v0, Expr.v1]
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [eval_ite, show (Expr.eqN (.fst (Expr.v0 (O := OO))) (.nat mo.tStar)).eval ρ₁ =
      decide (t = mo.tStar) from rfl]
    by_cases hts : t = mo.tStar
    · simp only [hts, decide_true, ↓reduceIte, eval_ite,
        show (Expr.and (.bool mo.tL.isSome) (.eqN (.fst (Expr.v0 (O := OO))) (.nat mo.tH))).eval ρ₁ =
          (mo.tL.isSome && decide (mo.tStar = mo.tH)) from by simp [ρ₁, hts, Expr.eval, Expr.v0]]
      by_cases htH : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · simp only [htH, ↓reduceIte, eval_bind, query_challPrng_eval,
          liftP, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun k? => ?_
        rcases k? with _ | k
        · simp [Comp.eval, StateT.run_pure, Expr.eval, Expr.v0]
        · simp only [eval_caseOpt, Expr.eval, Expr.v0, Env.get_cons_zero, eval_bind,
            query_prngCorr_eval, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun σ? => ?_
          rcases σ? with _ | σ' <;> simp [Comp.eval, StateT.run_pure, Expr.eval, Expr.v2]
      · simp only [htH, Bool.false_eq_true, ↓reduceIte, eval_bind, query_challPrf_eval,
          liftP, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
          show (Expr.fst (.snd (Expr.v0 (O := OO)))).eval ρ₁ = Ik from rfl]
        refine bind_congr fun ans => ?_
        rcases ans with _ | ⟨σ', k⟩ <;> simp [ρ₁, Comp.eval, StateT.run_pure, Expr.eval, Expr.v0]
    · simp only [hts, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ite,
        show (Expr.and (.bool mo.tL.isSome) (.eqN (.fst (Expr.v0 (O := OO))) (.nat mo.tH))).eval ρ₁ =
          (mo.tL.isSome && decide (t = mo.tH)) from rfl]
      by_cases htH : (mo.tL.isSome && decide (t = mo.tH)) = true
      · simp only [htH, ↓reduceIte, eval_bind, query_process_eval,
          liftP, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
          show (Expr.none (O := OO) (t := .base .i)).eval ρ₁ = none from rfl]
        refine bind_congr fun k? => ?_
        rcases k? with _ | k <;> simp [Comp.eval, StateT.run_pure, Expr.eval, Expr.v0]
      · simp only [htH, Bool.false_eq_true, ↓reduceIte,
          show (Expr.and (.bool mo.tL.isSome) (.lt (.fst (Expr.v0 (O := OO))) (.nat mo.tH))).eval ρ₁ =
            (mo.tL.isSome && decide (t < mo.tH)) from rfl]
        by_cases hltH : (mo.tL.isSome && decide (t < mo.tH)) = true
        · simp only [hltH, ↓reduceIte]
          exact prngProcessCorrC_eval (.some (.fst (.snd .v0))) ρ₁ (some Ik) rfl h
        · simp only [hltH, Bool.false_eq_true, ↓reduceIte, eval_bind, query_process_eval,
            liftP, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
            show (Expr.some (.fst (.snd (Expr.v0 (O := OO))))).eval ρ₁ = some Ik from rfl]
          refine bind_congr fun k? => ?_
          rcases k? with _ | k <;> simp [ρ₁, Comp.eval, StateT.run_pure, Expr.eval, Expr.v0]

section HookEval
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)

private theorem prngStartSendC_eval [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (hSend : ckaSend = cka.send) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (mo : Mode) {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σvE : Ex Γ' (.opt (.base .sig))) (rE : Ex Γ' (.opt (.base .ccoins))) (ρ : Env Γ')
    (h : PRNGState T RSt K) (ctx : CtxP) (P : Party) (hh : hE.eval ρ = prngHsEnc h) :
    (withSmps prngStartSendC mo hE ctxE pE tE γE σvE rE).eval ρ =
      Prod.map id prngHsEnc <$>
        ((hooksPRNG cka prng fs mo).startSend ctx P (tE.eval ρ) (γE.eval ρ) (σvE.eval ρ) (rE.eval ρ)).run h := by
  dsimp only [prngStartSendC, hooksPRNG]; rw [eval_bind_ret]
  set t := tE.eval ρ; set γ := γE.eval ρ; set σv := σvE.eval ρ; set r := rE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair γE (.pair σvE rE)))).eval ρ = (prngHsEnc h, t, γ, σv, r) by
    simp [Expr.eval, hh, t, γ, σv, r]]
  set ρ₁ := Env.cons (t := (.prod prngHsTy (.prod .nat (.prod (.base .γ)
    (.prod (.opt (.base .sig)) (.opt (.base .ccoins))))) : Ty S)) (prngHsEnc h, t, γ, σv, r) ρ
  rw [eval_bind, eval_caseOpt, show (Expr.snd (.snd (.snd (.snd (Expr.v0 (O := OO)))))).eval ρ₁ = r from rfl]
  rcases r with _ | c <;>
  (dsimp only; first
    | (have hSamp : (@Comp.sample _ _ _ OO II _ CKASamp.ccoins .unit).eval ρ₁ = sampleT CCoins := by
         simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, hSampCCoins, sampleT]
         exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ CCoins)
       rw [hSamp, StateT.run_bind, StateT.run_lift, bind_assoc, map_bind]
       simp only [pure_bind]; refine bind_congr fun coins => ?_)
    | (rw [eval_ret, show (Expr.v0 (O := OO)).eval (Env.cons (t := (.base .ccoins : Ty S)) c ρ₁) = c from rfl,
         StateT.run_bind, StateT.run_pure, map_bind, pure_bind, pure_bind]; generalize c = coins)) <;>
  ( set ρ₂ := Env.cons (t := (.base .ccoins : Ty S)) coins ρ₁; rw [eval_bind]
    have hRoot := withSmps rootPRNGC_eval prng hPrngUp mo (.fst (.snd .v1))
      (.snd (.snd (opE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0)))) (.fst (.snd (.snd (.snd .v1)))) ρ₂ h
    have hIk : (Expr.snd (.snd (opE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0)))).eval ρ₂ = (cka.send γ coins).2.2 := by
      simp [ρ₂, ρ₁, hSend, Expr.eval, Expr.v0, Expr.v1]
    rw [show (Expr.fst (.snd (Expr.v1 (O := OO)))).eval ρ₂ = t from rfl, hIk,
      show (Expr.fst (.snd (.snd (.snd (Expr.v1 (O := OO)))))).eval ρ₂ = σv from rfl] at hRoot
    rw [StateT.run_bind, map_bind, hRoot, bind_map_left]; refine bind_congr fun step => ?_
    rcases step with _ | ⟨σ', k⟩
    · simp [ρ₂, ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2]
    · simp only [eval_caseOpt, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]
      simp [ρ₂, ρ₁, hSend, hFsInitS, prngHsEnc, Expr.eval, Expr.v0, Expr.v2, Expr.v3]; funext j; simp [Function.update])

private theorem prngStartRecvC_eval [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (hRecv : ckaReceive = cka.receive) (hFsInitR : fsInitReceiver = fs.initReceiver) (heqT : eqT = (· == ·))
    (mo : Mode) {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σvE : Ex Γ' (.opt (.base .sig))) (tnE : Ex Γ' (.base .t)) (ρ : Env Γ')
    (h : PRNGState T RSt K) (ctx : CtxP) (P : Party) (hh : hE.eval ρ = prngHsEnc h) :
    (withSmps prngStartRecvC mo hE ctxE pE tE γE σvE tnE).eval ρ =
      Prod.map id prngHsEnc <$>
        ((hooksPRNG cka prng fs mo).startRecv ctx P (tE.eval ρ) (γE.eval ρ) (σvE.eval ρ) (tnE.eval ρ)).run h := by
  dsimp only [prngStartRecvC, hooksPRNG]; rw [eval_bind_ret]
  set t := tE.eval ρ; set γ := γE.eval ρ; set Tn := tnE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair γE tnE))).eval ρ = (prngHsEnc h, t, γ, Tn) by simp [Expr.eval, hh, t, γ, Tn]]
  set ρ₁ := Env.cons (t := (.prod prngHsTy (.prod .nat (.prod (.base .γ) (.base .t))) : Ty S)) (prngHsEnc h, t, γ, Tn) ρ
  rw [eval_caseOpt]
  have hHonest :
      (Expr.caseOpt (.tget (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))) .none
        (.ite (opE CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd .v1))))) (.some (.snd .v0)) .none)).eval ρ₁ =
      (match h.cache t with | some (Tc, σc, k) => if Tc = Tn then some (σc, k) else none | none => none) := by
    simp only [ρ₁, prngHsEnc, heqT, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, BEq.beq]
    rcases h.cache t with _ | ⟨Tc, σc, k⟩
    · rfl
    · by_cases hEq : Tc = Tn <;> simp [hEq]
  rw [hHonest]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  (rcases h.cache t with _ | ⟨Tc, σc, k⟩ <;>
   try (by_cases hEq : Tc = Tn <;>
     (simp only [hEq, ↓reduceIte];
      try (simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, hRecv, hFsInitR, Expr.eval, Expr.v0, Expr.v1]; done)))) <;>
  ( rw [eval_ite, show (Expr.and (.bool mo.auth) (.eqN (.fst (.snd (Expr.v0 (O := OO)))) (.nat mo.tStar))).eval ρ₁ =
      (mo.auth && decide (t = mo.tStar)) from rfl]
    by_cases hAuth : (mo.auth && decide (t = mo.tStar)) = true
    · simp only [hAuth, ↓reduceIte, eval_bind, query_challPrf_eval, liftP, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      rw [show (Expr.snd (opE CKAOp.ckaReceive (.pair (.fst (.snd (.snd (Expr.v0 (O := OO))))) (.snd (.snd (.snd .v0)))))).eval ρ₁ =
        (cka.receive γ Tn).2 by simp [ρ₁, hRecv, Expr.eval, Expr.v0]]
      refine bind_congr fun ans => ?_
      rcases ans with _ | ⟨σ', k'⟩ <;> simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, hRecv, hFsInitR, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    · simp [hAuth, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, ρ₁])

private theorem prngRevealC_eval [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (mo : Mode) {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (vpE : Ex Γ' prngVpTy)
    (ρ : Env Γ') (h : PRNGState T RSt K) (ctx : CtxP) (P : Party) (vp : VPP)
    (hh : hE.eval ρ = prngHsEnc h) (hvp : vpE.eval ρ = prngVpEnc vp) :
    (withSmps prngRevealC hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) prngHsEnc <$> ((hooksPRNG cka prng fs mo).reveal ctx P vp).run h := by
  dsimp only [prngRevealC, hooksPRNG]
  rw [eval_bind_ret, show (Expr.pair hE vpE).eval ρ = (prngHsEnc h, prngVpEnc vp) by simp [Expr.eval, hh, hvp]]
  set ρ₁ := Env.cons (t := (.prod prngHsTy prngVpTy : Ty S)) (prngHsEnc h, prngVpEnc vp) ρ
  rw [eval_caseOpt, show (vpRoot (.snd (Expr.v0 (O := OO)))).eval ρ₁ = vp.root from rfl]
  rcases vp.root with _ | σ
  · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [StateT.run_pure, map_pure, Prod.map, Option.map_some]
    set ρ₂ := Env.cons (t := (.base .sig : Ty S)) σ ρ₁; change (Comp.ret _).eval ρ₂ = _
    simp only [eval_ret, pair_eval, some_eval, realPartyE_eval (O' := OO)
      (.snd .v1) (vpΓ (.snd .v1)) .v0 (vpVS (.snd .v1)) (vpVR (.snd .v1)) ρ₂ vp rfl]; rfl

end HookEval

/-! ## Costed initialization and reduction programs -/

@[expose] def abortedParties (γA γB : Γ) :
    VP Γ T (Option RSt) SS RS × VP Γ T (Option RSt) SS RS :=
  ({ id := .A, root := none, vS := none, vR := fun _ => none, γ := γA, curCkaMsg := none, tcur := 0 },
   { id := .B, root := none, vS := none, vR := fun _ => none, γ := γB, curCkaMsg := none, tcur := 0 })

@[expose] def abortedPartiesE {Γ'} (γAE γBE : Expr OO Γ' (.base .γ)) :
    Expr OO Γ' (.prod prngVpTy prngVpTy) :=
  rdslExpr =>
    (vpMk (bool (partyEnc .A)) none none (tconst none) γAE none 0,
     vpMk (bool (partyEnc .B)) none none (tconst none) γBE none 0)

@[simp] theorem abortedPartiesE_eval {Γ'} (γAE γBE : Expr OO Γ' (.base .γ)) (ρ : Env Γ') :
    (abortedPartiesE γAE γBE).eval ρ =
      Prod.map prngVpEnc prngVpEnc
        (abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS)
          (γAE.eval ρ) (γBE.eval ρ)) := by
  simp [abortedPartiesE, abortedParties, vpMk, prngVpEnc, vpTblEnc, vpEnc, Prod.map, Expr.eval]

@[expose] def initPRNGRaw [SampleableType KC]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (mo : Mode) (b : Bool) :
    PRFPRNG.AdversaryComp RSt I K
      (EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGState T RSt K)) := do
  let kc ← sampleT KC
  let (step, h₀) ← (rootPRNG prng mo 0 lam none).run {}
  match step with
  | none =>
    let (vA, vB) := abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS)
      (cka.initA kc) (cka.initB kc)
    pure { g := { st := fun | .A => vA | .B => vB, b := b }, h := h₀, abort := true }
  | some (σv, k) =>
    let (vA, vB) := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv
      (fs.initSender k) (fs.initReceiver k)
    pure { g := { st := fun | .A => vA | .B => vB, b := b }, h := h₀, abort := false }

@[expose] def initPRNGEStateC (mo : Mode) {Γ'} (bE : Expr OO Γ' .bool) : Comp OO II Γ' prngEsTy :=
  rdsl do
    b0 ← return bE
    kc ← sample (O := OO) (I := II) CKASamp.kc ()
    stepOpt ← rootPRNGC mo 0 (Expr.op (O := OO) CKAOp.lamI ()) none
    match stepOpt with
    | none =>
      let parties :=
        abortedPartiesE
          (Expr.op (O := OO) CKAOp.ckaInitA kc)
          (Expr.op (O := OO) CKAOp.ckaInitB kc)
      let g0 := cGsInitE parties.1 parties.2 b0
      return (esMk g0 (tconst none) true)
    | some (σv, kVal) =>
      let parties :=
        mkPartiesE
          (Expr.op (O := OO) CKAOp.ckaInitA kc)
          (Expr.op (O := OO) CKAOp.ckaInitB kc) σv
          (Expr.op (O := OO) CKAOp.fsInitSender kVal)
          (Expr.op (O := OO) CKAOp.fsInitReceiver kVal)
      let g0 := cGsInitE parties.1 parties.2 b0
      return (esMk g0 (tconst none) false)

theorem initPRNGEStateC_eval [SampleableType KC]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hPrngUp : prngUp = prng.up) (hFsInitS : fsInitSender = fs.initSender)
    (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (mo : Mode) {Γ'} (bE : Expr OO Γ' .bool) (ρ : Env Γ') :
    (withAll initPRNGEStateC mo bE).eval ρ =
      esEnc prngVpEnc prngHsEnc <$> initPRNGRaw cka prng fs lam mo (bE.eval ρ) := by
  unfold initPRNGEStateC initPRNGRaw; rw [eval_bind_ret]
  set b := bE.eval ρ; set ρ₁ := Env.cons (t := (.bool : Ty S)) b ρ
  rw [eval_bind, map_bind, show (@Comp.sample _ _ _ OO II _ CKASamp.kc .unit).eval ρ₁ =
    sampleT KC from by
      simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, hSampKC, sampleT]
      exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ KC)]
  refine bind_congr fun kc => ?_
  set ρ₂ := Env.cons (t := (.base .kc : Ty S)) kc ρ₁
  rw [eval_bind, map_bind]
  have hRoot := (withSmps rootPRNGC_eval prng hPrngUp mo (.nat 0)
    (Expr.op (O := OO) CKAOp.lamI .unit) .none ρ₂ ({} : PRNGState T RSt K))
  simp only [Expr.eval] at hRoot; rw [hRoot, bind_map_left]
  refine bind_congr fun step => ?_
  rcases step with _ | ⟨σv, k⟩
  · simp only [eval_caseOpt, map_pure]
    set ρ₃ := Env.cons (t := (.opt (.prod (.opt (.base .sig)) (.base .k)) : Ty S)) none ρ₂
    change (Comp.ret _).eval ρ₃ = _; rw [eval_ret]
    set abPE := abortedPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v1)
      (Expr.op (O := OO) CKAOp.ckaInitB .v1)
    set pAB := abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS)
      (cka.initA kc) (cka.initB kc)
    have hAbP' : abPE.eval ρ₃ = (prngVpEnc pAB.1, prngVpEnc pAB.2) := by
      simp [abPE, ρ₃, ρ₂, ρ₁, hInitA, hInitB, pAB, Prod.map, Expr.eval, Expr.v1]
    have hGs := cGsInitE_eval prngVpEnc (O' := OO) (.fst abPE) (.snd abPE) .v2 ρ₃ pAB.1 pAB.2
      (by simp [Expr.eval, hAbP']) (by simp [Expr.eval, hAbP'])
    simp only [esMk, pair_eval, hGs]; rfl
  · simp only [eval_caseOpt, map_pure]
    set ρ₃ := Env.cons (t := (.prod (.opt (.base .sig)) (.base .k) : Ty S)) (σv, k)
      (Env.cons (t := (.opt (.prod (.opt (.base .sig)) (.base .k)) : Ty S)) (some (σv, k)) ρ₂)
    change (Comp.ret _).eval ρ₃ = _; rw [eval_ret]
    set mkPE := mkPartiesE (O' := OO) (Expr.op (O := OO) CKAOp.ckaInitA .v2)
      (Expr.op (O := OO) CKAOp.ckaInitB .v2) (.fst .v0)
      (Expr.op (O := OO) CKAOp.fsInitSender (.snd .v0))
      (Expr.op (O := OO) CKAOp.fsInitReceiver (.snd .v0))
    set pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv
      (fs.initSender k) (fs.initReceiver k)
    have hMkP' : mkPE.eval ρ₃ = (prngVpEnc pAB.1, prngVpEnc pAB.2) := by
      simpa [mkPE, ρ₃, ρ₂, ρ₁, hInitA, hInitB, hFsInitS, hFsInitR, pAB, Prod.map,
        Expr.eval, Expr.v0, Expr.v2] using
        mkPartiesE_eval (O' := OO) (Expr.op (O := OO) CKAOp.ckaInitA .v2)
          (Expr.op (O := OO) CKAOp.ckaInitB .v2) (.fst .v0)
          (Expr.op (O := OO) CKAOp.fsInitSender (.snd .v0))
          (Expr.op (O := OO) CKAOp.fsInitReceiver (.snd .v0)) ρ₃
    have hGs := cGsInitE_eval prngVpEnc (O' := OO) (.fst mkPE) (.snd mkPE) .v3 ρ₃ pAB.1 pAB.2
      (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
    simp only [esMk, pair_eval, hGs]; rfl

theorem SMEngineInv.aborted {γA γB : Γ} (b : Bool) {L B : ℕ}
    (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    SMEngineInv L B B
      ({ st := fun
           | .A => (abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS) γA γB).1
           | .B => (abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS) γA γB).2
         b := b } : Ctx Γ T (Option RSt) SS RS M E) :=
  SMEngineInv.init _ b hB1 hBB

theorem initPRNGRaw_inv [SampleableType KC]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (mo : Mode) (b : Bool)
    {L B qAdv : ℕ} (hqB : qAdv ≤ B) (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    ∀ es₀ ∈ support (initPRNGRaw cka prng fs lam mo b),
      SMEngineInv L B qAdv es₀.g ∧ es₀.g.b = b := by
  intro es₀ hmem
  unfold initPRNGRaw at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨kc, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨step, h₀⟩, _, hmem⟩ := hmem
  rcases step with _ | ⟨σv, k⟩ <;>
    (simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem)
  · exact ⟨(SMEngineInv.aborted b hB1 hBB).mono hqB, rfl⟩
  · exact ⟨(SMEngineInv.init _ b hB1 hBB).mono hqB, rfl⟩

/-- Costed `redPRNGAuth` reduction (`B2` for authenticity, ACD19 Lemma 10). -/
@[expose] def redPRNGAuthProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := prngEsTy
  init := rdsl [_] do
    es ← initPRNGEStateC (raw ⟨true, tL, t⟩) false
    return ((), es)
  handle := rdsl [es, q] do
    implEC (raw (hooksPRNGC B ⟨true, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) es q
  finish := rdsl [es, _] do
    return (authOutE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) es)

/-- Costed `redPRNGPriv` reduction (`B2` for privacy, ACD19 Lemma 14). -/
@[expose] def redPRNGPrivProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := prngEsTy
  init := rdsl [_] do
    b ← sample (O := OO) (I := II) CKASamp.bit ()
    es ← initPRNGEStateC (raw ⟨false, tL, t⟩) b
    return ((), es)
  handle := rdsl [es, q] do
    implEC (raw (hooksPRNGC B ⟨false, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨false, tL, t⟩)) (raw (⟨false, tL, t⟩ : Mode).policy) es q
  finish := rdsl [es, guess] do
    privOutC L (raw (2 + Δcka)) (raw (⟨false, tL, t⟩ : Mode).policy)
      (raw (fun {Γ''} => rdsl do sample (O := OO) (I := II) (Γ := Γ'') CKASamp.bit ()))
      (cGsB (esG es)) guess es

@[expose] def prngStartRecvMainC {Γ'}
    (hE : Expr OO Γ' prngHsTy)
    (_ctxE : Expr OO Γ' (cGsTy prngVpTy))
    (_pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ))
    (_σvE : Expr OO Γ' (.opt (.base .sig)))
    (tnE : Expr OO Γ' (.base .t)) :
    Comp OO II Γ'
      (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs)))))
        prngHsTy) :=
  rdsl do
    (h0, t0, γ0, tn0) ← return (hE, tE, γE, tnE)
    let honest :=
      match tget h0 t0 with
      | none => none
      | some (tCached, entry) =>
        if Expr.op (O := OO) CKAOp.eqT (tCached, tn0) then some entry else none
    match honest with
    | none => return (some none, h0)
    | some (σc, kVal) =>
      let γ' := (Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)).1
      let rs := Expr.op (O := OO) CKAOp.fsInitReceiver kVal
      return (some (some (γ', σc, rs)), h0)

@[expose] def hooksPRNGMainC (B : ℕ) (mo : Mode) :
    HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) prngHsTy where
  startSend := prngStartSendC mo
  startRecv := prngStartRecvMainC
  fsSend := prngFsSendC
  fsRecv := prngFsRecvC B
  commit := prngCommitC
  reveal := prngRevealC

@[expose] def isHonestHdrPRNGE {Γ'} (hE : Expr OO Γ' prngHsTy) (hdrE : Expr OO Γ' hdrTy) : Expr OO Γ' .bool :=
  rdslExpr =>
    letE (hE, hdrE) fun (h0, hdr0) =>
      match tget h0 hdr0.1 with
      | none => false
      | some (tCached, _) =>
        match hdr0.2 with
        | none => false
        | some tn0 => Expr.op (O := OO) CKAOp.eqT (tCached, tn0)

@[expose, reducible] def prngStage2EsTy : Ty S := .prod prngEsTy .bool

/-- Stage-2 coin-averaged (`main` / `forgedHdr`) `redPRNGAuth` reduction at `(tL, t)`. -/
@[expose] def redPRNGAuthStage2Prog (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := prngStage2EsTy
  init := rdsl [_] do
    forgedMode ← sample (O := OO) (I := II) CKASamp.bit ()
    es ← initPRNGEStateC (raw ⟨true, tL, t⟩) false
    return ((), (es, forgedMode))
  handle := rdsl [st, q] do
    (es0, forgedMode, q0) ← return (st.1, st.2, q)
    if forgedMode then
      let wasWin := cGsWin (esG es0)
      (out, es') ← implEC (raw (hooksPRNGC B ⟨true, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
        (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) es0 q0
      let suppressHonestWin :=
        match q0 with
        | .inl qL =>
          match qL with
          | .inl _ => false
          | .inr x => isHonestHdrPRNGE (esH es0) x.2.1
        | .inr _ => false
      let esFinal :=
        if !wasWin && cGsWin (esG es') && suppressHonestWin then
          esSetG es' (cGsSetWin (esG es') false)
        else es'
      return (out, (esFinal, forgedMode))
    else
      (out, es') ← implEC (raw (hooksPRNGMainC B ⟨true, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
        (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) es0 q0
      return (out, (es', forgedMode))
  finish := rdsl [st, _] do
    return (authOutE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) st.1)

/-! ## Evaluation bridge theorems -/

private theorem simulateQ_liftM_unif {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St α : Type}
    (impl : QueryImpl tspec (StateT St ProbComp)) (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (liftM mx : TComp tspec α) = StateT.lift mx := by
  ext st
  change (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
    (liftM mx : TComp tspec α)).run st = (mx >>= fun a => pure (a, st))
  rw [← liftComp_eq_liftM]
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t) : TComp tspec _) =
        (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) : TComp tspec _) := rfl
    have hrun :
        ((liftM ((QueryImpl.liftTarget (StateT St ProbComp)
          (QueryImpl.ofLift unifSpec ProbComp) + impl) (.inl t)) :
          StateT St ProbComp (unifSpec.Range t))).run st =
        ((liftM (OracleSpec.query t) : ProbComp _) >>= fun u => pure (u, st)) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rw [hrun]; simp only [bind_assoc, pure_bind, ih]

theorem simulateQ_sampleT_run_prng {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St α : Type}
    [SampleableType α] (impl : QueryImpl tspec (StateT St ProbComp)) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (sampleT α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  unfold sampleT; rw [simulateQ_liftM_unif]; rfl

theorem rootPRNG_zero_support_some [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (mo : Mode) (lam : I) (kr : KR) (b_prng : Bool)
    (step : Option (Option RSt × K)) (h₀ : PRNGState T RSt K) (sp : PRFPRNG.GameState RSt I K)
    (hmem : ((step, h₀), sp) ∈ support
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (PRFPRNG.GameState RSt I K) ProbComp) + PRFPRNG.oracleImpl prng)
        ((rootPRNG (T := T) prng mo 0 lam none).run {})).run
        { σ := prng.init kr, b := b_prng })) :
    ∃ σv k, step = some (σv, k) ∧ h₀ = {} := by
  unfold rootPRNG processCorr liftP at hmem
  have h0_tH : mo.tL.isSome = true → 0 ≠ mo.tH ∧ 0 < mo.tH := by
    intro hSome; rcases htL : mo.tL with _ | l
    · simp [htL] at hSome
    · simp [Mode.tH, healEpoch, htL]
  simp only [Nat.not_lt_zero, ↓reduceIte] at hmem
  by_cases hts : 0 = mo.tStar
  · have hcond' : (mo.tL.isSome && decide (0 = mo.tH)) = false := by
      cases hs : mo.tL.isSome
      · rfl
      · simp [(h0_tH hs).1]
    simp only [show (0 = mo.tStar) ↔ True by simp [hts], hcond', Bool.false_eq_true, ↓reduceIte] at hmem
    cases b_prng <;>
      simp [PRFPRNG.challPrfQuery, PRFPRNG.oracleImpl, PRFPRNG.challPrfImpl, List.lookup,
        StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set, StateT.run_lift,
        StateT.run_modify, StateT.run_monadLift, monadLift_self,
        simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc] at hmem
    · rcases hmem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨_, _, rfl, rfl⟩
    · rcases hmem with ⟨_, ⟨rfl, rfl⟩, _⟩; exact ⟨_, _, rfl, rfl⟩
  · simp only [hts, ↓reduceIte] at hmem
    by_cases hs : mo.tL.isSome = true
    · have ⟨hne, hlt⟩ := h0_tH hs
      simp only [hs, hne, hlt, decide_false, decide_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hmem
      simp [PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl,
        PRFPRNG.corrImpl, PRFPRNG.samIfNec, StateT.run_bind, StateT.run_pure, StateT.run_lift,
        StateT.run_get, StateT.run_set, simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc] at hmem
      rcases hmem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨_, _, rfl, rfl⟩
    · simp only [hs, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hmem
      simp [PRFPRNG.processQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.samIfNec,
        StateT.run_bind, StateT.run_pure, StateT.run_lift, StateT.run_get, StateT.run_set,
        simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc] at hmem
      rcases hmem with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨_, _, rfl, rfl⟩

/-! ## Query and cost bounds -/

section PRNGQueries
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)

@[simp] theorem prngProcessCorrC_queries {Γ'} (ikOptE : Ex Γ' (.opt (.base .i))) :
    (withSmps prngProcessCorrC ikOptE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [prngProcessCorrC, Comp.queries]

@[simp] theorem rootPRNGC_queries (mo : Mode) {Γ'} (tE : Ex Γ' .nat) (ikE : Ex Γ' (.base .i)) (σvE : Ex Γ' (.opt (.base .sig))) :
    (withSmps rootPRNGC mo tE ikE σvE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [rootPRNGC, Comp.queries]

@[simp] theorem prngStartSendC_queries (mo : Mode) {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σvE : Ex Γ' (.opt (.base .sig))) (rE : Ex Γ' (.opt (.base .ccoins))) :
    (withSmps prngStartSendC mo hE ctxE pE tE γE σvE rE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [prngStartSendC, Comp.queries]

@[simp] theorem prngStartRecvC_queries (mo : Mode) {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σvE : Ex Γ' (.opt (.base .sig))) (tnE : Ex Γ' (.base .t)) :
    (withSmps prngStartRecvC mo hE ctxE pE tE γE σvE tnE).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [prngStartRecvC, Comp.queries]

@[simp] theorem prngFsSendC_queries {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (ssE : Ex Γ' (.base .ss)) (hdrE : Ex Γ' hdrTy) (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps prngFsSendC hE ctxE pE tE ssE hdrE mE pairE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [prngFsSendC, Comp.queries]

@[simp] theorem prngFsRecvC_queries (B : ℕ) {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsE : Ex Γ' (.base .rs)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps prngFsRecvC B hE ctxE pE tE rsE hdrE eE recE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [prngFsRecvC, Comp.queries]

@[simp] theorem prngCommitC_queries {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (oldE newE : Ex Γ' prngVpTy) :
    (withSmps prngCommitC hE ctxE pE oldE newE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [prngCommitC, Comp.queries]

@[simp] theorem prngRevealC_queries {Γ'} (hE : Ex Γ' prngHsTy) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (vpE : Ex Γ' prngVpTy) :
    (withSmps prngRevealC hE ctxE pE vpE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [prngRevealC, Comp.queries]

@[simp] theorem implEC_hooksPRNGC_queries (L B Δcka qep maxSkip : ℕ) (mo : Mode) {Γ'}
    (es : Ex Γ' prngEsTy) (q : Ex Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implEC (withSmps hooksPRNGC B mo) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo) mo.policy es q).queries
      (fun _ => 1) (fun _ => 0) = 2 := by
  simp [implEC, transmitEC, challEC, deliverEC, injectEC, corrEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksPRNGC, Comp.queries]

@[simp] theorem initPRNGEStateC_queries (mo : Mode) {Γ'} (bE : Ex Γ' .bool) :
    (withSmps initPRNGEStateC mo bE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [initPRNGEStateC, Comp.queries]

@[simp] theorem redPRNGAuthProg_totalQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redPRNGAuthProg L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
  simp [CostedReduction.totalQueries, redPRNGAuthProg, Comp.queries]

@[simp] theorem redPRNGPrivProg_totalQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redPRNGPrivProg L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
  simp [CostedReduction.totalQueries, redPRNGPrivProg, privOutC, Comp.queries]

end PRNGQueries

/-! ## Evaluation bridges for `FSAEAD.fromAEADPRG` -/

section HookInv
variable [DecidableEq T] [SampleableType CCoins]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)

theorem hooksPRNG_startRecv_rs (mo : Mode) {VROk : RS → Prop}
    (hInitR : ∀ k, VROk (fs.initReceiver k)) (ctx : CtxP) (P : Party) (t : ℕ)
    (γ : Γ) (σv : Option RSt) (Tn : T) (h : PRNGState T RSt K) :
    ∀ res ∈ support (((hooksPRNG cka prng fs mo).startRecv ctx P t γ σv Tn).run h),
      ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → VROk rs := by
  intro ⟨ans, h'⟩ hmem γ' σ' rs hEq; subst hEq
  unfold hooksPRNG at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem; revert hmem
  (rcases h.cache t with _ | ⟨Tc, σc, k⟩ <;> intro hmem <;>
   try (by_cases hEq : Tc = Tn <;>
     (simp only [hEq, ↓reduceIte] at hmem;
      try (simp [StateT.run_pure] at hmem; rcases hmem with ⟨⟨_, _, rfl⟩, _⟩; exact hInitR _)))) <;>
  ( split_ifs at hmem
    · simp only [liftP, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
      obtain ⟨_ | ⟨σ', k'⟩, _, hmem⟩ := hmem <;> simp [StateT.run_pure] at hmem
      rcases hmem with ⟨⟨_, _, rfl⟩, _⟩; exact hInitR _
    · simp [StateT.run_pure] at hmem)

theorem hooksPRNG_commit_vR (mo : Mode) (ctx : CtxP) (P : Party) (old new : VPP) (h : PRNGState T RSt K) :
    ∀ res ∈ support (((hooksPRNG cka prng fs mo).commit ctx P old new).run h),
      ∀ new', res.1 = some new' → new'.vR = new.vR := by
  intro ⟨ans, h'⟩ hmem new' hEq; subst hEq; dsimp only [hooksPRNG] at hmem
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩; rfl

theorem hooksPRNGC_agrees_vr (B : ℕ) (mo : Mode) {VROk : RS → Prop}
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive) (heqT : eqT = (· == ·))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hInitR : ∀ k, VROk (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROk rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B) :
    (withOps HooksCAgrees) prngHsEnc (fun _ => True) (HBoundedPost := fun _ => True) (VROk := VROk)
      (withSmps hooksPRNGC B mo) (hooksPRNG cka prng fs mo) where
  hBounded_post _ _ := trivial
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P _ hh _ _ :=
    prngStartSendC_eval cka prng fs hSend hPrngUp hFsInitS hSampCCoins mo hE ctxE pE tE γE σE rE ρ h ctx P hh
  startSend_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_eval hE ctxE pE tE γE σE tnE ρ h ctx P _ hh _ _ :=
    prngStartRecvC_eval cka prng fs hRecv hFsInitR heqT mo hE ctxE pE tE γE σE tnE ρ h ctx P hh
  startRecv_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_vrOk ctx P t γ σv Tn h _ := hooksPRNG_startRecv_rs cka prng fs mo hInitR ctx P t γ σv Tn h
  fsSend_eval hE _ _ _ ssE hdrE mE _ ρ h _ _ _ hh _ _ := by
    simp [hooksPRNGC, prngFsSendC, hooksPRNG, ckaOps, hFsSend, hh, StateT.run_pure, Prod.map, Expr.eval]
  fsRecv_eval hE _ _ _ rsE hdrE eE _ ρ h _ _ _ _ hVR hh _ _ _ := by
    simp only [hooksPRNGC, prngFsRecvC, hooksPRNG, eval_ret, ckaOps, hFsRecv, hh, StateT.run_pure, map_pure, Prod.map, id_eq, Expr.eval]
    congr 2; rcases hrc : fs.receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) with _ | ⟨rs', i, m⟩
    · rfl
    · simp [Nat.min_eq_left (hFsB _ _ _ _ _ _ hVR hrc)]
  fsRecv_bounded _ _ _ _ _ _ _ _ _ _ _ := trivial
  commit_eval hE _ _ _ newE ρ h _ _ _ new _ hh _ _ _ hnew := by
    simp [hooksPRNGC, prngCommitC, hooksPRNG, hh, hnew, StateT.run_pure, Prod.map, Expr.eval]
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh _ _ hvp :=
    prngRevealC_eval cka prng fs mo hE ctxE pE vpE ρ h ctx P vp hh hvp

end HookInv

theorem initPRNGRaw_vrInv [SampleableType KC]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (mo : Mode) (b : Bool)
    {VROkStep : ℕ → RS → Prop} {B qAdv : ℕ}
    (hInitR : ∀ k, VROkStep (B - qAdv) (fs.initReceiver k)) :
    ∀ es₀ ∈ support (initPRNGRaw cka prng fs lam mo b), SMVRInv VROkStep B qAdv es₀.g := by
  intro es₀ hmem P t v hv; unfold initPRNGRaw at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨kc, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨step, h₀⟩, _, hmem⟩ := hmem
  rcases step with _ | ⟨σv, k⟩ <;> (simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem)
  · cases P <;> simp [abortedParties] at hv
  · cases P <;> simp only [mkParties] at hv
    · split_ifs at hv with ht0; cases hv; exact hInitR _
    · cases hv

theorem prfPRNG_advantage_eq_of_branch
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) {A₁ A₂ : PRFPRNG.AdversaryComp RSt I K Bool}
    (h : ∀ b_prng, PRFPRNG.branch prng b_prng A₁ = PRFPRNG.branch prng b_prng A₂) :
    PRFPRNG.advantage prng A₁ = PRFPRNG.advantage prng A₂ := by
  have hGame : PRFPRNG.game prng A₁ = PRFPRNG.game prng A₂ := by
    unfold PRFPRNG.game; refine bind_congr fun b_prng => ?_
    have hBr := h b_prng; unfold PRFPRNG.branch at hBr; simp only [← bind_assoc]
    exact congrArg (· >>= fun b' => pure (b_prng == b')) hBr
  unfold PRFPRNG.advantage; rw [hGame]

section EvalVR
variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
  (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {VROkStep : ℕ → RS → Prop}
  (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
  (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
  (hPrngUp : prngUp = prng.up)
  (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
  (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
  (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
  (hDefaultE : defaultE = default)
  (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
  (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
include hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
  heqT heqM heqE hDefaultE hSampKC hSampCCoins

omit [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K] in
private theorem redPRNGProg_eval_core (isAuth b : Bool)
    (hVRHk : HooksVRInv VROkStep (hooksPRNG cka prng fs ⟨isAuth, tL, t⟩))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q)
    {Γ'} (bE : Expr OO Γ' .bool) (ρ : Env Γ') (hb : bE.eval ρ = b)
    (finishC : Comp OO II [prngEsTy, .bool] .bool)
    (finishS : Bool → EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGState T RSt K) →
      PRFPRNG.AdversaryComp RSt I K Bool)
    (hFinish : ∀ (b' : Bool)
      (es' : EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGState T RSt K)),
      SMStateBoundedEngine L es'.g → es'.g.b = b →
      finishC.eval (Env.cons (t := @prngEsTy KC Γ CCoins T I KR RSt K SS RS M E)
        (esEnc prngVpEnc prngHsEnc es') (Env.cons (t := (.bool : Ty S)) b' .nil)) =
        finishS b' es') :
    ((Comp.bind (withAll initPRNGEStateC ⟨isAuth, tL, t⟩ bE) (.ret (.pair .unit .v0))).eval ρ >>= fun ⟨_, s0⟩ =>
      (simulateQ (handlerImpl (C := prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
        (implEC (withSmps hooksPRNGC B ⟨isAuth, tL, t⟩) L (2 + Δcka) qep fs.maxSkip
          (modeCfgEC OO ⟨isAuth, tL, t⟩) (⟨isAuth, tL, t⟩ : Mode).policy .v0 .v1)) A).run s0 >>= fun ⟨b', s'⟩ =>
        finishC.eval (Env.cons (t := @prngEsTy KC Γ CCoins T I KR RSt K SS RS M E)
          s' (Env.cons (t := (.bool : Ty S)) b' .nil))) =
    (do
      let es₀ ← initPRNGRaw cka prng fs lam ⟨isAuth, tL, t⟩ b
      let (b', es') ←
        (simulateQ (implE (hooksPRNG cka prng fs ⟨isAuth, tL, t⟩) (2 + Δcka) qep fs.maxSkip
          (⟨isAuth, tL, t⟩ : Mode).cfg (⟨isAuth, tL, t⟩ : Mode).policy) A).run es₀
      finishS b' es') := by
  let mo : Mode := ⟨isAuth, tL, t⟩
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hHk := (withAll hooksPRNGC_agrees_vr cka prng fs B mo hSend hRecv hPrngUp hFsInitS hFsInitR
    hFsSend hFsRecv heqT hSampCCoins (fun k => hVRHk.mono (Nat.zero_le B_q) (hInitR k)) hFsB)
  have hInit := (withAll initPRNGEStateC_eval cka prng fs hInitA hInitB hPrngUp hFsInitS hFsInitR
    hSampKC mo bE ρ)
  rw [eval_bind, hInit, hb]
  let vpE := vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I)
    (KR := KR) (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
  have hVp : prngVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) = vpE := rfl
  rw [hVp]
  simp only [bind_map_left, eval_ret, Expr.eval, Expr.v0, Env.get_cons_zero, bind_assoc, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support
    (initPRNGRaw cka prng fs lam mo b) fun es₀ hes₀ => ?_
  have ⟨hInv₀, hb₀⟩ := initPRNGRaw_inv cka prng fs lam mo b hqB hB1 hBB es₀ hes₀
  have hVR₀ := initPRNGRaw_vrInv (B := B_q) (qAdv := qAdv) cka prng fs lam mo b
    (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  have ⟨hSim, hSimInv⟩ := simulateQ_implEC_vr_eq hDefaultE (fun _ => rfl) prngHsEnc (fun _ => True)
    (withSmps hooksPRNGC B mo) (hooksPRNG cka prng fs mo)
    L B_q (2 + Δcka) qep fs.maxSkip hHk hVRHk (modeCfgEC OO mo) mo.cfg (modeCfgEC_agrees mo)
    heqT heqM heqE mo.policy (fun _ _ _ _ _ _ => trivial) hA' es₀ trivial hInv₀ hVR₀
  dsimp only [Expr.v0] at hSim; rw [hSim, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es'⟩ hes' => ?_
  obtain ⟨_, hInv', hb'⟩ := hSimInv (b', es') hes'
  exact hFinish b' es' hInv'.toBoundedEngine (hb'.trans hb₀)

section AuthVR
variable (hVRHk : HooksVRInv VROkStep (hooksPRNG cka prng fs ⟨true, tL, t⟩))
  (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
  (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
  (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
  (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
  (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q)
include hVRHk hInitR hFsB hB1 hBB hA hqB

theorem redPRNGAuthProg_branch_eval_vr (b_prng : Bool) :
    PRFPRNG.branch prng b_prng
      ((withAll redPRNGAuthProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) ()) =
      PRFPRNG.branch prng b_prng (redPRNGAuth cka prng fs lam Δcka qep tL t A) := by
  have hCore :
      (withAll redPRNGAuthProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) () =
      (do
        let es₀ ← initPRNGRaw cka prng fs lam ⟨true, tL, t⟩ false
        let (_, es') ←
          (simulateQ (implE (hooksPRNG cka prng fs ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
            (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy) A).run es₀
        pure (authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy es')) := by
    unfold CostedReduction.eval redPRNGAuthProg CostedReduction.impl
    exact redPRNGProg_eval_core cka prng fs L B B_q Δcka qep tL t
      hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
      heqT heqM heqE hDefaultE hSampKC hSampCCoins true false hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB
      (.bool false) (Env.cons (t := (.unit : Ty S)) () .nil) rfl
      (.ret (authOutE L (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy .v0))
      (fun _ es' => pure (authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy es'))
      fun b' es' hBnd' _ => by
        simp only [eval_ret, authOutE_eval prngVpEnc prngHsEnc (O' := OO) L (2 + Δcka)
          (⟨true, tL, t⟩ : Mode).policy .v0
          (Env.cons (t := @prngEsTy KC Γ CCoins T I KR RSt K SS RS M E)
            (esEnc prngVpEnc prngHsEnc es') (Env.cons (t := (.bool : Ty S)) b' .nil))
          es' hBnd'.leaks_le hBnd'.corrs_le rfl]
  rw [hCore]; unfold PRFPRNG.branch redPRNGAuth runPRNG engRun initPRNG initPRNGRaw
  refine bind_congr fun kr => ?_; rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
  simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_sampleT_run_prng, bind_assoc, pure_bind]
  refine bind_congr fun kc => OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨step, h₀⟩, sp⟩ hmem => ?_
  obtain ⟨σv, k, rfl, rfl⟩ := rootPRNG_zero_support_some (T := T) prng ⟨true, tL, t⟩ lam kr b_prng step h₀ sp hmem
  simp [StateT.run_pure, simulateQ_pure, Mode.policy]; rfl

theorem redPRNGAuthProg_advantage_vr :
    PRFPRNG.advantage prng
      ((withAll redPRNGAuthProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng (redPRNGAuth cka prng fs lam Δcka qep tL t A) :=
  prfPRNG_advantage_eq_of_branch prng
    (redPRNGAuthProg_branch_eval_vr cka prng fs L B B_q Δcka qep tL t
      hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
      heqT heqM heqE hDefaultE hSampKC hSampCCoins hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB)

end AuthVR

section PrivVR
variable (hVRHk : HooksVRInv VROkStep (hooksPRNG cka prng fs ⟨false, tL, t⟩))
  (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
  (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
  (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
  (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
  (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q)
include hVRHk hInitR hFsB hB1 hBB hA hqB

theorem redPRNGPrivProg_branch_eval_vr (b_prng : Bool) :
    PRFPRNG.branch prng b_prng
      ((withAll redPRNGPrivProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) ()) =
      PRFPRNG.branch prng b_prng (redPRNGPriv cka prng fs lam Δcka qep tL t A) := by
  have hBit : ∀ {Γ'} (ρ' : Env Γ'),
      (@Comp.sample _ _ _ OO II _ CKASamp.bit .unit).eval ρ' = sampleT Bool := by
    intro Γ' ρ'; simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, sampleT]
    exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ Bool)
  have hCore :
      (withAll redPRNGPrivProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) () =
      (do
        let b ← sampleT Bool
        let es₀ ← initPRNGRaw cka prng fs lam ⟨false, tL, t⟩ b
        let (b', es') ←
          (simulateQ (implE (hooksPRNG cka prng fs ⟨false, tL, t⟩) (2 + Δcka) qep fs.maxSkip
            (⟨false, tL, t⟩ : Mode).cfg (⟨false, tL, t⟩ : Mode).policy) A).run es₀
        privOut (2 + Δcka) (⟨false, tL, t⟩ : Mode).policy b b' es') := by
    unfold CostedReduction.eval redPRNGPrivProg CostedReduction.impl; dsimp only
    rw [eval_bind, hBit, bind_assoc]
    refine bind_congr fun b => redPRNGProg_eval_core cka prng fs L B B_q Δcka qep tL t
      hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
      heqT heqM heqE hDefaultE hSampKC hSampCCoins false b hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB
      .v0 (Env.cons (t := (.bool : Ty S)) b (Env.cons (t := (.unit : Ty S)) () .nil)) rfl
      (privOutC L (2 + Δcka) (⟨false, tL, t⟩ : Mode).policy
        (fun {Γ''} => @Comp.sample _ _ _ OO II Γ'' CKASamp.bit .unit) (cGsB (esG .v0)) .v1 .v0)
      (fun b' es' => privOut (2 + Δcka) (⟨false, tL, t⟩ : Mode).policy b b' es')
      fun b' es' hBnd' hbEq => privOutC_eval prngHsEnc L (2 + Δcka) (⟨false, tL, t⟩ : Mode).policy
        (fun {Γ''} => @Comp.sample _ _ _ OO II Γ'' CKASamp.bit .unit) hBit
        (cGsB (esG .v0)) .v1 .v0
        (Env.cons (t := @prngEsTy KC Γ CCoins T I KR RSt K SS RS M E)
          (esEnc prngVpEnc prngHsEnc es') (Env.cons (t := (.bool : Ty S)) b' .nil))
        b b' es' hBnd'.leaks_le hbEq rfl rfl
  rw [hCore]; unfold PRFPRNG.branch redPRNGPriv runPRNG engRun initPRNG initPRNGRaw
  refine bind_congr fun kr => ?_; rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
  simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_sampleT_run_prng, bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun kc =>
    OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨step, h₀⟩, sp⟩ hmem => ?_
  obtain ⟨σv, k, rfl, rfl⟩ := rootPRNG_zero_support_some (T := T) prng ⟨false, tL, t⟩ lam kr b_prng step h₀ sp hmem
  simp [StateT.run_pure, simulateQ_pure, Mode.policy]; rfl

theorem redPRNGPrivProg_advantage_vr :
    PRFPRNG.advantage prng
      ((withAll redPRNGPrivProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng (redPRNGPriv cka prng fs lam Δcka qep tL t A) :=
  prfPRNG_advantage_eq_of_branch prng
    (redPRNGPrivProg_branch_eval_vr cka prng fs L B B_q Δcka qep tL t
      hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
      heqT heqM heqE hDefaultE hSampKC hSampCCoins hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB)

end PrivVR

end EvalVR

end HooksPRNGC

end CryptoGames.SM.Construction

namespace CryptoGames.SM.Engine.RedPRNG
export CryptoGames.SM.Engine
  (epMgmt_b_eq commitE_b_eq transmitE_b_eq challE_b_eq deliverE_b_eq
   injectE_b_eq corrE_b_eq implE_b_eq liftP_eq_liftM simulateQ_implEC_vr_eq)
end CryptoGames.SM.Engine.RedPRNG
