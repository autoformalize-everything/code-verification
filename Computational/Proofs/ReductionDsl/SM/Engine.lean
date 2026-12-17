/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.Construction
public import Computational.Proofs.ReductionDsl.SM.GameCosted -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.CompDedup
public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.CKA.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.PRNG.CostedTables -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.Notation

/-!
# Costed SM §5.3 simulation engine

Implements the SM §5.3 simulation engine (`CryptoGames.SM.Engine`) in `ReductionDsl` over `ckaSig`,
together with size-honesty of the CKA and PRNG operator/sampler tables, step-level and full
simulation evaluation agreement, and preservation of `SMEngineInv` and `SMVRInv`.
-/

public section

open ReductionDsl OracleSpec OracleComp
open Computational.Proofs.GameHop.CompDedup
  (CountLe countLe_dedup_of_subset dedupPrepend foldr_dedup_map_eq
   dedup_append_eq_dedupPrepend dedup_filter_eq length_dedup_le_of_subset)

/-! ## Size-honesty of CKA and PRNG tables -/

namespace CryptoGames.CKA

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

theorem ckaOps_sizeHonest (ckaInitA ckaInitB : KC → Γ) (ckaSend : Γ → CCoins → Γ × T × I)
    (ckaReceive : Γ → T → Γ × I) (prngInit : KR → RSt) (prngUp : RSt → I → RSt × K)
    (fsInitSender : K → SS) (fsInitReceiver : K → RS)
    (fsSend : SS → SM.Construction.Header T → M → SS × E)
    (fsReceive : RS → SM.Construction.Header T → E → Option (RS × ℕ × M))
    (eqT : T → T → Bool) (eqI : I → I → Bool) (eqM : M → M → Bool) (eqE : E → E → Bool)
    (lam : I) (defaultE : E) :
    OpsSizeHonest
      (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) := by
  intro o x B _
  cases o with
  | ckaInitA | ckaInitB | prngInit | fsInitSender | fsInitReceiver | lamI | defaultE =>
    simp only [Ty.Fits]; omega
  | ckaSend => simp only [Ty.Fits]; exact ⟨by omega, ⟨by omega, by omega⟩⟩
  | ckaReceive | prngUp | fsSend => simp only [Ty.Fits]; exact ⟨by omega, by omega⟩
  | fsReceive B_idx =>
    rcases x with ⟨rs, h, e⟩; dsimp only [ckaOps]
    rcases fsReceive rs h e with _ | ⟨rs', i', m'⟩; · trivial
    · simp only [Option.map_some, Ty.Fits]
      have := one_le_bits B_idx; have := bits_mono (Nat.min_le_right i' B_idx)
      exact ⟨by omega, ⟨by omega, by omega⟩⟩
  | eqT | eqI | eqM | eqE => trivial

theorem ckaSamplers_sizeHonest (sampKR : ProbComp KR) (sampKC : ProbComp KC)
    (sampCCoins : ProbComp CCoins) (sampI : ProbComp I) (sampK : ProbComp K) :
    SampSizeHonest
      (ckaSamplers (Γ := Γ) (T := T) (RSt := RSt) (SS := SS) (RS := RS) (M := M) (E := E)
        sampKR sampKC sampCCoins sampI sampK) := by
  intro s _ _ _ _ _; cases s <;> simp [Ty.Fits]

end CryptoGames.CKA

namespace CryptoGames.PRFPRNG

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

theorem prngOps_sizeHonest (ckaInitA ckaInitB : KC → Γ) (ckaSend : Γ → CCoins → Γ × T × I)
    (ckaReceive : Γ → T → Γ × I) (prngInit : KR → RSt) (prngUp : RSt → I → RSt × K)
    (fsInitSender : K → SS) (fsInitReceiver : K → RS)
    (fsSend : SS → SM.Construction.Header T → M → SS × E)
    (fsReceive : RS → SM.Construction.Header T → E → Option (RS × ℕ × M))
    (eqT : T → T → Bool) (eqI : I → I → Bool) (eqM : M → M → Bool) (eqE : E → E → Bool)
    (lam : I) (defaultE : E) :
    OpsSizeHonest
      (prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
        fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) :=
  CKA.ckaOps_sizeHonest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem prngSamplers_sizeHonest (sampKR : ProbComp KR) (sampKC : ProbComp KC)
    (sampCCoins : ProbComp CCoins) (sampI : ProbComp I) (sampK : ProbComp K) :
    SampSizeHonest
      (prngSamplers (Γ := Γ) (T := T) (RSt := RSt) (SS := SS) (RS := RS) (M := M) (E := E)
        sampKR sampKC sampCCoins sampI sampK) :=
  CKA.ckaSamplers_sizeHonest sampKR sampKC sampCCoins sampI sampK

end CryptoGames.PRFPRNG

/-! ## State representations -/

namespace CryptoGames.SM.Engine

open Construction CKA
open scoped Computational.Proofs.ReductionDsl.Notation

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E

section StateRepr

/-- Virtual party-state type in `ckaSig`: `(id, root, vS, vR, γ, curCkaMsg, tcur)`. -/
@[expose, reducible] def vpTy (γvT svT ssvT vrT : Ty S) : Ty S :=
  .prod .bool (.prod svT (.prod (.opt ssvT) (.prod vrT (.prod γvT (.prod (.opt (.base .t)) .nat)))))

@[expose] def vpEnc {γvT svT ssvT vrT : Ty S} {RSv : Type}
    (vrEnc : (ℕ → Option RSv) → vrT.denote) (p : VP γvT.denote T svT.denote ssvT.denote RSv) :
    (vpTy (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (RSt := RSt)
      (K := K) (SS := SS) (RS := RS) (M := M) (E := E) γvT svT ssvT vrT).denote :=
  (partyEnc p.id, p.root, p.vS, vrEnc p.vR, p.γ, p.curCkaMsg, p.tcur)

section VPOps
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {γvT svT ssvT vrT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "VPT" => vpTy γvT svT ssvT vrT

@[expose] def vpId (s : Ex VPT) : Ex .bool := .fst s
@[expose] def vpRoot (s : Ex VPT) : Ex svT := .fst (.snd s)
@[expose] def vpVS (s : Ex VPT) : Ex (.opt ssvT) := .fst (.snd (.snd s))
@[expose] def vpVR (s : Ex VPT) : Ex vrT := .fst (.snd (.snd (.snd s)))
@[expose] def vpΓ (s : Ex VPT) : Ex γvT := .fst (.snd (.snd (.snd (.snd s))))
@[expose] def vpTcur (s : Ex VPT) : Ex (.opt (.base .t)) := .fst (.snd (.snd (.snd (.snd (.snd s)))))
@[expose] def vpTcurNat (s : Ex VPT) : Ex .nat := .snd (.snd (.snd (.snd (.snd (.snd s)))))

@[expose] def vpMk (id : Ex .bool) (root : Ex svT) (vS : Ex (.opt ssvT)) (vR : Ex vrT)
    (γ : Ex γvT) (curCkaMsg : Ex (.opt (.base .t))) (tcur : Ex .nat) : Ex VPT :=
  .pair id (.pair root (.pair vS (.pair vR (.pair γ (.pair curCkaMsg tcur)))))

@[expose] def vpSetVS (s : Ex VPT) (vS : Ex (.opt ssvT)) : Ex VPT :=
  rdslExpr => letE (raw s, raw vS) (fun (s0, vS0) =>
    vpMk (vpId s0) (vpRoot s0) vS0 (vpVR s0) (vpΓ s0) (vpTcur s0) (vpTcurNat s0))

@[expose] def vpSetVR (s : Ex VPT) (vR : Ex vrT) : Ex VPT :=
  rdslExpr => letE (raw s, raw vR) (fun (s0, vR0) =>
    vpMk (vpId s0) (vpRoot s0) (vpVS s0) vR0 (vpΓ s0) (vpTcur s0) (vpTcurNat s0))

@[expose] def vpSetΓ (s : Ex VPT) (γ : Ex γvT) : Ex VPT :=
  rdslExpr => letE (raw s, raw γ) (fun (s0, γ0) =>
    vpMk (vpId s0) (vpRoot s0) (vpVS s0) (vpVR s0) γ0 (vpTcur s0) (vpTcurNat s0))

end VPOps

@[expose, reducible] def cRecTy : Ty S := .prod posTy (.prod (.base .msg) hdrCtTy)

@[expose] def cRecEnc (r : Record M (Header T × E)) : (Bool × ℕ × ℕ) × M × (Header T × E) :=
  (posEnc r.pos, r.msg, r.ct)

@[expose] def cRecPos {O' : Ops S} {Γ'} (r : Expr O' Γ' cRecTy) : Expr O' Γ' posTy := .fst r
@[expose] def cRecMsg {O' : Ops S} {Γ'} (r : Expr O' Γ' cRecTy) : Expr O' Γ' (.base .msg) := .fst (.snd r)
@[expose] def cRecCt {O' : Ops S} {Γ'} (r : Expr O' Γ' cRecTy) : Expr O' Γ' hdrCtTy := .snd (.snd r)

/-- Virtual `GameState VPt M (Header T × E)` (`Ctx`) as a `ReductionDsl` type in `ckaSig`. -/
@[expose, reducible] def cGsTy (vpT : Ty S) : Ty S :=
  .prod (.prod vpT vpT) (.prod .bool (.prod .bool (.prod (.prod .nat .nat)
    (.prod (.prod .nat .nat) (.prod (.opt .nat) (.prod (.list cRecTy) (.prod (.list posTy)
      (.prod (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))
        (.prod (.prod (.tbl .nat) (.tbl .nat)) (.prod (.list .nat) (.list (.prod .bool .nat))))))))))))

@[expose] def cGsEnc {vpT : Ty S} {VPt : Type} (vpEncFn : VPt → vpT.denote)
    (s : GameState VPt M (Header T × E)) :
    (@cGsTy KC Γ CCoins T I KR RSt K SS RS M E vpT).denote :=
  ((vpEncFn (s.st .A), vpEncFn (s.st .B)), s.b, s.win, (s.epoch .A, s.epoch .B),
   (s.idx .A, s.idx .B), s.tL, s.trans.map cRecEnc, s.chall.map posEnc,
   ((fun ep idx => s.comp.contains ⟨.A, ep, idx⟩), (fun ep idx => s.comp.contains ⟨.B, ep, idx⟩)),
   (s.maxAcc .A, s.maxAcc .B), s.leaks, s.corrs.map (fun pe => (partyEnc pe.1, pe.2)))

section CEsOps
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {vpT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "CG" => cGsTy vpT
local notation "compTblT" => Ty.prod (Ty.tbl (Ty.tbl Ty.bool)) (Ty.tbl (Ty.tbl Ty.bool))

@[expose] def cGsSt (s : Ex CG) : Ex (.prod vpT vpT) := .fst s
@[expose] def cGsB (s : Ex CG) : Ex .bool := .fst (.snd s)
@[expose] def cGsWin (s : Ex CG) : Ex .bool := .fst (.snd (.snd s))
@[expose] def cGsEpoch (s : Ex CG) : Ex (.prod .nat .nat) := .fst (.snd (.snd (.snd s)))
@[expose] def cGsIdx (s : Ex CG) : Ex (.prod .nat .nat) := .fst (.snd (.snd (.snd (.snd s))))
@[expose] def cGsTL (s : Ex CG) : Ex (.opt .nat) := .fst (.snd (.snd (.snd (.snd (.snd s)))))
@[expose] def cGsTrans (s : Ex CG) : Ex (.list cRecTy) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd s))))))
@[expose] def cGsChall (s : Ex CG) : Ex (.list posTy) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))
@[expose] def cGsComp (s : Ex CG) : Ex compTblT :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))
@[expose] def cGsMaxAcc (s : Ex CG) : Ex (.prod (.tbl .nat) (.tbl .nat)) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))))
@[expose] def cGsLeaks (s : Ex CG) : Ex (.list .nat) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))))
@[expose] def cGsCorrs (s : Ex CG) : Ex (.list (.prod .bool .nat)) :=
  .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))))

@[expose] def cGsMk (st : Ex (.prod vpT vpT)) (b win : Ex .bool) (epoch idx : Ex (.prod .nat .nat))
    (tL : Ex (.opt .nat)) (trans : Ex (.list cRecTy)) (chall : Ex (.list posTy))
    (comp : Ex compTblT) (maxAcc : Ex (.prod (.tbl .nat) (.tbl .nat)))
    (leaks : Ex (.list .nat)) (corrs : Ex (.list (.prod .bool .nat))) : Ex CG :=
  .pair st (.pair b (.pair win (.pair epoch (.pair idx (.pair tL
    (.pair trans (.pair chall (.pair comp (.pair maxAcc (.pair leaks corrs))))))))))

@[expose] def cGsSetWin (s : Ex CG) (w : Ex .bool) : Ex CG :=
  rdslExpr => letE (raw s, raw w) (fun (s0, w0) =>
    cGsMk (cGsSt s0) (cGsB s0) w0 (cGsEpoch s0) (cGsIdx s0) (cGsTL s0)
      (cGsTrans s0) (cGsChall s0) (cGsComp s0) (cGsMaxAcc s0) (cGsLeaks s0) (cGsCorrs s0))

@[expose] def cGsSetStP (s : Ex CG) (p : Ex .bool) (st' : Ex vpT) : Ex CG :=
  rdslExpr => letE (raw s, raw p, raw st') (fun (s0, p0, st0) =>
    cGsMk (pSet (cGsSt s0) p0 st0) (cGsB s0) (cGsWin s0) (cGsEpoch s0) (cGsIdx s0) (cGsTL s0)
      (cGsTrans s0) (cGsChall s0) (cGsComp s0) (cGsMaxAcc s0) (cGsLeaks s0) (cGsCorrs s0))

@[expose] def cGsInitE (vA vB : Ex vpT) (b : Ex .bool) : Ex CG :=
  cGsMk (.pair vA vB) b (.bool false) (.pair (.nat 0) (.nat 0)) (.pair (.nat 0) (.nat 0)) .none
    .nil .nil (.pair (.tconst (.tconst (.bool false))) (.tconst (.tconst (.bool false))))
    (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .nil .nil

end CEsOps

/-- Engine state `EState` encoded in `ckaSig` as `(g, (h, abort))`. -/
@[expose, reducible] def esTy (vpT hsT : Ty S) : Ty S := .prod (cGsTy vpT) (.prod hsT .bool)

@[expose] def esEnc {vpT hsT : Ty S} {VPt HS : Type}
    (vpEncFn : VPt → vpT.denote) (hsEncFn : HS → hsT.denote)
    (es : EState VPt M (Header T × E) HS) :
    (@esTy KC Γ CCoins T I KR RSt K SS RS M E vpT hsT).denote :=
  (cGsEnc vpEncFn es.g, hsEncFn es.h, es.abort)

section ESOps
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {vpT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "ET" => esTy vpT hsT
@[expose] def esG (es : Ex ET) : Ex (cGsTy vpT) := .fst es
@[expose] def esH (es : Ex ET) : Ex hsT := .fst (.snd es)
@[expose] def esAbort (es : Ex ET) : Ex .bool := .snd (.snd es)
@[expose] def esMk (g : Ex (cGsTy vpT)) (h : Ex hsT) (abort : Ex .bool) : Ex ET :=
  .pair g (.pair h abort)
end ESOps

end StateRepr

/-! ## Pure bookkeeping and evaluation agreement -/

section Bookkeeping

variable {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "compTblT" => Ty.prod (Ty.tbl (Ty.tbl Ty.bool)) (Ty.tbl (Ty.tbl Ty.bool))

@[expose] def optNatLit {S' : Sig} {O' : Ops S'} {Γ'} : Option ℕ → Expr O' Γ' (.opt .nat)
  | none => .none
  | some n => .some (.nat n)

@[simp] theorem optNatLit_eval {S' : Sig} {O' : Ops S'} {Γ'} (o : Option ℕ) (ρ : Env Γ') :
    (optNatLit (O' := O') o).eval ρ = o := by cases o <;> rfl

@[expose] def optTEqE {Γ'} (a b : Expr OO Γ' (.opt (.base .t))) : Expr OO Γ' .bool :=
  rdslExpr => letE (raw a, raw b) (fun (x, y) =>
    match x with
    | none => match y with | none => true | some _ => false
    | some xv => match y with | none => false | some yv => Expr.op (O := OO) CKAOp.eqT (xv, yv))

@[expose] def hdrCtEqE {Γ'} (c₁ c₂ : Expr OO Γ' hdrCtTy) : Expr OO Γ' .bool :=
  rdslExpr => letE (raw c₁, raw c₂) (fun (a, b) =>
    ((a.1.1 == b.1.1) && optTEqE a.1.2 b.1.2) && Expr.op (O := OO) CKAOp.eqE (a.2, b.2))

theorem optTEqE_eval [DecidableEq T] {Γ'} (a b : Expr OO Γ' (.opt (.base .t))) (ρ : Env Γ')
    (heqT : eqT = (· == ·)) : (optTEqE a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [optTEqE, ckaOps, heqT, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
  rcases a.eval ρ with _ | x <;> rcases b.eval ρ with _ | y <;> rfl

theorem hdrCtEqE_eval [DecidableEq T] [DecidableEq E] {Γ'} (c₁ c₂ : Expr OO Γ' hdrCtTy)
    (ρ : Env Γ') (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·)) :
    (hdrCtEqE c₁ c₂).eval ρ = (c₁.eval ρ == c₂.eval ρ) := by
  rcases h1 : c₁.eval ρ with ⟨⟨t₁, o₁⟩, e₁⟩; rcases h2 : c₂.eval ρ with ⟨⟨t₂, o₂⟩, e₂⟩
  simp only [hdrCtEqE, ckaOps, heqE, Expr.eval, Expr.v0, Env.get_cons_zero, h1, h2]
  rw [optTEqE_eval _ _ _ heqT]; simp only [Expr.eval, Env.get_cons_zero]
  by_cases ht : t₁ = t₂ <;> cases o₁ <;> cases o₂ <;> by_cases he : e₁ = e₂ <;> simp [ht, he, BEq.beq]

section BookkeepingDefs
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {vpT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "CG" => cGsTy vpT

@[expose] def cSafeChE (Δ : ℕ) (s : Ex CG) (p : Ex .bool) : Ex .bool :=
  rdslExpr => letE (raw s, raw p) (fun (s0, p0) => healedByE (cGsTL s0) (raw Δ) (pGet (cGsEpoch s0) p0))

@[expose] def cSafeInjE (Δ : ℕ) (s : Ex CG) : Ex .bool :=
  rdslExpr => letE (raw s) (fun s0 => healedByE (cGsTL s0) (raw Δ) (minN (cGsEpoch s0).1 (cGsEpoch s0).2))

@[expose] def cLeakE (s : Ex CG) (l : Ex .nat) : Ex CG :=
  rdslExpr => letE (raw s, raw l) (fun (s0, l0) =>
    let m := maxOptE (cGsTL s0) l0
    cGsMk (cGsSt s0) (cGsB s0) (cGsWin s0) (cGsEpoch s0) (cGsIdx s0) (some m)
      (cGsTrans s0) (cGsChall s0) (cGsComp s0) (cGsMaxAcc s0) (m :: cGsLeaks s0) (cGsCorrs s0))

@[expose] def cEpMgmtE (Δ qep : ℕ) (s : Ex CG) (p bad : Ex .bool) : Ex (.opt CG) :=
  rdslExpr => letE (raw s, raw p, raw bad) (fun (s0, p0, bad0) =>
    let epP := pGet (cGsEpoch s0) p0
    let epNext := epP + 1
    if sendsInE p0 epNext then
      if nat qep < epNext then none
      else letE (if bad0 && !(cSafeChE (raw Δ) s0 p0) then cLeakE s0 epNext else s0) (fun s1 =>
        let ep1 := pGet (cGsEpoch s1) p0 + 1
        some (cGsMk (cGsSt s1) (cGsB s1) (cGsWin s1) (pSet (cGsEpoch s1) p0 ep1)
          (pSet (cGsIdx s1) p0 0) (cGsTL s1) (cGsTrans s1) (cGsChall s1) (cGsComp s1)
          (cGsMaxAcc s1) (cGsLeaks s1) (cGsCorrs s1)))
    else if nat qep < epP then none else some s0)

@[expose] def cCompSetE (m : Ex compTblT) (pos : Ex posTy) (val : Ex .bool) : Ex compTblT :=
  .letE (.pair m (.pair pos val))
    (let m0 : Expr O' _ compTblT := .fst .v0
     let pos0 : Expr O' _ posTy := .fst (.snd .v0)
     let val0 : Expr O' _ .bool := .snd (.snd .v0)
     let sub := pGet m0 (posSender pos0)
     pSet m0 (posSender pos0) (.tset sub (posEpoch pos0) (.tset (.tget sub (posEpoch pos0)) (posIdx pos0) val0)))

@[expose] def cCompInsertE (m : Ex compTblT) (pos : Ex posTy) : Ex compTblT := cCompSetE m pos (.bool true)

@[expose] def cCompDeleteE (m : Ex compTblT) (pos : Ex posTy) : Ex compTblT := cCompSetE m pos (.bool false)

@[expose] def cCompContainsE (_L : ℕ) (s : Ex CG) (pos : Ex posTy) : Ex .bool :=
  .letE (.pair s pos)
    (.tget (.tget (pGet (cGsComp (.fst .v0)) (posSender (.snd .v0))) (posEpoch (.snd .v0)))
      (posIdx (.snd .v0)))

@[expose] def cRecordE (_L Δ : ℕ) (s : Ex CG) (p : Ex .bool) (st' : Ex vpT) (r : Ex cRecTy)
    (isChall : Ex .bool) : Ex CG :=
  rdslExpr => letE (raw s, raw p, raw st', raw r, raw isChall) (fun (s0, p0, st0, r0, ch0) =>
    let pos := cRecPos r0
    cGsMk (pSet (cGsSt s0) p0 st0) (cGsB s0) (cGsWin s0) (cGsEpoch s0)
      (pSet (cGsIdx s0) p0 (posIdx pos)) (cGsTL s0) (r0 :: cGsTrans s0)
      (if ch0 then pos :: cGsChall s0 else cGsChall s0)
      (if cSafeChE (raw Δ) s0 p0 then cGsComp s0 else cCompInsertE (cGsComp s0) pos)
      (cGsMaxAcc s0) (cGsLeaks s0) (cGsCorrs s0))

end BookkeepingDefs

@[expose] def cInTransitE {vpT : Ty S} {Γ'} (L : ℕ) (s : Expr OO Γ' (cGsTy vpT))
    (qParty : Expr OO Γ' .bool) (c : Expr OO Γ' hdrCtTy) : Expr OO Γ' (.opt cRecTy) :=
  rdslExpr => letE (raw s, raw qParty, raw c) (fun (s0, q0, c0) =>
    findB L (cGsTrans s0) (fun r0 => boolEq (posSender (cRecPos r0)) q0 && hdrCtEqE (cRecCt r0) c0))

section BookkeepingDefs2
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {vpT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "CG" => cGsTy vpT

@[expose] def cDeleteE (L : ℕ) (s : Ex CG) (pos : Ex posTy) : Ex CG :=
  rdslExpr => letE (raw s, raw pos) (fun (s0, pos0) =>
    let trans' := foldrB L (cGsTrans s0) [] (fun r0 acc =>
      if !(posEq (cRecPos r0) pos0) then r0 :: acc else acc)
    let chall' := foldrB L (cGsChall s0) [] (fun x acc =>
      if !(posEq x pos0) then x :: acc else acc)
    cGsMk (cGsSt s0) (cGsB s0) (cGsWin s0) (cGsEpoch s0) (cGsIdx s0) (cGsTL s0)
      trans' chall' (cCompDeleteE (cGsComp s0) pos0) (cGsMaxAcc s0) (cGsLeaks s0) (cGsCorrs s0))

@[expose] def cAcceptE (L : ℕ) (s : Ex CG) (p : Ex .bool) (st' : Ex vpT) (pos : Ex posTy) : Ex CG :=
  rdslExpr => letE (cDeleteE (raw L) (raw s) (raw pos), raw p, raw st', raw pos) (fun (s1, p0, st0, pos0) =>
    let pEpoch := posEpoch pos0
    let pIdx := posIdx pos0
    cGsMk (pSet (cGsSt s1) p0 st0) (cGsB s1) (cGsWin s1)
      (pSet (cGsEpoch s1) p0 (maxN (pGet (cGsEpoch s1) p0) pEpoch))
      (cGsIdx s1) (cGsTL s1) (cGsTrans s1) (cGsChall s1) (cGsComp s1)
      (maxAccSet (cGsMaxAcc s1) p0 pEpoch (maxN (maxAccGet (cGsMaxAcc s1) p0 pEpoch) pIdx))
      (cGsLeaks s1) (cGsCorrs s1))

@[expose] def cChallContainsE (L : ℕ) (s : Ex CG) (pos : Ex posTy) : Ex .bool :=
  rdslExpr => letE (raw s, raw pos) (fun (s0, pos0) => anyB L (cGsChall s0) (fun x => posEq x pos0))

@[expose] def cMustBeCorrectE (L maxSkip : ℕ) (s : Ex CG) (p : Ex .bool) (r : Ex cRecTy) : Ex .bool :=
  rdslExpr => letE (raw s, raw p, raw r) (fun (s0, p0, r0) =>
    let pos := cRecPos r0
    !(cCompContainsE (raw L) s0 pos) &&
      leN (posIdx pos) ((maxAccGet (cGsMaxAcc s0) p0 (posEpoch pos) + nat maxSkip) + 1))

@[expose] def cTrivialE (L Δ : ℕ) (s : Ex CG) (pos : Ex posTy) : Ex .bool :=
  rdslExpr => letE (raw s, raw pos) (fun (s0, pos0) =>
    orE (cCompContainsE (raw L) s0 pos0)
      (!(anyB L (cGsTrans s0) (fun r0 => posEq (cRecPos r0) pos0)) &&
        !(healedByE (cGsTL s0) (raw Δ) (posEpoch pos0))))

@[expose] def cCorrAllowedE (L : ℕ) (s : Ex CG) (p : Ex .bool) : Ex .bool :=
  rdslExpr => letE (raw s, raw p) (fun (s0, p0) =>
    !(anyB L (cGsChall s0) (fun x => boolEq (posSender x) (otherE p0))) &&
      !(anyB L (cGsTrans s0) (fun r0 =>
        boolEq (posSender (cRecPos r0)) (otherE p0) && !(cCompContainsE (raw L) s0 (cRecPos r0)))))

@[expose] def cAfterCorrE (L : ℕ) (s : Ex CG) (p : Ex .bool) : Ex CG :=
  rdslExpr => letE (raw s, raw p) (fun (s0, p0) =>
    let comp' := foldrB L (cGsTrans s0) (cGsComp s0) (fun r0 acc =>
      if boolEq (posSender (cRecPos r0)) (otherE p0) then cCompInsertE acc (cRecPos r0) else acc)
    let s1 := cGsMk (cGsSt s0) (cGsB s0) (cGsWin s0) (cGsEpoch s0) (cGsIdx s0) (cGsTL s0)
      (cGsTrans s0) (cGsChall s0) comp' (cGsMaxAcc s0) (cGsLeaks s0) (cGsCorrs s0)
    let s2 := cLeakE s1 (maxN (cGsEpoch s0).1 (cGsEpoch s0).2)
    cGsMk (cGsSt s2) (cGsB s2) (cGsWin s2) (cGsEpoch s2) (cGsIdx s2) (cGsTL s2)
      (cGsTrans s2) (cGsChall s2) (cGsComp s2) (cGsMaxAcc s2) (cGsLeaks s2)
      ((p0, pGet (cGsEpoch s0) p0) :: cGsCorrs s2))

@[expose] def cCanonE (L : ℕ) (tStar : Ex .nat) (s : Ex CG) : Ex (.opt .nat) :=
  rdslExpr => letE (raw tStar, raw s) (fun (t0, s0) =>
    foldrB L (cGsLeaks s0) none (fun lk acc =>
      if lk < t0 then match acc with | none => some lk | some prev => some (maxN lk prev)
      else acc))

@[expose] def cAuthOKE (L Δ : ℕ) (tLStar : Ex (.opt .nat)) (tStar : Ex .nat) (s : Ex CG) : Ex .bool :=
  rdslExpr => letE (raw tLStar, raw tStar, raw s) (fun (tL0, t0, s0) =>
    let leaksOK := !(anyB L (cGsLeaks s0) (fun lk => ltOptE tL0 lk && (lk < t0)))
    let corrsOK := !(anyB L (cGsCorrs s0) (fun pe => boolEq pe.1 (receiverOfE t0) && ltOptE tL0 pe.2))
    ((validGuessE (raw Δ) tL0 t0 && optNatEqE (cCanonE (raw L) t0 s0) tL0) && leaksOK) && corrsOK)

@[expose] def leakDoomE (L : ℕ) (π : Policy) (g g' : Ex CG) : Ex .bool :=
  rdslExpr => letE (raw g, raw g') (fun (g0, g1) =>
    let ev1 := anyB L (cGsLeaks g1) (fun lk => ltOptE (optNatLit (raw π.tL)) lk && (lk < nat π.tStar))
    let ev2 := anyB L (cGsLeaks g1) (fun lk => leN (nat π.tStar) lk) &&
      (pGet (cGsEpoch g0) (bool (partyEnc (Party.senderOf π.tStar))) < nat π.tStar)
    orE ev1 ev2)

@[expose] def corrDoomE (π : Policy) (g : Ex CG) (p : Ex .bool) : Ex .bool :=
  rdslExpr => letE (raw g, raw p) (fun (g0, p0) =>
    let epP := pGet (cGsEpoch g0) p0
    let authBr := ltOptE (optNatLit (raw π.tL)) epP
    let privBr := (epP < nat π.tStar) && leN (nat π.tStar) (maxN (cGsEpoch g0).1 (cGsEpoch g0).2)
    boolEq p0 (bool (partyEnc (Party.receiverOf π.tStar))) && raw (if π.auth then authBr else privBr))

@[expose] def authOutE {hsT : Ty S} (L Δ : ℕ) (π : Policy) (es : Ex (esTy vpT hsT)) : Ex .bool :=
  rdslExpr => letE (raw es) (fun es0 =>
    (!(esAbort es0) && cGsWin (esG es0)) &&
      cAuthOKE (raw L) (raw Δ) (optNatLit (raw π.tL)) (nat π.tStar) (esG es0))

@[expose] def privValidE {hsT : Ty S} (L Δ : ℕ) (π : Policy) (es : Ex (esTy vpT hsT)) : Ex .bool :=
  rdslExpr => letE (raw es) (fun es0 =>
    (!(esAbort es0) && validGuessE (raw Δ) (optNatLit (raw π.tL)) (nat π.tStar)) &&
      optNatEqE (cCanonE (raw L) (nat π.tStar) (esG es0)) (optNatLit (raw π.tL)))

end BookkeepingDefs2

@[expose] def privOutC {O' : Ops S} {ι : Type} {TSpec : OracleSpec ι} {I' : Iface S TSpec}
    {vpT hsT : Ty S} (L Δ : ℕ) (π : Policy) (drawBit : ∀ {Γ''}, Comp O' I' Γ'' .bool)
    {Γ'} (b b' : Expr O' Γ' .bool) (es : Expr O' Γ' (esTy vpT hsT)) : Comp O' I' Γ' .bool :=
  rdsl do
    if privValidE (raw L) (raw Δ) (raw π) (raw es) then return boolEq (raw b) (raw b')
    else raw (drawBit (Γ'' := Γ'))

section BookkeepingEval
variable {vpT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)} {VPt : Type}
  (vpEncFn : VPt → vpT.denote)
local notation "GS" => GameState VPt M (Header T × E)
local notation "CG" => cGsTy vpT
local notation "gE" => cGsEnc (vpT := vpT) vpEncFn

theorem cInTransitE_eval [DecidableEq T] [DecidableEq E] {Γ'} (L : ℕ) (s : Expr OO Γ' CG)
    (qParty : Expr OO Γ' .bool) (c : Expr OO Γ' hdrCtTy) (ρ : Env Γ') (st : GS) (Q : Party)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·)) (hL : st.trans.length ≤ L)
    (hs : s.eval ρ = gE st) (hq : qParty.eval ρ = partyEnc Q) :
    (cInTransitE L s qParty c).eval ρ = (st.inTransit Q (c.eval ρ)).map cRecEnc := by
  simp only [cInTransitE, GameState.inTransit, cGsTrans, cRecPos, posSender, cRecCt, Expr.eval,
    Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, boolEq_eval, hs, hq, cGsEnc,
    List.take_of_length_le (show (st.trans.map cRecEnc).length ≤ L by simpa using hL)]
  rw [find?_map_eq]; congr 2; funext ⟨⟨sender, ep, idx⟩, msg, ct⟩
  rw [hdrCtEqE_eval _ _ _ heqT heqE]
  cases sender <;> cases Q <;> (by_cases h : ct = c.eval ρ <;>
    simp [cRecEnc, posEnc, partyEnc, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, h])

@[expose] def compTblEnc (l : List Pos) : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) :=
  ((fun ep idx => l.contains ⟨.A, ep, idx⟩), (fun ep idx => l.contains ⟨.B, ep, idx⟩))

section BookkeepingEvalO'
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}

section BookkeepingEvalG
variable {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'

theorem cSafeChE_eval (Δ : ℕ) (s : Ex CG) (p : Ex .bool) (ρ : Env Γ') (st : GS) (P : Party)
    (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P) :
    (cSafeChE Δ s p).eval ρ = st.safeCh Δ P := by
  simp only [cSafeChE, Expr.eval, hs, hp, healedByE_eval]
  cases P <;> simp [GameState.safeCh, cGsTL, cGsEpoch, pGet, Expr.eval, Expr.v0, cGsEnc, partyEnc]

theorem cSafeInjE_eval (Δ : ℕ) (s : Ex CG) (ρ : Env Γ') (st : GS) (hs : s.eval ρ = gE st) :
    (cSafeInjE Δ s).eval ρ = st.safeInj Δ := by
  simp [cSafeInjE, GameState.safeInj, cGsTL, cGsEpoch, Expr.eval, Expr.v0, hs, cGsEnc]

theorem cLeakE_eval (s : Ex CG) (l : Ex .nat) (ρ : Env Γ') (st : GS) (hs : s.eval ρ = gE st) :
    (cLeakE s l).eval ρ = gE (st.leak (l.eval ρ)) := by
  simp [cLeakE, cGsMk, GameState.leak, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.eval, Expr.v0, hs, cGsEnc]

theorem cEpMgmtE_eval (Δ qep : ℕ) (s : Ex CG) (p bad : Ex .bool) (ρ : Env Γ') (st : GS)
    (P : Party) (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P) :
    (cEpMgmtE Δ qep s p bad).eval ρ = (st.epMgmt Δ qep P (bad.eval ρ)).map gE := by
  unfold cEpMgmtE GameState.epMgmt; rw [letE_eval,
    show (Expr.pair s (.pair p bad)).eval ρ = (gE st, partyEnc P, bad.eval ρ) by simp [Expr.eval, hs, hp]]
  set ρ₁ := Env.cons (t := .prod CG (.prod .bool .bool)) (gE st, partyEnc P, bad.eval ρ) ρ
  have hEp : (pGet (cGsEpoch (.fst (Expr.v0 (O := O')))) (.fst (.snd .v0))).eval ρ₁ = st.epoch P := by
    cases P <;> rfl
  rw [ite_eval, sendsInE_eval _ _ ρ₁ P rfl]; simp only [Expr.eval, hEp]
  by_cases h1 : P.sendsIn (st.epoch P + 1)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : qep < st.epoch P + 1
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      have hLeak : (cLeakE (.fst (Expr.v0 (O := O'))) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))).eval ρ₁ =
          gE (st.leak (st.epoch P + 1)) := by
        rw [cLeakE_eval vpEncFn (.fst .v0) _ ρ₁ st rfl]; simp only [Expr.eval, hEp]
      simp only [cSafeChE_eval vpEncFn Δ (.fst (Expr.v0 (O := O'))) (.fst (.snd .v0)) ρ₁ st P rfl rfl,
        hLeak, show (Expr.v0 (O := O')).eval ρ₁ = (gE st, partyEnc P, bad.eval ρ) from rfl]
      set st₁ := if (bad.eval ρ && !st.safeCh Δ P) = true then st.leak (st.epoch P + 1) else st
      rw [show (if (bad.eval ρ && !st.safeCh Δ P) = true then gE (st.leak (st.epoch P + 1)) else gE st) =
        gE st₁ by dsimp [st₁]; split_ifs <;> rfl]
      cases P <;> simp [ρ₁, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
        cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, pGet, pSet, cGsEnc, partyEnc, Function.update, Expr.eval, Expr.v0, Expr.v1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : qep < st.epoch P <;> simp [ρ₁, h2, Expr.eval, Expr.v0]

private theorem cCompSetE_eval (m : Ex compTblT) (pos : Ex posTy) (val : Bool) (ρ : Env Γ')
    (l l' : List Pos) (p₀ : Pos) (hm : m.eval ρ = compTblEnc l) (hpos : pos.eval ρ = posEnc p₀)
    (hSpec : ∀ p : Pos, l'.contains p = if p = p₀ then val else l.contains p) :
    (cCompSetE m pos (.bool val)).eval ρ = compTblEnc l' := by
  rcases p₀ with ⟨sender, ep₀, idx₀⟩
  cases sender <;>
    (simp only [cCompSetE, compTblEnc, posSender, posEpoch, posIdx, pGet, pSet, hm, hpos, posEnc,
       partyEnc, Expr.eval, Expr.v0, Env.get_cons_zero, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq]
     constructor <;> funext ep idx <;> rw [hSpec] <;>
       by_cases hep : ep = ep₀ <;> by_cases hidx : idx = idx₀ <;> simp [hep, hidx])

theorem cCompInsertE_eval (m : Ex compTblT) (pos : Ex posTy) (ρ : Env Γ') (l : List Pos) (p₀ : Pos)
    (hm : m.eval ρ = compTblEnc l) (hpos : pos.eval ρ = posEnc p₀) :
    (cCompInsertE m pos).eval ρ = compTblEnc (p₀ :: l) :=
  cCompSetE_eval m pos true ρ l (p₀ :: l) p₀ hm hpos fun p => by
    by_cases hp : p = p₀ <;> (rw [Bool.eq_iff_iff]; simp [hp])

theorem cCompDeleteE_eval (m : Ex compTblT) (pos : Ex posTy) (ρ : Env Γ') (l : List Pos) (p₀ : Pos)
    (hm : m.eval ρ = compTblEnc l) (hpos : pos.eval ρ = posEnc p₀) :
    (cCompDeleteE m pos).eval ρ = compTblEnc (l.filter (· != p₀)) :=
  cCompSetE_eval m pos false ρ l (l.filter (· != p₀)) p₀ hm hpos fun p => by
    by_cases hp : p = p₀ <;> (rw [Bool.eq_iff_iff]; simp [hp])

theorem cCompContainsE_eval (L : ℕ) (s : Ex CG) (pos : Ex posTy) (ρ : Env Γ') (st : GS)
    (pos₀ : Pos) (_hComp : st.comp.dedup.length ≤ L) (hs : s.eval ρ = gE st)
    (hpos : pos.eval ρ = posEnc pos₀) : (cCompContainsE L s pos).eval ρ = st.comp.contains pos₀ := by
  rcases pos₀ with ⟨sender, ep, idx⟩
  cases sender <;> simp [cCompContainsE, cGsComp, posSender, posEpoch, posIdx, pGet,
    hs, hpos, cGsEnc, posEnc, partyEnc, Expr.eval, Expr.v0]

theorem cRecordE_eval (L Δ : ℕ) (s : Ex CG) (p : Ex .bool) (st' : Ex vpT) (r : Ex cRecTy)
    (isChall : Ex .bool) (ρ : Env Γ') (st : GS) (P : Party) (st₀ : VPt)
    (rec_ : Record M (Header T × E)) (_hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P)
    (hst : st'.eval ρ = vpEncFn st₀) (hr : r.eval ρ = cRecEnc rec_) :
    (cRecordE L Δ s p st' r isChall).eval ρ = gE (st.record Δ P st₀ rec_ (isChall.eval ρ)) := by
  unfold cRecordE; rw [letE_eval,
    show (Expr.pair s (.pair p (.pair st' (.pair r isChall)))).eval ρ =
      (gE st, partyEnc P, vpEncFn st₀, cRecEnc rec_, isChall.eval ρ) by simp [Expr.eval, hs, hp, hst, hr]]
  set ρ₁ := Env.cons (t := .prod CG (.prod .bool (.prod vpT (.prod cRecTy .bool))))
    (gE st, partyEnc P, vpEncFn st₀, cRecEnc rec_, isChall.eval ρ) ρ
  simp only [cGsMk, Expr.eval, cSafeChE_eval vpEncFn Δ (.fst (Expr.v0 (O := O'))) (.fst (.snd .v0)) ρ₁ st P rfl rfl,
    cCompInsertE_eval (cGsComp (.fst (Expr.v0 (O := O')))) (cRecPos (.fst (.snd (.snd (.snd .v0))))) ρ₁ st.comp rec_.pos rfl rfl]
  cases P <;> cases hch : isChall.eval ρ <;> cases hsafe : st.safeCh Δ _ <;>
    simp [ρ₁, GameState.record, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
      cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cRecPos, posIdx, pSet, hch, hsafe, cGsEnc, compTblEnc,
      cRecEnc, posEnc, partyEnc, Function.update, Expr.eval, Expr.v0]

theorem cGsSetWin_eval (s : Ex CG) (w : Ex .bool) (ρ : Env Γ') (st : GS) (hs : s.eval ρ = gE st) :
    (cGsSetWin s w).eval ρ = gE { st with win := w.eval ρ } := by
  simp [cGsSetWin, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp,
    cGsMaxAcc, cGsLeaks, cGsCorrs, hs, cGsEnc, Expr.eval, Expr.v0]

theorem cGsSetStP_eval (s : Ex CG) (p : Ex .bool) (st' : Ex vpT) (ρ : Env Γ') (st : GS)
    (P : Party) (st₀ : VPt) (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P)
    (hst : st'.eval ρ = vpEncFn st₀) :
    (cGsSetStP s p st').eval ρ = gE { st with st := Function.update st.st P st₀ } := by
  cases P <;> simp [cGsSetStP, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, pSet, hs, hp, hst, cGsEnc, partyEnc, Function.update, Expr.eval, Expr.v0]

theorem cDeleteE_eval (L : ℕ) (s : Ex CG) (pos : Ex posTy) (ρ : Env Γ') (st : GS) (p : Pos)
    (hTrans : st.trans.length ≤ L) (hChall : st.chall.length ≤ L) (_hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = gE st) (hp : pos.eval ρ = posEnc p) :
    (cDeleteE L s pos).eval ρ = gE (st.delete p) := by
  unfold cDeleteE; rw [letE_eval, show (Expr.pair s pos).eval ρ = (gE st, posEnc p) by simp [Expr.eval, hs, hp]]
  set ρ₁ := Env.cons (t := .prod CG posTy) (gE st, posEnc p) ρ
  simp only [GameState.delete, cGsMk, Expr.eval, cCompDeleteE_eval (cGsComp (.fst (Expr.v0 (O := O')))) (.snd .v0) ρ₁ st.comp p rfl rfl]
  simp only [ρ₁, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsMaxAcc,
    cGsLeaks, cGsCorrs, cRecPos, compTblEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, posEq_eval, cGsEnc,
    List.take_of_length_le (show (st.trans.map cRecEnc).length ≤ L by simpa using hTrans),
    List.take_of_length_le (show (st.chall.map posEnc).length ≤ L by simpa using hChall)]
  rw [foldr_filter_map, foldr_filter_map]; simp [cRecEnc, posDec_posEnc, bne]

theorem cAcceptE_eval (L : ℕ) (s : Ex CG) (p : Ex .bool) (st' : Ex vpT) (pos : Ex posTy)
    (ρ : Env Γ') (st : GS) (P : Party) (st₀ : VPt) (pos₀ : Pos)
    (hTrans : st.trans.length ≤ L) (hChall : st.chall.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P)
    (hst : st'.eval ρ = vpEncFn st₀) (hpos : pos.eval ρ = posEnc pos₀) :
    (cAcceptE L s p st' pos).eval ρ = gE (st.accept P st₀ pos₀) := by
  simp only [cAcceptE, cGsMk, Expr.eval, cDeleteE_eval vpEncFn L s pos ρ st pos₀ hTrans hChall hComp hs hpos, hp, hst, hpos]
  cases P <;>
  · simp [GameState.accept, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
      cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, posEpoch, posIdx, pGet, pSet, maxAccGet, maxAccSet,
      maxN_eval, cGsEnc, posEnc, partyEnc, Function.update, Expr.eval, Expr.v0]
    funext j; split_ifs with hj <;> simp [hj]

theorem cChallContainsE_eval (L : ℕ) (s : Ex CG) (pos : Ex posTy) (ρ : Env Γ') (st : GS)
    (pos₀ : Pos) (hChall : st.chall.length ≤ L) (hs : s.eval ρ = gE st)
    (hpos : pos.eval ρ = posEnc pos₀) : (cChallContainsE L s pos).eval ρ = st.chall.contains pos₀ := by
  simp only [cChallContainsE, cGsChall, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
    Env.get_cons_succ, posEq_eval, hs, hpos, cGsEnc, any_map_eq, posDec_posEnc,
    List.take_of_length_le (show (st.chall.map posEnc).length ≤ L by simpa using hChall)]
  exact any_beq_eq_contains pos₀ st.chall

theorem cMustBeCorrectE_eval (L maxSkip : ℕ) (s : Ex CG) (p : Ex .bool) (r : Ex cRecTy)
    (ρ : Env Γ') (st : GS) (P : Party) (rec_ : Record M (Header T × E))
    (hComp : st.comp.dedup.length ≤ L) (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P)
    (hr : r.eval ρ = cRecEnc rec_) :
    (cMustBeCorrectE L maxSkip s p r).eval ρ = st.mustBeCorrect maxSkip P rec_ := by
  simp only [cMustBeCorrectE, Expr.eval, hs, hp, hr, leN_eval]
  rw [cCompContainsE_eval vpEncFn L _ _ _ st rec_.pos hComp rfl rfl]
  cases P <;> simp [GameState.mustBeCorrect, cRecPos, posIdx, posEpoch, maxAccGet, pGet,
    cGsMaxAcc, cGsEnc, cRecEnc, posEnc, partyEnc, Expr.eval, Expr.v0]

theorem cTrivialE_eval (L Δ : ℕ) (s : Ex CG) (pos : Ex posTy) (ρ : Env Γ') (st : GS) (pos₀ : Pos)
    (hTrans : st.trans.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = gE st) (hpos : pos.eval ρ = posEnc pos₀) :
    (cTrivialE L Δ s pos).eval ρ = st.trivial Δ pos₀ := by
  simp only [cTrivialE, Expr.eval, hs, hpos, orE_eval, healedByE_eval]
  rw [cCompContainsE_eval vpEncFn L _ _ _ st pos₀ hComp rfl rfl]
  simp [GameState.trivial, cGsTrans, cGsTL, cRecPos, posEpoch, Expr.eval, Expr.v0, Expr.v1, posEq_eval,
    cGsEnc, List.take_of_length_le (show (st.trans.map cRecEnc).length ≤ L by simpa using hTrans),
    Function.comp_def, cRecEnc, posDec_posEnc]; rfl

theorem cCorrAllowedE_eval (L : ℕ) (s : Ex CG) (p : Ex .bool) (ρ : Env Γ') (st : GS) (P : Party)
    (hTrans : st.trans.length ≤ L) (hChall : st.chall.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P) :
    (cCorrAllowedE L s p).eval ρ = st.corrAllowed P := by
  unfold cCorrAllowedE GameState.corrAllowed; rw [letE_eval,
    show (Expr.pair s p).eval ρ = (gE st, partyEnc P) by simp [Expr.eval, hs, hp]]
  set ρ₁ := Env.cons (t := .prod CG .bool) (gE st, partyEnc P) ρ
  simp only [Expr.eval, show (cGsChall (.fst (Expr.v0 (O := O')))).eval ρ₁ = st.chall.map posEnc from rfl,
    show (cGsTrans (.fst (Expr.v0 (O := O')))).eval ρ₁ = st.trans.map cRecEnc from rfl,
    List.take_of_length_le (show (st.chall.map posEnc).length ≤ L by simpa using hChall),
    List.take_of_length_le (show (st.trans.map cRecEnc).length ≤ L by simpa using hTrans)]
  congr 1 <;> (congr 1; rw [any_map_eq]; congr 1)
  · funext pos; simp [ρ₁, posSender, otherE, posEnc, ← partyEnc_other, partyEnc_beq, Expr.eval, Expr.v0, Expr.v1]
  · funext r
    simp only [cCompContainsE_eval vpEncFn (O' := O') L (.fst .v1) (cRecPos .v0) (Env.cons (t := cRecTy) (cRecEnc r) ρ₁) st r.pos hComp rfl rfl]
    simp [ρ₁, cRecPos, posSender, otherE, cRecEnc, posEnc, ← partyEnc_other, partyEnc_beq, Expr.eval, Expr.v0, Expr.v1]

theorem foldr_cCompInsert_map (pE : Expr O' (cRecTy :: compTblT :: Γ') .bool) (ρ₁ : Env Γ')
    (P : Party) (hpE : ∀ x acc, pE.eval (.cons x (.cons acc ρ₁)) = partyEnc P)
    (trs : List (Record M (Header T × E))) (l₀ : List Pos) :
    List.foldr
      (fun x acc =>
        if (boolEq (posSender (cRecPos .v0)) (otherE pE)).eval (.cons x (.cons acc ρ₁)) = true then
          (cCompInsertE (O' := O') .v1 (cRecPos .v0)).eval (.cons x (.cons acc ρ₁))
        else (Expr.v1 (O := O')).eval (.cons x (.cons acc ρ₁)))
      (compTblEnc l₀) (trs.map cRecEnc) =
    compTblEnc ((trs.filter (fun r => r.pos.sender == P.other)).map Record.pos ++ l₀) := by
  induction trs with
  | nil => rfl
  | cons r trs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    rw [show (boolEq (posSender (cRecPos .v0)) (otherE pE)).eval
        (.cons (cRecEnc r) (.cons (compTblEnc ((trs.filter (fun r => r.pos.sender == P.other)).map Record.pos ++ l₀)) ρ₁)) =
        (r.pos.sender == P.other) by
      simp [boolEq_eval, otherE, hpE, cRecPos, posSender, cRecEnc, posEnc, ← partyEnc_other, partyEnc_beq, Expr.eval, Expr.v0]]
    by_cases hr : (r.pos.sender == P.other) = true
    · simp only [hr, ↓reduceIte, List.filter_cons_of_pos, List.map_cons, List.cons_append]
      exact cCompInsertE_eval (O' := O') .v1 (cRecPos .v0) _ _ r.pos rfl rfl
    · simp [hr, Expr.eval, Expr.v1]

theorem cAfterCorrE_eval (L : ℕ) (s : Ex CG) (p : Ex .bool) (ρ : Env Γ') (st : GS) (P : Party)
    (hTrans : st.trans.length ≤ L)
    (_hCompU : ∃ U : List Pos, U.length ≤ L ∧ (∀ r ∈ st.trans, r.pos ∈ U) ∧ (∀ p ∈ st.comp, p ∈ U))
    (hs : s.eval ρ = gE st) (hp : p.eval ρ = partyEnc P) :
    (cAfterCorrE L s p).eval ρ = gE (st.afterCorr P) := by
  unfold cAfterCorrE; rw [letE_eval, show (Expr.pair s p).eval ρ = (gE st, partyEnc P) by simp [Expr.eval, hs, hp]]
  set ρ₁ := Env.cons (t := .prod CG .bool) (gE st, partyEnc P) ρ
  simp only [cLeakE, maxOptE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.eval, maxN_eval]
  rw [show ((Expr.v0 (O := O')).eval ρ₁).1.2.2.2.2.2.2.1 = st.trans.map cRecEnc from rfl,
    List.take_of_length_le (show (st.trans.map cRecEnc).length ≤ L by simpa using hTrans),
    show ((Expr.v0 (O := O')).eval ρ₁).1.2.2.2.2.2.2.2.2.1 = compTblEnc st.comp from rfl,
    foldr_cCompInsert_map (O' := O') (.snd .v2) ρ₁ P (fun _ _ => rfl) st.trans st.comp]
  cases P <;> (simp only [ρ₁, GameState.afterCorr, GameState.leak, maxOpt, pGet, partyEnc, cGsEnc,
    compTblEnc, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; cases st.tL <;> rfl)

theorem cCanonE_eval (L : ℕ) (tStar : Ex .nat) (s : Ex CG) (ρ : Env Γ') (st : GS)
    (hLeaks : st.leaks.length ≤ L) (hs : s.eval ρ = gE st) :
    (cCanonE L tStar s).eval ρ = canon (tStar.eval ρ) st := by
  simp only [cCanonE, canon, cGsLeaks, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, hs, cGsEnc, List.take_of_length_le hLeaks]
  rw [← foldr_filter_max? (tStar.eval ρ) st.leaks]; congr 1; funext x acc
  by_cases h : x < tStar.eval ρ
  · cases acc <;> simp [h, maxN_eval, Expr.eval]
  · simp [h]

theorem cAuthOKE_eval (L Δ : ℕ) (tLStar : Ex (.opt .nat)) (tStar : Ex .nat) (s : Ex CG)
    (ρ : Env Γ') (st : GS) (hLeaks : st.leaks.length ≤ L) (hCorrs : st.corrs.length ≤ L)
    (hs : s.eval ρ = gE st) :
    (cAuthOKE L Δ tLStar tStar s).eval ρ = authLosingConditionsAvoided Δ (tLStar.eval ρ) (tStar.eval ρ) st := by
  unfold cAuthOKE authLosingConditionsAvoided; rw [letE_eval,
    show (Expr.pair tLStar (.pair tStar s)).eval ρ = (tLStar.eval ρ, tStar.eval ρ, gE st) by simp [Expr.eval, hs]]
  set ρ₁ := Env.cons (t := (.prod (.opt .nat) (.prod .nat CG) : Ty S)) (tLStar.eval ρ, tStar.eval ρ, gE st) ρ
  rw [and_eval, and_eval, and_eval, validGuessE_eval Δ (.fst .v0) (.fst (.snd .v0)) ρ₁, optNatEqE_eval,
    cCanonE_eval vpEncFn L _ _ ρ₁ st hLeaks rfl]
  congr 1
  · congr 1
    rw [not_eval, anyB_eval, show (cGsLeaks (.snd (.snd (Expr.v0 (O := O'))))).eval ρ₁ = st.leaks from rfl,
      List.take_of_length_le hLeaks]
    exact not_any_eq_all_not st.leaks _ _ fun l => by rw [and_eval, ltOptE_eval]; rfl
  · rw [not_eval, anyB_eval, show (cGsCorrs (.snd (.snd (Expr.v0 (O := O'))))).eval ρ₁ =
        st.corrs.map (fun pe => (partyEnc pe.1, pe.2)) from rfl,
      List.take_of_length_le (show (st.corrs.map (fun pe => (partyEnc pe.1, pe.2))).length ≤ L by simpa using hCorrs)]
    exact not_any_map_eq_all_not (fun pe : Party × ℕ => (partyEnc pe.1, pe.2)) st.corrs _ _ fun ⟨P, e⟩ => by
      rw [and_eval, boolEq_eval, receiverOfE_eval, ltOptE_eval]
      simp [ρ₁, partyEnc_beq, Expr.eval, Expr.v0, Expr.v1]

theorem leakDoomE_eval (L : ℕ) (π : Policy) (g g' : Ex CG) (ρ : Env Γ') (st st' : GS)
    (hLeaks : st'.leaks.length ≤ L) (hg : g.eval ρ = gE st) (hg' : g'.eval ρ = gE st') :
    (leakDoomE L π g g').eval ρ = π.leakDoom st st' := by
  unfold leakDoomE Policy.leakDoom; rw [letE_eval, show (Expr.pair g g').eval ρ = (gE st, gE st') by simp [Expr.eval, hg, hg']]
  set ρ₁ := Env.cons (t := .prod CG CG) (gE st, gE st') ρ
  rw [orE_eval, and_eval, anyB_eval, anyB_eval, show (cGsLeaks (.snd (Expr.v0 (O := O')))).eval ρ₁ = st'.leaks from rfl,
    List.take_of_length_le hLeaks]
  congr 1
  · congr 1; funext l; rw [and_eval, ltOptE_eval, optNatLit_eval]; rfl
  · congr 1
    · congr 1; funext l; rw [leN_eval]; rfl
    · cases Party.senderOf π.tStar <;> simp [ρ₁, pGet, cGsEpoch, cGsEnc, partyEnc, Expr.eval, Expr.v0]

theorem corrDoomE_eval (π : Policy) (g : Ex CG) (p : Ex .bool) (ρ : Env Γ') (st : GS) (P : Party)
    (hg : g.eval ρ = gE st) (hp : p.eval ρ = partyEnc P) :
    (corrDoomE π g p).eval ρ = π.corrDoom st P := by
  unfold corrDoomE Policy.corrDoom; rw [letE_eval, show (Expr.pair g p).eval ρ = (gE st, partyEnc P) by simp [Expr.eval, hg, hp]]
  set ρ₁ := Env.cons (t := .prod CG .bool) (gE st, partyEnc P) ρ
  rw [and_eval, boolEq_eval, show (Expr.snd (Expr.v0 (O := O'))).eval ρ₁ = partyEnc P from rfl,
    show (Expr.bool (O := O') (partyEnc (Party.receiverOf π.tStar))).eval ρ₁ = partyEnc (Party.receiverOf π.tStar) from rfl, partyEnc_beq]
  congr 1; cases hAuth : π.auth
  · simp only [Bool.false_eq_true, ↓reduceIte, and_eval, leN_eval, maxN_eval]
    cases P <;> simp [ρ₁, pGet, cGsEpoch, cGsEnc, partyEnc, Expr.eval, Expr.v0]
  · simp only [↓reduceIte, ltOptE_eval, optNatLit_eval]
    cases P <;> simp [ρ₁, pGet, cGsEpoch, cGsEnc, partyEnc, Expr.eval, Expr.v0]

end BookkeepingEvalG

theorem authOutE_eval {hsT : Ty S} {HS : Type} (hsEncFn : HS → hsT.denote) {Γ'} (L Δ : ℕ) (π : Policy)
    (es : Expr O' Γ' (esTy vpT hsT)) (ρ : Env Γ') (es₀ : EState VPt M (Header T × E) HS)
    (hLeaks : es₀.g.leaks.length ≤ L) (hCorrs : es₀.g.corrs.length ≤ L)
    (hes : es.eval ρ = esEnc (vpT := vpT) (hsT := hsT) vpEncFn hsEncFn es₀) :
    (authOutE L Δ π es).eval ρ = authOut Δ π es₀ := by
  unfold authOutE authOut; rw [letE_eval, hes]
  set ρ₁ := Env.cons (t := esTy vpT hsT) (esEnc (vpT := vpT) (hsT := hsT) vpEncFn hsEncFn es₀) ρ
  rw [and_eval, and_eval, cAuthOKE_eval vpEncFn (O' := O') L Δ (optNatLit π.tL) (.nat π.tStar) (esG .v0) ρ₁ es₀.g hLeaks hCorrs rfl]
  simp [ρ₁, optNatLit_eval, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0]

theorem privValidE_eval {hsT : Ty S} {HS : Type} (hsEncFn : HS → hsT.denote) {Γ'} (L Δ : ℕ) (π : Policy)
    (es : Expr O' Γ' (esTy vpT hsT)) (ρ : Env Γ') (es₀ : EState VPt M (Header T × E) HS)
    (hLeaks : es₀.g.leaks.length ≤ L)
    (hes : es.eval ρ = esEnc (vpT := vpT) (hsT := hsT) vpEncFn hsEncFn es₀) :
    (privValidE L Δ π es).eval ρ = privValid Δ π es₀ := by
  unfold privValidE privValid; rw [letE_eval, hes]
  set ρ₁ := Env.cons (t := esTy vpT hsT) (esEnc (vpT := vpT) (hsT := hsT) vpEncFn hsEncFn es₀) ρ
  rw [and_eval, and_eval, validGuessE_eval, optNatEqE_eval,
    cCanonE_eval vpEncFn (O' := O') L (.nat π.tStar) (esG .v0) ρ₁ es₀.g hLeaks rfl]
  simp [ρ₁, optNatLit_eval, esAbort, esEnc, Expr.eval, Expr.v0]

end BookkeepingEvalO'
end BookkeepingEval
end Bookkeeping

/-! ## Costed hooks and engine handlers -/

section Handlers

@[expose, reducible] def vpTblTy {γvT svT ssvT rsvT : Ty S} : Ty S :=
  vpTy γvT svT ssvT (.tbl (.opt rsvT))

local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)

@[expose] def vpTblEnc {γvT svT ssvT rsvT : Ty S}
    (p : VP γvT.denote T svT.denote ssvT.denote rsvT.denote) : (vpT' γvT svT ssvT rsvT).denote :=
  vpEnc (vrT := .tbl (.opt rsvT)) id p

section ESUpdate
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {vpT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "ET" => esTy vpT hsT

@[expose] def esSetG (es : Ex ET) (g : Ex (cGsTy vpT)) : Ex ET :=
  rdslExpr => letE (raw es, raw g) (fun (es0, g0) => esMk g0 (esH es0) (esAbort es0))

@[expose] def esSetH (es : Ex ET) (h : Ex hsT) : Ex ET :=
  rdslExpr => letE (raw es, raw h) (fun (es0, h0) => esMk (esG es0) h0 (esAbort es0))

@[expose] def esSetAbort (es : Ex ET) (abort : Ex .bool) : Ex ET :=
  rdslExpr => letE (raw es, raw abort) (fun (es0, ab0) => esMk (esG es0) (esH es0) ab0)

end ESUpdate

@[expose] def mkPartiesE {O' : Ops S} {γvT svT ssvT rsvT : Ty S} {Γ'}
    (γA γB : Expr O' Γ' γvT) (σ : Expr O' Γ' svT) (ssB : Expr O' Γ' ssvT)
    (rsA : Expr O' Γ' rsvT) :
    Expr O' Γ' (.prod (vpT' γvT svT ssvT rsvT) (vpT' γvT svT ssvT rsvT)) :=
  rdslExpr => letE (raw γA, raw γB, raw σ, raw ssB, raw rsA) (fun (γA0, γB0, σ0, ssB0, rsA0) =>
    (vpMk (bool (partyEnc .A)) σ0 none (tset (tconst none) 0 (some rsA0)) γA0 none 0,
     vpMk (bool (partyEnc .B)) σ0 (some ssB0) (tconst none) γB0 none 0))

@[expose] def realPartyE {O' : Ops S} {γvT svT ssvT vrT : Ty S} {Γ'}
    (vp : Expr O' Γ' (vpTy γvT svT ssvT vrT)) (γ : Expr O' Γ' (.base .γ))
    (σ : Expr O' Γ' (.base .sig)) (vS : Expr O' Γ' (.opt (.base .ss)))
    (vR : Expr O' Γ' (.tbl (.opt (.base .rs)))) : Expr O' Γ' psTy :=
  rdslExpr => letE (raw vp, raw γ, raw σ, raw vS, raw vR) (fun (vp0, γ0, σ0, vS0, vR0) =>
    vpMk (vpId vp0) σ0 vS0 vR0 γ0 (vpTcur vp0) (vpTcurNat vp0))

/-- Costed hooks bundle for `CryptoGames.SM.Engine.Hooks`. -/
structure HooksC (O' : Ops S) {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    (I' : Iface S (unifSpec + TSpec)) (γvT svT ssvT rsvT hsT : Ty S) where
  startSend : ∀ {Γ'}, Expr O' Γ' hsT → Expr O' Γ' (cGsTy (vpT' γvT svT ssvT rsvT)) →
    Expr O' Γ' .bool → Expr O' Γ' .nat → Expr O' Γ' γvT → Expr O' Γ' svT →
    Expr O' Γ' (.opt (.base .ccoins)) →
    Comp O' I' Γ' (.prod (.opt (.prod γvT (.prod (.base .t) (.prod svT ssvT)))) hsT)
  startRecv : ∀ {Γ'}, Expr O' Γ' hsT → Expr O' Γ' (cGsTy (vpT' γvT svT ssvT rsvT)) →
    Expr O' Γ' .bool → Expr O' Γ' .nat → Expr O' Γ' γvT → Expr O' Γ' svT →
    Expr O' Γ' (.base .t) → Comp O' I' Γ' (.prod (.opt (.opt (.prod γvT (.prod svT rsvT)))) hsT)
  fsSend : ∀ {Γ'}, Expr O' Γ' hsT → Expr O' Γ' (cGsTy (vpT' γvT svT ssvT rsvT)) →
    Expr O' Γ' .bool → Expr O' Γ' .nat → Expr O' Γ' ssvT → Expr O' Γ' hdrTy →
    Expr O' Γ' (.base .msg) → Expr O' Γ' (.opt (.prod (.base .msg) (.base .msg))) →
    Comp O' I' Γ' (.prod (.opt (.prod ssvT (.base .ct))) hsT)
  fsRecv : ∀ {Γ'}, Expr O' Γ' hsT → Expr O' Γ' (cGsTy (vpT' γvT svT ssvT rsvT)) →
    Expr O' Γ' .bool → Expr O' Γ' .nat → Expr O' Γ' rsvT → Expr O' Γ' hdrTy →
    Expr O' Γ' (.base .ct) → Expr O' Γ' (.opt cRecTy) →
    Comp O' I' Γ' (.prod (.opt (.opt (.prod rsvT (.prod .nat (.base .msg))))) hsT)
  commit : ∀ {Γ'}, Expr O' Γ' hsT → Expr O' Γ' (cGsTy (vpT' γvT svT ssvT rsvT)) →
    Expr O' Γ' .bool → Expr O' Γ' (vpT' γvT svT ssvT rsvT) →
    Expr O' Γ' (vpT' γvT svT ssvT rsvT) → Comp O' I' Γ' (.prod (.opt (vpT' γvT svT ssvT rsvT)) hsT)
  reveal : ∀ {Γ'}, Expr O' Γ' hsT → Expr O' Γ' (cGsTy (vpT' γvT svT ssvT rsvT)) →
    Expr O' Γ' .bool → Expr O' Γ' (vpT' γvT svT ssvT rsvT) → Comp O' I' Γ' (.prod (.opt psTy) hsT)

/-- Expression bundle for `SM.Config M` in the costed SM engine. -/
structure ConfigEC (O' : Ops S) where
  deliverWin : Bool
  injectFullE : ∀ {Γ'}, Expr O' Γ' .nat → Expr O' Γ' .bool
  challOKE : ∀ {Γ'}, Expr O' Γ' .nat → Expr O' Γ' .bool
  challMsgE : ∀ {Γ'}, Expr O' Γ' .nat → Expr O' Γ' .bool →
    Expr O' Γ' (.base .msg) → Expr O' Γ' (.base .msg) → Expr O' Γ' (.base .msg)

@[expose] def modeCfgEC (O' : Ops S) (mo : Mode) : ConfigEC O' where
  deliverWin := false
  injectFullE e := if mo.auth then .eqN e (.nat mo.tStar) else .bool false
  challOKE e := if mo.auth then .bool false else .eqN e (.nat mo.tStar)
  challMsgE _ b m₀ m₁ := .ite b m₁ m₀

variable {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

section HandlerDefs
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  (hk : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT)
local notation "VT" => vpT' γvT svT ssvT rsvT

@[expose] def vSendStep1C {Γ'} (h : Expr OO Γ' hsT) (ctx : Expr OO Γ' (cGsTy VT))
    (p : Expr OO Γ' .bool) (s : Expr OO Γ' VT) (r : Expr OO Γ' (.opt (.base .ccoins))) :
    Comp OO I' Γ' (.prod (.opt VT) hsT) :=
  rdsl do
    (h0, ctx0, p0, s0, r0) ← return (raw h, raw ctx, raw p, raw s, raw r)
    if sendsInE (vpId s0) (vpTcurNat s0 + 1) then
      (res, h1) ← hk.startSend h0 ctx0 p0 (vpTcurNat s0 + 1) (vpΓ s0) (vpRoot s0) r0
      match res with
      | none => return (none, h1)
      | some (γ', T', σ', ss) =>
        let s1 := vpMk (vpId s0) σ' (some ss) (vpVR s0) γ' (some T') (vpTcurNat s0 + 1)
        return (some s1, h1)
    else return (some s0, h0)

@[expose] def vSendC {Γ'} (h : Expr OO Γ' hsT) (ctx : Expr OO Γ' (cGsTy VT))
    (p : Expr OO Γ' .bool) (s : Expr OO Γ' VT) (m : Expr OO Γ' (.base .msg))
    (pair : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO Γ' (.opt (.base .ccoins))) :
    Comp OO I' Γ' (.prod (.opt (.prod VT hdrCtTy)) hsT) :=
  rdsl do
    (h0, ctx0, p0, s0, m0, pair0, r0) ←
      return (raw h, raw ctx, raw p, raw s, raw m, raw pair, raw r)
    (step1, h1) ← vSendStep1C hk h0 ctx0 p0 s0 r0
    match step1 with
    | none => return (none, h1)
    | some s1 =>
      let hdr := (vpTcurNat s1, vpTcur s1)
      match vpVS s1 with
      | none => return (some (s1, hdr, Expr.op (O := OO) CKAOp.defaultE ()), h1)
      | some v =>
        (res, h2) ← hk.fsSend h1 ctx0 p0 (vpTcurNat s1) v hdr m0 pair0
        match res with
        | none => return (none, h2)
        | some (v', ct) => return (some (vpSetVS s1 (some v'), hdr, ct), h2)

@[expose] def vRecvStep1C {Γ'} (h : Expr OO Γ' hsT) (ctx : Expr OO Γ' (cGsTy VT))
    (p : Expr OO Γ' .bool) (s : Expr OO Γ' VT) (c : Expr OO Γ' hdrCtTy) :
    Comp OO I' Γ' (.prod (.opt (.opt VT)) hsT) :=
  rdsl do
    (h0, ctx0, p0, s0, c0) ← return (raw h, raw ctx, raw p, raw s, raw c)
    let t0 := c0.1.1
    if t0 == vpTcurNat s0 + 1 then
      match c0.1.2 with
      | none => return (some none, h0)
      | some Tn =>
        (res, h1) ← hk.startRecv h0 ctx0 p0 t0 (vpΓ s0) (vpRoot s0) Tn
        match res with
        | none => return (none, h1)
        | some inner =>
          match inner with
          | none => return (some none, h1)
          | some (γ', σ', rs) =>
            let s1 := vpMk (vpId s0) σ' (vpVS s0) (tset (vpVR s0) t0 (some rs)) γ' (vpTcur s0) t0
            return (some (some s1), h1)
    else return (some (some s0), h0)

@[expose] def vRecvC {Γ'} (h : Expr OO Γ' hsT) (ctx : Expr OO Γ' (cGsTy VT))
    (p : Expr OO Γ' .bool) (s : Expr OO Γ' VT) (c : Expr OO Γ' hdrCtTy)
    (rec_ : Expr OO Γ' (.opt cRecTy)) :
    Comp OO I' Γ' (.prod (.opt (.opt (.prod VT (.prod .nat (.prod .nat (.base .msg)))))) hsT) :=
  rdsl do
    (h0, ctx0, p0, s0, c0, rec0) ← return (raw h, raw ctx, raw p, raw s, raw c, raw rec_)
    let t0 := c0.1.1
    if orE (sendsInE (vpId s0) t0) (vpTcurNat s0 + 1 < t0) then return (some none, h0)
    else
      (step1, h1) ← vRecvStep1C hk h0 ctx0 p0 s0 c0
      match step1 with
      | none => return (none, h1)
      | some step1Inner =>
        match step1Inner with
        | none => return (some none, h1)
        | some s1 =>
          match tget (vpVR s1) t0 with
          | none => return (some none, h1)
          | some v =>
            (res, h2) ← hk.fsRecv h1 ctx0 p0 t0 v c0.1 c0.2 rec0
            match res with
            | none => return (none, h2)
            | some resInner =>
              match resInner with
              | none => return (some none, h2)
              | some (v', idx, mOut) =>
                let s2 := vpSetVR s1 (tset (vpVR s1) t0 (some v'))
                return (some (some (s2, t0, idx, mOut)), h2)

@[expose] def commitEC (L : ℕ) {Γ'} (es : Expr OO Γ' (esTy VT hsT))
    (s : Expr OO Γ' (cGsTy VT)) (p : Expr OO Γ' .bool) (old new : Expr OO Γ' VT)
    (pos : Expr OO Γ' posTy) : Comp OO I' Γ' (.prod (.opt (cGsTy VT)) (esTy VT hsT)) :=
  rdsl do
    (es0, s1, p0, old0, new0) ←
      return (raw es, cAcceptE (raw L) (raw s) (raw p) (raw new) (raw pos), raw p, raw old, raw new)
    (res, h') ← hk.commit (esH es0) s1 p0 old0 new0
    match res with
    | none => return (none, esMk (esG es0) h' true)
    | some new' => return (some (cGsSetStP s1 p0 new'), esMk (esG es0) h' (esAbort es0))

@[expose] def transmitEC (L Δ qep : ℕ) (π : Policy) {Γ'} (es : Expr OO Γ' (esTy VT hsT))
    (arg : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    Comp OO I' Γ' (.prod (.opt hdrCtTy) (esTy VT hsT)) :=
  rdsl do
    (es0, (p0, m0, r0)) ← return (raw es, raw arg)
    if orE (esAbort es0) (cGsWin (esG es0)) then return (none, es0)
    else
      match cEpMgmtE (raw Δ) (raw qep) (esG es0) p0 (isSomeE r0) with
      | none => return (none, es0)
      | some s1 =>
        if leakDoomE (raw L) (raw π) (esG es0) s1 then return (none, esSetAbort es0 true)
        else
          (res, h') ← vSendC hk (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
          match res with
          | none => return (none, esMk (esG es0) h' true)
          | some (st', ct) =>
            let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
            let g' := cRecordE (raw L) (raw Δ) s1 p0 st' recE false
            return (some ct, esMk g' h' (esAbort es0))

@[expose] def challEC (L Δ qep : ℕ) (cfg : ConfigEC OO) (π : Policy) {Γ'}
    (es : Expr OO Γ' (esTy VT hsT))
    (arg : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    Comp OO I' Γ' (.prod (.opt hdrCtTy) (esTy VT hsT)) :=
  rdsl do
    (es0, (p0, m0_0, m1_0, r0)) ← return (raw es, raw arg)
    if orE (esAbort es0) (cGsWin (esG es0)) then return (none, es0)
    else
      match cEpMgmtE (raw Δ) (raw qep) (esG es0) p0 (isSomeE r0) with
      | none => return (none, es0)
      | some s1 =>
        if orE (!(cSafeChE (raw Δ) s1 p0)) (!(cfg.challOKE (pGet (cGsEpoch s1) p0))) then return (none, es0)
        else if leakDoomE (raw L) (raw π) (esG es0) s1 then return (none, esSetAbort es0 true)
        else
          let mChall := cfg.challMsgE (pGet (cGsEpoch s1) p0) (cGsB (esG es0)) m0_0 m1_0
          (res, h') ← vSendC hk (esH es0) s1 p0 (pGet (cGsSt s1) p0) mChall (some (m0_0, m1_0)) r0
          match res with
          | none => return (none, esMk (esG es0) h' true)
          | some (st', ct) =>
            let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), mChall, ct)
            let g' := cRecordE (raw L) (raw Δ) s1 p0 st' recE true
            return (some ct, esMk g' h' (esAbort es0))

@[expose] def deliverEC (L maxSkip : ℕ) (cfg : ConfigEC OO) {Γ'}
    (es : Expr OO Γ' (esTy VT hsT)) (arg : Expr OO Γ' (.prod .bool hdrCtTy)) :
    Comp OO I' Γ' (.prod (.opt rrTy) (esTy VT hsT)) :=
  rdsl do
    (es0, (p0, c0)) ← return (raw es, raw arg)
    let s0 := esG es0
    if orE (esAbort es0) (cGsWin s0) then return (none, es0)
    else
      match cInTransitE (raw L) s0 (otherE p0) c0 with
      | none => return (none, es0)
      | some r1 =>
        (res, h') ← vRecvC hk (esH es0) s0 p0 (pGet (cGsSt s0) p0) c0 (some r1)
        match res with
        | none => return (none, esMk s0 h' true)
        | some resInner =>
          match resInner with
          | none =>
            let must := bool cfg.deliverWin && cMustBeCorrectE (raw L) (raw maxSkip) s0 p0 r1
            let g' := if must then cGsSetWin s0 true else s0
            return (some (inl ()), esMk g' h' (esAbort es0))
          | some (st', t', i', m') =>
            let es' := esSetH es0 h'
            (accRes, es_acc) ← commitEC hk (raw L) es' s0 p0 (pGet (cGsSt s0) p0) st' (cRecPos r1)
            match accRes with
            | none => return (none, es_acc)
            | some s_acc =>
              let rPos := cRecPos r1
              let must := bool cfg.deliverWin && cMustBeCorrectE (raw L) (raw maxSkip) s0 p0 r1
              let eqOut :=
                (t' == posEpoch rPos) &&
                  ((i' == posIdx rPos) && Expr.op (O := OO) CKAOp.eqM (m', cRecMsg r1))
              let bad := must && !eqOut
              let gFinal := if bad then cGsSetWin s_acc true else s_acc
              let mOut := if cChallContainsE (raw L) s0 rPos then none else some m'
              return (some (inr (t', i', mOut)), esSetG es_acc gFinal)

@[expose] def injectEC (L Δ qep : ℕ) (cfg : ConfigEC OO) {Γ'}
    (es : Expr OO Γ' (esTy VT hsT)) (arg : Expr OO Γ' (.prod .bool hdrCtTy)) :
    Comp OO I' Γ' (.prod (.opt rrTy) (esTy VT hsT)) :=
  rdsl do
    (es0, (p0, c0)) ← return (raw es, raw arg)
    let s0 := esG es0
    let refuse := orE (esAbort es0) (orE (cGsWin s0)
      (orE (isSomeE (cInTransitE (raw L) s0 (otherE p0) c0)) (!(cSafeInjE (raw Δ) s0))))
    if refuse then return (none, es0)
    else
      (res, h') ← vRecvC hk (esH es0) s0 p0 (pGet (cGsSt s0) p0) c0 none
      match res with
      | none => return (none, esMk s0 h' true)
      | some resInner =>
        match resInner with
        | none => return (some (inl ()), esSetH es0 h')
        | some (st', t', i', m') =>
          let es' := esSetH es0 h'
          if nat (qep + 1) < t' then return (some (inl ()), es')
          else
            let pos := (otherE p0, t', i')
            if cTrivialE (raw L) (raw Δ) s0 pos then
              (accRes, es_acc) ← commitEC hk (raw L) es' s0 p0 (pGet (cGsSt s0) p0) st' pos
              match accRes with
              | none => return (none, es_acc)
              | some s_acc => return (some (inr (t', i', some m')), esSetG es_acc s_acc)
            else
              let g' := if cfg.injectFullE t' then cGsSetWin s0 true else s0
              return (some (inl ()), esSetG es' g')

@[expose] def corrEC (L : ℕ) (π : Policy) {Γ'} (es : Expr OO Γ' (esTy VT hsT))
    (p : Expr OO Γ' .bool) : Comp OO I' Γ' (.prod (.opt psTy) (esTy VT hsT)) :=
  rdsl do
    (es0, p0) ← return (raw es, raw p)
    let s0 := esG es0
    let refuse := orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedE (raw L) s0 p0)))
    if refuse then return (none, es0)
    else
      let s1 := cAfterCorrE (raw L) s0 p0
      if orE (leakDoomE (raw L) (raw π) s0 s1) (corrDoomE (raw π) s0 p0) then
        return (none, esSetAbort es0 true)
      else
        (res, h') ← hk.reveal (esH es0) s0 p0 (pGet (cGsSt s0) p0)
        match res with
        | none => return (none, esMk s0 h' true)
        | some st => return (some st, esMk s1 h' (esAbort es0))

local macro_rules
  | `(rdsl_pat| .transmit $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inl $p))))
  | `(rdsl_pat| .challenge $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inr $p))))
  | `(rdsl_pat| .deliver $p:term) => `(rdsl_pat| .inl (.inl (.inr $p)))
  | `(rdsl_pat| .inject $p:term) => `(rdsl_pat| .inl (.inr $p))
  | `(rdsl_pat| .corrupt $p:term) => `(rdsl_pat| .inr $p)

/-- Combined five-oracle costed dispatcher for `Engine.implE`. -/
@[expose] def implEC (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy) {Γ'}
    (es : Expr OO Γ' (esTy VT hsT)) (q : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    Comp OO I' Γ' (.prod (ckaSMR KC Γ CCoins T I KR RSt K SS RS M E) (esTy VT hsT)) :=
  rdsl do
    (es0, q0) ← return (raw es, raw q)
    match q0 with
    | .transmit x =>
      (out, es') ← transmitEC hk (raw L) (raw Δ) (raw qep) (raw π) es0 x
      return (inl (inl (inl (inl out))), es')
    | .challenge x =>
      (out, es') ← challEC hk (raw L) (raw Δ) (raw qep) cfg (raw π) es0 x
      return (inl (inl (inl (inr out))), es')
    | .deliver x =>
      (out, es') ← deliverEC hk (raw L) (raw maxSkip) cfg es0 x
      return (inl (inl (inr out)), es')
    | .inject x =>
      (out, es') ← injectEC hk (raw L) (raw Δ) (raw qep) cfg es0 x
      return (inl (inr out), es')
    | .corrupt x =>
      (out, es') ← corrEC hk (raw L) (raw π) es0 x
      return (inr out, es')

end HandlerDefs
end Handlers

/-! ## Engine evaluation agreement and invariants -/

section HandlerEval

section EvalBasic
variable {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι} {I' : Iface S' spec}
  {Γ' : List (Ty S')} {a b c : Ty S'}

@[simp] theorem eval_bind (c₁ : Comp O' I' Γ' a) (c₂ : Comp O' I' (a :: Γ') b) (ρ : Env Γ') :
    (Comp.bind c₁ c₂).eval ρ = (c₁.eval ρ >>= fun v => c₂.eval (.cons v ρ)) := rfl

@[simp] theorem eval_ret (e : Expr O' Γ' a) (ρ : Env Γ') :
    (Comp.ret (I := I') e).eval ρ = pure (e.eval ρ) := rfl

@[simp] theorem eval_ite (cond : Expr O' Γ' .bool) (t e : Comp O' I' Γ' a) (ρ : Env Γ') :
    (Comp.ite cond t e).eval ρ = if cond.eval ρ then t.eval ρ else e.eval ρ := rfl

@[simp] theorem eval_caseOpt (e : Expr O' Γ' (.opt a)) (noneBranch : Comp O' I' Γ' b)
    (someBranch : Comp O' I' (a :: Γ') b) (ρ : Env Γ') :
    (Comp.caseOpt e noneBranch someBranch).eval ρ =
      match e.eval ρ with | none => noneBranch.eval ρ | some v => someBranch.eval (.cons v ρ) := rfl

theorem eval_caseOpt_fst_v0_some (n : Comp O' I' (.prod (.opt a) b :: Γ') c)
    (s : Comp O' I' (a :: .prod (.opt a) b :: Γ') c) (x : a.denote) (y : b.denote) (ρ : Env Γ') :
    (Comp.caseOpt (.fst .v0) n s).eval (.cons (some x, y) ρ) =
      s.eval (.cons x (.cons (some x, y) ρ)) := rfl

theorem eval_caseOpt_v0_some (n : Comp O' I' (.opt a :: Γ') c)
    (s : Comp O' I' (a :: .opt a :: Γ') c) (x : a.denote) (ρ : Env Γ') :
    (Comp.caseOpt .v0 n s).eval (.cons (some x) ρ) = s.eval (.cons x (.cons (some x) ρ)) := rfl

@[simp] theorem eval_bind_ret (e : Expr O' Γ' a) (comp : Comp O' I' (a :: Γ') b) (ρ : Env Γ') :
    (Comp.bind (.ret e) comp).eval ρ = comp.eval (.cons (e.eval ρ) ρ) := by simp [Comp.eval]

theorem inl_eval {t u : Ty S'} (e : Expr O' Γ' t) (ρ : Env Γ') :
    (Expr.inl (u := u) e).eval ρ = Sum.inl (e.eval ρ) := rfl

theorem tset_eval_eq_update (t : Expr O' Γ' (.tbl a)) (i : Expr O' Γ' .nat) (v : Expr O' Γ' a)
    (ρ : Env Γ') : (Expr.tset t i v).eval ρ = Function.update (t.eval ρ) (i.eval ρ) (v.eval ρ) := by
  funext j; by_cases hj : j = i.eval ρ <;> simp [Expr.eval, Function.update, hj]

end EvalBasic

variable {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)

section StateEval
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {γvT svT ssvT rsvT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "VT" => vpT' γvT svT ssvT rsvT
local notation "VPV" => VP γvT.denote T svT.denote ssvT.denote rsvT.denote

theorem vpSetVS_eval (s : Ex VT) (vS : Ex (.opt ssvT)) (ρ : Env Γ') (p : VPV)
    (hs : s.eval ρ = vpTblEnc p) : (vpSetVS s vS).eval ρ = vpTblEnc { p with vS := vS.eval ρ } := by
  simp [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat, hs, vpTblEnc, vpEnc, Expr.eval, Expr.v0]

theorem vpSetVR_eval (s : Ex VT) (vR : Ex (.tbl (.opt rsvT))) (ρ : Env Γ') (p : VPV)
    (hs : s.eval ρ = vpTblEnc p) : (vpSetVR s vR).eval ρ = vpTblEnc { p with vR := vR.eval ρ } := by
  simp [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpΓ, vpTcur, vpTcurNat, hs, vpTblEnc, vpEnc, Expr.eval, Expr.v0]

theorem vpSetΓ_eval (s : Ex VT) (γ : Ex γvT) (ρ : Env Γ') (p : VPV)
    (hs : s.eval ρ = vpTblEnc p) : (vpSetΓ s γ).eval ρ = vpTblEnc { p with γ := γ.eval ρ } := by
  simp [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, hs, vpTblEnc, vpEnc, Expr.eval, Expr.v0]

theorem mkPartiesE_eval (γA γB : Ex γvT) (σ : Ex svT) (ssB : Ex ssvT) (rsA : Ex rsvT) (ρ : Env Γ') :
    (mkPartiesE (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (KR := KR)
      (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) γA γB σ ssB rsA).eval ρ =
      Prod.map vpTblEnc vpTblEnc
        (mkParties (T := T) (γA.eval ρ) (γB.eval ρ) (σ.eval ρ) (ssB.eval ρ) (rsA.eval ρ)) := by
  simp [mkPartiesE, mkParties, vpMk, vpTblEnc, vpEnc, partyEnc, Prod.map, Expr.eval, Expr.v0]
  funext j; by_cases h : j = 0 <;> simp [h]

theorem realPartyE_eval (vp : Ex VT) (γ : Ex (.base .γ)) (σ : Ex (.base .sig))
    (vS : Ex (.opt (.base .ss))) (vR : Ex (.tbl (.opt (.base .rs)))) (ρ : Env Γ') (vp₀ : VPV)
    (hvp : vp.eval ρ = vpTblEnc vp₀) :
    (realPartyE vp γ σ vS vR).eval ρ =
      ckaPsEnc (realParty vp₀ (γ.eval ρ) (σ.eval ρ) (vS.eval ρ) (vR.eval ρ)) := by
  simp [realPartyE, realParty, vpMk, vpId, vpTcur, vpTcurNat, hvp, vpTblEnc, vpEnc, ckaPsEnc, Expr.eval, Expr.v0]

end StateEval

section ESEval
variable {O' : Ops (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {vpT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)} {VPt HS : Type}
  (vpEncFn : VPt → vpT.denote) (hsEncFn : HS → hsT.denote)
  {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "Ex" => Expr O' Γ'
local notation "CG" => cGsTy vpT
local notation "ET" => esTy vpT hsT
local notation "esE'" => esEnc (vpT := vpT) (hsT := hsT) vpEncFn hsEncFn

theorem esSetG_eval (es : Ex ET) (g : Ex CG) (ρ : Env Γ') (es₀ : EState VPt M (Header T × E) HS)
    (g₀ : GameState VPt M (Header T × E)) (hes : es.eval ρ = esE' es₀)
    (hg : g.eval ρ = cGsEnc (vpT := vpT) vpEncFn g₀) :
    (esSetG es g).eval ρ = esE' { es₀ with g := g₀ } := by
  simp [esSetG, esMk, esH, esAbort, hes, hg, esEnc, Expr.eval, Expr.v0]

theorem esSetH_eval (es : Ex ET) (h : Ex hsT) (ρ : Env Γ') (es₀ : EState VPt M (Header T × E) HS)
    (h₀ : HS) (hes : es.eval ρ = esE' es₀) (hh : h.eval ρ = hsEncFn h₀) :
    (esSetH es h).eval ρ = esE' { es₀ with h := h₀ } := by
  simp [esSetH, esMk, esG, esAbort, hes, hh, esEnc, Expr.eval, Expr.v0]

theorem esSetAbort_eval (es : Ex ET) (a : Ex .bool) (ρ : Env Γ')
    (es₀ : EState VPt M (Header T × E) HS) (hes : es.eval ρ = esE' es₀) :
    (esSetAbort es a).eval ρ = esE' { es₀ with abort := a.eval ρ } := by
  simp [esSetAbort, esMk, esG, esH, hes, esEnc, Expr.eval, Expr.v0]

theorem cGsInitE_eval (vA vB : Ex vpT) (b : Ex .bool) (ρ : Env Γ') (vA₀ vB₀ : VPt)
    (hvA : vA.eval ρ = vpEncFn vA₀) (hvB : vB.eval ρ = vpEncFn vB₀) :
    (cGsInitE vA vB b).eval ρ =
      cGsEnc (vpT := vpT) vpEncFn { st := fun | .A => vA₀ | .B => vB₀, b := b.eval ρ } := by
  simp [cGsInitE, cGsMk, hvA, hvB, cGsEnc, Expr.eval]

end ESEval

/-- Agreement predicate linking a `ConfigEC` expression bundle to a shallow `SM.Config M`. -/
structure ConfigECAgrees (cfgC : ConfigEC OO) (cfg : Config M) : Prop where
  deliverWin_eq : cfgC.deliverWin = cfg.deliverWin
  injectFull_eq : ∀ {Γ'} (e : Expr OO Γ' .nat) (ρ : Env Γ'),
    (cfgC.injectFullE e).eval ρ = cfg.injectFull (e.eval ρ)
  challOK_eq : ∀ {Γ'} (e : Expr OO Γ' .nat) (ρ : Env Γ'),
    (cfgC.challOKE e).eval ρ = cfg.challAllowedIn (e.eval ρ)
  challMsg_eq : ∀ {Γ'} (ep : Expr OO Γ' .nat) (b : Expr OO Γ' .bool)
    (m₀ m₁ : Expr OO Γ' (.base .msg)) (ρ : Env Γ'),
    (cfgC.challMsgE ep b m₀ m₁).eval ρ =
      (cfg.challMsg (ep.eval ρ)).getD (if b.eval ρ then m₁.eval ρ else m₀.eval ρ)

theorem modeCfgEC_agrees (mo : Mode) :
    ConfigECAgrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (modeCfgEC OO mo) mo.cfg where
  deliverWin_eq := by cases h : mo.auth <;> simp [modeCfgEC, Mode.cfg, Config.auth, Config.priv, h]
  injectFull_eq e ρ := by
    cases h : mo.auth
    · simp [modeCfgEC, Mode.cfg, Config.priv, h, Expr.eval]
    · simp [modeCfgEC, Mode.cfg, Config.auth, h, Expr.eval, BEq.beq]; rfl
  challOK_eq e ρ := by
    cases h : mo.auth
    · simp [modeCfgEC, Mode.cfg, Config.priv, h, Expr.eval, BEq.beq]; rfl
    · simp [modeCfgEC, Mode.cfg, Config.auth, h, Expr.eval]
  challMsg_eq ep b m₀ m₁ ρ := by
    cases h : mo.auth <;> simp [modeCfgEC, Mode.cfg, Config.auth, Config.priv, h, Expr.eval]

/-- Single-step list-length invariant on `SM.GameState` with scan bound `L` and one-leak headroom. -/
structure SMStateBoundedEngine {St Msg C : Type} (L : ℕ) (s : GameState St Msg C) : Prop where
  trans_le : s.trans.length ≤ L
  chall_le : s.chall.length ≤ L
  comp_u : ∃ U : List Pos, U.length ≤ L ∧ (∀ r ∈ s.trans, r.pos ∈ U) ∧ (∀ p ∈ s.comp, p ∈ U)
  leaks_succ_le : s.leaks.length + 1 ≤ L
  corrs_le : s.corrs.length ≤ L

theorem SMStateBoundedEngine.comp_le {St Msg C : Type} {L : ℕ} {s : GameState St Msg C}
    (h : SMStateBoundedEngine L s) : s.comp.dedup.length ≤ L :=
  let ⟨_, hU, _, hSub⟩ := h.comp_u; (length_dedup_le_of_subset hSub).trans hU

theorem SMStateBoundedEngine.leaks_le {St Msg C : Type} {L : ℕ} {s : GameState St Msg C}
    (h : SMStateBoundedEngine L s) : s.leaks.length ≤ L := by have := h.leaks_succ_le; omega

theorem epMgmt_lists_eq {St Msg C : Type} {Δ qep : ℕ} {s s₁ : GameState St Msg C}
    {P : Party} {bad : Bool} (h : s.epMgmt Δ qep P bad = some s₁) :
    s₁.trans = s.trans ∧ s₁.chall = s.chall ∧ s₁.comp = s.comp ∧ s₁.corrs = s.corrs := by
  unfold GameState.epMgmt at h; split_ifs at h <;> cases h <;> simp [GameState.leak]

theorem epMgmt_leaks_le_succ {St Msg C : Type} {Δ qep : ℕ} {s s₁ : GameState St Msg C}
    {P : Party} {bad : Bool} (h : s.epMgmt Δ qep P bad = some s₁) :
    s₁.leaks.length ≤ s.leaks.length + 1 := by
  unfold GameState.epMgmt at h; split_ifs at h <;> cases h <;> simp [GameState.leak]

theorem epMgmt_leaks_le {St Msg C : Type} {L Δ qep : ℕ} {s s₁ : GameState St Msg C}
    {P : Party} {bad : Bool} (hBound : SMStateBoundedEngine L s)
    (h : s.epMgmt Δ qep P bad = some s₁) : s₁.leaks.length ≤ L :=
  (epMgmt_leaks_le_succ h).trans hBound.leaks_succ_le

theorem afterCorr_leaks_eq {St Msg C : Type} (s : GameState St Msg C) (P : Party) :
    (s.afterCorr P).leaks.length = s.leaks.length + 1 := by simp [GameState.afterCorr, GameState.leak]

theorem afterCorr_leaks_le {St Msg C : Type} {L : ℕ} {s : GameState St Msg C}
    (hBound : SMStateBoundedEngine L s) (P : Party) : (s.afterCorr P).leaks.length ≤ L := by
  rw [afterCorr_leaks_eq]; exact hBound.leaks_succ_le

/-- Step-indexed list-length invariant on `SM.GameState` across `q` remaining queries out of `B`. -/
structure SMEngineInv {St Msg C : Type} (L B q : ℕ) (s : GameState St Msg C) : Prop where
  trans_le : s.trans.length + q ≤ B
  chall_le : s.chall.length + q ≤ B
  leaks_le : s.leaks.length + q ≤ B
  corrs_le : s.corrs.length + q ≤ B
  comp_u : ∃ U : List Pos, U.length + q ≤ B ∧ (∀ r ∈ s.trans, r.pos ∈ U) ∧ (∀ p ∈ s.comp, p ∈ U)
  b_succ_le : B + 1 ≤ L
  bb_le : B * B ≤ L * L

theorem SMEngineInv.toBoundedEngine {St Msg C : Type} {L B q : ℕ} {s : GameState St Msg C}
    (h : SMEngineInv L B q s) : SMStateBoundedEngine L s :=
  let ⟨h1, h2, h3, h4, ⟨U, hU, hTr, hCp⟩, hB, _⟩ := h
  ⟨by omega, by omega, ⟨U, by omega, hTr, hCp⟩, by omega, by omega⟩

theorem SMEngineInv.mono {St Msg C : Type} {L B m n : ℕ} {s : GameState St Msg C}
    (hmn : m ≤ n) (h : SMEngineInv L B n s) : SMEngineInv L B m s :=
  let ⟨h1, h2, h3, h4, ⟨U, hU, hTr, hCp⟩, hB, hBB⟩ := h
  ⟨by omega, by omega, by omega, by omega, ⟨U, by omega, hTr, hCp⟩, hB, hBB⟩

theorem SMEngineInv.init {St Msg C : Type} {L B : ℕ} (st : Party → St) (b : Bool)
    (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    SMEngineInv L B B ({ st := st, b := b } : GameState St Msg C) :=
  ⟨by simp, by simp, by simp, by simp, ⟨[], by simp, by simp, by simp⟩, hB1, hBB⟩

/-- Agreement predicate linking `HooksC` to `Engine.Hooks` under hook-state invariants. -/
structure HooksCAgrees {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S} {HS : Type}
    (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
    {VROk : rsvT.denote → Prop} (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins
      γvT.denote svT.denote ssvT.denote rsvT.denote) : Prop where
  hBounded_post : ∀ h, HBounded h → HBoundedPost h
  startSend_eval : ∀ {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' γvT) (σE : Expr OO Γ' svT)
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (h : HS)
    (ctx : Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E) (P : Party),
    HBounded h → hE.eval ρ = hsEncFn h → ctxE.eval ρ = cGsEnc vpTblEnc ctx →
    pE.eval ρ = partyEnc P →
    (hkC.startSend hE ctxE pE tE γE σE rE).eval ρ =
      Prod.map id hsEncFn <$> (hk.startSend ctx P (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (rE.eval ρ)).run h
  startSend_bounded : ∀ ctx P t γ σ r h, HBounded h →
    ∀ res ∈ support ((hk.startSend ctx P t γ σ r).run h), HBoundedPost res.2
  startRecv_eval : ∀ {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' γvT) (σE : Expr OO Γ' svT)
    (tnE : Expr OO Γ' (.base .t)) (ρ : Env Γ') (h : HS)
    (ctx : Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E) (P : Party),
    HBounded h → hE.eval ρ = hsEncFn h → ctxE.eval ρ = cGsEnc vpTblEnc ctx →
    pE.eval ρ = partyEnc P →
    (hkC.startRecv hE ctxE pE tE γE σE tnE).eval ρ =
      Prod.map id hsEncFn <$> (hk.startRecv ctx P (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h
  startRecv_bounded : ∀ ctx P t γ σ Tn h, HBounded h →
    ∀ res ∈ support ((hk.startRecv ctx P t γ σ Tn).run h), HBoundedPost res.2
  startRecv_vrOk : ∀ ctx P t γ σ Tn h, HBounded h →
    ∀ res ∈ support ((hk.startRecv ctx P t γ σ Tn).run h),
    ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → VROk rs
  fsSend_eval : ∀ {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (ssE : Expr OO Γ' ssvT) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg)) (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (h : HS) (ctx : Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E) (P : Party),
    HBoundedPost h → hE.eval ρ = hsEncFn h → ctxE.eval ρ = cGsEnc vpTblEnc ctx →
    pE.eval ρ = partyEnc P →
    (hkC.fsSend hE ctxE pE tE ssE hdrE mE pairE).eval ρ =
      Prod.map id hsEncFn <$>
        (hk.fsSend ctx P (tE.eval ρ) (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ) (pairE.eval ρ)).run h
  fsRecv_eval : ∀ {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (rsE : Expr OO Γ' rsvT) (hdrE : Expr OO Γ' hdrTy)
    (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ') (h : HS)
    (ctx : Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E) (P : Party)
    (rec_ : Option (Record M (Header T × E))),
    HBoundedPost h → VROk (rsE.eval ρ) → hE.eval ρ = hsEncFn h → ctxE.eval ρ = cGsEnc vpTblEnc ctx →
    pE.eval ρ = partyEnc P → recE.eval ρ = rec_.map cRecEnc →
    (hkC.fsRecv hE ctxE pE tE rsE hdrE eE recE).eval ρ =
      Prod.map id hsEncFn <$> (hk.fsRecv ctx P (tE.eval ρ) (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) rec_).run h
  fsRecv_bounded : ∀ ctx P t rs hdr e rec_ h, HBoundedPost h →
    ∀ res ∈ support ((hk.fsRecv ctx P t rs hdr e rec_).run h), HBoundedPost res.2
  commit_eval : ∀ {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' (vpT' γvT svT ssvT rsvT)) (ρ : Env Γ') (h : HS)
    (ctx : Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E) (P : Party)
    (old new : VP γvT.denote T svT.denote ssvT.denote rsvT.denote),
    HBoundedPost h → hE.eval ρ = hsEncFn h → ctxE.eval ρ = cGsEnc vpTblEnc ctx →
    pE.eval ρ = partyEnc P → oldE.eval ρ = vpTblEnc old → newE.eval ρ = vpTblEnc new →
    (hkC.commit hE ctxE pE oldE newE).eval ρ =
      Prod.map (Option.map vpTblEnc) hsEncFn <$> (hk.commit ctx P old new).run h
  reveal_eval : ∀ {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' (vpT' γvT svT ssvT rsvT)) (ρ : Env Γ') (h : HS)
    (ctx : Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E) (P : Party)
    (vp : VP γvT.denote T svT.denote ssvT.denote rsvT.denote),
    HBounded h → hE.eval ρ = hsEncFn h → ctxE.eval ρ = cGsEnc vpTblEnc ctx →
    pE.eval ρ = partyEnc P → vpE.eval ρ = vpTblEnc vp →
    (hkC.reveal hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) hsEncFn <$> (hk.reveal ctx P vp).run h

section ShallowStep
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
local notation "VPV" => VP γV T σV ssV rsV
local notation "CtxV" => Ctx γV T σV ssV rsV M E
local notation "Hks" => Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV

@[expose] def vSendStep1 (hk : Hks) (ctx : CtxV) (P : Party) (s : VPV) (r : Option CCoins) :
    HM TSpec HS (Option VPV) :=
  if s.id.sendsIn (s.tcur + 1) then do
    match ← hk.startSend ctx P (s.tcur + 1) s.γ s.root r with
    | none => pure none
    | some (γ', T', σ', ss) =>
      pure (some { s with tcur := s.tcur + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some ss })
  else pure (some s)

@[expose] def vRecvStep1 (hk : Hks) (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E) :
    HM TSpec HS (Option (Option VPV)) :=
  if c.1.1 = s.tcur + 1 then
    match c.1.2 with
    | none => pure (some none)
    | some Tn => do
      match ← hk.startRecv ctx P c.1.1 s.γ s.root Tn with
      | none => pure none
      | some none => pure (some none)
      | some (some (γ', σ', rs)) =>
        pure (some (some { s with tcur := c.1.1, γ := γ', root := σ',
                                  vR := Function.update s.vR c.1.1 (some rs) }))
  else pure (some (some s))

theorem run_liftH_bind {α β : Type} (mx : HM TSpec HS α)
    (k : α → EM TSpec γV T σV ssV rsV M E HS β) (es : EState VPV M (Header T × E) HS) :
    (liftH mx >>= k).run es = (mx.run es.h >>= fun p => (k p.1).run { es with h := p.2 }) := by
  change (mx.run es.h >>= fun x => pure (x.1, { es with h := x.2 })) >>= (fun p => (k p.1).run p.2) = _
  simp only [bind_assoc, pure_bind]

theorem vSend_eq_bind [Inhabited E] (hk : Hks) (ctx : CtxV) (P : Party) (s : VPV) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) :
    vSend hk ctx P s m pair r =
      (vSendStep1 hk ctx P s r >>= fun s₁? =>
        match s₁? with
        | none => pure none
        | some s₁ =>
          match s₁.vS with
          | none => pure (some (s₁, ((s₁.tcur, s₁.curCkaMsg), default)))
          | some v => do
            match ← hk.fsSend ctx P s₁.tcur v (s₁.tcur, s₁.curCkaMsg) m pair with
            | none => pure none
            | some (v', e) => pure (some ({ s₁ with vS := some v' }, ((s₁.tcur, s₁.curCkaMsg), e)))) := by
  unfold vSend vSendStep1
  by_cases hs : s.id.sendsIn (s.tcur + 1)
  · simp only [hs, ↓reduceIte, bind_assoc]; refine bind_congr fun res => ?_
    rcases res with _ | ⟨γ', T', σ', ss⟩ <;> rfl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

theorem vRecv_eq_bind (hk : Hks) (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E)
    (rec_ : Option (Record M (Header T × E))) :
    vRecv hk ctx P s c rec_ =
      if s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1) then pure (some none)
      else
        (vRecvStep1 hk ctx P s c >>= fun s₁? =>
          match s₁? with
          | none => pure none
          | some none => pure (some none)
          | some (some s₁) =>
            match s₁.vR c.1.1 with
            | none => pure (some none)
            | some v => do
              match ← hk.fsRecv ctx P c.1.1 v c.1 c.2 rec_ with
              | none => pure none
              | some none => pure (some none)
              | some (some (v', i, m)) =>
                pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))) := by
  unfold vRecv vRecvStep1
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1))
  · simp [href]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : c.1.1 = s.tcur + 1
    · simp only [ht, ↓reduceIte]
      rcases c.1.2 with _ | Tn
      · rfl
      · simp only [bind_assoc]; refine bind_congr fun res => ?_
        rcases res with _ | _ | ⟨γ', σ', rs⟩ <;> rfl
    · simp only [ht, ↓reduceIte, pure_bind]; rfl

end ShallowStep

local macro "supp_pure" h:ident : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at $h:ident)
local macro "sp_rfl" h:ident : tactic => `(tactic| (supp_pure $h:ident; rcases $h:ident with ⟨_, h'⟩; subst h'))
local macro "sp_inl" h:ident : tactic => `(tactic| (sp_rfl $h:ident; exact Or.inl rfl))
local macro "sp_dead" h:ident : tactic => `(tactic| (supp_pure $h:ident; rcases $h:ident with ⟨h', _⟩; cases h'))

section WithHooksEval
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)} {HS : Type}
local notation "VT" => vpT' γvT svT ssvT rsvT
local notation "CG" => cGsTy VT
local notation "ET" => esTy VT hsT
local notation "VPV" => VP γvT.denote T svT.denote ssvT.denote rsvT.denote
local notation "CtxV" => Ctx γvT.denote T svT.denote ssvT.denote rsvT.denote M E
local notation "ES" => EState VPV M (Header T × E) HS
local notation "gE" => cGsEnc vpTblEnc
local notation "decT" => Ty.prod VT (Ty.prod Ty.nat (Ty.prod Ty.nat (Ty.base CKASort.msg)))
local notation "SMQ" => ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMC" => ckaSMCodec KC Γ CCoins T I KR RSt K SS RS M E

section EvalNoDef
variable (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
  {VROk : rsvT.denote → Prop}
  (hkC : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT)
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
  (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
include hHk
local notation "esE'" => esEnc vpTblEnc hsEncFn
local notation "rrMap" => Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn)
local macro "wk" f:ident args:term:max* : term => `($f hsEncFn HBounded hkC hk hHk $args*)

theorem vSendStep1C_eval {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' CG)
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' VT) (rE : Expr OO Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (h : HS) (ctx : CtxV) (P : Party) (s : VPV) (r : Option CCoins) (hHB : HBounded h)
    (hh : hE.eval ρ = hsEncFn h) (hctx : ctxE.eval ρ = gE ctx)
    (hp : pE.eval ρ = partyEnc P) (hs : sE.eval ρ = vpTblEnc s) (hr : rE.eval ρ = r) :
    (vSendStep1C hkC hE ctxE pE sE rE).eval ρ =
      Prod.map (Option.map vpTblEnc) hsEncFn <$> (vSendStep1 hk ctx P s r).run h := by
  unfold vSendStep1C vSendStep1; rw [eval_bind_ret,
    show (Expr.pair hE (.pair ctxE (.pair pE (.pair sE rE)))).eval ρ =
      (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, r) by simp [Expr.eval, hh, hctx, hp, hs, hr]]
  set ρ₁ := Env.cons (t := .prod hsT (.prod CG (.prod .bool (.prod VT (.opt (.base .ccoins))))))
    (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, r) ρ
  rw [eval_ite, show (sendsInE (vpId (.fst (.snd (.snd (.snd (Expr.v0 (O := OO)))))))
      (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))).eval ρ₁ = s.id.sendsIn (s.tcur + 1) by
    rw [sendsInE_eval _ _ ρ₁ s.id rfl]; rfl]
  by_cases hsends : s.id.sendsIn (s.tcur + 1)
  · simp only [hsends, ↓reduceIte, eval_bind, StateT.run_bind, map_bind]
    have hStart := hHk.startSend_eval (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
      (vpΓ (.fst (.snd (.snd (.snd .v0))))) (vpRoot (.fst (.snd (.snd (.snd .v0)))))
      (.snd (.snd (.snd (.snd .v0)))) ρ₁ h ctx P hHB rfl rfl rfl
    change (hkC.startSend _ _ _ _ _ _ _).eval ρ₁ =
      Prod.map id hsEncFn <$> (hk.startSend ctx P (s.tcur + 1) s.γ s.root r).run h at hStart
    rw [hStart, bind_map_left]; refine bind_congr fun ⟨res, h₁⟩ => ?_
    rcases res with _ | ⟨γ', T', σ', ss⟩ <;>
      simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, vpMk, vpId, vpVR, vpTcurNat,
        vpTblEnc, vpEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
  · simp [ρ₁, hsends, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]

theorem vSendStep1_bounded (ctx : CtxV) (P : Party) (s : VPV) (r : Option CCoins)
    (h : HS) (hHB : HBounded h) :
    ∀ res ∈ support ((vSendStep1 hk ctx P s r).run h), HBoundedPost res.2 := by
  intro ⟨s₁?, h₁⟩ hmem; unfold vSendStep1 at hmem
  by_cases hsends : s.id.sendsIn (s.tcur + 1)
  · simp only [hsends, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨ans, h'⟩, hans, hmem⟩ := hmem
    have hHB' := hHk.startSend_bounded ctx P (s.tcur + 1) s.γ s.root r h hHB (ans, h') hans
    rcases ans with _ | ⟨γ', T', σ', ss⟩ <;> (sp_rfl hmem; exact hHB')
  · simp only [hsends, Bool.false_eq_true, ↓reduceIte] at hmem; sp_rfl hmem; exact hHk.hBounded_post _ hHB

theorem vRecvStep1C_eval {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' CG)
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' VT) (cE : Expr OO Γ' hdrCtTy)
    (ρ : Env Γ') (h : HS) (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E) (hHB : HBounded h)
    (hh : hE.eval ρ = hsEncFn h) (hctx : ctxE.eval ρ = gE ctx)
    (hp : pE.eval ρ = partyEnc P) (hs : sE.eval ρ = vpTblEnc s) (hc : cE.eval ρ = c) :
    (vRecvStep1C hkC hE ctxE pE sE cE).eval ρ =
      Prod.map (Option.map (Option.map vpTblEnc)) hsEncFn <$> (vRecvStep1 hk ctx P s c).run h := by
  unfold vRecvStep1C vRecvStep1; rw [eval_bind_ret,
    show (Expr.pair hE (.pair ctxE (.pair pE (.pair sE cE)))).eval ρ =
      (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, c) by simp [Expr.eval, hh, hctx, hp, hs, hc]]
  set ρ₁ := Env.cons (t := .prod hsT (.prod CG (.prod .bool (.prod VT hdrCtTy))))
    (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, c) ρ
  rw [eval_ite, show (Expr.eqN (.fst (.fst (.snd (.snd (.snd (.snd (Expr.v0 (O := OO))))))))
      (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))).eval ρ₁ = decide (c.1.1 = s.tcur + 1) from rfl]
  by_cases ht : c.1.1 = s.tcur + 1
  · simp only [ht, decide_true, ↓reduceIte, eval_caseOpt]
    rw [show (Expr.snd (.fst (.snd (.snd (.snd (.snd (Expr.v0 (O := OO)))))))).eval ρ₁ = c.1.2 from rfl]
    rcases hTopt : c.1.2 with _ | Tn
    · simp [ρ₁, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · simp only [eval_bind, StateT.run_bind, map_bind]
      set ρ₂ := Env.cons (t := (.base .t : Ty S)) Tn ρ₁
      have hStart := hHk.startRecv_eval (.fst .v1) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
        (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) (vpΓ (.fst (.snd (.snd (.snd .v1)))))
        (vpRoot (.fst (.snd (.snd (.snd .v1))))) .v0 ρ₂ h ctx P hHB rfl rfl rfl
      change (hkC.startRecv _ _ _ _ _ _ _).eval ρ₂ =
        Prod.map id hsEncFn <$> (hk.startRecv ctx P c.1.1 s.γ s.root Tn).run h at hStart
      rw [hStart, ht, bind_map_left]; refine bind_congr fun ⟨res, h₁⟩ => ?_
      rcases res with _ | _ | ⟨γ', σ', rs⟩
      · simp [ρ₂, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
      · simp [ρ₂, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
      · simp only [Prod.map, id_eq, StateT.run_pure, map_pure, Option.map_some,
          eval_caseOpt, Expr.eval, Expr.v0, Env.get_cons_zero]
        simp [ρ₂, ρ₁, ht, vpMk, vpId, vpVS, vpVR, vpTcur, vpTblEnc, vpEnc, Expr.eval, Expr.v2, Expr.v4, eval_ret]
        funext j; by_cases hj : j = s.tcur + 1 <;> simp [Function.update, hj]
  · simp [ρ₁, ht, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]

theorem vRecvStep1_bounded (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E)
    (h : HS) (hHB : HBounded h) :
    ∀ res ∈ support ((vRecvStep1 hk ctx P s c).run h), HBoundedPost res.2 := by
  intro ⟨s₁?, h₁⟩ hmem; unfold vRecvStep1 at hmem
  by_cases ht : c.1.1 = s.tcur + 1
  · simp only [ht, ↓reduceIte] at hmem
    rcases hT : c.1.2 with _ | Tn
    · simp only [hT] at hmem; sp_rfl hmem; exact hHk.hBounded_post _ hHB
    · simp only [hT, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨ans, h'⟩, hans, hmem⟩ := hmem
      have hHB' := hHk.startRecv_bounded ctx P (s.tcur + 1) s.γ s.root Tn h hHB (ans, h') hans
      rcases ans with _ | _ | ⟨γ', σ', rs⟩ <;> (sp_rfl hmem; exact hHB')
  · simp only [ht, ↓reduceIte] at hmem; sp_rfl hmem; exact hHk.hBounded_post _ hHB

theorem vRecvStep1_vrOk (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E)
    (h : HS) (hHB : HBounded h) (hVR : ∀ t v, s.vR t = some v → VROk v) :
    ∀ res ∈ support ((vRecvStep1 hk ctx P s c).run h),
      ∀ s₁, res.1 = some (some s₁) → ∀ t v, s₁.vR t = some v → VROk v := by
  intro ⟨s₁?, h₁⟩ hmem s₁ hs₁ t v hv; unfold vRecvStep1 at hmem; subst hs₁
  by_cases ht : c.1.1 = s.tcur + 1
  · simp only [ht, ↓reduceIte] at hmem
    rcases hT : c.1.2 with _ | Tn
    · simp only [hT] at hmem; sp_dead hmem
    · simp only [hT, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨ans, h'⟩, hans, hmem⟩ := hmem
      rcases ans with _ | _ | ⟨γ', σ', rs⟩
      · sp_dead hmem
      · sp_dead hmem
      · supp_pure hmem; rcases hmem with ⟨hEq, _⟩; cases hEq; dsimp only at hv
        by_cases hjt : t = s.tcur + 1
        · subst hjt; simp only [Function.update_self, Option.some.injEq] at hv; subst hv
          exact hHk.startRecv_vrOk ctx P (s.tcur + 1) s.γ s.root Tn h hHB _ hans γ' σ' rs rfl
        · simp only [Function.update_of_ne hjt] at hv; exact hVR t v hv
  · simp only [ht, ↓reduceIte] at hmem; supp_pure hmem; rcases hmem with ⟨hEq, _⟩; cases hEq; exact hVR t v hv

theorem vRecvC_eval {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' CG)
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' VT) (cE : Expr OO Γ' hdrCtTy)
    (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ') (h : HS) (ctx : CtxV) (P : Party)
    (s : VPV) (c : Header T × E) (rec_ : Option (Record M (Header T × E)))
    (hHB : HBounded h) (hVR : ∀ t v, s.vR t = some v → VROk v)
    (hh : hE.eval ρ = hsEncFn h) (hctx : ctxE.eval ρ = gE ctx)
    (hp : pE.eval ρ = partyEnc P) (hs : sE.eval ρ = vpTblEnc s)
    (hc : cE.eval ρ = c) (hrec : recE.eval ρ = rec_.map cRecEnc) :
    (vRecvC hkC hE ctxE pE sE cE recE).eval ρ =
      Prod.map (Option.map (Option.map (Prod.map vpTblEnc id))) hsEncFn <$>
        (vRecv hk ctx P s c rec_).run h := by
  unfold vRecvC; rw [vRecv_eq_bind, eval_bind_ret,
    show (Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))).eval ρ =
      (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, c, rec_.map cRecEnc) by
      simp [Expr.eval, hh, hctx, hp, hs, hc, hrec]]
  set ρ₁ := Env.cons (t := .prod hsT (.prod CG (.prod .bool (.prod VT (.prod hdrCtTy (.opt cRecTy))))))
    (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, c, rec_.map cRecEnc) ρ
  rw [eval_ite, show (orE (sendsInE (vpId (.fst (.snd (.snd (.snd (Expr.v0 (O := OO)))))))
        (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0))))))))
      (.lt (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
        (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0))))))))).eval ρ₁ =
      (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) by
    rw [orE_eval, sendsInE_eval _ _ ρ₁ s.id rfl]; rfl]
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1))
  · simp [ρ₁, href, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, eval_bind, StateT.run_bind, map_bind]
    rw [(wk vRecvStep1C_eval (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd (.snd .v0)))))
          ρ₁ h ctx P s c hHB rfl rfl rfl rfl rfl), bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ (fun ⟨s₁?, h₁⟩ hmem => ?_)
    have hHB₁ := (wk vRecvStep1_bounded ctx P s c h hHB (s₁?, h₁) hmem)
    rcases s₁? with _ | _ | s₁
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [Prod.map, Option.map_some]; rw [eval_caseOpt_fst_v0_some, eval_caseOpt_v0_some, eval_caseOpt]
      have hVR₁ := (wk vRecvStep1_vrOk ctx P s c h hHB hVR (some (some s₁), h₁) hmem s₁ rfl)
      set ρ₂ := Env.cons (t := VT) (vpTblEnc s₁)
        (Env.cons (t := .opt VT) (some (vpTblEnc s₁))
          (Env.cons (t := .prod (.opt (.opt VT)) hsT) (some (some (vpTblEnc s₁)), hsEncFn h₁) ρ₁))
      rw [show (Expr.tget (vpVR (Expr.v0 (O := OO)))
          (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v3)))))))).eval ρ₂ = s₁.vR c.1.1 from rfl]
      rcases hs1vR : s₁.vR c.1.1 with _ | v
      · simp [ρ₂, ρ₁, eval_ret, StateT.run_pure, Expr.eval, Expr.v2]
      · simp only [eval_bind]; set ρ₃ := Env.cons (t := rsvT) v ρ₂
        have hFs := hHk.fsRecv_eval (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
          (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
          (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))) (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
          (.snd (.snd (.snd (.snd (.snd .v4))))) ρ₃ h₁ ctx P rec_ hHB₁ (hVR₁ c.1.1 v hs1vR) rfl rfl rfl rfl
        change (hkC.fsRecv _ _ _ _ _ _ _ _).eval ρ₃ =
          Prod.map id hsEncFn <$> (hk.fsRecv ctx P c.1.1 v c.1 c.2 rec_).run h₁ at hFs
        rw [hFs, StateT.run_bind, map_bind, bind_map_left]; refine bind_congr fun ⟨fsRes, h₂⟩ => ?_
        rcases fsRes with _ | _ | ⟨v', i, m⟩
        · simp [ρ₃, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
        · simp [ρ₃, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
        · simp only [Prod.map, id_eq, Option.map_some, StateT.run_pure, map_pure]
          rw [eval_caseOpt_fst_v0_some, eval_caseOpt_v0_some]
          set ρ₄ := Env.cons (t := .prod rsvT (.prod .nat (.base .msg))) (v', i, m)
            (Env.cons (t := .opt (.prod rsvT (.prod .nat (.base .msg)))) (some (v', i, m))
              (Env.cons (t := .prod (.opt (.opt (.prod rsvT (.prod .nat (.base .msg))))) hsT)
                (some (some (v', i, m)), hsEncFn h₂) ρ₃))
          have hSetVR := vpSetVR_eval (O' := OO) (Expr.v4 (O := OO))
            (.tset (vpVR .v4) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7))))))) (.some (.fst .v0))) ρ₄ s₁ rfl
          simp only [eval_ret, pair_eval, some_eval, hSetVR, tset_eval_eq_update]; rfl

theorem vRecv_bounded (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E)
    (rec_ : Option (Record M (Header T × E))) (h : HS) (hHB : HBounded h) :
    ∀ res ∈ support ((vRecv hk ctx P s c rec_).run h), HBoundedPost res.2 := by
  intro ⟨res, h₂⟩ hmem; rw [vRecv_eq_bind] at hmem
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1))
  · simp only [href, ↓reduceIte] at hmem; sp_rfl hmem; exact hHk.hBounded_post _ hHB
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨s₁?, h₁⟩, hs₁, hmem⟩ := hmem
    have hHB₁ := (wk vRecvStep1_bounded ctx P s c h hHB (s₁?, h₁) hs₁)
    rcases s₁? with _ | _ | s₁
    · sp_rfl hmem; exact hHB₁
    · sp_rfl hmem; exact hHB₁
    · rcases hv : s₁.vR c.1.1 with _ | v
      · simp only [hv] at hmem; sp_rfl hmem; exact hHB₁
      · simp only [hv, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨fsRes, h'⟩, hfs, hmem⟩ := hmem
        have hHB' := hHk.fsRecv_bounded ctx P c.1.1 v c.1 c.2 rec_ h₁ hHB₁ (fsRes, h') hfs
        rcases fsRes with _ | _ | ⟨v', i, m⟩ <;> (sp_rfl hmem; exact hHB')

theorem commitEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L : ℕ) {Γ'} (esE : Expr OO Γ' ET) (sE : Expr OO Γ' CG)
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' VT) (posE : Expr OO Γ' posTy) (ρ : Env Γ')
    (es : ES) (s : CtxV) (P : Party) (old new : VPV) (pos : Pos)
    (hHB : HBoundedPost es.h) (hBound : SMStateBoundedEngine L s)
    (hes : esE.eval ρ = esE' es) (hs : sE.eval ρ = gE s)
    (hp : pE.eval ρ = partyEnc P) (hold : oldE.eval ρ = vpTblEnc old)
    (hnew : newE.eval ρ = vpTblEnc new) (hpos : posE.eval ρ = posEnc pos) :
    (commitEC hkC L esE sE pE oldE newE posE).eval ρ =
      Prod.map (Option.map gE) esE' <$> (commitE hk s P old new pos).run es := by
  unfold commitEC commitE abortE; rw [eval_bind_ret]
  have hAcc := cAcceptE_eval vpTblEnc L sE pE newE posE ρ s P new pos
    hBound.trans_le hBound.chall_le hBound.comp_le hs hp hnew hpos
  rw [show (Expr.pair esE (.pair (cAcceptE L sE pE newE posE) (.pair pE (.pair oldE newE)))).eval ρ =
      (esE' es, gE (s.accept P new pos), partyEnc P, vpTblEnc old, vpTblEnc new) by
    simp [Expr.eval, hes, hAcc, hp, hold, hnew]]
  set ρ₁ := Env.cons (t := .prod ET (.prod CG (.prod .bool (.prod VT VT))))
    (esE' es, gE (s.accept P new pos), partyEnc P, vpTblEnc old, vpTblEnc new) ρ
  rw [eval_bind, hHk.commit_eval (esH (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
    ρ₁ es.h (s.accept P new pos) P old new hHB rfl rfl rfl rfl rfl,
    bind_map_left, run_liftH_bind, map_bind]
  refine bind_congr fun ⟨res, h'⟩ => ?_
  rcases res with _ | new'
  · simp [ρ₁, Comp.eval, StateT.run_modify, Prod.map, esMk, esG, esEnc, Expr.eval, Expr.v0, Expr.v1]
  · simp only [Prod.map, Option.map_some, StateT.run_pure, map_pure, eval_caseOpt, Expr.eval, Expr.v0, Env.get_cons_zero]
    set ρ₂ := Env.cons (t := VT) (vpTblEnc new') (Env.cons (t := .prod (.opt VT) hsT) (some (vpTblEnc new'), hsEncFn h') ρ₁)
    have hSetSt := cGsSetStP_eval vpTblEnc (O' := OO) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))
      (.var .zero) ρ₂ (s.accept P new pos) P new' rfl rfl rfl
    simp only [eval_ret, pair_eval, some_eval, hSetSt]; rfl

theorem deliverEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L maxSkip : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    {Γ'} (esE : Expr OO Γ' ET) (argE : Expr OO Γ' (.prod .bool hdrCtTy))
    (ρ : Env Γ') (es : ES) (P : Party) (c : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esE' es) (harg : argE.eval ρ = (partyEnc P, c)) :
    (deliverEC hkC L maxSkip cfgC esE argE).eval ρ = rrMap <$> (deliverE hk maxSkip cfg (P, c)).run es := by
  unfold deliverEC deliverE abortE; rw [eval_bind_ret,
    show (Expr.pair esE argE).eval ρ = (esE' es, partyEnc P, c) by simp [Expr.eval, hes, harg]]
  set ρ₁ := Env.cons (t := .prod ET (.prod .bool hdrCtTy)) (esE' es, partyEnc P, c) ρ
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO)))) (cGsWin (esG (.fst .v0)))).eval ρ₁ = (es.abort || es.g.win) by
    simp [ρ₁, orE_eval, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win)
  · simp [ρ₁, hab, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte, eval_caseOpt]
    have hOther : (otherE (.fst (.snd (Expr.v0 (O := OO))))).eval ρ₁ = partyEnc P.other := by
      simp [ρ₁, otherE, partyEnc_other, Expr.eval, Expr.v0]
    rw [show (cInTransitE L (esG (.fst (Expr.v0 (O := OO)))) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))).eval ρ₁ =
        (es.g.inTransit P.other c).map cRecEnc from
      cInTransitE_eval vpTblEnc L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
        ρ₁ es.g P.other heqT heqE hBound.trans_le rfl hOther]
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · simp only [Option.map_some, eval_bind]; set ρ₂ := Env.cons (t := cRecTy) (cRecEnc r) ρ₁
      have hStP := pGet_eval (O' := OO) (cGsSt (esG (.fst .v1))) (.fst (.snd .v1)) ρ₂ (fun Q => vpTblEnc (es.g.st Q)) P rfl rfl
      rw [(wk vRecvC_eval (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
          (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
          ρ₂ es.h es.g P (es.g.st P) c (some r) hHB hVR rfl rfl rfl hStP rfl rfl),
        bind_map_left, run_liftH_bind, map_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vrRes, h'⟩ hvrMem => ?_
      have hHB' := (wk vRecv_bounded es.g P (es.g.st P) c (some r) es.h hHB (vrRes, h') hvrMem)
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · simp [ρ₂, ρ₁, Comp.eval, StateT.run_modify, Prod.map, esMk, esG, esEnc, Expr.eval, Expr.v0, Expr.v2]
      · simp only [Prod.map, Option.map_some, Option.map_none, eval_caseOpt, Expr.eval, Expr.v0, Env.get_cons_zero]
        set ρ₃ := Env.cons (t := .opt decT) none (Env.cons (t := .prod (.opt (.opt decT)) hsT) (some none, hsEncFn h') ρ₂)
        have hMust3 : (Expr.and (O := OO) (.bool cfgC.deliverWin)
            (cMustBeCorrectE L maxSkip (esG (.fst .v3)) (.fst (.snd .v3)) .v2)).eval ρ₃ =
            (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) := by
          rw [and_eval, cMustBeCorrectE_eval vpTblEnc (O' := OO) L maxSkip (esG (.fst .v3)) (.fst (.snd .v3)) .v2
            ρ₃ es.g P r hBound.comp_le rfl rfl rfl]; simp [Expr.eval, hCfg.deliverWin_eq]
        have hSetWin3 := cGsSetWin_eval vpTblEnc (O' := OO) (esG (.fst .v3)) (.bool true) ρ₃ es.g rfl
        simp only [eval_ret, pair_eval, some_eval, inl_eval, esMk, ite_eval, hMust3, hSetWin3]
        by_cases hmust : (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) <;>
          simp [ρ₃, ρ₂, ρ₁, hmust, StateT.run_modify, StateT.run_pure, esG, esAbort, esEnc, smRrEnc, Expr.eval, Expr.v1, Expr.v3]
      · simp only [Prod.map, Option.map_some, id_eq]
        rw [eval_caseOpt_fst_v0_some, eval_caseOpt_v0_some, eval_bind]
        set ρ₄ := Env.cons (t := decT) (vpTblEnc st', t', i', m')
          (Env.cons (t := .opt decT) (some (vpTblEnc st', t', i', m'))
            (Env.cons (t := .prod (.opt (.opt decT)) hsT) (some (some (vpTblEnc st', t', i', m')), hsEncFn h') ρ₂))
        have hes4' := esSetH_eval vpTblEnc hsEncFn (O' := OO) (.fst .v4) (.snd .v2) ρ₄ es h' rfl rfl
        have hSt4 := pGet_eval (O' := OO) (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)) ρ₄ (fun Q => vpTblEnc (es.g.st Q)) P rfl rfl
        rw [(wk commitEC_eval L (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4))
            (.fst (.snd .v4)) (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0) (cRecPos .v3)
            ρ₄ { es with h := h' } es.g P (es.g.st P) st' r.pos hHB' hBound hes4' rfl rfl hSt4 rfl rfl),
          StateT.run_bind, bind_map_left, map_bind]
        refine bind_congr fun ⟨cmRes, es''⟩ => ?_
        rcases cmRes with _ | s_acc
        · simp [ρ₄, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
        · simp only [Prod.map, Option.map_some, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure]
          rw [eval_caseOpt_fst_v0_some]
          set ρ₅ := Env.cons (t := CG) (gE s_acc) (Env.cons (t := .prod (.opt CG) ET) (some (gE s_acc), esE' es'') ρ₄)
          have hMust6 : (Expr.and (O := OO) (.bool cfgC.deliverWin)
              (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5)).eval ρ₅ =
              (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) := by
            rw [and_eval, cMustBeCorrectE_eval vpTblEnc (O' := OO) L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5
              ρ₅ es.g P r hBound.comp_le rfl rfl rfl]; simp [Expr.eval, hCfg.deliverWin_eq]
          have hEqOut : (Expr.and (O := OO) (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
              (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                (Expr.op (O := OO) CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5))))).eval ρ₅ =
              decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg)) := by
            simp only [ρ₅, ρ₄, ρ₂, cRecPos, posEpoch, posIdx, cRecMsg, ckaOps, heqM, cRecEnc, posEnc,
              Expr.eval, Expr.v2, Expr.v5, Env.get_cons_zero, Env.get_cons_succ, BEq.beq]
            by_cases ht : t' = r.pos.epoch <;> by_cases hi : i' = r.pos.idx <;> by_cases hm : m' = r.msg <;> simp [ht, hi, hm]
          set bad := (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) && !decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))
          have hChall := cChallContainsE_eval vpTblEnc (O' := OO) L (esG (.fst .v6)) (cRecPos .v5) ρ₅ es.g r.pos hBound.chall_le rfl rfl
          have hSetWin := cGsSetWin_eval vpTblEnc (O' := OO) .v0 (.bool true) ρ₅ s_acc rfl
          have hgFinal : (Expr.ite (O := OO)
              (.and (.and (.bool cfgC.deliverWin) (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                  (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                    (Expr.op (O := OO) CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
              (cGsSetWin .v0 (.bool true)) .v0).eval ρ₅ =
              gE (if bad then { s_acc with win := true } else s_acc) := by
            rw [ite_eval, and_eval, not_eval, hMust6, hEqOut, hSetWin]
            change (if bad then _ else _) = _; cases bad <;> simp [ρ₅, Expr.eval, Expr.v0]
          have hSetG := esSetG_eval vpTblEnc hsEncFn (O' := OO) (.snd .v1) _ ρ₅ es''
            (if bad then { s_acc with win := true } else s_acc) rfl hgFinal
          simp only [eval_ret, pair_eval, some_eval, inr_eval, ite_eval, hChall, hSetG]
          cases es.g.chall.contains r.pos <;> rfl

/-- Shared evaluation agreement for the post-refuse `vRecvC` + triviality/commit/win tail used by
`injectEC`, `deliverForgeEC`, `injectECB1`, and `deliverForgeECB1`. -/
theorem recvTailC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    {Γ'} (ρ : Env Γ') (es : ES) (P : Party) (c : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (esE : Expr OO Γ' ET) (pE : Expr OO Γ' .bool) (cE : Expr OO Γ' hdrCtTy)
    (hes : esE.eval ρ = esE' es) (hp : pE.eval ρ = partyEnc P) (hc : cE.eval ρ = c)
    (esE1 : Expr OO (.prod (.opt (.opt decT)) hsT :: Γ') ET)
    (esE2 : Expr OO (.opt decT :: .prod (.opt (.opt decT)) hsT :: Γ') ET)
    (esE3 : Expr OO (decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ') ET)
    (pE3 : Expr OO (decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ') .bool)
    (badTE trivE : Expr OO (decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ') .bool)
    (badT : ℕ → Prop) [DecidablePred badT] (triv : Pos → Bool)
    (hes1 : ∀ x, esE1.eval (.cons x ρ) = esE' es)
    (hes2 : ∀ x y, esE2.eval (.cons x (.cons y ρ)) = esE' es)
    (hes3 : ∀ x y z, esE3.eval (.cons x (.cons y (.cons z ρ))) = esE' es)
    (hp3 : ∀ x y z, pE3.eval (.cons x (.cons y (.cons z ρ))) = partyEnc P)
    (hBad : ∀ st' t' i' m' h', badTE.eval (.cons (vpTblEnc st', t', i', m')
      (.cons (some (vpTblEnc st', t', i', m')) (.cons (some (some (vpTblEnc st', t', i', m')), hsEncFn h') ρ))) =
      decide (badT t'))
    (hTriv : ∀ st' t' i' m' h', trivE.eval (.cons (vpTblEnc st', t', i', m')
      (.cons (some (vpTblEnc st', t', i', m')) (.cons (some (some (vpTblEnc st', t', i', m')), hsEncFn h') ρ))) =
      triv ⟨P.other, t', i'⟩) :
    (Comp.bind (vRecvC hkC (esH esE) (esG esE) pE (pGet (cGsSt (esG esE)) pE) cE .none)
      (.caseOpt (.fst .v0)
        (.ret (.pair .none (esMk (esG esE1) (.snd .v0) (.bool true))))
        (.caseOpt .v0
          (.ret (.pair (.some (.inl .unit)) (esSetH esE2 (.snd .v1))))
          (.ite badTE
            (.ret (.pair (.some (.inl .unit)) (esSetH esE3 (.snd .v2))))
            (.ite trivE
              (.bind (commitEC hkC L (esSetH esE3 (.snd .v2)) (esG esE3) pE3
                  (pGet (cGsSt (esG esE3)) pE3) (.fst .v0)
                  (.pair (otherE pE3) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                (.caseOpt (.fst .v0)
                  (.ret (.pair .none (.snd .v0)))
                  (.ret (.pair (.some (.inr (.pair (.fst (.snd .v2))
                    (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                    (esSetG (.snd .v1) .v0)))))
              (.ret (.pair (.some (.inl .unit))
                (esSetG (esSetH esE3 (.snd .v2))
                  (.ite (cfgC.injectFullE (.fst (.snd .v0)))
                    (cGsSetWin (esG esE3) (.bool true)) (esG esE3)))))))))).eval ρ =
      rrMap <$>
        (((do
          match ← liftH (vRecv hk es.g P (es.g.st P) c none) with
          | none => abortE; return none
          | some none => return some .rejected
          | some (some (st', t', i', m')) =>
            if badT t' then return some .rejected
            else if triv ⟨P.other, t', i'⟩ then
              match ← commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ with
              | none => return none
              | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
            else
              if cfg.injectFull t' then do
                modify fun es =>
                  { g := { st := es.g.st, epoch := es.g.epoch, idx := es.g.idx, tL := es.g.tL,
                           trans := es.g.trans, chall := es.g.chall, comp := es.g.comp,
                           maxAcc := es.g.maxAcc, b := es.g.b, win := true,
                           leaks := es.g.leaks, corrs := es.g.corrs },
                    h := es.h, abort := es.abort }
                return some .rejected
              else return some .rejected) :
          EM TSpec γvT.denote T svT.denote ssvT.denote rsvT.denote M E HS (Option (RecvResult M))).run es) := by
  unfold abortE
  have hesG : (esG esE).eval ρ = gE es.g := by simp [esG, hes, esEnc, Expr.eval]
  have hesH : (esH esE).eval ρ = hsEncFn es.h := by simp [esH, hes, esEnc, Expr.eval]
  have hStP : (pGet (cGsSt (esG esE)) pE).eval ρ = vpTblEnc (es.g.st P) :=
    pGet_eval (cGsSt (esG esE)) pE ρ (fun Q => vpTblEnc (es.g.st Q)) P (by simp [cGsSt, hesG, cGsEnc, Expr.eval]) hp
  rw [eval_bind, (wk vRecvC_eval (esH esE) (esG esE) pE (pGet (cGsSt (esG esE)) pE) cE .none
      ρ es.h es.g P (es.g.st P) c none hHB hVR hesH hesG hp hStP hc rfl),
    bind_map_left, run_liftH_bind, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨vrRes, h'⟩ hvrMem => ?_
  have hHB' := (wk vRecv_bounded es.g P (es.g.st P) c none es.h hHB (vrRes, h') hvrMem)
  rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
  · simp [Comp.eval, StateT.run_modify, Prod.map, esMk, esG, hes1, esEnc, Expr.eval, Expr.v0]
  · simp only [Prod.map, Option.map_some, Option.map_none, StateT.run_pure, map_pure]
    set ρ₂ := Env.cons (t := .opt decT) none (Env.cons (t := .prod (.opt (.opt decT)) hsT) (some none, hsEncFn h') ρ)
    change (Comp.ret _).eval ρ₂ = _
    have hSetH := esSetH_eval vpTblEnc hsEncFn (O' := OO) esE2 (.snd .v1) ρ₂ es h' (hes2 _ _) rfl
    simp only [eval_ret, pair_eval, some_eval, inl_eval, hSetH]; rfl
  · simp only [Prod.map, Option.map_some, id_eq]
    set ρ₃ := Env.cons (t := decT) (vpTblEnc st', t', i', m')
      (Env.cons (t := .opt decT) (some (vpTblEnc st', t', i', m'))
        (Env.cons (t := .prod (.opt (.opt decT)) hsT) (some (some (vpTblEnc st', t', i', m')), hsEncFn h') ρ))
    change (Comp.ite badTE _ _).eval ρ₃ = _
    have hes3' := esSetH_eval vpTblEnc hsEncFn (O' := OO) esE3 (.snd .v2) ρ₃ es h' (hes3 _ _ _) rfl
    have hesG3 : (esG esE3).eval ρ₃ = gE es.g := by simp only [esG, Expr.eval]; rw [hes3]; rfl
    rw [eval_ite, hBad st' t' i' m' h']
    by_cases hbad : badT t'
    · simp only [hbad, decide_true, ↓reduceIte, eval_ret, pair_eval, some_eval, inl_eval, hes3',
        StateT.run_pure, map_pure]; rfl
    · simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ite]; rw [hTriv st' t' i' m' h']
      by_cases htriv : triv ⟨P.other, t', i'⟩
      · simp only [htriv, ↓reduceIte, eval_bind]
        have hPos : (Expr.pair (otherE pE3) (.pair (.fst (.snd (Expr.v0 (O := OO)))) (.fst (.snd (.snd .v0))))).eval ρ₃ =
            posEnc ⟨P.other, t', i'⟩ := by simp [ρ₃, otherE, posEnc, partyEnc_other, hp3, Expr.eval, Expr.v0]
        have hSt3 : (pGet (cGsSt (esG esE3)) pE3).eval ρ₃ = vpTblEnc (es.g.st P) :=
          pGet_eval (cGsSt (esG esE3)) pE3 ρ₃ (fun Q => vpTblEnc (es.g.st Q)) P
            (by simp [cGsSt, hesG3, cGsEnc, Expr.eval]) (hp3 _ _ _)
        rw [(wk commitEC_eval L (esSetH esE3 (.snd .v2)) (esG esE3) pE3
            (pGet (cGsSt (esG esE3)) pE3) (.fst .v0) _ ρ₃ { es with h := h' } es.g P (es.g.st P) st'
            ⟨P.other, t', i'⟩ hHB' hBound hes3' hesG3 (hp3 _ _ _) hSt3 rfl hPos),
          StateT.run_bind, bind_map_left, map_bind]
        refine bind_congr fun ⟨cmRes, es''⟩ => ?_
        rcases cmRes with _ | s_acc
        · simp [ρ₃, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
        · simp only [Prod.map, Option.map_some, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure]
          set ρ₄ := Env.cons (t := CG) (gE s_acc) (Env.cons (t := .prod (.opt CG) ET) (some (gE s_acc), esE' es'') ρ₃)
          change (Comp.ret _).eval ρ₄ = _
          have hSetG := esSetG_eval vpTblEnc hsEncFn (O' := OO) (.snd .v1) .v0 ρ₄ es'' s_acc rfl rfl
          simp only [eval_ret, pair_eval, some_eval, inr_eval, hSetG]; rfl
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte, eval_ret, pair_eval, some_eval, inl_eval]
        have hg3 : (Expr.ite (cfgC.injectFullE (.fst (.snd .v0)))
            (cGsSetWin (esG esE3) (.bool true)) (esG esE3)).eval ρ₃ =
            gE (if cfg.injectFull t' then { es.g with win := true } else es.g) := by
          rw [ite_eval, hCfg.injectFull_eq (.fst (.snd .v0)) ρ₃,
            cGsSetWin_eval vpTblEnc (O' := OO) (esG esE3) (.bool true) ρ₃ es.g hesG3]
          by_cases hf : cfg.injectFull t' <;> simp [ρ₃, hf, hesG3, Expr.eval, Expr.v0]
        rw [esSetG_eval vpTblEnc hsEncFn (O' := OO) (esSetH esE3 (.snd .v2)) _ ρ₃ { es with h := h' }
          (if cfg.injectFull t' then { es.g with win := true } else es.g) hes3' hg3]
        by_cases hf : cfg.injectFull t' <;>
          simp only [hf, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind, map_pure, Prod.map, Option.map_some, smRrEnc]

theorem injectEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L Δ qep : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·))
    {Γ'} (esE : Expr OO Γ' ET) (argE : Expr OO Γ' (.prod .bool hdrCtTy))
    (ρ : Env Γ') (es : ES) (P : Party) (c : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esE' es) (harg : argE.eval ρ = (partyEnc P, c)) :
    (injectEC hkC L Δ qep cfgC esE argE).eval ρ = rrMap <$> (injectE hk Δ qep cfg (P, c)).run es := by
  unfold injectEC injectE; rw [eval_bind_ret,
    show (Expr.pair esE argE).eval ρ = (esE' es, partyEnc P, c) by simp [Expr.eval, hes, harg]]
  set ρ₁ := Env.cons (t := .prod ET (.prod .bool hdrCtTy)) (esE' es, partyEnc P, c) ρ
  have hOther : (otherE (.fst (.snd (Expr.v0 (O := OO))))).eval ρ₁ = partyEnc P.other := by
    simp [ρ₁, otherE, partyEnc_other, Expr.eval, Expr.v0]
  have hInTr := cInTransitE_eval vpTblEnc L (esG (.fst .v0)) (otherE (.fst (.snd .v0)))
    (.snd (.snd .v0)) ρ₁ es.g P.other heqT heqE hBound.trans_le rfl hOther
  have hSafeInj := cSafeInjE_eval vpTblEnc (O' := OO) Δ (esG (.fst .v0)) ρ₁ es.g rfl
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO)))) (orE (cGsWin (esG (.fst .v0)))
        (orE (isSomeE (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
          (.not (cSafeInjE Δ (esG (.fst .v0))))))).eval ρ₁ =
      (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) by
    simp only [orE_eval, isSomeE_eval, not_eval, hInTr, Option.isSome_map, hSafeInj]
    simp [ρ₁, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0, Bool.or_assoc],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ))
  · simp [ρ₁, href, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    convert (wk recvTailC_eval L cfgC cfg hCfg ρ₁ es P c hHB hBound hVR
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl
      (.fst .v1) (.fst .v2) (.fst .v3) (.fst (.snd .v3))
      (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
      (cTrivialE L Δ (esG (.fst .v3)) (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
      (fun t' => qep + 1 < t') (es.g.trivial Δ)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ t' i' _ _ => cTrivialE_eval vpTblEnc (O' := OO) L Δ (esG (.fst .v3)) _ _ es.g ⟨P.other, t', i'⟩
        hBound.trans_le hBound.comp_le rfl (by simp [ρ₁, otherE, posEnc, partyEnc_other, Expr.eval, Expr.v0, Expr.v3])))
    rename_i vr; rcases vr with _ | _ | ⟨st', t', i', m'⟩ <;> try rfl
    dsimp only; split_ifs <;> try rfl
    congr 1; funext cm; rcases cm with _ | s₁ <;> rfl

theorem corrEC_body_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L : ℕ) (π : Policy) {Γ'} (ρ : Env Γ') (es : ES) (P : Party)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g) :
    (Comp.ite (O := OO) (I := I')
      (orE (leakDoomE L π (esG (.fst .v0)) (cAfterCorrE L (esG (.fst .v0)) (.snd .v0)))
        (corrDoomE π (esG (.fst .v0)) (.snd .v0)))
      (.ret (.pair .none (esSetAbort (.fst .v0) (.bool true))))
      (.bind (hkC.reveal (esH (.fst .v0)) (esG (.fst .v0)) (.snd .v0)
          (pGet (cGsSt (esG (.fst .v0))) (.snd .v0)))
        (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v1)) (.snd .v0) (.bool true))))
          (.ret (.pair (.some .v0)
            (esMk (cAfterCorrE L (esG (.fst .v2)) (.snd .v2)) (.snd .v1) (esAbort (.fst .v2)))))))).eval
      (Env.cons (t := .prod ET .bool) (esE' es, partyEnc P) ρ) =
    Prod.map (Option.map ckaPsEnc) esE' <$>
      ((do
        let s₁ := es.g.afterCorr P
        if π.leakDoom es.g s₁ || π.corrDoom es.g P then abortE; return none
        else match ← liftH (hk.reveal es.g P (es.g.st P)) with
          | none => abortE; return none
          | some st => modify fun es => { es with g := s₁ }; return some st :
        EM TSpec γvT.denote T svT.denote ssvT.denote rsvT.denote M E HS (Option (PartyState Γ T RSt SS RS))).run es) := by
  set ρ₁ := Env.cons (t := .prod ET .bool) (esE' es, partyEnc P) ρ
  have hAfter := cAfterCorrE_eval vpTblEnc (O' := OO) L (esG (.fst .v0)) (.snd .v0) ρ₁ es.g P
    hBound.trans_le hBound.comp_u rfl rfl
  rw [eval_ite, show (orE (leakDoomE L π (esG (.fst (Expr.v0 (O := OO)))) (cAfterCorrE L (esG (.fst .v0)) (.snd .v0)))
      (corrDoomE π (esG (.fst (Expr.v0 (O := OO)))) (.snd .v0))).eval ρ₁ =
      (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) by
    rw [orE_eval, leakDoomE_eval vpTblEnc (O' := OO) L π (esG (.fst .v0))
      (cAfterCorrE L (esG (.fst .v0)) (.snd .v0)) ρ₁ es.g (es.g.afterCorr P) (afterCorr_leaks_le hBound P) rfl hAfter,
      corrDoomE_eval vpTblEnc (O' := OO) π (esG (.fst .v0)) (.snd .v0) ρ₁ es.g P rfl rfl]]
  by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P)
  · simp only [hdoom, ↓reduceIte, eval_ret, pair_eval, abortE, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, pure_bind, map_pure, Prod.map]
    have hSetAb := esSetAbort_eval vpTblEnc hsEncFn (O' := OO) (.fst .v0) (.bool true) ρ₁ es rfl
    simp only [Expr.eval] at hSetAb ⊢; rw [hSetAb]; rfl
  · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, eval_bind]
    have hStP := pGet_eval (O' := OO) (cGsSt (esG (.fst .v0))) (.snd .v0) ρ₁ (fun Q => vpTblEnc (es.g.st Q)) P rfl rfl
    rw [hHk.reveal_eval (esH (.fst .v0)) (esG (.fst .v0)) (.snd .v0) (pGet (cGsSt (esG (.fst .v0))) (.snd .v0))
        ρ₁ es.h es.g P (es.g.st P) hHB rfl rfl rfl hStP, bind_map_left, run_liftH_bind, map_bind]
    refine bind_congr fun ⟨revRes, h'⟩ => ?_
    rcases revRes with _ | st
    · simp [ρ₁, abortE, Comp.eval, StateT.run_modify, Prod.map, esMk, esG, esEnc, Expr.eval, Expr.v0, Expr.v1]
    · simp only [Prod.map, Option.map_some, eval_caseOpt, Expr.eval, Expr.v0, Env.get_cons_zero]
      set ρ₂ := Env.cons (t := psTy) (ckaPsEnc st) (Env.cons (t := .prod (.opt psTy) hsT) (some (ckaPsEnc st), hsEncFn h') ρ₁)
      have hAfter2 := cAfterCorrE_eval vpTblEnc (O' := OO) L (esG (.fst .v2)) (.snd .v2) ρ₂ es.g P
        hBound.trans_le hBound.comp_u rfl rfl
      simp only [eval_ret, esMk, pair_eval, some_eval, hAfter2]; rfl

theorem corrEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L : ℕ) (π : Policy) {Γ'} (esE : Expr OO Γ' ET) (pE : Expr OO Γ' .bool)
    (ρ : Env Γ') (es : ES) (P : Party) (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hes : esE.eval ρ = esE' es) (hp : pE.eval ρ = partyEnc P) :
    (corrEC hkC L π esE pE).eval ρ = Prod.map (Option.map ckaPsEnc) esE' <$> (corrE hk π P).run es := by
  unfold corrEC corrE; rw [eval_bind_ret,
    show (Expr.pair esE pE).eval ρ = (esE' es, partyEnc P) by simp [Expr.eval, hes, hp]]
  set ρ₁ := Env.cons (t := .prod ET .bool) (esE' es, partyEnc P) ρ
  have hCorrOk := cCorrAllowedE_eval vpTblEnc (O' := OO) L (esG (.fst .v0)) (.snd .v0) ρ₁ es.g P
    hBound.trans_le hBound.chall_le hBound.comp_le rfl rfl
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO))))
      (orE (cGsWin (esG (.fst .v0))) (.not (cCorrAllowedE L (esG (.fst .v0)) (.snd .v0))))).eval ρ₁ =
      (es.abort || es.g.win || !(es.g.corrAllowed P)) by
    simp only [orE_eval, not_eval, hCorrOk]
    simp [ρ₁, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0, Bool.or_assoc],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
  · simp [ρ₁, href, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]; exact wk corrEC_body_eval L π ρ es P hHB hBound

end EvalNoDef

section EvalWithDef
variable [Inhabited E] (hDefaultE : defaultE = default)
  (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
  {VROk : rsvT.denote → Prop}
  (hkC : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT)
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
  (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
include hDefaultE hHk
local notation "esE'" => esEnc vpTblEnc hsEncFn
local macro "wk" f:ident args:term:max* : term => `($f hsEncFn HBounded hkC hk hHk $args*)
local macro "wkd" f:ident args:term:max* : term => `($f hDefaultE hsEncFn HBounded hkC hk hHk $args*)

theorem vSendC_eval {Γ'} (hE : Expr OO Γ' hsT) (ctxE : Expr OO Γ' CG)
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' VT) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (h : HS) (ctx : CtxV)
    (P : Party) (s : VPV) (m : M) (pair : Option (M × M)) (r : Option CCoins) (hHB : HBounded h)
    (hh : hE.eval ρ = hsEncFn h) (hctx : ctxE.eval ρ = gE ctx)
    (hp : pE.eval ρ = partyEnc P) (hs : sE.eval ρ = vpTblEnc s)
    (hm : mE.eval ρ = m) (hpair : pairE.eval ρ = pair) (hr : rE.eval ρ = r) :
    (vSendC hkC hE ctxE pE sE mE pairE rE).eval ρ =
      Prod.map (Option.map (Prod.map vpTblEnc id)) hsEncFn <$> (vSend hk ctx P s m pair r).run h := by
  unfold vSendC; rw [vSend_eq_bind, eval_bind_ret,
    show (Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE)))))).eval ρ =
      (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, m, pair, r) by
      simp [Expr.eval, hh, hctx, hp, hs, hm, hpair, hr]]
  set ρ₁ := Env.cons (t := .prod hsT (.prod CG (.prod .bool (.prod VT (.prod (.base .msg)
    (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins))))))))
    (hsEncFn h, gE ctx, partyEnc P, vpTblEnc s, m, pair, r) ρ
  rw [eval_bind, StateT.run_bind, map_bind,
    (wk vSendStep1C_eval (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
      ρ₁ h ctx P s r hHB rfl rfl rfl rfl rfl), bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ (fun ⟨s₁?, h₁⟩ hmem => ?_)
  have hHB₁ := (wk vSendStep1_bounded ctx P s r h hHB (s₁?, h₁) hmem)
  rcases s₁? with _ | s₁
  · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [Prod.map, Option.map_some]; rw [eval_caseOpt_fst_v0_some, eval_caseOpt]
    set ρ₂ := Env.cons (t := VT) (vpTblEnc s₁) (Env.cons (t := .prod (.opt VT) hsT) (some (vpTblEnc s₁), hsEncFn h₁) ρ₁)
    rw [show (vpVS (Expr.v0 (O := OO))).eval ρ₂ = s₁.vS from rfl]
    rcases hs1vS : s₁.vS with _ | v
    · simp [ρ₂, ρ₁, eval_ret, StateT.run_pure, ckaOps, hDefaultE, vpTcurNat, vpTcur, vpTblEnc, vpEnc, Expr.eval, Expr.v0, Expr.v1]
    · simp only [eval_bind]; set ρ₃ := Env.cons (t := ssvT) v ρ₂
      have hFs := hHk.fsSend_eval (.snd .v2) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
        (vpTcurNat .v1) .v0 (.pair (vpTcurNat .v1) (vpTcur .v1))
        (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
        ρ₃ h₁ ctx P hHB₁ rfl rfl rfl
      change (hkC.fsSend _ _ _ _ _ _ _ _).eval ρ₃ =
        Prod.map id hsEncFn <$> (hk.fsSend ctx P s₁.tcur v (s₁.tcur, s₁.curCkaMsg) m pair).run h₁ at hFs
      rw [hFs, StateT.run_bind, map_bind, bind_map_left]; refine bind_congr fun ⟨fsRes, h₂⟩ => ?_
      rcases fsRes with _ | ⟨v', e⟩
      · simp [ρ₃, ρ₂, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
      · simp only [Prod.map, id_eq, Option.map_some, StateT.run_pure, map_pure]
        rw [eval_caseOpt_fst_v0_some]
        set ρ₄ := Env.cons (t := .prod ssvT (.base .ct)) (v', e)
          (Env.cons (t := .prod (.opt (.prod ssvT (.base .ct))) hsT) (some (v', e), hsEncFn h₂) ρ₃)
        have hSetVS := vpSetVS_eval (O' := OO) (Expr.v3 (O := OO)) (.some (.fst .v0)) ρ₄ s₁ rfl
        simp only [eval_ret, pair_eval, some_eval, hSetVS]; rfl

private theorem vSendRecordEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (L Δ : ℕ) (isChall : Bool) {Γ'} (esE : Expr OO Γ' ET) (s1E : Expr OO Γ' CG)
    (pE : Expr OO Γ' .bool) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ' (.opt (.base .ccoins)))
    (es1E : Expr OO (.prod (.opt (.prod VT hdrCtTy)) hsT :: Γ') ET)
    (es2E : Expr OO (.prod VT hdrCtTy :: .prod (.opt (.prod VT hdrCtTy)) hsT :: Γ') ET)
    (s1_2E : Expr OO (.prod VT hdrCtTy :: .prod (.opt (.prod VT hdrCtTy)) hsT :: Γ') CG)
    (p2E : Expr OO (.prod VT hdrCtTy :: .prod (.opt (.prod VT hdrCtTy)) hsT :: Γ') .bool)
    (m2E : Expr OO (.prod VT hdrCtTy :: .prod (.opt (.prod VT hdrCtTy)) hsT :: Γ') (.base .msg))
    (ρ : Env Γ') (es : ES) (s₁ : CtxV) (P : Party) (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (hHB : HBounded es.h) (hComp : s₁.comp.dedup.length ≤ L)
    (hes : esE.eval ρ = esE' es) (hs1 : s1E.eval ρ = gE s₁)
    (hp : pE.eval ρ = partyEnc P) (hm : mE.eval ρ = m) (hpair : pairE.eval ρ = pair) (hr : rE.eval ρ = r)
    (hes1 : ∀ x, es1E.eval (.cons x ρ) = esE' es)
    (hes2 : ∀ x y, es2E.eval (.cons y (.cons x ρ)) = esE' es)
    (hs1_2 : ∀ x y, s1_2E.eval (.cons y (.cons x ρ)) = gE s₁)
    (hp2 : ∀ x y, p2E.eval (.cons y (.cons x ρ)) = partyEnc P)
    (hm2 : ∀ x y, m2E.eval (.cons y (.cons x ρ)) = m) :
    (Comp.bind (vSendC hkC (esH esE) s1E pE (pGet (cGsSt s1E) pE) mE pairE rE)
      (Comp.caseOpt (.fst .v0)
        (Comp.ret (.pair .none (esMk (esG es1E) (.snd .v0) (.bool true))))
        (Comp.ret (.pair (.some (.snd .v0))
          (esMk (cRecordE L Δ s1_2E p2E (.fst .v0)
            (.pair (.pair p2E (.pair (pGet (cGsEpoch s1_2E) p2E)
              (.add (pGet (cGsIdx s1_2E) p2E) (.nat 1)))) (.pair m2E (.snd .v0)))
            (.bool isChall)) (.snd .v1) (esAbort es2E)))))).eval ρ =
      Prod.map id esE' <$>
        ((vSend hk s₁ P (s₁.st P) m pair r).run es.h >>= fun ⟨x, h'⟩ =>
          match x with
          | none => pure (none, { es with h := h', abort := true })
          | some (st', c) =>
            pure (some c, { es with h := h', g := s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall })) := by
  have hStP : (pGet (cGsSt s1E) pE).eval ρ = vpTblEnc (s₁.st P) :=
    pGet_eval (cGsSt s1E) pE ρ (fun Q => vpTblEnc (s₁.st Q)) P (by simp [cGsSt, hs1, cGsEnc, Expr.eval]) hp
  have hH : (esH esE).eval ρ = hsEncFn es.h := by simp [esH, hes, esEnc, Expr.eval]
  rw [eval_bind, (wkd vSendC_eval (esH esE) s1E pE (pGet (cGsSt s1E) pE) mE pairE rE
      ρ es.h s₁ P (s₁.st P) m pair r hHB hH hs1 hp hStP hm hpair hr),
    bind_map_left, map_bind]
  refine bind_congr fun ⟨vsRes, h'⟩ => ?_
  rcases vsRes with _ | ⟨st', c⟩
  · simp [Comp.eval, Prod.map, esMk, esG, hes1, esEnc, Expr.eval, Expr.v0]
  · simp only [Prod.map, Option.map_some, id_eq, map_pure]; rw [eval_caseOpt_fst_v0_some]
    set ρ₃ := Env.cons (t := .prod VT hdrCtTy) (vpTblEnc st', c)
      (Env.cons (t := .prod (.opt (.prod VT hdrCtTy)) hsT) (some (vpTblEnc st', c), hsEncFn h') ρ)
    have hEp3 := pGet_eval (cGsEpoch s1_2E) p2E ρ₃ s₁.epoch P (by simp [ρ₃, cGsEpoch, hs1_2, cGsEnc, Expr.eval]) (hp2 _ _)
    have hIdx3 := pGet_eval (cGsIdx s1_2E) p2E ρ₃ s₁.idx P (by simp [ρ₃, cGsIdx, hs1_2, cGsEnc, Expr.eval]) (hp2 _ _)
    have hRecE : (Expr.pair (.pair p2E (.pair (pGet (cGsEpoch s1_2E) p2E)
        (.add (pGet (cGsIdx s1_2E) p2E) (.nat 1)))) (.pair m2E (.snd .v0))).eval ρ₃ =
        cRecEnc ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ := by simp only [ρ₃, Expr.eval, hp2, hEp3, hIdx3, hm2]; rfl
    have hRecord := cRecordE_eval vpTblEnc (O' := OO) L Δ s1_2E p2E (.fst .v0) _ (.bool isChall)
      ρ₃ s₁ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ hComp (hs1_2 _ _) (hp2 _ _) rfl hRecE
    have hAb : (esAbort es2E).eval ρ₃ = es.abort := by simp [ρ₃, esAbort, hes2, esEnc, Expr.eval]
    simp only [eval_ret, esMk, pair_eval, some_eval, hRecord, hAb]; rfl

theorem transmitEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (L Δ qep : ℕ) (π : Policy) {Γ'} (esE : Expr OO Γ' ET)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ') (es : ES) (P : Party) (m : M) (r : Option CCoins)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hes : esE.eval ρ = esE' es) (harg : argE.eval ρ = (partyEnc P, m, r)) :
    (transmitEC hkC L Δ qep π esE argE).eval ρ = Prod.map id esE' <$> (transmitE hk Δ qep π (P, m, r)).run es := by
  unfold transmitEC transmitE; rw [eval_bind_ret,
    show (Expr.pair esE argE).eval ρ = (esE' es, partyEnc P, m, r) by simp [Expr.eval, hes, harg]]
  set ρ₁ := Env.cons (t := .prod ET (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) (esE' es, partyEnc P, m, r) ρ
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO)))) (cGsWin (esG (.fst .v0)))).eval ρ₁ = (es.abort || es.g.win) by
    simp [ρ₁, orE_eval, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win)
  · simp [ρ₁, hab, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte, eval_caseOpt]
    rw [show (cEpMgmtE Δ qep (esG (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0))
        (isSomeE (.snd (.snd (.snd .v0))))).eval ρ₁ = (es.g.epMgmt Δ qep P r.isSome).map gE by
      simpa [ρ₁, isSomeE_eval, Expr.eval, Expr.v0] using
        cEpMgmtE_eval vpTblEnc (O' := OO) Δ qep (esG (.fst .v0)) (.fst (.snd .v0))
          (isSomeE (.snd (.snd (.snd .v0)))) ρ₁ es.g P rfl rfl]
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · simp only [Option.map_some]; set ρ₂ := Env.cons (t := CG) (gE s₁) ρ₁
      rw [eval_ite, leakDoomE_eval vpTblEnc (O' := OO) L π (esG (.fst .v1)) .v0 ρ₂ es.g s₁
        (epMgmt_leaks_le hBound hep) rfl rfl]
      by_cases hdoom : π.leakDoom es.g s₁
      · simp only [hdoom, ↓reduceIte, eval_ret, pair_eval, abortE,
          StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, Prod.map]
        have hSetAb := esSetAbort_eval vpTblEnc hsEncFn (O' := OO) (.fst .v1) (.bool true) ρ₂ es rfl
        simp only [Expr.eval] at hSetAb ⊢; rw [hSetAb]; rfl
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
        rw [(wkd vSendRecordEC_eval L Δ false
          (.fst .v1) .v0 (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) .none (.snd (.snd (.snd .v1)))
          (.fst .v2) (.fst .v3) .v2 (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
          ρ₂ es s₁ P m none r hHB ((epMgmt_lists_eq hep).2.2.1 ▸ hBound.comp_le)
          rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)),
          run_liftH_bind, map_bind, map_bind]
        refine bind_congr fun ⟨vsRes, h'⟩ => ?_; rcases vsRes with _ | ⟨st', c⟩ <;> simp [abortE, StateT.run_modify]

theorem challEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (L Δ qep : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (π : Policy) {Γ'} (esE : Expr OO Γ' ET)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (es : ES) (P : Party) (m₀ m₁ : M) (r : Option CCoins)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hes : esE.eval ρ = esE' es) (harg : argE.eval ρ = (partyEnc P, m₀, m₁, r)) :
    (challEC hkC L Δ qep cfgC π esE argE).eval ρ =
      Prod.map id esE' <$> (challE hk Δ qep cfg π (P, m₀, m₁, r)).run es := by
  unfold challEC challE; rw [eval_bind_ret,
    show (Expr.pair esE argE).eval ρ = (esE' es, partyEnc P, m₀, m₁, r) by simp [Expr.eval, hes, harg]]
  set ρ₁ := Env.cons (t := .prod ET (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (esE' es, partyEnc P, m₀, m₁, r) ρ
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO)))) (cGsWin (esG (.fst .v0)))).eval ρ₁ = (es.abort || es.g.win) by
    simp [ρ₁, orE_eval, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win)
  · simp [ρ₁, hab, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte, eval_caseOpt]
    rw [show (cEpMgmtE Δ qep (esG (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0))
        (isSomeE (.snd (.snd (.snd (.snd .v0)))))).eval ρ₁ = (es.g.epMgmt Δ qep P r.isSome).map gE by
      simpa [ρ₁, isSomeE_eval, Expr.eval, Expr.v0] using
        cEpMgmtE_eval vpTblEnc (O' := OO) Δ qep (esG (.fst .v0)) (.fst (.snd .v0))
          (isSomeE (.snd (.snd (.snd (.snd .v0))))) ρ₁ es.g P rfl rfl]
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · simp only [Option.map_some]; set ρ₂ := Env.cons (t := CG) (gE s₁) ρ₁
      have hSafe := cSafeChE_eval vpTblEnc (O' := OO) Δ .v0 (.fst (.snd .v1)) ρ₂ s₁ P rfl rfl
      have hEp2 := pGet_eval (O' := OO) (cGsEpoch .v0) (.fst (.snd .v1)) ρ₂ s₁.epoch P rfl rfl
      have hChOK : (cfgC.challOKE (pGet (cGsEpoch .v0) (.fst (.snd .v1)))).eval ρ₂ =
          cfg.challAllowedIn (s₁.epoch P) := by rw [hCfg.challOK_eq, hEp2]
      rw [eval_ite, show (orE (.not (cSafeChE Δ (Expr.v0 (O := OO)) (.fst (.snd .v1))))
          (.not (cfgC.challOKE (pGet (cGsEpoch .v0) (.fst (.snd .v1)))))).eval ρ₂ =
          (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) by simp [orE_eval, Expr.eval, hSafe, hChOK]]
      by_cases hch : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P)))
      · simp [ρ₂, ρ₁, hch, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
      · simp only [hch, Bool.false_eq_true, ↓reduceIte, eval_ite]
        rw [leakDoomE_eval vpTblEnc (O' := OO) L π (esG (.fst .v1)) .v0 ρ₂ es.g s₁
          (epMgmt_leaks_le hBound hep) rfl rfl]
        by_cases hdoom : π.leakDoom es.g s₁
        · simp only [hdoom, ↓reduceIte, eval_ret, pair_eval, abortE,
            StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, Prod.map]
          have hSetAb := esSetAbort_eval vpTblEnc hsEncFn (O' := OO) (.fst .v1) (.bool true) ρ₂ es rfl
          simp only [Expr.eval] at hSetAb ⊢; rw [hSetAb]; rfl
        · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
          set mChall := (cfg.challMsg (s₁.epoch P)).getD (if es.g.b then m₁ else m₀)
          have hmChall2 : (cfgC.challMsgE (pGet (cGsEpoch .v0) (.fst (.snd .v1)))
              (cGsB (esG (.fst .v1))) (.fst (.snd (.snd .v1)))
              (.fst (.snd (.snd (.snd .v1))))).eval ρ₂ = mChall := by rw [hCfg.challMsg_eq, hEp2]; rfl
          rw [(wkd vSendRecordEC_eval L Δ true
            (.fst .v1) .v0 (.fst (.snd .v1))
            (cfgC.challMsgE (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (cGsB (esG (.fst .v1)))
              (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))
            (.some (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))))
            (.snd (.snd (.snd (.snd .v1))))
            (.fst .v2) (.fst .v3) .v2 (.fst (.snd .v3))
            (cfgC.challMsgE (pGet (cGsEpoch .v2) (.fst (.snd .v3))) (cGsB (esG (.fst .v3)))
              (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3)))))
            ρ₂ es s₁ P mChall (some (m₀, m₁)) r hHB ((epMgmt_lists_eq hep).2.2.1 ▸ hBound.comp_le)
            rfl rfl rfl hmChall2 rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun x y => by rw [hCfg.challMsg_eq, pGet_eval (cGsEpoch .v2) (.fst (.snd .v3))
              (.cons y (.cons x ρ₂)) s₁.epoch P rfl rfl]; rfl)),
            run_liftH_bind, map_bind, map_bind]
          refine bind_congr fun ⟨vsRes, h'⟩ => ?_; rcases vsRes with _ | ⟨st', c⟩ <;> simp [abortE, StateT.run_modify]

/-- Step-level evaluation agreement between decoded `implEC` and `Engine.implE`. -/
theorem rdec_implEC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (L Δ qep maxSkip : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·)) (π : Policy)
    {Γ'} (esE : Expr OO Γ' ET) (qE : Expr OO Γ' SMQ) (ρ : Env Γ') (es : ES)
    (q : (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ P t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esE' es) (hq : qE.eval ρ = (SMC).qenc q) :
    ((fun p => ((SMC).rdec q p.1, p.2)) <$> (implEC hkC L Δ qep maxSkip cfgC π esE qE).eval ρ) =
      Prod.map id esE' <$> (implE hk Δ qep maxSkip cfg π (.inr q)).run es := by
  unfold implEC implE; rw [eval_bind_ret,
    show (Expr.pair esE qE).eval ρ = (esE' es, (SMC).qenc q) by simp [Expr.eval, hes, hq]]
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P <;>
    simp only [ckaSMCodec, Comp.eval, Expr.eval, Expr.v0, Env.get_cons_zero]
  all_goals first
    | rw [(wkd transmitEC_eval L Δ qep π _ _ _ es P m r hHB hBound rfl rfl)]
    | rw [(wkd challEC_eval L Δ qep cfgC cfg hCfg π _ _ _ es P m₀ m₁ r hHB hBound rfl rfl)]
    | rw [(wk deliverEC_eval L maxSkip cfgC cfg hCfg heqT heqM heqE _ _ _ es P c hHB hBound (hVR P) rfl rfl)]
    | rw [(wk injectEC_eval L Δ qep cfgC cfg hCfg heqT heqE _ _ _ es P c hHB hBound (hVR P) rfl rfl)]
    | rw [(wk corrEC_eval L π _ _ _ es P hHB hBound rfl rfl)]
  all_goals
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact bind_congr fun ⟨res, _⟩ => by
      first | rfl | (rcases res with _ | (_ | _) <;> rfl)

end EvalWithDef

theorem privOutC_eval [DecidableEq M] (hsEncFn : HS → hsT.denote) (L Δ : ℕ) (π : Policy)
    (drawBit : ∀ {Γ''}, Comp OO I' Γ'' .bool)
    (hDrawBit : ∀ {Γ''} (ρ' : Env Γ''), (drawBit (Γ'' := Γ'')).eval ρ' =
      (liftM ($ᵗ Bool : ProbComp Bool) : TComp TSpec Bool))
    {Γ'} (bE b'E : Expr OO Γ' .bool) (esE : Expr OO Γ' (esTy VT hsT)) (ρ : Env Γ')
    (b b' : Bool) (es : ES) (hLeaks : es.g.leaks.length ≤ L)
    (hb : bE.eval ρ = b) (hb' : b'E.eval ρ = b') (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) :
    (privOutC L Δ π drawBit bE b'E esE).eval ρ = privOut Δ π b b' es := by
  unfold privOutC privOut
  rw [eval_ite, privValidE_eval vpTblEnc hsEncFn (O' := OO) L Δ π esE ρ es hLeaks hes]; unfold privValid
  by_cases hpv : (!es.abort && lastLeakGuessAdmissible Δ π.tL π.tStar && canon π.tStar es.g == π.tL)
  · simp [hpv, eval_ret, boolEq_eval, hb, hb']
  · simp [hpv, hDrawBit]

end WithHooksEval

/-! ### Handler `g`-state support characterization and `SMEngineInv` preservation -/

theorem SMEngineInv.of_lists_eq {St Msg C : Type} {L B q : ℕ} {s s' : GameState St Msg C}
    (h : SMEngineInv L B q s) (hTr : s'.trans = s.trans) (hCh : s'.chall = s.chall)
    (hLk : s'.leaks = s.leaks) (hCr : s'.corrs = s.corrs) (hCp : s'.comp = s.comp) :
    SMEngineInv L B q s' :=
  let ⟨h1, h2, h3, h4, ⟨U, hU, hTrU, hCpU⟩, h6, h7⟩ := h
  ⟨hTr ▸ h1, hCh ▸ h2, hLk ▸ h3, hCr ▸ h4, ⟨U, hU, hTr ▸ hTrU, hCp ▸ hCpU⟩, h6, h7⟩

theorem SMEngineInv.epMgmt_record {St Msg C : Type} {L B q Δ qep : ℕ}
    {s s₁ : GameState St Msg C} {P : Party} {bad : Bool}
    (hInv : SMEngineInv L B (q + 1) s) (hep : s.epMgmt Δ qep P bad = some s₁)
    (st' : St) (r : Record Msg C) (isChall : Bool) :
    SMEngineInv L B q (s₁.record Δ P st' r isChall) := by
  obtain ⟨hTr, hCh, hCp, hCr⟩ := epMgmt_lists_eq hep
  have hLk := epMgmt_leaks_le_succ hep; obtain ⟨U, hU, hTrU, hCpU⟩ := hInv.comp_u
  have hChallLen : (s₁.record Δ P st' r isChall).chall.length ≤ s.chall.length + 1 := by
    cases isChall <;> simp [GameState.record, hCh]
  refine ⟨by simp [GameState.record, hTr]; have := hInv.trans_le; omega,
    by have := hInv.chall_le; omega,
    by simp [GameState.record]; have := hInv.leaks_le; omega,
    by simp [GameState.record, hCr]; have := hInv.corrs_le; omega,
    ⟨r.pos :: U, by simp; omega, ?_, ?_⟩, hInv.b_succ_le, hInv.bb_le⟩
  · intro r' hr'; simp only [GameState.record, hTr, List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hTrU r' hr')
  · intro p hp; simp only [GameState.record, hCp] at hp; split_ifs at hp
    · exact List.mem_cons_of_mem _ (hCpU p hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hCpU p hp)

theorem SMEngineInv.accept {St Msg C : Type} {L B q : ℕ} {s : GameState St Msg C}
    (hInv : SMEngineInv L B q s) (P : Party) (st' : St) (pos : Pos) :
    SMEngineInv L B q (s.accept P st' pos) :=
  let ⟨U, hU, hTrU, hCpU⟩ := hInv.comp_u
  ⟨by have := List.length_filter_le (fun r : Record Msg C => r.pos != pos) s.trans
      have := hInv.trans_le; exact Nat.le_trans (Nat.add_le_add_right ‹_› q) ‹_›,
   by have := List.length_filter_le (fun p : Pos => p != pos) s.chall
      have := hInv.chall_le; exact Nat.le_trans (Nat.add_le_add_right ‹_› q) ‹_›,
   hInv.leaks_le, hInv.corrs_le,
   ⟨U, hU, fun r hr => hTrU r (List.mem_of_mem_filter hr), fun p hp => hCpU p (List.mem_of_mem_filter hp)⟩,
   hInv.b_succ_le, hInv.bb_le⟩

theorem SMEngineInv.afterCorr {St Msg C : Type} {L B q : ℕ} {s : GameState St Msg C}
    (hInv : SMEngineInv L B (q + 1) s) (P : Party) : SMEngineInv L B q (s.afterCorr P) := by
  obtain ⟨U, hU, hTrU, hCpU⟩ := hInv.comp_u
  refine ⟨by simp [GameState.afterCorr, GameState.leak]; have := hInv.trans_le; omega,
    by simp [GameState.afterCorr, GameState.leak]; have := hInv.chall_le; omega,
    by simp [GameState.afterCorr, GameState.leak]; have := hInv.leaks_le; omega,
    by simp [GameState.afterCorr]; have := hInv.corrs_le; omega,
    ⟨U, by omega, fun r hr => hTrU r hr, ?_⟩, hInv.b_succ_le, hInv.bb_le⟩
  intro p hp; simp only [GameState.afterCorr, GameState.leak, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨r, hr, rfl⟩ | hp
  · exact hTrU r (List.mem_of_mem_filter hr)
  · exact hCpU p hp

section SupportInv
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
local notation "VPV" => VP γV T σV ssV rsV
local notation "CtxV" => Ctx γV T σV ssV rsV M E
local notation "ES" => EState VPV M (Header T × E) HS

theorem commitE_support_g (es : ES) (s : CtxV) (P : Party) (old new : VPV) (pos : Pos) :
    ∀ res ∈ support ((commitE hk s P old new pos).run es),
      res.2.g = es.g ∧
      ∀ s₁, res.1 = some s₁ →
        ∃ new' h', (some new', h') ∈ support ((hk.commit (s.accept P new pos) P old new).run es.h) ∧
          s₁ = { s.accept P new pos with st := Function.update (s.accept P new pos).st P new' } := by
  intro ⟨cmRes, es'⟩ hmem; unfold commitE abortE at hmem
  rw [run_liftH_bind, mem_support_bind_iff] at hmem; obtain ⟨⟨ans, h'⟩, hcm, hmem⟩ := hmem
  rcases ans with _ | new' <;> (supp_pure hmem; rcases hmem with ⟨rfl, rfl⟩)
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun s₁ hs₁ => by cases hs₁; exact ⟨new', h', hcm, rfl⟩⟩

theorem recvTail_support (cfg : Config M) (es : ES) (P : Party) (c : Header T × E)
    (badT : ℕ → Prop) [DecidablePred badT] (triv : Pos → Bool) (Inv : ES → Prop)
    (hSameG : ∀ {vrRes h'},
      (vrRes, h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h) →
      ∀ (ab w : Bool), Inv { g := if w then { es.g with win := true } else es.g, h := h', abort := ab })
    (hCommit : ∀ {st' t' i' m' h' cmRes es''},
      (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h) →
      (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) →
      match cmRes with | none => Inv es'' | some s₁ => Inv { es'' with g := s₁ }) :
    ∀ res ∈ support (((do
      match ← liftH (vRecv hk es.g P (es.g.st P) c none) with
      | none => abortE; return none
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if badT t' then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if triv pos then
          match ← commitE hk es.g P (es.g.st P) st' pos with
          | none => return none
          | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
          return some .rejected) :
      EM TSpec γV T σV ssV rsV M E HS (Option (RecvResult M))).run es), Inv res.2 := by
  intro ⟨out, es'⟩ hmem; unfold abortE at hmem
  rw [run_liftH_bind, mem_support_bind_iff] at hmem; obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
  rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
  · sp_rfl hmem; exact hSameG hvr true false
  · sp_rfl hmem; exact hSameG hvr es.abort false
  · by_cases hbad : badT t'
    · simp only [hbad, ↓reduceIte] at hmem; sp_rfl hmem; exact hSameG hvr es.abort false
    · simp only [hbad, ↓reduceIte] at hmem
      by_cases htriv : triv ⟨P.other, t', i'⟩
      · simp only [htriv, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨cmRes, es''⟩, hcm, hmem⟩ := hmem; have hC := hCommit hvr hcm
        rcases cmRes with _ | s₁ <;> (sp_rfl hmem; exact hC)
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
        by_cases hf : cfg.injectFull t'
        · simp only [hf, ↓reduceIte] at hmem; sp_rfl hmem; exact hSameG hvr es.abort true
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hmem; sp_rfl hmem; exact hSameG hvr es.abort false

theorem transmitE_support_g [Inhabited E] {Δ qep : ℕ} (π : Policy) (es : ES)
    (P : Party) (m : M) (r : Option CCoins) :
    ∀ res ∈ support ((transmitE hk Δ qep π (P, m, r)).run es),
      res.2.g = es.g ∨
      ∃ s₁ st' c h', es.g.epMgmt Δ qep P r.isSome = some s₁ ∧
        (some (st', c), h') ∈ support ((vSend hk s₁ P (s₁.st P) m none r).run es.h) ∧
        res.2.g = s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false := by
  intro ⟨out, es'⟩ hmem; unfold transmitE abortE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · simp only [hab, ↓reduceIte] at hmem; sp_inl hmem
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · simp only [hep] at hmem; sp_inl hmem
    · simp only [hep] at hmem
      by_cases hdoom : π.leakDoom es.g s₁
      · simp only [hdoom, ↓reduceIte] at hmem; sp_inl hmem
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
        rcases vsRes with _ | ⟨st', c⟩
        · sp_inl hmem
        · sp_rfl hmem; exact Or.inr ⟨s₁, st', c, h', rfl, hvs, rfl⟩

theorem challE_support_g [Inhabited E] {Δ qep : ℕ} (cfg : Config M) (π : Policy) (es : ES)
    (P : Party) (m₀ m₁ : M) (r : Option CCoins) :
    ∀ res ∈ support ((challE hk Δ qep cfg π (P, m₀, m₁, r)).run es),
      res.2.g = es.g ∨
      ∃ s₁ st' c h', es.g.epMgmt Δ qep P r.isSome = some s₁ ∧
        let mChall := (cfg.challMsg (s₁.epoch P)).getD (if es.g.b then m₁ else m₀)
        (some (st', c), h') ∈ support ((vSend hk s₁ P (s₁.st P) mChall (some (m₀, m₁)) r).run es.h) ∧
        res.2.g = s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mChall, c⟩ true := by
  intro ⟨out, es'⟩ hmem; unfold challE abortE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · simp only [hab, ↓reduceIte] at hmem; sp_inl hmem
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · simp only [hep] at hmem; sp_inl hmem
    · simp only [hep] at hmem
      by_cases hch : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P)))
      · simp only [hch, ↓reduceIte] at hmem; sp_inl hmem
      · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hmem
        by_cases hdoom : π.leakDoom es.g s₁
        · simp only [hdoom, ↓reduceIte] at hmem; sp_inl hmem
        · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
          rcases vsRes with _ | ⟨st', c⟩
          · sp_inl hmem
          · sp_rfl hmem; exact Or.inr ⟨s₁, st', c, h', rfl, hvs, rfl⟩

theorem deliverE_support_g [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {maxSkip : ℕ} (cfg : Config M) (es : ES) (P : Party) (c : Header T × E) :
    ∀ res ∈ support ((deliverE hk maxSkip cfg (P, c)).run es),
      res.2.g = es.g ∨ res.2.g = { es.g with win := true } ∨
      ∃ r st' t' i' m' h' s₁ es'', es.g.inTransit P.other c = some r ∧
        (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c (some r)).run es.h) ∧
        (some s₁, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' r.pos).run { es with h := h' }) ∧
        (res.2.g = s₁ ∨ res.2.g = { s₁ with win := true }) := by
  intro ⟨out, es'⟩ hmem; unfold deliverE abortE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · simp only [hab, ↓reduceIte] at hmem; sp_inl hmem
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp only [htr] at hmem; sp_inl hmem
    · simp only [htr, run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · sp_inl hmem
      · by_cases hmust : (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r)
        · simp only [hmust, ↓reduceIte] at hmem; sp_rfl hmem; exact Or.inr (Or.inl rfl)
        · simp only [hmust, Bool.false_eq_true, ↓reduceIte] at hmem; sp_inl hmem
      · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨cmRes, es''⟩, hcm, hmem⟩ := hmem
        rcases cmRes with _ | s₁
        · sp_rfl hmem
          exact Or.inl (commitE_support_g hk { es with h := h' } es.g P (es.g.st P) st' r.pos (none, _) hcm).1
        · sp_rfl hmem
          refine Or.inr (Or.inr ⟨r, st', t', i', m', h', s₁, es'', rfl, hvr, hcm, ?_⟩)
          split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem injectE_support_g [DecidableEq T] [DecidableEq E]
    {Δ qep : ℕ} (cfg : Config M) (es : ES) (P : Party) (c : Header T × E) :
    ∀ res ∈ support ((injectE hk Δ qep cfg (P, c)).run es),
      res.2.g = es.g ∨ res.2.g = { es.g with win := true } ∨
      ∃ st' t' i' m' h' s₁ es'',
        (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h) ∧
        (some s₁, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) ∧
        res.2.g = s₁ := by
  intro ⟨out, es'⟩ hmem; unfold injectE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ))
  · simp only [href, ↓reduceIte] at hmem; sp_inl hmem
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    refine recvTail_support hk cfg es P c (fun t' => qep + 1 < t') (es.g.trivial Δ)
      (fun e => e.g = es.g ∨ e.g = { es.g with win := true } ∨
        ∃ st' t' i' m' h' s₁ es'',
          (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h) ∧
          (some s₁, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) ∧
          e.g = s₁)
      (fun _ _ w => by cases w <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)])
      (fun {_ _ _ _ h' cmRes es''} hvr hcm => ?_) _ hmem
    rcases cmRes with _ | s₁
    · exact Or.inl (commitE_support_g hk { es with h := h' } es.g P (es.g.st P) _ _ (none, es'') hcm).1
    · exact Or.inr (Or.inr ⟨_, _, _, _, h', s₁, es'', hvr, hcm, rfl⟩)

theorem corrE_support_g (π : Policy) (es : ES) (P : Party) :
    ∀ res ∈ support ((corrE hk π P).run es), res.2.g = es.g ∨ res.2.g = es.g.afterCorr P := by
  intro ⟨out, es'⟩ hmem; unfold corrE abortE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
  · simp only [href, ↓reduceIte] at hmem; sp_inl hmem
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P)
    · simp only [hdoom, ↓reduceIte] at hmem; sp_inl hmem
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, _, hmem⟩ := hmem
      rcases revRes with _ | st <;> (sp_rfl hmem; first | exact Or.inl rfl | exact Or.inr rfl)

theorem commitE_inv {L B q : ℕ} (es : ES) (s : CtxV) (P : Party) (old new : VPV) (pos : Pos)
    (hEs : SMEngineInv L B q es.g) (hS : SMEngineInv L B q s) :
    ∀ res ∈ support ((commitE hk s P old new pos).run es),
      SMEngineInv L B q res.2.g ∧ (∀ s₁, res.1 = some s₁ → SMEngineInv L B q s₁) := by
  intro res hmem; obtain ⟨hg, hs₁⟩ := commitE_support_g hk es s P old new pos res hmem
  refine ⟨hg ▸ hEs, fun s₁ h => ?_⟩; obtain ⟨_, _, _, rfl⟩ := hs₁ s₁ h
  exact (hS.accept P new pos).of_lists_eq rfl rfl rfl rfl rfl

theorem transmitE_inv [Inhabited E] {L B q Δ qep : ℕ} (π : Policy) (es : ES)
    (arg : Party × M × Option CCoins) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((transmitE hk Δ qep π arg).run es), SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, m, r⟩; intro res hmem
  rcases transmitE_support_g hk π es P m r res hmem with hg | ⟨s₁, st', c, _, hep, _, hg⟩
  · exact hg ▸ hInv.mono (Nat.le_succ q)
  · exact hg ▸ hInv.epMgmt_record hep st' _ false

theorem challE_inv [Inhabited E] {L B q Δ qep : ℕ} (cfg : Config M) (π : Policy) (es : ES)
    (arg : Party × M × M × Option CCoins) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((challE hk Δ qep cfg π arg).run es), SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, m₀, m₁, r⟩; intro res hmem
  rcases challE_support_g hk cfg π es P m₀ m₁ r res hmem with hg | ⟨s₁, st', c, _, hep, _, hg⟩
  · exact hg ▸ hInv.mono (Nat.le_succ q)
  · exact hg ▸ hInv.epMgmt_record hep st' _ true

theorem deliverE_inv [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {L B q maxSkip : ℕ} (cfg : Config M) (es : ES) (arg : Party × (Header T × E))
    (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((deliverE hk maxSkip cfg arg).run es), SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, c⟩; intro res hmem; have hInvQ := hInv.mono (Nat.le_succ q)
  rcases deliverE_support_g hk cfg es P c res hmem
    with hg | hg | ⟨r, st', _, _, _, h', s₁, _, _, _, hcm, hg | hg⟩
  · exact hg ▸ hInvQ
  · exact hg ▸ hInvQ.of_lists_eq rfl rfl rfl rfl rfl
  · exact hg ▸ (commitE_inv hk { es with h := h' } es.g P (es.g.st P) st' r.pos hInvQ hInvQ _ hcm).2 s₁ rfl
  · exact hg ▸ ((commitE_inv hk { es with h := h' } es.g P (es.g.st P) st' r.pos hInvQ hInvQ _ hcm).2 s₁ rfl).of_lists_eq rfl rfl rfl rfl rfl

theorem injectE_inv [DecidableEq T] [DecidableEq E]
    {L B q Δ qep : ℕ} (cfg : Config M) (es : ES) (arg : Party × (Header T × E))
    (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((injectE hk Δ qep cfg arg).run es), SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, c⟩; intro res hmem; have hInvQ := hInv.mono (Nat.le_succ q)
  rcases injectE_support_g hk cfg es P c res hmem with hg | hg | ⟨st', t', i', _, h', s₁, _, _, hcm, hg⟩
  · exact hg ▸ hInvQ
  · exact hg ▸ hInvQ.of_lists_eq rfl rfl rfl rfl rfl
  · exact hg ▸ (commitE_inv hk { es with h := h' } es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ hInvQ hInvQ _ hcm).2 s₁ rfl

theorem corrE_inv {L B q : ℕ} (π : Policy) (es : ES) (P : Party) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((corrE hk π P).run es), SMEngineInv L B q res.2.g := by
  intro res hmem; rcases corrE_support_g hk π es P res hmem with hg | hg
  · exact hg ▸ hInv.mono (Nat.le_succ q)
  · exact hg ▸ hInv.afterCorr P

theorem implE_inv [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {L B q Δ qep maxSkip : ℕ} (cfg : Config M) (π : Policy) (es : ES)
    (t : (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((implE hk Δ qep maxSkip cfg π (.inr t)).run es), SMEngineInv L B q res.2.g := by
  rcases t with (((arg | arg) | arg) | arg) | P
  · exact transmitE_inv hk π es arg hInv
  · exact challE_inv hk cfg π es arg hInv
  · exact deliverE_inv hk cfg es arg hInv
  · exact injectE_inv hk cfg es arg hInv
  · exact corrE_inv hk π es P hInv

end SupportInv

/-! ### Receiver-state reachability (`RSReach` and `SMVRInv`) -/

/-- Reachability bound on `FSAEAD.fromAEADPRG` receiver states after at most `k` `receive` calls. -/
@[expose] def RSReach {CK MK : Type} (maxSkip k : ℕ) (v : FSAEAD.RatchetReceiverState CK MK) : Prop :=
  v.lastIndex ≤ k * (maxSkip + 1) ∧ ∀ kv ∈ v.skippedKeys, kv.1 ≤ v.lastIndex

theorem RSReach.init {CK MK AD M C : Type} (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (k : CK) :
    RSReach maxSkip 0 ((FSAEAD.fromAEADPRG ae G maxSkip).initReceiver k) :=
  ⟨by simp [FSAEAD.fromAEADPRG], by simp [FSAEAD.fromAEADPRG]⟩

theorem RSReach.mono {CK MK : Type} {maxSkip k k' : ℕ} {v : FSAEAD.RatchetReceiverState CK MK}
    (hk : k ≤ k') (h : RSReach maxSkip k v) : RSReach maxSkip k' v :=
  ⟨h.1.trans (Nat.mul_le_mul_right _ hk), h.2⟩

theorem skipKeys_mem {CK MK : Type} (G : ℕ → PRGScheme CK (CK × MK)) :
    ∀ (n : ℕ) (w : CK) (p : ℕ) (acc : List (ℕ × MK)) {kv : ℕ × MK},
      kv ∈ (FSAEAD.skipKeys G n w p acc).2 → kv ∈ acc ∨ kv.1 ≤ p + n
  | 0, _, _, _, _, h => Or.inl h
  | n + 1, w, p, acc, kv, h => by
    rcases skipKeys_mem G n ((G p).gen w).1 (p + 1) ((p + 1, ((G p).gen w).2) :: acc) h with h' | h'
    · rcases List.mem_cons.mp h' with rfl | hacc
      · exact Or.inr (by omega)
      · exact Or.inl hacc
    · exact Or.inr (by omega)

theorem lookup_eq_some_mem {MK : Type} :
    ∀ (sk : List (ℕ × MK)) {i : ℕ} {k : MK}, sk.lookup i = some k → (i, k) ∈ sk
  | [], _, _, h => by cases h
  | (j, v) :: sk, i, k, h => by
    simp only [List.lookup] at h; split at h
    · rename_i heq; cases h; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_eq_some_mem sk h)

theorem RSReach.receive {CK MK AD M C : Type} (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip k : ℕ)
    {v v' : FSAEAD.RatchetReceiverState CK MK} {a : AD} {c : ℕ × C} {i : ℕ} {m : M}
    (hv : RSReach maxSkip k v)
    (hrec : (FSAEAD.fromAEADPRG ae G maxSkip).receive v a c = some (v', i, m)) :
    i ≤ (k + 1) * (maxSkip + 1) ∧ RSReach maxSkip (k + 1) v' := by
  rcases c with ⟨idx, e⟩; dsimp only [FSAEAD.fromAEADPRG] at hrec
  rcases hlk : v.skippedKeys.lookup idx with _ | key <;> rw [hlk] at hrec
  · split_ifs at hrec with hbad; have hnot := not_or.mp hbad
    rcases hdec : ae.dec ((G (idx - 1)).gen
        (FSAEAD.skipKeys G (idx - v.lastIndex - 1) v.chainKey v.lastIndex v.skippedKeys).1).2
        (idx, a) e with _ | m'
    · simp [hdec] at hrec
    · simp only [hdec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      rcases hrec with ⟨rfl, rfl, rfl⟩
      have h1 := hv.1; have hmul := Nat.add_mul k 1 (maxSkip + 1)
      refine ⟨by omega, by dsimp only; omega, fun kv hkv => ?_⟩
      rcases skipKeys_mem G (idx - v.lastIndex - 1) v.chainKey v.lastIndex v.skippedKeys hkv with hacc | hstep
      · have := hv.2 kv hacc; dsimp only; omega
      · dsimp only; omega
  · rcases hdec : ae.dec key (idx, a) e with _ | m'
    · simp [hdec] at hrec
    · simp only [hdec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      rcases hrec with ⟨rfl, rfl, rfl⟩
      have hidx_le := hv.2 (idx, key) (lookup_eq_some_mem v.skippedKeys hlk)
      have h1 := hv.1; have hle := Nat.mul_le_mul_right (maxSkip + 1) (Nat.le_add_right k 1)
      exact ⟨by omega, by dsimp only; omega, fun kv hkv => hv.2 kv (List.mem_of_mem_filter hkv)⟩

/-- Step-indexed receiver-state invariant for `Engine.Hooks`. -/
structure HooksVRInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
    (VROkStep : ℕ → rsV → Prop) (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) : Prop where
  mono : ∀ {k k' : ℕ} {v : rsV}, k ≤ k' → VROkStep k v → VROkStep k' v
  startRecv_step : ∀ ctx P t γ σ Tn (h : HS) res,
    res ∈ support ((hk.startRecv ctx P t γ σ Tn).run h) →
    ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → VROkStep 0 rs
  fsRecv_step : ∀ {k : ℕ} ctx P t (rs : rsV) hdr e rec (h : HS) res,
    VROkStep k rs → res ∈ support ((hk.fsRecv ctx P t rs hdr e rec).run h) →
    ∀ v' i' m', res.1 = some (some (v', i', m')) → VROkStep (k + 1) v'
  commit_vR : ∀ ctx P old new (h : HS) res,
    res ∈ support ((hk.commit ctx P old new).run h) → ∀ new', res.1 = some new' → new'.vR = new.vR

/-- Virtual-party receiver-table invariant with `q` remaining adversary queries out of `B`. -/
@[expose] def SMVRInv {γV σV ssV rsV : Type} (VROkStep : ℕ → rsV → Prop) (B q : ℕ)
    (s : Ctx γV T σV ssV rsV M E) : Prop :=
  ∀ (P : Party) (t : ℕ) (v : rsV), (s.st P).vR t = some v → VROkStep (B - q) v

theorem SMVRInv.mono {γV σV ssV rsV : Type} {VROkStep : ℕ → rsV → Prop}
    (hMono : ∀ {k k' : ℕ} {v : rsV}, k ≤ k' → VROkStep k v → VROkStep k' v)
    {B q q' : ℕ} {s : Ctx γV T σV ssV rsV M E} (hq : q' ≤ q) (h : SMVRInv VROkStep B q s) :
    SMVRInv VROkStep B q' s :=
  fun P t v hv => hMono (by omega) (h P t v hv)

theorem epMgmt_st_eq {St Msg C : Type} {Δ qep : ℕ} {s s₁ : GameState St Msg C}
    {P : Party} {bad : Bool} (h : s.epMgmt Δ qep P bad = some s₁) : s₁.st = s.st := by
  unfold GameState.epMgmt at h; split_ifs at h <;> cases h <;> simp [GameState.leak]

section VRInv
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
local notation "VPV" => VP γV T σV ssV rsV
local notation "CtxV" => Ctx γV T σV ssV rsV M E
local notation "ES" => EState VPV M (Header T × E) HS

theorem vSend_vR_eq [Inhabited E] (ctx : CtxV) (P : Party) (s : VPV) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (h : HS) :
    ∀ res ∈ support ((vSend hk ctx P s m pair r).run h),
      ∀ st' c, res.1 = some (st', c) → st'.vR = s.vR := by
  intro ⟨vsRes, h'⟩ hmem st' c hEq; subst hEq
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hs₁_vR : ∀ s₁, s₁? = some s₁ → s₁.vR = s.vR := by
    unfold vSendStep1 at hmem1; split_ifs at hmem1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem1; obtain ⟨⟨ssRes, h₁'⟩, _, hmem1⟩ := hmem1
      rcases ssRes with _ | ⟨γ', T', σ', ss⟩ <;> (supp_pure hmem1; rcases hmem1 with ⟨rfl, rfl⟩)
      · intro _ h; cases h
      · intro s₁ hs₁; cases hs₁; rfl
    · supp_pure hmem1; rcases hmem1 with ⟨rfl, rfl⟩; intro s₁ hs₁; cases hs₁; rfl
  rcases s₁? with _ | s₁
  · sp_dead hmem2
  · have hvR1 := hs₁_vR s₁ rfl
    rcases hvS : s₁.vS with _ | v
    · simp only [hvS] at hmem2; supp_pure hmem2; rcases hmem2 with ⟨hEq, _⟩; cases hEq; exact hvR1
    · simp only [hvS, StateT.run_bind, mem_support_bind_iff] at hmem2
      obtain ⟨⟨fsRes, h₂⟩, _, hmem2⟩ := hmem2
      rcases fsRes with _ | ⟨v', e⟩ <;> (supp_pure hmem2; rcases hmem2 with ⟨hEq, _⟩; cases hEq)
      exact hvR1

theorem vRecv_vrInv {VROkStep : ℕ → rsV → Prop} (hVRHk : HooksVRInv VROkStep hk) {k : ℕ}
    (ctx : CtxV) (P : Party) (s : VPV) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (h : HS)
    (hVR : ∀ t v, s.vR t = some v → VROkStep k v) :
    ∀ res ∈ support ((vRecv hk ctx P s c rec).run h),
      ∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
        ∀ t v, st'.vR t = some v → VROkStep (k + 1) v := by
  intro ⟨vrRes, h'⟩ hmem st' t' i' m' hEq t v hv; subst hEq; rw [vRecv_eq_bind] at hmem
  by_cases h1 : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · simp only [h1, ↓reduceIte] at hmem; sp_dead hmem
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
    have hs₁_vR : ∀ s₁, s₁? = some (some s₁) → ∀ t v, s₁.vR t = some v → VROkStep k v := by
      unfold vRecvStep1 at hmem1
      by_cases h2 : c.1.1 = s.tcur + 1
      · simp only [h2, ↓reduceIte] at hmem1
        rcases hTn : c.1.2 with _ | Tn
        · simp only [hTn] at hmem1; supp_pure hmem1; rcases hmem1 with ⟨rfl, rfl⟩; intro _ h; cases h
        · simp only [hTn, StateT.run_bind, mem_support_bind_iff] at hmem1
          obtain ⟨⟨srRes, h₁'⟩, hsr, hmem1⟩ := hmem1
          rcases srRes with _ | _ | ⟨γ', σ', rs⟩ <;> (supp_pure hmem1; rcases hmem1 with ⟨rfl, rfl⟩)
          · intro _ h; cases h
          · intro _ h; cases h
          · intro s₁ hs₁ t₀ v₀ hv₀; cases hs₁
            by_cases ht₀ : t₀ = s.tcur + 1
            · subst ht₀; simp only [Function.update_self, Option.some.injEq] at hv₀; subst hv₀
              exact hVRHk.mono (Nat.zero_le k)
                (hVRHk.startRecv_step ctx P (s.tcur + 1) s.γ s.root Tn h _ hsr γ' σ' rs rfl)
            · simp only [Function.update_of_ne ht₀] at hv₀; exact hVR t₀ v₀ hv₀
      · simp only [h2, ↓reduceIte] at hmem1; supp_pure hmem1; rcases hmem1 with ⟨rfl, rfl⟩
        intro s₁ hs₁; cases hs₁; exact hVR
    rcases s₁? with _ | _ | s₁
    · sp_dead hmem2
    · sp_dead hmem2
    · have hVR₁ := hs₁_vR s₁ rfl
      rcases hvRc : s₁.vR c.1.1 with _ | v₀
      · simp only [hvRc] at hmem2; sp_dead hmem2
      · simp only [hvRc, StateT.run_bind, mem_support_bind_iff] at hmem2
        obtain ⟨⟨fsRes, h₂⟩, hfs, hmem2⟩ := hmem2
        rcases fsRes with _ | _ | ⟨v', i', m'⟩ <;> (supp_pure hmem2; rcases hmem2 with ⟨hEq, _⟩; cases hEq)
        by_cases htc : t = c.1.1
        · subst htc; simp only [Function.update_self, Option.some.injEq] at hv; subst hv
          exact hVRHk.fsRecv_step ctx P c.1.1 v₀ c.1 c.2 rec h₁ _ (hVR₁ c.1.1 v₀ hvRc) hfs v' i' m' rfl
        · simp only [Function.update_of_ne htc] at hv; exact hVRHk.mono (Nat.le_succ k) (hVR₁ t v hv)

theorem commitE_vrInv {VROkStep : ℕ → rsV → Prop} (hVRHk : HooksVRInv VROkStep hk) {B q : ℕ}
    (es : ES) (s : CtxV) (P : Party) (old new : VPV) (pos : Pos)
    (hEs : SMVRInv VROkStep B q es.g) (hS : SMVRInv VROkStep B q s)
    (hNew : ∀ t v, new.vR t = some v → VROkStep (B - q) v) :
    ∀ res ∈ support ((commitE hk s P old new pos).run es),
      SMVRInv VROkStep B q res.2.g ∧ (∀ s₁, res.1 = some s₁ → SMVRInv VROkStep B q s₁) := by
  intro res hmem; obtain ⟨hg, hs₁⟩ := commitE_support_g hk es s P old new pos res hmem
  refine ⟨hg ▸ hEs, fun s₁ h Q t v hv => ?_⟩; obtain ⟨new', h', hcm, rfl⟩ := hs₁ s₁ h
  have hvR := hVRHk.commit_vR (s.accept P new pos) P old new es.h _ hcm new' rfl
  by_cases hQP : Q = P
  · subst hQP; simp only [Function.update_self, hvR] at hv; exact hNew t v hv
  · simp only [Function.update_of_ne hQP, GameState.accept] at hv; exact hS Q t v hv

theorem implE_vrInv [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {VROkStep : ℕ → rsV → Prop} (hVRHk : HooksVRInv VROkStep hk)
    {L B q Δ qep maxSkip : ℕ} (cfg : Config M) (π : Policy) (es : ES)
    (t : (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g) :
    ∀ res ∈ support ((implE hk Δ qep maxSkip cfg π (.inr t)).run es), SMVRInv VROkStep B q res.2.g := by
  have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
  have hBq : B - (q + 1) + 1 = B - q := by have := hInv.trans_le; omega
  have hRecVR : ∀ {s₁ : CtxV} {P st' rec isCh}, s₁.st = es.g.st → st'.vR = (s₁.st P).vR →
      SMVRInv VROkStep B q (s₁.record Δ P st' rec isCh) := by
    intro s₁ P st' rec isCh hst hvR Q t₀ v₀ hv₀; simp only [GameState.record] at hv₀
    by_cases hQP : Q = P
    · subst hQP; simp only [Function.update_self, hvR, hst] at hv₀; exact hVRQ Q t₀ v₀ hv₀
    · simp only [Function.update_of_ne hQP, hst] at hv₀; exact hVRQ Q t₀ v₀ hv₀
  rcases t with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · intro res hmem; rcases transmitE_support_g hk π es P m r res hmem with hg | ⟨s₁, st', c, _, hep, hvs, hg⟩
    · exact hg ▸ hVRQ
    · exact hg ▸ hRecVR (epMgmt_st_eq hep) (vSend_vR_eq hk s₁ P (s₁.st P) m none r es.h _ hvs st' c rfl)
  · intro res hmem; rcases challE_support_g hk cfg π es P m₀ m₁ r res hmem with hg | ⟨s₁, st', c, _, hep, hvs, hg⟩
    · exact hg ▸ hVRQ
    · exact hg ▸ hRecVR (epMgmt_st_eq hep) (vSend_vR_eq hk s₁ P (s₁.st P) _ _ r es.h _ hvs st' c rfl)
  · intro res hmem
    rcases deliverE_support_g hk cfg es P c res hmem
      with hg | hg | ⟨r, st', t', i', m', h', s₁, _, _, hvr, hcm, hg | hg⟩ <;>
      first | exact hg ▸ hVRQ |
        exact hg ▸ (commitE_vrInv hk hVRHk { es with h := h' } es.g P (es.g.st P) st' r.pos hVRQ hVRQ
          (hBq ▸ vRecv_vrInv hk hVRHk es.g P (es.g.st P) c (some r) es.h (hVR P) _ hvr st' t' i' m' rfl) _ hcm).2 s₁ rfl
  · intro res hmem
    rcases injectE_support_g hk cfg es P c res hmem with hg | hg | ⟨st', t', i', m', h', s₁, _, hvr, hcm, hg⟩ <;>
      first | exact hg ▸ hVRQ |
        exact hg ▸ (commitE_vrInv hk hVRHk { es with h := h' } es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ hVRQ hVRQ
          (hBq ▸ vRecv_vrInv hk hVRHk es.g P (es.g.st P) c none es.h (hVR P) _ hvr st' t' i' m' rfl) _ hcm).2 s₁ rfl
  · intro res hmem; rcases corrE_support_g hk π es P res hmem with hg | hg <;> exact hg ▸ hVRQ

end VRInv

end HandlerEval

end CryptoGames.SM.Engine

