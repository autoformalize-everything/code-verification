/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.ReductionsQueries -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.Notation
import ProofLib.Solvers
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import

/-!
# Costed FS-AEAD reductions for SM authenticity and privacy

Implements the single-session and multi-session `ReductionDsl.CostedReduction` FS-AEAD reductions
for SM authenticity and privacy (`redFSAuthProg`, `redFSPrivProg`, `redFSPrivCoinProg`,
`redFSPrivUniProg`, `redFSPrivUniCoinProg`, `redFSAuthMultiStage2Prog`), and proves simulation
evaluation agreement, `FSAEAD.fromAEADPRG` bridges, static query bounds, and static cost
characterizations.-/

set_option linter.unusedSectionVars false

public section

open ReductionDsl OracleSpec OracleComp

namespace CryptoGames.SM.Construction

open Engine Engine.RedPRNG CKA PRFPRNG
open scoped Computational.Proofs.ReductionDsl.Notation

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

attribute [local supp_simp]
  mem_support_bind_iff support_pure Set.mem_singleton_iff
  StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set
  StateT.run_modify StateT.run_modifyGet StateT.run_lift StateT.run_map
  run_liftH_bind simulateQ_pure simulateQ_bind bind_assoc pure_bind liftF

local notation "CKAS" => CKAScheme KC Γ CCoins T I
local notation "PRNGS" => PRFPRNG KR RSt I K
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E
local notation "VP1" => VP Γ T RSt (Option SS) (Option RS)
local notation "FS1" => FSState T RSt K I SS RS E
local notation "Ctx1" => Ctx Γ T RSt (Option SS) (Option RS) M E
local notation "ES1" => EState VP1 M (Header T × E) FS1
local notation "FSpec" => FSAEAD.spec SS RS (Header T) M E
local notation "SMSpec1" => SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E

/-! ## `FSState` and `VP` representations -/

@[expose, reducible] def fsCacheEntryTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.base .t) (.prod (.base .sig) (.prod (.base .k) .bool))

@[expose, reducible] def fsTableEntryTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.base .i) (.base .k)

@[expose, reducible] def fsTransEntryTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod .nat (ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)

@[expose, reducible] def fsExtTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .opt (.prod (.base .ss) (.base .rs))

/-- Encoding of `FSState` in `prngSig`: `(cache, table, sessions, fsTrans, fsCount, fsSCorr, ext)`. -/
@[expose, reducible] def fsHsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.tbl (.opt (fsCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (.prod (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E))
      (.prod (.list (.base .i))
        (.prod (.list (fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E))
          (.prod .nat
            (.prod .bool (fsExtTy KC Γ CCoins T I KR RSt K SS RS M E))))))

local notation "cacheEntryTy" => fsCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "tableEntryTy" => fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "transEntryTy" => fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "extTy" => fsExtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsTy" => fsHsTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def fsHsEnc (h : FSState T RSt K I SS RS E) : (hsTy).denote :=
  (h.cache, h.table, h.sessions, h.fsTrans, h.fsCount, h.fsSCorr, h.ext)

def fsHsDec (v : (hsTy).denote) :
    FSState T RSt K I SS RS E :=
  { cache := v.1
    table := v.2.1
    sessions := v.2.2.1
    fsTrans := v.2.2.2.1
    fsCount := v.2.2.2.2.1
    fsSCorr := v.2.2.2.2.2.1
    ext := v.2.2.2.2.2.2 }

@[simp] theorem fsHsDec_fsHsEnc (h : FSState T RSt K I SS RS E) :
    fsHsDec (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (fsHsEnc h) = h := by
  cases h; rfl

@[simp] theorem fsHsEnc_fsHsDec (v : (hsTy).denote) :
    fsHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (fsHsDec v) = v := by
  rcases v with ⟨c, tbl, ses, tr, cnt, sc, ex⟩; rfl

section FSStateExpr

@[expose] def fsHsCache
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' (.tbl (.opt cacheEntryTy)) := .fst h
@[expose] def fsHsTable
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' (.list tableEntryTy) := .fst (.snd h)
@[expose] def fsHsSessions
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' (.list (.base .i)) := .fst (.snd (.snd h))
@[expose] def fsHsTrans
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' (.list transEntryTy) := .fst (.snd (.snd (.snd h)))
@[expose] def fsHsCount
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' .nat := .fst (.snd (.snd (.snd (.snd h))))
@[expose] def fsHsSCorr
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' .bool := .fst (.snd (.snd (.snd (.snd (.snd h)))))
@[expose] def fsHsExt
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) :
    Expr O' Γ' extTy := .snd (.snd (.snd (.snd (.snd (.snd h)))))

@[expose] def fsHsMk
    {O' : Ops S} {Γ'}
    (cache : Expr O' Γ' (.tbl (.opt cacheEntryTy)))
    (table : Expr O' Γ' (.list tableEntryTy))
    (sessions : Expr O' Γ' (.list (.base .i)))
    (trans : Expr O' Γ' (.list transEntryTy))
    (count : Expr O' Γ' .nat)
    (scorr : Expr O' Γ' .bool)
    (ext : Expr O' Γ' extTy) : Expr O' Γ' hsTy :=
  .pair cache (.pair table (.pair sessions (.pair trans (.pair count (.pair scorr ext)))))

@[expose] def fsHsSetCache
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy)
    (c : Expr O' Γ' (.tbl (.opt cacheEntryTy))) : Expr O' Γ' hsTy :=
  fsHsMk c (fsHsTable h) (fsHsSessions h) (fsHsTrans h) (fsHsCount h) (fsHsSCorr h) (fsHsExt h)

@[expose] def fsHsSetTable
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy)
    (tbl : Expr O' Γ' (.list tableEntryTy)) : Expr O' Γ' hsTy :=
  fsHsMk (fsHsCache h) tbl (fsHsSessions h) (fsHsTrans h) (fsHsCount h) (fsHsSCorr h) (fsHsExt h)

@[expose] def fsHsSetSessions
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy)
    (ses : Expr O' Γ' (.list (.base .i))) : Expr O' Γ' hsTy :=
  fsHsMk (fsHsCache h) (fsHsTable h) ses (fsHsTrans h) (fsHsCount h) (fsHsSCorr h) (fsHsExt h)

@[expose] def fsHsSetTrans
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy)
    (tr : Expr O' Γ' (.list transEntryTy)) : Expr O' Γ' hsTy :=
  fsHsMk (fsHsCache h) (fsHsTable h) (fsHsSessions h) tr (fsHsCount h) (fsHsSCorr h) (fsHsExt h)

@[expose] def fsHsSetCountTrans
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy) (cnt : Expr O' Γ' .nat)
    (tr : Expr O' Γ' (.list transEntryTy)) : Expr O' Γ' hsTy :=
  fsHsMk (fsHsCache h) (fsHsTable h) (fsHsSessions h) tr cnt (fsHsSCorr h) (fsHsExt h)

@[expose] def fsHsSetSCorr
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy)
    (sc : Expr O' Γ' .bool) : Expr O' Γ' hsTy :=
  fsHsMk (fsHsCache h) (fsHsTable h) (fsHsSessions h) (fsHsTrans h) (fsHsCount h) sc (fsHsExt h)

@[expose] def fsHsSetExt
    {O' : Ops S} {Γ'} (h : Expr O' Γ' hsTy)
    (ex : Expr O' Γ' extTy) : Expr O' Γ' hsTy :=
  fsHsMk (fsHsCache h) (fsHsTable h) (fsHsSessions h) (fsHsTrans h) (fsHsCount h) (fsHsSCorr h) ex

@[expose] def fsHsEmptyE
    {O' : Ops S} {Γ'} : Expr O' Γ' hsTy :=
  fsHsMk (.tconst .none) .nil .nil .nil (.nat 0) (.bool false) .none

@[simp] theorem fsHsEmptyE_eval {O' : Ops S} {Γ'} (ρ : Env Γ') :
    (fsHsEmptyE (O' := O')).eval ρ =
      fsHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M)
        ({} : FSState T RSt K I SS RS E) := rfl

end FSStateExpr

@[expose, reducible] def fsVpTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs))

local notation "vpTyFS" => fsVpTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose, reducible] def fsVpEnc (vp : VP Γ T RSt (Option SS) (Option RS)) : (vpTyFS).denote :=
  vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (RSt := RSt)
    (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := .base .γ) (svT := .base .sig) (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs)) vp

@[expose, reducible] def fsEsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  esTy (fsVpTy KC Γ CCoins T I KR RSt K SS RS M E) (fsHsTy KC Γ CCoins T I KR RSt K SS RS M E)

local notation "esTyFS" => fsEsTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def FSHBounded (L : ℕ) (h : FSState T RSt K I SS RS E) : Prop :=
  h.table.length ≤ L ∧ h.sessions.length ≤ L ∧ h.fsTrans.length ≤ L

@[expose] def FSHBoundedPost (L : ℕ) (h : FSState T RSt K I SS RS E) : Prop :=
  h.fsTrans.length ≤ L

/-! ## Costed helpers and `hooksFSC` -/

section HooksFSC

variable
  {ckaInitA : KC → Γ}
  {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt}
  {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS}
  {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool}
  {eqI : I → I → Bool}
  {eqM : M → M → Bool}
  {eqE : E → E → Bool}
  {lam : I}
  {defaultE : E}
  {sampKR : ProbComp KR}
  {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I}
  {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def tableLookupE (L : ℕ) {Γ'}
    (tblE : Expr OO Γ' (.list tableEntryTy))
    (ikE : Expr OO Γ' (.base .i)) :
    Expr OO Γ' (.opt (.base .k)) :=
  rdslExpr =>
    letE (tblE, ikE) fun (tbl0, ik0) =>
      foldrB L tbl0 none fun (ikEntry, kEntry) acc =>
        if Expr.op (O := OO) CKAOp.eqI (ik0, ikEntry) then some kEntry else acc

@[expose] def lookupFC (L : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (ikE : Expr OO Γ' (.base .i)) :
    Comp OO II Γ' (.prod (.base .k) hsTy) :=
  rdsl do
    (h0, ik0) ← return (hE, ikE)
    match tableLookupE L (fsHsTable h0) ik0 with
    | none =>
      kNew ← sample (O := OO) (I := II) CKASamp.k ()
      return (kNew, fsHsSetTable h0 ((ik0, kNew) :: fsHsTable h0))
    | some kFound =>
      return (kFound, h0)

@[expose] def sessionsMemE (L : ℕ) {Γ'}
    (sesE : Expr OO Γ' (.list (.base .i)))
    (ikE : Expr OO Γ' (.base .i)) :
    Expr OO Γ' .bool :=
  rdslExpr =>
    letE (sesE, ikE) fun (ses0, ik0) =>
      foldrB L ses0 false fun x acc =>
        orE (Expr.op (O := OO) CKAOp.eqI (x, ik0)) acc

@[expose] def sessionsIdxOfE (L : ℕ) {Γ'}
    (sesE : Expr OO Γ' (.list (.base .i)))
    (ikE : Expr OO Γ' (.base .i)) :
    Expr OO Γ' .nat :=
  rdslExpr =>
    letE (sesE, ikE) fun (ses0, ik0) =>
      foldrB L ses0 0 fun x acc =>
        if Expr.op (O := OO) CKAOp.eqI (x, ik0) then 0 else acc + 1

@[expose] def sessionsLenE (L : ℕ) {Γ'}
    (sesE : Expr OO Γ' (.list (.base .i))) :
    Expr OO Γ' .nat :=
  rdslExpr =>
    foldrB L sesE 0 fun _ acc => acc + 1

@[expose] def sessionsAppendOneE (L : ℕ) {Γ'}
    (sesE : Expr OO Γ' (.list (.base .i)))
    (ikE : Expr OO Γ' (.base .i)) :
    Expr OO Γ' (.list (.base .i)) :=
  rdslExpr =>
    foldrB L sesE [ikE] fun x acc => x :: acc

@[expose] def isExtE (L j : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (ikE : Expr OO Γ' (.base .i)) :
    Expr OO Γ' (.prod .bool hsTy) :=
  rdslExpr =>
    letE (hE, ikE) fun (h0, ik0) =>
      let ses0 := fsHsSessions h0
      if sessionsMemE L ses0 ik0 then
        (sessionsIdxOfE L ses0 ik0 == nat j, h0)
      else
        (sessionsLenE L ses0 == nat j, fsHsSetSessions h0 (sessionsAppendOneE L ses0 ik0))

@[expose] def extOfE (L j : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (sidE : Expr OO Γ' (.opt (.base .i))) :
    Expr OO Γ' (.prod .bool hsTy) :=
  rdslExpr =>
    letE (hE, sidE) fun (h0, sid0) =>
      match sid0 with
      | none => (false, h0)
      | some ik => isExtE L j h0 ik

@[expose] def rootFSC (L : ℕ) (mo : Mode) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i))
    (σE : Expr OO Γ' (.base .sig)) :
    Comp OO II Γ'
      (.prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) hsTy) :=
  rdsl do
    (h0, t0, ik0, σ0) ← return (hE, tE, ikE, σE)
    let pIk := Expr.op (O := OO) CKAOp.prngUp (σ0, ik0)
    if nat mo.tStar < t0 then
      return ((pIk.1, pIk.2, none), h0)
    else if t0 == nat mo.tStar then
      if bool mo.tL.isSome && (t0 == nat mo.tH) then
        ir ← sample (O := OO) (I := II) CKASamp.i ()
        kSample ← sample (O := OO) (I := II) CKASamp.k ()
        let pIr := Expr.op (O := OO) CKAOp.prngUp (σ0, ir)
        return ((pIr.1, kSample, some ir), h0)
      else
        (kLookup, h1) ← lookupFC L h0 ik0
        return ((pIk.1, kLookup, some ik0), h1)
    else if bool mo.tL.isSome && (t0 == nat mo.tH) then
      ir ← sample (O := OO) (I := II) CKASamp.i ()
      let pIr := Expr.op (O := OO) CKAOp.prngUp (σ0, ir)
      return ((pIr.1, pIr.2, none), h0)
    else
      return ((pIk.1, pIk.2, none), h0)

@[expose] def fsStartSendC (L : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (_ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (_pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ))
    (σE : Expr OO Γ' (.base .sig))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) :
    Comp OO II Γ'
      (.prod (.opt (.prod (.base .γ)
        (.prod (.base .t) (.prod (.base .sig) (.opt (.base .ss))))))
        hsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, r0) ← return (hE, tE, γE, σE, rE)
    coins ←
      match r0 with
      | none => sample (O := OO) (I := II) CKASamp.ccoins ()
      | some c => return c
    let cOut := Expr.op (O := OO) CKAOp.ckaSend (γ0, coins)
    ((σ', kVal, sid), h1) ← rootFSC L mo h0 t0 cOut.2.2 σ0
    let extPair := extOfE L j h1 sid
    let ext := extPair.1
    let h2 := extPair.2
    let tMsg := cOut.2.1
    let cache' := tset (fsHsCache h2) t0 (some (tMsg, σ', kVal, ext))
    let h3 := fsHsSetCache h2 cache'
    let ssv := if ext then none else some (Expr.op (O := OO) CKAOp.fsInitSender kVal)
    return (some (cOut.1, tMsg, σ', ssv), h3)

@[expose] def fsStartRecvC (L : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (_ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (_pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ))
    (σE : Expr OO Γ' (.base .sig))
    (tnE : Expr OO Γ' (.base .t)) :
    Comp OO II Γ'
      (.prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.opt (.base .rs))))))
        hsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, tn0) ← return (hE, tE, γE, σE, tnE)
    let honest :=
      match tget (fsHsCache h0) t0 with
      | none => none
      | some (tCached, entry) =>
        if Expr.op (O := OO) CKAOp.eqT (tCached, tn0) then some entry else none
    match honest with
    | none =>
      if bool mo.auth && (t0 == nat mo.tStar) then
        if bool (mo.tL.isSome && decide (mo.tStar = mo.tH)) then
          return (none, h0)
        else
          let kk := Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)
          (k', h1) ← lookupFC L h0 kk.2
          let extPair := isExtE L j h1 kk.2
          let ext := extPair.1
          let h2 := extPair.2
          let σ' := (Expr.op (O := OO) CKAOp.prngUp (σ0, kk.2)).1
          let rsv := if ext then none else some (Expr.op (O := OO) CKAOp.fsInitReceiver k')
          return (some (some (kk.1, σ', rsv)), h2)
      else
        return (some none, h0)
    | some (σc, kVal, ext) =>
      let γ' := (Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)).1
      let rsv := if ext then none else some (Expr.op (O := OO) CKAOp.fsInitReceiver kVal)
      return (some (some (γ', σc, rsv)), h0)

@[expose] def fsFsSendC (Δcka : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool)
    (_tE : Expr OO Γ' .nat)
    (ssvE : Expr OO Γ' (.opt (.base .ss)))
    (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    Comp OO II Γ' (.prod (.opt (.prod (.opt (.base .ss)) (.base .ct))) hsTy) :=
  rdsl do
    (h0, ctx0, p0, ssv0, hdr0, m0, pair0) ← return (hE, ctxE, pE, ssvE, hdrE, mE, pairE)
    match ssv0 with
    | none =>
      match fsHsExt h0 with
      | none =>
        (ok, h1) ←
          if !(cSafeChE (raw (2 + Δcka)) ctx0 p0) && !(fsHsSCorr h0) then
            csOpt ← query (O := OO) (I := II) FSHdrTag.cs ()
            match csOpt with
            | none => return (false, h0)
            | some _ => return (true, fsHsSetSCorr h0 true)
          else
            return (true, h0)
        if !ok then
          return (none, h1)
        else
          ctOpt ←
            match pair0 with
            | none => query (O := OO) (I := II) FSHdrTag.tr (hdr0, m0)
            | some mPair => query (O := OO) (I := II) FSHdrTag.ch (hdr0, mPair)
          match ctOpt with
          | none => return (none, h1)
          | some ct =>
            let cnt' := fsHsCount h1 + 1
            let tr' := (cnt', hdr0, ct) :: fsHsTrans h1
            return (some (none, ct), fsHsSetCountTrans h1 cnt' tr')
      | some (ss, rs) =>
        let o := Expr.op (O := OO) CKAOp.fsSend (ss, hdr0, m0)
        let h1 := fsHsSetExt h0 (some (o.1, rs))
        return (some (none, o.2), h1)
    | some ss =>
      let o := Expr.op (O := OO) CKAOp.fsSend (ss, hdr0, m0)
      return (some (some o.1, o.2), h0)

@[expose] def fsTransFindE (L : ℕ) {Γ'}
    (trE : Expr OO Γ' (.list transEntryTy))
    (hcE : Expr OO Γ' hdrCtTy) :
    Expr OO Γ' (.opt transEntryTy) :=
  rdslExpr =>
    letE (trE, hcE) fun (tr0, hc0) =>
      findB L tr0 fun x => hdrCtEqE x.2 hc0

@[expose] def fsTransFilterE (L : ℕ) {Γ'}
    (trE : Expr OO Γ' (.list transEntryTy))
    (dropE : Expr OO Γ' .nat) :
    Expr OO Γ' (.list transEntryTy) :=
  rdslExpr =>
    letE (trE, dropE) fun (tr0, drop0) =>
      foldrB L tr0 [] fun x acc =>
        if !(x.1 == drop0) then x :: acc else acc

@[expose] def fsFsRecvC (L B : ℕ) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (_ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (_pE : Expr OO Γ' .bool)
    (_tE : Expr OO Γ' .nat)
    (rsvE : Expr OO Γ' (.opt (.base .rs)))
    (hdrE : Expr OO Γ' hdrTy)
    (eE : Expr OO Γ' (.base .ct))
    (recE : Expr OO Γ' (.opt cRecTy)) :
    Comp OO II Γ'
      (.prod (.opt (.opt (.prod (.opt (.base .rs)) (.prod .nat (.base .msg))))) hsTy) :=
  rdsl do
    (h0, rsv0, hdr0, e0, rec0) ← return (hE, rsvE, hdrE, eE, recE)
    match rsv0 with
    | none =>
      match fsHsExt h0 with
      | none =>
        let matched := fsTransFindE L (fsHsTrans h0) (hdr0, e0)
        resOpt ←
          match matched with
          | none => query (O := OO) (I := II) FSHdrTag.ij (hdr0, e0)
          | some _ => query (O := OO) (I := II) FSHdrTag.dl (hdr0, e0)
        match resOpt with
        | none => return (none, h0)
        | some resSum =>
          match resSum with
          | .inl _ => return (some none, h0)
          | .inr (msgIdx, mo') =>
            let drop :=
              match matched with
              | none => msgIdx
              | some entry => entry.1
            let h4 := fsHsSetTrans h0 (fsTransFilterE L (fsHsTrans h0) drop)
            let outE :=
              match mo' with
              | none =>
                match rec0 with
                | none => none
                | some r => some (some (none, msgIdx, cRecMsg r))
              | some msg => some (some (none, msgIdx, msg))
            return (outE, h4)
      | some (ss, rs) =>
        match Expr.op (O := OO) (CKAOp.fsReceive B) (rs, hdr0, e0) with
        | none => return (some none, h0)
        | some (rs', idxMsg) =>
          return (some (some (none, idxMsg)), fsHsSetExt h0 (some (ss, rs')))
    | some rs =>
      match Expr.op (O := OO) (CKAOp.fsReceive B) (rs, hdr0, e0) with
      | none => return (some none, h0)
      | some (rs', idxMsg) =>
        return (some (some (some rs', idxMsg)), h0)

@[expose] def fsCommitC {Γ'}
    (hE : Expr OO Γ' hsTy)
    (_ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (_pE : Expr OO Γ' .bool)
    (_oldE newE : Expr OO Γ' vpTyFS) :
    Comp OO II Γ' (.prod (.opt vpTyFS) hsTy) :=
  rdsl do
    return (some newE, hE)

/-- Builds `[L - 1, ..., 0]` via `Comp.iter` so AST size scales with `bits L`. -/
@[expose] def rangeListC {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} (L : ℕ) {Γ' : List (Ty S')} : Comp O' I' Γ' (.list .nat) :=
  .bind
    (.iter L (.pair (.nat 0) .nil)
      (.ret (.pair (.add (.fst .v0) (.nat 1)) (.cons (.fst .v0) (.snd .v0)))))
    (.ret (.snd .v0))

@[expose] def unliftEntryE {Γ'}
    (entryE : Expr OO Γ' (.opt (.opt (.base .rs))))
    (rsExtE : Expr OO Γ' (.opt (.base .rs))) :
    Expr OO Γ' (.opt (.base .rs)) :=
  rdslExpr =>
    letE (entryE, rsExtE) fun (entry0, rsExt0) =>
      match entry0 with
      | none => none
      | some innerOpt =>
        match innerOpt with
        | none => rsExt0
        | some rs => some rs

@[expose] def unliftVRE (L : ℕ) {Γ'}
    (vRE : Expr OO Γ' (.tbl (.opt (.opt (.base .rs)))))
    (rsExtE : Expr OO Γ' (.opt (.base .rs)))
    (rngE : Expr OO Γ' (.list .nat)) :
    Expr OO Γ' (.tbl (.opt (.base .rs))) :=
  rdslExpr =>
    letE ((vRE, rsExtE), rngE) fun ((vR0, rsExt0), rng0) =>
      foldrB L rng0 (tconst none) fun idx acc =>
        tset acc idx (unliftEntryE (tget vR0 idx) rsExt0)

@[expose] def fsRevealC (L : ℕ) (mo : Mode) {Γ'}
    (hE : Expr OO Γ' hsTy)
    (_ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (_pE : Expr OO Γ' .bool)
    (vpE : Expr OO Γ' vpTyFS) :
    Comp OO II Γ' (.prod (.opt psTy) hsTy) :=
  rdsl do
    (h0, vp0) ← return (hE, vpE)
    (ssOptOpt, h1) ←
      match vpVS vp0 with
      | none => return (some none, h0)
      | some ssv =>
        match ssv with
        | none =>
          match fsHsExt h0 with
          | none =>
            csOpt ← query (O := OO) (I := II) FSHdrTag.cs ()
            match csOpt with
            | none => return (none, h0)
            | some ss => return (some (some ss), fsHsSetSCorr h0 true)
          | some (ss, _) =>
            return (some (some ss), h0)
        | some ss =>
          return (some (some ss), h0)
    match ssOptOpt with
    | none => return (none, h1)
    | some ssReal =>
      (rsExtOpt, h2) ←
        match tget (vpVR vp0) (nat mo.tStar) with
        | none => return (some none, h1)
        | some rsv =>
          match rsv with
          | none =>
            match fsHsExt h1 with
            | none =>
              if bool mo.auth then
                return (none, h1)
              else
                crOpt ← query (O := OO) (I := II) FSHdrTag.cr ()
                match crOpt with
                | none => return (none, h1)
                | some extPair@(_, rs) =>
                  return (some (some rs), fsHsSetExt h1 (some extPair))
            | some (_, rs) =>
              return (some (some rs), h1)
          | some _ =>
            return (some none, h1)
      match rsExtOpt with
      | none => return (none, h2)
      | some rsExt =>
        rng ← rangeListC (O' := OO) (I' := II) L
        let vR' := unliftVRE L (vpVR vp0) rsExt rng
        return (some (realPartyE vp0 (vpΓ vp0) (vpRoot vp0) ssReal vR'), h2)

/-- Costed `HooksC` bundle for single-session `redFS`. -/
@[expose] def hooksFSC (L B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    HooksC OO II (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)) hsTy where
  startSend := fsStartSendC L mo j
  startRecv := fsStartRecvC L mo j
  fsSend := fsFsSendC Δcka
  fsRecv := fsFsRecvC L B
  commit := fsCommitC
  reveal := fsRevealC L mo

end HooksFSC

/-! ## Hook evaluation agreement -/

section HooksFSEval

variable
  {ckaInitA : KC → Γ}
  {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt}
  {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS}
  {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool}
  {eqI : I → I → Bool}
  {eqM : M → M → Bool}
  {eqE : E → E → Bool}
  {lam : I}
  {defaultE : E}
  {sampKR : ProbComp KR}
  {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I}
  {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsEnc" => fsHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M)
local notation "hsDec" => fsHsDec (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M)
local notation "vpEnc" =>
  fsVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E)
local notation "Ex" => Expr OO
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

private theorem sample_fs_eval {Γ'} (s : CKASamp) [SampleableType ((II).smp.sTy s).denote]
    (hEq : (II).smp.samp s () = ($ᵗ ((II).smp.sTy s).denote)) (ρ : Env Γ') :
    (@Comp.sample _ _ _ OO II Γ' s .unit).eval ρ =
      (sampleT ((II).smp.sTy s).denote : TComp FSpec _) := by
  cases s <;>
    (simp only [Comp.eval, fsaeadHeaderAdIface, prngSamplers, ckaSamplers, sampleT] at hEq ⊢
     rw [hEq]; exact liftP_eq_liftM II (fun _ => rfl) _)

theorem foldr_lookup_eq [DecidableEq I] (ik : I) (tbl : List (I × K)) :
    tbl.foldr (fun x (acc : Option K) => if (ik == x.1) = true then some x.2 else acc) none =
      tbl.lookup ik := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.foldr_cons, List.lookup_cons, ih]
    cases ik == k <;> rfl

theorem tableLookupE_eval [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) {Γ'} (tblE : Ex Γ' (.list tableEntryTy)) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (hL : (tblE.eval ρ).length ≤ L) :
    (tableLookupE L tblE ikE).eval ρ = (tblE.eval ρ).lookup (ikE.eval ρ) := by
  simp only [tableLookupE, prngOps, ckaOps, heqI, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, List.take_of_length_le hL]
  exact foldr_lookup_eq _ _

private theorem lookupFC_eval [DecidableEq I] [SampleableType K]
    (heqI : eqI = (· == ·)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) {Γ'} (hE : Ex Γ' hsTy) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (h : FS1) (hh : hE.eval ρ = hsEnc h) (hL : h.table.length ≤ L) :
    (withSmps lookupFC L hE ikE).eval ρ =
      Prod.map id hsEnc <$>
        (lookupF (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E)
          (ikE.eval ρ)).run h ∧
    ∀ res ∈ support ((lookupF (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS)
        (M := M) (E := E) (ikE.eval ρ)).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧
      res.2.fsTrans = h.fsTrans := by
  unfold lookupFC lookupF
  rw [eval_bind_ret]
  set Ik : I := ikE.eval ρ
  rw [show (Expr.pair hE ikE).eval ρ = (hsEnc h, Ik) by simp [Expr.eval, hh, Ik]]
  set ρ₁ := Env.cons (t := .prod hsTy (.base CKASort.i)) (hsEnc h, Ik) ρ
  have hTbl : (tableLookupE L (fsHsTable (.fst (O := OO) .v0)) (.snd .v0)).eval ρ₁ =
      h.table.lookup Ik :=
    tableLookupE_eval heqI L (fsHsTable (.fst .v0)) (.snd .v0) ρ₁
      (by simpa [ρ₁, fsHsTable, fsHsEnc, Expr.eval, Expr.v0] using hL)
  rw [eval_caseOpt, hTbl]
  rcases hlk : h.table.lookup Ik with _ | k
  · refine ⟨?_, fun res hmem => by supp_norm [hlk]; bound_solve⟩
    simp only [hlk, eval_bind, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, pure_bind, bind_assoc, map_bind]
    rw [sample_fs_eval CKASamp.k hSampK]
    exact bind_congr fun k' => by
      simp [ρ₁, Comp.eval, fsHsSetTable, fsHsMk, fsHsCache, fsHsTable, fsHsSessions,
        fsHsTrans, fsHsCount, fsHsSCorr, fsHsExt, fsHsEnc, Prod.map, Expr.eval, Expr.v0, Expr.v1]
  · exact ⟨by simp [ρ₁, hlk, Comp.eval, StateT.run_bind, StateT.run_get, StateT.run_pure,
        pure_bind, Prod.map, Expr.eval, Expr.v0, Expr.v1],
      fun res hmem => by supp_norm [hlk]; bound_solve⟩

private theorem foldr_mem_eq [DecidableEq I] (ik : I) (ses : List I) :
    ses.foldr (fun x (acc : Bool) => if (x == ik) = true then true else acc) false =
      decide (ik ∈ ses) := by
  induction ses with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldr_cons, ih, List.mem_cons]
    by_cases h : hd = ik
    · subst h; simp
    · simp [h, Ne.symm h]

theorem sessionsMemE_eval [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) {Γ'} (sesE : Ex Γ' (.list (.base .i))) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (hL : (sesE.eval ρ).length ≤ L) :
    (sessionsMemE L sesE ikE).eval ρ = decide (ikE.eval ρ ∈ sesE.eval ρ) := by
  simp only [sessionsMemE, orE, prngOps, ckaOps, heqI, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, List.take_of_length_le hL]
  exact foldr_mem_eq _ _

private theorem foldr_idxOf_eq [DecidableEq I] (ik : I) (ses : List I) :
    ses.foldr (fun x (acc : ℕ) => if (x == ik) = true then 0 else acc + 1) 0 = ses.idxOf ik := by
  induction ses with
  | nil => rfl
  | cons hd tl ih => simp only [List.foldr_cons, ih, List.idxOf_cons]

theorem sessionsIdxOfE_eval [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) {Γ'} (sesE : Ex Γ' (.list (.base .i))) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (hL : (sesE.eval ρ).length ≤ L) :
    (sessionsIdxOfE L sesE ikE).eval ρ = (sesE.eval ρ).idxOf (ikE.eval ρ) := by
  simp only [sessionsIdxOfE, prngOps, ckaOps, heqI, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
    Env.get_cons_zero, Env.get_cons_succ, List.take_of_length_le hL]
  exact foldr_idxOf_eq _ _

theorem foldr_len_eq {α : Type} (l : List α) :
    l.foldr (fun _ (acc : ℕ) => acc + 1) 0 = l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

theorem sessionsLenE_eval (L : ℕ) {Γ'} (sesE : Ex Γ' (.list (.base .i)))
    (ρ : Env Γ') (hL : (sesE.eval ρ).length ≤ L) :
    (sessionsLenE L sesE).eval ρ = (sesE.eval ρ).length := by
  simp only [sessionsLenE, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ,
    List.take_of_length_le hL]
  exact foldr_len_eq _

private theorem foldr_append_one_eq {α : Type} (a : α) (l : List α) :
    l.foldr (fun x acc => x :: acc) [a] = l ++ [a] := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

theorem sessionsAppendOneE_eval (L : ℕ) {Γ'} (sesE : Ex Γ' (.list (.base .i)))
    (ikE : Ex Γ' (.base .i)) (ρ : Env Γ') (hL : (sesE.eval ρ).length ≤ L) :
    (sessionsAppendOneE L sesE ikE).eval ρ = sesE.eval ρ ++ [ikE.eval ρ] := by
  simp only [sessionsAppendOneE, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
    Env.get_cons_succ, List.take_of_length_le hL]
  exact foldr_append_one_eq _ _

@[simp] theorem fst_eval {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' (.prod a b)) (ρ : Env Γ') : (Expr.fst e).eval ρ = (e.eval ρ).1 := rfl

@[simp] theorem snd_eval {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' (.prod a b)) (ρ : Env Γ') : (Expr.snd e).eval ρ = (e.eval ρ).2 := rfl

@[simp] theorem eqN_eval {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')}
    (a b : Expr O' Γ' .nat) (ρ : Env Γ') :
    (Expr.eqN a b).eval ρ = decide (a.eval ρ = b.eval ρ) := rfl

private theorem isExtE_eval_pair [DecidableEq I] (heqI : eqI = (· == ·))
    (L j : ℕ) {Γ'} (hE : Ex Γ' hsTy) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (h : FS1) (hh : hE.eval ρ = hsEnc h) (hL : h.sessions.length ≤ L) :
    ((isExt (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
        j (ikE.eval ρ)).run h) =
      pure (let p := (isExtE L j hE ikE).eval ρ; (p.1, hsDec p.2)) ∧
    let p := (isExtE L j hE ikE).eval ρ
    p.2 = hsEnc (hsDec p.2) ∧ (hsDec p.2).table = h.table ∧
    (hsDec p.2).sessions.length ≤ h.sessions.length + 1 ∧ (hsDec p.2).fsTrans = h.fsTrans := by
  unfold isExt isExtE
  rw [letE_eval]
  set Ik : I := ikE.eval ρ
  rw [show (Expr.pair hE ikE).eval ρ = (hsEnc h, Ik) by simp [Expr.eval, hh, Ik]]
  set ρ₁ := Env.cons (t := .prod hsTy (.base CKASort.i)) (hsEnc h, Ik) ρ
  have hS : (fsHsSessions (.fst (O := OO) .v0)).eval ρ₁ = h.sessions := rfl
  have hIk : (Expr.snd (O := OO) .v0).eval ρ₁ = Ik := rfl
  have hMem := sessionsMemE_eval heqI L (fsHsSessions (.fst .v0)) (.snd .v0) ρ₁ (hS ▸ hL)
  have hIdx := sessionsIdxOfE_eval heqI L (fsHsSessions (.fst .v0)) (.snd .v0) ρ₁ (hS ▸ hL)
  have hLen := sessionsLenE_eval L (fsHsSessions (.fst .v0)) ρ₁ (hS ▸ hL)
  have hApp := sessionsAppendOneE_eval L (fsHsSessions (.fst .v0)) (.snd .v0) ρ₁ (hS ▸ hL)
  rw [hS, hIk] at hMem hIdx hApp; rw [hS] at hLen
  rw [ite_eval, hMem]
  by_cases hm : Ik ∈ h.sessions
  · simp only [hm, decide_true, ↓reduceIte, pair_eval, eqN_eval, hIdx]
    simp [ρ₁, hm, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, BEq.beq,
      Expr.eval, Expr.v0]
    exact decide_eq_decide.mpr Iff.rfl
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, pair_eval, eqN_eval,
      fsHsSetSessions, fsHsMk, hLen, hApp]
    simp [ρ₁, hm, fsHsCache, fsHsTable, fsHsTrans, fsHsCount, fsHsSCorr, fsHsExt, fsHsEnc,
      fsHsDec, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, BEq.beq,
      Expr.eval, Expr.v0]
    exact decide_eq_decide.mpr Iff.rfl

private theorem extOfE_eval_pair [DecidableEq I] (heqI : eqI = (· == ·))
    (L j : ℕ) {Γ'} (hE : Ex Γ' hsTy) (sidE : Ex Γ' (.opt (.base .i)))
    (ρ : Env Γ') (h : FS1) (hh : hE.eval ρ = hsEnc h) (hL : h.sessions.length ≤ L) :
    ((extOf (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
        j (sidE.eval ρ)).run h) =
      pure (let p := (extOfE L j hE sidE).eval ρ; (p.1, hsDec p.2)) ∧
    let p := (extOfE L j hE sidE).eval ρ
    p.2 = hsEnc (hsDec p.2) ∧ (hsDec p.2).table = h.table ∧
    (hsDec p.2).sessions.length ≤ h.sessions.length + 1 ∧ (hsDec p.2).fsTrans = h.fsTrans := by
  unfold extOf extOfE
  rw [letE_eval]
  rcases hsid : sidE.eval ρ with _ | Ik
  · simp [hsid, hh, StateT.run_pure, Expr.eval, Expr.v0]
  · simp only [hsid, Expr.eval, hh]
    exact isExtE_eval_pair heqI L j (.fst (O := OO) .v1) .v0
      (.cons (t := .base CKASort.i) Ik (.cons (t := .prod hsTy (.opt (.base CKASort.i))) (hsEnc h, some Ik) ρ)) h rfl hL

private theorem rootFSC_eval [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRNGS) (hPrngUp : prngUp = prng.up) (heqI : eqI = (· == ·))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) (mo : Mode) {Γ'} (hE : Ex Γ' hsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig))
    (ρ : Env Γ') (h : FS1) (hh : hE.eval ρ = hsEnc h) (hL : h.table.length ≤ L) :
    (withSmps rootFSC L mo hE tE ikE σE).eval ρ =
      Prod.map id hsEnc <$>
        (rootFS (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
          prng mo (tE.eval ρ) (ikE.eval ρ) (σE.eval ρ)).run h ∧
    ∀ res ∈ support ((rootFS (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng mo (tE.eval ρ) (ikE.eval ρ) (σE.eval ρ)).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧
      res.2.fsTrans = h.fsTrans := by
  unfold rootFSC rootFS
  rw [eval_bind_ret]
  set t : ℕ := tE.eval ρ; set Ik : I := ikE.eval ρ; set σ : RSt := σE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair ikE σE))).eval ρ = (hsEnc h, t, Ik, σ) by
    simp [Expr.eval, hh, t, Ik, σ]]
  set ρ₁ := Env.cons (t := .prod hsTy (.prod .nat (.prod (.base CKASort.i) (.base CKASort.sig)))) (hsEnc h, t, Ik, σ) ρ
  rw [eval_ite]
  change (if decide (mo.tStar < t) = true then _ else _) = _ ∧ _
  by_cases hgt : mo.tStar < t
  · exact ⟨by simp [ρ₁, hgt, Comp.eval, StateT.run_pure, hPrngUp, Prod.map, Expr.eval, Expr.v0],
      fun res hm => by supp_norm [hgt]; bound_solve⟩
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
    change (if decide (t = mo.tStar) = true then _ else _) = _ ∧ _
    by_cases hts : t = mo.tStar
    · simp only [hts, decide_true, ↓reduceIte]; rw [eval_ite]
      change (if (mo.tL.isSome && decide (t = mo.tH)) = true then _ else _) = _ ∧ _
      rw [hts]
      by_cases htH : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · refine ⟨?_, fun res hm => by supp_norm [htH]; bound_solve⟩
        simp only [htH, ↓reduceIte, eval_bind, sample_fs_eval CKASamp.i hSampI,
          StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun Ir => ?_
        rw [sample_fs_eval CKASamp.k hSampK]
        exact bind_congr fun k => by
          simp [ρ₁, Comp.eval, hPrngUp, Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      · simp only [htH, Bool.false_eq_true, ↓reduceIte]
        have hLk := lookupFC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) heqI hSampK L (.fst (O := OO) .v0) (.fst (.snd (.snd .v0))) ρ₁ h rfl hL
        change _ = Prod.map id hsEnc <$> (lookupF Ik).run h ∧ _ at hLk
        have hLk2 := hLk.2
        refine ⟨?_, fun res hm => by supp_norm [htH]; exact hLk2 _ ‹_›⟩
        rw [eval_bind, hLk.1, StateT.run_bind, bind_map_left, map_bind]
        exact bind_congr fun ⟨k, h'⟩ => by
          simp [ρ₁, Comp.eval, StateT.run_pure, hPrngUp, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [hts, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
      change (if (mo.tL.isSome && decide (t = mo.tH)) = true then _ else _) = _ ∧ _
      by_cases htH : (mo.tL.isSome && decide (t = mo.tH)) = true
      · refine ⟨?_, fun res hm => by supp_norm [htH]; bound_solve⟩
        simp only [htH, ↓reduceIte, eval_bind, sample_fs_eval CKASamp.i hSampI,
          StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind]
        exact bind_congr fun Ir => by
          simp [ρ₁, Comp.eval, hPrngUp, Prod.map, Expr.eval, Expr.v0, Expr.v1]
      · exact ⟨by simp [ρ₁, htH, Comp.eval, StateT.run_pure, hPrngUp, Prod.map, Expr.eval, Expr.v0],
          fun res hm => by supp_norm [htH]; bound_solve⟩

private theorem fsStartSendC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (hSend : ckaSend = cka.send) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender)
    (heqI : eqI = (· == ·)) (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ'} (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ))
    (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) (ρ : Env Γ')
    (h : FS1) (ctx : Ctx1) (P : Party) (hHB : FSHBounded L h) (hh : hE.eval ρ = hsEnc h) :
    (withSmps fsStartSendC L mo j hE ctxE pE tE γE σE rE).eval ρ =
      Prod.map id hsEnc <$>
        ((hooksFS cka prng fs Δcka mo j).startSend ctx P
          (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (rE.eval ρ)).run h := by
  unfold fsStartSendC
  rw [eval_bind_ret]
  set t : ℕ := tE.eval ρ; set γ : Γ := γE.eval ρ
  set σ : RSt := σE.eval ρ; set r : Option CCoins := rE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair γE (.pair σE rE)))).eval ρ = (hsEnc h, t, γ, σ, r) by
    simp [Expr.eval, hh, t, γ, σ, r]]
  set ρ₁ := Env.cons (t := .prod hsTy (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))) (hsEnc h, t, γ, σ, r) ρ
  have hStep1 :
      (Comp.caseOpt (O := OO) (I := II) (.snd (.snd (.snd (.snd .v0))))
        (@Comp.sample _ _ _ OO II _ CKASamp.ccoins .unit) (.ret .v0)).eval ρ₁ =
      (match r with | some c => pure c | none => (sampleT CCoins : TComp FSpec CCoins)) := by
    rcases r with _ | c
    · exact sample_fs_eval CKASamp.ccoins hSampCCoins ρ₁
    · rfl
  have hRHS :
      ((hooksFS cka prng fs Δcka mo j).startSend ctx P t γ σ r).run h =
      ((match r with | some c => pure c | none => (sampleT CCoins : TComp FSpec CCoins)) >>=
        fun coins =>
          (do
            let c := cka.send γ coins
            let (σ', k, sid) ← rootFS prng mo t c.2.2 σ
            let ext ← extOf j sid
            modify fun (s : FS1) =>
              { s with cache := Function.update s.cache t (some (c.2.1, σ', k, ext)) }
            return some (c.1, c.2.1, σ', if ext then none else some (fs.initSender k))).run h) := by
    unfold hooksFS; dsimp only
    rcases r with _ | c <;> simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rw [eval_bind, hStep1, hRHS, map_bind]
  refine bind_congr fun coins => ?_
  set ρ₂ := Env.cons (t := .base CKASort.ccoins) coins ρ₁
  have hRoot := rootFSC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    prng hPrngUp heqI hSampI hSampK L mo (.fst (O := OO) .v1) (.fst (.snd .v1))
    (.snd (.snd (opE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
    (.fst (.snd (.snd (.snd .v1)))) ρ₂ h rfl hHB.1
  rw [show (Expr.snd (.snd (opE CKAOp.ckaSend
        (.pair (.fst (.snd (.snd .v1))) .v0)))).eval ρ₂ = (cka.send γ coins).2.2 by
      simp [ρ₂, ρ₁, hSend, Expr.eval, Expr.v0, Expr.v1]] at hRoot
  change _ = Prod.map id hsEnc <$> (rootFS prng mo t (cka.send γ coins).2.2 σ).run h ∧ _ at hRoot
  rw [eval_bind, StateT.run_bind, hRoot.1, bind_map_left, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨σ', k, sid⟩, h₁⟩ hmemRoot => ?_
  have hSesL₁ : h₁.sessions.length ≤ L := (hRoot.2 ((σ', k, sid), h₁) hmemRoot).2.1 ▸ hHB.2.1
  set ρ₃ := Env.cons (t := .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsTy) ((σ', k, sid), hsEnc h₁) ρ₂
  set extE : Ex _ (.prod .bool hsTy) := extOfE L j (.snd .v0) (.snd (.snd (.fst .v0)))
  have hExt := extOfE_eval_pair heqI L j (.snd (O := OO) .v0) (.snd (.snd (.fst .v0))) ρ₃ h₁ rfl hSesL₁
  change (extOf j sid).run h₁ = _ ∧ _ at hExt
  rcases hExtPair : extE.eval ρ₃ with ⟨ext, h₂_enc⟩
  rw [show (extOfE L j (.snd (O := OO) .v0) (.snd (.snd (.fst .v0)))).eval ρ₃ = (ext, h₂_enc)
    from hExtPair] at hExt
  rw [StateT.run_bind, hExt.1]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, map_pure, Prod.map, id_eq]
  change (Comp.ret _).eval ρ₃ = _
  simp only [eval_ret, pair_eval, some_eval, fst_eval, snd_eval, ite_eval,
    tset_eval_eq_update, fsHsSetCache, fsHsMk, fsHsCache, fsHsTable, fsHsSessions,
    fsHsTrans, fsHsCount, fsHsSCorr, fsHsExt, hExtPair, hExt.2.1]
  cases ext <;>
    simp [ρ₃, ρ₂, ρ₁, hSend, hFsInitS, fsHsEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v2]

theorem eval_caseOpt_none {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b : Ty S'}
    {e : Expr O' Γ' (.opt a)} {nb : Comp O' I' Γ' b} {sb : Comp O' I' (a :: Γ') b}
    {ρ : Env Γ'} (h : e.eval ρ = none) : (Comp.caseOpt e nb sb).eval ρ = nb.eval ρ := by
  rw [eval_caseOpt, h]

theorem eval_caseOpt_some {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b : Ty S'}
    {e : Expr O' Γ' (.opt a)} {nb : Comp O' I' Γ' b} {sb : Comp O' I' (a :: Γ') b}
    {ρ : Env Γ'} {v : a.denote} (h : e.eval ρ = some v) :
    (Comp.caseOpt e nb sb).eval ρ = sb.eval (.cons v ρ) := by
  rw [eval_caseOpt, h]

theorem eval_caseSum_inl {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b c : Ty S'}
    {e : Expr O' Γ' (.sum a b)} {lb : Comp O' I' (a :: Γ') c} {rb : Comp O' I' (b :: Γ') c}
    {ρ : Env Γ'} {v : a.denote} (h : e.eval ρ = .inl v) :
    (Comp.caseSum e lb rb).eval ρ = lb.eval (.cons v ρ) := by
  simp [Comp.eval, h]

theorem eval_caseSum_inr {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b c : Ty S'}
    {e : Expr O' Γ' (.sum a b)} {lb : Comp O' I' (a :: Γ') c} {rb : Comp O' I' (b :: Γ') c}
    {ρ : Env Γ'} {v : b.denote} (h : e.eval ρ = .inr v) :
    (Comp.caseSum e lb rb).eval ρ = rb.eval (.cons v ρ) := by
  simp [Comp.eval, h]

private theorem fsStartRecvC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitR : fsInitReceiver = fs.initReceiver)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ'} (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ))
    (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) (ρ : Env Γ')
    (h : FS1) (ctx : Ctx1) (P : Party) (hHB : FSHBounded L h) (hh : hE.eval ρ = hsEnc h) :
    (withSmps fsStartRecvC L mo j hE ctxE pE tE γE σE tnE).eval ρ =
      Prod.map id hsEnc <$>
        ((hooksFS cka prng fs Δcka mo j).startRecv ctx P
          (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  unfold fsStartRecvC hooksFS; dsimp only; rw [eval_bind_ret]
  set t : ℕ := tE.eval ρ; set γ : Γ := γE.eval ρ
  set σ : RSt := σE.eval ρ; set Tn : T := tnE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair γE (.pair σE tnE)))).eval ρ = (hsEnc h, t, γ, σ, Tn) by
    simp [Expr.eval, hh, t, γ, σ, Tn]]
  set ρ₁ := Env.cons (t := .prod hsTy (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.base CKASort.t))))) (hsEnc h, t, γ, σ, Tn) ρ
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  generalize hcNone : Comp.ite (O := OO) (I := II)
      (.and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar))) _ _ = cNone
  have hNoneBranch : cNone.eval ρ₁ =
      Prod.map id hsEnc <$>
        ((if (mo.auth && decide (t = mo.tStar)) = true then
            if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
            else do
              let k' ← lookupF (cka.receive γ Tn).2
              let ext ← isExt j (cka.receive γ Tn).2
              pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1,
                if ext = true then none else some (fs.initReceiver k'))))
          else pure (some none) : HM FSpec FS1 _).run h) := by
    rw [← hcNone, eval_ite]
    change (if (mo.auth && decide (t = mo.tStar)) = true then _ else _) = _
    by_cases hc1 : (mo.auth && decide (t = mo.tStar)) = true
    · simp only [hc1, ↓reduceIte]; rw [eval_ite]
      change (if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then _ else _) = _
      by_cases hc2 : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · simp [hc2, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        have hLk := lookupFC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) heqI hSampK L (.fst (O := OO) .v0)
          (.snd (opE CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))))) ρ₁ h rfl hHB.1
        rw [show (Expr.snd (opE CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))))).eval ρ₁ =
            (cka.receive γ Tn).2 by simp [ρ₁, hRecv, Expr.eval, Expr.v0]] at hLk
        rw [eval_bind, hLk.1, StateT.run_bind, bind_map_left, map_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨k', h₁⟩ hmemLk => ?_
        set ρ₂ := Env.cons (t := .prod (.base CKASort.k) hsTy) (k', hsEnc h₁) ρ₁
        set extE : Ex _ (.prod .bool hsTy) := isExtE L j (.snd .v0)
          (.snd (opE CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
        have hExt := isExtE_eval_pair heqI L j (.snd (O := OO) .v0)
          (.snd (opE CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
          ρ₂ h₁ rfl ((hLk.2 (k', h₁) hmemLk).2.1 ▸ hHB.2.1)
        rw [show (Expr.snd (opE CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))))).eval ρ₂ =
            (cka.receive γ Tn).2 by simp [ρ₂, ρ₁, hRecv, Expr.eval, Expr.v1]] at hExt
        rcases hExtPair : extE.eval ρ₂ with ⟨ext, h₂_enc⟩
        change (isExt j _).run h₁ = _ ∧ _ at hExt
        rw [show (isExtE L j (.snd (O := OO) .v0) _).eval ρ₂ = (ext, h₂_enc) from hExtPair] at hExt
        rw [StateT.run_bind, hExt.1]
        simp only [pure_bind, StateT.run_pure, map_pure, Prod.map, id_eq]
        change (Comp.ret _).eval ρ₂ = _
        simp only [eval_ret, pair_eval, some_eval, fst_eval, snd_eval, ite_eval, hExtPair, hExt.2.1]
        cases ext <;> simp [ρ₂, ρ₁, hRecv, hPrngUp, hFsInitR, Expr.eval, Expr.v0, Expr.v1]
    · simp [hc1, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
  have hHonEval :
      (Expr.caseOpt (O := OO) (.tget (fsHsCache (.fst .v0)) (.fst (.snd .v0))) .none
        (.ite (opE CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
          (.some (.snd .v0)) .none)).eval ρ₁ =
      match h.cache t with
      | some (Tc, σc, k, ext) => if Tc = Tn then some (σc, k, ext) else none
      | none => none := by
    rcases hcache : h.cache t with _ | ⟨Tc, _, _, _⟩
    · simp [ρ₁, hcache, fsHsCache, fsHsEnc, Expr.eval, Expr.v0]
    · by_cases hEq : Tc = Tn <;>
        simp [ρ₁, hcache, hEq, heqT, fsHsCache, fsHsEnc, Expr.eval, Expr.v0, Expr.v1]
  rw [eval_caseOpt, hHonEval]
  rcases hcache : h.cache t with _ | ⟨Tc, σc, k, ext⟩
  · exact hNoneBranch
  · by_cases hEq : Tc = Tn
    · simp only [hEq, ↓reduceIte, eval_ret, StateT.run_pure]
      cases ext <;> simp [ρ₁, hRecv, hFsInitR, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [hEq, ↓reduceIte]; exact hNoneBranch

@[simp] theorem query_fs_tr_eval {Γ'} (arg : Ex Γ' (.prod hdrTy (.base .msg))) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II Γ' FSHdrTag.tr arg).eval ρ =
      FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS)
        (arg.eval ρ).1 (arg.eval ρ).2 := by
  simp [Comp.eval, fsaeadHeaderAdIface, FSAEAD.transmitQuery]

@[simp] theorem query_fs_ch_eval {Γ'}
    (arg : Ex Γ' (.prod hdrTy (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II Γ' FSHdrTag.ch arg).eval ρ =
      FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS)
        (arg.eval ρ).1 (arg.eval ρ).2.1 (arg.eval ρ).2.2 := by
  simp [Comp.eval, fsaeadHeaderAdIface, FSAEAD.challengeQuery]

@[simp] theorem query_fs_cs_eval {Γ'} (arg : Ex Γ' .unit) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II Γ' FSHdrTag.cs arg).eval ρ =
      FSAEAD.corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
        (AssocData := Header T) (Message := M) (Ciphertext := E) := by
  simp [Comp.eval, fsaeadHeaderAdIface, FSAEAD.corruptSenderQuery]

@[simp] theorem query_fs_cr_eval {Γ'} (arg : Ex Γ' .unit) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II Γ' FSHdrTag.cr arg).eval ρ =
      FSAEAD.corruptReceiverQuery (SenderState := SS) (ReceiverState := RS)
        (AssocData := Header T) (Message := M) (Ciphertext := E) := by
  simp [Comp.eval, fsaeadHeaderAdIface, FSAEAD.corruptReceiverQuery]

@[simp] theorem query_fs_dl_eval {Γ'} (arg : Ex Γ' hdrCtTy) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II Γ' FSHdrTag.dl arg).eval ρ =
      Option.map fsHdrRrEnc <$>
        FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS)
          (arg.eval ρ).1 (arg.eval ρ).2 := by
  simp [Comp.eval, fsaeadHeaderAdIface, FSAEAD.deliverQuery]

@[simp] theorem query_fs_ij_eval {Γ'} (arg : Ex Γ' hdrCtTy) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO II Γ' FSHdrTag.ij arg).eval ρ =
      Option.map fsHdrRrEnc <$>
        FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS)
          (arg.eval ρ).1 (arg.eval ρ).2 := by
  simp [Comp.eval, fsaeadHeaderAdIface, FSAEAD.injectQuery]

private theorem fsFsSendC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (hFsSend : fsSend = fs.send)
    (Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ'} (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (ssvE : Ex Γ' (.opt (.base .ss))) (hdrE : Ex Γ' hdrTy)
    (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (h : FS1) (ctx : Ctx1) (P : Party)
    (hh : hE.eval ρ = hsEnc h) (hctx : ctxE.eval ρ = cGsEnc vpEnc ctx) (hp : pE.eval ρ = partyEnc P) :
    (withSmps fsFsSendC Δcka hE ctxE pE tE ssvE hdrE mE pairE).eval ρ =
      Prod.map id hsEnc <$>
        ((hooksFS cka prng fs Δcka mo j).fsSend ctx P (tE.eval ρ)
          (ssvE.eval ρ) (hdrE.eval ρ) (mE.eval ρ) (pairE.eval ρ)).run h := by
  unfold fsFsSendC hooksFS; dsimp only; rw [eval_bind_ret]
  set ssv : Option SS := ssvE.eval ρ; set hdr : Header T := hdrE.eval ρ
  set m : M := mE.eval ρ; set pair : Option (M × M) := pairE.eval ρ
  rw [show (Expr.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))).eval ρ =
      (hsEnc h, cGsEnc vpEnc ctx, partyEnc P, ssv, hdr, m, pair) by
    simp [Expr.eval, hh, hctx, hp, ssv, hdr, m, pair]]
  set ρ₁ := Env.cons (t := .prod hsTy (.prod (cGsTy vpTyFS) (.prod .bool (.prod (.opt (.base CKASort.ss)) (.prod hdrTy (.prod (.base CKASort.msg) (.opt (.prod (.base CKASort.msg) (.base CKASort.msg))))))))) (hsEnc h, cGsEnc vpEnc ctx, partyEnc P, ssv, hdr, m, pair) ρ
  rcases ssv with _ | ss
  · rw [eval_caseOpt_none rfl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hExt0 : (fsHsExt (.fst (Expr.v0 (O := OO)))).eval ρ₁ = h.ext := rfl
    rcases hext : h.ext with _ | ⟨ss, rs⟩
    · rw [eval_caseOpt_none (hExt0.trans hext)]; dsimp only; rw [eval_bind, eval_ite]
      have hSafe := cSafeChE_eval vpEnc (O' := OO) (2 + Δcka)
        (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) ρ₁ ctx P rfl rfl
      rw [show (Expr.and (.not (cSafeChE (2 + Δcka) (.fst (.snd (Expr.v0 (O := OO))))
          (.fst (.snd (.snd .v0))))) (.not (fsHsSCorr (.fst .v0)))).eval ρ₁ =
          (!(ctx.safeCh (2 + Δcka) P) && !h.fsSCorr) by rw [and_eval, not_eval, hSafe]; rfl]
      generalize hcRest : Comp.ite (O := OO) (I := II) (.not (.fst .v0))
        (.ret (.pair .none (.snd .v0))) _ = cRest
      have hSendTrue : ∀ (h₁ : FS1),
          cRest.eval (Env.cons (true, hsEnc h₁) ρ₁) =
          Prod.map id hsEnc <$>
            ((do
                let e? ← match pair with
                  | some (m₀, m₁) =>
                    liftF (FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
                  | none =>
                    liftF (FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
                match e? with
                | none => return none
                | some e =>
                  modify fun (s : FS1) =>
                    { s with fsCount := s.fsCount + 1, fsTrans := (s.fsCount + 1, (hdr, e)) :: s.fsTrans }
                  return some (none, e) : HM FSpec FS1 _).run h₁) := fun h₁ => by
        rw [← hcRest, eval_ite]
        change (if false = true then _ else _) = _
        simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
        rcases pair with _ | ⟨m₀, m₁⟩ <;>
        ( first | rw [eval_caseOpt_none rfl, query_fs_tr_eval]
                | rw [eval_caseOpt_some rfl, query_fs_ch_eval]
          simp only [ρ₁, liftF, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
            Expr.eval, Expr.v0, Expr.v1, Expr.v2]
          refine bind_congr fun e? => ?_
          rcases e? with _ | e
          · rw [eval_caseOpt_none rfl, eval_ret]; simp [StateT.run_pure, Prod.map, Expr.eval]
          · rw [eval_caseOpt_some rfl, eval_ret, pair_eval]
            simp [StateT.run_modify, fsHsSetCountTrans, fsHsMk, fsHsCache, fsHsTable,
              fsHsSessions, fsHsTrans, fsHsCount, fsHsSCorr, fsHsExt, fsHsEnc,
              Prod.map, Expr.eval, Expr.v3])
      by_cases hc : (!(ctx.safeCh (2 + Δcka) P) && !h.fsSCorr) = true
      · simp only [hc, ↓reduceIte, eval_bind, query_fs_cs_eval, liftF,
          StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun cs? => ?_
        rcases cs? with _ | ss'
        · rw [eval_caseOpt_none rfl, eval_ret, pure_bind, ← hcRest]
          simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
        · rw [eval_caseOpt_some rfl, eval_ret, pure_bind]
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          rw [show (Expr.pair (O := OO) (.bool true) (fsHsSetSCorr (.fst .v2) (.bool true))).eval
              (.cons (t := .base CKASort.ss) ss' (.cons (t := .opt (.base CKASort.ss)) (some ss') ρ₁)) =
              (true, hsEnc { h with fsSCorr := true }) by
            simp [ρ₁, fsHsSetSCorr, fsHsMk, fsHsCache, fsHsTable, fsHsSessions,
              fsHsTrans, fsHsCount, fsHsExt, fsHsEnc, Expr.eval, Expr.v2]]
          exact hSendTrue { h with fsSCorr := true }
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval_ret, pure_bind]; exact hSendTrue h
    · rw [eval_caseOpt_some (hExt0.trans hext), eval_ret]
      simp [ρ₁, hext, StateT.run_set, hFsSend, fsHsSetExt, fsHsMk, fsHsCache, fsHsTable,
        fsHsSessions, fsHsTrans, fsHsCount, fsHsSCorr, fsHsEnc, Prod.map, Expr.eval, Expr.v0, Expr.v1]
  · rw [eval_caseOpt_some rfl, eval_ret]
    simp [ρ₁, StateT.run_pure, hFsSend, Prod.map, Expr.eval, Expr.v0, Expr.v1]

theorem fsTransFindE_eval [DecidableEq T] [DecidableEq E]
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·))
    (L : ℕ) {Γ'} (trE : Ex Γ' (.list transEntryTy)) (hcE : Ex Γ' hdrCtTy)
    (ρ : Env Γ') (hL : (trE.eval ρ).length ≤ L) :
    (fsTransFindE L trE hcE).eval ρ = (trE.eval ρ).find? (fun x => x.2 == hcE.eval ρ) := by
  simp only [fsTransFindE, Expr.eval, Expr.v0, Env.get_cons_zero, List.take_of_length_le hL]
  congr 1; funext x; rw [hdrCtEqE_eval _ _ _ heqT heqE]; rfl

private theorem foldr_filter_fst_bne {β : Type} (drop : ℕ) (l : List (ℕ × β)) :
    l.foldr (fun x acc => if (!decide (x.1 = drop)) = true then x :: acc else acc) [] =
      l.filter (·.1 != drop) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]; by_cases h : hd.1 = drop <;> simp [bne, h]

theorem fsTransFilterE_eval (L : ℕ) {Γ'}
    (trE : Ex Γ' (.list transEntryTy)) (dropE : Ex Γ' .nat)
    (ρ : Env Γ') (hL : (trE.eval ρ).length ≤ L) :
    (fsTransFilterE L trE dropE).eval ρ = (trE.eval ρ).filter (·.1 != dropE.eval ρ) := by
  simp only [fsTransFilterE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero,
    Env.get_cons_succ, List.take_of_length_le hL]
  exact foldr_filter_fst_bne _ _

private theorem fsFsRecvC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·)) (L B Δcka : ℕ) (mo : Mode) (j : ℕ)
    (hFsRecvB : ∀ rs hdr e,
      (fsReceive rs hdr e).map (fun (rs', i, m) => (rs', min i B, m)) = fs.receive rs hdr e)
    {Γ'} (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsvE : Ex Γ' (.opt (.base .rs))) (hdrE : Ex Γ' hdrTy)
    (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) (ρ : Env Γ')
    (h : FS1) (ctx : Ctx1) (P : Party) (rec_ : Option (Record M (Header T × E)))
    (hHB : FSHBoundedPost L h) (hh : hE.eval ρ = hsEnc h) (hrec : recE.eval ρ = rec_.map cRecEnc) :
    (withSmps fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE).eval ρ =
      Prod.map id hsEnc <$>
        ((hooksFS cka prng fs Δcka mo j).fsRecv ctx P (tE.eval ρ)
          (rsvE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) rec_).run h := by
  unfold fsFsRecvC hooksFS; dsimp only; rw [eval_bind_ret]
  set rsv : Option RS := rsvE.eval ρ; set hdr : Header T := hdrE.eval ρ; set e : E := eE.eval ρ
  rw [show (Expr.pair hE (.pair rsvE (.pair hdrE (.pair eE recE)))).eval ρ =
      (hsEnc h, rsv, hdr, e, rec_.map cRecEnc) by simp [Expr.eval, hh, hrec, rsv, hdr, e]]
  set ρ₁ := Env.cons (t := .prod hsTy (.prod (.opt (.base CKASort.rs)) (.prod hdrTy (.prod (.base CKASort.ct) (.opt cRecTy))))) (hsEnc h, rsv, hdr, e, rec_.map cRecEnc) ρ
  rcases rsv with _ | rs
  · rw [eval_caseOpt_none rfl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hExt0 : (fsHsExt (.fst (Expr.v0 (O := OO)))).eval ρ₁ = h.ext := rfl
    rcases hext : h.ext with _ | ⟨ss, rs⟩
    · rw [eval_caseOpt_none (hExt0.trans hext)]; dsimp only
      set matched := h.fsTrans.find? (fun x => x.2 == (hdr, e))
      have hFind1 : (fsTransFindE L (fsHsTrans (.fst (O := OO) .v0))
          (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))))).eval ρ₁ = matched :=
        fsTransFindE_eval heqT heqE L _ _ ρ₁ hHB
      rw [eval_bind]
      generalize hcCont : Comp.caseOpt (O := OO) (I := II) .v0 (.ret (.pair .none (.fst .v1))) _ = cCont
      have hContEval : ∀ (m? : Option (ℕ × Header T × E)) (_hM : matched = m?)
          (res : Option (FSAEAD.ReceiveResult M)),
          cCont.eval (.cons (Option.map fsHdrRrEnc res) ρ₁) =
          Prod.map id hsEnc <$>
            ((match res with
              | none => pure none
              | some .rejected => pure (some none)
              | some (.accepted i mo') => do
                modify fun (s : FS1) =>
                  { s with fsTrans := s.fsTrans.filter (·.1 != (m?.map (·.1)).getD i) }
                match mo', rec_ with
                | some m, _ => pure (some (some ((none : Option RS), i, m)))
                | none, some r => pure (some (some ((none : Option RS), i, r.msg)))
                | none, none => pure none : HM FSpec FS1 _).run h) := by
        intro m? hM res; rw [← hcCont]
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · dsimp only [Option.map]; rw [eval_caseOpt_none rfl, eval_ret]
          simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
        · dsimp only [Option.map, fsHdrRrEnc]; rw [eval_caseOpt_some rfl, eval_caseSum_inl rfl, eval_ret]
          simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v3]
        · dsimp only [Option.map, fsHdrRrEnc]
          rw [eval_caseOpt_some rfl, eval_caseSum_inr rfl, eval_ret, pair_eval]
          simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          set ρ₂ := Env.cons (t := .prod .nat (.opt (.base CKASort.msg))) (i, mo') (.cons (t := .sum .unit (.prod .nat (.opt (.base CKASort.msg)))) (.inr (i, mo')) (.cons (t := .opt (.sum .unit (.prod .nat (.opt (.base CKASort.msg))))) (some (.inr (i, mo'))) ρ₁))
          have hFind3 := (fsTransFindE_eval heqT heqE L (fsHsTrans (.fst (O := OO) .v3))
            (.pair (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))) ρ₂ hHB).trans hM
          have hDrop : (Expr.caseOpt (O := OO)
              (fsTransFindE L (fsHsTrans (.fst .v3))
                (.pair (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))))
              (.fst .v0) (.fst .v0)).eval ρ₂ = (m?.map (·.1)).getD i := by
            simp only [Expr.eval, hFind3]; rcases m? with _ | _ <;> rfl
          have hFlt := fsTransFilterE_eval L (fsHsTrans (.fst (O := OO) .v3))
            (.caseOpt (fsTransFindE L (fsHsTrans (.fst .v3))
                (.pair (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))))
              (.fst .v0) (.fst .v0)) ρ₂ hHB
          rw [hDrop] at hFlt
          rw [show (fsHsSetTrans (.fst (O := OO) .v3) _).eval ρ₂ =
              hsEnc { h with fsTrans := h.fsTrans.filter (·.1 != (m?.map (·.1)).getD i) } by
            unfold fsHsSetTrans fsHsMk; simp only [pair_eval, hFlt]; rfl]
          rcases mo' with _ | m
          · rcases rec_ with _ | r <;>
              (simp [ρ₂, ρ₁, cRecMsg, cRecEnc, StateT.run_pure, map_pure, Prod.map,
                 Expr.eval, Expr.v0, Expr.v1, Expr.v3]; rfl)
          · simp [ρ₂, StateT.run_pure, map_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]; rfl
      rcases hM : matched with _ | mrec <;>
      ( first | rw [eval_caseOpt_none (hFind1.trans hM), query_fs_ij_eval]
              | rw [eval_caseOpt_some (hFind1.trans hM), query_fs_dl_eval]
        simp only [ρ₁, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          liftF, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
          bind_map_left, map_bind, Expr.eval, Expr.v0, Expr.v1]
        exact bind_congr fun res => hContEval _ hM res)
    · rw [eval_caseOpt_some (hExt0.trans hext)]; dsimp only
      have hOp : (opE (CKAOp.fsReceive B)
          (.pair (.snd .v0) (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))))).eval
          (.cons (t := .prod (.base CKASort.ss) (.base CKASort.rs)) (ss, rs) ρ₁) = fs.receive rs hdr e := by
        simpa only [ρ₁, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1,
          Env.get_cons_zero, Env.get_cons_succ] using hFsRecvB rs hdr e
      rcases hrc : fs.receive rs hdr e with _ | ⟨rs', i, m⟩
      · rw [eval_caseOpt_none (hOp.trans hrc), eval_ret]
        simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
      · rw [eval_caseOpt_some (hOp.trans hrc), eval_ret]
        simp [ρ₁, StateT.run_set, fsHsSetExt, fsHsMk, fsHsCache, fsHsTable,
          fsHsSessions, fsHsTrans, fsHsCount, fsHsSCorr, fsHsEnc, Prod.map,
          Expr.eval, Expr.v0, Expr.v1, Expr.v2]
  · rw [eval_caseOpt_some rfl]; dsimp only
    have hOp : (opE (CKAOp.fsReceive B)
        (.pair .v0 (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))))).eval
        (.cons rs ρ₁) = fs.receive rs hdr e := by
      simpa only [ρ₁, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ] using hFsRecvB rs hdr e
    rcases hrc : fs.receive rs hdr e with _ | ⟨rs', i, m⟩
    · rw [eval_caseOpt_none (hOp.trans hrc), eval_ret]
      simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
    · rw [eval_caseOpt_some (hOp.trans hrc), eval_ret]
      simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2]

@[expose] def unliftEntry (entry : Option (Option RS)) (rsExt : Option RS) : Option RS :=
  match entry with | some (some rs) => some rs | some none => rsExt | none => none

private theorem unliftEntryE_eval {Γ'}
    (entryE : Ex Γ' (.opt (.opt (.base .rs))))
    (rsExtE : Ex Γ' (.opt (.base .rs))) (ρ : Env Γ') :
    (unliftEntryE entryE rsExtE).eval ρ = unliftEntry (entryE.eval ρ) (rsExtE.eval ρ) := by
  unfold unliftEntryE unliftEntry; rw [letE_eval]
  rcases h1 : entryE.eval ρ with _ | (_ | rs) <;> simp [h1, Expr.eval, Expr.v0, Expr.v1]

private theorem iterM_rangeListStep {ι : Type} {spec : OracleSpec ι} :
    ∀ (n k : ℕ) (acc : List ℕ),
      (iterM (fun p : ℕ × List ℕ => (pure (p.1 + 1, p.1 :: p.2) : OracleComp spec _)) n (k, acc)) =
      pure (k + n, (List.range' k n).reverse ++ acc)
  | 0, _, _ => by simp [iterM]
  | n + 1, k, acc => by
    simp only [iterM, pure_bind]; rw [iterM_rangeListStep n (k + 1) (k :: acc)]
    exact congrArg pure (Prod.ext (by bound_solve) (by simp [List.range'_succ, List.append_assoc]))

theorem rangeListC_eval {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} (L : ℕ) {Γ' : List (Ty S')} (ρ : Env Γ') :
    (rangeListC (O' := O') (I' := I') L (Γ' := Γ')).eval ρ = pure (List.range L).reverse := by
  unfold rangeListC
  change (iterM (fun p : ℕ × List ℕ => pure (p.1 + 1, p.1 :: p.2)) L (0, []) >>=
      fun p => pure p.2) = pure (List.range L).reverse
  rw [iterM_rangeListStep L 0 []]; simp [List.range_eq_range']

@[simp] theorem rangeListC_queries {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} (L : ℕ) {Γ' : List (Ty S')} (w : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ) :
    (rangeListC (O' := O') (I' := I') L (Γ' := Γ')).queries w ws = 0 := by
  simp [rangeListC, Comp.queries]

theorem foldr_update_apply {α : Type} (f : ℕ → α) (init : ℕ → α) (l : List ℕ) (t : ℕ) :
    (l.foldr (fun k acc => Function.update acc k (f k)) init) t =
      if t ∈ l then f t else init t := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases h : t = hd
    · subst h; simp [Function.update]
    · simp [Function.update, h, ih]

private theorem unliftVRE_eval (L : ℕ) {Γ'}
    (vRE : Ex Γ' (.tbl (.opt (.opt (.base .rs)))))
    (rsExtE : Ex Γ' (.opt (.base .rs)))
    (rngE : Ex Γ' (.list .nat)) (ρ : Env Γ') (hRng : rngE.eval ρ = (List.range L).reverse) :
    (unliftVRE L vRE rsExtE rngE).eval ρ =
      fun t => if t < L then unliftEntry ((vRE.eval ρ) t) (rsExtE.eval ρ) else none := by
  unfold unliftVRE; rw [letE_eval]
  set vR := vRE.eval ρ; set rsExt := rsExtE.eval ρ
  rw [show (Expr.pair (.pair vRE rsExtE) rngE).eval ρ = ((vR, rsExt), (List.range L).reverse) by
    simp [Expr.eval, vR, rsExt, hRng]]
  set ρ₁ := Env.cons (t := .prod (.prod (.tbl (.opt (.opt (.base CKASort.rs)))) (.opt (.base CKASort.rs))) (.list .nat)) ((vR, rsExt), (List.range L).reverse) ρ
  change List.foldr _ (fun _ => none) ((List.range L).reverse.take L) = _
  rw [show (List.range L).reverse.take L = (List.range L).reverse by simp]
  rw [show (fun (x : ℕ) (acc : ℕ → Option RS) =>
      (Expr.tset (O := OO) .v1 .v0 (unliftEntryE (.tget (.fst (.fst .v2)) .v0) (.snd (.fst .v2)))).eval
        (.cons x (.cons acc ρ₁))) =
      (fun (x : ℕ) (acc : ℕ → Option RS) => Function.update acc x (unliftEntry (vR x) rsExt)) by
    funext x acc; rw [tset_eval_eq_update, unliftEntryE_eval]; rfl]
  funext t; rw [foldr_update_apply]; simp [List.mem_reverse, List.mem_range]

@[expose] def hooksFSL [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L Δcka : ℕ) (mo : Mode) (j : ℕ) :
    Hooks (FSAEAD.spec SS RS (Header T) M E) (FSState T RSt K I SS RS E)
      Γ T RSt SS RS M E CCoins Γ RSt (Option SS) (Option RS) :=
  { hooksFS cka prng fs Δcka mo j with
    reveal := fun _ _ vp => do
      let vS? : Option (Option SS) ← match vp.vS with
        | none => pure (some none)
        | some (some ss) => pure (some (some ss))
        | some none => do
          match (← get).ext with
          | some (ss, _) => pure (some (some ss))
          | none =>
            match ← liftF (FSAEAD.corruptSenderQuery (ReceiverState := RS)
                (AssocData := Header T) (Message := M) (Ciphertext := E)) with
            | none => pure none
            | some ss =>
              modify fun s => { s with fsSCorr := true }
              pure (some (some ss))
      match vS? with
      | none => return none
      | some vS =>
        let rsExt? : Option (Option RS) ← match vp.vR mo.tStar with
          | some none => do
            match (← get).ext with
            | some (_, rs) => pure (some (some rs))
            | none =>
              if mo.auth then pure none
              else
                match ← liftF (FSAEAD.corruptReceiverQuery (SenderState := SS) (ReceiverState := RS)
                    (AssocData := Header T) (Message := M) (Ciphertext := E)) with
                | none => pure none
                | some (ss, rs) =>
                  modify fun s => { s with ext := some (ss, rs) }
                  pure (some (some rs))
          | _ => pure (some none)
        match rsExt? with
        | none => return none
        | some rsExt =>
          let vR : ℕ → Option RS := fun t =>
            if t < L then unliftEntry (vp.vR t) rsExt else none
          return some (realParty vp vp.γ vp.root vS vR) }

private theorem fsRevealC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ'} (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS))
    (pE : Ex Γ' .bool) (vpE : Ex Γ' vpTyFS) (ρ : Env Γ')
    (h : FS1) (ctx : Ctx1) (P : Party) (vp : VP1)
    (hh : hE.eval ρ = hsEnc h) (hvp : vpE.eval ρ = vpEnc vp) :
    (withSmps fsRevealC L mo hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) hsEnc <$>
        ((hooksFSL cka prng fs L Δcka mo j).reveal ctx P vp).run h := by
  unfold fsRevealC hooksFSL; dsimp only; rw [eval_bind_ret]
  rw [show (Expr.pair hE vpE).eval ρ = (hsEnc h, vpEnc vp) by simp [Expr.eval, hh, hvp]]
  set ρ₁ := Env.cons (t := .prod hsTy vpTyFS) (hsEnc h, vpEnc vp) ρ
  rw [eval_bind]
  generalize hcStep2 : Comp.caseOpt (O := OO) (I := II) (.fst .v0) (.ret (.pair .none (.snd .v0))) _ = cStep2
  have hStep2 : ∀ (vS : Option SS) (h₁ : FS1),
      cStep2.eval (.cons (some vS, hsEnc h₁) ρ₁) =
      Prod.map (Option.map ckaPsEnc) hsEnc <$>
        ((do
            let rsExt? : Option (Option RS) ← match vp.vR mo.tStar with
              | some none => do
                match (← get).ext with
                | some (_, rs) => pure (some (some rs))
                | none =>
                  if mo.auth then pure none
                  else
                    match ← liftF (FSAEAD.corruptReceiverQuery (SenderState := SS)
                        (ReceiverState := RS) (AssocData := Header T) (Message := M)
                        (Ciphertext := E)) with
                    | none => pure none
                    | some (ss, rs) =>
                      modify fun (s : FS1) => { s with ext := some (ss, rs) }
                      pure (some (some rs))
              | _ => pure (some none)
            match rsExt? with
            | none => return none
            | some rsExt =>
              return some (realParty vp vp.γ vp.root vS
                (fun t => if t < L then unliftEntry (vp.vR t) rsExt else none)) :
          HM FSpec FS1 _).run h₁) := by
    intro vS h₁; rw [← hcStep2, eval_caseOpt_some rfl, eval_bind]
    set ρ₂ := Env.cons (t := .opt (.base CKASort.ss)) vS (.cons (t := .prod (.opt (.opt (.base CKASort.ss))) hsTy) (some vS, hsEnc h₁) ρ₁)
    generalize hcFin : Comp.caseOpt (O := OO) (I := II) (.fst .v0) (.ret (.pair .none (.snd .v0))) _ = cFin
    have hFinal : ∀ (rsExt : Option RS) (h₂ : FS1),
        cFin.eval (.cons (some rsExt, hsEnc h₂) ρ₂) =
        pure (some (ckaPsEnc (realParty vp vp.γ vp.root vS
          (fun t => if t < L then unliftEntry (vp.vR t) rsExt else none))), hsEnc h₂) := by
      intro rsExt h₂
      rw [← hcFin, eval_caseOpt_some rfl, eval_bind, rangeListC_eval, pure_bind, eval_ret,
        pair_eval, some_eval]
      set ρ₃ := Env.cons (t := .list .nat) (List.range L).reverse (.cons (t := .opt (.base CKASort.rs)) rsExt (.cons (t := .prod (.opt (.opt (.base CKASort.rs))) hsTy) (some rsExt, hsEnc h₂) ρ₂))
      rw [realPartyE_eval (O' := OO) (.snd .v5) (vpΓ (.snd .v5)) (vpRoot (.snd .v5)) .v3
        (unliftVRE L (vpVR (.snd .v5)) .v1 .v0) ρ₃ vp rfl,
        unliftVRE_eval L (vpVR (.snd (O := OO) .v5)) .v1 .v0 ρ₃ rfl]; rfl
    have hvR : (Expr.tget (vpVR (.snd (Expr.v2 (O := OO)))) (.nat mo.tStar)).eval ρ₂ = vp.vR mo.tStar := rfl
    rcases hvR' : vp.vR mo.tStar with _ | (_ | rs)
    · rw [eval_caseOpt_none (hvR.trans hvR'), eval_ret, pure_bind]; exact hFinal none h₁
    · rw [eval_caseOpt_some (hvR.trans hvR'), eval_caseOpt_none rfl]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      have hExt2 : (fsHsExt (.snd (Expr.v2 (O := OO)))).eval (.cons (t := .opt (.base CKASort.rs)) none ρ₂) = h₁.ext := rfl
      rcases hext2 : h₁.ext with _ | ⟨ss, rs⟩
      · rw [eval_caseOpt_none (hExt2.trans hext2), eval_ite]
        cases hauth : mo.auth
        · simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, query_fs_cr_eval, liftF,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind, Expr.eval]
          refine bind_congr fun cr? => ?_
          rcases cr? with _ | ⟨ss', rs'⟩
          · rw [eval_caseOpt_none rfl, eval_ret, pure_bind, ← hcFin, eval_caseOpt_none rfl, eval_ret]
            simp [ρ₂, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v3]
          · rw [eval_caseOpt_some rfl, eval_ret, pure_bind]
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              map_pure, Prod.map, Option.map_some]
            rw [show (Expr.pair (O := OO) (.some (.some (.snd .v0)))
                (fsHsSetExt (.snd .v4) (.some .v0))).eval
                (.cons (t := .prod (.base CKASort.ss) (.base CKASort.rs)) (ss', rs') (.cons (t := .opt (.prod (.base CKASort.ss) (.base CKASort.rs))) (some (ss', rs')) (.cons (t := .opt (.base CKASort.rs)) none ρ₂))) =
                (some (some rs'), hsEnc { h₁ with ext := some (ss', rs') }) by
              simp [ρ₂, fsHsSetExt, fsHsMk, fsHsCache, fsHsTable, fsHsSessions,
                fsHsTrans, fsHsCount, fsHsSCorr, fsHsEnc, Expr.eval, Expr.v0, Expr.v4]]
            exact hFinal (some rs') { h₁ with ext := some (ss', rs') }
        · simp only [↓reduceIte, eval_ret, pure_bind, Expr.eval]
          rw [← hcFin, eval_caseOpt_none rfl, eval_ret]
          simp [ρ₂, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2]
      · rw [eval_caseOpt_some (hExt2.trans hext2), eval_ret, pure_bind]; exact hFinal (some rs) h₁
    · rw [eval_caseOpt_some (hvR.trans hvR'), eval_caseOpt_some rfl, eval_ret, pure_bind]
      exact hFinal none h₁
  have hvS : (vpVS (.snd (Expr.v0 (O := OO)))).eval ρ₁ = vp.vS := rfl
  rcases hvS' : vp.vS with _ | (_ | ss)
  · rw [eval_caseOpt_none (hvS.trans hvS'), eval_ret, pure_bind]; exact hStep2 none h
  · rw [eval_caseOpt_some (hvS.trans hvS'), eval_caseOpt_none rfl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hExt1 : (fsHsExt (.fst (Expr.v1 (O := OO)))).eval (.cons (t := .opt (.base CKASort.ss)) none ρ₁) = h.ext := rfl
    rcases hext1 : h.ext with _ | ⟨ss, rs⟩
    · rw [eval_caseOpt_none (hExt1.trans hext1)]
      simp only [eval_bind, query_fs_cs_eval, liftF, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, map_bind]
      refine bind_congr fun cs? => ?_
      rcases cs? with _ | ss'
      · rw [eval_caseOpt_none rfl, eval_ret, pure_bind, ← hcStep2, eval_caseOpt_none rfl, eval_ret]
        simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2]
      · rw [eval_caseOpt_some rfl, eval_ret, pure_bind]
        simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        rw [show (Expr.pair (O := OO) (.some (.some .v0))
            (fsHsSetSCorr (.fst .v3) (.bool true))).eval
            (.cons (t := .base CKASort.ss) ss' (.cons (t := .opt (.base CKASort.ss)) (some ss') (.cons (t := .opt (.base CKASort.ss)) none ρ₁))) =
            (some (some ss'), hsEnc { h with fsSCorr := true }) by
          simp [ρ₁, fsHsSetSCorr, fsHsMk, fsHsCache, fsHsTable, fsHsSessions,
            fsHsTrans, fsHsCount, fsHsExt, fsHsEnc, Expr.eval, Expr.v0, Expr.v3]]
        exact hStep2 (some ss') { h with fsSCorr := true }
    · rw [eval_caseOpt_some (hExt1.trans hext1), eval_ret, pure_bind]; exact hStep2 (some ss) h
  · rw [eval_caseOpt_some (hvS.trans hvS'), eval_caseOpt_some rfl, eval_ret, pure_bind]
    exact hStep2 (some ss) h

private theorem lookupF_post [DecidableEq I] [SampleableType K] (ik : I) (h : FS1) :
    ∀ res ∈ support ((lookupF (T := T) (Sig := RSt) (SS := SS) (RS := RS) (M := M) (E := E) ik).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := by
  intro res hmem; unfold lookupF at hmem
  rcases hlk : h.table.lookup ik with _ | k <;> (supp_norm [hlk]; bound_solve)

private theorem isExt_post [DecidableEq I] (j : ℕ) (Ik : I) (h : FS1) :
    ∀ res ∈ support ((isExt (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) j Ik).run h),
      res.2.table = h.table ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := by
  intro res hmem; unfold isExt at hmem
  by_cases hm : Ik ∈ h.sessions <;> (supp_norm [hm]; simp)

private theorem extOf_post [DecidableEq I] (j : ℕ) (sid : Option I) (h : FS1) :
    ∀ res ∈ support ((extOf (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) j sid).run h),
      res.2.table = h.table ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := by
  rcases sid with _ | Ik
  · intro res hmem; supp_norm [extOf]; bound_solve
  · exact isExt_post j Ik h

private theorem rootFS_post [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRNGS) (mo : Mode) (t : ℕ) (ik : I) (σ : RSt) (h : FS1) :
    ∀ res ∈ support ((rootFS (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo t ik σ).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := by
  intro res hmem; unfold rootFS at hmem
  split_ifs at hmem
  all_goals try (supp_norm; bound_solve)
  supp_norm; exact lookupF_post ik h _ ‹_›

private theorem fsStartSend_post [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (t : ℕ) (γ : Γ) (σ : RSt) (r : Option CCoins) (h : FS1) :
    ∀ res ∈ support (((hooksFS cka prng fs Δcka mo j).startSend ctx P t γ σ r).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := by
  intro res hmem; unfold hooksFS at hmem; dsimp only at hmem
  rcases r with _ | coins <;>
    (supp_norm
     obtain ⟨hT1, hS1, hTr1, hE1⟩ := rootFS_post prng mo t _ σ h _ ‹_›
     obtain ⟨hT2, hS2, hTr2, hE2⟩ := extOf_post j _ _ _ ‹_›
     exact ⟨hT2 ▸ hT1, hS1 ▸ hS2, hTr2.trans hTr1, hE2.trans hE1⟩)

private theorem fsStartRecv_post [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (t : ℕ) (γ : Γ) (σ : RSt) (Tn : T) (h : FS1) :
    ∀ res ∈ support (((hooksFS cka prng fs Δcka mo j).startRecv ctx P t γ σ Tn).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := by
  intro res hmem; unfold hooksFS at hmem; dsimp only at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  have hNonHon :
      (res ∈ support ((if (mo.auth && decide (t = mo.tStar)) = true then
          if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
          else do
            let k' ← lookupF (cka.receive γ Tn).2
            let ext ← isExt j (cka.receive γ Tn).2
            pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1,
              if ext = true then none else some (fs.initReceiver k'))))
        else pure (some none) : HM FSpec FS1 _).run h)) →
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans = h.fsTrans ∧ res.2.ext = h.ext := fun hm => by
    split_ifs at hm
    all_goals try (supp_norm; exact ⟨by bound_solve, by bound_solve⟩)
    supp_norm
    obtain ⟨hT1, hS1, hTr1, hE1⟩ := lookupF_post _ h _ ‹_›
    obtain ⟨hT2, hS2, hTr2, hE2⟩ := isExt_post j _ _ _ ‹_›
    exact ⟨hT2 ▸ hT1, hS1 ▸ hS2, hTr2.trans hTr1, hE2.trans hE1⟩
  rcases hcache : h.cache t with _ | ⟨Tc, σc, k, ext⟩
  · simp only [hcache] at hmem; exact hNonHon hmem
  · by_cases hTc : Tc = Tn
    · supp_norm [hcache, hTc]; exact ⟨by bound_solve, by bound_solve⟩
    · simp only [hcache, hTc, ↓reduceIte] at hmem; exact hNonHon hmem

private theorem fsFsRecv_preserve [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (t : ℕ) (rsv : Option RS) (hdr : Header T) (e : E)
    (rec_ : Option (Record M (Header T × E))) (h : FS1) :
    ∀ res ∈ support (((hooksFS cka prng fs Δcka mo j).fsRecv ctx P t rsv hdr e rec_).run h),
      res.2.table = h.table ∧ res.2.sessions = h.sessions ∧
      res.2.fsTrans.length ≤ h.fsTrans.length := by
  intro res hmem; unfold hooksFS at hmem; dsimp only at hmem
  rcases rsv with _ | rs
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hext : h.ext with _ | ⟨ss, rs⟩
    · simp only [hext] at hmem
      split_ifs at hmem <;>
      ( rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨qres, h0⟩, hq, hmem⟩ := hmem
        simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        obtain ⟨_, _, _, rfl⟩ := hq
        rcases qres with _ | (_ | ⟨i, mo'⟩)
        · supp_norm; exact le_rfl
        · supp_norm; exact le_rfl
        · supp_norm
          rcases mo' with _ | m
          · rcases rec_ with _ | r <;> (supp_norm; exact List.length_filter_le _ _)
          · supp_norm; exact List.length_filter_le _ _)
    · simp only [hext] at hmem
      rcases hrc : fs.receive rs hdr e with _ | ⟨rs', i, m⟩ <;> (supp_norm [hrc]; exact le_rfl)
  · supp_norm; exact le_rfl

theorem hooksFSC_agrees [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L B Δcka : ℕ) (mo : Mode) (j : ℕ)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
    (hPrngUp : prngUp = prng.up) (hFsInitS : fsInitSender = fs.initSender)
    (hFsInitR : fsInitReceiver = fs.initReceiver) (hFsSend : fsSend = fs.send)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqE : eqE = (· == ·))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hFsRecvB : ∀ rs hdr e,
      (fsReceive rs hdr e).map (fun (rs', i, m) => (rs', min i B, m)) = fs.receive rs hdr e) :
    HooksCAgrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      hsEnc (FSHBounded L) (HBoundedPost := FSHBoundedPost L) (VROk := fun _ => True)
      (withSmps hooksFSC L B Δcka mo j)
      (hooksFSL cka prng fs L Δcka mo j) where
  hBounded_post _ h := h.2.2
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P hHB hh _ _ :=
    fsStartSendC_eval cka prng fs hSend hPrngUp hFsInitS heqI
      hSampCCoins hSampI hSampK L Δcka mo j hE ctxE pE tE γE σE rE ρ h ctx P hHB hh
  startSend_bounded ctx P t γ σ r h hHB res hmem := by
    simpa [FSHBoundedPost, (fsStartSend_post cka prng fs Δcka mo j ctx P t γ σ r h res hmem).2.2.1] using hHB.2.2
  startRecv_eval hE ctxE pE tE γE σE tnE ρ h ctx P hHB hh _ _ :=
    fsStartRecvC_eval cka prng fs hRecv hPrngUp hFsInitR heqT heqI
      hSampK L Δcka mo j hE ctxE pE tE γE σE tnE ρ h ctx P hHB hh
  startRecv_bounded ctx P t γ σ Tn h hHB res hmem := by
    simpa [FSHBoundedPost, (fsStartRecv_post cka prng fs Δcka mo j ctx P t γ σ Tn h res hmem).2.2.1] using hHB.2.2
  startRecv_vrOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  fsSend_eval hE ctxE pE tE ssE hdrE mE pairE ρ h ctx P _ hh hctx hp :=
    fsFsSendC_eval cka prng fs hFsSend Δcka mo j hE ctxE pE tE ssE hdrE mE pairE ρ h ctx P hh hctx hp
  fsRecv_eval hE ctxE pE tE rsE hdrE eE recE ρ h ctx P rec_ hHB _ hh _ _ hrec :=
    fsFsRecvC_eval cka prng fs heqT heqE L B Δcka mo j hFsRecvB
      hE ctxE pE tE rsE hdrE eE recE ρ h ctx P rec_ hHB hh hrec
  fsRecv_bounded ctx P t rs hdr e rec_ h hHB res hmem :=
    (fsFsRecv_preserve cka prng fs Δcka mo j ctx P t rs hdr e rec_ h res hmem).2.2.trans hHB
  commit_eval hE _ _ _ newE ρ h _ _ _ new _ hh _ _ _ hnew := by
    simp [hooksFSC, fsCommitC, hooksFSL, hooksFS, hh, hnew, StateT.run_pure, Prod.map, Expr.eval]
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh _ _ hvp :=
    fsRevealC_eval cka prng fs L Δcka mo j hE ctxE pE vpE ρ h ctx P vp hh hvp

theorem hooksFSL_reveal_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (vp : VP1) (hvR : ∀ t, L ≤ t → vp.vR t = none) :
    (hooksFSL cka prng fs L Δcka mo j).reveal ctx P vp =
      (hooksFS cka prng fs Δcka mo j).reveal ctx P vp := by
  have hvR_eq : ∀ (rsExt : Option RS),
      (fun t => if t < L then unliftEntry (vp.vR t) rsExt else none) =
      (fun t => match vp.vR t with | some (some rs) => some rs | some none => rsExt | none => none) := by
    intro rsExt; funext t
    by_cases ht : t < L
    · simp [ht, unliftEntry]
    · simp [ht, hvR t (Nat.le_of_not_lt ht)]
  unfold hooksFSL hooksFS; dsimp only; simp only [hvR_eq]; rfl

@[simp] theorem vSend_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δcka : ℕ) (mo : Mode) (j : ℕ) :
    vSend (hooksFSL cka prng fs L Δcka mo j) = vSend (hooksFS cka prng fs Δcka mo j) := rfl

@[simp] theorem vRecv_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δcka : ℕ) (mo : Mode) (j : ℕ) :
    vRecv (hooksFSL cka prng fs L Δcka mo j) = vRecv (hooksFS cka prng fs Δcka mo j) := rfl

@[simp] theorem commitE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δcka : ℕ) (mo : Mode) (j : ℕ) :
    commitE (hooksFSL cka prng fs L Δcka mo j) = commitE (hooksFS cka prng fs Δcka mo j) := rfl

@[simp] theorem transmitE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δ qep : ℕ) (π : Policy) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    transmitE (hooksFSL cka prng fs L Δcka mo j) Δ qep π =
      transmitE (hooksFS cka prng fs Δcka mo j) Δ qep π := rfl

@[simp] theorem challE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δ qep : ℕ) (cfg : Config M) (π : Policy)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    challE (hooksFSL cka prng fs L Δcka mo j) Δ qep cfg π =
      challE (hooksFS cka prng fs Δcka mo j) Δ qep cfg π := rfl

@[simp] theorem deliverE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L maxSkip : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    deliverE (hooksFSL cka prng fs L Δcka mo j) maxSkip cfg =
      deliverE (hooksFS cka prng fs Δcka mo j) maxSkip cfg := rfl

@[simp] theorem injectE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δ qep : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    injectE (hooksFSL cka prng fs L Δcka mo j) Δ qep cfg =
      injectE (hooksFS cka prng fs Δcka mo j) Δ qep cfg := rfl

private theorem corrE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L : ℕ) (π : Policy) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : ES1) (P : Party) (hvR : ∀ t, L ≤ t → (es.g.st P).vR t = none) :
    (corrE (hooksFSL cka prng fs L Δcka mo j) π P).run es =
      (corrE (hooksFS cka prng fs Δcka mo j) π P).run es := by
  unfold corrE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp [hooksFSL_reveal_eq cka prng fs L Δcka mo j es.g P (es.g.st P) hvR]

theorem implE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (q : (SMSpec1).Domain)
    (hvR : ∀ P t, L ≤ t → (es.g.st P).vR t = none) :
    (implE (hooksFSL cka prng fs L Δcka mo j) Δ qep maxSkip cfg π (.inr q)).run es =
      (implE (hooksFS cka prng fs Δcka mo j) Δ qep maxSkip cfg π (.inr q)).run es := by
  rcases q with (((arg | arg) | arg) | arg) | P
  · exact congrArg (·.run es) (congrFun (transmitE_hooksFSL_eq cka prng fs L Δ qep π Δcka mo j) arg)
  · exact congrArg (·.run es) (congrFun (challE_hooksFSL_eq cka prng fs L Δ qep cfg π Δcka mo j) arg)
  · exact congrArg (·.run es) (congrFun (deliverE_hooksFSL_eq cka prng fs L maxSkip cfg Δcka mo j) arg)
  · exact congrArg (·.run es) (congrFun (injectE_hooksFSL_eq cka prng fs L Δ qep cfg Δcka mo j) arg)
  · exact corrE_hooksFSL_eq cka prng fs L π Δcka mo j es P (hvR P)

/-! ## Engine invariant and simulation agreement -/

/-- Combined engine and hook-state invariant for `redFS` across `q` remaining queries. -/
structure FSEngineInv (L B q : ℕ)
    (es : EState (VP Γ T RSt (Option SS) (Option RS)) M (Header T × E)
      (FSState T RSt K I SS RS E)) : Prop where
  sm : SMEngineInv L B q es.g
  table_le : es.h.table.length + q ≤ B + 1
  sessions_le : es.h.sessions.length + q ≤ B + 1
  fsTrans_le : es.h.fsTrans.length + q ≤ B
  tcur_le : ∀ P : Party, (es.g.st P).tcur + q ≤ B
  vR_none_of_gt : ∀ (P : Party) (t : ℕ), (es.g.st P).tcur < t → (es.g.st P).vR t = none

theorem FSEngineInv.mono {L B q q' : ℕ} {es : ES1}
    (hq : q' ≤ q) (h : FSEngineInv L B q es) : FSEngineInv L B q' es where
  sm := h.sm.mono hq
  table_le := by have := h.table_le; bound_solve
  sessions_le := by have := h.sessions_le; bound_solve
  fsTrans_le := by have := h.fsTrans_le; bound_solve
  tcur_le P := by have := h.tcur_le P; bound_solve
  vR_none_of_gt := h.vR_none_of_gt

theorem FSEngineInv.toFSHBounded {L B q : ℕ} {es : ES1}
    (h : FSEngineInv L B (q + 1) es) : FSHBounded L es.h :=
  ⟨by have := h.table_le; have := h.sm.b_succ_le; bound_solve,
   by have := h.sessions_le; have := h.sm.b_succ_le; bound_solve,
   by have := h.fsTrans_le; have := h.sm.b_succ_le; bound_solve⟩

theorem FSEngineInv.vR_none_of_le_L {L B q : ℕ} {es : ES1}
    (h : FSEngineInv L B q es) (P : Party) (t : ℕ) (ht : L ≤ t) : (es.g.st P).vR t = none :=
  h.vR_none_of_gt P t (by have := h.tcur_le P; have := h.sm.b_succ_le; bound_solve)

private theorem fsFsSend_post [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (h : FS1) (ctx : Ctx1) (P : Party) (t : ℕ) (ssv : Option SS) (hdr : Header T)
    (m : M) (pair : Option (M × M)) :
    ∀ res ∈ support (((hooksFS cka prng fs Δcka mo j).fsSend ctx P t ssv hdr m pair).run h),
      res.2.table = h.table ∧ res.2.sessions = h.sessions ∧
      res.2.fsTrans.length ≤ h.fsTrans.length + 1 ∧
      res.2.ext.map Prod.snd = h.ext.map Prod.snd := by
  intro res hmem; dsimp only [hooksFS] at hmem
  rcases ssv with _ | ss
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hext : h.ext with _ | ⟨ss, rs⟩
    · simp only [hext] at hmem
      have hTail : ∀ (h₁ : FS1),
          h₁.table = h.table → h₁.sessions = h.sessions →
          h₁.fsTrans = h.fsTrans → h₁.ext = none →
          res ∈ support ((do
            let e? ← match pair with
              | some (m₀, m₁) =>
                liftF (FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
              | none =>
                liftF (FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
            match e? with
            | none => pure none
            | some e =>
              modify fun s =>
                { s with fsCount := s.fsCount + 1, fsTrans := (s.fsCount + 1, hdr, e) :: s.fsTrans }
              pure (some (none, e)) : HM FSpec FS1 _).run h₁) →
          res.2.table = h.table ∧ res.2.sessions = h.sessions ∧
          res.2.fsTrans.length ≤ h.fsTrans.length + 1 ∧ res.2.ext.map Prod.snd = none := by
        intro h₁ ht hs htr he hm
        rcases pair with _ | ⟨m₀, m₁⟩ <;>
        ( rw [StateT.run_bind, mem_support_bind_iff] at hm
          obtain ⟨⟨e?, h0⟩, he0, hm⟩ := hm
          simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at he0
          obtain ⟨_, _, _, rfl⟩ := he0
          rcases e? with _ | _ <;>
            (supp_norm; exact ⟨ht, hs, by simp [htr], by simp [he]⟩))
      by_cases hc : (!ctx.safeCh (2 + Δcka) P && !h.fsSCorr) = true
      · simp only [hc, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨ans, h0⟩, ha, hmem⟩ := hmem
        simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
        obtain ⟨_, _, _, hh0⟩ := ha; subst h0
        rcases ans with _ | _
        · supp_norm; exact ⟨by bound_solve, by simp [hext]⟩
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
          exact hTail { h with fsSCorr := true } rfl rfl rfl hext hmem
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hmem
        exact hTail h rfl rfl rfl hext hmem
    · supp_norm [hext]; bound_solve
  · supp_norm; bound_solve

theorem fsReveal_preserve [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (h : FS1) (ctx : Ctx1) (P : Party) (vp : VP1) :
    ∀ res ∈ support (((hooksFS cka prng fs Δcka mo j).reveal ctx P vp).run h),
      res.2.table = h.table ∧ res.2.sessions = h.sessions ∧ res.2.fsTrans = h.fsTrans := by
  intro res hmem; simp only [hooksFS, pure_bind] at hmem
  rcases hvS : vp.vS with _ | (_ | ss) <;> simp only [hvS] at hmem
  on_goal 2 =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hext1 : h.ext with _ | ⟨_, _⟩ <;> simp only [hext1] at hmem
    on_goal 1 =>
      rw [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨ans, h0⟩, ha, hmem⟩ := hmem
      simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
      obtain ⟨_, _, _, hh0⟩ := ha; subst h0
      rcases ans with _ | ss'
      · supp_norm
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
        set h₁ : FS1 := { h with fsSCorr := true }
        have : h₁.table = h.table ∧ h₁.sessions = h.sessions ∧ h₁.fsTrans = h.fsTrans := ⟨rfl, rfl, rfl⟩
        rcases hvR : vp.vR mo.tStar with _ | (_ | rs) <;> simp only [hvR] at hmem
        · supp_norm; exact this
        · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
          rcases hext2 : h₁.ext with _ | ⟨_, _⟩ <;> simp only [hext2] at hmem
          · by_cases hauth : mo.auth = true
            · supp_norm [hauth]; exact this
            · simp only [hauth, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
              obtain ⟨⟨ans', h2⟩, ha', hmem⟩ := hmem
              simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha'
              obtain ⟨_, _, _, rfl⟩ := ha'
              rcases ans' with _ | ⟨_, _⟩ <;> (supp_norm; exact this)
          · supp_norm; exact this
        · supp_norm; exact this
  all_goals
    rcases hvR : vp.vR mo.tStar with _ | (_ | rs) <;> simp only [hvR] at hmem
    · supp_norm
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      rcases hext2 : h.ext with _ | ⟨_, _⟩ <;> simp only [hext2] at hmem
      · by_cases hauth : mo.auth = true
        · supp_norm [hauth]
        · simp only [hauth, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨ans', h2⟩, ha', hmem⟩ := hmem
          simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha'
          obtain ⟨_, _, _, rfl⟩ := ha'
          rcases ans' with _ | ⟨_, _⟩ <;> supp_norm
      · supp_norm
    · supp_norm

private theorem vSend_fs_preserve [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (s : VP1) (m : M) (pair : Option (M × M))
    (r : Option CCoins) (h : FS1) :
    ∀ res ∈ support ((vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans.length ≤ h.fsTrans.length + 1 ∧
      (∀ st' c, res.1 = some (st', c) → s.tcur ≤ st'.tcur ∧ st'.tcur ≤ s.tcur + 1 ∧ st'.vR = s.vR) := by
  intro ⟨vsRes, h'⟩ hmem
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hStep1 :
      h₁.table.length ≤ h.table.length + 1 ∧ h₁.sessions.length ≤ h.sessions.length + 1 ∧
      h₁.fsTrans = h.fsTrans ∧
      (∀ s₁, s₁? = some s₁ → s.tcur ≤ s₁.tcur ∧ s₁.tcur ≤ s.tcur + 1 ∧ s₁.vR = s.vR) := by
    unfold vSendStep1 at hmem1; split_ifs at hmem1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem1
      obtain ⟨⟨ssRes, h₁'⟩, hss, hmem1⟩ := hmem1
      have hP := fsStartSend_post cka prng fs Δcka mo j ctx P (s.tcur + 1) s.γ s.root r h _ hss
      rcases ssRes with _ | ⟨γ', T', σ', ss⟩
      · supp_norm; exact ⟨hP.1, hP.2.1, hP.2.2.1, fun _ => trivial⟩
      · supp_norm; exact ⟨hP.1, hP.2.1, hP.2.2.1, fun s₁ hs₁ => by subst hs₁; exact ⟨by bound_solve, le_rfl, rfl⟩⟩
    · supp_norm; exact ⟨by bound_solve, by bound_solve, fun s₁ hs₁ => by subst hs₁; exact ⟨le_rfl, by bound_solve, rfl⟩⟩
  rcases s₁? with _ | s₁
  · supp_norm; exact ⟨hStep1.1, hStep1.2.1, by rw [hStep1.2.2.1]; bound_solve, fun _ _ => trivial⟩
  · have hs₁ := hStep1.2.2.2 s₁ rfl
    rcases hvS : s₁.vS with _ | v
    · supp_norm [hvS]
      exact ⟨hStep1.1, hStep1.2.1, by rw [hStep1.2.2.1]; bound_solve,
        fun _ _ hEq => by rcases hEq with ⟨rfl, _⟩; exact hs₁⟩
    · simp only [hvS, StateT.run_bind, mem_support_bind_iff] at hmem2
      obtain ⟨⟨fsRes, h₂⟩, hfs, hmem2⟩ := hmem2
      have hP2 := fsFsSend_post cka prng fs Δcka mo j h₁ ctx P s₁.tcur v
        (s₁.tcur, s₁.curCkaMsg) m pair _ hfs
      rcases fsRes with _ | ⟨v', e⟩
      · supp_norm; exact ⟨hP2.1 ▸ hStep1.1, hP2.2.1 ▸ hStep1.2.1, hStep1.2.2.1 ▸ hP2.2.2.1, fun _ _ => trivial⟩
      · supp_norm; exact ⟨hP2.1 ▸ hStep1.1, hP2.2.1 ▸ hStep1.2.1, hStep1.2.2.1 ▸ hP2.2.2.1,
          fun _ _ hEq => by rcases hEq with ⟨rfl, _⟩; exact hs₁⟩

theorem vRecv_fs_preserve [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (s : VP1) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (h : FS1) (hvR : ∀ t, s.tcur < t → s.vR t = none) :
    ∀ res ∈ support ((vRecv (hooksFS cka prng fs Δcka mo j) ctx P s c rec).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧
      res.2.fsTrans.length ≤ h.fsTrans.length ∧
      (∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
        st'.tcur ≤ s.tcur + 1 ∧ (∀ t, st'.tcur < t → st'.vR t = none)) := by
  intro ⟨vrRes, h'⟩ hmem
  rw [vRecv_eq_bind] at hmem
  by_cases h1 : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · supp_norm [h1]; exact ⟨by bound_solve, by bound_solve, le_rfl, fun _ _ _ _ => trivial⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hmem
    have htle : c.1.1 ≤ s.tcur + 1 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; bound_solve
    rw [StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
    have hStep1 :
        h₁.table.length ≤ h.table.length + 1 ∧ h₁.sessions.length ≤ h.sessions.length + 1 ∧
        h₁.fsTrans = h.fsTrans ∧
        (∀ s₁, s₁? = some (some s₁) →
          c.1.1 ≤ s₁.tcur ∧ s₁.tcur ≤ s.tcur + 1 ∧ (∀ t, s₁.tcur < t → s₁.vR t = none)) := by
      unfold vRecvStep1 at hmem1
      by_cases h2 : c.1.1 = s.tcur + 1
      · simp only [h2, ↓reduceIte] at hmem1
        rcases hTn : c.1.2 with _ | Tn
        · supp_norm [hTn]; exact ⟨by bound_solve, by bound_solve, fun _ => trivial⟩
        · simp only [hTn, StateT.run_bind, mem_support_bind_iff] at hmem1
          obtain ⟨⟨srRes, h₁'⟩, hsr, hmem1⟩ := hmem1
          have hP := fsStartRecv_post cka prng fs Δcka mo j ctx P (s.tcur + 1) s.γ s.root Tn h _ hsr
          rcases srRes with _ | _ | ⟨γ', σ', rs⟩
          · supp_norm; exact ⟨hP.1, hP.2.1, hP.2.2.1, fun _ => trivial⟩
          · supp_norm; exact ⟨hP.1, hP.2.1, hP.2.2.1, fun _ => trivial⟩
          · supp_norm
            refine ⟨hP.1, hP.2.1, hP.2.2.1, fun s₁ hs₁ => ?_⟩
            subst hs₁; refine ⟨by bound_solve, le_rfl, fun t ht => ?_⟩
            dsimp only at ht ⊢; rw [Function.update_of_ne (by bound_solve)]; exact hvR t (by bound_solve)
      · simp only [h2, ↓reduceIte] at hmem1; supp_norm; exact ⟨by bound_solve, by bound_solve,
          fun s₁ hs₁ => by subst hs₁; exact ⟨by bound_solve, by bound_solve, hvR⟩⟩
    rcases s₁? with _ | _ | s₁
    · supp_norm; exact ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1 ▸ le_rfl, fun _ _ _ _ => trivial⟩
    · supp_norm; exact ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1 ▸ le_rfl, fun _ _ _ _ => trivial⟩
    · have hs₁ := hStep1.2.2.2 s₁ rfl
      rcases hvR1 : s₁.vR c.1.1 with _ | v
      · supp_norm [hvR1]; exact ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1 ▸ le_rfl, fun _ _ _ _ => trivial⟩
      · simp only [hvR1, StateT.run_bind, mem_support_bind_iff] at hmem2
        obtain ⟨⟨frRes, h₂⟩, hfr, hmem2⟩ := hmem2
        have hP2 := fsFsRecv_preserve cka prng fs Δcka mo j ctx P c.1.1 v c.1 c.2 rec h₁ _ hfr
        rcases frRes with _ | _ | ⟨v', i, m⟩
        · supp_norm; exact ⟨hP2.1 ▸ hStep1.1, hP2.2.1 ▸ hStep1.2.1, hStep1.2.2.1 ▸ hP2.2.2, fun _ _ _ _ => trivial⟩
        · supp_norm; exact ⟨hP2.1 ▸ hStep1.1, hP2.2.1 ▸ hStep1.2.1, hStep1.2.2.1 ▸ hP2.2.2, fun _ _ _ _ => trivial⟩
        · supp_norm
          refine ⟨hP2.1 ▸ hStep1.1, hP2.2.1 ▸ hStep1.2.1, hStep1.2.2.1 ▸ hP2.2.2, fun st' t' i' m' hEq => ?_⟩
          rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨hs₁.2.1, fun t ht => ?_⟩
          dsimp only; rw [Function.update_of_ne (by bound_solve)]; exact hs₁.2.2 t ht

theorem epMgmt_st_eq {St Msg C : Type} {Δ qep : ℕ} {s s₁ : SM.GameState St Msg C}
    {P : Party} {bad : Bool} (h : s.epMgmt Δ qep P bad = some s₁) : s₁.st = s.st := by
  unfold SM.GameState.epMgmt at h
  split_ifs at h with h1 h2 h3 <;> try (cases h; rfl)

theorem commitE_fs_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : ES1) (s : Ctx1) (P : Party) (old new : VP1) (pos : Pos) :
    (commitE (hooksFS cka prng fs Δcka mo j) s P old new pos).run es =
      pure (some { s.accept P new pos with st := Function.update (s.accept P new pos).st P new }, es) := by
  unfold commitE; simp only [pure_bind, run_liftH_bind, hooksFS, StateT.run_pure]

theorem FSEngineInv.step_same_st {L B q : ℕ} {es es' : ES1}
    (hInv : FSEngineInv L B (q + 1) es) (hSm : SMEngineInv L B q es'.g)
    (ht : es'.h.table.length ≤ es.h.table.length + 1)
    (hs : es'.h.sessions.length ≤ es.h.sessions.length + 1)
    (hfs : es'.h.fsTrans.length ≤ es.h.fsTrans.length + 1)
    (hst : es'.g.st = es.g.st) : FSEngineInv L B q es' := by
  have hQ := hInv.mono (Nat.le_succ q)
  refine ⟨hSm, by have := hInv.table_le; bound_solve, by have := hInv.sessions_le; bound_solve,
    by have := hInv.fsTrans_le; bound_solve, fun Q => by rw [hst]; exact hQ.tcur_le Q,
    fun Q t hlt => by rw [hst] at hlt ⊢; exact hQ.vR_none_of_gt Q t hlt⟩

private theorem FSEngineInv.step_upd_st {L B q : ℕ} {P : Party} {st' : VP1} {es es' : ES1}
    (hInv : FSEngineInv L B (q + 1) es) (hSm : SMEngineInv L B q es'.g)
    (ht : es'.h.table.length ≤ es.h.table.length + 1)
    (hs : es'.h.sessions.length ≤ es.h.sessions.length + 1)
    (hfs : es'.h.fsTrans.length ≤ es.h.fsTrans.length + 1)
    (hst : es'.g.st = Function.update es.g.st P st')
    (htcur : st'.tcur ≤ (es.g.st P).tcur + 1)
    (hvR : ∀ t, st'.tcur < t → st'.vR t = none) : FSEngineInv L B q es' := by
  have hQ := hInv.mono (Nat.le_succ q)
  refine ⟨hSm, by have := hInv.table_le; bound_solve, by have := hInv.sessions_le; bound_solve,
    by have := hInv.fsTrans_le; bound_solve, fun Q => ?_, fun Q t hlt => ?_⟩
  · rw [hst]; by_cases hQP : Q = P
    · subst hQP; rw [Function.update_self]; have := hInv.tcur_le Q; bound_solve
    · rw [Function.update_of_ne hQP]; exact hQ.tcur_le Q
  · rw [hst] at hlt ⊢; by_cases hQP : Q = P
    · subst hQP; rw [Function.update_self] at hlt ⊢; exact hvR t hlt
    · rw [Function.update_of_ne hQP] at hlt ⊢; exact hQ.vR_none_of_gt Q t hlt

private theorem vSend_post_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q : ℕ} (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : ES1) (s₁ : Ctx1) (P : Party) (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (hInv : FSEngineInv L B (q + 1) es) (hSt₁ : s₁.st = es.g.st)
    {es' : ES1} (hSm : SMEngineInv L B q es'.g) {vsRes : Option (VP1 × (Header T × E))} {h' : FS1}
    (hvs : (vsRes, h') ∈ support ((vSend (hooksFS cka prng fs Δcka mo j) s₁ P (s₁.st P) m pair r).run es.h))
    (hPost : (vsRes = none ∧ es'.g.st = es.g.st ∧ es'.h = h') ∨
      ∃ st' c, vsRes = some (st', c) ∧ es'.g.st = Function.update es.g.st P st' ∧ es'.h = h') :
    FSEngineInv L B q es' := by
  have hP := vSend_fs_preserve cka prng fs Δcka mo j s₁ P (s₁.st P) m pair r es.h _ hvs
  rcases hPost with ⟨_, hst, hh⟩ | ⟨st', c, hEq, hst, hh⟩
  · exact hInv.step_same_st hSm (hh ▸ hP.1) (hh ▸ hP.2.1) (hh ▸ hP.2.2.1) hst
  · have hst' := hP.2.2.2 st' c hEq; rw [hSt₁] at hst'
    exact hInv.step_upd_st hSm (hh ▸ hP.1) (hh ▸ hP.2.1) (hh ▸ hP.2.2.1) hst hst'.2.1
      (fun t ht => by rw [hst'.2.2]; exact hInv.vR_none_of_gt P t (Nat.lt_of_le_of_lt hst'.1 ht))

theorem transmitE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q Δ qep : ℕ} (π : Policy)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (arg : Party × M × Option CCoins)
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((transmitE (hooksFS cka prng fs Δcka mo j) Δ qep π arg).run es),
      FSEngineInv L B q res.2 := by
  rcases arg with ⟨P, m, r⟩; intro ⟨out, es'⟩ hmem
  have hSm := transmitE_inv (hooksFS cka prng fs Δcka mo j) π es (P, m, r) hInv.sm _ hmem
  unfold transmitE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · supp_norm [hab]; exact hInv.mono (Nat.le_succ q)
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · supp_norm [hep]; exact hInv.mono (Nat.le_succ q)
    · simp only [hep] at hmem
      by_cases hdoom : π.leakDoom es.g s₁
      · supp_norm [hdoom]
        exact hInv.step_same_st hSm (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) rfl
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
        refine vSend_post_fs_inv cka prng fs Δcka mo j es s₁ P m none r hInv (epMgmt_st_eq hep) hSm hvs ?_
        rcases vsRes with _ | ⟨st', c⟩
        · supp_norm; exact Or.inl trivial
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩
          exact Or.inr ⟨st', c, rfl, by simp [SM.GameState.record, epMgmt_st_eq hep], rfl⟩

theorem challE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q Δ qep : ℕ} (cfg : Config M) (π : Policy)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (arg : Party × M × M × Option CCoins)
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((challE (hooksFS cka prng fs Δcka mo j) Δ qep cfg π arg).run es),
      FSEngineInv L B q res.2 := by
  rcases arg with ⟨P, m₀, m₁, r⟩; intro ⟨out, es'⟩ hmem
  have hSm := challE_inv (hooksFS cka prng fs Δcka mo j) cfg π es (P, m₀, m₁, r) hInv.sm _ hmem
  unfold challE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · supp_norm [hab]; exact hInv.mono (Nat.le_succ q)
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · supp_norm [hep]; exact hInv.mono (Nat.le_succ q)
    · simp only [hep] at hmem
      by_cases hch : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P)))
      · supp_norm [hch]; exact hInv.mono (Nat.le_succ q)
      · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hmem
        by_cases hdoom : π.leakDoom es.g s₁
        · supp_norm [hdoom]
          exact hInv.step_same_st hSm (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) rfl
        · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
          refine vSend_post_fs_inv cka prng fs Δcka mo j es s₁ P
            ((cfg.challMsg (s₁.epoch P)).getD (if es.g.b then m₁ else m₀))
            (some (m₀, m₁)) r hInv (epMgmt_st_eq hep) hSm hvs ?_
          rcases vsRes with _ | ⟨st', c⟩
          · supp_norm; exact Or.inl trivial
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩
            exact Or.inr ⟨st', c, rfl, by simp [SM.GameState.record, epMgmt_st_eq hep], rfl⟩

theorem deliverE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q maxSkip : ℕ} (cfg : Config M)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (arg : Party × (Header T × E))
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((deliverE (hooksFS cka prng fs Δcka mo j) maxSkip cfg arg).run es),
      FSEngineInv L B q res.2 := by
  rcases arg with ⟨P, c⟩; intro ⟨out, es'⟩ hmem
  have hSm := deliverE_inv (hooksFS cka prng fs Δcka mo j) cfg es (P, c) hInv.sm _ hmem
  unfold deliverE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · supp_norm [hab]; exact hInv.mono (Nat.le_succ q)
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases htr : es.g.inTransit P.other c with _ | r
    · supp_norm [htr]; exact hInv.mono (Nat.le_succ q)
    · simp only [htr, run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
      have hP := vRecv_fs_preserve cka prng fs Δcka mo j es.g P (es.g.st P) c (some r) es.h
        (hInv.vR_none_of_gt P) _ hvr
      have hfs : h'.fsTrans.length ≤ es.h.fsTrans.length + 1 := hP.2.2.1.trans (Nat.le_succ _)
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · supp_norm; exact hInv.step_same_st hSm hP.1 hP.2.1 hfs rfl
      · split_ifs at hmem <;> (supp_norm; exact hInv.step_same_st hSm hP.1 hP.2.1 hfs rfl)
      · supp_norm [commitE_fs_eq]
        have hst' := hP.2.2.2 st' t' i' m' ⟨rfl, rfl, rfl, rfl⟩
        exact hInv.step_upd_st hSm hP.1 hP.2.1 hfs
          (by split_ifs <;> simp [SM.GameState.accept, SM.GameState.delete]) hst'.1 hst'.2

theorem injectE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q Δ qep : ℕ} (cfg : Config M)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (arg : Party × (Header T × E))
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((injectE (hooksFS cka prng fs Δcka mo j) Δ qep cfg arg).run es),
      FSEngineInv L B q res.2 := by
  rcases arg with ⟨P, c⟩; intro ⟨out, es'⟩ hmem
  have hSm := injectE_inv (hooksFS cka prng fs Δcka mo j) cfg es (P, c) hInv.sm _ hmem
  unfold injectE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ))
  · supp_norm [href]; exact hInv.mono (Nat.le_succ q)
  · simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
    have hP := vRecv_fs_preserve cka prng fs Δcka mo j es.g P (es.g.st P) c none es.h
      (hInv.vR_none_of_gt P) _ hvr
    have hfs : h'.fsTrans.length ≤ es.h.fsTrans.length + 1 := hP.2.2.1.trans (Nat.le_succ _)
    rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
    · supp_norm; exact hInv.step_same_st hSm hP.1 hP.2.1 hfs rfl
    · supp_norm; exact hInv.step_same_st hSm hP.1 hP.2.1 hfs rfl
    · by_cases hqep : qep + 1 < t'
      · supp_norm [hqep]; exact hInv.step_same_st hSm hP.1 hP.2.1 hfs rfl
      · simp only [hqep, ↓reduceIte] at hmem
        by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩
        · supp_norm [htriv, commitE_fs_eq]
          have hst' := hP.2.2.2 st' t' i' m' ⟨rfl, rfl, rfl, rfl⟩
          exact hInv.step_upd_st hSm hP.1 hP.2.1 hfs
            (by simp [SM.GameState.accept, SM.GameState.delete]) hst'.1 hst'.2
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
          split_ifs at hmem <;> (supp_norm; exact hInv.step_same_st hSm hP.1 hP.2.1 hfs rfl)

private theorem corrE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q : ℕ} (π : Policy)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (P : Party) (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((corrE (hooksFS cka prng fs Δcka mo j) π P).run es),
      FSEngineInv L B q res.2 := by
  intro ⟨out, es'⟩ hmem
  have hSm := corrE_inv (hooksFS cka prng fs Δcka mo j) π es P hInv.sm _ hmem
  unfold corrE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
  · supp_norm [href]; exact hInv.mono (Nat.le_succ q)
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P)
    · supp_norm [hdoom]; exact hInv.step_same_st hSm (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) rfl
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, hrev, hmem⟩ := hmem
      have hP := fsReveal_preserve cka prng fs Δcka mo j es.h es.g P (es.g.st P) _ hrev
      rcases revRes with _ | st <;>
        (supp_norm
         exact hInv.step_same_st hSm (hP.1 ▸ Nat.le_succ _) (hP.2.1 ▸ Nat.le_succ _)
           (hP.2.2 ▸ Nat.le_succ _) rfl)

theorem implE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) {L B q Δ qep maxSkip : ℕ} (cfg : Config M) (π : Policy)
    (Δcka : ℕ) (mo : Mode) (j : ℕ) (es : ES1) (t : (SMSpec1).Domain)
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support ((implE (hooksFS cka prng fs Δcka mo j) Δ qep maxSkip cfg π (.inr t)).run es),
      FSEngineInv L B q res.2 := by
  rcases t with (((arg | arg) | arg) | arg) | P
  · exact transmitE_fs_inv cka prng fs π Δcka mo j es arg hInv
  · exact challE_fs_inv cka prng fs cfg π Δcka mo j es arg hInv
  · exact deliverE_fs_inv cka prng fs cfg Δcka mo j es arg hInv
  · exact injectE_fs_inv cka prng fs cfg Δcka mo j es arg hInv
  · exact corrE_fs_inv cka prng fs π Δcka mo j es P hInv

/-- Generic multi-step simulation agreement for `handlerImpl` over any game oracle `G`. -/
theorem simulateQ_handlerImpl_eval_generic
    {S' : Sig} {O' : Ops S'} {ιG ιT : Type} {G : OracleSpec ιG} {T_tgt : OracleSpec ιT}
    {I' : Iface S' T_tgt} {C : GameCodec S' G} {stT : Ty S'} {St : Type}
    (encSt : St → stT.denote) (Inv : ℕ → St → Prop) (hMono : ∀ {q s}, Inv q s → Inv 0 s)
    (handleComp : Comp O' I' [stT, C.Q] (.prod C.R stT))
    (impl : QueryImpl (unifSpec + G) (StateT St (OracleComp T_tgt)))
    (hCoinR : ∀ n s, (impl (.inl n)).run s = (fun u => (u, s)) <$> I'.fwdU n)
    (hStepEval : ∀ m s t, Inv (m + 1) s →
      ((fun p => (C.rdec t p.1, p.2)) <$>
        handleComp.eval (.cons (encSt s) (.cons (C.qenc t) .nil))) =
      Prod.map id encSt <$> (impl (.inr t)).run s)
    (hStepInv : ∀ m s t u s₁, Inv (m + 1) s →
      (u, s₁) ∈ support ((impl (.inr t)).run s) → Inv m s₁) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + G) α} {qAdv : ℕ},
      oa.IsQueryBoundP (isGameQuery (G := G)) qAdv →
      ∀ s, Inv qAdv s →
        (simulateQ (handlerImpl (C := C) handleComp) oa).run (encSt s) =
          (Prod.map id encSt <$> (simulateQ impl oa).run s) ∧
        ∀ res ∈ support ((simulateQ impl oa).run s), Inv 0 res.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro qAdv _ s hInv
    exact ⟨by simp [simulateQ_pure, Prod.map], fun res hmem => by supp_norm; exact hMono hInv⟩
  | query_bind q mx ih =>
    intro qAdv hq s hInv
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    cases q with
    | inl n =>
      have hCoinL : ((handlerImpl (C := C) handleComp) (.inl n)).run (encSt s) =
          (fun u => (u, encSt s)) <$> I'.fwdU n := by
        simp [handlerImpl, StateT.run_lift, map_eq_bind_pure_comp]
      change ((((handlerImpl (C := C) handleComp) (.inl n)).run (encSt s)) >>= _) = _ ∧ _
      rw [hCoinL, hCoinR n s, bind_map_left, bind_map_left, map_bind]
      refine ⟨bind_congr fun u => (ih u (hq.2 u) s hInv).1, fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem; obtain ⟨u, _, hmem⟩ := hmem
      exact (ih u (hq.2 u) s hInv).2 res hmem
    | inr t =>
      have hpos : 0 < qAdv := hq.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by bound_solve⟩
      have hqm : ∀ u, (mx u).IsQueryBoundP (isGameQuery (G := G)) m :=
        fun u => by simpa [isGameQuery] using hq.2 u
      have hStep : ((handlerImpl (C := C) handleComp) (.inr t)).run (encSt s) =
          Prod.map id encSt <$> (impl (.inr t)).run s := by
        simpa only [handlerImpl, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_def]
          using hStepEval m s t hInv
      change ((((handlerImpl (C := C) handleComp) (.inr t)).run (encSt s)) >>= _) = _ ∧ _
      rw [hStep, bind_map_left, map_bind]
      refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, s₁⟩ hmem =>
        (ih u (hqm u) s₁ (hStepInv m s t u s₁ hInv hmem)).1, fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem; obtain ⟨⟨u, s₁⟩, hmem₁, hmem₂⟩ := hmem
      exact (ih u (hqm u) s₁ (hStepInv m s t u s₁ hInv hmem₁)).2 res hmem₂

/-! ## Costed single-session FS-AEAD reductions -/

@[expose] def initFSRaw [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (mo : Mode) (j : ℕ) (b : Bool) :
    TComp (FSAEAD.spec SS RS (Header T) M E)
      (EState (VP Γ T RSt (Option SS) (Option RS)) M (Header T × E)
        (FSState T RSt K I SS RS E)) := do
  let kr ← sampleT KR
  let kc ← sampleT KC
  let ((σ, k, sid), h₁) ←
    (rootFS (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
      prng mo 0 lam (prng.init kr)).run {}
  let (ext, h₂) ←
    (extOf (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) j sid).run h₁
  let pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ
    (if ext then none else some (fs.initSender k))
    (if ext then none else some (fs.initReceiver k))
  return {
    g := { st := fun | .A => pAB.1 | .B => pAB.2, b := b }
    h := h₂ }

@[expose] def initFSEStateC (L : ℕ) (mo : Mode) (j : ℕ) {Γ'} (bE : Expr OO Γ' .bool) :
    Comp OO II Γ' esTyFS :=
  rdsl do
    b0 ← return bE
    kr ← sample (O := OO) (I := II) CKASamp.kr ()
    kc ← sample (O := OO) (I := II) CKASamp.kc ()
    ((σ, kVal, sid), h1) ←
      rootFSC L mo fsHsEmptyE 0
        (Expr.op (O := OO) CKAOp.lamI ())
        (Expr.op (O := OO) CKAOp.prngInit kr)
    let extP := extOfE L j h1 sid
    let ext := extP.1
    let h2 := extP.2
    let pAB := mkPartiesE
      (Expr.op (O := OO) CKAOp.ckaInitA kc)
      (Expr.op (O := OO) CKAOp.ckaInitB kc)
      σ
      (if ext then none else some (Expr.op (O := OO) CKAOp.fsInitSender kVal))
      (if ext then none else some (Expr.op (O := OO) CKAOp.fsInitReceiver kVal))
    return (esMk (cGsInitE (vpT := vpTyFS) pAB.1 pAB.2 b0) h2 false)


theorem initFSEStateC_eval [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hPrngInit : prngInit = prng.init) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (heqI : eqI = (· == ·))
    (hSampKR : sampKR = ($ᵗ KR : ProbComp KR)) (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) (mo : Mode) (j : ℕ) {Γ'} (bE : Ex Γ' .bool) (ρ : Env Γ') :
    (withSmps initFSEStateC L mo j bE).eval ρ =
      esEnc vpEnc hsEnc <$> initFSRaw cka prng fs lam mo j (bE.eval ρ) := by
  unfold initFSEStateC initFSRaw; rw [eval_bind_ret]
  set b : Bool := bE.eval ρ
  set ρ₁ := Env.cons (t := (.bool : Ty S)) b ρ
  rw [eval_bind, sample_fs_eval CKASamp.kr hSampKR, map_bind]
  refine bind_congr fun kr => ?_
  set ρ₂ := Env.cons (t := (.base CKASort.kr : Ty S)) kr ρ₁
  rw [eval_bind, sample_fs_eval CKASamp.kc hSampKC, map_bind]
  refine bind_congr fun kc => ?_
  set ρ₃ := Env.cons (t := (.base CKASort.kc : Ty S)) kc ρ₂
  have hRoot := rootFSC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    prng hPrngUp heqI hSampI hSampK L mo (fsHsEmptyE (O' := OO)) (.nat 0)
    (opE CKAOp.lamI .unit) (opE CKAOp.prngInit .v1)
    ρ₃ ({} : FS1) rfl (Nat.zero_le L)
  rw [show (opE CKAOp.prngInit .v1).eval ρ₃ = prng.init kr by
    simp [ρ₃, ρ₂, hPrngInit, Expr.eval, Expr.v1]] at hRoot
  change _ = Prod.map id hsEnc <$> (rootFS prng mo 0 lam (prng.init kr)).run {} ∧ _ at hRoot
  rw [eval_bind, hRoot.1, bind_map_left, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨σ, k, sid⟩, h₁⟩ hmemR => ?_
  have hSesL₁ : h₁.sessions.length ≤ L := by
    have := (hRoot.2 ((σ, k, sid), h₁) hmemR).2.1; dsimp only at this; rw [this]; exact Nat.zero_le L
  set ρ₄ := Env.cons (t := .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsTy) ((σ, (k, sid)), hsEnc h₁) ρ₃
  set extE0 : Ex _ (.prod .bool hsTy) := extOfE L j (.snd .v0) (.snd (.snd (.fst .v0)))
  have hExt := extOfE_eval_pair heqI L j (.snd (O := OO) .v0) (.snd (.snd (.fst .v0))) ρ₄ h₁ rfl hSesL₁
  change (extOf j sid).run h₁ = _ ∧ _ at hExt
  rcases hExtPair : extE0.eval ρ₄ with ⟨ext, h₂_enc⟩
  rw [show (extOfE L j (.snd (O := OO) .v0) (.snd (.snd (.fst .v0)))).eval ρ₄ = (ext, h₂_enc)
    from hExtPair] at hExt
  dsimp only; rw [hExt.1]; simp only [pure_bind, map_pure]
  change (Comp.ret _).eval ρ₄ = _; rw [eval_ret]
  set ssBE : Ex _ (.opt (.base .ss)) :=
    .ite (.fst extE0) .none (.some (opE CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
  set rsAE : Ex _ (.opt (.base .rs)) :=
    .ite (.fst extE0) .none (.some (opE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0)))))
  set pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ
    (if ext then none else some (fs.initSender k)) (if ext then none else some (fs.initReceiver k))
  set mkPE := mkPartiesE (O' := OO) (γvT := .base .γ) (svT := .base .sig)
    (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs))
    (opE CKAOp.ckaInitA .v1) (opE CKAOp.ckaInitB .v1)
    (.fst (.fst .v0)) ssBE rsAE
  have hMkP' : mkPE.eval ρ₄ = (vpEnc pAB.1, vpEnc pAB.2) := by
    rw [mkPartiesE_eval]
    simp [hExtPair, ρ₄, ρ₃, ρ₂, ρ₁, hInitA, hInitB, hFsInitS, hFsInitR, ssBE, rsAE,
      pAB, fsVpEnc, Prod.map, Expr.eval, Expr.v0, Expr.v1]
  have hGs := cGsInitE_eval vpEnc (O' := OO) (.fst mkPE) (.snd mkPE) .v3 ρ₄ pAB.1 pAB.2
    (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
  have hh2 : (Expr.snd extE0).eval ρ₄ = hsEnc (hsDec h₂_enc) := by rw [snd_eval, hExtPair]; exact hExt.2.1
  simp only [esMk, pair_eval, hGs, hh2]; rfl

theorem initFSRaw_inv [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (j : ℕ) (b : Bool)
    {L B qAdv : ℕ} (hqB : qAdv ≤ B) (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    ∀ es₀ ∈ support (initFSRaw cka prng fs lam mo j b),
      FSEngineInv L B qAdv es₀ ∧ es₀.g.b = b := by
  intro es₀ hmem; unfold initFSRaw at hmem; supp_norm
  obtain ⟨hT1, hS1, hTr1, _⟩ := rootFS_post prng mo 0 lam _ {} _ ‹_ ∈ support ((rootFS prng mo 0 lam _).run {})›
  obtain ⟨hT2, hS2, hTr2, _⟩ := extOf_post j _ _ _ ‹_ ∈ support ((extOf j _).run _)›
  refine ⟨(SMEngineInv.init _ b hB1 hBB).mono hqB,
    by dsimp only at hT1 hT2 ⊢; rw [hT2]; change _ ≤ 0 + 1 at hT1; bound_solve,
    by dsimp only at hS1 hS2 ⊢; rw [hS1] at hS2; change _ ≤ 0 + 1 at hS2; bound_solve,
    by dsimp only at hTr1 hTr2 ⊢; rw [hTr2, hTr1]; simp [hqB],
    fun P => by cases P <;> simpa [mkParties] using hqB,
    fun P t ht => by cases P <;> (simp only [mkParties] at ht ⊢; try simp [Nat.ne_of_gt ht])⟩

/-- Costed `redFSAuth` reduction (ACD19 Lemma 11) over `prngOps`, `fsaeadHeaderAdIface`, and `prngSMCodec`. -/
@[expose] def redFSAuthProg (L B Δcka qep maxSkip : ℕ) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_] do
    es ← initFSEStateC L (raw ⟨true, tL, t⟩) j false
    return ((), es)
  handle := rdsl [es, q] do
    implEC (raw (hooksFSC L B Δcka ⟨true, tL, t⟩ j)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) es q
  finish := rdsl [_, _] do
    sample (O := OO) (I := II) CKASamp.bit ()

/-- Costed `redFSPriv` reduction (ACD19 Lemma 15) over `prngOps`, `fsaeadHeaderAdIface`, and `prngSMCodec`. -/
@[expose] def redFSPrivProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_] do
    es ← initFSEStateC L (raw ⟨false, tL, t⟩) (raw 0) false
    return ((), es)
  handle := rdsl [es, q] do
    implEC (raw (hooksFSC L B Δcka ⟨false, tL, t⟩ 0)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨false, tL, t⟩)) (raw (⟨false, tL, t⟩ : Mode).policy) es q
  finish := rdsl [es, guess] do
    if privValidE L (raw (2 + Δcka)) (raw (⟨false, tL, t⟩ : Mode).policy) es then
      return guess
    else
      sample (O := OO) (I := II) CKASamp.bit ()

/-- Coin-guessing variant of `redFSPrivProg`. -/
@[expose] def redFSPrivCoinProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_] do
    es ← initFSEStateC L (raw ⟨false, tL, t⟩) (raw 0) false
    return ((), es)
  handle := rdsl [es, q] do
    implEC (raw (hooksFSC L B Δcka ⟨false, tL, t⟩ 0)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨false, tL, t⟩)) (raw (⟨false, tL, t⟩ : Mode).policy) es q
  finish := rdsl [_, _] do
    sample (O := OO) (I := II) CKASamp.bit ()

/-- Unified `tL`-free privacy policy at challenge epoch `t`. -/
@[expose] def redFsPolUni (Δcka t : ℕ) : Policy :=
  ⟨false, if 2 + Δcka ≤ t then some (t - (2 + Δcka)) else none, t⟩

@[expose] def implUniEC (L B Δcka qep maxSkip t : ℕ) {Γ'}
    (es : Expr OO Γ' esTyFS)
    (q : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    Comp OO II Γ' (.prod (ckaSMR KC Γ CCoins T I KR RSt K SS RS M E) esTyFS) :=
  implEC (hooksFSC L B Δcka ⟨false, none, t⟩ 0) L (2 + Δcka) qep maxSkip
    (modeCfgEC OO ⟨false, none, t⟩) (redFsPolUni Δcka t) es q

@[expose] def privValidUniE (L Δ t : ℕ) {Γ'} (esE : Expr OO Γ' esTyFS) : Expr OO Γ' .bool :=
  rdslExpr =>
    letE (raw esE) fun es0 =>
      !(esAbort es0) && validGuessE (raw Δ) (cCanonE (raw L) (nat t) (esG es0)) (nat t)

/-- Stage-2 `tL`-free `redFSPriv` reduction at challenge epoch `t`. -/
@[expose] def redFSPrivUniProg (L B Δcka qep maxSkip : ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_] do
    es ← initFSEStateC L (raw ⟨false, none, t⟩) (raw 0) false
    return ((), es)
  handle := rdsl [es, q] do
    implUniEC L B Δcka qep maxSkip t es q
  finish := rdsl [es, guess] do
    if privValidUniE (raw L) (raw (2 + Δcka)) (raw t) es then
      return guess
    else
      sample (O := OO) (I := II) CKASamp.bit ()

/-- Coin-guessing variant of `redFSPrivUniProg`. -/
@[expose] def redFSPrivUniCoinProg (L B Δcka qep maxSkip : ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_] do
    es ← initFSEStateC L (raw ⟨false, none, t⟩) (raw 0) false
    return ((), es)
  handle := rdsl [es, q] do
    implUniEC L B Δcka qep maxSkip t es q
  finish := rdsl [_, _] do
    sample (O := OO) (I := II) CKASamp.bit ()

/-- Wraps an `FSAEADScheme` by clamping `receive`'s output message index to `B`. -/
@[expose] def fsClamp (B : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) :
    FSAEADScheme K SS RS (Header T) M E :=
  { fs with
    receive := fun rs hdr e =>
      (fs.receive rs hdr e).map fun (rs', i, m) => (rs', min i B, m) }


theorem sampleBit_eval {Γ'} (ρ' : Env Γ') :
    (@Comp.sample _ _ _ OO II _ CKASamp.bit .unit).eval ρ' =
      (sampleT Bool : TComp FSpec Bool) :=
  sample_fs_eval CKASamp.bit rfl ρ'

/-! ## Static query bounds -/

/-- Decryption query weight on `FSHdrTag`: `1` on `.dl` and `.ij`, `0` on all other tags. -/
@[expose] def fsHdrDecWt : FSHdrTag → ℕ
  | .dl | .ij => 1
  | .tr | .ch | .cs | .cr => 0


@[simp] theorem lookupFC_queries (L : ℕ) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ikE : Ex Γ' (.base .i)) :
    (withSmps lookupFC L hE ikE).queries w (fun _ => 0) = 0 := by
  simp [lookupFC, Comp.queries]

@[simp] theorem rootFSC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig)) :
    (withSmps rootFSC L mo hE tE ikE σE).queries w (fun _ => 0) = 0 := by
  simp [rootFSC, Comp.queries]

@[simp] theorem fsStartSendC_queries (L : ℕ) (mo : Mode) (j : ℕ) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig))
    (rE : Ex Γ' (.opt (.base .ccoins))) :
    (withSmps fsStartSendC L mo j hE ctxE pE tE γE σE rE).queries w (fun _ => 0) = 0 := by
  simp [fsStartSendC, Comp.queries]

@[simp] theorem fsStartRecvC_queries (L : ℕ) (mo : Mode) (j : ℕ) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig))
    (tnE : Ex Γ' (.base .t)) :
    (withSmps fsStartRecvC L mo j hE ctxE pE tE γE σE tnE).queries w (fun _ => 0) = 0 := by
  simp [fsStartRecvC, Comp.queries]

@[simp] theorem fsFsSendC_queries (Δcka : ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (ssvE : Ex Γ' (.opt (.base .ss))) (hdrE : Ex Γ' hdrTy)
    (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps fsFsSendC Δcka hE ctxE pE tE ssvE hdrE mE pairE).queries
      (fun _ => 1) (fun _ => 0) = 2 := by
  simp [fsFsSendC, Comp.queries]

@[simp] theorem fsFsSendC_decQueries (Δcka : ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (ssvE : Ex Γ' (.opt (.base .ss))) (hdrE : Ex Γ' hdrTy)
    (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps fsFsSendC Δcka hE ctxE pE tE ssvE hdrE mE pairE).queries
      fsHdrDecWt (fun _ => 0) = 0 := by
  simp [fsFsSendC, fsHdrDecWt, Comp.queries]

@[simp] theorem fsFsRecvC_queries (L B : ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (rsvE : Ex Γ' (.opt (.base .rs))) (hdrE : Ex Γ' hdrTy)
    (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [fsFsRecvC, Comp.queries]

@[simp] theorem fsFsRecvC_decQueries (L B : ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (rsvE : Ex Γ' (.opt (.base .rs))) (hdrE : Ex Γ' hdrTy)
    (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE).queries
      fsHdrDecWt (fun _ => 0) = 1 := by
  simp [fsFsRecvC, fsHdrDecWt, Comp.queries]

@[simp] theorem fsCommitC_queries (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (oldE newE : Ex Γ' vpTyFS) :
    (withSmps fsCommitC hE ctxE pE oldE newE).queries w (fun _ => 0) = 0 := by
  simp [fsCommitC, Comp.queries]

@[simp] theorem fsRevealC_queries (L : ℕ) (mo : Mode) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (vpE : Ex Γ' vpTyFS) :
    (withSmps fsRevealC L mo hE ctxE pE vpE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [fsRevealC, Comp.queries]

@[simp] theorem fsRevealC_decQueries (L : ℕ) (mo : Mode) {Γ'}
    (hE : Ex Γ' hsTy) (ctxE : Ex Γ' (cGsTy vpTyFS)) (pE : Ex Γ' .bool)
    (vpE : Ex Γ' vpTyFS) :
    (withSmps fsRevealC L mo hE ctxE pE vpE).queries fsHdrDecWt (fun _ => 0) = 0 := by
  simp [fsRevealC, fsHdrDecWt, Comp.queries]

@[simp] theorem implEC_hooksFSC_queries (L B Δcka qep maxSkip : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (es : Ex Γ' esTyFS) (q : Ex Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implEC (withSmps hooksFSC L B Δcka mo j) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo) mo.policy es q).queries
      (fun _ => 1) (fun _ => 0) = 2 := by
  simp [implEC, transmitEC, challEC, deliverEC, injectEC, corrEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]

@[simp] theorem implEC_hooksFSC_decQueries (L B Δcka qep maxSkip : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (es : Ex Γ' esTyFS) (q : Ex Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implEC (withSmps hooksFSC L B Δcka mo j) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo) mo.policy es q).queries
      fsHdrDecWt (fun _ => 0) = 1 := by
  simp [implEC, transmitEC, challEC, deliverEC, injectEC, corrEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]

@[simp] theorem initFSEStateC_queries (L : ℕ) (mo : Mode) (j : ℕ) (w : FSHdrTag → ℕ)
    {Γ'} (bE : Ex Γ' .bool) :
    (withSmps initFSEStateC L mo j bE).queries w (fun _ => 0) = 0 := by
  simp [initFSEStateC, Comp.queries]

@[simp] theorem redFSAuthProg_totalQueries (L B Δcka qep maxSkip : ℕ) (j : ℕ)
    (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSAuthProg
      L B Δcka qep maxSkip j tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redFSAuthProg, Comp.queries]

@[simp] theorem redFSPrivProg_totalQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSPrivProg
      L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redFSPrivProg, Comp.queries]

@[simp] theorem redFSPrivCoinProg_totalQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSPrivCoinProg
      L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redFSPrivCoinProg, Comp.queries]

end HooksFSEval

section FromAEADPRG

variable {MK C : Type}

local notation "RSend" => FSAEAD.RatchetSenderState K
local notation "RRecv" => FSAEAD.RatchetReceiverState K MK
local notation "FSR" => FSState T RSt K I RSend RRecv (ℕ × C)
local notation "VPR" => VP Γ T RSt (Option RSend) (Option RRecv)
local notation "CtxR" => Ctx Γ T RSt (Option RSend) (Option RRecv) M (ℕ × C)
local notation "ESR" => EState VPR M (Header T × (ℕ × C)) FSR
local notation "FStR" => FSAEAD.State RSend RRecv (Header T) M (ℕ × C)
local notation "SMSpecR" => SM.spec (PartyState Γ T RSt RSend RRecv) M CCoins (Header T × (ℕ × C))
local notation "QDecR" => ReductionsQueries.QFSDec RSend RRecv T M (ℕ × C)
local notation "aeFS" => FSAEAD.fromAEADPRG

@[expose] def FSVROkStep (maxSkip k : ℕ) :
    Option (FSAEAD.RatchetReceiverState K MK) → Prop
  | none => True
  | some rs => RSReach maxSkip k rs

theorem FSVROkStep.mono {maxSkip k k' : ℕ} {v : Option RRecv}
    (hle : k ≤ k') (hv : FSVROkStep maxSkip k v) : FSVROkStep maxSkip k' v := by
  cases v with | none => trivial | some rs => exact RSReach.mono hle hv

theorem fsClamp_receive_fromAEADPRG
    (ae : AEADScheme MK (ℕ × Header T) M C) (G : ℕ → PRGScheme K (K × MK)) (maxSkip B k : ℕ)
    (hB : (k + 1) * (maxSkip + 1) ≤ B) {rs : RRecv} (hrs : RSReach maxSkip k rs)
    (hdr : Header T) (e : ℕ × C) :
    (fsClamp (T := T) B (aeFS ae G maxSkip)).receive rs hdr e =
      (aeFS ae G maxSkip).receive rs hdr e := by
  dsimp only [fsClamp]
  rcases hrec : (aeFS ae G maxSkip).receive rs hdr e with _ | ⟨rs', i, m⟩
  · rfl
  · simp [Nat.min_eq_left ((RSReach.receive ae G maxSkip k hrs hrec).1.trans hB)]

private theorem fsFsRecv_ext_snd [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : CtxR) (P : Party) (t : ℕ) (rsv : Option RRecv) (hdr : Header T) (e : ℕ × C)
    (rec_ : Option (Record M (Header T × (ℕ × C)))) (h : FSR)
    (hExt : FSVROkStep maxSkip k (h.ext.map Prod.snd)) :
    ∀ res ∈ support (((hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j).fsRecv
        ctx P t rsv hdr e rec_).run h),
      FSVROkStep maxSkip (k + 1) (res.2.ext.map Prod.snd) := by
  intro res hmem; unfold hooksFS at hmem; dsimp only at hmem
  rcases rsv with _ | rs
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hext : h.ext with _ | ⟨ss, rs⟩
    · simp only [hext] at hmem
      split_ifs at hmem <;>
      ( rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨qres, h0⟩, hq, hmem⟩ := hmem
        simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        obtain ⟨_, _, _, rfl⟩ := hq
        rcases qres with _ | (_ | ⟨i, mo'⟩)
        · supp_norm; simp [hext, FSVROkStep]
        · supp_norm; simp [hext, FSVROkStep]
        · supp_norm
          rcases mo' with _ | m
          · rcases rec_ with _ | r <;> (supp_norm; simp [hext, FSVROkStep])
          · supp_norm; simp [hext, FSVROkStep])
    · simp only [hext] at hmem hExt
      rcases hrc : (aeFS ae G maxSkip).receive rs hdr e with _ | ⟨rs', i, m⟩
      · simp only [hrc] at hmem; supp_norm; simp only [hext, Option.map_some, FSVROkStep]; exact hExt.mono (Nat.le_succ k)
      · simp only [hrc] at hmem; supp_norm; exact (RSReach.receive ae G maxSkip k hExt hrc).2
  · supp_norm; exact hExt.mono (Nat.le_succ k)

theorem hooksFS_vrInv_fromAEADPRG [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip Δcka : ℕ) (mo : Mode) (j : ℕ) :
    HooksVRInv (FSVROkStep (K := K) (MK := MK) maxSkip)
      (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j) where
  mono hle hv := hv.mono hle
  startRecv_step ctx P t γ σ Tn h res hmem γ' σ' rsv hEq := by
    rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq
    unfold hooksFS at hmem; dsimp only at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    have hNonHon :
        (some (some (γ', σ', rsv)), h') ∈ support
          ((if (mo.auth && decide (t = mo.tStar)) = true then
              if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
              else do
                let k' ← lookupF (cka.receive γ Tn).2
                let ext ← isExt j (cka.receive γ Tn).2
                pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1,
                  if ext = true then none else some ((aeFS ae G maxSkip).initReceiver k'))))
            else pure (some none) :
            HM (FSAEAD.spec RSend RRecv (Header T) M (ℕ × C)) FSR _).run h) →
        FSVROkStep maxSkip 0 rsv := fun hm => by
      split_ifs at hm <;> supp_norm
      split <;> [trivial; exact RSReach.init ae G maxSkip _]
    rcases hcache : h.cache t with _ | ⟨Tc, σc, k, ext⟩
    · simp only [hcache] at hmem; exact hNonHon hmem
    · by_cases hTc : Tc = Tn
      · supp_norm [hcache, hTc]; cases ext <;> [exact RSReach.init ae G maxSkip k; trivial]
      · simp only [hcache, hTc, ↓reduceIte] at hmem; exact hNonHon hmem
  fsRecv_step ctx P t rsv hdr e rec_ h res hVR hmem v' i' m' hEq := by
    rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq
    unfold hooksFS at hmem; dsimp only at hmem
    rcases rsv with _ | rs
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      rcases hext : h.ext with _ | ⟨ss, rs⟩
      · simp only [hext] at hmem
        split_ifs at hmem <;>
        ( rw [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨qres, h0⟩, hq, hmem⟩ := hmem
          simp only [liftF, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          obtain ⟨_, _, _, rfl⟩ := hq
          rcases qres with _ | (_ | ⟨i, mo'⟩)
          · supp_norm
          · supp_norm
          · supp_norm
            rcases mo' with _ | m
            · rcases rec_ with _ | r <;> (supp_norm; try trivial)
            · supp_norm; trivial)
      · simp only [hext] at hmem
        rcases hrc : (aeFS ae G maxSkip).receive rs hdr e with _ | ⟨rs', i, m⟩ <;>
          (simp only [hrc] at hmem; supp_norm; try trivial)
    · rcases hrc : (aeFS ae G maxSkip).receive rs hdr e with _ | ⟨rs', i, m⟩
      · simp only [hrc] at hmem; supp_norm
      · simp only [hrc] at hmem; supp_norm
        exact (RSReach.receive ae G maxSkip _ hVR hrc).2
  commit_vR _ _ _ _ _ _ hmem _ hEq := by supp_norm [hooksFS]

theorem initFSRaw_vrInv_fromAEADPRG [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip : ℕ)
    (lam : I) (mo : Mode) (j : ℕ) (b : Bool) (B_q qAdv : ℕ) :
    ∀ es₀ ∈ support (initFSRaw cka prng (aeFS ae G maxSkip) lam mo j b),
      SMVRInv (FSVROkStep maxSkip) B_q qAdv es₀.g ∧ es₀.h.ext = none := by
  intro es₀ hmem; unfold initFSRaw at hmem; supp_norm
  have hext₁ := (rootFS_post prng mo 0 lam _ {} _ ‹_ ∈ support ((rootFS prng mo 0 lam _).run {})›).2.2.2
  have hext₂ := (extOf_post j _ _ _ ‹_ ∈ support ((extOf j _).run _)›).2.2.2
  refine ⟨fun P t v hv => ?_, hext₂.trans hext₁⟩
  cases P <;> simp only [mkParties] at hv
  · by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, Option.some.injEq] at hv; subst hv
      split <;> [trivial; exact (RSReach.init ae G maxSkip _).mono (Nat.zero_le _)]
    · simp [ht0] at hv
  · cases hv

private theorem hooksFS_fsRecv_fsClamp_eq [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip B k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (hB : (k + 1) * (maxSkip + 1) ≤ B) (ctx : CtxR) (P : Party) (t : ℕ)
    (rsv : Option RRecv) (hdr : Header T) (e : ℕ × C)
    (rec_ : Option (Record M (Header T × (ℕ × C)))) (h : FSR)
    (hVR : FSVROkStep maxSkip k rsv) (hExt : FSVROkStep maxSkip k (h.ext.map Prod.snd)) :
    ((hooksFS cka prng (fsClamp B (aeFS ae G maxSkip)) Δcka mo j).fsRecv
        ctx P t rsv hdr e rec_).run h =
      ((hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j).fsRecv
        ctx P t rsv hdr e rec_).run h := by
  dsimp only [hooksFS]
  rcases rsv with _ | rs
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hext : h.ext with _ | ⟨ss, rs⟩
    · rfl
    · rw [hext] at hExt; dsimp only [Option.map] at hExt ⊢
      rw [fsClamp_receive_fromAEADPRG ae G maxSkip B k hB hExt hdr e]
  · dsimp only; rw [fsClamp_receive_fromAEADPRG ae G maxSkip B k hB hVR hdr e]

theorem vRecvStep1_hooksFS_state [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : CtxR) (P : Party) (s : VPR) (c : Header T × (ℕ × C)) (h : FSR)
    (hVR : ∀ t v, s.vR t = some v → FSVROkStep maxSkip k v) :
    ∀ res ∈ support
      ((vRecvStep1 (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j) ctx P s c).run h),
      res.2.ext = h.ext ∧
      (∀ s₁, res.1 = some (some s₁) → ∀ t v, s₁.vR t = some v → FSVROkStep maxSkip k v) := by
  intro ⟨s₁?, h₁⟩ hmem; unfold vRecvStep1 at hmem
  by_cases ht : c.1.1 = s.tcur + 1
  · simp only [ht, ↓reduceIte] at hmem
    rcases hTn : c.1.2 with _ | Tn
    · supp_norm [hTn]; exact fun _ => trivial
    · simp only [hTn, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨srRes, h'⟩, hsr, hmem⟩ := hmem
      have hext' := (fsStartRecv_post cka prng (aeFS ae G maxSkip) Δcka mo j
        ctx P (s.tcur + 1) s.γ s.root Tn h _ hsr).2.2.2
      rcases srRes with _ | _ | ⟨γ', σ', rs⟩
      · supp_norm; exact ⟨hext', fun _ => trivial⟩
      · supp_norm; exact ⟨hext', fun _ => trivial⟩
      · supp_norm; refine ⟨hext', fun s₁ hs₁ t₀ v₀ hv₀ => ?_⟩; subst hs₁
        by_cases ht₀ : t₀ = s.tcur + 1
        · subst ht₀; simp only [Function.update_self, Option.some.injEq] at hv₀; subst hv₀
          exact ((hooksFS_vrInv_fromAEADPRG cka prng ae G maxSkip Δcka mo j).startRecv_step
            ctx P (s.tcur + 1) s.γ s.root Tn h _ hsr γ' σ' rs rfl).mono (Nat.zero_le k)
        · simp only [Function.update_of_ne ht₀] at hv₀; exact hVR t₀ v₀ hv₀
  · supp_norm [ht]; exact fun s₁ hs₁ => by subst hs₁; exact hVR

theorem vRecv_fsClamp_eq [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip B k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (hB : (k + 1) * (maxSkip + 1) ≤ B) (ctx : CtxR) (P : Party) (s : VPR)
    (c : Header T × (ℕ × C)) (rec_ : Option (Record M (Header T × (ℕ × C)))) (h : FSR)
    (hVR : ∀ t v, s.vR t = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (h.ext.map Prod.snd)) :
    (vRecv (hooksFS cka prng (fsClamp B (aeFS ae G maxSkip)) Δcka mo j)
        ctx P s c rec_).run h =
      (vRecv (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j)
        ctx P s c rec_).run h := by
  rw [vRecv_eq_bind, vRecv_eq_bind]
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1))
  · simp [href]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    change (vRecvStep1 (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j) ctx P s c).run h >>= _ = _
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨s₁?, h₁⟩ hmem => ?_
    obtain ⟨hext₁, hVR₁⟩ := vRecvStep1_hooksFS_state cka prng ae G maxSkip k Δcka mo j ctx P s c h hVR _ hmem
    rcases s₁? with _ | (_ | s₁)
    · rfl
    · rfl
    · rcases hvRc : s₁.vR c.1.1 with _ | v
      · simp only [hvRc]
      · simp only [hvRc, StateT.run_bind]
        rw [hooksFS_fsRecv_fsClamp_eq cka prng ae G maxSkip B k Δcka mo j hB
          ctx P c.1.1 v c.1 c.2 rec_ h₁ (hVR₁ s₁ rfl c.1.1 v hvRc) (hext₁.symm ▸ hExt)]

theorem vSend_fsClamp_eq [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    vSend (hooksFS cka prng (fsClamp B fs) Δcka mo j) = vSend (hooksFS cka prng fs Δcka mo j) := rfl

theorem corrE_fsClamp_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    corrE (hooksFS cka prng (fsClamp B fs) Δcka mo j) = corrE (hooksFS cka prng fs Δcka mo j) := rfl

theorem implE_fsClamp_eq [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C]
    [Inhabited C] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip B B_q q Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (hB : (B_q + 1) * (maxSkip + 1) ≤ B) (es : ESR) (t : (SMSpecR).Domain)
    (hVR : SMVRInv (FSVROkStep maxSkip) B_q (q + 1) es.g)
    (hExt : FSVROkStep maxSkip (B_q - (q + 1)) (es.h.ext.map Prod.snd)) :
    (implE (hooksFS cka prng (fsClamp B (aeFS ae G maxSkip)) Δcka mo j)
        (2 + Δcka) qep maxSkip mo.cfg mo.policy (.inr t)).run es =
      (implE (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j)
        (2 + Δcka) qep maxSkip mo.cfg mo.policy (.inr t)).run es := by
  have hkB : (B_q - (q + 1) + 1) * (maxSkip + 1) ≤ B :=
    (Nat.mul_le_mul_right _ (by bound_solve)).trans hB
  rcases t with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change (transmitE _ (2 + Δcka) qep mo.policy (P, m, r)).run es =
      (transmitE _ (2 + Δcka) qep mo.policy (P, m, r)).run es
    unfold transmitE; rw [vSend_fsClamp_eq]
  · change (challE _ (2 + Δcka) qep mo.cfg mo.policy (P, m₀, m₁, r)).run es =
      (challE _ (2 + Δcka) qep mo.cfg mo.policy (P, m₀, m₁, r)).run es
    unfold challE; rw [vSend_fsClamp_eq]
  · change (deliverE _ maxSkip mo.cfg (P, c)).run es = (deliverE _ maxSkip mo.cfg (P, c)).run es
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · rcases es.g.inTransit P.other c with _ | r
      · rfl
      · simp only [run_liftH_bind]
        rw [vRecv_fsClamp_eq cka prng ae G maxSkip B (B_q - (q + 1)) Δcka mo j hkB
          es.g P (es.g.st P) c (some r) es.h (hVR P) hExt]; rfl
  · change (injectE _ (2 + Δcka) qep mo.cfg (P, c)).run es =
      (injectE _ (2 + Δcka) qep mo.cfg (P, c)).run es
    unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · simp only [run_liftH_bind]
      rw [vRecv_fsClamp_eq cka prng ae G maxSkip B (B_q - (q + 1)) Δcka mo j hkB
        es.g P (es.g.st P) c none es.h (hVR P) hExt]; rfl
  · exact congrArg (·.run es) (congrFun (congrFun (corrE_fsClamp_eq cka prng (aeFS ae G maxSkip) B Δcka mo j) mo.policy) P)

theorem vSend_ext_snd [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : Ctx1) (P : Party) (s : VP1) (m : M) (pair : Option (M × M))
    (r : Option CCoins) (h : FS1) :
    ∀ res ∈ support ((vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r).run h),
      res.2.ext.map Prod.snd = h.ext.map Prod.snd := by
  intro ⟨vsRes, h'⟩ hmem
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hext₁ : h₁.ext = h.ext := by
    unfold vSendStep1 at hmem1; split_ifs at hmem1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem1
      obtain ⟨⟨ssRes, h₁'⟩, hss, hmem1⟩ := hmem1
      have he := (fsStartSend_post cka prng fs Δcka mo j ctx P (s.tcur + 1) s.γ s.root r h _ hss).2.2.2
      rcases ssRes with _ | ⟨_, _, _, _⟩ <;> (supp_norm; exact he)
    · supp_norm
  rcases s₁? with _ | s₁
  · supp_norm; rw [hext₁]
  · rcases hvS : s₁.vS with _ | v
    · supp_norm [hvS]; rw [hext₁]
    · simp only [hvS, StateT.run_bind, mem_support_bind_iff] at hmem2
      obtain ⟨⟨fsRes, h₂⟩, hfs, hmem2⟩ := hmem2
      have he2 := (fsFsSend_post cka prng fs Δcka mo j h₁ ctx P s₁.tcur v
        (s₁.tcur, s₁.curCkaMsg) m pair _ hfs).2.2.2
      rcases fsRes with _ | ⟨_, _⟩ <;> (supp_norm; rw [he2, hext₁])

theorem vRecv_ext_snd [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : CtxR) (P : Party) (s : VPR) (c : Header T × (ℕ × C))
    (rec_ : Option (Record M (Header T × (ℕ × C)))) (h : FSR)
    (hVR : ∀ t v, s.vR t = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (h.ext.map Prod.snd)) :
    ∀ res ∈ support
      ((vRecv (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j) ctx P s c rec_).run h),
      FSVROkStep maxSkip (k + 1) (res.2.ext.map Prod.snd) := by
  intro ⟨vrRes, h'⟩ hmem; rw [vRecv_eq_bind] at hmem
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1))
  · supp_norm [href]; exact hExt.mono (Nat.le_succ k)
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
    obtain ⟨hext₁, _⟩ := vRecvStep1_hooksFS_state cka prng ae G maxSkip k Δcka mo j ctx P s c h hVR _ hmem1
    have hExt₁ : FSVROkStep maxSkip k (h₁.ext.map Prod.snd) := hext₁.symm ▸ hExt
    rcases s₁? with _ | (_ | s₁)
    · supp_norm; exact hExt₁.mono (Nat.le_succ k)
    · supp_norm; exact hExt₁.mono (Nat.le_succ k)
    · rcases hvRc : s₁.vR c.1.1 with _ | v
      · supp_norm [hvRc]; exact hExt₁.mono (Nat.le_succ k)
      · simp only [hvRc, StateT.run_bind, mem_support_bind_iff] at hmem2
        obtain ⟨⟨fsRes, h₂⟩, hfs, hmem2⟩ := hmem2
        have hExt₂ := fsFsRecv_ext_snd cka prng ae G maxSkip k Δcka mo j ctx P c.1.1 v c.1 c.2 rec_ h₁ hExt₁ _ hfs
        rcases fsRes with _ | _ | ⟨_, _, _⟩ <;> (supp_norm; exact hExt₂)

abbrev fsFullImpl [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (fs : FSAEADScheme K SS RS (Header T) M E) :
    QueryImpl (unifSpec + FSAEAD.spec SS RS (Header T) M E)
      (StateT (FSAEAD.State SS RS (Header T) M E) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (FSAEAD.State SS RS (Header T) M E) ProbComp) + FSAEAD.oracleImpl fs

theorem fst_mem_support_of_mem_support_simulateQ_run
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) (st : σ)
    {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run st)) : z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => supp_norm
  | query_bind q mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq] at hz
    supp_norm; exact ⟨_, by simp, ih _ _ ‹_›⟩

private theorem fsOracleImpl_receiverState_step [DecidableEq T] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × Header T) M C) (G : ℕ → PRGScheme K (K × MK)) (maxSkip k : ℕ)
    (q : (FSAEAD.spec RSend RRecv (Header T) M (ℕ × C)).Domain) (st : FStR)
    (hSt : RSReach maxSkip k st.receiverState) :
    ∀ r ∈ support ((FSAEAD.oracleImpl (aeFS ae G maxSkip) q).run st),
      RSReach maxSkip (if QDecR (.inr q) then k + 1 else k) r.2.receiverState := by
  intro r hr
  rcases q with (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | ⟨⟩) | ⟨⟩) | ⟨a, e⟩) | ⟨a, e⟩)
  · supp_norm [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.transmitImpl, FSAEAD.transmit]
    simp only [ReductionsQueries.hQt_QFSDec _ _ T M (ℕ × C) a m, ↓reduceIte]; split <;> exact hSt
  · supp_norm [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.challengeImpl, FSAEAD.challenge]
    simp only [ReductionsQueries.hQch_QFSDec _ _ T M (ℕ × C) a m₀ m₁, ↓reduceIte]; split <;> exact hSt
  · supp_norm [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.corruptSenderImpl, FSAEAD.corruptSender]
    simp only [ReductionsQueries.hQcs_QFSDec _ _ T M (ℕ × C), ↓reduceIte]; split <;> exact hSt
  · supp_norm [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.corruptReceiverImpl, FSAEAD.corruptReceiver]
    simp only [ReductionsQueries.hQcr_QFSDec _ _ T M (ℕ × C), ↓reduceIte]; split <;> exact hSt
  · supp_norm [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.deliverImpl]
    change RSReach maxSkip (k + 1) (FSAEAD.deliver (aeFS ae G maxSkip) st a e).2.receiverState
    unfold FSAEAD.deliver FSAEAD.State.removeFromTransit
    split
    · exact hSt.mono (Nat.le_succ k)
    · split
      · exact hSt.mono (Nat.le_succ k)
      · dsimp only
        rcases hrec : (aeFS ae G maxSkip).receive st.receiverState a e with _ | ⟨rs', i', m'⟩
        · exact hSt.mono (Nat.le_succ k)
        · exact (RSReach.receive ae G maxSkip k hSt hrec).2
  · supp_norm [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.injectImpl]
    change RSReach maxSkip (k + 1) (FSAEAD.inject (aeFS ae G maxSkip) st a e).2.receiverState
    unfold FSAEAD.inject; split_ifs
    · exact hSt.mono (Nat.le_succ k)
    · rcases hrec : (aeFS ae G maxSkip).receive st.receiverState a e with _ | ⟨rs', i', m'⟩
      · exact hSt.mono (Nat.le_succ k)
      · exact (RSReach.receive ae G maxSkip k hSt hrec).2

theorem receiverState_reach_of_isDecQuery_bound [DecidableEq T] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × Header T) M C) (G : ℕ → PRGScheme K (K × MK)) (maxSkip : ℕ)
    {α : Type} {oa : FSAEAD.AdversaryComp RSend RRecv (Header T) M (ℕ × C) α}
    {n k : ℕ} (hoa : oa.IsQueryBoundP QDecR n) (st : FStR) (hSt : RSReach maxSkip k st.receiverState) :
    ∀ r ∈ support ((simulateQ (fsFullImpl (aeFS ae G maxSkip)) oa).run st),
      RSReach maxSkip (k + n) r.2.receiverState := by
  induction oa using OracleComp.inductionOn generalizing n k st with
  | pure a => intro r hr; supp_norm; exact hSt.mono (Nat.le_add_right k n)
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa; rcases hoa with ⟨hq0, hmx⟩
    intro r hr
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    cases q with
    | inl m =>
      simp only [ReductionsQueries.hQu_QFSDec _ _ T M (ℕ × C) m, ↓reduceIte] at hmx
      change u ∈ support ((liftM (OracleSpec.query (spec := unifSpec) m) : ProbComp _) >>=
        fun x => pure (x, st)) at hu
      supp_norm; exact ih _ (hmx _) st hSt r hr
    | inr oq =>
      change u ∈ support ((FSAEAD.oracleImpl (aeFS ae G maxSkip) oq).run st) at hu
      refine (ih u.1 (hmx u.1) u.2 (fsOracleImpl_receiverState_step ae G maxSkip k oq st hSt u hu) r hr).mono ?_
      split_ifs with hq
      · have hn : 0 < n := hq0.resolve_left (fun h => h hq); bound_solve
      · bound_solve

theorem simulateQ_fsFullImpl_corruptSenderQuery [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (fs : FSS) (sF : FS1) (st : FSAEAD.State SS RS (Header T) M E) :
    (simulateQ (fsFullImpl fs)
      ((liftF (FSAEAD.corruptSenderQuery (ReceiverState := RS) (AssocData := Header T)
        (Message := M) (Ciphertext := E))).run sF)).run st =
      pure (((FSAEAD.corruptSender st).1, sF), (FSAEAD.corruptSender st).2) := by
  simp [liftF, StateT.run_lift, map_eq_bind_pure_comp, FSAEAD.corruptSenderQuery,
    fsFullImpl, FSAEAD.oracleImpl, FSAEAD.corruptSenderImpl, modifyGet, MonadStateOf.modifyGet]; rfl

theorem simulateQ_fsFullImpl_corruptReceiverQuery [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (fs : FSS) (sF : FS1) (st : FSAEAD.State SS RS (Header T) M E) :
    (simulateQ (fsFullImpl fs)
      ((liftF (FSAEAD.corruptReceiverQuery (SenderState := SS) (ReceiverState := RS)
        (AssocData := Header T) (Message := M) (Ciphertext := E))).run sF)).run st =
      pure (((FSAEAD.corruptReceiver st).1, sF), (FSAEAD.corruptReceiver st).2) := by
  simp [liftF, StateT.run_lift, map_eq_bind_pure_comp, FSAEAD.corruptReceiverQuery,
    fsFullImpl, FSAEAD.oracleImpl, FSAEAD.corruptReceiverImpl, modifyGet, MonadStateOf.modifyGet]; rfl

theorem fsReveal_ext_snd_fromAEADPRG [DecidableEq T] [DecidableEq I] [DecidableEq M]
    [DecidableEq C] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (ctx : CtxR) (P : Party) (vp : VPR) (h : FSR) (st : FStR)
    (hExt : FSVROkStep maxSkip k (h.ext.map Prod.snd)) (hSt : RSReach maxSkip k st.receiverState) :
    ∀ z ∈ support
      ((simulateQ (fsFullImpl (aeFS ae G maxSkip))
        (((hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j).reveal ctx P vp).run h)).run st),
      FSVROkStep maxSkip k (z.1.2.ext.map Prod.snd) := by
  have hcs : ∀ st₀ : FStR, (FSAEAD.corruptSender st₀).2.receiverState = st₀.receiverState :=
    fun st₀ => by unfold FSAEAD.corruptSender; split_ifs <;> rfl
  have hcr : ∀ (st₀ : FStR) ss' rs', (FSAEAD.corruptReceiver st₀).1 = some (ss', rs') →
      rs' = st₀.receiverState := fun st₀ ss' rs' => by unfold FSAEAD.corruptReceiver; split_ifs <;> simp_all
  intro z hz; simp only [hooksFS, pure_bind] at hz
  rcases hvS : vp.vS with _ | (_ | ss) <;> simp only [hvS] at hz
  on_goal 2 =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hext : h.ext with _ | ⟨ss₁, rs₁⟩ <;> simp only [hext] at hz
    on_goal 1 =>
      simp only [StateT.run_bind, simulateQ_bind, simulateQ_fsFullImpl_corruptSenderQuery, pure_bind] at hz
      rcases hcs_eq : (FSAEAD.corruptSender st).1 with _ | ss' <;> simp only [hcs_eq] at hz
      · supp_norm; simp [hext, FSVROkStep]
      simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
      generalize h'eq : ({ h with fsSCorr := true } : FSR) = h' at hz
      generalize st'eq : (FSAEAD.corruptSender st).2 = st' at hz
      have hExt' : FSVROkStep maxSkip k (h'.ext.map Prod.snd) := by rw [← h'eq]; simp [hext, FSVROkStep]
      have hSt' : RSReach maxSkip k st'.receiverState := by rw [← st'eq, hcs st]; exact hSt
      clear hExt hSt h'eq st'eq hcs_eq hext h st; revert h' st' hExt' hSt' hz; intro h st hz hExt hSt
  all_goals
    rcases hvR : vp.vR mo.tStar with _ | (_ | rs') <;> simp only [hvR] at hz
    · supp_norm; exact hExt
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      rcases hext' : h.ext with _ | ⟨ss₁, rs₁⟩ <;> simp only [hext'] at hz
      · by_cases hauth : mo.auth = true
        · supp_norm [hauth]; simp [hext', FSVROkStep]
        · simp only [hauth, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
            simulateQ_fsFullImpl_corruptReceiverQuery, pure_bind] at hz
          rcases hcr_eq : (FSAEAD.corruptReceiver st).1 with _ | ⟨ss', rs'⟩
          · simp only [hcr_eq] at hz; supp_norm; simp [hext', FSVROkStep]
          · simp only [hcr_eq] at hz; supp_norm; simpa [FSVROkStep] using hSt
      · supp_norm; exact hExt
    · supp_norm; exact hExt

private theorem corrE_ext_snd_fromAEADPRG [DecidableEq T] [DecidableEq I] [DecidableEq M]
    [DecidableEq C] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : ESR) (P : Party) (st : FStR)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) (hSt : RSReach maxSkip k st.receiverState) :
    ∀ z ∈ support
      ((simulateQ (fsFullImpl (aeFS ae G maxSkip))
        ((corrE (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j) mo.policy P).run es)).run st),
      FSVROkStep maxSkip k (z.1.2.h.ext.map Prod.snd) := by
  intro z hz; unfold corrE abortE at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
  · supp_norm [href]; exact hExt
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases hdoom : (mo.policy.leakDoom es.g (es.g.afterCorr P) || mo.policy.corrDoom es.g P)
    · supp_norm [hdoom]; exact hExt
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hz
      rw [run_liftH_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨revRes, h'⟩, st'⟩, hrev, hz⟩ := hz
      have hExt' := fsReveal_ext_snd_fromAEADPRG cka prng ae G maxSkip k Δcka mo j
        es.g P (es.g.st P) es.h st hExt hSt _ hrev
      rcases revRes with _ | stP <;> (supp_norm; exact hExt')

private theorem implE_nonCorr_ext_snd [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C]
    [Inhabited C] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (es : ESR) (q : (SMSpecR).Domain) (hNotCorr : ∀ P, q ≠ .inr P)
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) :
    ∀ res ∈ support
      ((implE (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j)
          (2 + Δcka) qep maxSkip mo.cfg mo.policy (.inr q)).run es),
      FSVROkStep maxSkip (k + 1) (res.2.h.ext.map Prod.snd) := by
  have hExt1 : FSVROkStep maxSkip (k + 1) (es.h.ext.map Prod.snd) := hExt.mono (Nat.le_succ k)
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · intro ⟨out, es'⟩ hmem
    change (out, es') ∈ support ((transmitE _ _ _ _ (P, m, r)).run es) at hmem
    unfold transmitE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem
    · supp_norm; exact hExt1
    · rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
      · supp_norm [hep]; exact hExt1
      · simp only [hep] at hmem; split_ifs at hmem
        · supp_norm; exact hExt1
        · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
          have he := vSend_ext_snd cka prng (aeFS ae G maxSkip) Δcka mo j s₁ P (s₁.st P) m none r es.h _ hvs
          rcases vsRes with _ | ⟨_, _⟩ <;> (supp_norm; rw [he]; exact hExt1)
  · intro ⟨out, es'⟩ hmem
    change (out, es') ∈ support ((challE _ _ _ _ _ (P, m₀, m₁, r)).run es) at hmem
    unfold challE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    by_cases hab : (es.abort || es.g.win) = true
    · supp_norm [hab]; exact hExt1
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
      rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
      · supp_norm [hep]; exact hExt1
      · simp only [hep] at hmem
        by_cases hc1 : (!s₁.safeCh (2 + Δcka) P || !(mo.cfg (M := M)).challAllowedIn (s₁.epoch P)) = true
        · supp_norm [hc1]; exact hExt1
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hmem
          by_cases hc2 : mo.policy.leakDoom es.g s₁ = true
          · supp_norm [hc2]; exact hExt1
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
            have he := vSend_ext_snd cka prng (aeFS ae G maxSkip) Δcka mo j s₁ P (s₁.st P) _ (some (m₀, m₁)) r es.h _ hvs
            rcases vsRes with _ | ⟨_, _⟩ <;> (supp_norm; rw [he]; exact hExt1)
  · intro ⟨out, es'⟩ hmem
    change (out, es') ∈ support ((deliverE _ maxSkip _ (P, c)).run es) at hmem
    unfold deliverE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem
    · supp_norm; exact hExt1
    · rcases htr : es.g.inTransit P.other c with _ | r
      · supp_norm [htr]; exact hExt1
      · simp only [htr, run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
        have hExt' := vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c (some r) es.h (hVR P) hExt _ hvr
        rcases vrRes with _ | _ | ⟨_, _, _, _⟩ <;> (try split_ifs at hmem) <;>
          (supp_norm [commitE_fs_eq]; exact hExt')
  · intro ⟨out, es'⟩ hmem
    change (out, es') ∈ support ((injectE _ (2 + Δcka) qep _ (P, c)).run es) at hmem
    unfold injectE abortE at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split_ifs at hmem
    · supp_norm; exact hExt1
    · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨vrRes, h'⟩, hvr, hmem⟩ := hmem
      have hExt' := vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c none es.h (hVR P) hExt _ hvr
      rcases vrRes with _ | _ | ⟨_, _, _, _⟩ <;> (dsimp only at hmem; repeat split_ifs at hmem) <;>
        (supp_norm [commitE_fs_eq]; exact hExt')
  · exact absurd rfl (hNotCorr P)

theorem implE_ext_snd_fromAEADPRG [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C]
    [Inhabited C] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (es : ESR) (q : (SMSpecR).Domain) (st : FStR)
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) (hSt : RSReach maxSkip k st.receiverState) :
    ∀ z ∈ support
      ((simulateQ (fsFullImpl (aeFS ae G maxSkip))
        ((implE (hooksFS cka prng (aeFS ae G maxSkip) Δcka mo j)
          (2 + Δcka) qep maxSkip mo.cfg mo.policy (.inr q)).run es)).run st),
      FSVROkStep maxSkip (k + 1) (z.1.2.h.ext.map Prod.snd) := by
  intro z hz
  rcases q with qL | P
  · exact implE_nonCorr_ext_snd cka prng ae G maxSkip k Δcka qep mo j es (.inl qL)
      (by intro _ h; nomatch h) hVR hExt z.1 (fst_mem_support_of_mem_support_simulateQ_run _ _ st hz)
  · exact (corrE_ext_snd_fromAEADPRG cka prng ae G maxSkip k Δcka mo j es P st hExt hSt z hz).mono
      (Nat.le_succ k)

theorem isQueryBoundP_initFSRaw_dec [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (j : ℕ) (b : Bool) :
    (initFSRaw cka prng fs lam mo j b).IsQueryBoundP (ReductionsQueries.QFSDec SS RS T M E) 0 := by
  have hQu := ReductionsQueries.hQu_QFSDec SS RS T M E
  unfold initFSRaw
  refine isQueryBoundP_bind (n := 0) (m := 0) (ReductionsQueries.isQueryBoundP_sampleT hQu KR) fun kr _ => ?_
  refine isQueryBoundP_bind (n := 0) (m := 0) (ReductionsQueries.isQueryBoundP_sampleT hQu KC) fun kc _ => ?_
  refine isQueryBoundP_bind (n := 0) (m := 0) (ReductionsQueries.qb_rootFS hQu prng mo 0 lam (prng.init kr) {})
    fun ⟨⟨_, _, sid⟩, h₁⟩ _ => ?_
  exact isQueryBoundP_bind (n := 0) (m := 0) (ReductionsQueries.qb_extOf j sid h₁) fun _ _ =>
    isQueryBoundP_pure _ _ 0

end FromAEADPRG

/-! ## Multi-session `redFSAuthMultiStage2` -/

/-- Multi-session target interface into `unifSpec + FSMultiSpec` over `prngSig`. -/
@[expose, reducible] def fsaeadMultiHeaderAdIface (KC Γ CCoins T I KR RSt K SS RS M E : Type)
    (sampKR : ProbComp KR)
    (sampKC : ProbComp KC)
    (sampCCoins : ProbComp CCoins)
    (sampI : ProbComp I)
    (sampK : ProbComp K) :
    Iface (prngSig KC Γ CCoins T I KR RSt K SS RS M E)
      (unifSpec + OracleSpec.sigma (fun _ : ℕ => FSAEAD.spec SS RS (Header T) M E)) where
  fwdU n :=
    query (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ => FSAEAD.spec SS RS (Header T) M E))
      (.inl n)
  uCost := 1
  Tag := FSHdrTag
  dom := fun g =>
    .prod .nat ((fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
      sampKR sampKC sampCCoins sampI sampK).dom g)
  cod := fun g =>
    (fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
      sampKR sampKC sampCCoins sampI sampK).cod g
  enc := fun
    | .tr, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl x))))⟩
    | .ch, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inl (.inl (.inr x))))⟩
    | .cs, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inl (.inr x)))⟩
    | .cr, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inr x))⟩
    | .dl, (sIdx, x) => .inr ⟨sIdx, .inl (.inr x)⟩
    | .ij, (sIdx, x) => .inr ⟨sIdx, .inr x⟩
  dec := fun
    | .tr, _, u => u
    | .ch, _, u => u
    | .cs, _, u => u
    | .cr, _, u => u
    | .dl, _, u => Option.map fsHdrRrEnc u
    | .ij, _, u => Option.map fsHdrRrEnc u
  qCost := fun _ => 1
  smp := prngSamplers sampKR sampKC sampCCoins sampI sampK

@[expose, reducible] def fsMultiCacheEntryTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.base .t) (.prod (.base .sig) (.prod (.base .k) (.opt .nat)))

@[expose, reducible] def fsMultiSessBookTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod .bool (.prod .nat (.list (fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))

/-- Hook-state type `(cache, table, sessions, book, lfWin)` for `hooksFSMultiC`. -/
@[expose, reducible] def fsMultiHsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.tbl (.opt (fsMultiCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (.prod (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E))
      (.prod (.list (.base .i))
        (.prod (.tbl (.opt (fsMultiSessBookTy KC Γ CCoins T I KR RSt K SS RS M E))) .bool)))

@[expose, reducible] def fsMultiVpTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat)

@[expose, reducible] def fsMultiEsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  esTy (fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E)

section HooksFSMultiC

variable
  {ckaInitA : KC → Γ}
  {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt}
  {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS}
  {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool}
  {eqI : I → I → Bool}
  {eqM : M → M → Bool}
  {eqE : E → E → Bool}
  {lam : I}
  {defaultE : E}
  {sampKR : ProbComp KR}
  {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I}
  {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "IIM" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mHsTy" => fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" => fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => fsMultiSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "transEntryTy" => fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def fsMultiHsCache {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy) :
    Expr O Γ' (.tbl (.opt (fsMultiCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E))) := .fst h
@[expose] def fsMultiHsTable {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy) :
    Expr O Γ' (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)) := .fst (.snd h)
@[expose] def fsMultiHsSessions {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy) :
    Expr O Γ' (.list (.base .i)) := .fst (.snd (.snd h))
@[expose] def fsMultiHsBook {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy) :
    Expr O Γ' (.tbl (.opt mBookTy)) := .fst (.snd (.snd (.snd h)))
@[expose] def fsMultiHsLfWin {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy) :
    Expr O Γ' .bool := .snd (.snd (.snd (.snd h)))

@[expose] def fsMultiHsMk {O : Ops S} {Γ'}
    (ca : Expr O Γ' (.tbl (.opt (fsMultiCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E))))
    (tb : Expr O Γ' (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (se : Expr O Γ' (.list (.base .i)))
    (bk : Expr O Γ' (.tbl (.opt mBookTy)))
    (lw : Expr O Γ' .bool) : Expr O Γ' mHsTy :=
  .pair ca (.pair tb (.pair se (.pair bk lw)))

@[expose] def fsMultiHsSetCache {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy)
    (ca : Expr O Γ' (.tbl (.opt (fsMultiCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))) :
    Expr O Γ' mHsTy :=
  fsMultiHsMk ca (fsMultiHsTable h) (fsMultiHsSessions h) (fsMultiHsBook h) (fsMultiHsLfWin h)

@[expose] def fsMultiHsSetTable {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy)
    (tb : Expr O Γ' (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E))) :
    Expr O Γ' mHsTy :=
  fsMultiHsMk (fsMultiHsCache h) tb (fsMultiHsSessions h) (fsMultiHsBook h) (fsMultiHsLfWin h)

@[expose] def fsMultiHsSetSessions {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy)
    (se : Expr O Γ' (.list (.base .i))) : Expr O Γ' mHsTy :=
  fsMultiHsMk (fsMultiHsCache h) (fsMultiHsTable h) se (fsMultiHsBook h) (fsMultiHsLfWin h)

@[expose] def fsMultiHsSetBookAt {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy)
    (sIdx : Expr O Γ' .nat) (entry : Expr O Γ' mBookTy) : Expr O Γ' mHsTy :=
  fsMultiHsMk (fsMultiHsCache h) (fsMultiHsTable h) (fsMultiHsSessions h)
    (.tset (fsMultiHsBook h) sIdx (.some entry)) (fsMultiHsLfWin h)

@[expose] def fsMultiHsGetBookAt {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy)
    (sIdx : Expr O Γ' .nat) : Expr O Γ' mBookTy :=
  rdslExpr =>
    match tget (fsMultiHsBook h) sIdx with
    | none => (false, (0, []))
    | some b => b

@[expose] def fsMultiHsSetLfWin {O : Ops S} {Γ'} (h : Expr O Γ' mHsTy) (lw : Expr O Γ' .bool) :
    Expr O Γ' mHsTy :=
  fsMultiHsMk (fsMultiHsCache h) (fsMultiHsTable h) (fsMultiHsSessions h) (fsMultiHsBook h) lw

@[expose] def fsMultiHsEmptyE {O : Ops S} {Γ'} : Expr O Γ' mHsTy :=
  fsMultiHsMk (.tconst .none) .nil .nil (.tconst .none) (.bool false)

@[expose] def lookupMultiFC (L : ℕ) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (ikE : Expr OO Γ' (.base .i)) :
    Comp OO IIM Γ' (.prod (.base .k) mHsTy) :=
  rdsl do
    (h0, ik0) ← return (hE, ikE)
    match tableLookupE L (fsMultiHsTable h0) ik0 with
    | none =>
      kNew ← sample (O := OO) (I := IIM) CKASamp.k ()
      return (kNew, fsMultiHsSetTable h0 ((ik0, kNew) :: fsMultiHsTable h0))
    | some kFound =>
      return (kFound, h0)

@[expose] def regSessMultiE (L : ℕ) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (ikE : Expr OO Γ' (.base .i)) :
    Expr OO Γ' (.prod .nat mHsTy) :=
  rdslExpr =>
    letE (hE, ikE) fun (h0, ik0) =>
      let ses0 := fsMultiHsSessions h0
      if sessionsMemE L ses0 ik0 then
        (sessionsIdxOfE L ses0 ik0, h0)
      else
        (sessionsLenE L ses0, fsMultiHsSetSessions h0 (sessionsAppendOneE L ses0 ik0))

@[expose] def regSessOptMultiE (L : ℕ) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (sidE : Expr OO Γ' (.opt (.base .i))) :
    Expr OO Γ' (.prod (.opt .nat) mHsTy) :=
  rdslExpr =>
    letE (hE, sidE) fun (h0, sid0) =>
      match sid0 with
      | none => (none, h0)
      | some ik =>
        let p := regSessMultiE L h0 ik
        (some p.1, p.2)

@[expose] def rootFSMultiC (L : ℕ) (mo : Mode) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i))
    (σE : Expr OO Γ' (.base .sig)) :
    Comp OO IIM Γ'
      (.prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mHsTy) :=
  rdsl do
    (h0, t0, ik0, σ0) ← return (hE, tE, ikE, σE)
    let pIk := Expr.op (O := OO) CKAOp.prngUp (σ0, ik0)
    if nat mo.tStar < t0 then
      return ((pIk.1, pIk.2, none), h0)
    else if t0 == nat mo.tStar then
      if bool mo.tL.isSome && (t0 == nat mo.tH) then
        ir ← sample (O := OO) (I := IIM) CKASamp.i ()
        kSample ← sample (O := OO) (I := IIM) CKASamp.k ()
        let pIr := Expr.op (O := OO) CKAOp.prngUp (σ0, ir)
        return ((pIr.1, kSample, some ir), h0)
      else
        (kLookup, h1) ← lookupMultiFC L h0 ik0
        return ((pIk.1, kLookup, some ik0), h1)
    else if bool mo.tL.isSome && (t0 == nat mo.tH) then
      ir ← sample (O := OO) (I := IIM) CKASamp.i ()
      let pIr := Expr.op (O := OO) CKAOp.prngUp (σ0, ir)
      return ((pIr.1, pIr.2, none), h0)
    else
      return ((pIk.1, pIk.2, none), h0)

@[expose] def fsMultiStartSendC (L : ℕ) (mo : Mode) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (_ctxE : Expr OO Γ' (cGsTy mVpTy))
    (_pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ))
    (σE : Expr OO Γ' (.base .sig))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) :
    Comp OO IIM Γ'
      (.prod (.opt (.prod (.base .γ)
        (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat)))))
        mHsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, r0) ← return (hE, tE, γE, σE, rE)
    coins ←
      match r0 with
      | none => sample (O := OO) (I := IIM) CKASamp.ccoins ()
      | some c => return c
    let cOut := Expr.op (O := OO) CKAOp.ckaSend (γ0, coins)
    ((σ', kVal, sid), h1) ← rootFSMultiC L mo h0 t0 cOut.2.2 σ0
    let regP := regSessOptMultiE L h1 sid
    let optIdx := regP.1
    let h2 := regP.2
    let tMsg := cOut.2.1
    let cache' := tset (fsMultiHsCache h2) t0 (some (tMsg, σ', kVal, optIdx))
    let h3 := fsMultiHsSetCache h2 cache'
    let ssv : Expr OO _ (.sum (.base .ss) .nat) :=
      match optIdx with
      | none => .inl (Expr.op (O := OO) CKAOp.fsInitSender kVal)
      | some sIdx => .inr sIdx
    return (some (cOut.1, tMsg, σ', ssv), h3)

@[expose] def fsMultiStartRecvC (L : ℕ) (mo : Mode) (gMain : Bool) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (_ctxE : Expr OO Γ' (cGsTy mVpTy))
    (_pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ))
    (σE : Expr OO Γ' (.base .sig))
    (tnE : Expr OO Γ' (.base .t)) :
    Comp OO IIM Γ'
      (.prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat)))))
        mHsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, tn0) ← return (hE, tE, γE, σE, tnE)
    let honest :=
      match tget (fsMultiHsCache h0) t0 with
      | none => none
      | some (tCached, entry) =>
        if Expr.op (O := OO) CKAOp.eqT (tCached, tn0) then some entry else none
    match honest with
    | none =>
      if bool gMain then
        return (some none, h0)
      else if bool mo.auth && (t0 == nat mo.tStar) then
        if bool (mo.tL.isSome && decide (mo.tStar = mo.tH)) then
          return (none, h0)
        else
          let kk := Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)
          (k', h1) ← lookupMultiFC L h0 kk.2
          let regP := regSessMultiE L h1 kk.2
          let sIdx := regP.1
          let h2 := regP.2
          let σ' := (Expr.op (O := OO) CKAOp.prngUp (σ0, kk.2)).1
          return (some (some (kk.1, σ', .inr sIdx)), h2)
      else
        return (some none, h0)
    | some (σc, kVal, optIdx) =>
      let γ' := (Expr.op (O := OO) CKAOp.ckaReceive (γ0, tn0)).1
      let rsv : Expr OO _ (.sum (.base .rs) .nat) :=
        match optIdx with
        | none => .inl (Expr.op (O := OO) CKAOp.fsInitReceiver kVal)
        | some sIdx => .inr sIdx
      return (some (some (γ', σc, rsv)), h0)

@[expose] def fsMultiFsSendC (Δcka : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool)
    (_tE : Expr OO Γ' .nat)
    (ssvE : Expr OO Γ' (.sum (.base .ss) .nat))
    (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    Comp OO IIM Γ' (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) mHsTy) :=
  if la then
    rdsl do
      (h0, ctx0, p0, ssv0, hdr0, m0, pair0) ← return (hE, ctxE, pE, ssvE, hdrE, mE, pairE)
      match ssv0 with
      | .inl ss =>
        let o := Expr.op (O := OO) CKAOp.fsSend (ss, hdr0, m0)
        return (some (.inl o.1, o.2), h0)
      | .inr sIdx =>
        let bk := fsMultiHsGetBookAt h0 sIdx
        let sCorr := bk.1
        if !(cSafeChE (raw (2 + Δcka)) ctx0 p0) && !sCorr then
          return (none, h0)
        else
          ctOpt ←
            match pair0 with
            | none => query (O := OO) (I := IIM) FSHdrTag.tr (sIdx, (hdr0, m0))
            | some mPair => query (O := OO) (I := IIM) FSHdrTag.ch (sIdx, (hdr0, mPair))
          match ctOpt with
          | none => return (none, h0)
          | some ct =>
            let cnt' := bk.2.1 + 1
            let tr' := (cnt', hdr0, ct) :: bk.2.2
            return (some (.inr sIdx, ct), fsMultiHsSetBookAt h0 sIdx (sCorr, (cnt', tr')))
  else
    rdsl do
      (h0, ctx0, p0, ssv0, hdr0, m0, pair0) ← return (hE, ctxE, pE, ssvE, hdrE, mE, pairE)
      match ssv0 with
      | .inl ss =>
        let o := Expr.op (O := OO) CKAOp.fsSend (ss, hdr0, m0)
        return (some (.inl o.1, o.2), h0)
      | .inr sIdx =>
        let bk := fsMultiHsGetBookAt h0 sIdx
        let sCorr := bk.1
        let cnt := bk.2.1
        let trs := bk.2.2
        (ok, h1) ←
          if !(cSafeChE (raw (2 + Δcka)) ctx0 p0) && !sCorr then
            csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
            match csOpt with
            | none => return (false, h0)
            | some _ => return (true, fsMultiHsSetBookAt h0 sIdx (true, (cnt, trs)))
          else
            return (true, h0)
        if !ok then
          return (none, h1)
        else
          ctOpt ←
            match pair0 with
            | none => query (O := OO) (I := IIM) FSHdrTag.tr (sIdx, (hdr0, m0))
            | some mPair => query (O := OO) (I := IIM) FSHdrTag.ch (sIdx, (hdr0, mPair))
          match ctOpt with
          | none => return (none, h1)
          | some ct =>
            let bk1 := fsMultiHsGetBookAt h1 sIdx
            let cnt' := bk1.2.1 + 1
            let tr' := (cnt', hdr0, ct) :: bk1.2.2
            return (some (.inr sIdx, ct), fsMultiHsSetBookAt h1 sIdx (bk1.1, (cnt', tr')))

/-- Costed `fsRecv` hook for multi-session `hooksFSMulti` (`[ISSUE-13b]`, gated on `la` with lazy `.cs` when `la = false`). -/
@[expose] def fsMultiFsRecvC (L B : ℕ) (la : Bool) (Δcka : ℕ := 1) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (_pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat)
    (rsvE : Expr OO Γ' (.sum (.base .rs) .nat))
    (hdrE : Expr OO Γ' hdrTy)
    (eE : Expr OO Γ' (.base .ct))
    (recE : Expr OO Γ' (.opt cRecTy)) :
    Comp OO IIM Γ'
      (.prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) mHsTy) :=
  if la then
    rdsl do
      (h0, ctx0, t0, rsv0, hdr0, e0, rec0) ← return (hE, ctxE, tE, rsvE, hdrE, eE, recE)
      match rsv0 with
      | .inl rs =>
        match Expr.op (O := OO) (CKAOp.fsReceive B) (rs, hdr0, e0) with
        | none => return (some none, h0)
        | some (rs', idxMsg) =>
          return (some (some (.inl rs', idxMsg)), h0)
      | .inr sIdx =>
        let bk0 := fsMultiHsGetBookAt h0 sIdx
        let sCorr0 := bk0.1
        let cnt0 := bk0.2.1
        let trs0 := bk0.2.2
        let matched := fsTransFindE L trs0 (hdr0, e0)
        let blocked :=
          match matched with
          | some _ => false
          | none => !(_root_.CryptoGames.SM.healedByE (cGsTL ctx0) (raw (2 + Δcka)) t0) && !sCorr0
        if blocked then
          return (none, h0)
        else
          resOpt ←
            match matched with
            | none => query (O := OO) (I := IIM) FSHdrTag.ij (sIdx, (hdr0, e0))
            | some _ => query (O := OO) (I := IIM) FSHdrTag.dl (sIdx, (hdr0, e0))
          match resOpt with
          | none => return (none, h0)
          | some resSum =>
            match resSum with
            | .inl _ => return (some none, h0)
            | .inr (msgIdx, mo') =>
              let isLookaheadInj :=
                match matched with
                | none => (!sCorr0) && (cnt0 < msgIdx)
                | some _ => false
              if isLookaheadInj then
                return (none, fsMultiHsSetLfWin h0 true)
              else
                let drop :=
                  match matched with
                  | none => msgIdx
                  | some entry => entry.1
                let trs' := fsTransFilterE L trs0 drop
                let h4 := fsMultiHsSetBookAt h0 sIdx (sCorr0, (cnt0, trs'))
                let outE :=
                  match mo' with
                  | none =>
                    match rec0 with
                    | none => none
                    | some r => some (some (.inr sIdx, msgIdx, cRecMsg r))
                  | some m => some (some (.inr sIdx, msgIdx, m))
                match outE with
                | none => return (none, h4)
                | some v => return (some v, h4)
  else
    rdsl do
      (h0, ctx0, t0, rsv0, hdr0, e0, rec0) ← return (hE, ctxE, tE, rsvE, hdrE, eE, recE)
      match rsv0 with
      | .inl rs =>
        match Expr.op (O := OO) (CKAOp.fsReceive B) (rs, hdr0, e0) with
        | none => return (some none, h0)
        | some (rs', idxMsg) =>
          return (some (some (.inl rs', idxMsg)), h0)
      | .inr sIdx =>
        let bk0 := fsMultiHsGetBookAt h0 sIdx
        let sCorr0 := bk0.1
        let trs0 := bk0.2.2
        let matched := fsTransFindE L trs0 (hdr0, e0)
        (ok, h1) ←
          match matched with
          | some _ => return (true, h0)
          | none =>
            if !(_root_.CryptoGames.SM.healedByE (cGsTL ctx0) (raw (2 + Δcka)) t0) && !sCorr0 then
              csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
              match csOpt with
              | none => return (false, h0)
              | some _ => return (true, fsMultiHsSetBookAt h0 sIdx (true, bk0.2))
            else
              return (true, h0)
        if !ok then
          return (none, h1)
        else
          resOpt ←
            match matched with
            | none => query (O := OO) (I := IIM) FSHdrTag.ij (sIdx, (hdr0, e0))
            | some _ => query (O := OO) (I := IIM) FSHdrTag.dl (sIdx, (hdr0, e0))
          match resOpt with
          | none => return (none, h1)
          | some resSum =>
            match resSum with
            | .inl _ => return (some none, h1)
            | .inr (msgIdx, mo') =>
              let bk1 := fsMultiHsGetBookAt h1 sIdx
              let sCorr1 := bk1.1
              let cnt1 := bk1.2.1
              let trs1 := bk1.2.2
              let drop :=
                match matched with
                | none => msgIdx
                | some entry => entry.1
              let trs' := fsTransFilterE L trs1 drop
              let h4 := fsMultiHsSetBookAt h1 sIdx (sCorr1, (cnt1, trs'))
              let outE :=
                match mo' with
                | none =>
                  match rec0 with
                  | none => none
                  | some r => some (some (.inr sIdx, msgIdx, cRecMsg r))
                | some m => some (some (.inr sIdx, msgIdx, m))
              match outE with
              | none => return (none, h4)
              | some v => return (some v, h4)

@[expose] def fsMultiCommitC {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (_ctxE : Expr OO Γ' (cGsTy mVpTy))
    (_pE : Expr OO Γ' .bool)
    (_oldE newE : Expr OO Γ' mVpTy) :
    Comp OO IIM Γ' (.prod (.opt mVpTy) mHsTy) :=
  rdsl do
    return (some newE, hE)

@[expose] def unliftMultiEntryE {Γ'}
    (entryE : Expr OO Γ' (.opt (.sum (.base .rs) .nat))) :
    Expr OO Γ' (.opt (.base .rs)) :=
  rdslExpr =>
    match entryE with
    | none => none
    | some sumV =>
      match sumV with
      | .inl rs => some rs
      | .inr _ => none

@[expose] def unliftMultiVRE (L : ℕ) {Γ'}
    (vRE : Expr OO Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO Γ' (.list .nat)) :
    Expr OO Γ' (.tbl (.opt (.base .rs))) :=
  rdslExpr =>
    letE (vRE, rngE) fun (vR0, rng0) =>
      foldrB L rng0 (tconst none) fun t acc =>
        tset acc t (unliftMultiEntryE (tget vR0 t))

@[expose] def fsMultiRevealC (L : ℕ) (mo : Mode) (la : Bool) {Γ'}
    (hE : Expr OO Γ' mHsTy)
    (_ctxE : Expr OO Γ' (cGsTy mVpTy))
    (_pE : Expr OO Γ' .bool)
    (vpE : Expr OO Γ' mVpTy) :
    Comp OO IIM Γ' (.prod (.opt psTy) mHsTy) :=
  if la then
    rdsl do
      (h0, vp0) ← return (hE, vpE)
      let ssOptOpt :=
        match vpVS vp0 with
        | none => some none
        | some ssv =>
          match ssv with
          | .inl ss => some (some ss)
          | .inr _ => none
      match ssOptOpt with
      | none => return (none, h0)
      | some ssReal =>
        let rStarAbort :=
          match tget (vpVR vp0) (nat mo.tStar) with
          | none => false
          | some rsv =>
            match rsv with
            | .inl _ => false
            | .inr _ => true
        if rStarAbort then
          return (none, h0)
        else
          rng ← rangeListC (O' := OO) (I' := IIM) L
          let vR' := unliftMultiVRE L (vpVR vp0) rng
          return (some (realPartyE vp0 (vpΓ vp0) (vpRoot vp0) ssReal vR'), h0)
  else
    rdsl do
      (h0, vp0) ← return (hE, vpE)
      (ssOptOpt, h1) ←
        match vpVS vp0 with
        | none => return (some none, h0)
        | some ssv =>
          match ssv with
          | .inl ss => return (some (some ss), h0)
          | .inr sIdx =>
            csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
            match csOpt with
            | none => return (none, h0)
            | some ss =>
              let bk0 := fsMultiHsGetBookAt h0 sIdx
              return (some (some ss), fsMultiHsSetBookAt h0 sIdx (true, bk0.2))
      match ssOptOpt with
      | none => return (none, h1)
      | some ssReal =>
        let rStarAbort :=
          match tget (vpVR vp0) (nat mo.tStar) with
          | none => false
          | some rsv =>
            match rsv with
            | .inl _ => false
            | .inr _ => true
        if rStarAbort then
          return (none, h1)
        else
          rng ← rangeListC (O' := OO) (I' := IIM) L
          let vR' := unliftMultiVRE L (vpVR vp0) rng
          return (some (realPartyE vp0 (vpΓ vp0) (vpRoot vp0) ssReal vR'), h1)

/-- Costed multi-session `HooksC` bundle for `redFSAuthMultiStage2Prog`. -/
@[expose] def hooksFSMultiC (L B Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    HooksC OO IIM (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) mHsTy where
  startSend := fsMultiStartSendC L mo
  startRecv := fsMultiStartRecvC L mo gMain
  fsSend := fsMultiFsSendC Δcka la
  fsRecv := fsMultiFsRecvC L B la Δcka
  commit := fsMultiCommitC
  reveal := fsMultiRevealC L mo la

@[expose] def initFSMultiEStateC (L : ℕ) (mo : Mode) {Γ'} (bE : Expr OO Γ' .bool) :
    Comp OO IIM Γ' mEsTy :=
  rdsl do
    b0 ← return bE
    kr ← sample (O := OO) (I := IIM) CKASamp.kr ()
    kc ← sample (O := OO) (I := IIM) CKASamp.kc ()
    ((σ, kVal, sid), h1) ←
      rootFSMultiC L mo fsMultiHsEmptyE 0
        (Expr.op (O := OO) CKAOp.lamI ())
        (Expr.op (O := OO) CKAOp.prngInit kr)
    let regP := regSessOptMultiE L h1 sid
    let optIdx := regP.1
    let h2 := regP.2
    let ssv0 : Expr OO _ (.sum (.base .ss) .nat) :=
      match optIdx with
      | none => .inl (Expr.op (O := OO) CKAOp.fsInitSender kVal)
      | some sIdx => .inr sIdx
    let rsv0 : Expr OO _ (.sum (.base .rs) .nat) :=
      match optIdx with
      | none => .inl (Expr.op (O := OO) CKAOp.fsInitReceiver kVal)
      | some sIdx => .inr sIdx
    let pAB := mkPartiesE
      (Expr.op (O := OO) CKAOp.ckaInitA kc)
      (Expr.op (O := OO) CKAOp.ckaInitB kc)
      σ ssv0 rsv0
    return (esMk (cGsInitE (vpT := mVpTy) pAB.1 pAB.2 b0) h2 false)

def isHonestHdrFSMultiE {Γ'} (hE : Expr OO Γ' mHsTy) (hdrE : Expr OO Γ' hdrTy) :
    Expr OO Γ' .bool :=
  rdslExpr =>
    letE (hE, hdrE) fun (h0, hdr0) =>
      match tget (fsMultiHsCache h0) hdr0.1 with
      | none => false
      | some (tCached, _) =>
        match hdr0.2 with
        | none => false
        | some tn0 => Expr.op (O := OO) CKAOp.eqT (tCached, tn0)

@[expose] def finishFSMultiE (L Δ : ℕ) (pol : Policy) (la : Bool) {Γ'}
    (es : Expr OO Γ' mEsTy) : Expr OO Γ' .bool :=
  if la then fsMultiHsLfWin (esH es)
  else authOutE L Δ pol es

/-- Stage-2 multi-session `redFSAuth` reduction (`gMain = true` for honest-header mode, `false` for forged-header mode). -/
def redFSAuthMultiStage2Prog (L B Δcka qep maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO IIM
      (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := mEsTy
  init := rdsl [_] do
    es ← initFSMultiEStateC L (raw ⟨true, tL, t⟩) false
    return ((), es)
  handle :=
    if gMain then
      rdsl [es0, q0] do
        implEC (raw (hooksFSMultiC L B Δcka ⟨true, tL, t⟩ true la)) L (raw (2 + Δcka)) qep maxSkip
          (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) es0 q0
    else
      rdsl [es0, q0] do
        let wasWin := cGsWin (esG es0)
        (out, es') ← implEC (raw (hooksFSMultiC L B Δcka ⟨true, tL, t⟩ false la)) L (raw (2 + Δcka))
          qep maxSkip (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) es0 q0
        let suppressHonestWin :=
          match q0 with
          | .inl qL =>
            match qL with
            | .inl _ => false
            | .inr x => isHonestHdrFSMultiE (esH es0) x.2.1
          | .inr _ => false
        let esFinal :=
          if !wasWin && cGsWin (esG es') && suppressHonestWin then
            esSetG es' (cGsSetWin (esG es') false)
          else es'
        return (out, esFinal)
  finish := rdsl [es, _] do
    return (finishFSMultiE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) la es)


local notation "Ex" => Expr OO
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)

@[simp] theorem lookupMultiFC_queries (L : ℕ) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (ikE : Ex Γ' (.base .i)) :
    (withSmps lookupMultiFC L hE ikE).queries w (fun _ => 0) = 0 := by
  simp [lookupMultiFC, Comp.queries]

@[simp] theorem rootFSMultiC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig)) :
    (withSmps rootFSMultiC L mo hE tE ikE σE).queries w (fun _ => 0) = 0 := by
  simp [rootFSMultiC, Comp.queries]

@[simp] theorem fsMultiStartSendC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig))
    (rE : Ex Γ' (.opt (.base .ccoins))) :
    (withSmps fsMultiStartSendC L mo hE ctxE pE tE γE σE rE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiStartSendC, Comp.queries]

@[simp] theorem fsMultiStartRecvC_queries (L : ℕ) (mo : Mode) (gMain : Bool) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig))
    (tnE : Ex Γ' (.base .t)) :
    (withSmps fsMultiStartRecvC L mo gMain hE ctxE pE tE γE σE tnE).queries w (fun _ => 0) = 0 := by
  cases gMain <;> simp [fsMultiStartRecvC, Comp.queries]

@[simp] theorem fsMultiFsSendC_queries (Δcka : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (ssvE : Ex Γ' (.sum (.base .ss) .nat)) (hdrE : Ex Γ' hdrTy)
    (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).queries
      (fun _ => 1) (fun _ => 0) = if la then 1 else 2 := by
  cases la <;> simp [fsMultiFsSendC, Comp.queries]

@[simp] theorem fsMultiFsSendC_decQueries (Δcka : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (ssvE : Ex Γ' (.sum (.base .ss) .nat)) (hdrE : Ex Γ' hdrTy)
    (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).queries
      fsHdrDecWt (fun _ => 0) = 0 := by
  cases la <;> simp [fsMultiFsSendC, fsHdrDecWt, Comp.queries]

@[simp] theorem fsMultiFsRecvC_queries (L B : ℕ) (la : Bool) (Δcka : ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy)) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (rsvE : Ex Γ' (.sum (.base .rs) .nat)) (hdrE : Ex Γ' hdrTy)
    (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsMultiFsRecvC L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).queries
      (fun _ => 1) (fun _ => 0) = (if la then 1 else 2) := by
  cases la <;> simp [fsMultiFsRecvC, Comp.queries]

end HooksFSMultiC

@[expose, reducible] def FSMultiSpec (SS RS T M E : Type) :=
  OracleSpec.sigma (fun _ : ℕ => FSAEAD.spec SS RS (Header T) M E)

structure FSMultiBook (T E : Type) where
  sCorr : Bool := false
  fsCount : ℕ := 0
  fsTrans : List (ℕ × Header T × E) := []

structure FSMultiState (T Sig K I E : Type) where
  cache : ℕ → Option (T × Sig × K × Option ℕ) := fun _ => none
  table : List (I × K) := []
  sessions : List I := []
  book : ℕ → Option (FSMultiBook T E) := fun _ => none
  lfWin : Bool := false

@[expose] def fsMultiHsEnc (h : FSMultiState T RSt K I E) :
    (fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  (h.cache, h.table, h.sessions,
   (fun sIdx => (h.book sIdx).map fun b => (b.sCorr, b.fsCount, b.fsTrans)),
   h.lfWin)

@[expose] def fsMultiHsDec (v : (fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) :
    FSMultiState T RSt K I E :=
  { cache := v.1
    table := v.2.1
    sessions := v.2.2.1
    book := fun sIdx => (v.2.2.2.1 sIdx).map fun b => ⟨b.1, b.2.1, b.2.2⟩
    lfWin := v.2.2.2.2 }

@[simp] theorem fsMultiHsDec_fsMultiHsEnc (h : FSMultiState T RSt K I E) :
    fsMultiHsDec (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)
      (fsMultiHsEnc h) = h := by
  cases h with
  | mk ca tb se bk lw =>
    simp only [fsMultiHsEnc, fsMultiHsDec, FSMultiState.mk.injEq, true_and, and_true]
    funext sIdx
    cases bk sIdx <;> rfl

@[simp] theorem fsMultiHsEnc_fsMultiHsDec
    (v : (fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) :
    fsMultiHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)
      (fsMultiHsDec v) = v := by
  rcases v with ⟨ca, tb, se, bk, lw⟩
  simp only [fsMultiHsEnc, fsMultiHsDec, Prod.mk.injEq, true_and, and_true]
  funext sIdx
  rcases bk sIdx with _ | ⟨sc, cnt, tr⟩ <;> rfl

@[expose] def liftFSMulti {Sig K I : Type} (sIdx : ℕ) {α : Type}
    (x : FSAEAD.AdversaryComp SS RS (Header T) M E α) :
    HM (FSMultiSpec SS RS T M E) (FSMultiState T Sig K I E) α :=
  let liftImpl : QueryImpl (unifSpec + FSAEAD.spec SS RS (Header T) M E)
      (TComp (FSMultiSpec SS RS T M E)) := fun
    | .inl n => query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n)
    | .inr q => query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q⟩)
  StateT.lift (simulateQ liftImpl x)

@[expose] def lookupMultiF [DecidableEq I] [SampleableType K] {Sig : Type} (Ik : I) :
    HM (FSMultiSpec SS RS T M E) (FSMultiState T Sig K I E) K := do
  match (← get).table.lookup Ik with
  | some k => return k
  | none =>
    let k ← StateT.lift (sampleT K)
    modify fun s => { s with table := (Ik, k) :: s.table }
    return k

@[expose] def regSessMulti [DecidableEq I] {Sig : Type} (Ik : I) :
    HM (FSMultiSpec SS RS T M E) (FSMultiState T Sig K I E) ℕ := do
  let s ← get
  if Ik ∈ s.sessions then return s.sessions.idxOf Ik
  else
    set { s with sessions := s.sessions ++ [Ik] }
    return s.sessions.length

@[expose] def regSessOptMulti [DecidableEq I] {Sig : Type} (sid : Option I) :
    HM (FSMultiSpec SS RS T M E) (FSMultiState T Sig K I E) (Option ℕ) :=
  match sid with
  | none => pure none
  | some Ik => some <$> regSessMulti Ik

@[expose] def rootFSMulti [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (mo : Mode) (t : ℕ) (Ik : I) (σ : RSt) :
    HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) (RSt × K × Option I) := do
  if mo.tStar < t then
    let p := prng.up σ Ik
    return (p.1, p.2, none)
  else if t = mo.tStar then
    if mo.tL.isSome && t = mo.tH then
      let Ir ← StateT.lift (sampleT I)
      let k ← StateT.lift (sampleT K)
      return ((prng.up σ Ir).1, k, some Ir)
    else
      let k ← lookupMultiF Ik
      return ((prng.up σ Ik).1, k, some Ik)
  else if mo.tL.isSome && t = mo.tH then
    let Ir ← StateT.lift (sampleT I)
    let p := prng.up σ Ir
    return (p.1, p.2, none)
  else
    let p := prng.up σ Ik
    return (p.1, p.2, none)

@[expose] def hooksFSMulti [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    Hooks (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ) where
  startSend _ _ t γ σ r := do
    let coins ← match r with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ coins
    let (σ', k, sid) ← rootFSMulti prng mo t c.2.2 σ
    let optIdx ← regSessOptMulti sid
    modify fun s => { s with cache := Function.update s.cache t (some (c.2.1, σ', k, optIdx)) }
    let ssv : SS ⊕ ℕ := match optIdx with
      | none => .inl (fs.initSender k)
      | some sIdx => .inr sIdx
    return some (c.1, c.2.1, σ', ssv)
  startRecv _ _ t γ σ Tn := do
    let honest := match (← get).cache t with
      | some (Tc, σc, k, optIdx) => if Tc = Tn then some (σc, k, optIdx) else none
      | none => none
    match honest with
    | some (σc, k, optIdx) =>
      let rsv : RS ⊕ ℕ := match optIdx with
        | none => .inl (fs.initReceiver k)
        | some sIdx => .inr sIdx
      return some (some ((cka.receive γ Tn).1, σc, rsv))
    | none =>
      if gMain then return some none
      else if mo.auth && t = mo.tStar then
        if mo.tL.isSome && mo.tStar = mo.tH then return none
        let kk := cka.receive γ Tn
        let _ ← lookupMultiF kk.2
        let sIdx ← regSessMulti kk.2
        return some (some (kk.1, (prng.up σ kk.2).1, .inr sIdx))
      else return some none
  fsSend ctx P _ ssv h m pair := do
    match ssv with
    | .inl ss =>
      let o := fs.send ss h m
      return some (.inl o.1, o.2)
    | .inr sIdx =>
      let s ← get
      let bk := (s.book sIdx).getD {}
      let ok ← if !(ctx.safeCh (2 + Δcka) P) && !bk.sCorr then do
          if la then pure false
          else
            match ← liftFSMulti sIdx (FSAEAD.corruptSenderQuery (ReceiverState := RS)
                (AssocData := Header T) (Message := M) (Ciphertext := E)) with
            | none => pure false
            | some _ =>
              modify fun s =>
                let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }
              pure true
        else pure true
      if !ok then return none
      let e? ← match pair with
        | some (m₀, m₁) =>
          liftFSMulti sIdx (FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS)
            h m₀ m₁)
        | none =>
          liftFSMulti sIdx (FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS) h m)
      match e? with
      | none => return none
      | some e =>
        modify fun s =>
          let b := (s.book sIdx).getD {}
          let cnt' := b.fsCount + 1
          let b' : FSMultiBook T E := { b with fsCount := cnt', fsTrans := (cnt', h, e) :: b.fsTrans }
          { s with book := Function.update s.book sIdx (some b') }
        return some (.inr sIdx, e)
  fsRecv ctx _ t0 rsv h e rec := do
    match rsv with
    | .inl rs => return some ((fs.receive rs h e).map fun o => (.inl o.1, o.2.1, o.2.2))
    | .inr sIdx =>
      let s ← get
      let bk := (s.book sIdx).getD {}
      let matched := bk.fsTrans.find? (fun x => x.2 == (h, e))
      let ok ← if matched.isNone && !(SM.healedBy ctx.tL (2 + Δcka) t0) && !bk.sCorr then
          if la then pure false
          else do
            match ← liftFSMulti sIdx (FSAEAD.corruptSenderQuery (ReceiverState := RS)
                (AssocData := Header T) (Message := M) (Ciphertext := E)) with
            | none => pure false
            | some _ =>
              modify fun s =>
                let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }
              pure true
        else pure true
      if !ok then return none
      let res ← if matched.isSome then
          liftFSMulti sIdx (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) h e)
        else
          liftFSMulti sIdx (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) h e)
      match res with
      | none => return none
      | some .rejected => return some none
      | some (.accepted i mo') =>
        let s1 ← get
        let bk1 := (s1.book sIdx).getD {}
        if la && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
          modify fun s => { s with lfWin := true }
          return none
        else
          let drop := (matched.map (·.1)).getD i
          modify fun s =>
            let b := (s.book sIdx).getD {}
            let b' : FSMultiBook T E := { b with fsTrans := b.fsTrans.filter (·.1 != drop) }
            { s with book := Function.update s.book sIdx (some b') }
          match mo', rec with
          | some m, _ => return some (some (.inr sIdx, i, m))
          | none, some r => return some (some (.inr sIdx, i, r.msg))
          | none, none => return none
  commit _ _ _ new := pure (some new)
  reveal _ _ vp := do
    let vS? : Option (Option SS) ← match vp.vS with
      | none => pure (some none)
      | some (.inl ss) => pure (some (some ss))
      | some (.inr sIdx) =>
        if la then pure none
        else do
          match ← liftFSMulti sIdx (FSAEAD.corruptSenderQuery (ReceiverState := RS)
              (AssocData := Header T) (Message := M) (Ciphertext := E)) with
          | none => pure none
          | some ss =>
            modify fun s =>
              let b := (s.book sIdx).getD {}
              { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }
            pure (some (some ss))
    match vS? with
    | none => return none
    | some vS =>
      let abortRecv := match vp.vR mo.tStar with
        | some (.inr _) => true
        | _ => false
      if abortRecv then return none
      else
        let vR : ℕ → Option RS := fun t =>
          match vp.vR t with
          | some (.inl rs) => some rs
          | _ => none
        return some (realParty vp vp.γ vp.root vS vR)

@[expose] def initFSMultiRaw [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (mo : Mode) (b : Bool) :
    TComp (FSMultiSpec SS RS T M E)
      (EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
        (FSMultiState T RSt K I E)) := do
  let kr ← sampleT KR
  let kc ← sampleT KC
  let ((σ, k, sid), h₁) ←
    (rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
      prng mo 0 lam (prng.init kr)).run {}
  let (optIdx, h₂) ←
    (regSessOptMulti (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) sid).run h₁
  let ssv0 : SS ⊕ ℕ := match optIdx with
    | none => .inl (fs.initSender k)
    | some sIdx => .inr sIdx
  let rsv0 : RS ⊕ ℕ := match optIdx with
    | none => .inl (fs.initReceiver k)
    | some sIdx => .inr sIdx
  let pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ ssv0 rsv0
  return {
    g := { st := fun | .A => pAB.1 | .B => pAB.2, b := b }
    h := h₂ }


local notation "MSpec" => FSMultiSpec SS RS T M E
local notation "FSM" => FSMultiState T RSt K I E
local notation "VPM" => VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)
local notation "CtxM" => Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E
local notation "ESM" => EState VPM M (Header T × E) FSM

@[expose] def FSMultiHBounded (L : ℕ) (h : FSMultiState T RSt K I E) : Prop :=
  h.table.length ≤ L ∧ h.sessions.length ≤ L ∧
    ∀ sIdx bk, h.book sIdx = some bk → bk.fsTrans.length ≤ L

def FSMultiHBoundedPost (L : ℕ) (h : FSMultiState T RSt K I E) : Prop :=
  ∀ sIdx bk, h.book sIdx = some bk → bk.fsTrans.length ≤ L

@[expose, reducible] def fsMultiVpEnc (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) :
    (fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (RSt := RSt)
    (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := .base .γ) (svT := .base .sig)
    (ssvT := .sum (.base .ss) .nat) (rsvT := .sum (.base .rs) .nat) vp

/-- Combined engine and hook-state invariant for `redFSAuthMultiStage2` across `q` remaining queries. -/
structure FSMultiEngineInv (L B q : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiState T RSt K I E)) : Prop where
  sm : SMEngineInv L B q es.g
  table_le : es.h.table.length + q ≤ B + 1
  sessions_le : es.h.sessions.length + q ≤ B + 1
  fsTrans_le : ∀ sIdx bk, es.h.book sIdx = some bk → bk.fsTrans.length + q ≤ B
  tcur_le : ∀ P : Party, (es.g.st P).tcur + q ≤ B
  vR_none_of_gt : ∀ (P : Party) (t : ℕ), (es.g.st P).tcur < t → (es.g.st P).vR t = none


theorem FSMultiEngineInv.mono {L B q q' : ℕ} {es : ESM}
    (hq : q' ≤ q) (h : FSMultiEngineInv L B q es) : FSMultiEngineInv L B q' es :=
  ⟨h.sm.mono hq, by have := h.table_le; bound_solve, by have := h.sessions_le; bound_solve,
    fun sIdx bk hbk => by have := h.fsTrans_le sIdx bk hbk; bound_solve,
    fun P => by have := h.tcur_le P; bound_solve, h.vR_none_of_gt⟩

theorem FSMultiEngineInv.toFSMultiHBounded {L B q : ℕ} {es : ESM}
    (h : FSMultiEngineInv L B (q + 1) es) : FSMultiHBounded L es.h :=
  ⟨by have := h.table_le; have := h.sm.b_succ_le; bound_solve,
   by have := h.sessions_le; have := h.sm.b_succ_le; bound_solve,
   fun sIdx bk hbk => by have := h.fsTrans_le sIdx bk hbk; have := h.sm.b_succ_le; bound_solve⟩

theorem FSMultiEngineInv.vR_none_of_le_L {L B q : ℕ} {es : ESM}
    (h : FSMultiEngineInv L B q es) (P : Party) (t : ℕ) (ht : L ≤ t) : (es.g.st P).vR t = none :=
  h.vR_none_of_gt P t (by have := h.tcur_le P; have := h.sm.b_succ_le; bound_solve)

section MultiInitHelpers

variable
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mHsTy" => fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => fsMultiSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "transEntryTy" => fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsMDec" =>
  fsMultiHsDec (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)
local notation "hsMEnc" =>
  fsMultiHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)
local notation "vpMEnc" =>
  fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E)
local notation "Ex" => Expr OO
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "opE" o:term:max a:term:max : term => `(Expr.op (O := OO) $o $a)

private theorem sample_fsm_eval {Γ'} (s : CKASamp) [SampleableType ((IIM).smp.sTy s).denote]
    (hEq : (IIM).smp.samp s () = ($ᵗ ((IIM).smp.sTy s).denote)) (ρ : Env Γ') :
    (@Comp.sample _ _ _ OO IIM Γ' s .unit).eval ρ =
      (sampleT ((IIM).smp.sTy s).denote : TComp MSpec _) := by
  cases s <;>
    (simp only [Comp.eval, fsaeadMultiHeaderAdIface, prngSamplers, ckaSamplers, sampleT] at hEq ⊢
     rw [hEq]; exact liftP_eq_liftM IIM (fun _ => rfl) _)

private theorem fsMultiHsSetSessions_eval {Γ'}
    (hE : Ex Γ' mHsTy) (seE : Ex Γ' (.list (.base .i))) (ρ : Env Γ')
    (h : FSM) (hh : hE.eval ρ = hsMEnc h) :
    (fsMultiHsSetSessions hE seE).eval ρ = hsMEnc { h with sessions := seE.eval ρ } := by
  simp [fsMultiHsSetSessions, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
    fsMultiHsBook, fsMultiHsLfWin, fsMultiHsEnc, hh, Expr.eval]

private theorem lookupMultiFC_eval [DecidableEq I] [SampleableType K]
    (heqI : eqI = (· == ·)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) {Γ'} (hE : Ex Γ' mHsTy) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) (hL : h.table.length ≤ L) :
    (withSmps lookupMultiFC L hE ikE).eval ρ =
      Prod.map id hsMEnc <$>
        (lookupMultiF (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS)
          (M := M) (E := E) (ikE.eval ρ)).run h ∧
    ∀ res ∈ support ((lookupMultiF (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS)
        (M := M) (E := E) (ikE.eval ρ)).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧ res.2.book = h.book := by
  unfold lookupMultiFC lookupMultiF; rw [eval_bind_ret]
  set Ik : I := ikE.eval ρ
  rw [show (Expr.pair hE ikE).eval ρ = (hsMEnc h, Ik) by simp [Expr.eval, hh, Ik]]
  set ρ₁ := Env.cons (t := .prod mHsTy (.base CKASort.i)) (hsMEnc h, Ik) ρ
  have hTbl : (tableLookupE L (fsMultiHsTable (.fst (O := OO) .v0)) (.snd .v0)).eval ρ₁ =
      h.table.lookup Ik :=
    tableLookupE_eval heqI L (fsMultiHsTable (.fst .v0)) (.snd .v0) ρ₁
      (by simpa [ρ₁, fsMultiHsTable, fsMultiHsEnc, Expr.eval, Expr.v0] using hL)
  rw [eval_caseOpt, hTbl]
  rcases hlk : h.table.lookup Ik with _ | k
  · refine ⟨?_, fun res hmem => by supp_norm [hlk]; bound_solve⟩
    simp only [hlk, eval_bind, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, pure_bind, bind_assoc, map_bind]
    rw [sample_fsm_eval CKASamp.k hSampK]
    exact bind_congr fun k' => by
      simp [ρ₁, Comp.eval, fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
        fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin, fsMultiHsEnc, Prod.map, Expr.eval, Expr.v0, Expr.v1]
  · exact ⟨by simp [ρ₁, hlk, Comp.eval, StateT.run_bind, StateT.run_get, StateT.run_pure,
        pure_bind, Prod.map, Expr.eval, Expr.v0, Expr.v1],
      fun res hmem => by supp_norm [hlk]; bound_solve⟩

private theorem regSessMultiE_eval_pair [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) {Γ'} (hE : Ex Γ' mHsTy) (ikE : Ex Γ' (.base .i))
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) (hL : h.sessions.length ≤ L) :
    ((regSessMulti (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
        (ikE.eval ρ)).run h) =
      pure (let p := (regSessMultiE L hE ikE).eval ρ; (p.1, hsMDec p.2)) ∧
    let p := (regSessMultiE L hE ikE).eval ρ
    p.2 = hsMEnc (hsMDec p.2) ∧ (hsMDec p.2).table = h.table ∧
    (hsMDec p.2).sessions.length ≤ h.sessions.length + 1 ∧ (hsMDec p.2).book = h.book := by
  unfold regSessMulti regSessMultiE; rw [letE_eval]
  set Ik : I := ikE.eval ρ
  rw [show (Expr.pair hE ikE).eval ρ = (hsMEnc h, Ik) by simp [Expr.eval, hh, Ik]]
  set ρ₁ := Env.cons (t := .prod mHsTy (.base CKASort.i)) (hsMEnc h, Ik) ρ
  have hS : (fsMultiHsSessions (.fst (O := OO) .v0)).eval ρ₁ = h.sessions := rfl
  have hIk : (Expr.snd (O := OO) .v0).eval ρ₁ = Ik := rfl
  have hMem := sessionsMemE_eval heqI L (fsMultiHsSessions (.fst .v0)) (.snd .v0) ρ₁ (hS ▸ hL)
  have hIdx := sessionsIdxOfE_eval heqI L (fsMultiHsSessions (.fst .v0)) (.snd .v0) ρ₁ (hS ▸ hL)
  have hLen := sessionsLenE_eval L (fsMultiHsSessions (.fst .v0)) ρ₁ (hS ▸ hL)
  have hApp := sessionsAppendOneE_eval L (fsMultiHsSessions (.fst .v0)) (.snd .v0) ρ₁ (hS ▸ hL)
  rw [hS, hIk] at hMem hIdx hApp; rw [hS] at hLen
  rw [ite_eval, hMem]
  by_cases hm : Ik ∈ h.sessions
  · simp only [hm, decide_true, ↓reduceIte, pair_eval, hIdx]
    rw [show (Expr.fst (Expr.v0 (O := OO))).eval ρ₁ = hsMEnc h from rfl, fsMultiHsDec_fsMultiHsEnc]
    simp [hm, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, pair_eval, hLen]
    rw [show (fsMultiHsSetSessions (O := OO) (.fst .v0)
          (sessionsAppendOneE L (fsMultiHsSessions (.fst .v0)) (.snd .v0))).eval ρ₁ =
          hsMEnc { h with sessions := h.sessions ++ [Ik] } by
        rw [fsMultiHsSetSessions_eval _ _ ρ₁ h rfl, hApp], fsMultiHsDec_fsMultiHsEnc]
    simp [hm, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]

private theorem regSessOptMultiE_eval_pair [DecidableEq I] (heqI : eqI = (· == ·))
    (L : ℕ) {Γ'} (hE : Ex Γ' mHsTy) (sidE : Ex Γ' (.opt (.base .i)))
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) (hL : h.sessions.length ≤ L) :
    ((regSessOptMulti (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
        (sidE.eval ρ)).run h) =
      pure (let p := (regSessOptMultiE L hE sidE).eval ρ; (p.1, hsMDec p.2)) ∧
    let p := (regSessOptMultiE L hE sidE).eval ρ
    p.2 = hsMEnc (hsMDec p.2) ∧ (hsMDec p.2).table = h.table ∧
    (hsMDec p.2).sessions.length ≤ h.sessions.length + 1 ∧ (hsMDec p.2).book = h.book := by
  unfold regSessOptMulti regSessOptMultiE; rw [letE_eval]
  rcases hsid : sidE.eval ρ with _ | Ik
  · simp [hsid, hh, StateT.run_pure, Expr.eval, Expr.v0]
  · simp only [hsid, Expr.eval, hh]
    set ρ₁ := Env.cons (t := .base CKASort.i) Ik (.cons (t := .prod mHsTy (.opt (.base CKASort.i))) (hsMEnc h, some Ik) ρ)
    have hReg := regSessMultiE_eval_pair heqI L (.fst (O := OO) .v1) .v0 ρ₁ h rfl hL
    change (regSessMulti Ik).run h = _ ∧ _ at hReg
    exact ⟨by rw [StateT.run_map, hReg.1, map_pure]; rfl, hReg.2⟩

private theorem rootFSMultiC_eval [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRNGS) (hPrngUp : prngUp = prng.up) (heqI : eqI = (· == ·))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) (mo : Mode) {Γ'} (hE : Ex Γ' mHsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig))
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) (hL : h.table.length ≤ L) :
    (withSmps rootFSMultiC L mo hE tE ikE σE).eval ρ =
      Prod.map id hsMEnc <$>
        (rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
          prng mo (tE.eval ρ) (ikE.eval ρ) (σE.eval ρ)).run h ∧
    ∀ res ∈ support ((rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng mo (tE.eval ρ) (ikE.eval ρ) (σE.eval ρ)).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧ res.2.book = h.book := by
  unfold rootFSMultiC rootFSMulti; rw [eval_bind_ret]
  set t : ℕ := tE.eval ρ; set Ik : I := ikE.eval ρ; set σ : RSt := σE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair ikE σE))).eval ρ = (hsMEnc h, t, Ik, σ) by
    simp [Expr.eval, hh, t, Ik, σ]]
  set ρ₁ := Env.cons (t := .prod mHsTy (.prod .nat (.prod (.base CKASort.i) (.base CKASort.sig)))) (hsMEnc h, t, Ik, σ) ρ
  rw [eval_ite]; change (if decide (mo.tStar < t) = true then _ else _) = _ ∧ _
  by_cases hgt : mo.tStar < t
  · exact ⟨by simp [ρ₁, hgt, Comp.eval, StateT.run_pure, hPrngUp, Prod.map, Expr.eval, Expr.v0],
      fun res hm => by supp_norm [hgt]; bound_solve⟩
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
    change (if decide (t = mo.tStar) = true then _ else _) = _ ∧ _
    by_cases hts : t = mo.tStar
    · simp only [hts, decide_true, ↓reduceIte]; rw [eval_ite]
      change (if (mo.tL.isSome && decide (t = mo.tH)) = true then _ else _) = _ ∧ _
      rw [hts]
      by_cases htH : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · refine ⟨?_, fun res hm => by supp_norm [htH]; bound_solve⟩
        simp only [htH, ↓reduceIte, eval_bind, sample_fsm_eval CKASamp.i hSampI,
          StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun Ir => ?_
        rw [sample_fsm_eval CKASamp.k hSampK]
        exact bind_congr fun k => by
          simp [ρ₁, Comp.eval, hPrngUp, Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      · simp only [htH, Bool.false_eq_true, ↓reduceIte]
        have hLk := lookupMultiFC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) heqI hSampK L (.fst (O := OO) .v0) (.fst (.snd (.snd .v0))) ρ₁ h rfl hL
        change _ = Prod.map id hsMEnc <$> (lookupMultiF Ik).run h ∧ _ at hLk
        have hLk2 := hLk.2
        refine ⟨?_, fun res hm => by supp_norm [htH]; exact hLk2 _ ‹_›⟩
        rw [eval_bind, hLk.1, StateT.run_bind, bind_map_left, map_bind]
        exact bind_congr fun ⟨k, h'⟩ => by
          simp [ρ₁, Comp.eval, StateT.run_pure, hPrngUp, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [hts, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
      change (if (mo.tL.isSome && decide (t = mo.tH)) = true then _ else _) = _ ∧ _
      by_cases htH : (mo.tL.isSome && decide (t = mo.tH)) = true
      · refine ⟨?_, fun res hm => by supp_norm [htH]; bound_solve⟩
        simp only [htH, ↓reduceIte, eval_bind, sample_fsm_eval CKASamp.i hSampI,
          StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind]
        exact bind_congr fun Ir => by
          simp [ρ₁, Comp.eval, hPrngUp, Prod.map, Expr.eval, Expr.v0, Expr.v1]
      · exact ⟨by simp [ρ₁, htH, Comp.eval, StateT.run_pure, hPrngUp, Prod.map, Expr.eval, Expr.v0],
          fun res hm => by supp_norm [htH]; bound_solve⟩

theorem initFSMultiEStateC_eval [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hPrngInit : prngInit = prng.init) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (heqI : eqI = (· == ·))
    (hSampKR : sampKR = ($ᵗ KR : ProbComp KR)) (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L : ℕ) (mo : Mode) {Γ'} (bE : Ex Γ' .bool) (ρ : Env Γ') :
    (withSmps initFSMultiEStateC L mo bE).eval ρ =
      esEnc vpMEnc hsMEnc <$> initFSMultiRaw cka prng fs lam mo (bE.eval ρ) := by
  unfold initFSMultiEStateC initFSMultiRaw; rw [eval_bind_ret]
  set b : Bool := bE.eval ρ
  set ρ₁ := Env.cons (t := (.bool : Ty S)) b ρ
  rw [eval_bind, sample_fsm_eval CKASamp.kr hSampKR, map_bind]
  refine bind_congr fun kr => ?_
  set ρ₂ := Env.cons (t := (.base CKASort.kr : Ty S)) kr ρ₁
  rw [eval_bind, sample_fsm_eval CKASamp.kc hSampKC, map_bind]
  refine bind_congr fun kc => ?_
  set ρ₃ := Env.cons (t := (.base CKASort.kc : Ty S)) kc ρ₂
  have hRoot := rootFSMultiC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    prng hPrngUp heqI hSampI hSampK L mo (fsMultiHsEmptyE (O := OO)) (.nat 0)
    (opE CKAOp.lamI .unit) (opE CKAOp.prngInit .v1)
    ρ₃ ({} : FSM) rfl (Nat.zero_le L)
  rw [show (opE CKAOp.prngInit .v1).eval ρ₃ = prng.init kr by
    simp [ρ₃, ρ₂, hPrngInit, Expr.eval, Expr.v1]] at hRoot
  change _ = Prod.map id hsMEnc <$> (rootFSMulti prng mo 0 lam (prng.init kr)).run {} ∧ _ at hRoot
  rw [eval_bind, hRoot.1, bind_map_left, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨σ, k, sid⟩, h₁⟩ hmemR => ?_
  have hSesL₁ : h₁.sessions.length ≤ L := by
    have := (hRoot.2 ((σ, k, sid), h₁) hmemR).2.1; dsimp only at this; rw [this]; exact Nat.zero_le L
  set ρ₄ := Env.cons (t := .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) mHsTy) ((σ, (k, sid)), hsMEnc h₁) ρ₃
  set regE : Ex _ (.prod (.opt .nat) mHsTy) :=
    regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))
  have hReg := regSessOptMultiE_eval_pair heqI L (.snd (O := OO) .v0) (.snd (.snd (.fst .v0))) ρ₄ h₁ rfl hSesL₁
  rcases hRegPair : regE.eval ρ₄ with ⟨optIdx, h₂_enc⟩
  change (regSessOptMulti sid).run h₁ = _ ∧ _ at hReg
  rw [show (regSessOptMultiE L (.snd (O := OO) .v0) (.snd (.snd (.fst .v0)))).eval ρ₄ = (optIdx, h₂_enc)
    from hRegPair] at hReg
  dsimp only; rw [hReg.1]; simp only [pure_bind, map_pure]
  change (Comp.ret _).eval ρ₄ = _; rw [eval_ret]
  set ssv0E : Ex _ (.sum (.base .ss) .nat) :=
    .caseOpt (.fst regE) (.inl (opE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)
  set rsv0E : Ex _ (.sum (.base .rs) .nat) :=
    .caseOpt (.fst regE) (.inl (opE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0)
  let ssv0 : SS ⊕ ℕ := optIdx.elim (.inl (fs.initSender k)) .inr
  let rsv0 : RS ⊕ ℕ := optIdx.elim (.inl (fs.initReceiver k)) .inr
  let pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ ssv0 rsv0
  have hSsv0E : ssv0E.eval ρ₄ = ssv0 := by
    dsimp only [ssv0E, ssv0, Expr.eval]; rw [hRegPair]; cases optIdx <;> simp [ρ₄, hFsInitS, Expr.eval, Expr.v0]
  have hRsv0E : rsv0E.eval ρ₄ = rsv0 := by
    dsimp only [rsv0E, rsv0, Expr.eval]; rw [hRegPair]; cases optIdx <;> simp [ρ₄, hFsInitR, Expr.eval, Expr.v0]
  set mkPE := mkPartiesE (O' := OO) (γvT := .base .γ) (svT := .base .sig)
    (ssvT := .sum (.base .ss) .nat) (rsvT := .sum (.base .rs) .nat)
    (opE CKAOp.ckaInitA .v1) (opE CKAOp.ckaInitB .v1)
    (.fst (.fst .v0)) ssv0E rsv0E
  have hMkP' : mkPE.eval ρ₄ = (vpMEnc pAB.1, vpMEnc pAB.2) := by
    rw [mkPartiesE_eval]
    simp [hSsv0E, hRsv0E, ρ₄, ρ₃, ρ₂, ρ₁, hInitA, hInitB, pAB, fsMultiVpEnc,
      Prod.map, Expr.eval, Expr.v0, Expr.v1]
  have hGs := cGsInitE_eval vpMEnc (O' := OO) (.fst mkPE) (.snd mkPE) .v3 ρ₄ pAB.1 pAB.2
    (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
  have hh2 : (Expr.snd regE).eval ρ₄ = hsMEnc (hsMDec h₂_enc) := by rw [snd_eval, hRegPair]; exact hReg.2.1
  have hb3 : (Expr.v3 (O := OO)).eval ρ₄ = b := rfl
  simp only [esMk, pair_eval, hGs, hh2, hb3]
  dsimp only [pAB, ssv0, rsv0]
  clear pAB ssv0 rsv0 hRegPair hReg hSsv0E hRsv0E hMkP' hGs hh2 hb3
  cases optIdx <;> rfl

theorem finishFSMultiE_eval (L B Δ : ℕ) (pol : Policy) (la : Bool) {Γ'}
    (esE : Ex Γ' (fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E))
    (ρ : Env Γ') (es : ESM) (hInv : SMEngineInv L B 0 es.g)
    (hes : esE.eval ρ = esEnc vpMEnc hsMEnc es) :
    (finishFSMultiE L Δ pol la esE).eval ρ = (if la then es.h.lfWin else authOut Δ pol es) := by
  unfold finishFSMultiE
  cases la
  · exact authOutE_eval vpMEnc hsMEnc L Δ pol esE ρ es
      hInv.toBoundedEngine.leaks_le hInv.toBoundedEngine.corrs_le hes
  · simp only [↓reduceIte, fsMultiHsLfWin, esH, Expr.eval, hes, esEnc, fsMultiHsEnc]

end MultiInitHelpers

private theorem lookupMultiF_preserve [DecidableEq I] [SampleableType K] (ik : I) (h : FSM) :
    ∀ res ∈ support ((lookupMultiF (T := T) (Sig := RSt) (SS := SS) (RS := RS) (M := M) (E := E) ik).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧ res.2.book = h.book := by
  intro res hmem; unfold lookupMultiF at hmem
  rcases hlk : h.table.lookup ik with _ | k <;> (supp_norm [hlk]; bound_solve)

private theorem regSessMulti_preserve [DecidableEq I] (Ik : I) (h : FSM) :
    ∀ res ∈ support ((regSessMulti (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) Ik).run h),
      res.2.table = h.table ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧ res.2.book = h.book := by
  intro res hmem; unfold regSessMulti at hmem
  by_cases hm : Ik ∈ h.sessions <;> (supp_norm [hm]; simp)

private theorem regSessOptMulti_preserve [DecidableEq I] (sid : Option I) (h : FSM) :
    ∀ res ∈ support ((regSessOptMulti (T := T) (Sig := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) sid).run h),
      res.2.table = h.table ∧ res.2.sessions.length ≤ h.sessions.length + 1 ∧ res.2.book = h.book := by
  rcases sid with _ | Ik
  · intro res hmem; supp_norm [regSessOptMulti]; bound_solve
  · intro ⟨optIdx, h'⟩ hmem
    unfold regSessOptMulti at hmem
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hmem; supp_norm
    exact regSessMulti_preserve Ik h _ ‹_›

private theorem rootFSMulti_preserve [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRNGS) (mo : Mode) (t : ℕ) (ik : I) (σ : RSt) (h : FSM) :
    ∀ res ∈ support ((rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo t ik σ).run h),
      res.2.table.length ≤ h.table.length + 1 ∧ res.2.sessions = h.sessions ∧ res.2.book = h.book := by
  intro res hmem; unfold rootFSMulti at hmem
  split_ifs at hmem
  all_goals try (supp_norm; bound_solve)
  supp_norm; exact lookupMultiF_preserve ik h _ ‹_›

theorem initFSMultiRaw_inv [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (b : Bool)
    {L B qAdv : ℕ} (hqB : qAdv ≤ B) (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    ∀ es₀ ∈ support (initFSMultiRaw cka prng fs lam mo b),
      FSMultiEngineInv L B qAdv es₀ ∧ es₀.g.b = b := by
  intro es₀ hmem; unfold initFSMultiRaw at hmem; supp_norm
  obtain ⟨hT1, hS1, hB1'⟩ := rootFSMulti_preserve prng mo 0 lam _ {} _ ‹_ ∈ support ((rootFSMulti prng mo 0 lam _).run {})›
  obtain ⟨hT2, hS2, hB2⟩ := regSessOptMulti_preserve _ _ _ ‹_ ∈ support ((regSessOptMulti _).run _)›
  refine ⟨(SMEngineInv.init _ b hB1 hBB).mono hqB,
    by dsimp only at hT1 hT2 ⊢; rw [hT2]; change _ ≤ 0 + 1 at hT1; bound_solve,
    by dsimp only at hS1 hS2 ⊢; rw [hS1] at hS2; change _ ≤ 0 + 1 at hS2; bound_solve,
    (fun sIdx bk hbk => by dsimp only at hB1' hB2 hbk; rw [hB2, hB1'] at hbk; cases hbk),
    (fun P => by cases P <;> simpa [mkParties] using hqB),
    fun P t ht => by cases P <;> (simp only [mkParties] at ht ⊢; try simp [Nat.ne_of_gt ht])⟩

@[expose] def hooksFSMultiL [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    Hooks (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ) :=
  { hooksFSMulti cka prng fs Δcka mo gMain la with
    reveal := fun _ _ vp => do
      let vS? : Option (Option SS) ← match vp.vS with
        | none => pure (some none)
        | some (.inl ss) => pure (some (some ss))
        | some (.inr sIdx) =>
          if la then pure none
          else do
            match ← liftFSMulti sIdx (FSAEAD.corruptSenderQuery (ReceiverState := RS)
                (AssocData := Header T) (Message := M) (Ciphertext := E)) with
            | none => pure none
            | some ss =>
              modify fun s =>
                let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }
              pure (some (some ss))
      match vS? with
      | none => return none
      | some vS =>
        let abortRecv := match vp.vR mo.tStar with
          | some (.inr _) => true
          | _ => false
        if abortRecv then return none
        else
          let vR : ℕ → Option RS := fun t =>
            if t < L then
              match vp.vR t with
              | some (.inl rs) => some rs
              | _ => none
            else none
          return some (realParty vp vp.γ vp.root vS vR) }


section HooksFSMultiEval

variable
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mHsTy" => fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => fsMultiSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "transEntryTy" => fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsMDec" =>
  fsMultiHsDec (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)
local notation "hsMEnc" =>
  fsMultiHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (SS := SS) (RS := RS) (M := M)
local notation "vpMEnc" =>
  fsMultiVpEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E)
local notation "Ex" => Expr OO
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "opE" o:term:max a:term:max : term => `(Expr.op (O := OO) $o $a)

private theorem fsMultiHsGetBookAt_eval {Γ'} (hE : Ex Γ' mHsTy) (sIdxE : Ex Γ' .nat)
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) :
    (fsMultiHsGetBookAt hE sIdxE).eval ρ =
      let b := (h.book (sIdxE.eval ρ)).getD {}; (b.sCorr, b.fsCount, b.fsTrans) := by
  unfold fsMultiHsGetBookAt
  simp only [fsMultiHsBook, fsMultiHsEnc, hh, Expr.eval, Expr.v0, Env.get_cons_zero]
  rcases h.book (sIdxE.eval ρ) with _ | ⟨sc, cnt, tr⟩ <;> rfl

private theorem fsMultiHsSetBookAt_eval {Γ'} (hE : Ex Γ' mHsTy) (sIdxE : Ex Γ' .nat)
    (entryE : Ex Γ' mBookTy) (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h)
    {sc : Bool} {cnt : ℕ} {tr : List (ℕ × Header T × E)} (hentry : entryE.eval ρ = (sc, cnt, tr)) :
    (fsMultiHsSetBookAt hE sIdxE entryE).eval ρ =
      hsMEnc { h with book := Function.update h.book (sIdxE.eval ρ) (some ⟨sc, cnt, tr⟩) } := by
  unfold fsMultiHsSetBookAt fsMultiHsMk
  simp only [pair_eval, tset_eval_eq_update, some_eval, hentry, fsMultiHsCache, fsMultiHsTable,
    fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin, fst_eval, snd_eval, hh, fsMultiHsEnc,
    Prod.mk.injEq, true_and, and_true]
  funext i; by_cases hi : i = sIdxE.eval ρ <;> simp [Function.update, hi]

private theorem fsMultiHsSetCache_eval {Γ'} (hE : Ex Γ' mHsTy)
    (caE : Ex Γ' (.tbl (.opt (fsMultiCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E))))
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) :
    (fsMultiHsSetCache hE caE).eval ρ = hsMEnc { h with cache := caE.eval ρ } := by
  simp [fsMultiHsSetCache, fsMultiHsMk, fsMultiHsTable, fsMultiHsSessions,
    fsMultiHsBook, fsMultiHsLfWin, fsMultiHsEnc, hh, Expr.eval]

private theorem fsMultiHsSetLfWin_eval {Γ'} (hE : Ex Γ' mHsTy) (lwE : Ex Γ' .bool)
    (ρ : Env Γ') (h : FSM) (hh : hE.eval ρ = hsMEnc h) :
    (fsMultiHsSetLfWin hE lwE).eval ρ = hsMEnc { h with lfWin := lwE.eval ρ } := by
  simp [fsMultiHsSetLfWin, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
    fsMultiHsSessions, fsMultiHsBook, fsMultiHsEnc, hh, Expr.eval]

private theorem fsMultiStartSendC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (hSend : ckaSend = cka.send) (hPrngUp : prngUp = prng.up) (hFsInitS : fsInitSender = fs.initSender)
    (heqI : eqI = (· == ·)) (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ))
    (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) (ρ : Env Γ')
    (h : FSM) (ctx : CtxM) (P : Party) (hHB : FSMultiHBounded L h) (hh : hE.eval ρ = hsMEnc h) :
    (withSmps fsMultiStartSendC L mo hE ctxE pE tE γE σE rE).eval ρ =
      Prod.map id hsMEnc <$>
        ((hooksFSMulti cka prng fs Δcka mo gMain la).startSend ctx P
          (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (rE.eval ρ)).run h := by
  unfold fsMultiStartSendC; rw [eval_bind_ret]
  set t : ℕ := tE.eval ρ; set γ : Γ := γE.eval ρ
  set σ : RSt := σE.eval ρ; set r : Option CCoins := rE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair γE (.pair σE rE)))).eval ρ = (hsMEnc h, t, γ, σ, r) by
    simp [Expr.eval, hh, t, γ, σ, r]]
  set ρ₁ := Env.cons (t := .prod mHsTy (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))) (hsMEnc h, t, γ, σ, r) ρ
  have hStep1 :
      (Comp.caseOpt (O := OO) (I := IIM) (.snd (.snd (.snd (.snd .v0))))
        (@Comp.sample _ _ _ OO IIM _ CKASamp.ccoins .unit) (.ret .v0)).eval ρ₁ =
      (match r with | some c => pure c | none => (sampleT CCoins : TComp MSpec CCoins)) := by
    rcases r with _ | c
    · exact sample_fsm_eval CKASamp.ccoins hSampCCoins ρ₁
    · rfl
  have hRHS :
      ((hooksFSMulti cka prng fs Δcka mo gMain la).startSend ctx P t γ σ r).run h =
      ((match r with | some c => pure c | none => (sampleT CCoins : TComp MSpec CCoins)) >>=
        fun coins =>
          (do
            let c := cka.send γ coins
            let (σ', k, sid) ← rootFSMulti prng mo t c.2.2 σ
            let optIdx ← regSessOptMulti sid
            modify fun (s : FSM) => { s with cache := Function.update s.cache t (some (c.2.1, σ', k, optIdx)) }
            return some (c.1, c.2.1, σ', match optIdx with
              | none => (Sum.inl (fs.initSender k) : SS ⊕ ℕ) | some sIdx => Sum.inr sIdx)).run h) := by
    unfold hooksFSMulti; dsimp only
    rcases r with _ | c <;> simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
  rw [eval_bind, hStep1, hRHS, map_bind]
  refine bind_congr fun coins => ?_
  set ρ₂ := Env.cons (t := .base CKASort.ccoins) coins ρ₁
  have hRoot := rootFSMultiC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    prng hPrngUp heqI hSampI hSampK L mo (.fst (O := OO) .v1) (.fst (.snd .v1))
    (.snd (.snd (opE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
    (.fst (.snd (.snd (.snd .v1)))) ρ₂ h rfl hHB.1
  rw [show (Expr.snd (.snd (opE CKAOp.ckaSend
        (.pair (.fst (.snd (.snd .v1))) .v0)))).eval ρ₂ = (cka.send γ coins).2.2 by
      simp [ρ₂, ρ₁, hSend, Expr.eval, Expr.v0, Expr.v1]] at hRoot
  change _ = Prod.map id hsMEnc <$> (rootFSMulti prng mo t (cka.send γ coins).2.2 σ).run h ∧ _ at hRoot
  rw [eval_bind, hRoot.1, StateT.run_bind, bind_map_left, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨σ', k, sid⟩, h₁⟩ hmemRoot => ?_
  have hSesL₁ : h₁.sessions.length ≤ L := (hRoot.2 ((σ', k, sid), h₁) hmemRoot).2.1 ▸ hHB.2.1
  set ρ₃ := Env.cons (t := .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) mHsTy) ((σ', k, sid), hsMEnc h₁) ρ₂
  set regE : Ex _ (.prod (.opt .nat) mHsTy) :=
    regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))
  have hReg := regSessOptMultiE_eval_pair heqI L (.snd (O := OO) .v0) (.snd (.snd (.fst .v0))) ρ₃ h₁ rfl hSesL₁
  rcases hRegPair : regE.eval ρ₃ with ⟨optIdx, h₂_enc⟩
  change (regSessOptMulti sid).run h₁ = _ ∧ _ at hReg
  rw [show (regSessOptMultiE L (.snd (O := OO) .v0) (.snd (.snd (.fst .v0)))).eval ρ₃ = (optIdx, h₂_enc)
    from hRegPair] at hReg
  rw [StateT.run_bind, hReg.1]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, map_pure, Prod.map, id_eq]
  change (Comp.ret _).eval ρ₃ = _
  have hRegFst : (Expr.fst regE).eval ρ₃ = optIdx := by rw [fst_eval, hRegPair]
  have hRegSnd : (Expr.snd regE).eval ρ₃ = h₂_enc := by rw [snd_eval, hRegPair]
  rw [eval_ret, pair_eval, fsMultiHsSetCache_eval _ _ ρ₃ (hsMDec h₂_enc) (hRegSnd.trans hReg.2.1)]
  congr 1; congr 1
  · rw [some_eval, pair_eval, pair_eval, pair_eval]
    have hCO : ∀ {α β} (e : Ex _ (.opt α)) (n : Ex _ β) (s : Ex (α :: _) β),
        (Expr.caseOpt e n s).eval ρ₃ = match e.eval ρ₃ with | none => n.eval ρ₃ | some x => s.eval (.cons x ρ₃) :=
      fun e _ _ => by dsimp only [Expr.eval]; cases e.eval ρ₃ <;> rfl
    rw [hCO, hRegFst]
    cases optIdx <;> simp [ρ₃, ρ₂, ρ₁, hSend, hFsInitS, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero]
  · congr 1; simp only [tset_eval_eq_update]
    rw [show (fsMultiHsCache (.snd regE)).eval ρ₃ = (hsMDec h₂_enc).cache by
          unfold fsMultiHsCache; rw [fst_eval, hRegSnd]; rfl,
        show (Expr.some (.pair (.fst (.snd (opE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1))))
            (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0))) (.fst regE))))).eval ρ₃ =
            some ((cka.send γ coins).2.1, σ', k, optIdx) by
          rw [some_eval, pair_eval, pair_eval, pair_eval, hRegFst]
          simp [ρ₃, ρ₂, ρ₁, hSend, Expr.eval, Expr.v0, Expr.v1, Expr.v2]]; rfl

private theorem fsMultiStartRecvC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitR : fsInitReceiver = fs.initReceiver)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ))
    (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) (ρ : Env Γ')
    (h : FSM) (ctx : CtxM) (P : Party) (hHB : FSMultiHBounded L h) (hh : hE.eval ρ = hsMEnc h) :
    (withSmps fsMultiStartRecvC L mo gMain hE ctxE pE tE γE σE tnE).eval ρ =
      Prod.map id hsMEnc <$>
        ((hooksFSMulti cka prng fs Δcka mo gMain la).startRecv ctx P
          (tE.eval ρ) (γE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  unfold fsMultiStartRecvC hooksFSMulti; dsimp only; rw [eval_bind_ret]
  set t : ℕ := tE.eval ρ; set γ : Γ := γE.eval ρ
  set σ : RSt := σE.eval ρ; set Tn : T := tnE.eval ρ
  rw [show (Expr.pair hE (.pair tE (.pair γE (.pair σE tnE)))).eval ρ = (hsMEnc h, t, γ, σ, Tn) by
    simp [Expr.eval, hh, t, γ, σ, Tn]]
  set ρ₁ := Env.cons (t := .prod mHsTy (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.base CKASort.t))))) (hsMEnc h, t, γ, σ, Tn) ρ
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  generalize hcNone : Comp.ite (O := OO) (I := IIM) (.bool gMain) (.ret (.pair (.some .none) (.fst .v0))) _ = cNone
  have hNoneBranch : cNone.eval ρ₁ =
      Prod.map id hsMEnc <$>
        ((if gMain = true then pure (some none)
          else if (mo.auth && decide (t = mo.tStar)) = true then
            if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
            else do
              let _ ← lookupMultiF (cka.receive γ Tn).2
              let sIdx ← regSessMulti (cka.receive γ Tn).2
              pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1,
                (Sum.inr sIdx : RS ⊕ ℕ))))
          else pure (some none) : HM MSpec FSM _).run h) := by
    rw [← hcNone, eval_ite]
    cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval]; rw [eval_ite]
      change (if (mo.auth && decide (t = mo.tStar)) = true then _ else _) = _
      by_cases hc1 : (mo.auth && decide (t = mo.tStar)) = true
      · simp only [hc1, ↓reduceIte]; rw [eval_ite]
        change (if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then _ else _) = _
        by_cases hc2 : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
        · simp [hc2, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          have hLk := lookupMultiFC_eval (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
            (sampI := sampI) heqI hSampK L (.fst (O := OO) .v0)
            (.snd (opE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))))) ρ₁ h rfl hHB.1
          rw [show (Expr.snd (opE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))))).eval ρ₁ =
              (cka.receive γ Tn).2 by simp [ρ₁, hRecv, Expr.eval, Expr.v0]] at hLk
          rw [eval_bind, hLk.1, StateT.run_bind, bind_map_left, map_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨k', h₁⟩ hmemLk => ?_
          set ρ₂ := Env.cons (t := .prod (.base CKASort.k) mHsTy) (k', hsMEnc h₁) ρ₁
          set regE : Ex _ (.prod .nat mHsTy) := regSessMultiE L (.snd .v0)
            (.snd (opE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
          have hReg := regSessMultiE_eval_pair heqI L (.snd (O := OO) .v0)
            (.snd (opE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
            ρ₂ h₁ rfl ((hLk.2 (k', h₁) hmemLk).2.1 ▸ hHB.2.1)
          rw [show (Expr.snd (opE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))))).eval ρ₂ =
              (cka.receive γ Tn).2 by simp [ρ₂, ρ₁, hRecv, Expr.eval, Expr.v1]] at hReg
          rcases hRegPair : regE.eval ρ₂ with ⟨sIdx, h₂_enc⟩
          rw [show (regSessMultiE L (.snd (O := OO) .v0) _).eval ρ₂ = (sIdx, h₂_enc) from hRegPair] at hReg
          rw [StateT.run_bind, hReg.1]; simp only [pure_bind, StateT.run_pure, map_pure, Prod.map, id_eq]
          change (Comp.ret _).eval ρ₂ = _; rw [eval_ret]; dsimp only [Expr.eval]; erw [hRegPair]
          exact congrArg pure (Prod.ext (by simp [ρ₂, ρ₁, hRecv, hPrngUp, Expr.eval, Expr.v1]) hReg.2.1)
      · simp [hc1, ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
    · simp [ρ₁, StateT.run_pure, Comp.eval, Prod.map, Expr.eval, Expr.v0]
  have hHonEval : (Expr.caseOpt (O := OO) (.tget (fsMultiHsCache (.fst .v0)) (.fst (.snd .v0))) .none
      (.ite (opE CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
        (.some (.snd .v0)) .none)).eval ρ₁ =
      match h.cache t with
      | some (Tc, σc, k, optIdx) => if Tc = Tn then some (σc, k, optIdx) else none
      | none => none := by
    rcases hcache : h.cache t with _ | ⟨Tc, _, _, _⟩
    · simp [ρ₁, hcache, fsMultiHsCache, fsMultiHsEnc, Expr.eval, Expr.v0]
    · by_cases hEq : Tc = Tn <;>
        simp [ρ₁, hcache, hEq, heqT, fsMultiHsCache, fsMultiHsEnc, Expr.eval, Expr.v0, Expr.v1]
  rw [eval_caseOpt, hHonEval]
  rcases hcache : h.cache t with _ | ⟨Tc, σc, k, optIdx⟩
  · exact hNoneBranch
  · by_cases hEq : Tc = Tn
    · simp only [hEq, ↓reduceIte, eval_ret, StateT.run_pure]
      cases optIdx <;> simp [ρ₁, hRecv, hFsInitR, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [hEq, ↓reduceIte]; exact hNoneBranch

@[expose] def liftFSMultiRaw (sIdx : ℕ) {α : Type}
    (x : FSAEAD.AdversaryComp SS RS (Header T) M E α) :
    TComp (FSMultiSpec SS RS T M E) α :=
  simulateQ (fun
    | .inl n => query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n)
    | .inr q => query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q⟩)) x

theorem liftFSMulti_eq (sIdx : ℕ) {α : Type}
    (x : FSAEAD.AdversaryComp SS RS (Header T) M E α) :
    liftFSMulti (T := T) (Sig := RSt) (K := K) (I := I) sIdx x =
      StateT.lift (liftFSMultiRaw sIdx x) := rfl

theorem query_fsMulti_tr_eval {Γ'}
    (arg : Ex Γ' (.prod .nat (.prod hdrTy (.base .msg)))) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.tr arg).eval ρ =
      liftFSMultiRaw (arg.eval ρ).1
        (FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS)
          (arg.eval ρ).2.1 (arg.eval ρ).2.2) := by
  simp [Comp.eval, fsaeadMultiHeaderAdIface, liftFSMultiRaw, FSAEAD.transmitQuery]

theorem query_fsMulti_ch_eval {Γ'}
    (arg : Ex Γ' (.prod .nat (.prod hdrTy (.prod (.base .msg) (.base .msg))))) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.ch arg).eval ρ =
      liftFSMultiRaw (arg.eval ρ).1
        (FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS)
          (arg.eval ρ).2.1 (arg.eval ρ).2.2.1 (arg.eval ρ).2.2.2) := by
  simp [Comp.eval, fsaeadMultiHeaderAdIface, liftFSMultiRaw, FSAEAD.challengeQuery]

theorem query_fsMulti_cs_eval {Γ'}
    (arg : Ex Γ' (.prod .nat .unit)) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.cs arg).eval ρ =
      liftFSMultiRaw (arg.eval ρ).1
        (FSAEAD.corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
          (AssocData := Header T) (Message := M) (Ciphertext := E)) := by
  simp [Comp.eval, fsaeadMultiHeaderAdIface, liftFSMultiRaw, FSAEAD.corruptSenderQuery]

theorem query_fsMulti_dl_eval {Γ'}
    (arg : Ex Γ' (.prod .nat hdrCtTy)) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.dl arg).eval ρ =
      Option.map fsHdrRrEnc <$>
        liftFSMultiRaw (arg.eval ρ).1
          (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS)
            (arg.eval ρ).2.1 (arg.eval ρ).2.2) := by
  simp [Comp.eval, fsaeadMultiHeaderAdIface, liftFSMultiRaw, FSAEAD.deliverQuery]

theorem query_fsMulti_ij_eval {Γ'}
    (arg : Ex Γ' (.prod .nat hdrCtTy)) (ρ : Env Γ') :
    (@Comp.query _ _ _ OO IIM Γ' FSHdrTag.ij arg).eval ρ =
      Option.map fsHdrRrEnc <$>
        liftFSMultiRaw (arg.eval ρ).1
          (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS)
            (arg.eval ρ).2.1 (arg.eval ρ).2.2) := by
  simp [Comp.eval, fsaeadMultiHeaderAdIface, liftFSMultiRaw, FSAEAD.injectQuery]


private theorem fsMultiFsSendC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (hFsSend : fsSend = fs.send)
    (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (ssvE : Ex Γ' (.sum (.base .ss) .nat)) (hdrE : Ex Γ' hdrTy)
    (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (h : FSM) (ctx : CtxM) (P : Party)
    (hh : hE.eval ρ = hsMEnc h) (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx) (hp : pE.eval ρ = partyEnc P) :
    (withSmps fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ =
      Prod.map id hsMEnc <$>
        ((hooksFSMulti cka prng fs Δcka mo gMain la).fsSend ctx P (tE.eval ρ)
          (ssvE.eval ρ) (hdrE.eval ρ) (mE.eval ρ) (pairE.eval ρ)).run h := by
  unfold fsMultiFsSendC hooksFSMulti; dsimp only
  set ssv : SS ⊕ ℕ := ssvE.eval ρ; set hdr : Header T := hdrE.eval ρ
  set m : M := mE.eval ρ; set pair : Option (M × M) := pairE.eval ρ
  have h0 : (Expr.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))).eval ρ =
      (hsMEnc h, cGsEnc vpMEnc ctx, partyEnc P, ssv, hdr, m, pair) := by
    simp [Expr.eval, hh, hctx, hp, ssv, hdr, m, pair]
  set ρ₁ := Env.cons (t := .prod mHsTy (.prod (cGsTy mVpTy) (.prod .bool (.prod (.sum (.base CKASort.ss) .nat) (.prod hdrTy (.prod (.base CKASort.msg) (.opt (.prod (.base CKASort.msg) (.base CKASort.msg))))))))) (hsMEnc h, cGsEnc vpMEnc ctx, partyEnc P, ssv, hdr, m, pair) ρ
  rcases ssv with ss | sIdx
  · cases la <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]
       rw [eval_bind_ret, h0, eval_caseSum_inl rfl, eval_ret]
       simp [StateT.run_pure, hFsSend, Prod.map, Expr.eval, Expr.v0, Expr.v1])
  · set ρ₂ := Env.cons (t := .nat) sIdx ρ₁
    set bk := (h.book sIdx).getD {}
    have hSafe := cSafeChE_eval vpMEnc (O' := OO) (2 + Δcka)
      (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) ρ₂ ctx P rfl rfl
    have hBk0 := fsMultiHsGetBookAt_eval (.fst (O := OO) .v1) .v0 ρ₂ h rfl
    have hCond : (Expr.and (.not (cSafeChE (2 + Δcka) (.fst (.snd (Expr.v1 (O := OO))))
        (.fst (.snd (.snd .v1))))) (.not (.fst (fsMultiHsGetBookAt (.fst .v1) .v0)))).eval ρ₂ =
        (!(ctx.safeCh (2 + Δcka) P) && !bk.sCorr) := by
      rw [and_eval, not_eval, not_eval, hSafe, fst_eval, hBk0]; rfl
    let mSendCore : HM MSpec FSM (Option ((SS ⊕ ℕ) × E)) := do
      let e? ← match pair with
        | some (m₀, m₁) => liftFSMulti sIdx (FSAEAD.challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
        | none => liftFSMulti sIdx (FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
      match e? with
      | none => return none
      | some e =>
        modify fun (s : FSM) =>
          let b := (s.book sIdx).getD {}; let cnt' := b.fsCount + 1
          { s with book := Function.update s.book sIdx (some { b with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b.fsTrans }) }
        return some (.inr sIdx, e)
    have hSendCore : ∀ {Γ''} (ρ' : Env Γ'') (h₁ : FSM)
        (pairE' : Ex Γ'' (.opt (.prod (.base .msg) (.base .msg))))
        (sIdxE0 : Ex Γ'' .nat) (hdrE0 : Ex Γ'' hdrTy) (mE0 : Ex Γ'' (.base .msg))
        (sIdxE1 : Ex ((.prod (.base .msg) (.base .msg)) :: Γ'') .nat)
        (hdrE1 : Ex ((.prod (.base .msg) (.base .msg)) :: Γ'') hdrTy)
        (h1E2 : Ex ((.opt (.base .ct)) :: Γ'') mHsTy)
        (h1E3 : Ex ((.base .ct) :: (.opt (.base .ct)) :: Γ'') mHsTy)
        (sIdxE3 : Ex ((.base .ct) :: (.opt (.base .ct)) :: Γ'') .nat)
        (hdrE3 : Ex ((.base .ct) :: (.opt (.base .ct)) :: Γ'') hdrTy),
        pairE'.eval ρ' = pair → sIdxE0.eval ρ' = sIdx → hdrE0.eval ρ' = hdr → mE0.eval ρ' = m →
        (∀ p, sIdxE1.eval (.cons p ρ') = sIdx) → (∀ p, hdrE1.eval (.cons p ρ') = hdr) →
        h1E2.eval (.cons none ρ') = hsMEnc h₁ →
        (∀ ct, h1E3.eval (.cons ct (.cons (some ct) ρ')) = hsMEnc h₁) →
        (∀ ct, sIdxE3.eval (.cons ct (.cons (some ct) ρ')) = sIdx) →
        (∀ ct, hdrE3.eval (.cons ct (.cons (some ct) ρ')) = hdr) →
        (Comp.bind (O := OO) (I := IIM)
          (.caseOpt pairE'
            (@Comp.query _ _ _ OO IIM _ FSHdrTag.tr (.pair sIdxE0 (.pair hdrE0 mE0)))
            (@Comp.query _ _ _ OO IIM _ FSHdrTag.ch (.pair sIdxE1 (.pair hdrE1 .v0))))
          (.caseOpt .v0 (.ret (.pair .none h1E2))
            (.ret (.pair (.some (.pair (Expr.inr (t := .base CKASort.ss) sIdxE3) .v0))
              (fsMultiHsSetBookAt h1E3 sIdxE3
                (.pair (.fst (fsMultiHsGetBookAt h1E3 sIdxE3))
                  (.pair (.add (.fst (.snd (fsMultiHsGetBookAt h1E3 sIdxE3))) (.nat 1))
                    (.cons (.pair (.add (.fst (.snd (fsMultiHsGetBookAt h1E3 sIdxE3))) (.nat 1))
                      (.pair hdrE3 .v0))
                      (.snd (.snd (fsMultiHsGetBookAt h1E3 sIdxE3))))))))))).eval ρ' =
        Prod.map id hsMEnc <$> mSendCore.run h₁ := by
      intro Γ'' ρ' h₁ pairE' sIdxE0 hdrE0 mE0 sIdxE1 hdrE1 h1E2 h1E3 sIdxE3 hdrE3
        hpair hs0 hhdr0 hm0 hs1 hhdr1 hh2 hh3 hs3 hhdr3
      rw [eval_bind]; dsimp only [mSendCore]
      rcases pair with _ | ⟨m₀, m₁⟩ <;>
      ( first | (rw [eval_caseOpt_none hpair, query_fsMulti_tr_eval]; simp only [Expr.eval, hs0, hhdr0, hm0])
              | (rw [eval_caseOpt_some hpair, query_fsMulti_ch_eval]; simp only [Expr.eval, Expr.v0, hs1, hhdr1])
        simp only [liftFSMulti_eq, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun e? => ?_
        rcases e? with _ | ct
        · rw [eval_caseOpt_none rfl, eval_ret, pair_eval, hh2]
          simp [StateT.run_pure, Prod.map, Expr.eval]
        · rw [eval_caseOpt_some rfl, eval_ret, pair_eval]
          have hBk1 := fsMultiHsGetBookAt_eval h1E3 sIdxE3 _ h₁ (hh3 ct)
          rw [hs3 ct] at hBk1
          rw [fsMultiHsSetBookAt_eval h1E3 sIdxE3 _ _ h₁ (hh3 ct)
            (sc := ((h₁.book sIdx).getD {}).sCorr) (cnt := ((h₁.book sIdx).getD {}).fsCount + 1)
            (tr := (((h₁.book sIdx).getD {}).fsCount + 1, hdr, ct) :: ((h₁.book sIdx).getD {}).fsTrans)
            (by rw [pair_eval, pair_eval, fst_eval, hBk1]; simp [Expr.eval, Expr.v0, hBk1, hhdr3 ct])]
          rw [hs3 ct]; simp [StateT.run_modify, Prod.map, Expr.eval, Expr.v0, hs3])
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_bind_ret, h0, eval_caseSum_inr rfl, eval_bind, eval_ite, hCond]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      generalize hcRest : Comp.ite (O := OO) (I := IIM) (.not (.fst .v0)) (.ret (.pair .none (.snd .v0))) _ = cRest
      have hSendTrue : ∀ (h₁ : FSM), cRest.eval (.cons (true, hsMEnc h₁) ρ₂) =
          Prod.map id hsMEnc <$> mSendCore.run h₁ := fun h₁ => by
        rw [← hcRest, eval_ite]; change (if false = true then _ else _) = _
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hSendCore _ h₁ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
          rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      dsimp only [bk]
      by_cases hc : (!(ctx.safeCh (2 + Δcka) P) && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [hc, ↓reduceIte, eval_bind, query_fsMulti_cs_eval, liftFSMulti_eq,
          StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind, Expr.eval, Expr.v0]
        refine bind_congr fun cs? => ?_
        rcases cs? with _ | ss'
        · rw [eval_caseOpt_none rfl, eval_ret, pure_bind, ← hcRest, eval_ite]
          change (if true = true then _ else _) = _; simp only [↓reduceIte, eval_ret]; rfl
        · rw [eval_caseOpt_some rfl, eval_ret, pure_bind]
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          set ρ_cs := Env.cons (t := .base CKASort.ss) ss' (.cons (t := .opt (.base CKASort.ss)) (some ss') ρ₂)
          have hBkCs := fsMultiHsGetBookAt_eval (.fst (Expr.v3 (O := OO))) .v2 ρ_cs h rfl
          let h' : FSM := { h with book := Function.update h.book sIdx (some { bk with sCorr := true }) }
          rw [show (Expr.pair (O := OO) (.bool true) _).eval ρ_cs = (true, hsMEnc h') by
            rw [pair_eval, fsMultiHsSetBookAt_eval (.fst (Expr.v3 (O := OO))) .v2 _ ρ_cs h rfl
              (sc := true) (cnt := bk.fsCount) (tr := bk.fsTrans) (by simp only [Expr.eval, hBkCs]; rfl)]; rfl]
          exact hSendTrue h'
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval_ret, pure_bind]; exact hSendTrue h
    · simp only [↓reduceIte]
      rw [eval_bind_ret, h0, eval_caseSum_inr rfl, eval_ite, hCond]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only [bk]
      by_cases hc : (!(ctx.safeCh (2 + Δcka) P) && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [hc, ↓reduceIte, eval_ret, pair_eval]; rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        exact hSendCore ρ₂ h _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
          rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem fsMultiFsRecv_inr_state_post [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : CtxM) (P : Party) (t0 sIdx : ℕ) (hdr : Header T) (e : E)
    (rec_ : Option (Record M (Header T × E))) (h : FSM)
    {res : Option (Option ((RS ⊕ ℕ) × ℕ × M)) × FSM}
    (hmem : res ∈ support
      (((hooksFSMulti cka prng fs Δcka mo gMain la).fsRecv ctx P t0 (.inr sIdx) hdr e rec_).run h)) :
    res.2.table = h.table ∧ res.2.sessions = h.sessions ∧
    ∀ j, ((res.2.book j).getD {}).fsTrans.length ≤ ((h.book j).getD {}).fsTrans.length := by
  rcases res with ⟨out, h'⟩
  unfold hooksFSMulti at hmem; dsimp only at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  set matched : Option (ℕ × Header T × E) := ((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))
  have hAfterOk : ∀ (h1 : FSM),
      (h1.table = h.table ∧ h1.sessions = h.sessions ∧
        ∀ j, ((h1.book j).getD {}).fsTrans.length ≤ ((h.book j).getD {}).fsTrans.length) →
      (out, h') ∈ support ((do
        let qres ← if matched.isSome then
            liftFSMulti sIdx (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
          else liftFSMulti sIdx (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
        match qres with
        | none => return none
        | some .rejected => return some none
        | some (.accepted i mo') =>
          let s1 ← get
          let bk1 := (s1.book sIdx).getD {}
          if la && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
            modify fun (s : FSM) => { s with lfWin := true }; return none
          else
            let drop := (matched.map (·.1)).getD i
            modify fun (s : FSM) =>
              let b := (s.book sIdx).getD {}
              { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
            match mo', rec_ with
            | some m, _ => return some (some ((Sum.inr sIdx : RS ⊕ ℕ), i, m))
            | none, some r => return some (some ((Sum.inr sIdx : RS ⊕ ℕ), i, r.msg))
            | none, none => return none : HM MSpec FSM _).run h1) →
      h'.table = h.table ∧ h'.sessions = h.sessions ∧
        ∀ j, ((h'.book j).getD {}).fsTrans.length ≤ ((h.book j).getD {}).fsTrans.length := by
    intro h1 hStep1 hm
    split_ifs at hm <;>
    ( rw [StateT.run_bind, mem_support_bind_iff] at hm
      obtain ⟨⟨qres, h0⟩, hq, hm⟩ := hm
      simp only [liftFSMulti, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
      obtain ⟨_, _, _, hh0⟩ := hq; subst h0
      rcases qres with _ | _ | ⟨i, mo'⟩
      · supp_norm; exact hStep1
      · supp_norm; exact hStep1
      · supp_norm; split_ifs at hm
        · supp_norm; exact hStep1
        · supp_norm
          have hBk : ∀ j, (((Function.update h1.book sIdx (some { (h1.book sIdx).getD {} with
                fsTrans := ((h1.book sIdx).getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD i) })) j).getD {}).fsTrans.length ≤
              ((h.book j).getD {}).fsTrans.length := fun j => by
            by_cases hj : j = sIdx
            · subst hj; simp only [Function.update_self, Option.getD_some]
              exact (List.length_filter_le _ _).trans (hStep1.2.2 j)
            · simp only [Function.update_of_ne hj]; exact hStep1.2.2 j
          rcases mo' with _ | m <;> rcases rec_ with _ | r <;>
            (supp_norm; exact ⟨hStep1.1, hStep1.2.1, hBk⟩))
  by_cases hc : (matched.isNone && !(SM.healedBy ctx.tL (2 + Δcka) t0) && !((h.book sIdx).getD {}).sCorr) = true
  · simp only [hc, ↓reduceIte] at hmem
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨ans, h0⟩, ha, hmem⟩ := hmem
      simp only [liftFSMulti, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
      obtain ⟨_, _, _, hh0⟩ := ha; subst h0
      rcases ans with _ | _
      · supp_norm; intro _; exact le_rfl
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
        let h1 : FSM := { h with book := Function.update h.book sIdx (some { (h.book sIdx).getD {} with sCorr := true }) }
        refine hAfterOk h1 ⟨rfl, rfl, fun j => ?_⟩ hmem
        by_cases hj : j = sIdx <;> simp [h1, hj]
    · supp_norm; intro _; exact le_rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hmem
    exact hAfterOk h ⟨rfl, rfl, fun _ => le_rfl⟩ hmem

private theorem fsMultiFsRecvC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·)) (L B Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (hFsRecvB : ∀ rs hdr e,
      (fsReceive rs hdr e).map (fun (rs', i, m) => (rs', min i B, m)) = fs.receive rs hdr e)
    {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy))
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsvE : Ex Γ' (.sum (.base .rs) .nat)) (hdrE : Ex Γ' hdrTy)
    (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) (ρ : Env Γ')
    (h : FSM) (ctx : CtxM) (P : Party) (rec_ : Option (Record M (Header T × E)))
    (hHB : FSMultiHBoundedPost L h) (hh : hE.eval ρ = hsMEnc h)
    (hctx : ctxE.eval ρ = cGsEnc vpMEnc ctx) (hrec : recE.eval ρ = rec_.map cRecEnc) :
    (withSmps fsMultiFsRecvC L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).eval ρ =
      Prod.map id hsMEnc <$>
        ((hooksFSMulti cka prng fs Δcka mo gMain la).fsRecv ctx P (tE.eval ρ)
          (rsvE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) rec_).run h := by
  set t0 : ℕ := tE.eval ρ; set rsv : RS ⊕ ℕ := rsvE.eval ρ
  set hdr : Header T := hdrE.eval ρ; set e : E := eE.eval ρ
  have hCaseOpt : ∀ {Γ0 a b} (e0 : Ex Γ0 (.opt a)) (n0 : Ex Γ0 b)
      (s0 : Ex (a :: Γ0) b) (ρ0 : Env Γ0),
      (Expr.caseOpt e0 n0 s0).eval ρ0 = match e0.eval ρ0 with | none => n0.eval ρ0 | some x => s0.eval (.cons x ρ0) :=
    fun e0 _ _ ρ0 => by (conv_lhs => unfold Expr.eval); cases e0.eval ρ0 <;> rfl
  have hRunIfLift : ∀ {α β : Type} (sIdx : ℕ) (c : Bool)
      (q1 q2 : FSAEAD.AdversaryComp SS RS (Header T) M E α) (k : α → HM MSpec FSM β) (s0 : FSM),
      Prod.map id hsMEnc <$>
        (if c then do let res ← liftFSMulti sIdx q1; k res else do let res ← liftFSMulti sIdx q2; k res).run s0 =
      ((if c then liftFSMultiRaw sIdx q1 else liftFSMultiRaw sIdx q2) >>=
        fun res => Prod.map id hsMEnc <$> (k res).run s0) :=
    fun _ c _ _ _ _ => by cases c <;> simp [liftFSMulti_eq, StateT.run_bind, StateT.run_lift, map_bind]
  unfold fsMultiFsRecvC hooksFSMulti; dsimp only
  have h0 : (Expr.pair hE (.pair ctxE (.pair tE (.pair rsvE (.pair hdrE (.pair eE recE)))))).eval ρ =
      (hsMEnc h, cGsEnc vpMEnc ctx, t0, rsv, hdr, e, rec_.map cRecEnc) := by
    simp [Expr.eval, hh, hctx, hrec, t0, rsv, hdr, e]
  set ρ₁ := Env.cons (t := .prod mHsTy (.prod (cGsTy mVpTy) (.prod .nat (.prod (.sum (.base CKASort.rs) .nat) (.prod hdrTy (.prod (.base CKASort.ct) (.opt cRecTy))))))) (hsMEnc h, cGsEnc vpMEnc ctx, t0, rsv, hdr, e, rec_.map cRecEnc) ρ
  rcases rsv with rs | sIdx
  · cases la <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]
       rw [eval_bind_ret, h0, eval_caseSum_inl rfl]
       have hOp : (opE (CKAOp.fsReceive B)
           (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
             (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))).eval (.cons rs ρ₁) = fs.receive rs hdr e := by
         simpa only [ρ₁, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1,
           Env.get_cons_zero, Env.get_cons_succ] using hFsRecvB rs hdr e
       rcases hrc : fs.receive rs hdr e with _ | ⟨rs', i, m⟩
       · rw [eval_caseOpt_none (hOp.trans hrc), eval_ret]; simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
       · rw [eval_caseOpt_some (hOp.trans hrc), eval_ret]; simp [ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v2])
  · set ρ₂ := Env.cons (t := .nat) sIdx ρ₁
    set bk := (h.book sIdx).getD {}
    have hBkL : bk.fsTrans.length ≤ L := by
      dsimp only [bk]; rcases hbk : h.book sIdx with _ | b
      · simp
      · exact hHB sIdx b hbk
    have hBk0 := fsMultiHsGetBookAt_eval (.fst (O := OO) .v1) .v0 ρ₂ h rfl
    set matched := bk.fsTrans.find? (fun x => x.2 == (hdr, e))
    have hFindAt : ∀ {Γ''} (ρ' : Env Γ'') (h0E : Ex Γ'' mHsTy) (sIdxE : Ex Γ'' .nat)
        (hcE : Ex Γ'' hdrCtTy),
        h0E.eval ρ' = hsMEnc h → sIdxE.eval ρ' = sIdx → hcE.eval ρ' = (hdr, e) →
        (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt (O := OO) h0E sIdxE))) hcE).eval ρ' = matched :=
      fun ρ' h0E sIdxE hcE hh0 hsIdx hhc => by
        have hBk' := fsMultiHsGetBookAt_eval h0E sIdxE ρ' h hh0; rw [hsIdx] at hBk'
        rw [fsTransFindE_eval heqT heqE L _ _ ρ' (by rw [snd_eval, snd_eval, hBk']; exact hBkL),
          snd_eval, snd_eval, hBk', hhc]
    have hFind0 := hFindAt ρ₂ (.fst .v1) .v0
      (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))) rfl rfl rfl
    have hCond : (Expr.and (O := OO)
        (.not (_root_.CryptoGames.SM.healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
        (.not (.fst (fsMultiHsGetBookAt (.fst .v1) .v0)))).eval ρ₂ =
        (!SM.healedBy ctx.tL (2 + Δcka) t0 && !bk.sCorr) := by
      rw [and_eval, not_eval, not_eval, _root_.CryptoGames.SM.healedByE_eval,
        show (Expr.fst (fsMultiHsGetBookAt (O := OO) (.fst .v1) .v0)).eval ρ₂ = bk.sCorr by
          rw [fst_eval, hBk0]; rfl]; rfl
    have hRecvQ : ∀ {Γ''} (ρ' : Env Γ'') (h0E : Ex Γ'' mHsTy) (sIdxE : Ex Γ'' .nat)
        (hcE : Ex Γ'' hdrCtTy) (sIdxE1 : Ex ((.prod .nat hdrCtTy) :: Γ'') .nat)
        (hcE1 : Ex ((.prod .nat hdrCtTy) :: Γ'') hdrCtTy),
        h0E.eval ρ' = hsMEnc h → sIdxE.eval ρ' = sIdx → hcE.eval ρ' = (hdr, e) →
        (∀ x, sIdxE1.eval (.cons x ρ') = sIdx) → (∀ x, hcE1.eval (.cons x ρ') = (hdr, e)) →
        (Comp.caseOpt (O := OO) (I := IIM)
          (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt h0E sIdxE))) hcE)
          (@Comp.query _ _ _ OO IIM _ FSHdrTag.ij (.pair sIdxE hcE))
          (@Comp.query _ _ _ OO IIM _ FSHdrTag.dl (.pair sIdxE1 hcE1))).eval ρ' =
        Option.map fsHdrRrEnc <$>
          (if matched.isSome = true then
            liftFSMultiRaw sIdx (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
           else liftFSMultiRaw sIdx (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)) :=
      fun ρ' h0E sIdxE hcE sIdxE1 hcE1 hh0 hsIdx hhc hs1 hhc1 => by
        have hF := hFindAt ρ' h0E sIdxE hcE hh0 hsIdx hhc
        rcases hM : matched with _ | mrec
        · rw [eval_caseOpt_none (hF.trans hM), query_fsMulti_ij_eval]; simp [Expr.eval, hsIdx, hhc]
        · rw [eval_caseOpt_some (hF.trans hM), query_fsMulti_dl_eval]; simp [Expr.eval, hs1, hhc1]
    have hSetH : ∀ {Γ''} (ρ' : Env Γ'') (h₁ : FSM) (msgIdx : ℕ),
        ((h₁.book sIdx).getD {}).fsTrans = bk.fsTrans →
        ∀ (h1E : Ex Γ'' mHsTy) (sIdxE : Ex Γ'' .nat) (h0E : Ex Γ'' mHsTy)
          (hcE : Ex Γ'' hdrCtTy) (msgIdxE : Ex Γ'' .nat),
        h1E.eval ρ' = hsMEnc h₁ → sIdxE.eval ρ' = sIdx → h0E.eval ρ' = hsMEnc h →
        hcE.eval ρ' = (hdr, e) → msgIdxE.eval ρ' = msgIdx →
        (fsMultiHsSetBookAt h1E sIdxE
          (.pair (.fst (fsMultiHsGetBookAt h1E sIdxE))
            (.pair (.fst (.snd (fsMultiHsGetBookAt h1E sIdxE)))
              (fsTransFilterE L (.snd (.snd (fsMultiHsGetBookAt h1E sIdxE)))
                (.caseOpt (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt h0E sIdxE))) hcE)
                  msgIdxE (.fst .v0)))))).eval ρ' =
        hsMEnc { h₁ with book := Function.update h₁.book sIdx (some
          { (h₁.book sIdx).getD {} with
            fsTrans := ((h₁.book sIdx).getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD msgIdx) }) } :=
      fun ρ' h₁ msgIdx hTr₁ h1E sIdxE h0E hcE msgIdxE hh1 hsIdx hh0 hhc hmi => by
        have hBk1' := fsMultiHsGetBookAt_eval h1E sIdxE ρ' h₁ hh1; rw [hsIdx] at hBk1'; dsimp only at hBk1'
        have hDrop' : (Expr.caseOpt (O := OO)
            (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt h0E sIdxE))) hcE) msgIdxE (.fst .v0)).eval ρ' =
            (matched.map (·.1)).getD msgIdx := by
          rw [hCaseOpt, hFindAt ρ' h0E sIdxE hcE hh0 hsIdx hhc]; rcases matched with _ | _ <;> [exact hmi; rfl]
        have hFlt' := fsTransFilterE_eval L (.snd (.snd (fsMultiHsGetBookAt h1E sIdxE)))
          (.caseOpt (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt h0E sIdxE))) hcE) msgIdxE (.fst .v0))
          ρ' (by rw [snd_eval, snd_eval, hBk1']; exact hTr₁ ▸ hBkL)
        rw [hDrop'] at hFlt'
        have hSet' := fsMultiHsSetBookAt_eval h1E sIdxE
          (.pair (.fst (fsMultiHsGetBookAt h1E sIdxE))
            (.pair (.fst (.snd (fsMultiHsGetBookAt h1E sIdxE)))
              (fsTransFilterE L (.snd (.snd (fsMultiHsGetBookAt h1E sIdxE)))
                (.caseOpt (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt h0E sIdxE))) hcE)
                  msgIdxE (.fst .v0))))) ρ' h₁ hh1
          (sc := ((h₁.book sIdx).getD {}).sCorr) (cnt := ((h₁.book sIdx).getD {}).fsCount)
          (tr := ((h₁.book sIdx).getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD msgIdx))
          (by rw [pair_eval, fst_eval, pair_eval, fst_eval, snd_eval, hFlt', snd_eval, snd_eval, hBk1'])
        rwa [hsIdx] at hSet'
    let msgOptTy : Ty S := .prod .nat (.opt (.base CKASort.msg))
    have hAccFinish : ∀ {Γ'' : List (Ty S)} (ρ' : Env (msgOptTy :: Γ'')) (h₄ : FSM)
        (msgIdx : ℕ) (mo' : Option M), (Expr.v0 (O := OO)).eval ρ' = (msgIdx, mo') →
        ∀ (recE0 : Ex (msgOptTy :: Γ'') (.opt cRecTy))
          (sIdxE1 : Ex (cRecTy :: msgOptTy :: Γ'') .nat)
          (sIdxE2 : Ex ((.base CKASort.msg) :: msgOptTy :: Γ'') .nat)
          (h4E0 : Ex (msgOptTy :: Γ'') mHsTy)
          (h4E1 : Ex ((.opt (.prod (.sum (.base CKASort.rs) .nat) (.prod .nat (.base CKASort.msg)))) :: msgOptTy :: Γ'') mHsTy),
        recE0.eval ρ' = rec_.map cRecEnc → (∀ r, sIdxE1.eval (.cons r ρ') = sIdx) →
        (∀ m, sIdxE2.eval (.cons m ρ') = sIdx) →
        h4E0.eval ρ' = hsMEnc h₄ → (∀ x, h4E1.eval (.cons x ρ') = hsMEnc h₄) →
        (Comp.caseOpt (O := OO) (I := IIM)
          (.caseOpt (.snd .v0)
            (.caseOpt recE0 .none
              (.some (.some (.pair (Expr.inr (O := OO) (t := .base CKASort.rs) sIdxE1)
                (.pair (.fst .v1) (cRecMsg .v0))))))
            (.some (.some (.pair (Expr.inr (O := OO) (t := .base CKASort.rs) sIdxE2)
              (.pair (.fst .v1) .v0)))))
          (.ret (.pair .none h4E0)) (.ret (.pair (.some .v0) h4E1))).eval ρ' =
        Prod.map id hsMEnc <$>
          ((match mo', rec_ with
            | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), msgIdx, m))
            | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), msgIdx, r.msg))
            | none, none => return none : HM MSpec FSM _).run h₄) := by
      intro Γ'' ρ' h₄ msgIdx mo' hv0 recE0 sIdxE1 sIdxE2 h4E0 h4E1 hrec0 hs1 hs2 hh40 hh41
      have hFst0 : (ρ'.get Var.zero).1 = msgIdx := by simpa [Expr.eval, Expr.v0] using congrArg Prod.fst hv0
      have hSnd0 : (ρ'.get Var.zero).2 = mo' := by simpa [Expr.eval, Expr.v0] using congrArg Prod.snd hv0
      have hOut : (Expr.caseOpt (O := OO) (.snd .v0)
          (.caseOpt recE0 .none (.some (.some (.pair (Expr.inr (O := OO) (t := .base CKASort.rs) sIdxE1)
            (.pair (.fst .v1) (cRecMsg .v0))))))
          (.some (.some (.pair (Expr.inr (O := OO) (t := .base CKASort.rs) sIdxE2)
            (.pair (.fst .v1) .v0))))).eval ρ' =
          (match mo', rec_ with
            | some m, _ => some (some ((.inr sIdx : RS ⊕ ℕ), msgIdx, m))
            | none, some r => some (some ((.inr sIdx : RS ⊕ ℕ), msgIdx, r.msg))
            | none, none => none) := by
        rcases mo' with _ | m <;> rcases rec_ with _ | r <;>
          simp [hrec0, Expr.eval, Expr.v0, Expr.v1, cRecMsg, cRecEnc, hs1, hs2, hFst0, hSnd0]
      rcases mo' with _ | m
      · rcases rec_ with _ | r
        · rw [eval_caseOpt_none hOut, eval_ret, pair_eval, hh40, StateT.run_pure, map_pure]; rfl
        · rw [eval_caseOpt_some hOut, eval_ret, pair_eval, hh41 _, StateT.run_pure, map_pure]; rfl
      · rw [eval_caseOpt_some hOut, eval_ret, pair_eval, hh41 _, StateT.run_pure, map_pure]; rfl
    cases la
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      rw [eval_bind_ret, h0, eval_caseSum_inr rfl, eval_bind]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      generalize hcRecvTrue : Comp.ite (O := OO) (I := IIM) (.not (.fst .v0)) (.ret (.pair .none (.snd .v0))) _ = cRecvTrue
      have hRecvTrue : ∀ (h₁ : FSM), ((h₁.book sIdx).getD {}).fsTrans = bk.fsTrans →
          cRecvTrue.eval (.cons (true, hsMEnc h₁) ρ₂) =
          Prod.map id hsMEnc <$>
            ((do
              let res ← if matched.isSome then
                  liftFSMulti sIdx (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
                else liftFSMulti sIdx (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
              match res with
              | none => return none
              | some .rejected => return some none
              | some (.accepted i mo') =>
                let _s1 ← get
                let drop := (matched.map (·.1)).getD i
                modify fun (s : FSM) =>
                  let b := (s.book sIdx).getD {}
                  { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
                match mo', rec_ with
                | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
                | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
                | none, none => return none : HM MSpec FSM _).run h₁) := by
        intro h₁ hTr₁; set ρ₃ := Env.cons (t := .prod .bool mHsTy) (true, hsMEnc h₁) ρ₂
        rw [← hcRecvTrue, eval_ite]; change (if false = true then _ else _) = _
        simp only [Bool.false_eq_true, ↓reduceIte, eval_bind]
        rw [hRecvQ ρ₃ (.fst .v2) .v1 _ .v2 _ rfl rfl rfl (fun _ => rfl) (fun _ => rfl), bind_map_left, hRunIfLift]
        refine bind_congr fun res => ?_
        rcases res with _ | (_ | ⟨msgIdx, mo'⟩)
        · dsimp only [Option.map]; rw [eval_caseOpt_none rfl, eval_ret, StateT.run_pure, map_pure]; rfl
        · dsimp only [Option.map, fsHdrRrEnc]; rw [eval_caseOpt_some rfl, eval_caseSum_inl rfl, eval_ret, StateT.run_pure, map_pure]; rfl
        · dsimp only [Option.map, fsHdrRrEnc]; rw [eval_caseOpt_some rfl, eval_caseSum_inr rfl]
          simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind]
          exact hAccFinish _ _ msgIdx mo' rfl _ _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl)
            (hSetH _ h₁ msgIdx hTr₁ _ _ _ _ (.fst .v0) rfl rfl rfl rfl rfl)
            (fun _ => hSetH _ h₁ msgIdx hTr₁ _ _ _ _ (.fst .v1) rfl rfl rfl rfl rfl)
      rcases hM : matched with _ | mrec
      · have hIsNone : matched.isNone = true := by rw [hM]; rfl
        dsimp only [bk, matched] at hIsNone
        rw [eval_caseOpt_none (hFind0.trans hM), eval_ite, hCond]; dsimp only [bk]; simp only [hIsNone, Bool.true_and]
        by_cases hc : (!SM.healedBy ctx.tL (2 + Δcka) t0 && !((h.book sIdx).getD {}).sCorr) = true
        · simp only [hc, ↓reduceIte, eval_bind, query_fsMulti_cs_eval, liftFSMulti_eq,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind, Expr.eval, Expr.v0]
          refine bind_congr fun cs? => ?_
          rcases cs? with _ | ss'
          · rw [eval_caseOpt_none rfl, eval_ret, pure_bind, ← hcRecvTrue, eval_ite]
            change (if true = true then _ else _) = _; simp only [↓reduceIte, eval_ret]; rfl
          · rw [eval_caseOpt_some rfl, eval_ret, pure_bind]
            simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            set ρ_cs := Env.cons (t := .base CKASort.ss) ss' (.cons (t := .opt (.base CKASort.ss)) (some ss') ρ₂)
            have hBkCs := fsMultiHsGetBookAt_eval (.fst (Expr.v3 (O := OO))) .v2 ρ_cs h rfl
            let h' : FSM := { h with book := Function.update h.book sIdx (some { bk with sCorr := true }) }
            rw [show (Expr.pair (O := OO) (.bool true) _).eval ρ_cs = (true, hsMEnc h') by
              rw [pair_eval, fsMultiHsSetBookAt_eval (.fst (Expr.v3 (O := OO))) .v2 _ ρ_cs h rfl
                (sc := true) (cnt := bk.fsCount) (tr := bk.fsTrans) (by rw [pair_eval, snd_eval, hBkCs]; rfl)]; rfl]
            exact hRecvTrue h' (by simp only [h', bk, Function.update_self, Option.getD_some])
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval_ret, pure_bind, Bool.not_true]
          exact hRecvTrue h rfl
      · have hIsNone : matched.isNone = false := by rw [hM]; rfl
        dsimp only [bk, matched] at hIsNone
        rw [eval_caseOpt_some (hFind0.trans hM), eval_ret, pure_bind]
        simp only [hIsNone, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        exact hRecvTrue h rfl
    · simp only [Bool.true_and, ↓reduceIte]
      rw [eval_bind_ret, h0, eval_caseSum_inr rfl, eval_ite]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      have hBlocked :
          (Expr.caseOpt (O := OO)
            (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt (.fst .v1) .v0)))
              (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
            (.and (.not (_root_.CryptoGames.SM.healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka)
                (.fst (.snd (.snd .v1))))) (.not (.fst (fsMultiHsGetBookAt (.fst .v1) .v0))))
            (.bool false)).eval ρ₂ =
          (matched.isNone && !SM.healedBy ctx.tL (2 + Δcka) t0 && !bk.sCorr) := by
        rw [hCaseOpt, hFind0]; rcases matched with _ | _
        · simpa [Option.isNone_none, Bool.true_and] using hCond
        · rfl
      rw [hBlocked]; dsimp only [bk, matched]
      by_cases hb : ((((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isNone &&
          !SM.healedBy ctx.tL (2 + Δcka) t0 && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [hb, ↓reduceIte, eval_ret, StateT.run_pure, Bool.not_false, map_pure, Prod.map]; rfl
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_bind, Bool.not_true]
        rw [hRecvQ ρ₂ (.fst .v1) .v0 _ .v1 _ rfl rfl rfl (fun _ => rfl) (fun _ => rfl), bind_map_left, hRunIfLift]
        refine bind_congr fun res => ?_
        rcases res with _ | (_ | ⟨msgIdx, mo'⟩)
        · dsimp only [Option.map]; rw [eval_caseOpt_none rfl, eval_ret, StateT.run_pure, map_pure]; rfl
        · dsimp only [Option.map, fsHdrRrEnc]; rw [eval_caseOpt_some rfl, eval_caseSum_inl rfl, eval_ret, StateT.run_pure, map_pure]; rfl
        · dsimp only [Option.map, fsHdrRrEnc]; rw [eval_caseOpt_some rfl, eval_caseSum_inr rfl, eval_ite]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          set ρ₃ := Env.cons (t := .prod .nat (.opt (.base CKASort.msg))) (msgIdx, mo') (.cons (t := .sum .unit (.prod .nat (.opt (.base CKASort.msg)))) (.inr (msgIdx, mo')) (.cons (t := .opt (.sum .unit (.prod .nat (.opt (.base CKASort.msg))))) (some (.inr (msgIdx, mo'))) ρ₂))
          have hBk3 : (fsMultiHsGetBookAt (O := OO) (.fst .v4) .v3).eval ρ₃ = (bk.sCorr, bk.fsCount, bk.fsTrans) :=
            fsMultiHsGetBookAt_eval (.fst .v4) .v3 ρ₃ h rfl
          have hFind3 := hFindAt ρ₃ (.fst .v4) .v3
            (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))) rfl rfl rfl
          have hLfCond :
              (Expr.caseOpt (O := OO)
                (fsTransFindE L (.snd (.snd (fsMultiHsGetBookAt (.fst .v4) .v3)))
                  (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))))
                (.and (.not (.fst (fsMultiHsGetBookAt (.fst .v4) .v3)))
                  (.lt (.fst (.snd (fsMultiHsGetBookAt (.fst .v4) .v3))) (.fst .v0))) (.bool false)).eval ρ₃ =
              (matched.isNone && !bk.sCorr && decide (bk.fsCount < msgIdx)) := by
            rw [hCaseOpt, hFind3]; rcases matched with _ | _
            · rw [and_eval, not_eval, fst_eval,
                show (Expr.lt (O := OO) (.fst (.snd (fsMultiHsGetBookAt (.fst .v4) .v3))) (.fst .v0)).eval ρ₃ =
                    decide (bk.fsCount < msgIdx) by
                  change decide (((fsMultiHsGetBookAt (O := OO) (.fst .v4) .v3).eval ρ₃).2.1 < msgIdx) = _
                  rw [hBk3], hBk3]
              simp only [Option.isNone_none, Bool.true_and]
            · rfl
          dsimp only [ρ₃, ρ₂, ρ₁, Option.map] at hLfCond
          rw [hLfCond]; dsimp only [bk, matched]
          by_cases hLf : ((((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isNone &&
              !((h.book sIdx).getD {}).sCorr && decide (((h.book sIdx).getD {}).fsCount < msgIdx)) = true
          · simp only [hLf, ↓reduceIte, eval_ret, pair_eval, StateT.run_bind, StateT.run_modify,
              StateT.run_pure, pure_bind, map_pure, Prod.map]
            have hSetLf := fsMultiHsSetLfWin_eval (.fst (O := OO) .v4) (.bool true) ρ₃ h rfl
            dsimp only [ρ₃, ρ₂, ρ₁, Option.map] at hSetLf; rw [hSetLf]; rfl
          · simp only [hLf, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind]
            exact hAccFinish _ _ msgIdx mo' rfl _ _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl)
              (hSetH _ h msgIdx rfl _ _ _ _ (.fst .v0) rfl rfl rfl rfl rfl)
              (fun _ => hSetH _ h msgIdx rfl _ _ _ _ (.fst .v1) rfl rfl rfl rfl rfl)

private theorem unliftMultiEntryE_eval {Γ'}
    (entryE : Ex Γ' (.opt (.sum (.base .rs) .nat))) (ρ : Env Γ') :
    (unliftMultiEntryE entryE).eval ρ =
      match entryE.eval ρ with | some (.inl rs) => some rs | _ => none := by
  unfold unliftMultiEntryE
  rcases h1 : entryE.eval ρ with _ | (rs | sIdx) <;> simp [h1, Expr.eval, Expr.v0]

private theorem unliftMultiVRE_eval (L : ℕ) {Γ'}
    (vRE : Ex Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Ex Γ' (.list .nat)) (ρ : Env Γ') (hRng : rngE.eval ρ = (List.range L).reverse) :
    (unliftMultiVRE L vRE rngE).eval ρ =
      fun t => if t < L then match (vRE.eval ρ) t with | some (.inl rs) => some rs | _ => none else none := by
  unfold unliftMultiVRE; rw [letE_eval]
  set vR := vRE.eval ρ
  rw [show (Expr.pair vRE rngE).eval ρ = (vR, (List.range L).reverse) by simp [Expr.eval, vR, hRng]]
  set ρ₁ := Env.cons (t := .prod (.tbl (.opt (.sum (.base CKASort.rs) .nat))) (.list .nat)) (vR, (List.range L).reverse) ρ
  change List.foldr _ (fun _ => none) ((List.range L).reverse.take L) = _
  rw [show (List.range L).reverse.take L = (List.range L).reverse by simp]
  rw [show (fun (x : ℕ) (acc : ℕ → Option RS) =>
      (Expr.tset (O := OO) .v1 .v0 (unliftMultiEntryE (.tget (.fst .v2) .v0))).eval (.cons x (.cons acc ρ₁))) =
      (fun (x : ℕ) (acc : ℕ → Option RS) =>
        Function.update acc x (match vR x with | some (.inl rs) => some rs | _ => none)) by
    funext x acc; rw [tset_eval_eq_update, unliftMultiEntryE_eval]; rfl]
  funext t; rw [foldr_update_apply]; simp [List.mem_reverse, List.mem_range]

private theorem fsMultiRevealC_eval [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' (cGsTy mVpTy))
    (pE : Ex Γ' .bool) (vpE : Ex Γ' mVpTy) (ρ : Env Γ')
    (h : FSM) (ctx : CtxM) (P : Party) (vp : VPM)
    (hh : hE.eval ρ = hsMEnc h) (hvp : vpE.eval ρ = vpMEnc vp) :
    (withSmps fsMultiRevealC L mo la hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) hsMEnc <$>
        ((hooksFSMultiL cka prng fs L Δcka mo gMain la).reveal ctx P vp).run h := by
  unfold fsMultiRevealC hooksFSMultiL; dsimp only
  have h0 : (Expr.pair hE vpE).eval ρ = (hsMEnc h, vpMEnc vp) := by simp [Expr.eval, hh, hvp]
  set ρ₁ := Env.cons (t := .prod mHsTy mVpTy) (hsMEnc h, vpMEnc vp) ρ
  have hFinish : ∀ {Γ''} (ρ' : Env Γ'') (vS : Option SS) (h₁ : FSM)
      (vpE1 : Ex Γ'' mVpTy) (h1E1 : Ex Γ'' mHsTy)
      (vpE2 : Ex (.list .nat :: Γ'') mVpTy) (h1E2 : Ex (.list .nat :: Γ'') mHsTy)
      (vSE2 : Ex (.list .nat :: Γ'') (.opt (.base CKASort.ss))),
      vpE1.eval ρ' = vpMEnc vp → h1E1.eval ρ' = hsMEnc h₁ →
      (∀ l, vpE2.eval (.cons l ρ') = vpMEnc vp) → (∀ l, h1E2.eval (.cons l ρ') = hsMEnc h₁) →
      (∀ l, vSE2.eval (.cons l ρ') = vS) →
      (Comp.ite (O := OO) (I := IIM)
        (.caseOpt (.tget (vpVR vpE1) (.nat mo.tStar)) (.bool false) (.caseSum .v0 (.bool false) (.bool true)))
        (.ret (.pair .none h1E1))
        (.bind (rangeListC (O' := OO) (I' := IIM) L)
          (.ret (.pair (.some (realPartyE vpE2 (vpΓ vpE2) (vpRoot vpE2) vSE2
            (unliftMultiVRE L (vpVR vpE2) .v0))) h1E2)))).eval ρ' =
      Prod.map (Option.map ckaPsEnc) hsMEnc <$>
        ((let abortRecv := match vp.vR mo.tStar with | some (.inr _) => true | _ => false
          if abortRecv = true then pure none
          else pure (some (realParty vp vp.γ vp.root vS (fun t =>
            if t < L then match vp.vR t with | some (.inl rs) => some rs | _ => none else none))) :
          HM MSpec FSM _).run h₁) := by
    intro Γ'' ρ' vS h₁ vpE1 h1E1 vpE2 h1E2 vSE2 hvp1 hh1 hvp2 hh2 hvS2
    rw [eval_ite]
    have hvR1 : (vpVR vpE1).eval ρ' = vp.vR := by simp [vpVR, fsMultiVpEnc, vpTblEnc, vpEnc, Expr.eval, hvp1]
    have hFinOk :
        (Comp.bind (rangeListC (O' := OO) (I' := IIM) L)
          (.ret (.pair (.some (realPartyE vpE2 (vpΓ vpE2) (vpRoot vpE2) vSE2
            (unliftMultiVRE L (vpVR vpE2) .v0))) h1E2))).eval ρ' =
        pure (some (ckaPsEnc (realParty vp vp.γ vp.root vS
          (fun t => if t < L then match vp.vR t with | some (.inl rs) => some rs | _ => none else none))),
          hsMEnc h₁) := by
      rw [eval_bind, rangeListC_eval, pure_bind, eval_ret, pair_eval, some_eval, hh2]
      set ρ₃ := Env.cons (t := .list .nat) (List.range L).reverse ρ'
      rw [realPartyE_eval (O' := OO) vpE2 (vpΓ vpE2) (vpRoot vpE2) vSE2
        (unliftMultiVRE L (vpVR vpE2) .v0) ρ₃ vp (hvp2 _),
        unliftMultiVRE_eval L (vpVR vpE2) .v0 ρ₃ rfl, hvS2,
        show (vpΓ vpE2).eval ρ₃ = vp.γ by simp [ρ₃, vpΓ, fsMultiVpEnc, vpTblEnc, vpEnc, Expr.eval, hvp2 _],
        show (vpRoot vpE2).eval ρ₃ = vp.root by simp [ρ₃, vpRoot, fsMultiVpEnc, vpTblEnc, vpEnc, Expr.eval, hvp2 _],
        show (vpVR vpE2).eval ρ₃ = vp.vR by simp [ρ₃, vpVR, fsMultiVpEnc, vpTblEnc, vpEnc, Expr.eval, hvp2 _]]
      congr 1; congr 1; congr 1; congr 1; congr 1; funext t; split_ifs
      · rcases vp.vR t with _ | (_ | _) <;> rfl
      · rfl
    rcases hvR' : vp.vR mo.tStar with _ | (rs0 | sIdx0)
    · rw [show (Expr.caseOpt (O := OO) (.tget (vpVR vpE1) (.nat mo.tStar)) (.bool false)
            (.caseSum .v0 (.bool false) (.bool true))).eval ρ' = false by simp [Expr.eval, hvR1, hvR']]
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, Option.map_some]
      exact hFinOk
    · rw [show (Expr.caseOpt (O := OO) (.tget (vpVR vpE1) (.nat mo.tStar)) (.bool false)
            (.caseSum .v0 (.bool false) (.bool true))).eval ρ' = false by simp [Expr.eval, Expr.v0, hvR1, hvR']]
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, Option.map_some]
      exact hFinOk
    · rw [show (Expr.caseOpt (O := OO) (.tget (vpVR vpE1) (.nat mo.tStar)) (.bool false)
            (.caseSum .v0 (.bool false) (.bool true))).eval ρ' = true by simp [Expr.eval, Expr.v0, hvR1, hvR'],
        eval_ret]
      simp [hh1, StateT.run_pure, Prod.map, Expr.eval]
  have hvS : (vpVS (.snd (Expr.v0 (O := OO)))).eval ρ₁ = vp.vS := rfl
  cases la
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [eval_bind_ret, h0, eval_bind]
    generalize hcStep2 : Comp.caseOpt (O := OO) (I := IIM) (.fst .v0) (.ret (.pair .none (.snd .v0))) _ = cStep2
    have hStep2 : ∀ (vS : Option SS) (h₁ : FSM),
        cStep2.eval (.cons (some vS, hsMEnc h₁) ρ₁) =
        Prod.map (Option.map ckaPsEnc) hsMEnc <$>
          ((let abortRecv := match vp.vR mo.tStar with | some (.inr _) => true | _ => false
            if abortRecv = true then pure none
            else pure (some (realParty vp vp.γ vp.root vS (fun t =>
              if t < L then match vp.vR t with | some (.inl rs) => some rs | _ => none else none))) :
            HM MSpec FSM _).run h₁) := fun vS h₁ => by
      rw [← hcStep2, eval_caseOpt_some rfl]
      exact hFinish _ vS h₁ (.snd .v2) (.snd .v1) (.snd .v3) (.snd .v2) .v1
        rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rcases hvS' : vp.vS with _ | (ss | sIdx)
    · rw [eval_caseOpt_none (hvS.trans hvS'), eval_ret, pure_bind]; simp only [pure_bind]; exact hStep2 none h
    · rw [eval_caseOpt_some (hvS.trans hvS'), eval_caseSum_inl rfl, eval_ret, pure_bind]
      simp only [pure_bind]; exact hStep2 (some ss) h
    · rw [eval_caseOpt_some (hvS.trans hvS'), eval_caseSum_inr rfl]
      simp only [eval_bind, query_fsMulti_cs_eval, liftFSMulti_eq, StateT.run_bind,
        StateT.run_lift, bind_assoc, pure_bind, map_bind, Expr.eval, Expr.v0]
      refine bind_congr fun cs? => ?_
      rcases cs? with _ | ss'
      · rw [eval_caseOpt_none rfl, eval_ret, pure_bind, ← hcStep2, eval_caseOpt_none rfl, eval_ret]
        simp only [StateT.run_pure, map_pure, Prod.map]; rfl
      · rw [eval_caseOpt_some rfl, eval_ret, pure_bind]
        simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        set ρ_cs := Env.cons (t := .base CKASort.ss) ss' (.cons (t := .opt (.base CKASort.ss)) (some ss') (.cons (t := .nat) sIdx (.cons (t := .sum (.base CKASort.ss) .nat) (.inr sIdx) ρ₁)))
        have hBk := fsMultiHsGetBookAt_eval (.fst (Expr.v4 (O := OO))) .v2 ρ_cs h rfl
        let h' : FSM := { h with book := Function.update h.book sIdx (some { (h.book sIdx).getD {} with sCorr := true }) }
        erw [show (Expr.pair (O := OO) (.some (.some .v0))
            (fsMultiHsSetBookAt (.fst .v4) .v2 (.pair (.bool true) (.snd (fsMultiHsGetBookAt (.fst .v4) .v2))))).eval ρ_cs =
            (some (some ss'), hsMEnc h') by
          rw [pair_eval, fsMultiHsSetBookAt_eval (.fst (Expr.v4 (O := OO))) .v2 _ ρ_cs h rfl
            (sc := true) (cnt := ((h.book sIdx).getD {}).fsCount)
            (tr := ((h.book sIdx).getD {}).fsTrans) (by simp only [Expr.eval, hBk]; rfl)]; rfl]
        exact hStep2 (some ss') h'
  · simp only [↓reduceIte]; rw [eval_bind_ret, h0]
    have hOptEval : (Expr.caseOpt (O := OO) (vpVS (.snd .v0)) (.some .none)
        (.caseSum .v0 (.some (.some .v0)) .none)).eval ρ₁ =
        match vp.vS with | none => some none | some (.inl ss) => some (some ss) | some (.inr _) => none := by
      (conv_lhs => unfold Expr.eval); rw [hvS]; rcases vp.vS with _ | (_ | _) <;> rfl
    rcases hvS' : vp.vS with _ | (ss | sIdx)
    · rw [eval_caseOpt_some (by simpa [hvS'] using hOptEval)]; simp only [pure_bind]
      exact hFinish _ none h (.snd .v1) (.fst .v1) (.snd .v2) (.fst .v2) .v1
        rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · rw [eval_caseOpt_some (by simpa [hvS'] using hOptEval)]; simp only [pure_bind]
      exact hFinish _ (some ss) h (.snd .v1) (.fst .v1) (.snd .v2) (.fst .v2) .v1
        rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · rw [eval_caseOpt_none (by simpa [hvS'] using hOptEval), eval_ret]
      simp [StateT.run_pure, Prod.map, Expr.eval, Expr.v0]

theorem hooksFSMultiC_agrees [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (L B Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
    (hPrngUp : prngUp = prng.up) (hFsInitS : fsInitSender = fs.initSender)
    (hFsInitR : fsInitReceiver = fs.initReceiver) (hFsSend : fsSend = fs.send)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqE : eqE = (· == ·))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hFsRecvB : ∀ rs hdr e,
      (fsReceive rs hdr e).map (fun (rs', i, m) => (rs', min i B, m)) = fs.receive rs hdr e) :
    HooksCAgrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      hsMEnc (FSMultiHBounded L) (HBoundedPost := FSMultiHBoundedPost L) (VROk := fun _ => True)
      (withSmps hooksFSMultiC L B Δcka mo gMain la)
      (hooksFSMultiL cka prng fs L Δcka mo gMain la) where
  hBounded_post _ h := h.2.2
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P hHB hh _ _ :=
    fsMultiStartSendC_eval cka prng fs hSend hPrngUp hFsInitS heqI
      hSampCCoins hSampI hSampK L Δcka mo gMain la hE ctxE pE tE γE σE rE ρ h ctx P hHB hh
  startSend_bounded ctx P t γ σ r h hHB res hmem := by
    dsimp only [hooksFSMultiL, hooksFSMulti] at hmem
    rcases r with _ | c <;>
    ( supp_norm
      have hmr := (rootFSMulti_preserve prng mo t _ σ h _ ‹_ ∈ support ((rootFSMulti prng mo t _ σ).run h)›).2.2
      have hmg := (regSessOptMulti_preserve _ _ _ ‹_ ∈ support ((regSessOptMulti _).run _)›).2.2
      unfold FSMultiHBoundedPost; rw [hmg, hmr]; exact hHB.2.2)
  startRecv_eval hE ctxE pE tE γE σE tnE ρ h ctx P hHB hh _ _ :=
    fsMultiStartRecvC_eval cka prng fs hRecv hPrngUp hFsInitR heqT heqI
      hSampK L Δcka mo gMain la hE ctxE pE tE γE σE tnE ρ h ctx P hHB hh
  startRecv_bounded ctx P t γ σ Tn h hHB res hmem := by
    dsimp only [hooksFSMultiL, hooksFSMulti] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    have hNone : res ∈ support ((if gMain = true then pure (some none)
        else if (mo.auth && decide (t = mo.tStar)) = true then
          if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
          else do
            let _ ← lookupMultiF (cka.receive γ Tn).2
            let sIdx ← regSessMulti (cka.receive γ Tn).2
            pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1, (.inr sIdx : RS ⊕ ℕ))))
        else pure (some none) : HM MSpec FSM _).run h) → FSMultiHBoundedPost L res.2 := fun hm => by
      split_ifs at hm
      all_goals try (supp_norm; exact hHB.2.2)
      supp_norm
      have hml := (lookupMultiF_preserve _ h _ ‹_ ∈ support ((lookupMultiF _).run h)›).2.2
      have hmg := (regSessMulti_preserve _ _ _ ‹_ ∈ support ((regSessMulti _).run _)›).2.2
      unfold FSMultiHBoundedPost; rw [hmg, hml]; exact hHB.2.2
    rcases hc : h.cache t with _ | ⟨Tc, _, _, _⟩
    · simp only [hc] at hmem; exact hNone hmem
    · simp only [hc] at hmem
      by_cases hEq : Tc = Tn
      · supp_norm [hEq]; exact hHB.2.2
      · simp only [hEq, ↓reduceIte] at hmem; exact hNone hmem
  startRecv_vrOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  fsSend_eval hE ctxE pE tE ssE hdrE mE pairE ρ h ctx P _ hh hctx hp :=
    fsMultiFsSendC_eval cka prng fs hFsSend Δcka mo gMain la hE ctxE pE tE ssE hdrE mE pairE ρ h ctx P hh hctx hp
  fsRecv_eval hE ctxE pE tE rsE hdrE eE recE ρ h ctx P rec_ hHB _ hh hctx _ hrec :=
    fsMultiFsRecvC_eval cka prng fs heqT heqE L B Δcka mo gMain la hFsRecvB
      hE ctxE pE tE rsE hdrE eE recE ρ h ctx P rec_ hHB hh hctx hrec
  fsRecv_bounded ctx P t rsv hdr e rec_ h hHB res hmem := by
    rcases rsv with rs | sIdx
    · supp_norm [hooksFSMultiL, hooksFSMulti]; exact hHB
    · have ⟨_, _, hLen⟩ := fsMultiFsRecv_inr_state_post cka prng fs Δcka mo gMain la ctx P t sIdx hdr e rec_ h hmem
      intro idx b' hb'
      have hj := hLen idx; rw [hb', Option.getD_some] at hj
      rcases hbk : h.book idx with _ | b0
      · rw [hbk] at hj; change b'.fsTrans.length ≤ 0 at hj; bound_solve
      · rw [hbk, Option.getD_some] at hj; exact hj.trans (hHB idx b0 hbk)
  commit_eval hE _ _ _ newE ρ h _ _ _ new _ hh _ _ _ hnew := by
    simp [hooksFSMultiC, fsMultiCommitC, hooksFSMultiL, hooksFSMulti, hh, hnew,
      StateT.run_pure, Prod.map, Expr.eval]
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh _ _ hvp :=
    fsMultiRevealC_eval cka prng fs L Δcka mo gMain la hE ctxE pE vpE ρ h ctx P vp hh hvp

end HooksFSMultiEval

@[expose] def FSVROkMultiStep {K MK : Type} (maxSkip k : ℕ) :
    (FSAEAD.RatchetReceiverState K MK ⊕ ℕ) → Prop
  | .inl rs => RSReach maxSkip k rs
  | .inr _ => True


theorem FSVROkMultiStep.mono {K MK : Type} {maxSkip k k' : ℕ} (hk : k ≤ k')
    {v : FSAEAD.RatchetReceiverState K MK ⊕ ℕ} (hv : FSVROkMultiStep maxSkip k v) :
    FSVROkMultiStep maxSkip k' v := by
  cases v with | inl rs => exact RSReach.mono hk hv | inr _ => trivial

section MultiVRInv

variable {MK C : Type}

local notation "RSendM" => FSAEAD.RatchetSenderState K
local notation "RRecvM" => FSAEAD.RatchetReceiverState K MK
local notation "VPMR" => VP Γ T RSt (RSendM ⊕ ℕ) (RRecvM ⊕ ℕ)
local notation "CtxMR" => Ctx Γ T RSt (RSendM ⊕ ℕ) (RRecvM ⊕ ℕ) M (ℕ × C)
local notation "FSMR" => FSMultiState T RSt K I (ℕ × C)
local notation "aeFS" => FSAEAD.fromAEADPRG

private theorem hooksFSMulti_startRecv_step
    [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : CtxMR) (P : Party) (t : ℕ) (γ : Γ) (σ : RSt) (Tn : T) (h : FSMR) (res)
    (hmem : res ∈ support
      (((hooksFSMulti cka prng (aeFS ae G maxSkip) Δcka mo gMain la).startRecv
          ctx P t γ σ Tn).run h))
    (γ' : Γ) (σ' : RSt) (rsv : RRecvM ⊕ ℕ) (hEq : res.1 = some (some (γ', σ', rsv))) :
    FSVROkMultiStep maxSkip 0 rsv := by
  rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq
  unfold hooksFSMulti at hmem; dsimp only at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  have hNonHon :
      (some (some (γ', σ', rsv)), h') ∈ support
        ((if gMain = true then pure (some none)
          else if (mo.auth && decide (t = mo.tStar)) = true then
            if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
            else do
              let _ ← lookupMultiF (cka.receive γ Tn).2
              let sIdx ← regSessMulti (cka.receive γ Tn).2
              pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1, Sum.inr sIdx)))
          else pure (some none) : HM (FSMultiSpec RSendM RRecvM T M (ℕ × C)) FSMR _).run h) →
      FSVROkMultiStep maxSkip 0 rsv := fun hm => by
    split_ifs at hm <;> supp_norm; trivial
  rcases hcache : h.cache t with _ | ⟨Tc, σc, k, optIdx⟩
  · simp only [hcache] at hmem; exact hNonHon hmem
  · by_cases hTc : Tc = Tn
    · supp_norm [hcache, hTc]; rcases optIdx with _ | _ <;> [exact RSReach.init ae G maxSkip k; trivial]
    · simp only [hcache, hTc, ↓reduceIte] at hmem; exact hNonHon hmem

private theorem vRecvStep1_hooksFSMulti_vrOk
    [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : CtxMR) (P : Party) (s : VPMR) (c : Header T × (ℕ × C)) (h : FSMR)
    (hVR : ∀ t v, s.vR t = some v → FSVROkMultiStep maxSkip k v) :
    ∀ res ∈ support
      ((vRecvStep1 (hooksFSMulti cka prng (aeFS ae G maxSkip) Δcka mo gMain la) ctx P s c).run h),
      ∀ s₁, res.1 = some (some s₁) → ∀ t v, s₁.vR t = some v → FSVROkMultiStep maxSkip k v := by
  intro ⟨s₁?, h₁⟩ hmem s₁ hs₁ t₀ v₀ hv₀; unfold vRecvStep1 at hmem
  by_cases ht : c.1.1 = s.tcur + 1
  · simp only [ht, ↓reduceIte] at hmem
    rcases hTn : c.1.2 with _ | Tn
    · supp_norm [hTn]
    · simp only [hTn, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨srRes, h'⟩, hsr, hmem⟩ := hmem
      rcases srRes with _ | _ | ⟨γ', σ', rs⟩
      · supp_norm
      · supp_norm
      · supp_norm
        by_cases ht₀ : t₀ = s.tcur + 1
        · subst ht₀; simp only [Function.update_self, Option.some.injEq] at hv₀; subst hv₀
          exact (hooksFSMulti_startRecv_step cka prng ae G maxSkip Δcka mo gMain la
            ctx P (s.tcur + 1) s.γ s.root Tn h _ hsr γ' σ' rs rfl).mono (Nat.zero_le k)
        · simp only [Function.update_of_ne ht₀] at hv₀; exact hVR t₀ v₀ hv₀
  · supp_norm [ht]; exact hVR t₀ v₀ hv₀

private theorem hooksFSMulti_fsRecv_fsClamp_eq
    [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip B k Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (hB : (k + 1) * (maxSkip + 1) ≤ B) (ctx : CtxMR) (P : Party) (t : ℕ)
    (rsv : RRecvM ⊕ ℕ) (hdr : Header T) (e : ℕ × C)
    (rec_ : Option (Record M (Header T × (ℕ × C)))) (h : FSMR)
    (hVR : FSVROkMultiStep maxSkip k rsv) :
    ((hooksFSMulti cka prng (fsClamp B (aeFS ae G maxSkip)) Δcka mo gMain la).fsRecv
        ctx P t rsv hdr e rec_).run h =
      ((hooksFSMulti cka prng (aeFS ae G maxSkip) Δcka mo gMain la).fsRecv
        ctx P t rsv hdr e rec_).run h := by
  dsimp only [hooksFSMulti]
  rcases rsv with rs | sIdx
  · dsimp only; rw [fsClamp_receive_fromAEADPRG ae G maxSkip B k hB hVR hdr e]
  · rfl

theorem vRecv_fsClamp_multi_eq
    [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip B k Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (hB : (k + 1) * (maxSkip + 1) ≤ B) (ctx : CtxMR) (P : Party) (s : VPMR)
    (c : Header T × (ℕ × C)) (rec_ : Option (Record M (Header T × (ℕ × C)))) (h : FSMR)
    (hVR : ∀ t v, s.vR t = some v → FSVROkMultiStep maxSkip k v) :
    (vRecv (hooksFSMulti cka prng (fsClamp B (aeFS ae G maxSkip)) Δcka mo gMain la)
        ctx P s c rec_).run h =
      (vRecv (hooksFSMulti cka prng (aeFS ae G maxSkip) Δcka mo gMain la)
        ctx P s c rec_).run h := by
  rw [vRecv_eq_bind, vRecv_eq_bind]
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1))
  · simp [href]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    change (vRecvStep1 (hooksFSMulti cka prng (aeFS ae G maxSkip) Δcka mo gMain la) ctx P s c).run h >>= _ = _
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨s₁?, h₁⟩ hmem => ?_
    have hVR₁ := vRecvStep1_hooksFSMulti_vrOk cka prng ae G maxSkip k Δcka mo gMain la ctx P s c h hVR _ hmem
    rcases s₁? with _ | (_ | s₁)
    · rfl
    · rfl
    · rcases hvRc : s₁.vR c.1.1 with _ | v
      · simp only [hvRc]
      · simp only [hvRc, StateT.run_bind]
        rw [hooksFSMulti_fsRecv_fsClamp_eq cka prng ae G maxSkip B k Δcka mo gMain la hB
          ctx P c.1.1 v c.1 c.2 rec_ h₁ (hVR₁ s₁ rfl c.1.1 v hvRc)]

private theorem hooksFSMulti_fsRecv_inr_vr_eq
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (gMain la : Bool)
    (ctx : CtxM) (P : Party) (t sIdx : ℕ) (hdr : Header T) (e : E)
    (rec_ : Option (Record M (Header T × E))) (h h' : FSM) (v' : RS ⊕ ℕ) (i' : ℕ) (m' : M)
    (hmem : (some (some (v', i', m')), h') ∈ support
      (((hooksFSMulti cka prng fs Δcka mo gMain la).fsRecv ctx P t (.inr sIdx) hdr e rec_).run h)) :
    v' = .inr sIdx := by
  dsimp only [hooksFSMulti] at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  set matched := ((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))
  have hTail : ∀ (h1 : FSM),
      (some (some (v', i', m')), h') ∈ support ((do
        let res ← if matched.isSome then
            liftFSMulti sIdx (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
          else liftFSMulti sIdx (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
        match res with
        | none => return none
        | some .rejected => return some none
        | some (.accepted i mo') =>
          let s1 ← get; let bk1 := (s1.book sIdx).getD {}
          if la && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
            modify fun (s : FSM) => { s with lfWin := true }; return none
          else
            let drop := (matched.map (·.1)).getD i
            modify fun (s : FSM) =>
              let b := (s.book sIdx).getD {}
              { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
            match mo', rec_ with
            | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
            | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
            | none, none => return none : HM MSpec FSM _).run h1) →
      v' = .inr sIdx := fun h1 hm => by
    split_ifs at hm <;>
    ( rw [StateT.run_bind, mem_support_bind_iff] at hm
      obtain ⟨⟨qres, h0⟩, hq, hm⟩ := hm
      simp only [liftFSMulti, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
      obtain ⟨_, _, _, hh0⟩ := hq; subst h0
      rcases qres with _ | (_ | ⟨i, mo'⟩)
      · supp_norm
      · supp_norm
      · supp_norm; split_ifs at hm
        · supp_norm
        · supp_norm; rcases mo' with _ | m
          · rcases rec_ with _ | r <;> supp_norm
          · supp_norm)
  by_cases hc : (matched.isNone && !(SM.healedBy ctx.tL (2 + Δcka) t) && !((h.book sIdx).getD {}).sCorr) = true
  · simp only [hc, ↓reduceIte] at hmem
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨ans, h0⟩, ha, hmem⟩ := hmem
      simp only [liftFSMulti, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
      obtain ⟨_, _, _, hh0⟩ := ha; subst h0
      rcases ans with _ | _
      · supp_norm
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
        exact hTail _ hmem
    · supp_norm
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hmem
    exact hTail h hmem

theorem hooksFSMulti_vrInv_fromAEADPRG
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C] [Inhabited C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    HooksVRInv (FSVROkMultiStep maxSkip)
      (hooksFSMulti cka prng (aeFS ae G maxSkip) Δcka mo gMain la) where
  mono hle hv := hv.mono hle
  startRecv_step := hooksFSMulti_startRecv_step cka prng ae G maxSkip Δcka mo gMain la
  fsRecv_step ctx P t rsv hdr e rec_ h res hVR hmem v' i' m' hEq := by
    rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq
    rcases rsv with rs | sIdx
    · dsimp only [hooksFSMulti] at hmem
      rcases hrc : (aeFS ae G maxSkip).receive rs hdr e with _ | ⟨rs', i, m⟩
      · simp only [hrc] at hmem; supp_norm
      · simp only [hrc] at hmem; supp_norm
        exact (RSReach.receive ae G maxSkip _ hVR hrc).2
    · rw [hooksFSMulti_fsRecv_inr_vr_eq cka prng (aeFS ae G maxSkip) Δcka mo gMain la
        ctx P t sIdx hdr e rec_ h h' v' i' m' hmem]; trivial
  commit_vR _ _ _ _ _ _ hmem _ hEq := by supp_norm [hooksFSMulti]

end MultiVRInv

end CryptoGames.SM.Construction
