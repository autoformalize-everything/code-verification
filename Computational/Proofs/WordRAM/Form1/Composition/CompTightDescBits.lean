/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Mathlib.Tactic.CasesM

/-!
# Tight `uCompG` Bounds for `redsHalted.kindRed` & `redsHalted.prefixRed`

Untrusted, proofs only (`std3` axioms only). Evaluates `uCompG` on all subprograms of
`redsHalted.kindRed` and `redsHalted.prefixRed k` via `Nat.ble` kernel reduction plus the
`≤ 128`-byte `serializedPartyAddresses` bound.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits

open OracleSpec
open _root_.ReductionDsl (BV256 Comp Expr FinT Iface Ops Sig Ty atomicBaseSamplers atomicE2EOps
  atomicSig e2eKeyIndTargetIface e2eSessionTargetIface keyIndQT keyIndRT sidT smQT)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec serializedPartyAddresses)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted redsHalted)
open Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy)
open Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE atomicListSetE)
open Proofs.E2E.Dsl.HaltedDrSessionSim (atomicSmQT atomicSmRT haltedStepLocalSmGenC)
open Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC appLiftE)
open Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy trArgAtomicTy)
open Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted gsAtomicTy
  haltedDrRecvTailC ijCoreUnlifted smRecvTailTy)
open Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChStepC haltedDrTrStepC)
open Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drTrSendStageC e2eSendStageOutTy)
open Proofs.E2E.Dsl.HaltedDrTrackerDsl (findRevHonestWireIdxAtomicE
  initKemFailSessionTrackAtomicE kemOnDeliverPostAtomicE sessHTy)
open Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE drvSetBitHaltedE
  emptyDrvStateHaltedE extSmStepHaltedC finishPrefixHaltedClampedC kiStepBodyClampedC
  kiStepHaltedClampedC localStartBodyClampedC localStartHaltedClampedC promoteSlotKHaltedC)
open Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE finishKindClampedE finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedC initKindC kiQueryOkClampedE mirrorClampedBodyE mirrorClampedE
  prepStartSpkClampedE)
open Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted krIsDrKeyRespAtomicE)
open Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted)
open Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open CompTightCompilerBounds (CRes URes aIsC aOpL aOpQL aOpQW aOpW cBranch cLoop1 eIsC eOpL
  eOpQL eOpQW eOpW uBin uCompG uCompG_liftE2ECoinComp uCompG_liftSessionComp uCompG_renComp
  uCompG_wk1Comp uExprG uExprG_liftE2EExpr_aux uExprG_liftE2EExpr_dr uExprG_liftE2EExpr_start
  uExprG_renameM uExprG_wk1Expr uTri uUn)

local macro "eU" Pt:term:max e:term:max : term =>
  `(uExprG (eIsC (Pt := $Pt)) (eOpL (Pt := $Pt)) (eOpW (Pt := $Pt))
    (eOpQL (Pt := $Pt)) (eOpQW (Pt := $Pt)) $e)
local macro "eC" Pt:term:max g:term:max c:term:max : term =>
  `(uCompG (eIsC (Pt := $Pt)) (eOpL (Pt := $Pt)) (eOpW (Pt := $Pt))
    (eOpQL (Pt := $Pt)) (eOpQW (Pt := $Pt)) $g $c)
local macro "aU" e:term:max : term => `(uExprG aIsC aOpL aOpW aOpQL aOpQW $e)
local macro "aC" g:term:max c:term:max : term => `(uCompG aIsC aOpL aOpW aOpQL aOpQW $g $c)
local macro "u5R" : term => `(URes.mk true 3 24 0 0 0)
local macro "u5_simp" : term =>
  `(⟨rfl, by simp [uExprG, uUn, uBin], by simp [uExprG, uUn, uBin], le_rfl, le_rfl, le_rfl⟩)

private def uUnF (lQ : ℕ) : URes → URes
  | ⟨true, n, l, w, _, _⟩ => ⟨true, n + 1, l + lQ, w, 0, 0⟩
  | ⟨false, n, l, w, m, ql⟩ => ⟨false, n + 4, l + (lQ + 12), w, m, ql⟩

private def uBinF (nE lQ lE : ℕ) : URes → URes → URes
  | ⟨true, n1, l1, w1, _, _⟩, ⟨true, n2, l2, w2, _, _⟩ =>
      ⟨true, n1 + n2 + 1, l1 + l2 + lQ, w1 + w2, 0, 0⟩
  | ⟨q1, n1, l1, w1, m1, ql1⟩, ⟨q2, n2, l2, w2, m2, ql2⟩ =>
      ⟨false, (if q1 then n1 + 1 else n1) + (if q2 then n2 + 1 else n2) + nE,
       l1 + l2 + lE, w1 + w2, m1 + m2, ql1 + ql2⟩

private def uTriF (nE lQ lE : ℕ) : URes → URes → URes → URes
  | ⟨true, n1, l1, w1, _, _⟩, ⟨true, n2, l2, w2, _, _⟩, ⟨true, n3, l3, w3, _, _⟩ =>
      ⟨true, n1 + n2 + n3 + 1, l1 + l2 + l3 + lQ, w1 + w2 + w3, 0, 0⟩
  | ⟨q1, n1, l1, w1, m1, ql1⟩, ⟨q2, n2, l2, w2, m2, ql2⟩, ⟨q3, n3, l3, w3, m3, ql3⟩ =>
      ⟨false, (if q1 then n1 + 1 else n1) + (if q2 then n2 + 1 else n2) +
        (if q3 then n3 + 1 else n3) + nE,
       l1 + l2 + l3 + lE, w1 + w2 + w3, m1 + m2 + m3, ql1 + ql2 + ql3⟩

private def uOpF (isC : Bool) (opL opW opQL opQW : ℕ) : URes → URes
  | ⟨q, n, l, w, m, ql⟩ =>
      if isC then
        ⟨false, (if q then n + 1 else n) + 35, l + 450, w + 1400 + opQW, m + 1, ql + opQL⟩
      else if q then ⟨true, n + 1, l + opL, w + opW, 0, 0⟩
      else ⟨false, n + 4, l + 12 + opL, w + opW, m, ql⟩

private def cRetF : URes → CRes
  | ⟨q, n, l, w, m, ql⟩ => ⟨if q then n + 1 else n, l, w, 0, m, 0, ql⟩

private def cBindF : CRes → CRes → CRes
  | ⟨n1, l1, w1, s1, m1, g1, q1⟩, ⟨n2, l2, w2, s2, m2, g2, q2⟩ =>
      ⟨n1 + n2 + 1, l1 + l2 + 6, w1 + w2, s1 + s2, m1 + m2, g1 + g2, q1 + q2⟩

private def cBranchF (lQ lE : ℕ) : URes → CRes → CRes → CRes
  | ⟨true, ne, le, we, me, qle⟩, ⟨n1, l1, w1, s1, m1, g1, q1⟩, ⟨n2, l2, w2, s2, m2, g2, q2⟩ =>
      ⟨ne + 1 + n1 + n2, le + l1 + l2 + lQ, we + w1 + w2, s1 + s2, me + m1 + m2, g1 + g2,
       qle + q1 + q2⟩
  | ⟨false, ne, le, we, me, qle⟩, ⟨n1, l1, w1, s1, m1, g1, q1⟩, ⟨n2, l2, w2, s2, m2, g2, q2⟩ =>
      ⟨ne + 3 + n1 + n2, le + l1 + l2 + lE, we + w1 + w2, s1 + s2, me + m1 + m2, g1 + g2,
       qle + q1 + q2⟩

private def cLoop1F (lQ lE : ℕ) : URes → CRes → CRes
  | ⟨true, ne, le, we, me, qle⟩, ⟨nb, lb, wb, sb, mb, gb, qb⟩ =>
      ⟨ne + 1 + nb, le + lb + lQ, we + wb, sb, me + mb, gb, qle + qb⟩
  | ⟨false, ne, le, we, me, qle⟩, ⟨nb, lb, wb, sb, mb, gb, qb⟩ =>
      ⟨ne + 3 + nb, le + lb + lE, we + wb, sb, me + mb, gb, qle + qb⟩

private def cSampleF : URes → CRes
  | ⟨true, n, l, w, m, ql⟩ => ⟨n + 1, l + 53, w, 1, m, 0, ql⟩
  | ⟨false, n, l, w, m, ql⟩ => ⟨n + 3, l + 65, w, 1, m, 0, ql⟩

private def cQueryF (gQ : ℕ) : URes → CRes
  | ⟨true, n, l, w, m, ql⟩ => ⟨n + 1, l, w, 0, m, 1, ql + gQ⟩
  | ⟨false, n, l, w, m, ql⟩ => ⟨n + 3, l + 12, w, 0, m, 1, ql + gQ⟩

private def cConsumeF : URes → CRes → URes → CRes
  | ⟨true, nl, ll, wl, ml, qll⟩, ⟨np, lp, wp, sp, mp, gp, qp⟩, ⟨true, nm, lm, wm, mm, qlm⟩ =>
      ⟨nl + nm + 1 + np, ll + lp + lm + 104, wl + wp + wm, sp, ml + mp + mm, gp, qll + qp + qlm⟩
  | ⟨ql, nl, ll, wl, ml, qll⟩, ⟨np, lp, wp, sp, mp, gp, qp⟩, ⟨qm, nm, lm, wm, mm, qlm⟩ =>
      ⟨(if ql then nl + 1 else nl) + (if qm then nm + 1 else nm) + 30 + np,
       ll + lp + lm + 410, wl + wp + wm, sp, ml + mp + mm, gp, qll + qp + qlm⟩

private def cFoldF : URes → URes → CRes → CRes
  | ⟨true, nl, ll, wl, ml, qll⟩, ⟨true, nz, lz, wz, mz, qlz⟩, ⟨nf, lf, wf, sf, mf, gf, qf⟩ =>
      ⟨nl + nz + 1 + nf, ll + lz + lf + 47, wl + wz + wf, sf, ml + mz + mf, gf, qll + qlz + qf⟩
  | ⟨ql, nl, ll, wl, ml, qll⟩, ⟨qz, nz, lz, wz, mz, qlz⟩, ⟨nf, lf, wf, sf, mf, gf, qf⟩ =>
      ⟨(if ql then nl + 1 else nl) + (if qz then nz + 1 else nz) + 5 + nf,
       ll + lz + lf + 71, wl + wz + wf, sf, ml + mz + mf, gf, qll + qlz + qf⟩

private theorem uUnF_eq (lQ : ℕ) (a : URes) : uUnF lQ a = uUn lQ a := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩ <;> rfl

private theorem uBinF_eq (nE lQ lE : ℕ) (a b : URes) : uBinF nE lQ lE a b = uBin nE lQ lE a b := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩ <;> rcases b with ⟨_ | _, _, _, _, _, _⟩ <;> rfl

private theorem uTriF_eq (nE lQ lE : ℕ) (a b c : URes) :
    uTriF nE lQ lE a b c = uTri nE lQ lE a b c := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩ <;> rcases b with ⟨_ | _, _, _, _, _, _⟩ <;>
    rcases c with ⟨_ | _, _, _, _, _, _⟩ <;> rfl

private theorem cBranchF_eq (lQ lE : ℕ) (e : URes) (c d : CRes) :
    cBranchF lQ lE e c d = cBranch lQ lE e c d := by
  rcases e with ⟨_ | _, _, _, _, _, _⟩ <;> rcases c with ⟨_, _, _, _, _, _, _⟩ <;>
    rcases d with ⟨_, _, _, _, _, _, _⟩ <;> rfl

private theorem cLoop1F_eq (lQ lE : ℕ) (e : URes) (b : CRes) :
    cLoop1F lQ lE e b = cLoop1 lQ lE e b := by
  rcases e with ⟨_ | _, _, _, _, _, _⟩ <;> rcases b with ⟨_, _, _, _, _, _, _⟩ <;> rfl

private def pureOpLW (o : _root_.ReductionDsl.AtomicPureOp) : ℕ × ℕ :=
  match Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op o with
  | true => (48, 16)
  | false => match o with
    | .pbytesLit _ v | .bytesLit _ v => (14 + v.length, 10 + 54 * v.length)
    | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ => (30, 1540)
    | .bv512Lit _ => (71, 1540)
    | .spqrAssembleMsg => (111, 62)
    | .spqrParsePreamble => (274, 0)
    | .wrapPreKeyWire => (1060, 386)
    | .ghostStateJoin | .ghostStateSplit => (2214, 0)
    | .spqrStateSplit | .encodeSessionRecord => (4221, 0)
    | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes | .spqrStateJoin
    | .signalMsgParse | .isValidSignalWire => (4221, 29322)
    | .plainDefault | .plainToBytes | .bytesToPlain | .fitPlain => (94, 33930)
    | _ => (94, 386)

private theorem pureOpLW_eq (o : _root_.ReductionDsl.AtomicPureOp) :
    pureOpLW o = (CompTightCompilerBounds.compOpLen o, CompTightCompilerBounds.compOpW25 o) := by
  cases o <;> rfl

private def uOpPure (p : _root_.ReductionDsl.AtomicPureOp) : URes → URes
  | ⟨true, n, l, w, _, _⟩ =>
      let lw := pureOpLW p
      ⟨true, n + 1, l + lw.1, w + lw.2, 0, 0⟩
  | ⟨false, n, l, w, m, ql⟩ =>
      let lw := pureOpLW p
      ⟨false, n + 4, l + 12 + lw.1, w + lw.2, m, ql⟩

private def uOpCall (opQL opQW : ℕ) : URes → URes
  | ⟨true, n, l, w, m, ql⟩ => ⟨false, n + 36, l + 450, w + 1400 + opQW, m + 1, ql + opQL⟩
  | ⟨false, n, l, w, m, ql⟩ => ⟨false, n + 35, l + 450, w + 1400 + opQW, m + 1, ql + opQL⟩

private def uOpStepA {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → URes → URes
  | .inl (.inl o), a => uOpPure o a
  | .inr (.inr (.inr (.inl .spqrChainFromVn))), a
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))), a => uOpCall 3600 2340 a
  | .inr (.inr (.inl .aes256CbcDec)), a => uOpCall 1000 (2340 + 117000) a
  | _, a => uOpCall 1000 2340 a

private def uOpStepE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → URes → URes
  | .inl p, a => uOpPure (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p) a
  | .inr (.inl _), a => uOpCall 1000 2340 a
  | .inr (.inr .spqrChainFromVn), a | .inr (.inr .spqrChainAddEpoch), a => uOpCall 3600 2340 a
  | .inr (.inr .aes256CbcDec), a => uOpCall 1000 (2340 + 117000) a
  | .inr (.inr _), a => uOpCall 1000 2340 a

private def uExprGF {S : Sig} {O : Ops S} (opStep : O.Op → URes → URes) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → URes
  | _, _, .var _ => ⟨true, 1, 6, 0, 0, 0⟩
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => ⟨true, 1, 4, 0, 0, 0⟩
  | _, _, .nil => ⟨true, 1, 11, 0, 0, 0⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      uBinF 6 10 34 (uExprGF opStep a) (uExprGF opStep b)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a =>
      uUnF 8 (uExprGF opStep a)
  | _, _, .lt a b => uBinF 6 11 35 (uExprGF opStep a) (uExprGF opStep b)
  | _, _, .eqN a b => uBinF 6 15 39 (uExprGF opStep a) (uExprGF opStep b)
  | _, _, .ite c a b =>
      uTriF 3 6 18 (uExprGF opStep c) (uExprGF opStep a) (uExprGF opStep b)
  | _, _, .pair a b => uBinF 6 18 42 (uExprGF opStep a) (uExprGF opStep b)
  | _, _, .fst a | _, _, .snd a => uUnF 9 (uExprGF opStep a)
  | _, _, .inl a | _, _, .inr a | _, _, .some a => uUnF 16 (uExprGF opStep a)
  | _, _, .caseOpt e n s =>
      uTriF 3 21 33 (uExprGF opStep e) (uExprGF opStep n) (uExprGF opStep s)
  | _, _, .caseSum e l r =>
      uTriF 3 39 51 (uExprGF opStep e) (uExprGF opStep l) (uExprGF opStep r)
  | _, _, .letE e b => uBinF 1 6 6 (uExprGF opStep e) (uExprGF opStep b)
  | _, _, .op o a => opStep o (uExprGF opStep a)
  | _, _, .cons x l => uBinF 6 28 52 (uExprGF opStep x) (uExprGF opStep l)
  | _, _, .len l => uUnF 5 (uExprGF opStep l)
  | _, _, .take n l => uBinF 6 19 43 (uExprGF opStep n) (uExprGF opStep l)
  | _, _, .appendL _ a b => uBinF 6 37 61 (uExprGF opStep a) (uExprGF opStep b)
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      uBinF 3 52 64 (uExprGF opStep l) (uExprGF opStep p)
  | _, _, .foldrB _ l z f =>
      uTriF 13 52 181 (uExprGF opStep l) (uExprGF opStep z) (uExprGF opStep f)
  | _, _, .tconst a => uUnF 40 (uExprGF opStep a)
  | _, _, .tget m i => uBinF 6 40 64 (uExprGF opStep m) (uExprGF opStep i)
  | _, _, .tset m i a =>
      uTriF 8 52 88 (uExprGF opStep m) (uExprGF opStep i) (uExprGF opStep a)

private def uCompGF {S : Sig} {O : Ops S} (opStep : O.Op → URes → URes)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → CRes
  | _, _, .ret e => cRetF (uExprGF opStep e)
  | _, _, .bind c k => cBindF (uCompGF opStep gQ c) (uCompGF opStep gQ k)
  | _, _, .ite b c d => cBranchF 6 18 (uExprGF opStep b) (uCompGF opStep gQ c) (uCompGF opStep gQ d)
  | _, _, .caseOpt e n s => cBranchF 21 33 (uExprGF opStep e) (uCompGF opStep gQ n) (uCompGF opStep gQ s)
  | _, _, .caseSum e l r => cBranchF 39 51 (uExprGF opStep e) (uCompGF opStep gQ l) (uCompGF opStep gQ r)
  | _, _, .sample _ e => cSampleF (uExprGF opStep e)
  | _, _, .query _ e => cQueryF gQ (uExprGF opStep e)
  | _, _, .iter _ e b => cLoop1F 28 40 (uExprGF opStep e) (uCompGF opStep gQ b)
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      cLoop1F 52 64 (uExprGF opStep e) (uCompGF opStep gQ b)
  | _, _, .consumeFirstM _ l p mk =>
      cConsumeF (uExprGF opStep l) (uCompGF opStep gQ p) (uExprGF opStep mk)
  | _, _, .foldM _ l z f =>
      cFoldF (uExprGF opStep l) (uExprGF opStep z) (uCompGF opStep gQ f)

private theorem uExprGF_eq {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    (opStep : O.Op → URes → URes)
    (hOp : ∀ o a, opStep o a = uOpF (isC o) (opL o) (opW o) (opQL o) (opQW o) a)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    uExprGF opStep e = uExprG isC opL opW opQL opQW e := by
  induction e with
  | op o a ih =>
      simp only [uExprGF, uExprG, ih, hOp]
      rcases uExprG isC opL opW opQL opQW a with ⟨_ | _, _, _, _, _, _⟩ <;>
        cases isC o <;> rfl
  | _ => simp only [uExprGF, uExprG, uUnF_eq, uBinF_eq, uTriF_eq, *]

private theorem uCompGF_eq {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    (opStep : O.Op → URes → URes)
    (hOp : ∀ o a, opStep o a = uOpF (isC o) (opL o) (opW o) (opQL o) (opQW o) a)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    uCompGF opStep gQ c = uCompG isC opL opW opQL opQW gQ c := by
  have hE := fun {Γ t} (e : Expr O Γ t) => uExprGF_eq isC opL opW opQL opQW opStep hOp e
  induction c with
  | ret e =>
      simp only [uCompGF, uCompG, hE]
      rcases uExprG isC opL opW opQL opQW e with ⟨_ | _, _, _, _, _, _⟩ <;> rfl
  | bind c k ihc ihk =>
      simp only [uCompGF, uCompG, ihc, ihk]
      rcases uCompG isC opL opW opQL opQW gQ c with ⟨_, _, _, _, _, _, _⟩
      rcases uCompG isC opL opW opQL opQW gQ k with ⟨_, _, _, _, _, _, _⟩; rfl
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      simp only [uCompGF, uCompG, hE, ihc, ihd, cBranchF_eq]
  | sample _ e =>
      simp only [uCompGF, uCompG, hE]
      rcases uExprG isC opL opW opQL opQW e with ⟨_ | _, _, _, _, _, _⟩ <;> rfl
  | query _ e =>
      simp only [uCompGF, uCompG, hE]
      rcases uExprG isC opL opW opQL opQW e with ⟨_ | _, _, _, _, _, _⟩ <;> rfl
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
      simp only [uCompGF, uCompG, hE, ihb, cLoop1F_eq]
  | consumeFirstM _ l p mk ihp =>
      simp only [uCompGF, uCompG, hE, ihp]
      rcases uExprG isC opL opW opQL opQW l with ⟨_ | _, _, _, _, _, _⟩ <;>
      rcases uCompG isC opL opW opQL opQW gQ p with ⟨_, _, _, _, _, _, _⟩ <;>
      rcases uExprG isC opL opW opQL opQW mk with ⟨_ | _, _, _, _, _, _⟩ <;> rfl
  | foldM _ l z f ihf =>
      simp only [uCompGF, uCompG, hE, ihf]
      rcases uExprG isC opL opW opQL opQW l with ⟨_ | _, _, _, _, _, _⟩ <;>
      rcases uExprG isC opL opW opQL opQW z with ⟨_ | _, _, _, _, _, _⟩ <;>
      rcases uCompG isC opL opW opQL opQW gQ f with ⟨_, _, _, _, _, _, _⟩ <;> rfl

private theorem uOpStepA_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (a : URes) :
    uOpStepA o a = uOpF (aIsC o) (aOpL o) (aOpW o) (aOpQL o) (aOpQW o) a := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩
  · rcases o with (o | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
    · dsimp only [uOpStepA, uOpPure, uOpF, aIsC, aOpL, aOpW]; rw [pureOpLW_eq]; rfl
    · cases cc <;> rfl
    · rfl
    · rfl
    · cases os <;> rfl
    · cases osp <;> rfl
    · cases op <;> rfl
  · rcases o with (o | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
    · dsimp only [uOpStepA, uOpPure, uOpF, aIsC, aOpL, aOpW]; rw [pureOpLW_eq]; rfl
    · cases cc <;> rfl
    · rfl
    · rfl
    · cases os <;> rfl
    · cases osp <;> rfl
    · cases op <;> rfl

private theorem uOpStepE_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) (a : URes) :
    uOpStepE (Pt := Pt) o a =
      uOpF (eIsC (Pt := Pt) o) (eOpL (Pt := Pt) o) (eOpW (Pt := Pt) o)
        (eOpQL (Pt := Pt) o) (eOpQW (Pt := Pt) o) a := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩
  · rcases o with o | cc | c
    · dsimp only [uOpStepE, uOpPure, uOpF, eIsC, eOpL, eOpW, aIsC, aOpL, aOpW,
        Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp]; rw [pureOpLW_eq]; rfl
    · cases cc <;> rfl
    · cases c <;> rfl
  · rcases o with o | cc | c
    · dsimp only [uOpStepE, uOpPure, uOpF, eIsC, eOpL, eOpW, aIsC, aOpL, aOpW,
        Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp]; rw [pureOpLW_eq]; rfl
    · cases cc <;> rfl
    · cases c <;> rfl

/-! ## §1. Order Predicates, `Nat.ble` Reflection, Monotonicity, & `eOp128` Bridge -/

private structure UResLe (a b : URes) : Prop where
  qf : a.qf = b.qf
  nodes : a.nodes ≤ b.nodes
  len : a.len ≤ b.len
  opW : a.opW ≤ b.opW
  mprimQ : a.mprimQ ≤ b.mprimQ
  qLen : a.qLen ≤ b.qLen

private theorem UResLe.compN {a b : URes} (h : UResLe a b) : a.compN ≤ b.compN := by
  unfold URes.compN; rw [h.qf]; split_ifs <;> have := h.nodes <;> omega

private theorem UResLe.refl (a : URes) : UResLe a a :=
  ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem UResLe.trans {a b c : URes} (h1 : UResLe a b) (h2 : UResLe b c) : UResLe a c :=
  ⟨h1.qf.trans h2.qf, h1.nodes.trans h2.nodes, h1.len.trans h2.len, h1.opW.trans h2.opW,
   h1.mprimQ.trans h2.mprimQ, h1.qLen.trans h2.qLen⟩

private theorem UResLe.uBin {nE lQ lE : ℕ} {a₁ b₁ a₂ b₂ : URes}
    (h1 : UResLe a₁ b₁) (h2 : UResLe a₂ b₂) :
    UResLe (uBin nE lQ lE a₁ a₂) (uBin nE lQ lE b₁ b₂) := by
  have hc1 := h1.compN; have hc2 := h2.compN
  rcases h1 with ⟨hq1, hn1, hl1, hw1, hm1, hql1⟩
  rcases h2 with ⟨hq2, hn2, hl2, hw2, hm2, hql2⟩
  change UResLe (if a₁.qf && a₂.qf then _ else _) (if b₁.qf && b₂.qf then _ else _)
  rw [hq1, hq2]
  split_ifs <;> exact ⟨rfl, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

private theorem UResLe.uTri {nE lQ lE : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : URes}
    (h1 : UResLe a₁ b₁) (h2 : UResLe a₂ b₂) (h3 : UResLe a₃ b₃) :
    UResLe (uTri nE lQ lE a₁ a₂ a₃) (uTri nE lQ lE b₁ b₂ b₃) := by
  have hc1 := h1.compN; have hc2 := h2.compN; have hc3 := h3.compN
  rcases h1 with ⟨hq1, hn1, hl1, hw1, hm1, hql1⟩
  rcases h2 with ⟨hq2, hn2, hl2, hw2, hm2, hql2⟩
  rcases h3 with ⟨hq3, hn3, hl3, hw3, hm3, hql3⟩
  change UResLe (if a₁.qf && a₂.qf && a₃.qf then _ else _) (if b₁.qf && b₂.qf && b₃.qf then _ else _)
  rw [hq1, hq2, hq3]
  split_ifs <;> exact ⟨rfl, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

private abbrev uOp (isC : Bool) (opL opW opQL opQW : ℕ) (sa : URes) : URes :=
  if isC then
    ⟨false, sa.compN + 35, sa.len + 450, sa.opW + 1400 + opQW, sa.mprimQ + 1, sa.qLen + opQL⟩
  else if sa.qf then ⟨true, sa.nodes + 1, sa.len + opL, sa.opW + opW, 0, 0⟩
  else ⟨false, sa.compN + 4, sa.len + 12 + opL, sa.opW + opW, sa.mprimQ, sa.qLen⟩

private theorem UResLe.uOp {isC : Bool} {opL opW opQL opQW : ℕ} {a b : URes}
    (h : UResLe a b) : UResLe (uOp isC opL opW opQL opQW a) (uOp isC opL opW opQL opQW b) := by
  have hc := h.compN
  rcases h with ⟨hq, hn, hl, hw, hm, hql⟩
  change UResLe (if isC = true then _ else if a.qf = true then _ else _)
    (if isC = true then _ else if b.qf = true then _ else _)
  rw [hq]
  split_ifs <;> exact ⟨rfl, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

private theorem uOpF_eq (isC : Bool) (opL opW opQL opQW : ℕ) (a : URes) :
    uOpF isC opL opW opQL opQW a = uOp isC opL opW opQL opQW a := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩ <;> cases isC <;> rfl

private def uresLeB : URes → URes → Bool
  | ⟨q1, n1, l1, w1, m1, ql1⟩, ⟨q2, n2, l2, w2, m2, ql2⟩ =>
      (q1 == q2) && Nat.ble n1 n2 && Nat.ble l1 l2 &&
        Nat.ble w1 w2 && Nat.ble m1 m2 && Nat.ble ql1 ql2

private theorem uresLe_of_leB {a b : URes} (h : uresLeB a b = true) : UResLe a b := by
  rcases a with ⟨q1, n1, l1, w1, m1, ql1⟩; rcases b with ⟨q2, n2, l2, w2, m2, ql2⟩
  simp only [uresLeB, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem uresLe_of_fastE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {e : Expr (e2eOps ℓ P C K decT encT) Γ t} {b : URes}
    (h : uresLeB (uExprGF (uOpStepE (Pt := Pt)) e) b = true) :
    UResLe (eU Pt e) b :=
  uExprGF_eq _ _ _ _ _ (uOpStepE (Pt := Pt)) uOpStepE_eq e ▸ uresLe_of_leB h

private theorem uresLe_of_fastA {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) Γ t} {b : URes}
    (h : uresLeB (uExprGF uOpStepA e) b = true) :
    UResLe (aU e) b :=
  uExprGF_eq _ _ _ _ _ uOpStepA uOpStepA_eq e ▸ uresLe_of_leB h

private theorem UResLe.reflFE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {e : Expr (e2eOps ℓ P C K decT encT) Γ t} :
    UResLe (eU Pt e) (uExprGF (uOpStepE (Pt := Pt)) e) :=
  uExprGF_eq _ _ _ _ _ (uOpStepE (Pt := Pt)) uOpStepE_eq e ▸ UResLe.refl _

private theorem UResLe.reflFA {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) Γ t} :
    UResLe (aU e) (uExprGF uOpStepA e) :=
  uExprGF_eq _ _ _ _ _ uOpStepA uOpStepA_eq e ▸ UResLe.refl _

private structure CResLe (a b : CRes) : Prop where
  nodes : a.nodes ≤ b.nodes
  len : a.len ≤ b.len
  opW : a.opW ≤ b.opW
  samps : a.samps ≤ b.samps
  mprimQ : a.mprimQ ≤ b.mprimQ
  gameQ : a.gameQ ≤ b.gameQ
  qLen : a.qLen ≤ b.qLen

private theorem CResLe.refl (a : CRes) : CResLe a a :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem CResLe.trans {a b c : CRes} (h1 : CResLe a b) (h2 : CResLe b c) : CResLe a c :=
  ⟨h1.nodes.trans h2.nodes, h1.len.trans h2.len, h1.opW.trans h2.opW, h1.samps.trans h2.samps,
   h1.mprimQ.trans h2.mprimQ, h1.gameQ.trans h2.gameQ, h1.qLen.trans h2.qLen⟩

private theorem CResLe.add {a₁ b₁ a₂ b₂ : CRes} (h1 : CResLe a₁ b₁) (h2 : CResLe a₂ b₂) :
    CResLe (a₁.add a₂) (b₁.add b₂) :=
  ⟨Nat.add_le_add h1.nodes h2.nodes, Nat.add_le_add h1.len h2.len, Nat.add_le_add h1.opW h2.opW,
   Nat.add_le_add h1.samps h2.samps, Nat.add_le_add h1.mprimQ h2.mprimQ,
   Nat.add_le_add h1.gameQ h2.gameQ, Nat.add_le_add h1.qLen h2.qLen⟩

private abbrev cRet (se : URes) : CRes :=
  ⟨se.compN, se.len, se.opW, 0, se.mprimQ, 0, se.qLen⟩

private abbrev cBind (sc sk : CRes) : CRes :=
  ⟨sc.nodes + sk.nodes + 1, sc.len + sk.len + 6, sc.opW + sk.opW, sc.samps + sk.samps,
   sc.mprimQ + sk.mprimQ, sc.gameQ + sk.gameQ, sc.qLen + sk.qLen⟩

private theorem cRetF_eq (a : URes) : cRetF a = cRet a := by
  rcases a with ⟨_ | _, _, _, _, _, _⟩ <;> rfl

private theorem cBindF_eq (a b : CRes) : cBindF a b = cBind a b := by
  rcases a with ⟨_, _, _, _, _, _, _⟩; rcases b with ⟨_, _, _, _, _, _, _⟩; rfl

private theorem CResLe.ret {a b : URes} (h : UResLe a b) : CResLe (cRet a) (cRet b) :=
  ⟨h.compN, h.len, h.opW, le_rfl, h.mprimQ, le_rfl, h.qLen⟩

private theorem CResLe.bind {a₁ b₁ a₂ b₂ : CRes} (h1 : CResLe a₁ b₁) (h2 : CResLe a₂ b₂) :
    CResLe (cBind a₁ a₂) (cBind b₁ b₂) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add h1.nodes h2.nodes) 1,
   Nat.add_le_add_right (Nat.add_le_add h1.len h2.len) 6,
   Nat.add_le_add h1.opW h2.opW, Nat.add_le_add h1.samps h2.samps,
   Nat.add_le_add h1.mprimQ h2.mprimQ, Nat.add_le_add h1.gameQ h2.gameQ,
   Nat.add_le_add h1.qLen h2.qLen⟩

private theorem CResLe.cBranch {lQ lE : ℕ} {e₁ e₂ : URes} {c₁ c₂ d₁ d₂ : CRes}
    (he : UResLe e₁ e₂) (hc : CResLe c₁ c₂) (hd : CResLe d₁ d₂) :
    CResLe (cBranch lQ lE e₁ c₁ d₁) (cBranch lQ lE e₂ c₂ d₂) := by
  have hcn := he.compN
  rcases he with ⟨hq, hn, hl, hw, hm, hql⟩
  rcases hc with ⟨cn, cl, cw, cs, cm, cg, cql⟩
  rcases hd with ⟨dn, dl, dw, ds, dm, dg, dql⟩
  change CResLe ⟨(if e₁.qf = true then _ else _) + _ + _, _ + _ + _ + (if e₁.qf = true then _ else _), _, _, _, _, _⟩
    ⟨(if e₂.qf = true then _ else _) + _ + _, _ + _ + _ + (if e₂.qf = true then _ else _), _, _, _, _, _⟩
  rw [hq]
  refine ⟨?_, ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega

private def cresLeB : CRes → CRes → Bool
  | ⟨n1, l1, w1, s1, m1, g1, q1⟩, ⟨n2, l2, w2, s2, m2, g2, q2⟩ =>
      Nat.ble n1 n2 && Nat.ble l1 l2 && Nat.ble w1 w2 &&
        Nat.ble s1 s2 && Nat.ble m1 m2 && Nat.ble g1 g2 && Nat.ble q1 q2

private theorem cresLe_of_leB {a b : CRes} (h : cresLeB a b = true) : CResLe a b := by
  rcases a with ⟨n1, l1, w1, s1, m1, g1, q1⟩; rcases b with ⟨n2, l2, w2, s2, m2, g2, q2⟩
  simp only [cresLeB, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem cresLe_of_fastE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T} {gQ : ℕ}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {c : Comp (e2eOps ℓ P C K decT encT) I Γ t} {b : CRes}
    (h : cresLeB (uCompGF (uOpStepE (Pt := Pt)) gQ c) b = true) :
    CResLe (eC Pt gQ c) b :=
  uCompGF_eq _ _ _ _ _ (uOpStepE (Pt := Pt)) uOpStepE_eq gQ c ▸ cresLe_of_leB h

private theorem cresLe_of_fastA {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {gQ : ℕ}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) I Γ t} {b : CRes}
    (h : cresLeB (uCompGF uOpStepA gQ c) b = true) :
    CResLe (aC gQ c) b :=
  uCompGF_eq _ _ _ _ _ uOpStepA uOpStepA_eq gQ c ▸ cresLe_of_leB h

private theorem CResLe.reflFE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T} {gQ : ℕ}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {c : Comp (e2eOps ℓ P C K decT encT) I Γ t} :
    CResLe (eC Pt gQ c) (uCompGF (uOpStepE (Pt := Pt)) gQ c) :=
  uCompGF_eq _ _ _ _ _ (uOpStepE (Pt := Pt)) uOpStepE_eq gQ c ▸ CResLe.refl _

private theorem CResLe.reflFA {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {gQ : ℕ}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) I Γ t} :
    CResLe (aC gQ c) (uCompGF uOpStepA gQ c) :=
  uCompGF_eq _ _ _ _ _ uOpStepA uOpStepA_eq gQ c ▸ CResLe.refl _

private theorem cresLe_trans_leB {a b c : CRes} (h : CResLe a b) (hb : cresLeB b c = true) :
    CResLe a c := h.trans (cresLe_of_leB hb)

private theorem CResLe.compRet {S : Sig} {O : Ops S} {isC opL opW opQL opQW}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {gQ : ℕ} {Γ t}
    {e : Expr O Γ t} {re : URes} (h : UResLe (uExprG isC opL opW opQL opQW e) re) :
    CResLe (uCompG isC opL opW opQL opQW gQ (.ret e : Comp O I Γ t)) (cRetF re) :=
  cRetF_eq re ▸ CResLe.ret h

private theorem CResLe.compBind {S : Sig} {O : Ops S} {isC opL opW opQL opQW}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {gQ : ℕ} {Γ a b}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {rc rk : CRes}
    (hc : CResLe (uCompG isC opL opW opQL opQW gQ c) rc)
    (hk : CResLe (uCompG isC opL opW opQL opQW gQ k) rk) :
    CResLe (uCompG isC opL opW opQL opQW gQ (.bind c k)) (cBindF rc rk) :=
  cBindF_eq rc rk ▸ CResLe.bind hc hk

private theorem CResLe.compIte {S : Sig} {O : Ops S} {isC opL opW opQL opQW}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {gQ : ℕ} {Γ t}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {rb : URes} {rc rd : CRes}
    (hb : UResLe (uExprG isC opL opW opQL opQW b) rb)
    (hc : CResLe (uCompG isC opL opW opQL opQW gQ c) rc)
    (hd : CResLe (uCompG isC opL opW opQL opQW gQ d) rd) :
    CResLe (uCompG isC opL opW opQL opQW gQ (.ite b c d))
      (cBranchF 6 18 rb rc rd) :=
  cBranchF_eq 6 18 rb rc rd ▸ CResLe.cBranch hb hc hd

private theorem CResLe.compCaseOpt {S : Sig} {O : Ops S} {isC opL opW opQL opQW}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {gQ : ℕ} {Γ a b}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ b} {s : Comp O I (a :: Γ) b} {re : URes} {rn rs : CRes}
    (he : UResLe (uExprG isC opL opW opQL opQW e) re)
    (hn : CResLe (uCompG isC opL opW opQL opQW gQ n) rn)
    (hs : CResLe (uCompG isC opL opW opQL opQW gQ s) rs) :
    CResLe (uCompG isC opL opW opQL opQW gQ (.caseOpt e n s))
      (cBranchF 21 33 re rn rs) :=
  cBranchF_eq 21 33 re rn rs ▸ CResLe.cBranch he hn hs

private theorem CResLe.compCaseSum {S : Sig} {O : Ops S} {isC opL opW opQL opQW}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {gQ : ℕ} {Γ a b c}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) c} {r : Comp O I (b :: Γ) c}
    {re : URes} {rl rr : CRes}
    (he : UResLe (uExprG isC opL opW opQL opQW e) re)
    (hl : CResLe (uCompG isC opL opW opQL opQW gQ l) rl)
    (hr : CResLe (uCompG isC opL opW opQL opQW gQ r) rr) :
    CResLe (uCompG isC opL opW opQL opQW gQ (.caseSum e l r))
      (cBranchF 39 51 re rl rr) :=
  cBranchF_eq 39 51 re rl rr ▸ CResLe.cBranch he hl hr

private theorem UResLe.eLetE {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ a b}
    {e : Expr O Γ a} {bd : Expr O (a :: Γ) b} {re rb : URes}
    (he : UResLe (uExprG isC opL opW opQL opQW e) re)
    (hb : UResLe (uExprG isC opL opW opQL opQW bd) rb) :
    UResLe (uExprG isC opL opW opQL opQW (.letE e bd))
      (uBinF 1 6 6 re rb) := uBinF_eq 1 6 6 re rb ▸ UResLe.uBin he hb

private theorem UResLe.ePair {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ a b}
    {x : Expr O Γ a} {y : Expr O Γ b} {rx ry : URes}
    (hx : UResLe (uExprG isC opL opW opQL opQW x) rx)
    (hy : UResLe (uExprG isC opL opW opQL opQW y) ry) :
    UResLe (uExprG isC opL opW opQL opQW (.pair x y))
      (uBinF 6 18 42 rx ry) := uBinF_eq 6 18 42 rx ry ▸ UResLe.uBin hx hy

private theorem UResLe.eIte {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ t}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {rc ra rb : URes}
    (hc : UResLe (uExprG isC opL opW opQL opQW c) rc)
    (ha : UResLe (uExprG isC opL opW opQL opQW a) ra)
    (hb : UResLe (uExprG isC opL opW opQL opQW b) rb) :
    UResLe (uExprG isC opL opW opQL opQW (.ite c a b))
      (uTriF 3 6 18 rc ra rb) := uTriF_eq 3 6 18 rc ra rb ▸ UResLe.uTri hc ha hb

private theorem UResLe.eCaseOpt {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ a b}
    {e : Expr O Γ (.opt a)} {n : Expr O Γ b} {s : Expr O (a :: Γ) b} {re rn rs : URes}
    (he : UResLe (uExprG isC opL opW opQL opQW e) re)
    (hn : UResLe (uExprG isC opL opW opQL opQW n) rn)
    (hs : UResLe (uExprG isC opL opW opQL opQW s) rs) :
    UResLe (uExprG isC opL opW opQL opQW (.caseOpt e n s))
      (uTriF 3 21 33 re rn rs) :=
  uTriF_eq 3 21 33 re rn rs ▸ UResLe.uTri he hn hs

private theorem UResLe.eOp {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ}
    (o : O.Op) {e : Expr O Γ (O.dom o)} {re : URes}
    (he : UResLe (uExprG isC opL opW opQL opQW e) re) :
    UResLe (uExprG isC opL opW opQL opQW (.op o e))
      (uOpF (isC o) (opL o) (opW o) (opQL o) (opQW o) re) :=
  uOpF_eq (isC o) (opL o) (opW o) (opQL o) (opQW o) re ▸ UResLe.uOp he

local macro "ures_done" : tactic => `(tactic| (
  try casesm* UResLe _ _, CResLe _ _
  try dsimp -zeta only at *
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp -zeta only; omega)))
local macro "cres_done" : tactic => `(tactic| (
  try casesm* UResLe _ _, CResLe _ _
  try dsimp -zeta only at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp -zeta only; omega)))

private theorem uExprG_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)}
    {t : Ty S} (v : _root_.ReductionDsl.Var Γ t) :
    UResLe (uExprG isC opL opW opQL opQW (.var v : Expr O Γ t)) u5R := u5_simp
private theorem uExprG_fst_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)}
    {a b : Ty S} (v : _root_.ReductionDsl.Var Γ (.prod a b)) :
    UResLe (uExprG isC opL opW opQL opQW (.fst (.var v) : Expr O Γ a)) u5R := u5_simp
private theorem uExprG_snd_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)}
    {a b : Ty S} (v : _root_.ReductionDsl.Var Γ (.prod a b)) :
    UResLe (uExprG isC opL opW opQL opQW (.snd (.var v) : Expr O Γ b)) u5R := u5_simp

private theorem uCompG_gQ_eq_of_gameQ_zero {S : Sig} {O : Ops S} (isC : O.Op → Bool)
    (opL opW opQL opQW : O.Op → ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (gQ : ℕ) {Γ t} (c : Comp O I Γ t) (h0 : (uCompG isC opL opW opQL opQW 0 c).gameQ = 0) :
    uCompG isC opL opW opQL opQW gQ c = uCompG isC opL opW opQL opQW 0 c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [uCompG] at h0
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      simp only [uCompG, cBranch] at h0 ⊢; rw [ihc (by omega), ihk (by omega)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [uCompG, cLoop1] at h0 ⊢; rw [ih h0]

section DrAddrBounds
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem uExprG_optBytes32LitE_le {Γ : List (Ty (e2eSig ℓ))}
    (opt : Option Bytes) (h : ∀ bs ∈ opt, bs.length ≤ 128) :
    UResLe (eU Pt (E2E.Dsl.DrSessionSimHooks.optBytes32LitE (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Γ := Γ) opt)) ⟨true, 3, 162, 6922, 0, 0⟩ := by
  cases opt with
  | none => exact uresLe_of_fastE (by as_aux_lemma => kernel_rfl)
  | some bs =>
      have hbs := h bs rfl
      cases bs with
      | nil => exact uresLe_of_fastE (by as_aux_lemma => kernel_rfl)
      | cons b bs' =>
          change UResLe ⟨true, 1 + 1 + 1, 4 + (14 + (b :: bs').length) + 16,
            0 + (10 + 54 * (b :: bs').length), 0, 0⟩ ⟨true, 3, 162, 6922, 0, 0⟩
          exact ⟨rfl, le_rfl, by dsimp only; omega, by dsimp only; omega, le_rfl, le_rfl⟩

private theorem uExprG_sendAddrsE_le {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    UResLe (eU Pt (E2E.Dsl.DrSessionSimHooks.sendAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) isB))
      (uTriF 3 6 18 (uExprGF (uOpStepE (Pt := Pt)) isB)
        ⟨true, 3, 162, 6922, 0, 0⟩ ⟨true, 3, 162, 6922, 0, 0⟩) :=
  UResLe.eIte UResLe.reflFE
    (uExprG_optBytes32LitE_le (Pt := Pt) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))
    (uExprG_optBytes32LitE_le (Pt := Pt) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))

private theorem uExprG_expectedAddrsE_le {Γ : List (Ty (e2eSig ℓ))}
    (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    UResLe (eU Pt (E2E.Dsl.DrSessionSimHooks.expectedAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) isB))
      (uTriF 3 6 18 (uExprGF (uOpStepE (Pt := Pt)) isB)
        ⟨true, 3, 162, 6922, 0, 0⟩ ⟨true, 3, 162, 6922, 0, 0⟩) :=
  UResLe.eIte UResLe.reflFE
    (uExprG_optBytes32LitE_le (Pt := Pt) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))
    (uExprG_optBytes32LitE_le (Pt := Pt) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))
end DrAddrBounds

/-! ## §2. Kernel-Checked `uExprG` / `uCompG` Bounds on All Subprograms -/

section SubprogramBounds
variable {Pt : Type} (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

local notation "AO" => atomicE2EOps ℓ P C K decT encT
local notation "AT" => Ty (atomicSig ℓ Pt)
local notation "AE" => Expr (atomicE2EOps ℓ P C K decT encT)

private theorem k_drSendStageCallC :
    CResLe (eC Pt 0 (E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC (ℓ := ℓ) P C K decT encT))
      ⟨1258, 26335, 82640, 0, 8, 0, 13200⟩ := by
  apply cresLe_trans_leB
  · dsimp only [E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC]
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    rw [uCompG_renComp]
    dsimp only [E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx,
      E2E.Dsl.DrSessionSimSend.drSendC]
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compRet
    dsimp only [E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.TablesHonest.e2eCryptoOp]
    apply UResLe.eLetE (UResLe.reflFE)
    apply UResLe.eCaseOpt (UResLe.reflFE) (UResLe.reflFE)
    apply UResLe.eLetE (UResLe.reflFE)
    apply UResLe.ePair (UResLe.reflFE)
    apply UResLe.eOp
    apply UResLe.ePair (UResLe.reflFE)
    apply UResLe.ePair (UResLe.reflFE)
    apply UResLe.ePair (UResLe.reflFE)
    apply UResLe.ePair (hy := UResLe.reflFE)
    exact UResLe.eIte (UResLe.reflFE) (uExprG_sendAddrsE_le _) (UResLe.reflFE)
  · as_aux_lemma => kernel_rfl

private theorem k_drReceiveC {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)))
    {ue : URes} (he : UResLe (eU Pt e) ue) :
    CResLe (eC Pt 0 (E2E.Dsl.DrSessionSimRecv.drReceiveC
      (E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I e))
      (cBindF (cRetF ue) ⟨4157, 68149, 355394, 0, 18, 0, 28400⟩) := by
  dsimp only [E2E.Dsl.DrSessionSimRecv.drReceiveC]
  apply CResLe.compBind (CResLe.compRet he)
  apply cresLe_trans_leB
  · apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compRet
    dsimp only [E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.TablesHonest.e2eCryptoOp]
    apply UResLe.eLetE (UResLe.reflFE)
    apply UResLe.eLetE (UResLe.reflFE)
    apply UResLe.eIte (ha := UResLe.reflFE) (hb := UResLe.reflFE)
    apply UResLe.eOp
    apply UResLe.ePair (UResLe.reflFE)
    exact UResLe.ePair (uExprG_expectedAddrsE_le _) (UResLe.reflFE)
  · as_aux_lemma => kernel_rfl

private theorem k01_kiQueryOkE (q n : ℕ) :
    UResLe (eU Pt (E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q n
      (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨false, 874, 10392, 15490, 4, 4000⟩ :=
  uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k02_mirrorClampedBodyE (b : QueryBudget) :
    UResLe (eU Pt (mirrorClampedBodyE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) S b))
      ⟨true, 968, 11970, 0, 0, 0⟩ := uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k03_prepStartSpkE (a b c d e : ℕ) :
    UResLe (eU Pt (E2E.Dsl.E2EStateRepr.prepStartSpkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) a b c d e
      (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨true, 1411, 30218, 64042, 0, 0⟩ :=
  uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k04_finishSpkWithPqrClampedBodyE (b : QueryBudget) (q : ℕ) :
    UResLe (eU Pt (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b q)) ⟨false, 1628, 27331, 44028, 6, 6000⟩ :=
  uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k05_finishKindE (q : ℕ) :
    UResLe (eU Pt (E2E.Dsl.FreshnessSim.finishKindE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q (Γ := [.prod (e2eDrvStateTy S ℓ) .bool])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨true, 74, 680, 0, 0, 0⟩ :=
  uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k06_drvSetBitE :
    UResLe (eU Pt (E2E.Dsl.M3Interfaces.drvSetBitE (S := S) (ℓ := ℓ) (O := e2eOps ℓ P C K decT encT)
      (Γ := [.prod (e2eDrvStateTy S ℓ) .bool]) (.fst (.var .zero)) (.snd (.var .zero))))
      ⟨true, 57, 552, 0, 0, 0⟩ := uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k07_promoteSlotKC (q : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.StartAndExtSm.promoteSlotKC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q
      (Γ := [.prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨331, 3453, 2332, 0, 0, 0, 0⟩ :=
  cresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k08_extSmStepC (a b c : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) a b c
      (Γ := [.prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨1204, 34866, 151140, 0, 0, 5, 5500⟩ :=
  cresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k09_finishPrefixClampedC (q n : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.FreshnessSim.finishPrefixClampedC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q n
      (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨1184, 11699, 45024, 1, 12, 0, 12000⟩ :=
  cresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k10_kiStepBodyClampedC (q : ℕ) (b : QueryBudget) :
    CResLe (eC Pt 1100 (kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q b)) ⟨19891, 316032, 951658, 25, 136, 0, 136000⟩ := by
  apply cresLe_trans_leB
  · dsimp only [kiStepBodyClampedC]
    exact CResLe.compIte (k01_kiQueryOkE (Pt := Pt) S ℓ P C K decT encT b.q_total
        (min q (min b.q_total S.N_send_tot))) (CResLe.reflFE) (CResLe.reflFE)
  · as_aux_lemma => kernel_rfl

private theorem k11_localStartBodyClampedC (b : QueryBudget) (q : ℕ) (bm : Bool) :
    CResLe (eC Pt 1100 (localStartBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b q bm)) ⟨6827, 139961, 294122, 1, 6, 0, 6000⟩ := by
  apply cresLe_trans_leB
  · dsimp only [localStartBodyClampedC]
    exact CResLe.compCaseOpt (k03_prepStartSpkE (Pt := Pt) S ℓ P C K decT encT
        (min q (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
        b.q_total b.q_total) (CResLe.reflFE) (CResLe.reflFE)
  · as_aux_lemma => kernel_rfl

private theorem k12_prepLocalSmE2EE (a b c : ℕ) :
    UResLe (eU Pt (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a b c))
      ⟨true, 888, 31253, 149966, 0, 0⟩ := uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k13_finishLocalSmE2EE (a : ℕ) :
    UResLe (eU Pt (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a))
      ⟨true, 244, 2460, 0, 0, 0⟩ := uresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k14_drTrSendStageC (a b c : ℕ) :
    CResLe (eC Pt 0 (drTrSendStageC (ℓ := ℓ) P C K decT encT a b c)) ⟨2315, 36070, 82640, 1, 8, 0, 13200⟩ := by
  apply cresLe_trans_leB
  · dsimp only [drTrSendStageC]
    apply CResLe.compIte (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (hk := CResLe.reflFE)
    rw [uCompG_wk1Comp]
    exact k_drSendStageCallC (Pt := Pt) ℓ P C K decT encT
  · as_aux_lemma => kernel_rfl

private theorem k15_drChSendStageC (a b c : ℕ) :
    CResLe (eC Pt 0 (drChSendStageC (ℓ := ℓ) P C K decT encT a b c)) ⟨2386, 36659, 82640, 1, 8, 0, 13200⟩ := by
  apply cresLe_trans_leB
  · dsimp only [drChSendStageC]
    apply CResLe.compIte (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compIte (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (hk := CResLe.reflFE)
    rw [uCompG_wk1Comp]
    exact k_drSendStageCallC (Pt := Pt) ℓ P C K decT encT
  · as_aux_lemma => kernel_rfl

private theorem k16_dlCoreUnlifted (q : ℕ) :
    CResLe (eC Pt 0 (dlCoreUnlifted ℓ P C K decT encT q)) ⟨4931, 75606, 355410, 1, 18, 0, 28400⟩ := by
  apply cresLe_trans_leB
  · dsimp only [dlCoreUnlifted, E2E.Dsl.DrSessionSim.drDlArmC]
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compIte (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compCaseOpt (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (hk := CResLe.reflFE)
    exact k_drReceiveC (Pt := Pt) ℓ P C K decT encT _ _ (UResLe.reflFE)
  · as_aux_lemma => kernel_rfl

private theorem k17_ijCoreUnlifted (q qep : ℕ) :
    CResLe (eC Pt 0 (ijCoreUnlifted ℓ P C K decT encT q qep)) ⟨5292, 78963, 359150, 1, 19, 0, 29400⟩ := by
  apply cresLe_trans_leB
  · dsimp only [ijCoreUnlifted, E2E.Dsl.DrSessionSim.drIjArmC]
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compIte (UResLe.reflFE) (CResLe.reflFE)
    apply CResLe.compBind (CResLe.reflFE)
    apply CResLe.compBind (hk := CResLe.reflFE)
    exact k_drReceiveC (Pt := Pt) ℓ P C K decT encT _ _ (UResLe.reflFE)
  · as_aux_lemma => kernel_rfl

private theorem k18_crCoreUnlifted (q : ℕ) :
    CResLe (eC Pt 0 (crCoreUnlifted ℓ P C K decT encT q)) ⟨503, 4628, 0, 0, 0, 0, 0⟩ :=
  cresLe_of_fastE (by as_aux_lemma => kernel_rfl)

private theorem k19_finishHaltedSendBodyC {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (q : ℕ) {Δctx : List AT} :
    CResLe (aC 0 (finishHaltedSendBodyC (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I q (Δctx := Δctx))) ⟨1058, 13942, 35866, 0, 6, 0, 6000⟩ :=
  cresLe_of_fastA (by as_aux_lemma => kernel_rfl)

private theorem k20_findRevHonestWireIdxAtomicE (q : ℕ) {Γ : List AT} :
    UResLe (aU (findRevHonestWireIdxAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q
      (Γ := .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))) :: Γ)
      (.snd (.fst (.snd .v0))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
      ⟨true, 57, 597, 16, 0, 0⟩ := uresLe_of_fastA (by as_aux_lemma => kernel_rfl)

private theorem k21_kemOnDeliverPostAtomicE (q : ℕ) {Γ : List AT} :
    UResLe (aU (kemOnDeliverPostAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q
      (Γ := .prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt) ::
        .opt .nat :: .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))) :: Γ)
      (.fst (.snd (.snd .v2))) .v1 (.fst (.snd (.fst .v0))) (.fst (.fst (.snd .v2)))))
      ⟨false, 339, 4324, 19184, 1, 1000⟩ := uresLe_of_fastA (by as_aux_lemma => kernel_rfl)

private theorem k22_initTrackZeroE {Γ : List AT} :
    UResLe (aU (initKemFailSessionTrackAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Γ := Γ)
      (Expr.op (O := AO) (.inl (.inl (.bv256Lit 0#256))) .unit)))
      ⟨false, 172, 2026, 17532, 2, 2000⟩ := uresLe_of_fastA (by as_aux_lemma => kernel_rfl)

private theorem k23_initKemFailSessionTrack_start {Γ : List AT} :
    UResLe (aU (E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨false, 171, 1998, 15992, 2, 2000⟩ := uresLe_of_fastA (by as_aux_lemma => kernel_rfl)

private theorem k24_initKemFailSessionTrack_prefix {Γ : List AT} :
    UResLe (aU (E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨false, 171, 1998, 15992, 2, 2000⟩ := uresLe_of_fastA (by as_aux_lemma => kernel_rfl)

private theorem k25_atomicListGetOptE (n : ℕ) {Γ : List AT} {τ}
    (lE : AE Γ (.list τ)) (iE : AE Γ .nat) (hl : UResLe (aU lE) u5R) (hi : UResLe (aU iE) u5R) :
    UResLe (aU (atomicListGetOptE n lE iE)) ⟨true, 41, 448, 0, 0, 0⟩ := by
  dsimp only [atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, uExprG, uUn, uBin, uTri]
  simp only [hl.qf, hi.qf, Bool.and_self, ↓reduceIte]; ures_done

private theorem k26_atomicListSetE (n : ℕ) {Γ : List AT} {τ}
    (lE : AE Γ (.list τ)) (iE : AE Γ .nat) (xE : AE Γ τ)
    (hl : UResLe (aU lE) u5R) (hi : UResLe (aU iE) u5R) (hx : UResLe (aU xE) u5R) :
    UResLe (aU (atomicListSetE n lE iE xE)) ⟨true, 49, 572, 0, 0, 0⟩ := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, uExprG, uUn, uBin, uTri]
  simp only [hl.qf, hi.qf, hx.qf, Bool.and_self, ↓reduceIte]; ures_done

private theorem k27_krIsDrKeyRespAtomicE {Γ : List AT} :
    UResLe (aU (krIsDrKeyRespAtomicE (ℓ := ℓ) (Pt := Pt) (O := AO)
      (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨true, 28, 445, 0, 0, 0⟩ := uresLe_of_fastA (by as_aux_lemma => kernel_rfl)

/-! ## §3. Shared `haltedStepLocalSmGenC` & Subprogram Bounds -/

private theorem uExprG_appLift_dr_le {Γ : List AT} {a b : Ty (e2eSig ℓ)}
    (f : Expr (e2eOps ℓ P C K decT encT) [a] b) (arg : AE Γ (liftTy (Pt := Pt) a))
    {na la nf lf wf : ℕ}
    (harg : UResLe (aU arg) ⟨true, na, la, 0, 0, 0⟩) (hf : UResLe (eU Pt f) ⟨true, nf, lf, wf, 0, 0⟩) :
    UResLe (aU (appLiftE f arg)) ⟨true, na + nf + 2, la + lf + 17, wf, 0, 0⟩ := by
  dsimp only [appLiftE, uExprG, uBin]; rw [uExprG_wk1Expr, uExprG_liftE2EExpr_dr]
  simp only [harg.qf, hf.qf, Bool.and_true, ↓reduceIte]; ures_done

private theorem uCompG_haltedDrTrStepC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List AT}
    (gsE : AE Γ (gsAtomicTy ℓ Pt)) (shE : AE Γ (sessHTy ℓ Pt)) (argE : AE Γ (trArgAtomicTy ℓ Pt))
    (hgs : UResLe (aU gsE) u5R) (hsh : UResLe (aU shE) u5R) (harg : UResLe (aU argE) u5R) :
    CResLe (aC 0 (haltedDrTrStepC I₀ hsmp q qep gsE shE argE)) ⟨3410, 50333, 118600, 1, 14, 0, 19200⟩ := by
  dsimp only [haltedDrTrStepC, E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrArmC, appLiftC, Expr.v0, Expr.v1, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftE2ECoinComp]
  have _ := k14_drTrSendStageC (Pt := Pt) ℓ P C K decT encT q (2 + 1) qep
  have _ := k19_finishHaltedSendBodyC (Pt := Pt) ℓ P C K decT encT I₀ q
    (Δctx := liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (trArgAtomicTy ℓ Pt)) :: Γ)
  dsimp only [uExprG, uUn, uBin]; simp only [hgs.qf, hsh.qf, harg.qf, Bool.and_true, ↓reduceIte, URes.compN]; cres_done

private theorem uCompG_haltedDrChStepC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List AT}
    (gsE : AE Γ (gsAtomicTy ℓ Pt)) (shE : AE Γ (sessHTy ℓ Pt)) (argE : AE Γ (chArgAtomicTy ℓ Pt))
    (hgs : UResLe (aU gsE) u5R) (hsh : UResLe (aU shE) u5R) (harg : UResLe (aU argE) u5R) :
    CResLe (aC 0 (haltedDrChStepC I₀ hsmp q qep gsE shE argE)) ⟨3481, 50922, 118600, 1, 14, 0, 19200⟩ := by
  dsimp only [haltedDrChStepC, E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChArmC, appLiftC, Expr.v0, Expr.v1, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftE2ECoinComp]
  have _ := k15_drChSendStageC (Pt := Pt) ℓ P C K decT encT q (2 + 1) qep
  have _ := k19_finishHaltedSendBodyC (Pt := Pt) ℓ P C K decT encT I₀ q
    (Δctx := liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (chArgAtomicTy ℓ Pt)) :: Γ)
  dsimp only [uExprG, uUn, uBin]; simp only [hgs.qf, hsh.qf, harg.qf, Bool.and_true, ↓reduceIte, URes.compN]; cres_done

private theorem uCompG_haltedDrRecvTailC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List AT}
    (gsE : AE Γ (gsAtomicTy ℓ Pt)) (shE : AE Γ (sessHTy ℓ Pt)) (tailE : AE Γ (smRecvTailTy ℓ Pt))
    (hgs : UResLe (aU gsE) u5R) (hsh : UResLe (aU shE) u5R) (htail : UResLe (aU tailE) u5R) :
    CResLe (aC 0 (haltedDrRecvTailC I₀ hsmp q qep gsE shE tailE)) ⟨11343, 165973, 735000, 2, 38, 0, 58800⟩ := by
  dsimp only [haltedDrRecvTailC, E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrDlArmC,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC, E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedDlCore, E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummySmQE,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR1E, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR2E,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR3E, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, uCompG, cBranch]
  simp only [uCompG_renComp, uCompG_liftE2ECoinComp]
  let Γdl : List AT :=
    .prod .bool (_root_.ReductionDsl.B 32) :: .prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ
  have _ := k16_dlCoreUnlifted (Pt := Pt) ℓ P C K decT encT q
  have _ := k17_ijCoreUnlifted (Pt := Pt) ℓ P C K decT encT q qep
  have _ := k18_crCoreUnlifted (Pt := Pt) ℓ P C K decT encT q
  have h20 := k20_findRevHonestWireIdxAtomicE (Pt := Pt) ℓ P C K decT encT q (Γ := Γdl)
  have h21 := k21_kemOnDeliverPostAtomicE (Pt := Pt) ℓ P C K decT encT q (Γ := Γdl)
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h20 h21; dsimp only [uExprG, uUn, uBin, uTri, URes.compN]
  simp only [hgs.qf, hsh.qf, htail.qf, h20.qf, h21.qf, Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done

private theorem uCompG_haltedStepLocalSmGenC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (gQ : ℕ) (b : QueryBudget) (qStart qInst qep : ℕ) {Γ : List AT}
    (σHE : AE Γ (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : AE Γ .nat) (sqE : AE Γ (atomicSmQT ℓ Pt))
    (hσ : UResLe (aU σHE) u5R) (hi : UResLe (aU idxE) u5R) (hsq : UResLe (aU sqE) u5R) :
    CResLe (aC gQ (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
      I₀ hsmp b qStart qInst qep σHE idxE sqE)) ⟨19778, 304920, 1150000, 4, 68, 0, 99200⟩ := by
  suffices h0 : CResLe (aC 0 (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
      I₀ hsmp b qStart qInst qep σHE idxE sqE)) ⟨19778, 304920, 1150000, 4, 68, 0, 99200⟩ by
    rwa [uCompG_gQ_eq_of_gameQ_zero aIsC aOpL aOpW aOpQL aOpQW gQ _ (Nat.eq_zero_of_le_zero h0.gameQ)]
  let topT : AT := .prod (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let prepOutAT : AT := liftTy (Pt := Pt) (prepLocalSmOutTy S ℓ)
  let activeT : AT := .prod (gsAtomicTy ℓ Pt) (.prod (atomicSmQT ℓ Pt) (liftTy (Pt := Pt) (prepLocalSmCtxTy S ℓ)))
  let stepOutT : AT := .prod (atomicSmRT ℓ Pt) (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
  have hPrep := uExprG_appLift_dr_le (Pt := Pt) ℓ P C K decT encT
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total)
    (Γ := topT :: Γ) (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) (na := 10) (la := 80) u5_simp
    (k12_prepLocalSmE2EE (Pt := Pt) S ℓ P C K decT encT _ _ _)
  have hFin := uExprG_appLift_dr_le (Pt := Pt) ℓ P C K decT encT
    (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (min qStart (min b.q_total S.N_send_tot)))
    (Γ := stepOutT :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
      (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
        (.pair (.snd (.snd (.var (.succ (.succ .zero)))))
          (.pair (.fst (.snd (.var (.succ (.succ .zero))))) (.pair (.fst (.var .zero)) (.fst (.snd (.var .zero))))))))
    (na := 30) (la := 250) u5_simp (k13_finishLocalSmE2EE (Pt := Pt) S ℓ P C K decT encT _)
  have h22 := k22_initTrackZeroE (Pt := Pt) ℓ P C K decT encT (Γ := activeT :: prepOutAT :: topT :: Γ)
  have hGet := k25_atomicListGetOptE (Pt := Pt) ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := activeT :: prepOutAT :: topT :: Γ) (.snd (.fst (.var (.succ (.succ .zero)))))
    (.fst (.snd (.var (.succ (.succ .zero))))) u5_simp u5_simp
  have hSet := k26_atomicListSetE (Pt := Pt) ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := stepOutT :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.snd (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var .zero))) u5_simp u5_simp u5_simp
  have hTr := uCompG_haltedDrTrStepC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := trArgAtomicTy ℓ Pt :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ .zero)))) (.var (.succ .zero)) (.var .zero)
    (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  have hCh := uCompG_haltedDrChStepC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := chArgAtomicTy ℓ Pt :: .sum (chArgAtomicTy ℓ Pt) (smRecvTailTy ℓ Pt) :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))) (.var .zero)
    (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  have hRecv := uCompG_haltedDrRecvTailC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := smRecvTailTy ℓ Pt :: .sum (chArgAtomicTy ℓ Pt) (smRecvTailTy ℓ Pt) :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))) (.var .zero)
    (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  apply cresLe_trans_leB
  · dsimp only [haltedStepLocalSmGenC, haltedDrStepOps, E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    apply CResLe.compBind (CResLe.compRet (UResLe.ePair hσ (UResLe.ePair hi hsq)))
    apply CResLe.compBind (CResLe.compRet hPrep)
    apply CResLe.compCaseSum (UResLe.reflFA) (CResLe.reflFA)
    apply CResLe.compBind (CResLe.compRet (UResLe.eCaseOpt hGet h22 (UResLe.reflFA)))
    apply CResLe.compBind (CResLe.compCaseSum (UResLe.reflFA) hTr
      (CResLe.compCaseSum (UResLe.reflFA) hCh hRecv))
    exact CResLe.compRet (UResLe.ePair (UResLe.reflFA) (UResLe.ePair hFin hSet))
  · as_aux_lemma => kernel_rfl

private theorem uExprG_kiQueryOkClamped_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)) (kqE : AE Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) u5R) (hkq : UResLe (aU kqE) u5R) :
    UResLe (aU (kiQueryOkClampedE b qStart σE kqE)) ⟨false, 896, 10540, 15490, 4, 4000⟩ := by
  dsimp only [kiQueryOkClampedE, E2E.Dsl.HaltedStartSessionSim.kiQueryOkE,
    E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG, uBin]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h01 := k01_kiQueryOkE (Pt := Pt) S ℓ P C K decT encT b.q_total (min qStart (min b.q_total S.N_send_tot))
  dsimp only [URes.compN]; simp only [hσ.qf, hkq.qf, h01.qf, Bool.and, Bool.false_eq_true, ↓reduceIte]; ures_done

private theorem uExprG_mirrorClamped_le (b : QueryBudget) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : AE Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) (krE : AE Γ (keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (hσ : UResLe (aU σE) u5R) (hkq : UResLe (aU kqE) u5R) (hkr : UResLe (aU krE) u5R) :
    UResLe (aU (mirrorClampedE b σE kqE krE)) ⟨true, 998, 12180, 0, 0, 0⟩ := by
  dsimp only [mirrorClampedE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG, uBin]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h02 := k02_mirrorClampedBodyE (Pt := Pt) S ℓ P C K decT encT b
  simp only [hσ.qf, hkq.qf, hkr.qf, h02.qf, Bool.and_true, ↓reduceIte]; ures_done

private theorem uExprG_prepStartSpkClamped_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)) (sidE : AE Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) u5R) (hsid : UResLe (aU sidE) u5R) :
    UResLe (aU (prepStartSpkClampedE b qStart σE sidE)) ⟨true, 1435, 30380, 64042, 0, 0⟩ := by
  dsimp only [prepStartSpkClampedE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG, uBin]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h03 := k03_prepStartSpkE (Pt := Pt) S ℓ P C K decT encT
    (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
    (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
  simp only [hσ.qf, hsid.qf, h03.qf, Bool.and_true, ↓reduceIte]; ures_done

private theorem uCompG_finishStartSpkHaltedClampedC_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (bmE : AE Γ (.opt .bool)) (σHE : AE Γ (.prod (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : AE Γ (sidT (ℓ := ℓ) (Pt := Pt) S)) (kr1E kr2E : AE Γ (keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (acE : AE Γ (BV256 (ℓ := ℓ) (Pt := Pt)))
    (hbm : UResLe (aU bmE) ⟨true, 20, 200, 0, 0, 0⟩) (hσH : UResLe (aU σHE) u5R)
    (hsid : UResLe (aU sidE) u5R) (hkr1 : UResLe (aU kr1E) u5R) (hkr2 : UResLe (aU kr2E) u5R) (hac : UResLe (aU acE) u5R) :
    CResLe (aC 16000 (finishStartSpkHaltedClampedC b qStart bmE σHE sidE kr1E kr2E acE)) ⟨1965, 30330, 60100, 0, 8, 0, 8000⟩ := by
  let Γ23 : List AT :=
    .nat :: liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ::
    .prod (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ
  dsimp only [finishStartSpkHaltedClampedC, E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedE,
    E2E.Dsl.HaltedStartSessionSim.snocAtomicE, E2E.Dsl.HaltedStartSessionSim.liftLet1E,
    E2E.Dsl.HaltedStartSessionSim.wk1E, Expr.wkTop1, uCompG, uExprG, uUn, uBin, uTri]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h04 := k04_finishSpkWithPqrClampedBodyE (Pt := Pt) S ℓ P C K decT encT b qStart
  have h23 := k23_initKemFailSessionTrack_start (Pt := Pt) ℓ P C K decT encT (Γ := Γ23)
  dsimp only [URes.compN]
  simp only [hbm.qf, hσH.qf, hsid.qf, hkr1.qf, hkr2.qf, hac.qf, h04.qf, h23.qf,
    Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done

private theorem uCompG_kiStepHaltedClampedC_le (qStart : ℕ) (b : QueryBudget) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) (kqE : AE Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) u5R) (hkq : UResLe (aU kqE) u5R) :
    CResLe (aC 1100 (kiStepHaltedClampedC qStart b σE kqE)) ⟨19920, 316190, 951658, 25, 136, 0, 136000⟩ := by
  dsimp only [kiStepHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have _ := k10_kiStepBodyClampedC (Pt := Pt) S ℓ P C K decT encT qStart b
  dsimp only [uExprG, uUn, uBin, URes.compN]; simp only [hσ.qf, hkq.qf, Bool.and, ↓reduceIte]; cres_done

private theorem uCompG_promoteSlotKHaltedC_le (qStart : ℕ) {Γ : List AT}
    (kE : AE Γ .nat) (idxOptE : AE Γ (.opt .nat)) (σE : AE Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt))
    (hk : UResLe (aU kE) u5R) (hidx : UResLe (aU idxOptE) u5R) (hσ : UResLe (aU σE) u5R) :
    CResLe (aC 1100 (promoteSlotKHaltedC qStart kE idxOptE σE)) ⟨354, 3602, 2332, 0, 0, 0, 0⟩ := by
  dsimp only [promoteSlotKHaltedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h07 := k07_promoteSlotKC (Pt := Pt) S ℓ P C K decT encT qStart; dsimp only [Expr.v0] at h07
  dsimp only [uExprG, uBin, URes.compN]; simp only [hk.qf, hidx.qf, hσ.qf, Bool.and, ↓reduceIte]; cres_done

private theorem uCompG_extSmStepHaltedC_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (kE : AE Γ .nat) (σE : AE Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) (sqE : AE Γ (smQT (ℓ := ℓ) (Pt := Pt)))
    (hk : UResLe (aU kE) u5R) (hσ : UResLe (aU σE) u5R) (hsq : UResLe (aU sqE) u5R) :
    CResLe (aC 1100 (extSmStepHaltedC b qStart kE σE sqE)) ⟨1234, 35002, 151140, 0, 0, 5, 5500⟩ := by
  dsimp only [extSmStepHaltedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h08 := k08_extSmStepC (Pt := Pt) S ℓ P C K decT encT qStart b.q_total b.q_total; dsimp only [Expr.v0] at h08
  dsimp only [uExprG, uBin, URes.compN]; simp only [hk.qf, hσ.qf, hsq.qf, Bool.and, ↓reduceIte]; cres_done

private theorem uCompG_localStartHaltedClampedC_le (b : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List AT}
    (σHE : AE Γ (.prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : AE Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σHE) u5R) (hsid : UResLe (aU sidE) u5R) :
    CResLe (aC 1100 (localStartHaltedClampedC b qStart bm σHE sidE)) ⟨7080, 142533, 311000, 1, 8, 0, 8000⟩ := by
  let Γ24 : List AT :=
    .nat :: liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ::
    .prod (.prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ
  dsimp only [localStartHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp,
    E2E.Dsl.HaltedPrefixSubprogsAux.snocAtomicE, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have _ := k11_localStartBodyClampedC (Pt := Pt) S ℓ P C K decT encT b qStart bm
  have h24 := k24_initKemFailSessionTrack_prefix (Pt := Pt) ℓ P C K decT encT (Γ := Γ24)
  dsimp only [uExprG, uUn, uBin, uTri, URes.compN]
  simp only [hσ.qf, hsid.qf, h24.qf, Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done
end SubprogramBounds

/-! ## §4. Public `uCompG` Closers (`kindRed` & `prefixRed`) -/

/-- Public 7-field unlifted `uCompG` upper bounds for `redsHalted.kindRed`. -/
theorem redsHalted_kindRed_cresLe {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let rk := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
    let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
    let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
    let tot := u1.add (u2.add u3)
    tot.nodes ≤ 26000 ∧ tot.len ≤ 393000 ∧ tot.opW ≤ 1425000 ∧
    tot.samps ≤ 6 ∧ tot.mprimQ ≤ 80 ∧ tot.gameQ ≤ 3 ∧ tot.qLen ≤ 159200 := by
  intro rk u1 u2 u3 tot
  suffices h : CResLe tot ⟨26000, 393000, 1425000, 6, 80, 3, 159200⟩ from
    ⟨h.nodes, h.len, h.opW, h.samps, h.mprimQ, h.gameQ, h.qLen⟩
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  have hu1 : CResLe u1 ⟨54, 727, 0, 1, 0, 0, 0⟩ := by
    change CResLe (aC 16000 (.bind initKindC (.ret (.pair .unit (.pair .v0 .nil))))) _
    exact cresLe_of_fastA (by as_aux_lemma => kernel_rfl)
  have hu3 : CResLe u3 ⟨85, 760, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 16000 (.ret (finishKindClampedE b_on qStart (.fst .v0) .v1))) _
    dsimp only [finishKindClampedE, E2E.Dsl.HaltedStartSessionSim.finishKindE,
      E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, Expr.v0, Expr.v1, uCompG, uExprG, uUn, uBin]
    simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
    have h05 := k05_finishKindE (Pt := Pt) S ℓ P C K decT encT (min qStart (min b_on.q_total S.N_send_tot))
    simp only [h05.qf, Bool.and_true, ↓reduceIte, URes.compN]; cres_done
  have hu2 : CResLe u2 ⟨25330, 390800, 1425000, 5, 80, 3, 159200⟩ := by
    have hEq : rk.handle = kindHandleHalted _ b_on qStart qInst qep := rfl
    rw [show u2 = aC 16000 (kindHandleHalted _ b_on qStart qInst qep) from
      congrArg (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000) hEq]
    let drvHT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))
    let qT : Ty (atomicSig ℓ Pt) := (e2eTargetGameCodec S ℓ Pt).Q
    let Γ_ki := [keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
    let Γ_ctl := [sidT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
    let Γ_s1 := .prod drvHT (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ctl
    let Γ_s5 := BV256 (ℓ := ℓ) (Pt := Pt) :: keyIndRT (ℓ := ℓ) (Pt := Pt) ::
      keyIndRT (ℓ := ℓ) (Pt := Pt) :: .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ_s1
    let Γ_sm : List (Ty (atomicSig ℓ Pt)) := [.prod .nat (atomicSmQT ℓ Pt), drvHT, qT]
    have hKiOk := uExprG_kiQueryOkClamped_le (Pt := Pt) S ℓ P C K decT encT b_on qStart
      (Γ := Γ_ki) (.fst (.var (.succ (.succ .zero)))) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _)
    have hMir := uExprG_mirrorClamped_le (Pt := Pt) S ℓ P C K decT encT b_on
      (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ_ki) (.fst (.var (.succ (.succ (.succ .zero)))))
      (.var (.succ .zero)) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hPrep := uExprG_prepStartSpkClamped_le (Pt := Pt) S ℓ P C K decT encT b_on qStart
      (Γ := Γ_s1) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
    have hKr := k27_krIsDrKeyRespAtomicE (Pt := Pt) ℓ P C K decT encT
      (Γ := .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ_s1)
    have hFin := uCompG_finishStartSpkHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart (Γ := Γ_s5)
      (.some (drvBitE (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)
      ⟨rfl, by simp [drvBitE, uExprG, uUn], by simp [drvBitE, uExprG, uUn], le_rfl, le_rfl, le_rfl⟩
      (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eKeyIndTargetIface S ℓ Pt) rfl 16000 b_on qStart qInst qep
      (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero))
      (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    apply cresLe_trans_leB
    · dsimp only [b_on] at hKiOk hMir hPrep hKr hFin hSM ⊢
      dsimp only [kindHandleHalted, E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
        E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
      apply CResLe.compCaseSum (UResLe.reflFA)
      · apply CResLe.compCaseSum (UResLe.reflFA)
        · apply CResLe.compIte hKiOk (hd := CResLe.reflFA)
          apply CResLe.compBind (CResLe.reflFA)
          exact CResLe.compRet (UResLe.ePair (UResLe.reflFA) (UResLe.ePair hMir (UResLe.reflFA)))
        · apply CResLe.compBind (hk := CResLe.reflFA)
          apply CResLe.compBind (CResLe.reflFA)
          apply CResLe.compCaseOpt hPrep (CResLe.reflFA)
          apply CResLe.compBind (CResLe.reflFA)
          apply CResLe.compIte hKr (hd := CResLe.reflFA)
          apply CResLe.compBind (CResLe.reflFA)
          apply CResLe.compBind (CResLe.reflFA)
          exact hFin
      · exact CResLe.compBind hSM (CResLe.reflFA)
    · as_aux_lemma => kernel_rfl
  exact CResLe.trans (CResLe.add hu1 (CResLe.add hu2 hu3))
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Public 7-field unlifted `uCompG` upper bounds for `redsHalted.prefixRed k`. -/
theorem redsHalted_prefixRed_cresLe {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let rp := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init
    let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre
    let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone
    let u4 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume
    let u5 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost
    let u6 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish
    let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
    tot.nodes ≤ 98000 ∧ tot.len ≤ 1581000 ∧ tot.opW ≤ 5300000 ∧
    tot.samps ≤ 61 ∧ tot.mprimQ ≤ 436 ∧ tot.gameQ ≤ 5 ∧ tot.qLen ≤ 503900 := by
  intro rp u1 u2 u3 u4 u5 u6 tot
  suffices h : CResLe tot ⟨98000, 1581000, 5300000, 61, 436, 5, 503900⟩ from
    ⟨h.nodes, h.len, h.opW, h.samps, h.mprimQ, h.gameQ, h.qLen⟩
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let drvHT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))
  let qT : Ty (atomicSig ℓ Pt) := (e2eTargetGameCodec S ℓ Pt).Q
  let Γ_ki := [keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
  let Γ_st := [sidT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
  let Γ_sm : List (Ty (atomicSig ℓ Pt)) := [.prod .nat (atomicSmQT ℓ Pt), drvHT, qT]
  have hKi := uCompG_kiStepHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT qStart b_on
    (Γ := .prod drvHT (keyIndQT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ki) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
  have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eSessionTargetIface ℓ Pt) rfl 1100 b_on qStart qInst qep
    (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero))
    (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
  have hu1 : CResLe u1 ⟨48, 650, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret (.pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)))) _
    exact cresLe_of_fastA (by as_aux_lemma => kernel_rfl)
  have hu3 : CResLe u3 ⟨15, 294, 3500, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret defaultPrefixCtxHaltedE)) _
    exact cresLe_of_fastA (by as_aux_lemma => kernel_rfl)
  have hu4 : CResLe u4 ⟨75, 700, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret (.pair (.inl (.inr .v1)) (.pair (drvSetBitHaltedE (.fst .v0) .v2) (.snd .v0))))) _
    dsimp only [drvSetBitHaltedE, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr, Expr.v0, Expr.v1, Expr.v2, uCompG, uExprG, uUn, uBin]
    simp only [uExprG_wk1Expr, uExprG_liftE2EExpr_aux]
    have h06 := k06_drvSetBitE (Pt := Pt) S ℓ P C K decT encT
    dsimp only [URes.compN]; simp only [h06.qf, Bool.and, ↓reduceIte]; cres_done
  have hu6 : CResLe u6 ⟨1200, 11800, 45024, 1, 12, 0, 12000⟩ := by
    change CResLe (aC 1100 (finishPrefixHaltedClampedC b_on qStart (.fst .v0) .v1 .v2)) _
    dsimp only [finishPrefixHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, Expr.v1, Expr.v2, uCompG]
    simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
    have h09 := k09_finishPrefixClampedC (Pt := Pt) S ℓ P C K decT encT qStart b_on.q_total
    dsimp only [Expr.v0] at h09; dsimp only [uExprG, uUn, uBin, URes.compN]; simp only [Bool.and, ↓reduceIte]; cres_done
  have hu2 : CResLe u2 ⟨47330, 768140, 2550000, 30, 212, 0, 243200⟩ := by
    have hEq : rp.handlePre = prefixHandlePreHalted _ b_on qStart qInst qep
        (min k (min qStart (min b_on.q_total S.N_send_tot))) := rfl
    rw [show u2 = aC 1100 (prefixHandlePreHalted _ b_on qStart qInst qep
      (min k (min qStart (min b_on.q_total S.N_send_tot)))) from
      congrArg (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100) hEq]
    have hSt := uCompG_localStartHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart true
      (Γ := Γ_st) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hProm := uCompG_promoteSlotKHaltedC_le (Pt := Pt) S ℓ P C K decT encT (min qStart (min b_on.q_total S.N_send_tot))
      (Γ := .prod .nat (.prod (.opt .nat) (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) :: .prod (.opt .nat) drvHT :: Γ_st)
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))) (uExprG_fst_var_le5 _) u5_simp u5_simp
    apply cresLe_trans_leB
    · dsimp only [b_on] at hKi hSt hProm hSM ⊢
      dsimp only [prefixHandlePreHalted, E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC, prefixSubprogramsHalted,
        Expr.v0, Expr.v1, Expr.v2]
      apply CResLe.compCaseSum (UResLe.reflFA)
      · apply CResLe.compCaseSum (UResLe.reflFA)
        · exact CResLe.compBind (CResLe.compBind (CResLe.reflFA) (CResLe.compBind hKi (CResLe.reflFA))) (CResLe.reflFA)
        · exact CResLe.compBind hSt
            (CResLe.compBind
              (CResLe.compBind (CResLe.reflFA) (CResLe.compIte (UResLe.reflFA) hProm (CResLe.reflFA)))
              (CResLe.reflFA))
      · exact CResLe.compBind hSM (CResLe.reflFA)
    · as_aux_lemma => kernel_rfl
  have hu5 : CResLe u5 ⟨48230, 799370, 2700000, 30, 212, 5, 248700⟩ := by
    have hEq : rp.handlePost = prefixHandlePostHalted _ b_on qStart qInst qep
        (min k (min qStart (min b_on.q_total S.N_send_tot))) := rfl
    rw [show u5 = aC 1100 (prefixHandlePostHalted _ b_on qStart qInst qep
      (min k (min qStart (min b_on.q_total S.N_send_tot)))) from
      congrArg (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100) hEq]
    have hSt := uCompG_localStartHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart false
      (Γ := Γ_st) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hExt := uCompG_extSmStepHaltedC_le (Pt := Pt) S ℓ P C K decT encT b_on (min qStart (min b_on.q_total S.N_send_tot))
      (Γ := Γ_sm) (.nat (min k (min qStart (min b_on.q_total S.N_send_tot)))) (.fst (.var (.succ .zero))) (.snd (.var .zero))
      u5_simp (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    apply cresLe_trans_leB
    · dsimp only [b_on] at hKi hSt hExt hSM ⊢
      dsimp only [prefixHandlePostHalted, E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC, prefixSubprogramsHalted,
        Expr.v0, Expr.v1, Expr.v2]
      apply CResLe.compCaseSum (UResLe.reflFA)
      · apply CResLe.compCaseSum (UResLe.reflFA)
        · exact CResLe.compBind (CResLe.reflFA) (CResLe.compBind hKi (CResLe.reflFA))
        · exact CResLe.compBind hSt (CResLe.reflFA)
      · exact CResLe.compIte (UResLe.reflFA) (CResLe.compBind hExt (CResLe.reflFA)) (CResLe.compBind hSM (CResLe.reflFA))
    · as_aux_lemma => kernel_rfl
  exact CResLe.trans (CResLe.add hu1 (CResLe.add hu2 (CResLe.add hu3 (CResLe.add hu4 (CResLe.add hu5 hu6)))))
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
