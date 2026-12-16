/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import redPRNGAuthBucketHybridProg / redFSAuthMultiBucketProg appear in exported signatures
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs  -- proof-setup: allow-public-import redPRNGAuthDFPaperBucketSplitProgGen appears in exported signature
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import shifted DF shallow programs appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import challSimDF'PaperProg appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.RedCKA  -- proof-setup: allow-public-import redCKA* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import redFSPrivUni* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import redPRNGPriv* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.Theorem1  -- proof-setup: allow-public-import challSimProg / privRedBProg appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds  -- proof-setup: allow-public-import dummyPrngDFShallowProg appears in exported signature
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported signature
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compLitW appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import compOpW / RedOps appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import defaultIdOf / elimDynRed / pureOpLiftFig8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMultiDFAtomicExt appears in exported signature
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core  -- proof-setup: allow-public-import qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes / cka* / sm* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro  -- proof-setup: allow-public-import compQWeight / compSQWeight / compVarCount appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros  -- proof-setup: allow-public-import MultiFsSrcBounds / routerQ*Cap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import cWeight appears in exported signatures
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Unified Shallow Reduction AST Bounds & Multi-FS Core (`DynSpkRegimeEngine`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Consolidates single-session `Fig8`/`OuterDF` `cWeight` bounds, `XS` challenge-simulator bounds,
`MultiFsSrcBoundsSharp`, sharp DF router transfer, and `redFSAuthMultiBucketProg_srcBounds`
with **zero heartbeat overrides**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty bits fsaeadHeaderIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompQF astExprQF macroLenSpec
  tightLenSpec)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf elimDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (compileFsMultiDFAtomicExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (cWeightForm_eq_ast ckaOpL
  ckaOpW ckaQOp ckaSampL ckaTOpL ckaTOpL_le_ckaOpL6 ckaVarC compLitW_eq_ast compLoopCtrlNodes
  compLoopCtrlNodes_eq_ast compLoopCtrlNodes_renameM compOpW_eq_ast compQWeight_eq_ast
  compSQWeight_eq_ast compSmallCtrlNodes compSmallCtrlNodes_eq_ast compSmallCtrlNodes_renameM
  compVarOpQ_eq_ast exprQFree qfCompLen qfCompLen_eq_ast qfCompLen_renameM qfExprLen
  qfExprLen_eq_ast smDFQueryL smMOpL smOpW smQOp smQueryL smSampL smTOpL)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_renameM liftCompLen
  sessOpLenTight sessOpWTight tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight compQWeight_renameM
  compSQWeight compVarCount compVarCount_renameM exprVarCount)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (MultiFsSrcBounds
  elimDynRed_compileFsMultiDFAtomicExt_sharp_core routerQLenCap routerQLenCapSharpVal routerQOpWCap)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine

/-! ## §1. Shallow `cWeight` Bounds for Single-Session `Fig8` / `OuterDF` Reductions -/

section ShallowCW

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local macro "mk_shallow_cw" nm:ident params:bracketedBinder* " => "
    cap:num "," fn:ident " | " args:ident* : command =>
  `(command|
    set_option maxRecDepth 4096 in
    theorem $nm $params:bracketedBinder* :
        let P := $fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
          (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
          (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
          (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
          (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
        cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ $cap := by
      intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast)

local macro "mk_shallow_cw_split" nm:ident params:bracketedBinder* " => "
    capIf:num "," capH:num "," fn:ident " | " args:ident* : command => do
  let nIf := Lean.mkIdent (nm.getId.appendAfter "_if")
  let nH := Lean.mkIdent (nm.getId.appendAfter "_h")
  let capSum := Lean.Syntax.mkNumLit (toString (capIf.getNat + capH.getNat))
  let c1 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nIf $params:bracketedBinder* :
        let P := $fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
          (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
          (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
          (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
          (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
        cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ $capIf := by
      intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast)
  let c2 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nH $params:bracketedBinder* :
        let P := $fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
          (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
          (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
          (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
          (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
        cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle ≤ $capH := by
      intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast)
  let c3 ← `(command|
    theorem $nm $params:bracketedBinder* :
        let P := $fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
          (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
          (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
          (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
          (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
        cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ $capSum := by
      have h1 := $nIf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
      have h2 := $nH (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
      omega)
  return ⟨Lean.mkNullNode #[c1.raw, c2.raw, c3.raw]⟩

mk_shallow_cw redCKAAuthBucketProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) =>
  320000000, CryptoGames.SM.Construction.redCKAAuthBucketProg | L B Δcka qep maxSkip tL

mk_shallow_cw_split redPRNGAuthBucketHybridProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ)
    (t : ℕ) =>
  40000000, 590000000,
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg |
  L B Δcka qep maxSkip tL t

mk_shallow_cw redCKAPrivProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  370000000, CryptoGames.SM.Construction.redCKAPrivProg | L B Δcka qep maxSkip tL t

mk_shallow_cw redCKAPrivUProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) =>
  370000000, CryptoGames.SM.Construction.redCKAPrivUProg | L B Δcka qep maxSkip tL i

mk_shallow_cw redPRNGPrivProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  350000000, CryptoGames.SM.Construction.redPRNGPrivProg | L B Δcka qep maxSkip tL t

mk_shallow_cw redFSPrivUniProg_cw_le (L B Δcka qep maxSkip t : ℕ) =>
  610000000, CryptoGames.SM.Construction.redFSPrivUniProg | L B Δcka qep maxSkip t

mk_shallow_cw redFSPrivUniCoinProg_cw_le (L B Δcka qep maxSkip t : ℕ) =>
  610000000, CryptoGames.SM.Construction.redFSPrivUniCoinProg | L B Δcka qep maxSkip t

mk_shallow_cw redCKAAuthDFPaperProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  445000000, CryptoGames.SM.Construction.redCKAAuthDFPaperProg | L B Δcka qep maxSkip tL t

mk_shallow_cw redCKAAuthDFShiftedPaperGenProg_cw_le (L B Δcka qep maxSkip l tStarH tStar : ℕ) =>
  515000000, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg |
  L B Δcka qep maxSkip l tStarH tStar

mk_shallow_cw redPRNGAuthDFPaperProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  415000000, CryptoGames.SM.Construction.redPRNGAuthDFPaperProg | L B Δcka qep maxSkip tL t

mk_shallow_cw redPRNGAuthDFShiftedPaperGenProg_cw_le
    (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool) =>
  455000000, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg |
  L B Δcka qep maxSkip l tStar authH

mk_shallow_cw redCKAAuthDFPaperBucketProgGen_cw_le
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) =>
  360000000, CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProgGen |
  L B Δcka Δbucket qep maxSkip tL par

mk_shallow_cw redPRNGAuthDFPaperBucketSplitProgGen_cw_le
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) =>
  470000000, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen |
  L B Δcka Δbucket qep maxSkip tL par gMain t0

end ShallowCW

theorem dummyPrngDFShallowProg_cw_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let P := Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.dummyPrngDFShallowProg
      (Pt := Pt) Dh encPt C ℓ encT idOf lam
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 600000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

/-! ## §2. Tight `XS` Bounds for Challenge Simulators -/

private theorem smTOpL_le_smMOpL6 (o : CryptoGames.SM.SMOp) : smTOpL o ≤ smMOpL o + 6 := by
  cases o <;> dsimp only [smTOpL, smMOpL] <;> omega

section SmSimBounds

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local macro "mk_sm_sim_tight" nm:ident qL:term "," lCap:num "," wCap:num "," litCap:num
    extraP:bracketedBinder* " ; " extraH:bracketedBinder* " => "
    fn:ident " | " extraA:ident* " ; " extraHA:ident* : command => do
  let nQf := Lean.mkIdent (nm.getId.appendAfter "_qf")
  let nOp := Lean.mkIdent (nm.getId.appendAfter "_opW")
  let nLt := Lean.mkIdent (nm.getId.appendAfter "_litW")
  let c1 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQf (q qep : ℕ) $extraP:bracketedBinder* :
        let R := $fn (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
          (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
          (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
          (sampRCoins := sampRCoins) q 3 qep $extraA*
        qfCompLen smQOp smTOpL smMOpL smSampL $qL R.init +
          qfCompLen smQOp smTOpL smMOpL smSampL $qL R.handle +
          qfCompLen smQOp smTOpL smMOpL smSampL $qL R.finish ≤ $lCap := by
      intro R; dsimp only [R]; simp only [qfCompLen_eq_ast]; auto_ast [smTOpL_le_smMOpL6])
  let c2 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nOp (q qep : ℕ) $extraP:bracketedBinder* :
        let R := $fn (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
          (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
          (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
          (sampRCoins := sampRCoins) q 3 qep $extraA*
        compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ $wCap := by
      intro R; dsimp only [R]; simp only [compOpW_eq_ast]; auto_ast)
  let c3 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nLt (q qep : ℕ) $extraP:bracketedBinder*
        (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) $extraH:bracketedBinder* :
        let R := $fn (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
          (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
          (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
          (sampRCoins := sampRCoins) q 3 qep $extraA*
        compLitW R.init + compLitW R.handle + compLitW R.finish ≤ $litCap := by
      intro R
      have _ : bits (q + 1) ≤ 201 := (bits_succ_le q).trans (by omega)
      have _ : bits (qep + 1) ≤ 201 := (bits_succ_le qep).trans (by omega)
      dsimp only [R]; simp only [compLitW_eq_ast]; auto_ast)
  let c4 ← `(command|
    theorem $nm (q qep : ℕ) $extraP:bracketedBinder*
        (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) $extraH:bracketedBinder* :
        let R := $fn (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
          (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
          (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
          (sampRCoins := sampRCoins) q 3 qep $extraA*
        qfCompLen smQOp smTOpL smMOpL smSampL $qL R.init +
          qfCompLen smQOp smTOpL smMOpL smSampL $qL R.handle +
          qfCompLen smQOp smTOpL smMOpL smSampL $qL R.finish ≤ $lCap ∧
        compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ $wCap ∧
        compLitW R.init + compLitW R.handle + compLitW R.finish ≤ $litCap :=
      ⟨$nQf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
          (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
          (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) q qep $extraA*,
        $nOp (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
          (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
          (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) q qep $extraA*,
        $nLt (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
          (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
          (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
          q qep $extraA* hbq hbqep $extraHA*⟩)
  return ⟨Lean.mkNullNode #[c1.raw, c2.raw, c3.raw, c4.raw]⟩

mk_sm_sim_tight challSimProg_tight smQueryL, 97000, 200000, 31000 ; =>
  CryptoGames.SM.challSimProg | ;

mk_sm_sim_tight privRedBProg_tight smQueryL, 97000, 200000, 31000 (i : ℕ) ; (hbi : bits i ≤ 200) =>
  CryptoGames.SM.privRedBProg | i ; hbi

mk_sm_sim_tight challSimDF'PaperProg_tight smDFQueryL, 97000, 200000, 36000 ; =>
  CryptoGames.SM.challSimDF'PaperProg | ;

end SmSimBounds

/-! ## §3. Sharp Multi-FS Source Bounds, DF Router Transfer, and `redFSAuthMultiBucketProg` -/

section MultiFsEngine

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Sharp source-level AST metrics for multi-FS shallow reductions (`OuterDF` Stage 2). -/
structure MultiFsSrcBoundsSharp {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC SQ LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
        R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
        R₀.finish ≤ L
  opW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
      compQWeight routerQLenCapSharpVal R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
        compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
        compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl : 2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
    compSmallCtrlNodes R₀.finish ≤ SC
  sqCount : 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
    compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
    compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ
  loopCtrl : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle +
    compLoopCtrlNodes R₀.finish ≤ LC

/-- Reusable type alias for multi-FS `Fig8G` shallow reductions. -/
abbrev MultiFsFig8Red (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
    (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoVerification.E2E.RAM.Fig8G Pt ℓ)
    (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

/-- Reusable type alias for multi-FS `Fig8DFG` shallow reductions. -/
abbrev MultiFsDFRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
    (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoVerification.E2E.RAM.Fig8DFG Pt ℓ)
    (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

/-- Unconditional sharp `qFree`-aware transfer for `compileFsMultiDFAtomicExt`. -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_le [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 : ℕ) {L W QL QW V SC SQ LC : ℕ}
    (R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam B0)
    (hB : MultiFsSrcBoundsSharp B0 L W QL QW V SC SQ LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R :=
  elimDynRed_compileFsMultiDFAtomicExt_sharp_core (K := K) (decT := decT) hℓ stage la j qep qR B0
    R₀ hB.qfLen hB.opW hB.qLen hB.qOpW hB.varC hB.smallCtrl hB.sqCount hB.loopCtrl

private theorem compSQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, ReductionDsl.Var Γ t → ReductionDsl.Var Δ t)
      {t : Ty S} (c : Comp O I Γ t), compSQWeight sW qW (c.renameM r) = compSQWeight sW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, r, _, .bind c k => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW r c, compSQWeight_renameM sW qW _ k]
  | _, _, r, _, .ite _ c d | _, _, r, _, .caseOpt _ c d | _, _, r, _, .caseSum _ c d => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW _ c, compSQWeight_renameM sW qW _ d]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b =>
      compSQWeight_renameM sW qW _ b

/-- Sharp additive `MultiFsSrcBoundsSharp` transfer for `ckaCoinBranchDFRed`. -/
theorem ckaCoinBranchDFRed_multiFsSharp [Zero Pt] (B0 : ℕ)
    {L1 W1 QL1 QW1 V1 SC1 SQ1 LC1 L2 W2 QL2 QW2 V2 SC2 SQ2 LC2 : ℕ}
    (R1 R2 : MultiFsDFRed ℓ Pt C Dh encPt encT lam B0)
    (h1 : MultiFsSrcBoundsSharp B0 L1 W1 QL1 QW1 V1 SC1 SQ1 LC1 R1)
    (h2 : MultiFsSrcBoundsSharp B0 L2 W2 QL2 QW2 V2 SC2 SQ2 LC2 R2) :
    MultiFsSrcBoundsSharp B0 (L1 + L2 + 900) (W1 + W2) (QL1 + QL2) (QW1 + QW2) (V1 + V2 + 20)
      (SC1 + SC2 + 20) (SQ1 + SQ2 + 2) (LC1 + LC2)
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT defaultIdOf lam B0 R1 R2) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed,
    Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL1 := h1.qfLen; have hL2 := h2.qfLen
    simp only [qfCompLen, qfCompLen_renameM, qfExprLen, exprQFree, tightExprLen,
      Bool.and_true, ↓reduceIte, Nat.reduceAdd]; omega
  · have hW1 := h1.opW; have hW2 := h2.opW
    simp only [compOpW, compOpW_renameM, exprOpW]; omega
  · have hQ1 := h1.qLen; have hQ2 := h2.qLen
    simp only [compQWeight, compQWeight_renameM]; omega
  · have hQW1 := h1.qOpW; have hQW2 := h2.qOpW
    simp only [compQWeight, compQWeight_renameM]; omega
  · have hV1 := h1.varC; have hV2 := h2.varC
    simp only [compVarCount, compVarCount_renameM, compOpW, compOpW_renameM,
      compQWeight, compQWeight_renameM, exprVarCount, exprOpW, Nat.reduceAdd]; omega
  · have hSC1 := h1.smallCtrl; have hSC2 := h2.smallCtrl
    simp only [compSmallCtrlNodes, compSmallCtrlNodes_renameM]; omega
  · have hSQ1 := h1.sqCount; have hSQ2 := h2.sqCount
    simp only [compSQWeight, compSQWeight_renameM]; omega
  · have hLC1 := h1.loopCtrl; have hLC2 := h2.loopCtrl
    simp only [compLoopCtrlNodes, compLoopCtrlNodes_renameM]; omega

local macro "mk_fig8_multi_sub" nm:ident ":" pred:term : command =>
  `(command|
    set_option maxRecDepth 4096 in
    private theorem $nm [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
        (tL : Option ℕ) (par : Bool) :
        let _ : Inhabited Pt := ⟨0⟩
        ($pred : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 → Prop)
          (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
            L B Δcka qep maxSkip gMain la tL par) := by
      let _ : Inhabited Pt := ⟨0⟩
      dsimp only
      simp only [compVarOpQ_eq_ast, qfCompLen_eq_ast, compOpW_eq_ast, compQWeight_eq_ast,
        compSmallCtrlNodes_eq_ast, compLoopCtrlNodes_eq_ast]
      auto_ast [ckaTOpL_le_ckaOpL6])

mk_fig8_multi_sub fig8Multi_qf_if : fun R₀ =>
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
        R₀.finish ≤ 61000

set_option maxRecDepth 4096 in
private theorem fig8Multi_deliver_qf [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃t1 t2 u Γ'⦄ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L maxSkip
        (CryptoGames.SM.Construction.bucketAuthCfgEC Δcka tL)
        (Γ' := _ :: t1 :: t2 :: .prod _ u :: Γ') (.fst .v3) .v0) ≤ 108020 := by
  intro _ O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

set_option maxRecDepth 4096 in
private theorem fig8Multi_inject_qf [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃t1 u Γ'⦄ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.injectEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L (2 + Δcka) qep
        (CryptoGames.SM.Construction.bucketAuthCfgEC Δcka tL)
        (Γ' := _ :: t1 :: .prod _ u :: Γ') (.fst .v2) .v0) ≤ 108020 := by
  intro _ O I spT spM; auto_ast [ckaTOpL_le_ckaOpL6]

set_option maxRecDepth 4096 in
private theorem fig8Multi_qf_h [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    let R₀ : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 :=
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle ≤
      389000 := by
  intro _ R₀
  have hDel := fig8Multi_deliver_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hInj := fig8Multi_inject_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  dsimp only at hDel hInj
  rw [qfCompLen_eq_ast]; auto_ast [ckaTOpL_le_ckaOpL6]

mk_fig8_multi_sub fig8Multi_opW : fun R₀ =>
    compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ 200000

mk_fig8_multi_sub fig8Multi_qLen : fun R₀ =>
    compQWeight routerQLenCap R₀.init + compQWeight routerQLenCap R₀.handle +
      compQWeight routerQLenCap R₀.finish ≤ 927000

mk_fig8_multi_sub fig8Multi_qOpW : fun R₀ =>
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ 2820000

set_option maxRecDepth 4096 in
private theorem fig8Multi_varC [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    let R₀ : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 :=
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
        compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
        compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ 6050 := by
  intro _ R₀; simp only [compVarOpQ_eq_ast]; auto_ast

mk_fig8_multi_sub fig8Multi_sc : fun R₀ =>
    compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
      compSmallCtrlNodes R₀.finish ≤ 460

mk_fig8_multi_sub fig8Multi_lc_if : fun R₀ =>
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.finish ≤ 0

mk_fig8_multi_sub fig8Multi_lc_h : fun R₀ =>
    compLoopCtrlNodes R₀.handle ≤ 1

/-- Exported `MultiFsSrcBounds` for `redFSAuthMultiBucketProg` (`fig8.redFSAuth`, closing at `M1`). -/
theorem redFSAuthMultiBucketProg_srcBounds [Zero Pt]
    (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    MultiFsSrcBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B0 450000 200000 927000 2820000 6050 460 1
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par) := by
  let _ : Inhabited Pt := ⟨0⟩
  have hIF := fig8Multi_qf_if (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hH := fig8Multi_qf_h (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hLC1 := fig8Multi_lc_if (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hLC2 := fig8Multi_lc_h (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  exact ⟨by omega,
    fig8Multi_opW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_qLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_qOpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_varC (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_sc (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    by omega⟩

end MultiFsEngine

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine
