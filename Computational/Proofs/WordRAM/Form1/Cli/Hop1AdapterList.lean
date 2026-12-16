/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.E2E.Dsl.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CliAdapterCosted -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-! # `w = 64`-Safe List-Backed Hop-1 CLI Adapter (`Hop1AdapterList`, A2) -/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec)
open _root_.ReductionDsl (Sig Ty Var Env Expr Comp Ops Iface CostedReduction handlerImpl
  atomicPureOps atomicAdapterOps)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse KeyIndState Primitives QueryBudget
  SessionId Setup keyIndSpec pqxdhKeyIndImpl1KeyReal)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHE2EDrvState BHDRCtlQuery Bytes CliGameAdversary
  CliGameAdversaryPerInstanceBounded CliHonestSendCoins CliToModelAdapterProg L_bh ModelDriverBase
  bhBaseMirror bhClassifyComposed bhClassifyGame bhClassifyGameOnly bhClassifyTarget
  bhClassifyTargetOnly bhCtlUnStart bhDecodePreKeyMsgE bhDrvKiQueryOk bhE2EDrvInstClean
  bhE2EInstIkACorr bhE2EMirror bhGameSpec bhIsBobRecvSMQuery bhKiRefusedByInstMeta bhPackSmResp
  bhTargetGameSpec bhUnpackSmResp cliGameAdversaryReassoc composedChoosesCoins
  compositionLocalStart configRefuseEarlyBobCorr isQueryBoundP_bhAdvRun paramsIdsWithSpqr
  sessionSchemeFixedSpk smSpecChoosesCoins)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG)
open CryptoVerification.E2E.Costed (B E2EAdapterTag E2EPureOp U32 boolToParty e2eAdapterCodec
  e2eAdapterIface e2eAdapterOps e2ePureOps e2eSig keyIndQT keyIndQdec keyIndQenc keyIndRT
  keyIndRdec keyIndRenc partyToBool recvResultT sidOfV sidT sidV smQT smQenc)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT
  adapterNoneSmRespExpr adapterPureOp boolToParty_partyToBool keyIndQdec_keyIndQenc
  keyIndRdec_keyIndRenc sidOfV_sidV)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (CliToModelAdapterProgHonest cliQuery
  e2eBhAdapterCodec e2eBhAdapterIface initRegIdExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (CoinLogM KiFreshKeys
  bhE2EStepLocalSmCoinLogged cliAdapterChArm cliAdapterDlArm cliAdapterHandle cliAdapterIjArm
  cliAdapterKiOrCtlArm cliAdapterStateTy cliAdapterTrArm cliAliceUpdateStateExpr
  cliBobUpdateStateExpr cliE2EDrvImplWithCoinLogged cliE2EExpWithKiCoinLogged
  cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh_of_ki cliE2EExpWithKiCoinLogged_fst
  cliToModelAdapterProg drvMirrorToV drvMirrorTy eval_stepBaseMirrorExpr guardPromoteExpr
  kiFreshKeys_pqxdhKeyIndImpl1KeyReal opkOkPredExpr sendEntryToV sidEqExpr stepBaseMirrorExpr)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterCodecHom adapterIfaceHom adapterOpsHom
  castComp castCompCtx castExpr mapComp mapCostedReduction mapCostedReduction_eval mapExpr)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ inlRed liftC liftE liftRed qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum adapterTbl noStbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (TblPostOps redOps_inlRed
  redOps_liftRed_of_untabled tblPostOps_of_opFree)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl
  redUnInl redUnInl_eval)
open Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries (AllQueriesP allQueriesP_bind
  allQueriesP_comp_bind allQueriesP_comp_caseOpt allQueriesP_comp_caseSum_inl
  allQueriesP_comp_caseSum_inr allQueriesP_comp_ite allQueriesP_comp_query allQueriesP_comp_ret
  allQueriesP_mono allQueriesP_pure allQueriesP_query_inl allQueriesP_simulateQ_stateT)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP adapterCompileIface)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound (TargetHonestSendCoins
  bhTargetChoosesCoins)

/-! ## 1. Online Mirror Clamp Bounds & `w = 64`-Safe Hop-1 DSL Adapter (`cliAdapterHop1Prog`) -/

/-- Online (non-RO) `KeyInd` query cap `min b.q_on b.q_total`. -/
@[expose] def M_on (b : QueryBudget) : ℕ := min b.q_on b.q_total

/-- Clamped principal-table capacity `min (min b.q_on b.q_total) S.N_id`. -/
@[expose] def M_id_on (S : Setup) (b : QueryBudget) : ℕ := min (M_on b) S.N_id

/-- Clamped SPK-bundle list capacity `min (min b.q_on b.q_total) S.N_spk_tot`. -/
@[expose] def M_spk_on (S : Setup) (b : QueryBudget) : ℕ := min (M_on b) S.N_spk_tot

/-- Clamped OPK list capacity `min (min b.q_on b.q_total) S.N_opk_tot`. -/
@[expose] def M_opk_on (S : Setup) (b : QueryBudget) : ℕ := min (M_on b) S.N_opk_tot

/-- Clamped initiator-session list capacity `min (min b.q_on b.q_total) S.N_send_tot`. -/
@[expose] def M_send_on (S : Setup) (b : QueryBudget) : ℕ := min (M_on b) S.N_send_tot

/-- Every `.ki kq` query emitted along `oa` encodes in at most `n` bits. -/
@[expose] def AllKiQueriesFit (S : Setup) {ι : Type} {G : OracleSpec ι}
    (projKi : G.Domain → Option (KeyIndQuery S)) (n : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t =>
          (match projKi t with
           | some kq => (BitCodec.encode kq).length ≤ n
           | none => True) ∧ ∀ u, r u)
    oa

/-- Reachable length invariant on the four mirror lists of `(drvMirrorTy S ℓ).denote`: every list
stays bounded by `M_*_on S b` (`≤ b.q_total < 2 ^ (w - 4)` under `RAMWidthOK`), ensuring
`Fits w (l.length + 1)` on `.cons` across all inputs. -/
@[expose] def DrvMirrorBounded {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (v : (drvMirrorTy S ℓ).denote) : Prop :=
  v.1.length ≤ M_id_on S b ∧
    v.2.1.length ≤ M_spk_on S b ∧
    v.2.2.1.length ≤ M_opk_on S b ∧
    v.2.2.2.length ≤ M_send_on S b

/-- `w = 64`-safe base-mirror update expression clamping all four mirror lists at `M_*_on S b`. -/
@[expose] def stepBaseMirrorHop1Expr (S : Setup) (b : QueryBudget) {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ) :=
  .letE (.pair drv (.pair kq kr))
    (.caseSum (.fst (.snd .v0))
      (.caseSum (.snd (.snd .v1))
        (.fst .v2)
        (.caseSum .v0
          (.pair
            (.take (.nat (M_id_on S b)) (.cons (.pair .v2 (.fst .v0)) (.fst (.fst .v3))))
            (.snd (.fst .v3)))
          (.fst .v3)))
      (.caseSum .v0
        (.fst .v2)
        (.caseSum .v0
          (.caseSum (.snd (.snd .v3))
            (.fst .v4)
            (.caseSum .v0
              (.fst .v5)
              (.caseSum .v0
                (.fst .v6)
                (.caseSum .v0
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                       .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                     let spkB := .fst (.snd (.snd .v0))
                     let pqspkB := .fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
                     .pair (.fst dE)
                       (.pair
                         (.take (.nat (M_spk_on S b))
                           (.cons (.pair .v5 (.pair spkB pqspkB)) (.fst (.snd dE))))
                         (.snd (.snd dE))))
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          (.caseSum .v0
            (.caseSum (.snd (.snd .v4))
              (.fst .v5)
              (.caseSum .v0
                (.fst .v6)
                (.caseSum .v0
                  (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                     .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                   .pair (.fst dE)
                     (.pair (.fst (.snd dE))
                       (.pair
                         (.take (.nat (M_opk_on S b))
                           (.cons (.pair .v3 .v0) (.fst (.snd (.snd dE)))))
                         (.snd (.snd (.snd dE))))))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.caseSum .v0
              (.caseSum (.snd (.snd .v5))
                (.fst .v6)
                (.caseSum .v0
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                    (.caseSum .v0
                      (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                      (.caseSum .v0
                        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                        (.caseSum .v0
                          (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                             .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                           let uib := .v6
                           let sidE : Expr (e2eAdapterOps ℓ decT encT) _ (sidT S) :=
                             .inl (.pair (.fst uib) (.fst (.snd uib)))
                           let bndE := .snd (.snd uib)
                           .pair (.fst dE)
                             (.pair (.fst (.snd dE))
                               (.pair (.fst (.snd (.snd dE)))
                                 (.take (.nat (M_send_on S b))
                                   (.cons (.pair sidE (.pair bndE .v0))
                                     (.snd (.snd (.snd dE))))))))
                          (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
              (.caseSum .v0
                (.caseSum (.snd (.snd .v6))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                    (.caseSum .v0
                      (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                      (.caseSum .v0
                        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                        (.caseSum .v0
                          (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                          (.caseSum .v0
                            (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                               .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                             let uib := .v6
                             let sidE : Expr (e2eAdapterOps ℓ decT encT) _ (sidT S) :=
                               .inr (.inl (.pair (.fst uib) (.fst (.snd uib))))
                             let bndE := .snd (.snd uib)
                             .pair (.fst dE)
                               (.pair (.fst (.snd dE))
                                 (.pair (.fst (.snd (.snd dE)))
                                   (.take (.nat (M_send_on S b))
                                     (.cons (.pair sidE (.pair bndE .v0))
                                       (.snd (.snd (.snd dE))))))))
                            (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
                (.fst .v6)))))))

/-- `w = 64`-safe `startDR` promotion guard expression clamping list scans at `M_*_on S b`. -/
@[expose] def guardPromoteHop1Expr (S : Setup) (b : QueryBudget) {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (.opt adapterInstMetaT) :=
  .letE (.pair drv sid)
    (.caseOpt
      (.findB (M_send_on S b) (.snd (.snd (.snd (.fst .v0))))
        (sidEqExpr (.fst .v0) (.snd .v1)))
      .none
      (.caseOpt
        (.findB (M_spk_on S b) (.fst (.snd (.fst .v1)))
          (let bnd := .fst (.snd .v1)
           let hdr := .snd (.snd .v1)
           let bndSpkB := .fst (.snd (.snd bnd))
           let bndPqspkB := .fst (.snd (.snd (.snd (.snd (.snd (.snd bnd))))))
           let hdrSpkId := .fst (.snd (.snd hdr))
           let hdrPqspkId := .fst (.snd (.snd (.snd (.snd hdr))))
           let jU32 := adapterPureOp .pu32OfNat (adapterPureOp (.finVal S.N_recv) (.snd (.fst .v0)))
           .and (adapterPureOp (.pbytesEq 32 32) (.pair (.fst (.snd .v0)) bndSpkB))
             (.and (adapterPureOp (.pbytesEq 1568 1568) (.pair (.snd (.snd .v0)) bndPqspkB))
               (.and (adapterPureOp .pu32Eq (.pair hdrSpkId jU32))
                     (adapterPureOp .pu32Eq (.pair hdrPqspkId jU32))))))
        .none
        (let prinsOk : Expr (e2eAdapterOps ℓ decT encT) _ .bool :=
           .anyB (M_id_on S b) (.fst (.fst .v2))
             (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) (.fst (.fst .v1))))
                   (adapterPureOp (.pbytesEq 32 32)
                     (.pair (.snd .v0) (.fst (.fst (.snd .v2))))))
         let bndOpkOpt := .fst (.snd (.snd (.snd (.snd (.fst (.snd .v1))))))
         let opkOk : Expr (e2eAdapterOps ℓ decT encT) _ .bool :=
           .caseOpt bndOpkOpt
             (.bool true)
             (.anyB (M_opk_on S b) (.fst (.snd (.snd (.fst .v3)))) opkOkPredExpr)
         .ite (.and prinsOk opkOk)
           (let regIdA := initRegIdExpr (.snd .v2)
            let regIdB := adapterPureOp .u32OfNat
              (adapterPureOp (.finVal S.N_id) (.fst (.fst .v0)))
            let hdr := .snd (.snd .v1)
            .some (.pair (.pair regIdA (.pair regIdB (.pair regIdA hdr))) (.bool false)))
           .none)))

/-- `.ki` / `.ctl` arm of `cliAdapterHop1Prog` with `.roQuery` fast path and clamped mirror. -/
@[expose] def cliAdapterKiOrCtlArmHop1 (S : Setup) (ℓ : ℕ) (b : QueryBudget) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseSum .v0
    (.ite (isRoQueryExpr .v0)
      (.bind (cliQuery E2EAdapterTag.ki .v0)
        (.ret (.pair (.inl (.inl .v0)) .v3)))
      (.bind (cliQuery E2EAdapterTag.ki .v0)
        (.ret (.pair (.inl (.inl .v0))
          (.pair (.fst .v3)
            (.pair (.fst (.snd .v3))
              (stepBaseMirrorHop1Expr S b (.snd (.snd .v3)) .v1 .v0)))))))
    (.bind (cliQuery E2EAdapterTag.ctl .v0)
      (.caseOpt .v0
        (.ret (.pair (.inl (.inr .none)) .v3))
        (.caseOpt (guardPromoteHop1Expr S b (.snd (.snd .v4)) .v2)
          (.ret (.pair (.inl (.inr (.some .v0))) .v4))
          (.ret (.pair (.inl (.inr (.some .v1)))
            (.pair (.tset (.fst .v5) .v1 (.some .v0)) (.snd .v5)))))))

/-- Inner `.sm` dispatch (`tr` / `ch` / `dl` / `ij` / `cr`) shared verbatim with `cliAdapterHandle`. -/
@[expose] def cliAdapterSmDispatch (S : Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .nat smQT, cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseSum (.snd .v0)
    (cliAdapterTrArm S ℓ decT encT)
    (.caseSum .v0
      (cliAdapterChArm S ℓ decT encT)
      (.caseSum .v0
        (cliAdapterDlArm S ℓ decT encT)
        (.caseSum .v0
          (cliAdapterIjArm S ℓ decT encT)
          (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT
            (drvMirrorTy S ℓ)))))

/-- `handle` computation of `cliAdapterHop1Prog`, guarding `.sm (idx, sq)` by `idx < qStart` at the
top of the `.sm` branch before inspecting `idx` or `sq`. -/
@[expose] def cliAdapterHop1Handle (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseSum (.var (.succ .zero))
    (cliAdapterKiOrCtlArmHop1 S ℓ b decT encT)
    (.ite (.lt (.fst .v0) (.nat qStart))
      (cliAdapterSmDispatch S ℓ decT encT)
      (.ret (.pair adapterNoneSmRespExpr .v1)))

/-- `w = 64`-safe `(b, qStart)`-indexed Hop-1 DSL CLI adapter on `e2eAdapterOps`. -/
@[expose] def cliAdapterHop1Prog (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    CliToModelAdapterProgHonest S ℓ decT encT where
  σ := cliAdapterStateTy S ℓ
  init := (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).init
  handle := cliAdapterHop1Handle S ℓ b qStart decT encT
  finish := (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).finish

/-- `cliAdapterHop1Prog` lifted onto `atomicAdapterOps` via `AtomicLiftDefs`. -/
@[expose] def cliAdapterHop1Atomic (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    CliToModelAdapterProg S ℓ decT encT :=
  mapCostedReduction
    (adapterOpsHom ℓ decT encT)
    (adapterIfaceHom S ℓ Pt)
    (adapterCodecHom S ℓ Pt)
    (cliAdapterHop1Prog S ℓ b qStart decT encT)

/-- Target `BhG S ℓ` computation induced by `cliAdapterHop1Atomic` on `A` at `X25519Pt`. -/
@[expose] noncomputable def cliDslBA_hop1 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).eval
    (fun _ => cliGameAdversaryReassoc A) ()

/-- `cliAdapterHop1Atomic` lifted over `modelAdapterTbl` (`MPrimG + BhG` target interface). -/
@[expose] noncomputable def cliAdapterHop1Lifted (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) :
    CostedReduction (atomicAdapterOps ℓ x25519DecT x25519EncT) (adapterCompileIface S ℓ)
      (BhCliG S ℓ) (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool :=
  liftRestRed (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
    (modelE ℓ X25519Pt (BhG S ℓ))
    (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) (noStbl _)
    (adapterRest ℓ X25519Pt (BhG S ℓ))
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)

/-! ## 2. Pure-Op Projection (`cliAdapterHop1Pure`) & Saturating-`idx` Invariance -/

private theorem modelAdapterTbl_post_isInl (S : Setup) (ℓ : ℕ) :
    TblPostOps IsInlOp (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) :=
  tblPostOps_of_opFree fun o e he => by
    rcases o with _ | o₂
    · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
    · cases o₂ <;> cases he <;> rfl

/-- Every operation in `cliAdapterHop1Lifted` lies in the left (`atomicPureOps`) summand. -/
theorem redOps_isInl_cliAdapterHop1Lifted (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps IsInlOp (cliAdapterHop1Lifted S ℓ b qStart) := by
  refine redOps_inlRed _ _ _ (redOps_liftRed_of_untabled
    (modelAdapterTbl_post_isInl S ℓ) ?_ _)
  intro o hNone
  rcases o with o₁ | o₂
  · trivial
  · cases o₂ <;>
      simp [modelAdapterTbl, adapterTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, OpQTbl.sum] at hNone

/-- Pure-projected Hop-1 CLI adapter on `atomicPureOps ℓ X25519Pt`, ready for `compileRedB 35`
over `compFullEMF ℓ X25519Pt w extraTbl`. -/
@[expose] noncomputable def cliAdapterHop1Pure (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIface S ℓ)
      (BhCliG S ℓ) (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool :=
  redUnInl (cliAdapterHop1Lifted S ℓ b qStart) (redOps_isInl_cliAdapterHop1Lifted S ℓ b qStart)

theorem cliAdapterHop1Pure_eval_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (cliAdapterHop1Pure S ℓ b qStart).eval Adv x =
      (cliAdapterHop1Lifted S ℓ b qStart).eval Adv x :=
  redUnInl_eval (cliAdapterHop1Lifted S ℓ b qStart) _ Adv x

@[local simp] private theorem env_get_zero {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ : Ty S₀}
    (v : t₀.denote) (ρ : Env Γ₀) :
    (Env.cons v ρ).get Var.zero = v := rfl

@[local simp] private theorem env_get_succ {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ u₀ : Ty S₀}
    (v : u₀.denote) (ρ : Env Γ₀) (i : Var Γ₀ t₀) :
    (Env.cons v ρ).get (Var.succ i) = ρ.get i := rfl

private theorem exprUnInl_wire_eval {S₀ : Sig} {O₁ O₂ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (ρ : Env Γ) :
    (exprUnInl e h).eval ρ = e.eval ρ :=
  Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval e h ρ

private theorem compUnInl_wireEval {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c)
      (ρ : Env Γ), wireEval (compUnInl c h) ρ = wireEval c ρ
  | _, _, .ret e, h, ρ | _, _, .sample _ e, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval e h ρ]
  | _, _, .query _ e, h, ρ => by dsimp only [compUnInl, wireEval]; rw [exprUnInl_wire_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, wireEval, compUnInl_wireEval c h.1 ρ]
      exact bind_congr fun x => compUnInl_wireEval k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval b h.1 ρ]
      cases b.eval ρ <;> [exact compUnInl_wireEval d h.2.2 ρ; exact compUnInl_wireEval c h.2.1 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval e h.1 ρ]
      cases e.eval ρ with
      | none => exact compUnInl_wireEval n h.2.1 ρ
      | some x => exact compUnInl_wireEval s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval e h.1 ρ]
      cases e.eval ρ with
      | inl x => exact compUnInl_wireEval l h.2.1 (.cons x ρ)
      | inr y => exact compUnInl_wireEval r h.2.2 (.cons y ρ)
  | _, _, .iter _ e b, h, ρ | _, _, .findM _ e b, h, ρ
  | _, _, .anyM _ e b, h, ρ | _, _, .mapM _ e b, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval e h.1 ρ]
      congr 1; funext x; exact compUnInl_wireEval b h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval l h.1 ρ]
      rw [show (fun x => wireEval (compUnInl p h.2.1) (.cons x ρ)) = _ from
            funext fun x => compUnInl_wireEval p h.2.1 (.cons x ρ),
          show (fun x => (exprUnInl mk h.2.2).eval (.cons x ρ)) = _ from
            funext fun x => exprUnInl_wire_eval mk h.2.2 (.cons x ρ)]
  | _, _, .foldM _ l z f, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_wire_eval l h.1 ρ, exprUnInl_wire_eval z h.2.1 ρ]
      congr 1; funext x acc; exact compUnInl_wireEval f h.2.2 (.cons x (.cons acc ρ))

/-- **Saturating-`idx` `wireEval` invariance on `cliAdapterHop1Pure.handle` (`w = 64` safety):**
whenever `qStart ≤ cap` (in particular `cap = 2 ^ w - 1` under `RAMWidthOK`), saturating the `.sm`
session index `idx` to `min idx cap` produces the **exact same** `wireEval` computation on
`cliAdapterHop1Pure.handle` as `idx`. -/
theorem cliAdapterHop1Pure_handle_wireEval_sat_idx (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {qStart cap : ℕ} (hq : qStart ≤ cap)
    (s : (cliAdapterHop1Pure S ℓ b qStart).σ.denote)
    (idx : ℕ) (sq : (CryptoGames.SM.spec CryptoVerification.E2E.BinState (Plain ℓ)
      (BitVec 512) Bytes).Domain) :
    let Cd := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt
    wireEval (cliAdapterHop1Pure S ℓ b qStart).handle
        (.cons s (.cons (Cd.qenc (.inr ⟨min idx cap, sq⟩)) .nil)) =
      wireEval (cliAdapterHop1Pure S ℓ b qStart).handle
        (.cons s (.cons (Cd.qenc (.inr ⟨idx, sq⟩)) .nil)) := by
  intro Cd
  dsimp only [cliAdapterHop1Pure, redUnInl]
  rw [compUnInl_wireEval, compUnInl_wireEval]
  by_cases hlt : idx < qStart
  · have hmin : min idx cap = idx := Nat.min_eq_left (by omega)
    rw [hmin]
  · have hqenc : ∀ j : ℕ, Cd.qenc (.inr ⟨j, sq⟩) =
        .inr (j, ReductionDsl.smQenc sq) := fun j => by
      rcases sq with (((_ | _) | _) | _) | _ <;> rfl
    rw [hqenc, hqenc]
    have hEvalOut :
        ∀ (s0 : (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy
            (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (cliAdapterStateTy S ℓ)).denote)
          (j : ℕ), ¬ (j < qStart) →
        wireEval (cliAdapterHop1Lifted S ℓ b qStart).handle
          (.cons s0 (.cons (.inr (j, ReductionDsl.smQenc sq)) .nil)) =
        pure ((Sum.inr (none, (none, none)) : Cd.R.denote), s0) := fun s0 j hj => by
      dsimp only [cliAdapterHop1Lifted, liftRestRed, inlRed, liftRed, cliAdapterHop1Atomic,
        mapCostedReduction, castCompCtx, cliAdapterHop1Prog, cliAdapterHop1Handle, mapComp,
        castComp, liftC, liftE, guardQ, qFree, mapExpr, castExpr,
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapVar, adapterNoneSmRespExpr,
        Expr.v0, Expr.v1, Env.get]
      simp only [Bool.and_self, ↓reduceIte]
      change (if decide (j < qStart) = true then _
        else pure ((Sum.inr (none, (none, none)) : Cd.R.denote), s0)) = _
      rw [decide_eq_false hj]
      rfl
    rw [hEvalOut s (min idx cap) (by omega), hEvalOut s idx hlt]

/-! ## 3. Reachable List-Length Preservation, Step Cost, Per-Kind Cost, & `CliAdapterCostBounded` -/

/-- `init` establishes `DrvMirrorBounded b` on `s.2.2`. -/
theorem drvMirrorBounded_init {S : Setup} {ℓ : ℕ} (b : QueryBudget) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    DrvMirrorBounded (S := S) (ℓ := ℓ) b
      (((cliAdapterHop1Prog S ℓ b 0 decT encT).init.pureEval? (.cons () .nil)).getD
        ((), ((fun _ => none), ((fun _ => false), ([], ([], ([], []))))))).2.2.2 := by
  simp [cliAdapterHop1Prog, cliToModelAdapterProg, Comp.pureEval?, Expr.eval, DrvMirrorBounded]

/-- `stepBaseMirrorHop1Expr` preserves `DrvMirrorBounded b` on **every** input `(kq, kr)` (even
adversarial/out-of-budget responses), since every `.cons` is immediately wrapped in
`.take (.nat M_*_on)`. -/
theorem stepBaseMirrorHop1Expr_preserves_bounded {S : Setup} {ℓ : ℕ} (b : QueryBudget) {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) (ρ : Env Γ)
    (h : DrvMirrorBounded b (drv.eval ρ)) :
    DrvMirrorBounded b ((stepBaseMirrorHop1Expr S b drv kq kr).eval ρ) := by
  unfold stepBaseMirrorHop1Expr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    env_get_zero, env_get_succ]
  rcases kq.eval ρ with _ | (_ | (⟨_, _⟩ | (⟨_, _, _⟩ | (⟨_, _, _⟩ | (⟨_, _, _⟩ | rest)))))
  · rcases kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      first | exact h | exact ⟨by simp [List.length_take], h.2.1, h.2.2.1, h.2.2.2⟩
  · exact h
  · rcases kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      first | exact h | exact ⟨h.1, by simp [List.length_take], h.2.2.1, h.2.2.2⟩
  · rcases kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      first | exact h | exact ⟨h.1, h.2.1, by simp [List.length_take], h.2.2.2⟩
  · rcases kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      first | exact h | exact ⟨h.1, h.2.1, h.2.2.1, by simp [List.length_take]⟩
  · rcases kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      first | exact h | exact ⟨h.1, h.2.1, h.2.2.1, by simp [List.length_take]⟩
  · rcases rest with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> exact h

theorem cliAdapterHop1Atomic_eval_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1Atomic S ℓ b qStart decT encT).eval =
      (cliAdapterHop1Prog S ℓ b qStart decT encT).eval :=
  mapCostedReduction_eval
    (adapterOpsHom ℓ decT encT) (adapterIfaceHom S ℓ Pt) (adapterCodecHom S ℓ Pt)
    (cliAdapterHop1Prog S ℓ b qStart decT encT)

/-! ## 5. Query Bounds, `CliAdapterCostBounded`, `AllSmIdxLt`, & Restricted Query-Fit -/

section QueryBoundsAndFit

section Qb0Helpers

variable {Sig₀ : Sig} {ι : Type} {T : OracleSpec ι} {O : Ops Sig₀} {I : Iface Sig₀ T}
variable (P : ι → Prop) [DecidablePred P]

private theorem qb0_ret {Γ : List (Ty Sig₀)} {t : Ty Sig₀}
    {e : Expr O Γ t} {ρ : Env Γ} :
    ((Comp.ret e : Comp O I Γ t).eval ρ).IsQueryBoundP P 0 :=
  isQueryBoundP_pure P (e.eval ρ) 0

private theorem qb0_ite {Γ : List (Ty Sig₀)} {t : Ty Sig₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hd : (d.eval ρ).IsQueryBoundP P 0) :
    ((Comp.ite b c d).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval]; split_ifs; exact hc; exact hd

private theorem qb0_caseOpt {Γ : List (Ty Sig₀)} {a t : Ty Sig₀}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hn : (n.eval ρ).IsQueryBoundP P 0)
    (hs : ∀ x, (s.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseOpt e n s).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval]; cases e.eval ρ with | none => exact hn | some x => exact hs x

private theorem qb0_caseSum_inl {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {ρ : Env Γ} {x : a.denote} (he : e.eval ρ = .inl x)
    (hl : (l.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval, he]; exact hl

private theorem qb0_caseSum_inr {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {ρ : Env Γ} {y : b.denote} (he : e.eval ρ = .inr y)
    (hr : (r.eval (.cons y ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval, he]; exact hr

private theorem qb0_bind_ret {Γ : List (Ty Sig₀)} {a t : Ty Sig₀}
    {e : Expr O Γ a} {k : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hk : (k.eval (.cons (e.eval ρ) ρ)).IsQueryBoundP P 0) :
    ((Comp.bind (.ret e) k).eval ρ).IsQueryBoundP P 0 := by
  simpa [Comp.eval] using hk

private theorem qb0_bind {Γ : List (Ty Sig₀)} {a t : Ty Sig₀}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0)
    (hk : ∀ x, (k.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.bind c k).eval ρ).IsQueryBoundP P 0 := by
  simpa [Comp.eval] using isQueryBoundP_bind hc (fun x _ => hk x)

private theorem qb0_query {Γ : List (Ty Sig₀)}
    {g : I.Tag} {e : Expr O Γ (I.dom g)} {ρ : Env Γ}
    (hg : ¬ P (I.enc g (e.eval ρ))) :
    ((Comp.query g e : Comp O I Γ (I.cod g)).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
  exact fun h => False.elim (hg h)

end Qb0Helpers

private theorem simulateQ_run_stateT_of_step_le_hop1
    {ι κ σ α : Type} {G : OracleSpec κ} {T : OracleSpec ι}
    {P_src : κ → Prop} [DecidablePred P_src] {P_tgt : ι → Prop} [DecidablePred P_tgt]
    {impl : QueryImpl G (StateT σ (OracleComp T))}
    (hstep : ∀ q s, ((impl q).run s).IsQueryBoundP P_tgt (if P_src q then 1 else 0))
    {oa : OracleComp G α} {n : ℕ}
    (hoa : oa.IsQueryBoundP P_src n) (s : σ) :
    ((simulateQ impl oa).run s).IsQueryBoundP P_tgt n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure _ => simp [simulateQ_pure]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    rw [simulateQ_query_bind, StateT.run_bind]
    by_cases hp : P_src q
    · have hpos : 0 < n := hoa.1.resolve_left (not_not.mpr hp)
      have hcont : ∀ u, (cont u).IsQueryBoundP P_src (n - 1) := fun u => by
        simpa [hp] using hoa.2 u
      refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (hcont z.1) z.2).mono ?_
      simp only [hp, ↓reduceIte]; omega
    · have hcont : ∀ u, (cont u).IsQueryBoundP P_src n := fun u => by
        simpa [hp] using hoa.2 u
      refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (hcont z.1) z.2).mono ?_
      simp only [hp, ↓reduceIte]; omega

private theorem cliAdapterHop1Handle_queries_eq_one {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    (cliAdapterHop1Handle S ℓ b qStart decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := by
  have h1 : (cliAdapterKiOrCtlArmHop1 S ℓ b decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := by
    simp [cliAdapterKiOrCtlArmHop1, cliQuery, Comp.queries]
  have h2 : (cliAdapterSmDispatch S ℓ decT encT).queries (fun _ => 1) (fun _ => 0) = 1 := by
    simp [cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm,
      cliAdapterIjArm, adapterCrArm, cliQuery, Comp.queries]
  simp [cliAdapterHop1Handle, Comp.queries, h1, h2]

set_option linter.unusedSimpArgs false in
private theorem isQueryBoundP_cliAdapterHop1Handle_eval_ij_cr_of {S : Setup} {ℓ : ℕ}
    (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_tgt]
    (s : (cliAdapterStateTy S ℓ).denote) (i : ℕ) (rest : (Party × Bytes) ⊕ Party)
    (hRest : match rest with
      | .inl _ => ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))
      | .inr _ => ∀ p', ¬ P_tgt (.inr (.inr ⟨i, .inr p'⟩))) :
    ((cliAdapterHop1Handle S ℓ b qStart decT encT).eval
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc
        (.inr ⟨i, match rest with | .inl pc => .inl (.inr pc) | .inr p => .inr p⟩))
        .nil))).IsQueryBoundP P_tgt 0 := by
  unfold cliAdapterHop1Handle
  rcases rest with ⟨p, c⟩ | p
  · refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
    unfold cliAdapterSmDispatch
    refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl
      (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_)))
    unfold cliAdapterIjArm cliQuery
    refine qb0_ite P_tgt ?_ ?_ <;>
      repeat' first
        | with_reducible exact qb0_ret P_tgt
        | with_reducible apply qb0_ite P_tgt
        | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
        | with_reducible apply qb0_bind_ret P_tgt
        | refine qb0_bind P_tgt
            (qb0_query P_tgt (by
              simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Expr.v1,
                Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get]
              exact hRest _ _))
            (fun _ => ?_)
  · refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
    unfold cliAdapterSmDispatch
    refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl
      (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl ?_)))
    unfold adapterCrArm
    refine qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ =>
      qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
        qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
    simp only [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
      smQenc, Expr.eval, Expr.v0, Expr.v1, Expr.v5, Env.get]
    exact hRest _

set_option linter.unusedSimpArgs false in
private theorem isQueryBoundP_cliAdapterHop1Handle_eval_of {S : Setup} {ℓ : ℕ}
    (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_tgt]
    (predGame : (bhGameSpec S ℓ (BitVec 512)).Domain → Bool)
    (hU0 : ∀ m, ¬ P_tgt (.inl m))
    (hKi : ∀ kq, predGame (.inl (.inl kq)) = false → ¬ P_tgt (.inr (.inl (.inl kq))))
    (hCtl : ∀ sid, predGame (.inl (.inr (.startDR sid))) = false →
      ¬ P_tgt (.inr (.inl (.inr (.startDR sid)))))
    (hTr : ∀ i p m r, predGame (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩) = false →
      ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩)))
    (hCh : ∀ i p m0 m1 r, predGame (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩) = false →
      ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩)))
    (hDl : ∀ i p c, predGame (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) = false →
      (∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inr (p', c')))⟩))) ∧
      (∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))))
    (hIj : ∀ i p c, predGame (.inr ⟨i, .inl (.inr (p, c))⟩) = false →
      ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩)))
    (hCr : ∀ i p, predGame (.inr ⟨i, .inr p⟩) = false → ∀ p', ¬ P_tgt (.inr (.inr ⟨i, .inr p'⟩)))
    (s : (cliAdapterStateTy S ℓ).denote) (t : (bhGameSpec S ℓ (BitVec 512)).Domain) :
    ((cliAdapterHop1Handle S ℓ b qStart decT encT).eval
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP
      P_tgt (if predGame t then 1 else 0) := by
  by_cases hp : predGame t = true
  · rw [ite_eq_left_iff.mpr fun h => (h hp).elim,
      ← cliAdapterHop1Handle_queries_eq_one b qStart decT encT]
    exact Comp.queryBound_eval P_tgt (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      (fun m => (isQueryBoundP_query_iff (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        P_tgt (.inl m) 0).2 (fun h => (hU0 m h).elim))
      (cliAdapterHop1Handle S ℓ b qStart decT encT)
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))
  · rw [ite_eq_right_iff.mpr fun h => (hp h).elim]
    have hpFalse : predGame t = false := Bool.eq_false_iff.mpr hp
    rcases t with (kq | cq) | ⟨i, (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
    · unfold cliAdapterHop1Handle
      refine qb0_caseSum_inl P_tgt rfl ?_
      unfold cliAdapterKiOrCtlArmHop1 cliQuery
      refine qb0_caseSum_inl P_tgt rfl (qb0_ite P_tgt
        (qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ => qb0_ret P_tgt)
        (qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ => qb0_ret P_tgt))
      all_goals
        simp only [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
          Expr.eval, Expr.v0, Env.get, keyIndQdec_keyIndQenc]
        exact hKi kq hpFalse
    · cases cq with | startDR sid =>
      unfold cliAdapterHop1Handle
      refine qb0_caseSum_inl P_tgt rfl ?_
      unfold cliAdapterKiOrCtlArmHop1 cliQuery
      refine qb0_caseSum_inr P_tgt rfl
        (qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ =>
            qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt)
      simp only [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
        Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart,
        Expr.eval, Expr.v0, Env.get, sidOfV_sidV]
      exact hCtl sid hpFalse
    · unfold cliAdapterHop1Handle
      refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
      unfold cliAdapterSmDispatch
      refine qb0_caseSum_inl P_tgt rfl ?_
      unfold cliAdapterTrArm cliQuery
      refine qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ =>
        qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
      simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v2, Env.get,
        boolToParty_partyToBool]
      exact hTr i p m r hpFalse
    · unfold cliAdapterHop1Handle
      refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
      unfold cliAdapterSmDispatch
      refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_)
      unfold cliAdapterChArm cliQuery
      refine qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ =>
        qb0_bind P_tgt (qb0_query P_tgt ?_) fun _ =>
          qb0_caseOpt P_tgt (qb0_ret P_tgt) fun _ => qb0_ret P_tgt
      simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v3, Env.get,
        boolToParty_partyToBool]
      exact hCh i p m0 m1 r hpFalse
    · obtain ⟨hD, hI⟩ := hDl i p c hpFalse
      unfold cliAdapterHop1Handle
      refine qb0_caseSum_inr P_tgt rfl (qb0_ite P_tgt ?_ (qb0_ret P_tgt))
      unfold cliAdapterSmDispatch
      refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_))
      unfold cliAdapterDlArm cliQuery
      refine qb0_ite P_tgt ?_ ?_ <;>
        repeat' first
          | with_reducible exact qb0_ret P_tgt
          | with_reducible apply qb0_ite P_tgt
          | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
          | with_reducible apply qb0_bind_ret P_tgt
          | refine qb0_bind P_tgt
              (qb0_query P_tgt (by
                simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Expr.v1,
                  Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get]
                first | exact hD _ _ | exact hI _ _))
              (fun _ => ?_)
    · exact isQueryBoundP_cliAdapterHop1Handle_eval_ij_cr_of b qStart decT encT P_tgt s i
        (.inl (p, c)) (hIj i p c hpFalse)
    · exact isQueryBoundP_cliAdapterHop1Handle_eval_ij_cr_of b qStart decT encT P_tgt s i
        (.inr p) (hCr i p hpFalse)

private theorem isQueryBoundP_cliAdapterHop1Prog_eval_of {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (P_src : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_src]
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_tgt]
    (predGame : (bhGameSpec S ℓ (BitVec 512)).Domain → Bool)
    (hSrcU : ∀ u, ¬ P_src (.inl u))
    (hSrcT : ∀ t, P_src (.inr t) ↔ predGame t = true)
    (hU0 : ∀ m, ¬ P_tgt (.inl m))
    (hHandle : ∀ s t,
      ((cliAdapterHop1Handle S ℓ b qStart decT encT).eval
        (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP
        P_tgt (if predGame t then 1 else 0))
    {A : CliGameAdversary S ℓ (BitVec 512)} {m : ℕ}
    (hReassoc : (cliGameAdversaryReassoc A).IsQueryBoundP P_src m) :
    ((cliAdapterHop1Prog S ℓ b qStart decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP P_tgt m := by
  unfold CostedReduction.eval
  dsimp only [cliAdapterHop1Prog, cliToModelAdapterProg, Comp.eval]
  rw [pure_bind]
  refine isQueryBoundP_bind (m := 0) (simulateQ_run_stateT_of_step_le_hop1 ?_ hReassoc _)
    (fun _ _ => isQueryBoundP_pure P_tgt _ 0)
  intro q s
  cases q with
  | inl u =>
    rw [ite_eq_right_iff.mpr fun h => (hSrcU u h).elim]
    exact isQueryBoundP_bind (n := 0) (m := 0)
      ((isQueryBoundP_query_iff (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        P_tgt (.inl u) 0).2 (fun h => (hU0 u h).elim))
      (fun a _ => isQueryBoundP_pure P_tgt (a, s) 0)
  | inr t =>
    rw [← Nat.add_zero (if P_src (.inr t) then 1 else 0),
      show (if P_src (.inr t) then 1 else 0) = (if predGame t then 1 else 0) by
        by_cases h : predGame t = true <;> simp [hSrcT, h]]
    exact isQueryBoundP_bind (hHandle s t) (fun _ _ => isQueryBoundP_pure P_tgt _ 0)

private theorem isQueryBoundP_cliAdapterHop1Prog_eval {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (pKi : KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    {A : CliGameAdversary S ℓ (BitVec 512)} {m : ℕ}
    (hA : A.run.IsQueryBoundP (fun q => bhClassifyComposed pKi pCtl pInst q = true) m) :
    ((cliAdapterHop1Prog S ℓ b qStart decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) m :=
  isQueryBoundP_cliAdapterHop1Prog_eval_of b qStart decT encT
    (fun q => bhClassifyGame pKi pCtl pInst q = true)
    (fun q => bhClassifyTarget pKi pCtl pInst q = true)
    (bhClassifyGameOnly pKi pCtl pInst)
    (fun _ => by simp [bhClassifyGame]) (fun _ => Iff.rfl)
    (fun _ => by simp [bhClassifyTarget])
    (isQueryBoundP_cliAdapterHop1Handle_eval_of b qStart decT encT _ _
      (fun _ => by simp [bhClassifyTarget])
      (fun _ h => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h)
      (fun _ h => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h)
      (fun _ _ _ _ h => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h)
      (fun _ _ _ _ _ h => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h)
      (fun _ _ _ h => ⟨fun _ _ => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h,
        fun _ _ => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h⟩)
      (fun _ _ _ h _ _ => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h)
      (fun _ _ h _ => by simp [bhClassifyTarget, bhClassifyTargetOnly, bhClassifyGameOnly] at h ⊢; exact h))
    (isQueryBoundP_bhAdvRun pKi pCtl pInst A m hA)

private theorem isQueryBoundP_mono_pred {ι α : Type} {spec : OracleSpec ι}
    {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, q x → p x) {oa : OracleComp spec α} {n : ℕ}
    (h : oa.IsQueryBoundP p n) : oa.IsQueryBoundP q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1.imp (mt (hpq t)) id, fun u => ?_⟩
    by_cases hqt : q t
    · have hpt := hpq t hqt; simpa [hqt, hpt] using ih u (by simpa [hpt] using h.2 u)
    · by_cases hpt : p t
      · simpa [hqt] using (ih u (by simpa [hpt] using h.2 u)).mono (Nat.sub_le n 1)
      · simpa [hqt] using ih u (by simpa [hpt] using h.2 u)

private theorem isQueryBoundP_congr_src {ι α : Type} {spec : OracleSpec ι}
    {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, q x ↔ p x) {oa : OracleComp spec α} {n : ℕ}
    (h : oa.IsQueryBoundP p n) : oa.IsQueryBoundP q n :=
  isQueryBoundP_mono_pred (fun x hx => (hpq x).mp hx) h

/-- **`TargetAdvPerInstanceBounded`** for `cliAdapterHop1Atomic` (and `cliDslBA_hop1`). -/
theorem cliAdapterHop1Atomic_perInstanceQueryBounds {S : Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    TargetAdvPerInstanceBounded
      ((cliAdapterHop1Atomic S ℓ b qStart decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ())
      b qStart qs := by
  rw [cliAdapterHop1Atomic_eval_eq]
  obtain ⟨⟨hRo, hInit, hAcc, hTot, hOn, hStartTot, hDr⟩, hStart, hPerInst⟩ := hA
  have mk : ∀ {pKi pCtl pInst} {p : _ → Prop} [DecidablePred p] {m},
      (∀ q, bhClassifyComposed pKi pCtl pInst q = true ↔ p q) → A.run.IsQueryBoundP p m →
      ((cliAdapterHop1Prog S ℓ b qStart decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
        (fun q => bhClassifyTarget pKi pCtl pInst q = true) m :=
    fun hEq hB => isQueryBoundP_cliAdapterHop1Prog_eval b qStart decT encT _ _ _
      (isQueryBoundP_congr_src hEq hB)
  refine ⟨mk ?_ hRo, mk ?_ hInit, mk ?_ hAcc, mk ?_ hTot, mk ?_ hOn, mk ?_ hStartTot,
    mk ?_ hStart, mk ?_ hDr, fun k hk => mk ?_ (hPerInst k hk)⟩
  · rintro (((_ | kq) | _) | _) <;> [simp [bhClassifyComposed];
      (cases kq <;> simp [bhClassifyComposed]); simp [bhClassifyComposed]; simp [bhClassifyComposed]]
  · rintro (((_ | kq) | _) | _) <;> [simp [bhClassifyComposed];
      (cases kq <;> simp [bhClassifyComposed]); simp [bhClassifyComposed]; simp [bhClassifyComposed]]
  · rintro (((_ | kq) | _) | _) <;> [simp [bhClassifyComposed];
      (cases kq <;> simp [bhClassifyComposed]); simp [bhClassifyComposed]; simp [bhClassifyComposed]]
  · rintro (((_ | _) | _) | _) <;> simp [bhClassifyComposed]
  · rintro (((_ | kq) | _) | _) <;> [simp [bhClassifyComposed];
      (cases kq <;> simp [bhClassifyComposed]); simp [bhClassifyComposed]; simp [bhClassifyComposed]]
  · rintro (((_ | _) | _) | _) <;> simp [bhClassifyComposed]
  · rintro (((_ | _) | _) | _) <;> simp [bhClassifyComposed]
  · rintro (((_ | _) | _) | _) <;> simp [bhClassifyComposed]
  · rintro (((_ | _) | _) | ⟨i, _⟩) <;>
      simp [bhClassifyComposed, CryptoVerification.E2E.bhIsInstQueryWithSpqr]

theorem cliDslBA_hop1_perInstanceQueryBounds (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    TargetAdvPerInstanceBounded (cliDslBA_hop1 S ℓ b qStart A) b qStart qs ∧
      BhTargetAdvPerInstanceBounded S (cliDslBA_hop1 S ℓ b qStart A) b qStart qs := by
  have h := cliAdapterHop1Atomic_perInstanceQueryBounds (Pt := X25519Pt)
    x25519DecT x25519EncT A b qStart qs hA
  exact ⟨h, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

/-! ### Preservation of `CliHonestSendCoins` through `cliDslBA_hop1` -/

private def bhGameChoosesCoinsOnly {S : Setup} {ℓ : ℕ} :
    (bhGameSpec S ℓ (BitVec 512)).Domain → Bool
  | .inr ⟨_, sq⟩ => smSpecChoosesCoins sq
  | _ => false

private def bhGameChoosesCoins {S : Setup} {ℓ : ℕ} :
    (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Bool
  | .inr t => bhGameChoosesCoinsOnly t
  | .inl _ => false

private theorem bhGameChoosesCoins_cliGameAdversaryReassoc {S : Setup} {ℓ : ℕ}
    (A : CliGameAdversary S ℓ (BitVec 512)) (hHC : CliHonestSendCoins A) :
    (cliGameAdversaryReassoc A).IsQueryBoundP (fun q => bhGameChoosesCoins q = true) 0 := by
  have haux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α),
      oa.IsQueryBoundP (fun q => composedChoosesCoins q = true) 0 →
      (simulateQ (CryptoVerification.E2E.bhAdvToGameImpl S ℓ (BitVec 512)) oa).IsQueryBoundP
        (fun q => bhGameChoosesCoins q = true) 0 := by
    intro α oa h
    induction oa using OracleComp.inductionOn with
    | pure a => simp [simulateQ_pure]
    | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have h0 : ¬ composedChoosesCoins q = true := by simpa using h.1
      rw [simulateQ_query_bind]
      refine isQueryBoundP_bind (n := 0) (m := 0) ?_ (fun u _ => ih u (by simpa [h0] using h.2 u))
      rcases q with ((n | kq) | cq) | ⟨i, sq⟩
      · exact (isQueryBoundP_query_iff (spec := unifSpec + bhGameSpec S ℓ (BitVec 512))
          _ (.inl n) 0).2 (by simp [bhGameChoosesCoins])
      · exact (isQueryBoundP_query_iff (spec := unifSpec + bhGameSpec S ℓ (BitVec 512))
          _ (.inr (.inl (.inl kq))) 0).2 (by simp [bhGameChoosesCoins, bhGameChoosesCoinsOnly])
      · exact (isQueryBoundP_query_iff (spec := unifSpec + bhGameSpec S ℓ (BitVec 512))
          _ (.inr (.inl (.inr cq))) 0).2 (by simp [bhGameChoosesCoins, bhGameChoosesCoinsOnly])
      · refine (isQueryBoundP_query_iff (spec := unifSpec + bhGameSpec S ℓ (BitVec 512))
          _ (.inr (.inr ⟨i, sq⟩)) 0).2 ?_
        rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | _) | _) | _ <;>
          (simp [composedChoosesCoins, bhGameChoosesCoins, bhGameChoosesCoinsOnly,
            smSpecChoosesCoins] at h0 ⊢; try exact h0)
  exact haux A.run hHC

/-- Honest-send-coin preservation through the Hop-1 CLI adapter (`cliDslBA_hop1`). -/
theorem targetHonestSendCoins_cliDslBA_hop1 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hHC : CliHonestSendCoins A) :
    TargetHonestSendCoins (cliDslBA_hop1 S ℓ b qStart A) := by
  unfold cliDslBA_hop1 TargetHonestSendCoins
  rw [cliAdapterHop1Atomic_eval_eq]
  exact isQueryBoundP_cliAdapterHop1Prog_eval_of b qStart x25519DecT x25519EncT
    (fun q => bhGameChoosesCoins q = true) (fun q => bhTargetChoosesCoins q = true)
    bhGameChoosesCoinsOnly
    (fun _ => by simp [bhGameChoosesCoins]) (fun _ => Iff.rfl)
    (fun _ => by simp [bhTargetChoosesCoins])
    (isQueryBoundP_cliAdapterHop1Handle_eval_of b qStart x25519DecT x25519EncT _ _
      (fun _ => by simp [bhTargetChoosesCoins])
      (fun _ _ => by simp [bhTargetChoosesCoins])
      (fun _ _ => by simp [bhTargetChoosesCoins])
      (fun _ _ _ _ h => by simp [bhTargetChoosesCoins, bhGameChoosesCoinsOnly] at h ⊢; exact h)
      (fun _ _ _ _ _ h => by simp [bhTargetChoosesCoins, bhGameChoosesCoinsOnly] at h ⊢; exact h)
      (fun _ _ _ _ => ⟨fun _ _ => by simp [bhTargetChoosesCoins, smSpecChoosesCoins],
        fun _ _ => by simp [bhTargetChoosesCoins, smSpecChoosesCoins]⟩)
      (fun _ _ _ _ _ _ => by simp [bhTargetChoosesCoins, smSpecChoosesCoins])
      (fun _ _ _ _ => by simp [bhTargetChoosesCoins, smSpecChoosesCoins]))
    (bhGameChoosesCoins_cliGameAdversaryReassoc A hHC)

/-! ### Universal query predicate `AllQueriesP`, `AllSmIdxLt`, & `AllQueriesFit` on `cliDslBA_hop1` -/

private theorem encode_bitvec8_len (b : BitVec 8) : (BitCodec.encode b).length = 8 := by
  change (List.ofFn fun (i : Fin 8) => b.getLsbD i.val).length = 8
  exact List.length_ofFn

private theorem encode_bytes_len : ∀ (bs : Bytes), (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: bs => by
      have hb := encode_bitvec8_len b
      have ih := encode_bytes_len bs
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (b :: bs).length + 1
      simp only [List.length_cons, List.length_append, hb, ih]; omega

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

private theorem encode_sm_dl_len {S : Setup} {St : Type} {ℓ : ℕ}
    (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode
      (Sum.inr (idx, (Sum.inl (Sum.inl (Sum.inr (p, c))) :
        (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (keyIndSpec S + CryptoVerification.E2E.Costed.e2eCtlSpec (BHDRCtlQuery S) +
          CryptoVerification.E2E.Costed.e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_len c
  change (true :: (BitCodec.encode idx ++
    (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
  simp only [List.length_cons, List.length_append, hp, hc]; omega

private theorem encode_sm_ij_len {S : Setup} {St : Type} {ℓ : ℕ}
    (idx : ℕ) (p : Party) (c : Bytes) :
    (BitCodec.encode
      (Sum.inr (idx, (Sum.inl (Sum.inr (p, c)) :
        (CryptoGames.SM.spec St (Plain ℓ) (BitVec 512) Bytes).Domain)) :
        (keyIndSpec S + CryptoVerification.E2E.Costed.e2eCtlSpec (BHDRCtlQuery S) +
          CryptoVerification.E2E.Costed.e2eDrSpec St ℓ).Domain)).length =
      1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) := by
  have hp := encode_party_len p
  have hc := encode_bytes_len c
  change (true :: (BitCodec.encode idx ++
    (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)))).length = _
  simp only [List.length_cons, List.length_append, hp, hc]; omega

private theorem splitWhisperWire_len_le (ℓ : ℕ) (c body : Bytes)
    (hy : (e2ePureOps ℓ).eval .splitWhisperWire c = some body) :
    body.length ≤ c.length := by
  cases c with
  | nil => simp [e2ePureOps, E2EPureOp.eval] at hy
  | cons hd tl =>
      dsimp only [e2ePureOps, E2EPureOp.eval] at hy
      split_ifs at hy; cases hy; simp

private theorem parsePreKeyWire_inner_len_le (ℓ : ℕ) (c : Bytes)
    {v : ((e2ePureOps ℓ).cod .parsePreKeyWire).denote} {parsed : _}
    (hv : v = some parsed) (hEval : (e2ePureOps ℓ).eval .parsePreKeyWire c = v) :
    parsed.2.2.length ≤ c.length := by
  rw [hv] at hEval
  dsimp only [e2ePureOps, E2EPureOp.eval] at hEval
  rcases Option.map_eq_some_iff.mp hEval with ⟨m, _, rfl⟩
  exact List.length_take_le _ _

private theorem wrapWhisperWire_len_le (ℓ : ℕ) (ct : Bytes) :
    ((e2ePureOps ℓ).eval .wrapWhisperWire ct).length ≤ ct.length + 1 := by
  dsimp only [e2ePureOps, E2EPureOp.eval]
  split_ifs
  · simp
  · simp only [List.length_take, List.length_cons]; omega

/-- Joint target-query invariant of `cliAdapterHop1Handle`: `(n + 16)`-bit total length, `n`-bit
`.ki` payload length, and `i < qStart` on every `.sm (i, sq)` query. -/
private def Hop1TgtOK (S : Setup) (ℓ n qStart : ℕ) (q : (BhG S ℓ).Domain) : Prop :=
  (BitCodec.encode q).length ≤ n + 16 ∧
  (match q with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n | _ => True) ∧
  (match q with | .inr ⟨i, _⟩ => i < qStart | _ => True)

private theorem hop1TgtOK_dl {S : Setup} {ℓ n qStart : ℕ} (idx : ℕ) (hIdxLt : idx < qStart)
    (bP : Bool) (c c' : Bytes)
    (hBase : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hc' : c'.length ≤ c.length + 1) :
    Hop1TgtOK S ℓ n qStart (.inr (idx, .inl (.inl (.inr (boolToParty bP, c'))))) := by
  refine ⟨?_, trivial, hIdxLt⟩
  have hlen := encode_sm_dl_len (S := S) (St := GhostState Bytes) (ℓ := ℓ) idx (boolToParty bP) c'
  rw [hlen]; omega

private theorem hop1TgtOK_ij {S : Setup} {ℓ n qStart : ℕ} (idx : ℕ) (hIdxLt : idx < qStart)
    (bP : Bool) (c c' : Bytes)
    (hBase : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n)
    (hc' : c'.length ≤ c.length + 1) :
    Hop1TgtOK S ℓ n qStart (.inr (idx, .inl (.inr (boolToParty bP, c')))) := by
  refine ⟨?_, trivial, hIdxLt⟩
  have hlen := encode_sm_ij_len (S := S) (St := GhostState Bytes) (ℓ := ℓ) idx (boolToParty bP) c'
  rw [hlen]; omega

private theorem allQueriesP_hop1_dl {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2eBhAdapterIface S ℓ).dom .dl))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (hIdx : (e.eval ρ).1 = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hc' : (e.eval ρ).2.2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .dl e).eval ρ) :=
  allQueriesP_comp_query
    (q := .inr (idx, .inl (.inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2)))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    (hop1TgtOK_dl idx hIdxLt (e.eval ρ).2.1 c (e.eval ρ).2.2 hBase hc')

private theorem allQueriesP_hop1_ij {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2eBhAdapterIface S ℓ).dom .ij))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (hIdx : (e.eval ρ).1 = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n)
    (hc' : (e.eval ρ).2.2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .ij e).eval ρ) :=
  allQueriesP_comp_query
    (q := .inr (idx, .inl (.inr (boolToParty (e.eval ρ).2.1, (e.eval ρ).2.2))))
    (by dsimp only [e2eBhAdapterIface, e2eAdapterIface]; rw [hIdx])
    (hop1TgtOK_ij idx hIdxLt (e.eval ρ).2.1 c (e.eval ρ).2.2 hBase hc')

private theorem allQueriesP_hop1_dl_pair {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e1 : Expr (e2eAdapterOps ℓ decT encT) Γ .nat)
    (e2 : Expr (e2eAdapterOps ℓ decT encT) Γ (.prod .bool (B (ℓ := ℓ) 32)))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (hIdx : e1.eval ρ = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hc' : (e2.eval ρ).2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .dl (.pair e1 e2)).eval ρ) :=
  allQueriesP_hop1_dl (.pair e1 e2) ρ idx hIdxLt c hIdx hBase hc'

private theorem allQueriesP_hop1_ij_pair {S : Setup} {ℓ n qStart : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e1 : Expr (e2eAdapterOps ℓ decT encT) Γ .nat)
    (e2 : Expr (e2eAdapterOps ℓ decT encT) Γ (.prod .bool (B (ℓ := ℓ) 32)))
    (ρ : Env Γ) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (hIdx : e1.eval ρ = idx)
    (hBase : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n)
    (hc' : (e2.eval ρ).2.length ≤ c.length + 1) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliQuery (S := S) (ℓ := ℓ) .ij (.pair e1 e2)).eval ρ) :=
  allQueriesP_hop1_ij (.pair e1 e2) ρ idx hIdxLt c hIdx hBase hc'

private theorem splitWhisperWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ} {body : Bytes}
    (h : (adapterPureOp .splitWhisperWire e).eval ρ = some body) :
    body.length ≤ (e.eval ρ).length :=
  splitWhisperWire_len_le ℓ (e.eval ρ) body h

private theorem parsePreKeyWire_expr_len_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (B 32)} {ρ : Env Γ} {parsed : _}
    (h : (adapterPureOp .parsePreKeyWire e).eval ρ = some parsed) :
    parsed.2.2.length ≤ (e.eval ρ).length :=
  parsePreKeyWire_inner_len_le ℓ (e.eval ρ) (hv := rfl) h

private theorem cliAdapterDlArm_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (p : Party) (c : Bytes)
    (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseDl : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliAdapterDlArm S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool p, c)
          (.cons (.inl (partyToBool p, c))
            (.cons (.inr (.inl (partyToBool p, c)))
              (.cons (idx, .inr (.inr (.inl (partyToBool p, c))))
                (.cons s (.cons qVal .nil))))))) := by
  unfold cliAdapterDlArm
  e2e_allq_walk
  all_goals
    first
    | refine allQueriesP_comp_bind
        (allQueriesP_hop1_ij_pair _ _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v4, Expr.v5, Expr.v6, Env.get])
          hBaseIj ?_)
        (fun _ => allQueriesP_comp_ret _ _)
    | refine allQueriesP_comp_bind
        (allQueriesP_hop1_dl_pair _ _ _ idx hIdxLt c
          (by simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Env.get])
          hBaseDl ?_)
        (fun _ => allQueriesP_comp_ret _ _)
  all_goals
    try
      have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
      simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hsw
    try
      have hppk := parsePreKeyWire_expr_len_le (by with_reducible assumption)
      simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hppk
    simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4,
      adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, Env.get]
    first
    | omega
    | exact (wrapWhisperWire_len_le ℓ _).trans (by omega)

private theorem cliAdapterIjArm_hop1TgtOK_bob {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliAdapterIjArm S ℓ x25519DecT x25519EncT).eval
        (.cons (true, c) (.cons (.inl (true, c)) (.cons (.inr (.inl (true, c)))
          (.cons (.inr (.inr (.inl (true, c))))
            (.cons (idx, .inr (.inr (.inr (.inl (true, c)))))
              (.cons s (.cons qVal .nil)))))))) := by
  unfold cliAdapterIjArm
  rw [Comp.eval]
  dsimp only [Expr.eval, Expr.v0, env_get_zero]
  simp only [↓reduceIte]
  e2e_allq_walk
  all_goals
    refine allQueriesP_comp_bind
      (allQueriesP_hop1_ij_pair _ _ _ idx hIdxLt c ?_ hBaseIj ?_)
      (fun _ => allQueriesP_comp_ret _ _)
    · simp only [Expr.eval, Expr.v4, Expr.v5, Expr.v6, Env.get]
    · try (have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
           simp only [Expr.eval, Env.get] at hsw)
      simp only [Expr.eval, Expr.v1, Expr.v2,
        adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, Env.get]
      first | omega | exact (wrapWhisperWire_len_le ℓ _).trans (by omega)

private theorem cliAdapterIjArm_hop1TgtOK_alice {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (c : Bytes)
    (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliAdapterIjArm S ℓ x25519DecT x25519EncT).eval
        (.cons (false, c) (.cons (.inl (false, c)) (.cons (.inr (.inl (false, c)))
          (.cons (.inr (.inr (.inl (false, c))))
            (.cons (idx, .inr (.inr (.inr (.inl (false, c)))))
              (.cons s (.cons qVal .nil)))))))) := by
  unfold cliAdapterIjArm
  rw [Comp.eval]
  dsimp only [Expr.eval, Expr.v0, env_get_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  e2e_allq_walk
  all_goals
    refine allQueriesP_comp_bind
      (allQueriesP_hop1_ij_pair _ _ _ idx hIdxLt c ?_ hBaseIj ?_)
      (fun _ => allQueriesP_comp_ret _ _)
    · simp only [Expr.eval, Expr.v5, Expr.v6, Env.get]
    · try (have hsw := splitWhisperWire_expr_len_le (by with_reducible assumption)
           simp only [Expr.eval, Env.get] at hsw)
      simp only [Expr.eval, Expr.v1, Expr.v2,
        adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim, Env.get]
      first | omega | exact (wrapWhisperWire_len_le ℓ _).trans (by omega)

private theorem cliAdapterIjArm_hop1TgtOK {S : Setup} {ℓ n qStart : ℕ}
    (s : (cliAdapterStateTy S ℓ).denote) (idx : ℕ) (hIdxLt : idx < qStart) (p : Party) (c : Bytes)
    (qVal : (e2eBhAdapterCodec S ℓ).Q.denote)
    (hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliAdapterIjArm S ℓ x25519DecT x25519EncT).eval
        (.cons (partyToBool p, c)
          (.cons (.inl (partyToBool p, c))
            (.cons (.inr (.inl (partyToBool p, c)))
              (.cons (.inr (.inr (.inl (partyToBool p, c))))
                (.cons (idx, .inr (.inr (.inr (.inl (partyToBool p, c)))))
                  (.cons s (.cons qVal .nil)))))))) := by
  cases p
  · exact cliAdapterIjArm_hop1TgtOK_alice s idx hIdxLt c qVal hBaseIj
  · exact cliAdapterIjArm_hop1TgtOK_bob s idx hIdxLt c qVal hBaseIj

set_option linter.unusedSimpArgs false in
private theorem cliAdapterHop1Handle_allQueriesP {S : Setup} {ℓ n : ℕ} (b : QueryBudget)
    (qStart : ℕ) (s : (cliAdapterStateTy S ℓ).denote) (t : (BhCliG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ n) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart)
      ((cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT).eval
        (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))) := by
  unfold cliAdapterHop1Handle
  rcases t with (kq | cq) | ⟨idx, (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
  · have hkq : (BitCodec.encode kq).length ≤ n := by
      change (false :: false :: BitCodec.encode kq).length ≤ n at ht
      simp only [List.length_cons] at ht; omega
    refine allQueriesP_comp_caseSum_inl (x := .inl (keyIndQenc kq)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1 cliQuery
    refine allQueriesP_comp_caseSum_inl (x := keyIndQenc kq) rfl ?_
    refine allQueriesP_comp_ite
      (fun _ => allQueriesP_comp_bind
        (allQueriesP_comp_query (q := .inl (.inl kq))
          (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get, keyIndQdec_keyIndQenc])
          ⟨by omega, hkq, trivial⟩)
        fun _ => allQueriesP_comp_ret _ _)
      (fun _ => allQueriesP_comp_bind
        (allQueriesP_comp_query (q := .inl (.inl kq))
          (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Env.get, keyIndQdec_keyIndQenc])
          ⟨by omega, hkq, trivial⟩)
        fun _ => allQueriesP_comp_ret _ _)
  · cases cq with | startDR sid =>
    refine allQueriesP_comp_caseSum_inl (x := .inr (sidV sid)) rfl ?_
    unfold cliAdapterKiOrCtlArmHop1 cliQuery
    refine allQueriesP_comp_caseSum_inr (y := sidV sid) rfl ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inl (.inr (.startDR sid)))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
          Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart,
          Expr.eval, Expr.v0, Env.get, sidOfV_sidV])
        ⟨by omega, trivial, trivial⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
          fun _ _ => allQueriesP_comp_ret _ _
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inl (partyToBool p, m, r))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatch
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, m, r)) rfl ?_
    unfold cliAdapterTrArm cliQuery
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inl (.inl (p, m, r))))))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v2, Env.get, boolToParty_partyToBool])
        ⟨by omega, trivial, hIdxLt⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_ret _ _
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inl (partyToBool p, m0, m1, r)))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatch
    refine allQueriesP_comp_caseSum_inr (y := .inl (partyToBool p, m0, m1, r)) rfl ?_
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, m0, m1, r)) rfl ?_
    unfold cliAdapterChArm cliQuery
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inr (idx, .inl (.inl (.inl (.inr (p, m0, m1, r))))))
        (by simp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v1, Expr.v3, Env.get, boolToParty_partyToBool])
        ⟨by omega, trivial, hIdxLt⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_ret _ _
  · have hdl_in := encode_sm_dl_len (S := S) (St := CryptoVerification.E2E.BinState) (ℓ := ℓ) idx p c
    have hBaseDl : 1 + (BitCodec.encode idx).length + 3 + 1 + (9 * c.length + 1) ≤ n + 1 := by omega
    have hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n := by omega
    refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inl (partyToBool p, c))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatch
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inl (partyToBool p, c))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inl (partyToBool p, c)) rfl ?_
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, c)) rfl ?_
    exact cliAdapterDlArm_hop1TgtOK s idx hIdxLt p c _ hBaseDl hBaseIj
  · have hij_in := encode_sm_ij_len (S := S) (St := CryptoVerification.E2E.BinState) (ℓ := ℓ) idx p c
    have hBaseIj : 1 + (BitCodec.encode idx).length + 2 + 1 + (9 * c.length + 1) ≤ n := by omega
    refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inr (.inl (partyToBool p, c)))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatch
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inr (.inl (partyToBool p, c)))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inl (partyToBool p, c))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inl (partyToBool p, c)) rfl ?_
    refine allQueriesP_comp_caseSum_inl (x := (partyToBool p, c)) rfl ?_
    exact cliAdapterIjArm_hop1TgtOK s idx hIdxLt p c _ hBaseIj
  · refine allQueriesP_comp_caseSum_inr (y := (idx, .inr (.inr (.inr (.inr (partyToBool p)))))) rfl ?_
    refine allQueriesP_comp_ite (fun hLt => ?_) (fun _ => allQueriesP_comp_ret _ _)
    have hIdxLt : idx < qStart := of_decide_eq_true hLt
    unfold cliAdapterSmDispatch
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inr (.inr (partyToBool p)))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inr (.inr (partyToBool p))) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := .inr (partyToBool p)) rfl ?_
    refine allQueriesP_comp_caseSum_inr (y := partyToBool p) rfl ?_
    unfold adapterCrArm
    refine allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _) fun _ _ => ?_
    refine allQueriesP_comp_bind
      (allQueriesP_comp_query (q := .inr (idx, .inr p))
        (by simp only [e2eAdapterIface, Expr.eval, Expr.v1, Expr.v5, Env.get, boolToParty_partyToBool])
        ⟨by omega, trivial, hIdxLt⟩)
      fun _ => allQueriesP_comp_caseOpt (allQueriesP_comp_ret _ _)
        fun _ _ => allQueriesP_comp_ret _ _

private theorem cliDslBA_hop1_tgtOK (S : Setup) (ℓ n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesP (G := BhG S ℓ) (Hop1TgtOK S ℓ n qStart) (cliDslBA_hop1 S ℓ b qStart A) := by
  unfold cliDslBA_hop1
  rw [cliAdapterHop1Atomic_eval_eq]
  unfold CostedReduction.eval
  dsimp only [cliAdapterHop1Prog, cliToModelAdapterProg, Comp.eval]
  rw [pure_bind]
  refine allQueriesP_bind (allQueriesP_simulateQ_stateT ?_ ?_ hfit _) fun _ =>
    allQueriesP_pure _ _
  · intro u s
    exact allQueriesP_bind (allQueriesP_query_inl _ u) fun _ => allQueriesP_pure _ _
  · intro t s ht
    exact allQueriesP_bind (cliAdapterHop1Handle_allQueriesP b qStart s t ht) fun _ =>
      allQueriesP_pure _ _

/-- Every `.sm (i, sq)` query along `oa` has `i < bound`. -/
@[expose] def AllSmIdxLt (S : Setup) (ℓ bound : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + BhG S ℓ) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr (.inl _) => ∀ u, r u
      | .inr (.inr ⟨i, _⟩) => i < bound ∧ ∀ u, r u)
    oa

/-- Unconditional query-fit, `.ki` query-fit, and `AllSmIdxLt` for `cliDslBA_hop1`. -/
theorem cliDslBA_hop1_allQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hfit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1 S ℓ b qStart A) ∧
      AllKiQueriesFit S (fun q => match q with | .inl (.inl kq) => some kq | _ => none) n
        (cliDslBA_hop1 S ℓ b qStart A) ∧
      AllSmIdxLt S ℓ qStart (cliDslBA_hop1 S ℓ b qStart A) := by
  have hOK := cliDslBA_hop1_tgtOK S ℓ n b qStart A hfit
  have hIO : n + 16 ≤ sessionIOBound ℓ qep n := by
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  refine ⟨allQueriesP_mono (fun _ h => h.1.trans hIO) hOK,
    allQueriesP_mono
      (fun q h => by rcases q with (kq | _) | _ <;> [exact h.2.1; trivial; trivial]) hOK,
    ?_⟩
  suffices hSm : AllQueriesP (G := BhG S ℓ)
      (fun q => match q with | .inr ⟨i, _⟩ => i < qStart | _ => True)
      (cliDslBA_hop1 S ℓ b qStart A) by
    generalize cliDslBA_hop1 S ℓ b qStart A = oa at hSm
    induction oa using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind q mx ih =>
      rcases q with _ | (_ | ⟨i, sq⟩)
      · exact fun v => ih v (hSm v)
      · exact fun v => ih v (hSm.2 v)
      · exact ⟨hSm.1, fun v => ih v (hSm.2 v)⟩
  exact allQueriesP_mono (fun _ h => h.2.2) hOK

end QueryBoundsAndFit

/-! ## 6. Exact `cliE2EExpWithKiCoinLogged` Coupling & `cliDslRawClause1_elf_hop1` -/

section ExperimentCoupling

private theorem mem_support_map_hop1 {α β : Type} {f : α → β} {oa : ProbComp α} {y : β} :
    y ∈ support (f <$> oa) ↔ ∃ x ∈ support oa, f x = y := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, eq_comm]

private def initSidToSum? {S : Setup} : SessionId S →
    Option ((Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk))
  | .sendOPK u i => some (.inl (u, i))
  | .sendNoOPK u i => some (.inr (u, i))
  | _ => none

private theorem initSidToSum?_inj {S : Setup} {s₁ s₂ : SessionId S}
    {x : (Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk)}
    (h₁ : initSidToSum? s₁ = some x) (h₂ : initSidToSum? s₂ = some x) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [initSidToSum?] at h₁ h₂
  · rcases h₁ with rfl; rcases h₂ with ⟨rfl, rfl⟩; rfl
  · rcases h₁ with rfl; cases h₂
  · rcases h₁ with rfl; cases h₂
  · rcases h₁ with rfl; rcases h₂ with ⟨rfl, rfl⟩; rfl

private structure MirrorKiInv {S : Setup} (d : ModelDriverBase S) (st : KeyIndState S) : Prop where
  prins_nodup : (d.prins.map Prod.fst).Nodup
  prins_sub : ∀ u ∈ d.prins.map Prod.fst, u.val ∈ st.principals.map Prod.fst
  bundles_nodup : (d.bundles.map Prod.fst).Nodup
  bundles_sub : ∀ x ∈ d.bundles.map Prod.fst, (x.1.val, x.2.val) ∈ st.spkBundles.map Prod.fst
  opks_nodup : (d.opks.map Prod.fst).Nodup
  opks_sub : ∀ x ∈ d.opks.map Prod.fst,
    (x.1.val, x.2.1.val, x.2.2.val) ∈ st.opkEntries.map Prod.fst
  sends_nodup : (d.sends.filterMap (fun x => initSidToSum? x.1)).Nodup
  sends_sub : ∀ x ∈ d.sends,
    (initSidToSum? x.1).isSome = true ∧
      x.1 ∈ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid

private theorem mirrorKiInv_empty {S : Setup} (st : KeyIndState S) :
    MirrorKiInv ({} : ModelDriverBase S) st :=
  ⟨List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h),
    List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩

private theorem mirrorKiInv_mono {S : Setup} {d : ModelDriverBase S}
    {st st' : KeyIndState S} (h : MirrorKiInv d st)
    (hm : st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
      st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
      st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
      st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
        st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) :
    MirrorKiInv d st' :=
  ⟨h.prins_nodup, fun u hu => hm.1 (h.prins_sub u hu),
    h.bundles_nodup, fun x hx => hm.2.1 (h.bundles_sub x hx),
    h.opks_nodup, fun x hx => hm.2.2.1 (h.opks_sub x hx),
    h.sends_nodup, fun x hx => ⟨(h.sends_sub x hx).1, hm.2.2.2 (h.sends_sub x hx).2⟩⟩

private theorem mirrorKiInv_bhBaseMirror {S : Setup}
    {ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) {d : ModelDriverBase S} {st st' : KeyIndState S}
    (hInv : MirrorKiInv d st) (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hStep : (kr, st') ∈ support ((ki kq).run st)) :
    MirrorKiInv (bhBaseMirror d kq kr) st' := by
  have hMono := mirrorKiInv_mono hInv (hKi.mono kq st kr st' hStep)
  have mkSend : ∀ {sid : SessionId S} {x} {e} (hSum : initSidToSum? sid = some x)
      (hNot : sid ∉ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid)
      (hIn : sid ∈ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid),
      MirrorKiInv { d with sends := (sid, e) :: d.sends } st' := fun hSum hNot hIn =>
    { hMono with
      sends_nodup := by
        simp only [List.filterMap_cons, hSum]
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, hInv.sends_nodup⟩
        rcases List.mem_filterMap.mp hmem with ⟨y, hy, hySum⟩
        exact hNot (initSidToSum?_inj hySum hSum ▸ (hInv.sends_sub y hy).2)
      sends_sub := fun y hy => (List.mem_cons.mp hy).elim
        (fun h => h ▸ ⟨by simp [hSum], hIn⟩) (hMono.sends_sub y) }
  rcases kq with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, bnd⟩ | ⟨u, i, bnd⟩ |
      ⟨k, j, o, hdr⟩ | ⟨k, j, l, hdr⟩ | sid | secrets | _ | sid | sk | ⟨u, j⟩
  · cases kr with
    | initPrinResp ikPk sPk =>
      obtain ⟨hNot, hIn⟩ := hKi.initPrin_fresh u st ikPk sPk st' hStep
      exact { hMono with
        prins_nodup := List.nodup_cons.mpr ⟨fun hu => hNot (hInv.prins_sub u hu), hInv.prins_nodup⟩
        prins_sub := fun u' hu' => (List.mem_cons.mp hu').elim (· ▸ hIn) (hMono.prins_sub u') }
    | _ => exact hMono
  · exact hMono
  · cases kr with
    | bundleResp bnd =>
      obtain ⟨hNot, hIn⟩ := hKi.genSPK_fresh u j st bnd st' hStep
      exact { hMono with
        bundles_nodup := List.nodup_cons.mpr
          ⟨fun hx => hNot (hInv.bundles_sub (u, j) hx), hInv.bundles_nodup⟩
        bundles_sub := fun x hx => (List.mem_cons.mp hx).elim (· ▸ hIn) (hMono.bundles_sub x) }
    | _ => exact hMono
  · cases kr with
    | pkResp pk =>
      obtain ⟨hNot, hIn⟩ := hKi.genOPK_fresh u j o st pk st' hStep
      exact { hMono with
        opks_nodup := List.nodup_cons.mpr
          ⟨fun hx => hNot (hInv.opks_sub (u, j, o) hx), hInv.opks_nodup⟩
        opks_sub := fun x hx => (List.mem_cons.mp hx).elim (· ▸ hIn) (hMono.opks_sub x) }
    | _ => exact hMono
  · cases kr with
    | hdrResp hdr =>
      obtain ⟨hNot, hIn⟩ := hKi.initiateOPK_fresh u i bnd st hdr st' hStep
      exact mkSend (rfl : initSidToSum? (.sendOPK u i) = some (.inl (u, i))) hNot hIn
    | _ => exact hMono
  · cases kr with
    | hdrResp hdr =>
      obtain ⟨hNot, hIn⟩ := hKi.initiateNoOPK_fresh u i bnd st hdr st' hStep
      exact mkSend (rfl : initSidToSum? (.sendNoOPK u i) = some (.inr (u, i))) hNot hIn
    | _ => exact hMono
  all_goals exact hMono

private theorem nodup_length_le_card {α : Type} [DecidableEq α] [Fintype α]
    {l : List α} (h : l.Nodup) : l.length ≤ Fintype.card α := by
  rw [← List.toFinset_card_of_nodup h]
  exact Finset.card_le_univ l.toFinset

private theorem length_filterMap_of_all_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome = true) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: as, hall => by
    have ha := hall a List.mem_cons_self
    cases hf : f a with
    | none => rw [hf] at ha; cases ha
    | some _ =>
      simp only [List.filterMap_cons, hf, List.length_cons]
      exact congrArg Nat.succ
        (length_filterMap_of_all_isSome f as fun x hx => hall x (List.mem_cons_of_mem a hx))

private theorem mirrorKiInv_lengths_le {S : Setup} {d : ModelDriverBase S} {st : KeyIndState S}
    (h : MirrorKiInv d st) :
    d.prins.length ≤ S.N_id ∧ d.bundles.length ≤ S.N_spk_tot ∧
      d.opks.length ≤ S.N_opk_tot ∧ d.sends.length ≤ S.N_send_tot := by
  refine ⟨by simpa using nodup_length_le_card h.prins_nodup,
    by simpa [Setup.N_spk_tot] using nodup_length_le_card h.bundles_nodup,
    by simpa [Setup.N_opk_tot, Setup.N_spk_tot, Nat.mul_assoc] using nodup_length_le_card h.opks_nodup,
    ?_⟩
  have hlen := nodup_length_le_card h.sends_nodup
  rw [length_filterMap_of_all_isSome _ d.sends (fun x hx => (h.sends_sub x hx).1)] at hlen
  simpa [Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot] using hlen

private theorem eval_stepBaseMirrorHop1Expr_lossless {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT)
    (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d)
    (hOut : DrvMirrorBounded (S := S) (ℓ := ℓ) b
      (drvMirrorToV (ℓ := ℓ)
        (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))))) :
    (stepBaseMirrorHop1Expr S b drv kq kr).eval ρ =
      (stepBaseMirrorExpr drv kq kr).eval ρ := by
  unfold stepBaseMirrorHop1Expr stepBaseMirrorExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    env_get_zero, env_get_succ]
  rw [hdrv]
  rcases hkq : kq.eval ρ with
      u | (u | (⟨u, j⟩ | (⟨u, j, o⟩ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | rest)))))
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at hOut; exact congrArg (·, _) (List.take_of_length_le hOut.1)
  · rfl
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at hOut
    dsimp only [keyIndQdec, keyIndRdec, bhBaseMirror, drvMirrorToV, DrvMirrorBounded] at hOut ⊢
    rw [List.take_of_length_le (by simpa only [List.length_cons] using hOut.2.1)]
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at hOut
    dsimp only [keyIndQdec, keyIndRdec, bhBaseMirror, drvMirrorToV, DrvMirrorBounded] at hOut ⊢
    rw [List.take_of_length_le hOut.2.2.1]
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at hOut
    dsimp only [keyIndQdec, keyIndRdec, bhBaseMirror, drvMirrorToV, DrvMirrorBounded,
      List.map_cons, sendEntryToV] at hOut ⊢
    rw [List.take_of_length_le (by simpa [List.length_cons, List.length_map] using hOut.2.2.2)]
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at hOut
    dsimp only [keyIndQdec, keyIndRdec, bhBaseMirror, drvMirrorToV, DrvMirrorBounded,
      List.map_cons, sendEntryToV] at hOut ⊢
    rw [List.take_of_length_le (by simpa [List.length_cons, List.length_map] using hOut.2.2.2)]
  · rcases rest with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl

private theorem eval_guardPromoteHop1Expr_eq {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S))
    (ρ : Env Γ) (hBnd : DrvMirrorBounded b (drv.eval ρ)) :
    (guardPromoteHop1Expr S b drv sid).eval ρ = (guardPromoteExpr drv sid).eval ρ := by
  have hN : (drv.eval ρ).1.length ≤ S.N_id ∧ (drv.eval ρ).2.1.length ≤ S.N_spk_tot ∧
      (drv.eval ρ).2.2.1.length ≤ S.N_opk_tot ∧ (drv.eval ρ).2.2.2.length ≤ S.N_send_tot :=
    ⟨hBnd.1.trans (Nat.min_le_right _ _), hBnd.2.1.trans (Nat.min_le_right _ _),
     hBnd.2.2.1.trans (Nat.min_le_right _ _), hBnd.2.2.2.trans (Nat.min_le_right _ _)⟩
  unfold guardPromoteHop1Expr guardPromoteExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
  rw [List.take_of_length_le hBnd.2.2.2, List.take_of_length_le hN.2.2.2]
  cases List.find? _ (drv.eval ρ).2.2.2 with
  | none => rfl
  | some sbh =>
    dsimp only [Expr.eval, env_get_zero, env_get_succ]
    rw [List.take_of_length_le hBnd.2.1, List.take_of_length_le hN.2.1]
    cases List.find? _ (drv.eval ρ).2.1 with
    | none => rfl
    | some ujSpk =>
      simp only [List.take_of_length_le hBnd.1, List.take_of_length_le hN.1]
      cases sbh.2.1.2.2.2.2.1 with
      | none => rfl
      | some opkP =>
        simp only [List.take_of_length_le hBnd.2.2.1, List.take_of_length_le hN.2.2.1]

private abbrev LogDrvState (S : Setup) (ℓ : ℕ) : Type :=
  BHE2EDrvState S ℓ × List (BitVec 512)

private def logDrvImpl {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (LogDrvState S ℓ) ProbComp) := fun q =>
  StateT.mk fun s =>
    (fun x => (x.1.1, (x.1.2, s.2 ++ x.2))) <$>
      WriterT.run ((cliE2EDrvImplWithCoinLogged P ki C K qep decT encT q).run s.1)

private theorem run_coinLogged_eq_logDrvImpl {S : Setup} {ℓ : ℕ} {Pt α : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$>
        WriterT.run ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) oa).run σ) =
      (simulateQ (logDrvImpl P ki C K qep decT encT) oa).run (σ, log) := by
  induction oa using OracleComp.inductionOn generalizing σ log with
  | pure _ => simp [StateT.run_pure, List.empty_eq]
  | query_bind q k ih =>
    have hqRun : (logDrvImpl P ki C K qep decT encT q).run (σ, log) =
        (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$>
          WriterT.run ((cliE2EDrvImplWithCoinLogged P ki C K qep decT encT q).run σ) := by
      simp [logDrvImpl, StateT.run_mk, map_eq_bind_pure_comp]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, StateT.run_bind, WriterT.run_bind, hqRun, map_eq_bind_pure_comp,
      Function.comp_def, id_eq, bind_assoc, pure_bind]
    refine bind_congr fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, List.append_assoc] using
      ih a.1.1 a.1.2 (log ++ a.2)

private theorem run_liftM_prob_hop1 {α : Type} (c : ProbComp α) :
    WriterT.run (liftM c : Computational.Proofs.E2E.Dsl.CliAdapterCosted.CoinLogM α) =
      (fun a => (a, ([] : List (BitVec 512)))) <$> c :=
  rfl

private theorem logDrvImpl_unif {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (u : ℕ) (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (logDrvImpl P ki C K qep decT encT (.inl u)).run (σ, log) =
      ((query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= fun r =>
        pure (r, (σ, log))) := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  change (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$>
      WriterT.run
        ((StateT.lift (liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1))))).run σ) = _
  simp only [StateT.run_lift, WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hop1,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq,
    List.append_nil]

set_option linter.unusedSimpArgs false in
private theorem logDrvImpl_ki {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (kq : KeyIndQuery S) (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (logDrvImpl P ki C K qep decT encT (.inr (.inl (.inl kq)))).run (σ, log) =
      if !bhDrvKiQueryOk P σ.toModelDriverBase kq then
        pure (.noneResp, (σ, log))
      else if bhKiRefusedByInstMeta σ.instMeta kq then
        pure (.noneResp, (σ, log))
      else
        (fun p => (p.1, (bhE2EMirror { σ with st := p.2 } kq p.1, log))) <$> ((ki kq).run σ.st) := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  dsimp only [StateT.run_mk]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h1 : (!bhDrvKiQueryOk P σ.toModelDriverBase kq)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : bhKiRefusedByInstMeta σ.instMeta kq = true
    · simp only [h2, ↓reduceIte, StateT.run_pure, WriterT.run_pure, map_pure, List.empty_eq,
        List.append_nil]
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hop1,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq,
        List.append_nil]
  · simp only [↓reduceIte, StateT.run_pure, WriterT.run_pure, map_pure, List.empty_eq,
      List.append_nil]

private theorem logDrvImpl_ctl {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (sid : SessionId S) (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (logDrvImpl P ki C K qep decT encT (.inr (.inl (.inr (.startDR sid))))).run (σ, log) =
      (fun p => (p.1, (p.2, log))) <$> compositionLocalStart ki C K (some σ.b) σ sid := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  dsimp only [StateT.run_mk]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
    WriterT.run_bind, WriterT.run_pure, run_liftM_prob_hop1, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]

private theorem logDrvImpl_sm_out_of_range {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} {log : List (BitVec 512)} {idx : ℕ}
    (hNone : σ.insts[idx]? = none)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (logDrvImpl P ki C K qep decT encT (.inr (.inr ⟨idx, sq⟩))).run (σ, log) =
      pure (bhUnpackSmResp sq (none, none, none), (σ, log)) := by
  unfold logDrvImpl cliE2EDrvImplWithCoinLogged
  dsimp only [StateT.run_mk]
  have hStep : WriterT.run
      (Computational.Proofs.E2E.Dsl.CliAdapterCosted.bhE2EStepLocalSmCoinLogged
        C K qep decT encT σ idx sq) =
      pure (((none, none, none), σ), ([] : List (BitVec 512))) := by
    unfold Computational.Proofs.E2E.Dsl.CliAdapterCosted.bhE2EStepLocalSmCoinLogged
    by_cases hcl : (!bhE2EDrvInstClean σ idx) = true
    · simp [hcl, List.empty_eq]
    · simp [hcl, hNone, List.empty_eq]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
    WriterT.run_bind, WriterT.run_pure, pure_bind, hStep, map_pure, List.append_nil, List.empty_eq]

private def SmOor {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (s : (cliAdapterStateTy S ℓ).denote) (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512))
    {Γ : List (Ty (e2eSig ℓ))}
    (c : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))) (ρ : Env Γ) : Prop :=
  (simulateQ (logDrvImpl P ki C K qep decT encT) (c.eval ρ)).run (σ, log) =
    pure (((Sum.inr (none, (none, none)) : (e2eBhAdapterCodec S ℓ).R.denote), s), (σ, log))

set_option linter.unusedSimpArgs false in
private theorem smDispatch_out_of_range_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s : (cliAdapterStateTy S ℓ).denote} {σ : BHE2EDrvState S ℓ} (log : List (BitVec 512))
    {idx : ℕ} (hsNone : s.1 idx = none) (hσNone : σ.insts[idx]? = none)
    (sq : (CryptoGames.SM.spec CryptoVerification.E2E.BinState (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (simulateQ (logDrvImpl P ki C K qep decT encT)
      ((cliAdapterSmDispatch S ℓ decT encT).eval
        (.cons (idx, smQenc sq) (.cons s (.cons (.inr (idx, smQenc sq)) .nil))))).run (σ, log) =
      pure (((Sum.inr (none, (none, none)) : (e2eBhAdapterCodec S ℓ).R.denote), s), (σ, log)) := by
  have oor_ret : ∀ {Γ} {e : Expr _ Γ (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
      {ρ : Env Γ},
      e.eval ρ = ((Sum.inr (none, (none, none)) : (e2eBhAdapterCodec S ℓ).R.denote), s) →
      SmOor P ki C K qep decT encT s σ log (.ret e) ρ :=
    fun he => by simp only [SmOor, Comp.eval, he, simulateQ_pure, StateT.run_pure]
  have oor_ite : ∀ {Γ} {bE : Expr _ Γ .bool} {c1 c2} {ρ : Env Γ},
      SmOor P ki C K qep decT encT s σ log c1 ρ →
      SmOor P ki C K qep decT encT s σ log c2 ρ →
      SmOor P ki C K qep decT encT s σ log (.ite bE c1 c2) ρ := fun h1 h2 => by
    simp only [SmOor, Comp.eval]; split_ifs <;> assumption
  have oor_caseOpt : ∀ {Γ a} {e : Expr _ Γ (.opt a)} {n cS} {ρ : Env Γ},
      SmOor P ki C K qep decT encT s σ log n ρ →
      (∀ x, SmOor P ki C K qep decT encT s σ log cS (.cons x ρ)) →
      SmOor P ki C K qep decT encT s σ log (.caseOpt e n cS) ρ := by
    intro Γ a e n cS ρ hn hs
    simp only [SmOor, Comp.eval]; cases e.eval ρ with | none => exact hn | some x => exact hs x
  have oor_caseOpt_none : ∀ {Γ a} {e : Expr _ Γ (.opt a)} {n cS} {ρ : Env Γ},
      e.eval ρ = none → SmOor P ki C K qep decT encT s σ log n ρ →
      SmOor P ki C K qep decT encT s σ log (.caseOpt e n cS) ρ := fun he hn => by
    simp only [SmOor, Comp.eval, he]; exact hn
  have oor_bind_ret : ∀ {Γ a} {e : Expr _ Γ a} {k} {ρ : Env Γ},
      SmOor P ki C K qep decT encT s σ log k (.cons (e.eval ρ) ρ) →
      SmOor P ki C K qep decT encT s σ log (.bind (.ret e) k) ρ := fun hk => by
    simpa only [SmOor, Comp.eval, pure_bind] using hk
  have oor_bind_dl : ∀ {Γ} {qE : Expr _ Γ ((e2eBhAdapterIface S ℓ).dom .dl)} {k} {ρ : Env Γ},
      (qE.eval ρ).1 = idx → SmOor P ki C K qep decT encT s σ log k (.cons none ρ) →
      SmOor P ki C K qep decT encT s σ log (.bind (cliQuery .dl qE) k) ρ := by
    intro Γ qE k ρ hIdx hk
    simp only [SmOor, cliQuery, Comp.eval, e2eBhAdapterIface, e2eAdapterIface, bind_map_left,
      simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self,
      Function.comp_def, id_eq, StateT.run_bind]
    rw [hIdx, logDrvImpl_sm_out_of_range P ki C K qep decT encT hσNone]
    simpa only [SmOor, pure_bind, bhUnpackSmResp, Option.map] using hk
  have oor_bind_ij : ∀ {Γ} {qE : Expr _ Γ ((e2eBhAdapterIface S ℓ).dom .ij)} {k} {ρ : Env Γ},
      (qE.eval ρ).1 = idx → SmOor P ki C K qep decT encT s σ log k (.cons none ρ) →
      SmOor P ki C K qep decT encT s σ log (.bind (cliQuery .ij qE) k) ρ := by
    intro Γ qE k ρ hIdx hk
    simp only [SmOor, cliQuery, Comp.eval, e2eBhAdapterIface, e2eAdapterIface, bind_map_left,
      simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self,
      Function.comp_def, id_eq, StateT.run_bind]
    rw [hIdx, logDrvImpl_sm_out_of_range P ki C K qep decT encT hσNone]
    simpa only [SmOor, pure_bind, bhUnpackSmResp, Option.map] using hk
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
  · dsimp only [cliAdapterSmDispatch, smQenc, Comp.eval, Expr.eval, Expr.v0,
      env_get_zero, env_get_succ]
    change SmOor P ki C K qep decT encT s σ log _ _
    try unfold cliAdapterTrArm
    try unfold cliAdapterChArm
    try unfold cliAdapterDlArm
    try unfold cliAdapterIjArm
    try unfold adapterCrArm
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    repeat' first
      | intro _
      | ((with_reducible apply oor_ret);
          simp [Expr.eval, adapterNoneSmRespExpr, cliAliceUpdateStateExpr,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get])
      | with_reducible apply oor_ite
      | ((with_reducible apply oor_caseOpt_none);
          (simp only [Expr.eval, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get];
           exact hsNone))
      | with_reducible apply oor_caseOpt
      | with_reducible apply oor_bind_ret
      | ((with_reducible apply oor_bind_dl);
          (try simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
            Env.get]); rfl)
      | ((with_reducible apply oor_bind_ij);
          (try simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
            Env.get]); rfl)

private def SmPinv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (s : (cliAdapterStateTy S ℓ).denote) (σ : BHE2EDrvState S ℓ) (usedStart : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (c : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))) (ρ : Env Γ) : Prop :=
  ∀ (σ₀ : BHE2EDrvState S ℓ) (log₀ : List (BitVec 512)),
    σ₀.toModelDriverBase = σ.toModelDriverBase → σ₀.st = σ.st →
    σ₀.insts.length ≤ usedStart →
    ∀ o ∈ support ((simulateQ (logDrvImpl P ki C K qep decT encT) (c.eval ρ)).run (σ₀, log₀)),
      o.1.2.2.2 = s.2.2 ∧ o.2.1.toModelDriverBase = σ.toModelDriverBase ∧
        o.2.1.st = σ.st ∧ o.2.1.insts.length ≤ usedStart ∧
        (∀ j ≥ usedStart, o.1.2.1 j = none)

set_option linter.unusedSimpArgs false in
private theorem smDispatch_preserves_inv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives) (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s : (cliAdapterStateTy S ℓ).denote} {σ : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    {usedStart : ℕ} (hInsts : σ.insts.length ≤ usedStart)
    (hsNone : ∀ j ≥ usedStart, s.1 j = none)
    (idx : ℕ)
    (sq : (CryptoGames.SM.spec CryptoVerification.E2E.BinState (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote) × LogDrvState S ℓ}
    (hout : out ∈ support ((simulateQ (logDrvImpl P ki C K qep decT encT)
      ((cliAdapterSmDispatch S ℓ decT encT).eval
        (.cons (idx, smQenc sq) (.cons s (.cons (.inr (idx, smQenc sq)) .nil))))).run (σ, log))) :
    out.1.2.2.2 = s.2.2 ∧ out.2.1.toModelDriverBase = σ.toModelDriverBase ∧
      out.2.1.st = σ.st ∧ out.2.1.insts.length ≤ usedStart ∧
      (∀ j ≥ usedStart, out.1.2.1 j = none) := by
  have hSmLog : ∀ i' sq' σ₀ log₀ o',
      o' ∈ support ((logDrvImpl (ℓ := ℓ) P ki C K qep decT encT (.inr (.inr ⟨i', sq'⟩))).run
        (σ₀, log₀)) →
      o'.2.1.toModelDriverBase = σ₀.toModelDriverBase ∧ o'.2.1.st = σ₀.st ∧
        o'.2.1.insts.length = σ₀.insts.length := by
    intro i' sq' σ₀ log₀ o' ho
    unfold logDrvImpl cliE2EDrvImplWithCoinLogged at ho
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      StateT.run_pure, WriterT.run_bind, WriterT.run_pure, pure_bind, map_pure,
      mem_support_map_hop1, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
    rcases ho with ⟨_, ⟨⟨⟨⟨sr, σ_new⟩, σ₁⟩, w0⟩, h1, rfl⟩, rfl⟩
    rcases h1 with ⟨⟨⟨sr0, σ_new0⟩, w1⟩, hStep, hEq0⟩
    injection hEq0 with hP1 _; injection hP1 with hP2 _; injection hP2 with hsr hσn
    rw [← hsr, ← hσn] at hStep
    have hPure : ∀ {w2}, ((sr, σ_new), w2) ∈ support (WriterT.run
        (pure ((none, none, none), σ₀) : CoinLogM _)) →
        σ_new.toModelDriverBase = σ₀.toModelDriverBase ∧ σ_new.st = σ₀.st ∧
          σ_new.insts.length = σ₀.insts.length := by
      intro w2 hp
      simp only [WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      injection hp with hp1 _; injection hp1 with _ hσ; subst hσ; exact ⟨rfl, rfl, rfl⟩
    unfold bhE2EStepLocalSmCoinLogged at hStep
    by_cases hcl : (!bhE2EDrvInstClean σ₀ i') = true
    · simp only [hcl, ↓reduceIte] at hStep; exact hPure hStep
    · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hd : σ₀.insts[i']? with
      | none => rw [hd] at hStep; exact hPure hStep
      | some d =>
        rw [hd] at hStep
        cases him : σ₀.instMeta[i']? with
        | none => rw [him] at hStep; exact hPure hStep
        | some im =>
          rw [him] at hStep; dsimp only at hStep
          by_cases hc : (!im.bobAccepted && bhIsBobRecvSMQuery sq' && bhE2EInstIkACorr σ₀ d) = true
          · simp only [hc, ↓reduceIte, WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hStep
            injection hStep with hp1 _; injection hp1 with _ hσn; subst hσn; exact ⟨rfl, rfl, rfl⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hgs : d.gs with
            | none => rw [hgs] at hStep; exact hPure hStep
            | some gs =>
              rw [hgs] at hStep; dsimp only at hStep
              have hRun : ∀ q', ((sr, σ_new), w1) ∈ support (WriterT.run (do
                  let (r, gs') ← (CryptoVerification.E2E.oracleImplRM
                    (CryptoVerification.E2E.smSchemeCoinLogged
                      (sessionSchemeFixedSpk
                        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                        ℓ d.spkCoins)) (2 + 1) qep
                    (configRefuseEarlyBobCorr decT encT) q').run gs
                  let accepted := CryptoVerification.E2E.bhIsBobAcceptSMResp q' r
                  let im' := if !im.bobAccepted && accepted then
                      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ₀ d }
                    else im
                  return (bhPackSmResp q' r,
                    { σ₀ with insts := σ₀.insts.set i' { d with gs := some gs' },
                              instMeta := σ₀.instMeta.set i' im' }))) →
                  σ_new.toModelDriverBase = σ₀.toModelDriverBase ∧ σ_new.st = σ₀.st ∧
                    σ_new.insts.length = σ₀.insts.length := by
                intro q' hr
                simp only [WriterT.run_bind, WriterT.run_pure, map_pure, mem_support_bind_iff,
                  support_pure, Set.mem_singleton_iff] at hr
                rcases hr with ⟨⟨⟨_, _⟩, _⟩, -, hEq⟩
                injection hEq with hPair _; injection hPair with _ hσ₁; subst hσ₁
                exact ⟨rfl, rfl, List.length_set⟩
              rcases sq' with (((_ | _) | ⟨pD, cD⟩) | ⟨pI, cI⟩) | _
              · exact hRun _ hStep
              · exact hRun _ hStep
              · cases pD
                · dsimp only at hStep; split_ifs at hStep <;> [exact hPure hStep; exact hRun _ hStep]
                · dsimp only at hStep; split_ifs at hStep <;>
                    (cases hm : bhDecodePreKeyMsgE cD <;> rw [hm] at hStep)
                  · exact hPure hStep
                  · dsimp only at hStep; split_ifs at hStep <;> [exact hRun _ hStep; exact hPure hStep]
                  · exact hRun _ hStep
                  · dsimp only at hStep; split_ifs at hStep <;> [exact hRun _ hStep; exact hPure hStep]
              · cases pI
                · dsimp only at hStep; split_ifs at hStep <;> [exact hPure hStep; exact hRun _ hStep]
                · dsimp only at hStep; split_ifs at hStep
                  · exact hPure hStep
                  · cases hm : bhDecodePreKeyMsgE cI <;> rw [hm] at hStep
                    · exact hRun _ hStep
                    · dsimp only at hStep; split_ifs at hStep <;> [exact hRun _ hStep; exact hPure hStep]
              · exact hRun _ hStep
  have pinv_ret : ∀ {Γ} {e : Expr _ Γ (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
      {ρ : Env Γ},
      (e.eval ρ).2.2.2 = s.2.2 → (∀ j ≥ usedStart, (e.eval ρ).2.1 j = none) →
      SmPinv P ki C K qep decT encT s σ usedStart (.ret e) ρ := by
    intro Γ e ρ hd hs' σ₀ log₀ hb₀ hst₀ hi₀ o ho
    simp only [Comp.eval, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho; exact ⟨hd, hb₀, hst₀, hi₀, hs'⟩
  have pinv_ret_eq : ∀ {Γ} {e : Expr _ Γ (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
      {ρ : Env Γ}, (e.eval ρ).2 = s →
      SmPinv P ki C K qep decT encT s σ usedStart (.ret e) ρ :=
    fun hEq => pinv_ret (by rw [hEq]) (by rw [hEq]; exact hsNone)
  have pinv_ret_var : ∀ {Γ} {rE : Expr _ Γ (e2eBhAdapterCodec S ℓ).R}
      {v_s : Var Γ (cliAdapterStateTy S ℓ)} {ρ : Env Γ},
      ρ.get v_s = s → SmPinv P ki C K qep decT encT s σ usedStart (.ret (.pair rE (.var v_s))) ρ :=
    fun hsEq => pinv_ret_eq (by simp [Expr.eval, hsEq])
  have pinv_ret_alice : ∀ {Γ} {rE : Expr _ (.opt recvResultT :: Γ) (e2eBhAdapterCodec S ℓ).R}
      {v_s : Var Γ (cliAdapterStateTy S ℓ)} {v_i : Var Γ .nat} {ρ : Env Γ}
      (optRr : (Ty.opt recvResultT).denote),
      ρ.get v_s = s → ρ.get v_i = idx →
      SmPinv P ki C K qep decT encT s σ usedStart
        (.ret (.pair rE (cliAliceUpdateStateExpr (.succ v_s) (.succ v_i)))) (.cons optRr ρ) := by
    intro Γ rE v_s v_i ρ optRr hsEq hiEq
    rcases optRr with _ | (_ | _) <;>
      exact pinv_ret
        (by simp [cliAliceUpdateStateExpr, Expr.v0, Expr.eval, env_get_zero, env_get_succ, hsEq, hiEq])
        (fun j hj => by simp [cliAliceUpdateStateExpr, Expr.v0, Expr.eval, env_get_zero,
          env_get_succ, hsEq, hiEq, hsNone j hj])
  have pinv_ret_bob : ∀ {Γ} {rE : Expr _ (.opt recvResultT :: Γ) (e2eBhAdapterCodec S ℓ).R}
      {v_s : Var Γ (cliAdapterStateTy S ℓ)} {v_i : Var Γ .nat}
      {v_inst : Var Γ adapterInstMetaT} {v_reg : Var Γ U32} {ρ : Env Γ}
      (optRr : (Ty.opt recvResultT).denote),
      ρ.get v_s = s → ρ.get v_i = idx → s.1 idx = some (ρ.get v_inst) →
      SmPinv P ki C K qep decT encT s σ usedStart
        (.ret (.pair rE (cliBobUpdateStateExpr (.succ v_s) (.succ v_i) (.succ v_inst)
          (.succ v_reg)))) (.cons optRr ρ) := by
    intro Γ rE v_s v_i v_inst v_reg ρ optRr hsEq hiEq hSome
    have hlt : idx < usedStart := by
      by_contra hge; rw [hsNone idx (Nat.le_of_not_lt hge)] at hSome; nomatch hSome
    rcases optRr with _ | (_ | _)
    · exact pinv_ret_eq (by simp [cliBobUpdateStateExpr, Expr.v0, Expr.eval, env_get_zero, env_get_succ, hsEq, hiEq])
    · exact pinv_ret_eq (by simp [cliBobUpdateStateExpr, Expr.v0, Expr.eval, env_get_zero, env_get_succ, hsEq, hiEq])
    · exact pinv_ret
        (by simp [cliBobUpdateStateExpr, Expr.v0, Expr.eval, env_get_zero, env_get_succ, hsEq, hiEq])
        (fun j hj => by
          have hne : j ≠ idx := by omega
          simp [cliBobUpdateStateExpr, Expr.v0, Expr.eval, env_get_zero, env_get_succ, hsEq, hiEq,
            hne, hsNone j hj])
  have pinv_ite : ∀ {Γ} {bE : Expr _ Γ .bool} {c1 c2} {ρ : Env Γ},
      SmPinv P ki C K qep decT encT s σ usedStart c1 ρ →
      SmPinv P ki C K qep decT encT s σ usedStart c2 ρ →
      SmPinv P ki C K qep decT encT s σ usedStart (.ite bE c1 c2) ρ := by
    intro Γ bE c1 c2 ρ h1 h2 σ₀ log₀ hb₀ hst₀ hi₀ o ho
    simp only [Comp.eval] at ho; split_ifs at ho
    · exact h1 σ₀ log₀ hb₀ hst₀ hi₀ o ho
    · exact h2 σ₀ log₀ hb₀ hst₀ hi₀ o ho
  have pinv_caseOpt : ∀ {Γ a} {e : Expr _ Γ (.opt a)} {n cS} {ρ : Env Γ},
      SmPinv P ki C K qep decT encT s σ usedStart n ρ →
      (∀ x, e.eval ρ = some x → SmPinv P ki C K qep decT encT s σ usedStart cS (.cons x ρ)) →
      SmPinv P ki C K qep decT encT s σ usedStart (.caseOpt e n cS) ρ := by
    intro Γ a e n cS ρ hn hs σ₀ log₀ hb₀ hst₀ hi₀ o ho
    simp only [Comp.eval] at ho
    cases he : e.eval ρ with
    | none => rw [he] at ho; exact hn σ₀ log₀ hb₀ hst₀ hi₀ o ho
    | some x => rw [he] at ho; exact hs x he σ₀ log₀ hb₀ hst₀ hi₀ o ho
  have pinv_bind_ret : ∀ {Γ a} {e : Expr _ Γ a} {k} {ρ : Env Γ},
      SmPinv P ki C K qep decT encT s σ usedStart k (.cons (e.eval ρ) ρ) →
      SmPinv P ki C K qep decT encT s σ usedStart (.bind (.ret e) k) ρ := by
    intro Γ a e k ρ hk σ₀ log₀ hb₀ hst₀ hi₀ o ho
    simp only [Comp.eval, pure_bind] at ho; exact hk σ₀ log₀ hb₀ hst₀ hi₀ o ho
  have pinv_bind_sm : ∀ {Γ} (g : E2EAdapterTag) {qE : Expr _ Γ ((e2eBhAdapterIface S ℓ).dom g)}
      {k} {ρ : Env Γ},
      (g = .tr ∨ g = .ch ∨ g = .dl ∨ g = .ij ∨ g = .cr) →
      (∀ v, SmPinv P ki C K qep decT encT s σ usedStart k (.cons v ρ)) →
      SmPinv P ki C K qep decT encT s σ usedStart (.bind (.query g qE) k) ρ := by
    intro Γ g qE k ρ hg hk σ₀ log₀ hb₀ hst₀ hi₀ o ho
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, bind_map_left,
        simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self,
        StateT.run_bind, mem_support_bind_iff] at ho
      rcases ho with ⟨⟨u, σ₁, log₁⟩, hq, hcont⟩
      obtain ⟨hb1, hst1, hi1⟩ := hSmLog _ _ σ₀ log₀ (u, (σ₁, log₁)) hq
      dsimp only at hb1 hst1 hi1
      exact hk _ σ₁ log₁ (hb1.trans hb₀) (hst1.trans hst₀) (by omega) o hcont
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
  · dsimp only [cliAdapterSmDispatch, smQenc, Comp.eval, Expr.eval, Expr.v0,
      env_get_zero, env_get_succ] at hout
    suffices hArm : SmPinv P ki C K qep decT encT s σ usedStart _ _ from
      hArm σ log rfl rfl hInsts out hout
    try unfold cliAdapterTrArm cliQuery
    try unfold cliAdapterChArm cliQuery
    try unfold cliAdapterDlArm cliQuery
    try unfold cliAdapterIjArm cliQuery
    try unfold adapterCrArm
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    repeat' first
      | with_reducible apply pinv_ite
      | ((with_reducible apply pinv_caseOpt); swap; intro _ _; swap)
      | with_reducible apply pinv_bind_ret
      | ((with_reducible apply pinv_bind_sm); decide; intro v;
          dsimp only [e2eBhAdapterIface, e2eAdapterIface] at v ⊢)
      | ((with_reducible apply pinv_ret_var); rfl)
      | ((with_reducible apply pinv_ret_alice); rfl; rfl)
      | ((with_reducible apply pinv_ret_bob); rfl; rfl;
          (simp only [Expr.eval, Expr.v3, Expr.v4, env_get_zero, env_get_succ, Env.get] at *; assumption))

private theorem bhBaseMirror_lengths_le {S : Setup} (d0 : ModelDriverBase S)
    (kq : KeyIndQuery S) (kr : KeyIndResponse) :
    (bhBaseMirror d0 kq kr).prins.length ≤ d0.prins.length + 1 ∧
    (bhBaseMirror d0 kq kr).bundles.length ≤ d0.bundles.length + 1 ∧
    (bhBaseMirror d0 kq kr).opks.length ≤ d0.opks.length + 1 ∧
    (bhBaseMirror d0 kq kr).sends.length ≤ d0.sends.length + 1 := by
  rcases kq with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | _ | _ | _ | _ | _ | ⟨_, _⟩ <;>
    cases kr <;> simp [bhBaseMirror]

private theorem ctl_startDR_step_inv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (P : Primitives)
    {ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ σ₁ : BHE2EDrvState S ℓ} {log log₁ : List (BitVec 512)}
    (hMir : MirrorKiInv σ.toModelDriverBase σ.st)
    (sid : SessionId S) (optIdx : Option ℕ)
    (hm : (optIdx, σ₁, log₁) ∈ support
      ((simulateQ (logDrvImpl P ki C K qep decT encT)
        (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (.inr (.inl (.inr (.startDR sid))))))).run (σ, log))) :
    σ₁.toModelDriverBase = σ.toModelDriverBase ∧
      MirrorKiInv σ₁.toModelDriverBase σ₁.st ∧
      (optIdx = none → σ₁.insts = σ.insts) ∧
      (∀ idx, optIdx = some idx →
        idx = σ.insts.length ∧ σ₁.insts.length = σ.insts.length + 1) := by
  simp only [simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, logDrvImpl_ctl, mem_support_map_hop1] at hm
  rcases hm with ⟨⟨oIdx2, σ2⟩, hcs, hEq1⟩
  injection hEq1 with ho0 hsl; injection hsl with hσ0 _; subst ho0; subst hσ0
  unfold compositionLocalStart at hcs
  cases hgd : CryptoVerification.E2E.bhE2EGuard σ sid with
  | none =>
    rw [hgd] at hcs
    simp only [support_pure, Set.mem_singleton_iff] at hcs
    injection hcs with ho hσ2; subst ho; subst hσ2
    exact ⟨rfl, hMir, fun _ => rfl, (by intro _ h; nomatch h)⟩
  | some triple =>
    rcases triple with ⟨hdr0, bnd0, u, j⟩
    rw [hgd] at hcs; dsimp only at hcs
    simp only [mem_support_bind_iff] at hcs
    rcases hcs with ⟨⟨kr1, st1⟩, h1, h2⟩
    have hMir1 : MirrorKiInv σ.toModelDriverBase st1 :=
      mirrorKiInv_mono hMir (hKi.mono _ σ.st kr1 st1 h1)
    cases kr1 with
    | drKeyResp dk =>
      dsimp only at h2
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h2
      rcases h2 with ⟨⟨kr2, st2⟩, h2, ac, -, hfin⟩
      have hMir2 : MirrorKiInv σ.toModelDriverBase st2 :=
        mirrorKiInv_mono hMir1 (hKi.mono _ st1 kr2 st2 h2)
      unfold CryptoVerification.E2E.bhE2EFinishStartSpk at hfin
      have hgd2 : CryptoVerification.E2E.bhE2EGuard { σ with st := st2 } sid =
          some (hdr0, bnd0, u, j) := hgd
      rw [hgd2] at hfin
      have hFail : (oIdx2, σ2) = (none, { σ with st := st2 }) →
          σ2.toModelDriverBase = σ.toModelDriverBase ∧
          MirrorKiInv σ2.toModelDriverBase σ2.st ∧
          (oIdx2 = none → σ2.insts = σ.insts) ∧
          (∀ idx, oIdx2 = some idx →
            idx = σ.insts.length ∧ σ2.insts.length = σ.insts.length + 1) := by
        intro hf; injection hf with ho hσ2; subst ho; subst hσ2
        exact ⟨rfl, hMir2, fun _ => rfl, (by intro _ h; nomatch h)⟩
      cases kr2 with
      | spkSkResp spkSk =>
        dsimp only at hfin
        split_ifs at hfin
        · injection hfin with ho hσ2; subst ho; subst hσ2
          refine ⟨rfl, hMir2, (by intro h; nomatch h), fun idx h => ?_⟩
          injection h with hIdx
          exact ⟨hIdx.symm, by simp⟩
        · exact hFail hfin
      | _ => exact hFail hfin
    | _ =>
      dsimp only at h2
      simp only [support_pure, Set.mem_singleton_iff] at h2
      injection h2 with ho hσ2; subst ho; subst hσ2
      exact ⟨rfl, hMir1, fun _ => rfl, (by intro _ h; nomatch h)⟩

set_option linter.unusedSimpArgs false in
private theorem simulateQ_hop1_eq_lst_logDrv {S : Setup} {ℓ : ℕ} {Pt α : Type}
    (P : Primitives)
    {ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) α) :
    let isNonRoKi : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop :=
      fun q => bhClassifyGame (fun kq => !(kq matches .roQuery _)) (fun _ => false)
        (fun _ => false) q = true
    let isCtl : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop :=
      fun q => bhClassifyGame (fun _ => false) (fun _ => true) (fun _ => false) q = true
    ∀ {usedOn mOn usedStart mStart : ℕ}
      {s : (cliAdapterStateTy S ℓ).denote} {σ : BHE2EDrvState S ℓ} {log : List (BitVec 512)},
      MirrorKiInv σ.toModelDriverBase σ.st →
      s.2.2 = drvMirrorToV (ℓ := ℓ) σ.toModelDriverBase →
      usedOn + mOn ≤ M_on b →
      oa.IsQueryBoundP isNonRoKi mOn →
      σ.prins.length ≤ usedOn ∧ σ.bundles.length ≤ usedOn ∧
        σ.opks.length ≤ usedOn ∧ σ.sends.length ≤ usedOn →
      usedStart + mStart ≤ qStart →
      oa.IsQueryBoundP isCtl mStart →
      σ.insts.length ≤ usedStart →
      (∀ j ≥ usedStart, s.1 j = none) →
      (simulateQ (logDrvImpl P ki C K qep decT encT)
        ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1Handle S ℓ b qStart decT encT)) oa).run s)).run (σ, log) =
      (simulateQ (logDrvImpl P ki C K qep decT encT)
        ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHandle decT encT S ℓ)) oa).run s)).run (σ, log) := by
  intro isNonRoKi isCtl
  have hDrvBnd : ∀ {d : ModelDriverBase S} {st : KeyIndState S} {k : ℕ},
      MirrorKiInv d st → k ≤ M_on b →
      d.prins.length ≤ k ∧ d.bundles.length ≤ k ∧ d.opks.length ≤ k ∧ d.sends.length ≤ k →
      DrvMirrorBounded (S := S) (ℓ := ℓ) b (drvMirrorToV (ℓ := ℓ) d) := by
    intro d st k hM hk hL
    have hN := mirrorKiInv_lengths_le hM
    dsimp only [DrvMirrorBounded, drvMirrorToV, M_id_on, M_spk_on, M_opk_on, M_send_on]
    rw [List.length_map]
    exact ⟨Nat.le_min.mpr ⟨by omega, hN.1⟩, Nat.le_min.mpr ⟨by omega, hN.2.1⟩,
      Nat.le_min.mpr ⟨by omega, hN.2.2.1⟩, Nat.le_min.mpr ⟨by omega, hN.2.2.2⟩⟩
  have hKiStep : ∀ {σ : BHE2EDrvState S ℓ} {log log₁ : List (BitVec 512)}
      {kq : KeyIndQuery S} {kr : KeyIndResponse} {σ₁ : BHE2EDrvState S ℓ},
      MirrorKiInv σ.toModelDriverBase σ.st →
      (kr, σ₁, log₁) ∈ support ((simulateQ (logDrvImpl P ki C K qep decT encT)
        (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
          (.inr (.inl (.inl kq)))))).run (σ, log)) →
      MirrorKiInv σ₁.toModelDriverBase σ₁.st ∧
        σ₁.toModelDriverBase = bhBaseMirror σ.toModelDriverBase kq kr ∧
        σ₁.insts.length = σ.insts.length := by
    intro σ log log₁ kq kr σ₁ hM hm
    simp only [monadLift_self, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, logDrvImpl_ki] at hm
    have hNoneMir : bhBaseMirror σ.toModelDriverBase kq .noneResp = σ.toModelDriverBase := by
      cases kq <;> rfl
    split_ifs at hm
    · simp only [support_pure, Set.mem_singleton_iff] at hm
      injection hm with hkr hsl; injection hsl with hσ1 _; subst hkr; subst hσ1
      exact ⟨hM, hNoneMir.symm, rfl⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hm
      injection hm with hkr hsl; injection hsl with hσ1 _; subst hkr; subst hσ1
      exact ⟨hM, hNoneMir.symm, rfl⟩
    · simp only [mem_support_map_hop1] at hm
      rcases hm with ⟨⟨kr2, st2⟩, hki, hEq1⟩
      injection hEq1 with hkr hsl; injection hsl with hσ1 _; subst hkr; subst hσ1
      exact ⟨mirrorKiInv_bhBaseMirror hKi hM kq kr2 hki, rfl, rfl⟩
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  | query_bind q mx ih =>
    intro usedOn mOn usedStart mStart s σ log hMir hDrv hOnLe hqOn hLens hSLe hqCtl hInsts hsNone
    rw [isQueryBoundP_query_bind_iff] at hqOn hqCtl
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self]
    simp only [StateT.run_bind, simulateQ_bind]
    rcases q with u | ((kq | cq) | ⟨idx, sq⟩)
    · have hOn0 : ¬ isNonRoKi (.inl u) := by simp [isNonRoKi, bhClassifyGame]
      have hCtl0 : ¬ isCtl (.inl u) := by simp [isCtl, bhClassifyGame]
      have hSimU : (simulateQ (logDrvImpl P ki C K qep decT encT)
          ((e2eBhAdapterIface S ℓ).fwdU u)).run (σ, log) =
          ((query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= fun r =>
            pure (r, (σ, log))) := by
        simpa [e2eBhAdapterIface, e2eAdapterIface] using logDrvImpl_unif P ki C K qep decT encT u σ log
      dsimp only [handlerImpl]
      simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, hSimU, bind_assoc, pure_bind, id_eq]
      exact bind_congr fun r =>
        ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart) (mStart := mStart) r
          hMir hDrv hOnLe (by simpa [hOn0] using hqOn.2 r) hLens hSLe
          (by simpa [hCtl0] using hqCtl.2 r) hInsts hsNone
    · have hCtl0 : ¬ isCtl (.inr (.inl (.inl kq))) := by
        simp [isCtl, bhClassifyGame, bhClassifyGameOnly]
      have hqCtl' : ∀ r, (mx r).IsQueryBoundP isCtl mStart :=
        fun r => by simpa [hCtl0] using hqCtl.2 r
      by_cases hRo : ∃ sec, kq = .roQuery sec
      · rcases hRo with ⟨sec, rfl⟩
        have hOn0 : ¬ isNonRoKi (.inr (.inl (.inl (.roQuery sec)))) := by
          simp [isNonRoKi, bhClassifyGame, bhClassifyGameOnly]
        have hIsRo : (isRoQueryExpr (O := e2eAdapterOps ℓ decT encT)
            (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
              (e2eBhAdapterCodec S ℓ).Q]) (.var .zero)).eval
            (.cons (keyIndQenc (.roQuery sec)) (.cons (.inl (keyIndQenc (.roQuery sec)))
              (.cons s (.cons (.inl (.inl (keyIndQenc (.roQuery sec)))) .nil)))) = true := rfl
        dsimp only [handlerImpl, cliAdapterHop1Handle, cliAdapterHandle, cliAdapterKiOrCtlArmHop1,
          cliAdapterKiOrCtlArm, cliQuery, e2eBhAdapterCodec, e2eAdapterCodec,
          e2eBhAdapterIface, e2eAdapterIface, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
          env_get_zero, env_get_succ]
        simp only [StateT.run_mk]; rw [hIsRo]
        have hMirRo : ∀ kr,
            (stepBaseMirrorExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
              (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S),
                cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
              (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
              (.var (.succ .zero)) (.var .zero)).eval
              (.cons kr (.cons (keyIndQenc (.roQuery sec))
                (.cons (.inl (keyIndQenc (.roQuery sec)))
                  (.cons s (.cons (.inl (.inl (keyIndQenc (.roQuery sec)))) .nil))))) = s.2.2 :=
          fun kr => by
            rw [eval_stepBaseMirrorExpr _ _ _ σ.toModelDriverBase _
              (by simpa only [Expr.eval, env_get_zero, env_get_succ] using hDrv)]
            dsimp only [Expr.eval, env_get_zero, env_get_succ]
            rw [keyIndQdec_keyIndQenc]; exact hDrv.symm
        simp only [↓reduceIte, StateT.run_mk, bind_assoc, pure_bind, bind_map_left, simulateQ_bind,
          simulateQ_pure, StateT.run_bind, StateT.run_pure, keyIndQdec_keyIndQenc]
        refine bind_congr_of_forall_mem_support _ fun ⟨kr, σ₁, log₁⟩ hm => ?_
        rw [hMirRo (keyIndRenc kr)]
        obtain ⟨hM1, hB1, hI1⟩ := hKiStep hMir hm
        exact ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart) (mStart := mStart) _
          hM1 (hDrv.trans (congrArg drvMirrorToV hB1.symm)) hOnLe
          (by simpa [hOn0] using hqOn.2 _) (hB1 ▸ hLens) hSLe (hqCtl' _) (hI1 ▸ hInsts) hsNone
      · have hOn1 : isNonRoKi (.inr (.inl (.inl kq))) := by
          cases kq with | roQuery sec => exact (hRo ⟨sec, rfl⟩).elim | _ => simp [isNonRoKi, bhClassifyGame, bhClassifyGameOnly]
        have hm1 : 1 ≤ mOn := hqOn.1.resolve_left (not_not.mpr hOn1)
        have hRoFalse : (isRoQueryExpr (O := e2eAdapterOps ℓ decT encT)
            (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
              (e2eBhAdapterCodec S ℓ).Q]) (.var .zero)).eval
            (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
              (.cons s (.cons (.inl (.inl (keyIndQenc kq))) .nil)))) = false := by
          cases kq with | roQuery sec => exact (hRo ⟨sec, rfl⟩).elim | _ => rfl
        dsimp only [handlerImpl, cliAdapterHop1Handle, cliAdapterHandle, cliAdapterKiOrCtlArmHop1,
          cliAdapterKiOrCtlArm, cliQuery, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
          e2eAdapterIface, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
          env_get_zero, env_get_succ]
        simp only [StateT.run_mk]; rw [hRoFalse]
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk, bind_assoc, pure_bind,
          bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
          keyIndQdec_keyIndQenc]
        refine bind_congr_of_forall_mem_support _ fun ⟨kr, σ₁, log₁⟩ hm => ?_
        obtain ⟨hM1, hB1, hI1⟩ := hKiStep hMir hm
        rw [keyIndQdec_keyIndQenc] at hB1
        have hLens1 : σ₁.prins.length ≤ usedOn + 1 ∧ σ₁.bundles.length ≤ usedOn + 1 ∧
            σ₁.opks.length ≤ usedOn + 1 ∧ σ₁.sends.length ≤ usedOn + 1 := by
          have hg := bhBaseMirror_lengths_le σ.toModelDriverBase kq kr
          rw [← hB1] at hg
          exact ⟨hg.1.trans (by omega), hg.2.1.trans (by omega),
            hg.2.2.1.trans (by omega), hg.2.2.2.trans (by omega)⟩
        have hMirEq :
            (stepBaseMirrorHop1Expr S b (decT := decT) (encT := encT)
              (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S),
                cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
              (.snd (.snd .v3)) .v1 .v0).eval
              (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                (.cons s (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) =
            (stepBaseMirrorExpr (decT := decT) (encT := encT)
              (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S),
                cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
              (.snd (.snd .v3)) .v1 .v0).eval
              (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                (.cons s (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) := by
          apply eval_stepBaseMirrorHop1Expr_lossless b _ _ _ σ.toModelDriverBase _
            (by simpa only [Expr.eval, Expr.v3, env_get_zero, env_get_succ] using hDrv)
          dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
          rw [keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc, ← hB1]
          exact hDrvBnd hM1 (by omega) hLens1
        have hMirLst :
            (stepBaseMirrorExpr (decT := decT) (encT := encT)
              (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S),
                cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
              (.snd (.snd .v3)) .v1 .v0).eval
              (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                (.cons s (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) =
            drvMirrorToV (ℓ := ℓ) σ₁.toModelDriverBase := by
          rw [eval_stepBaseMirrorExpr _ _ _ σ.toModelDriverBase _
            (by simpa only [Expr.eval, Expr.v3, env_get_zero, env_get_succ] using hDrv)]
          dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
          rw [keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc, ← hB1]
        dsimp only [Expr.v3, Expr.v1, Expr.v0] at hMirEq hMirLst ⊢
        rw [hMirEq]
        exact ih (usedOn := usedOn + 1) (mOn := mOn - 1) (usedStart := usedStart) (mStart := mStart)
          _ hM1 hMirLst (by omega) (by simpa [hOn1] using hqOn.2 _) hLens1 hSLe (hqCtl' _)
          (hI1 ▸ hInsts) hsNone
    · cases cq with | startDR sid =>
      have hOn0 : ¬ isNonRoKi (.inr (.inl (.inr (.startDR sid)))) := by
        simp [isNonRoKi, bhClassifyGame, bhClassifyGameOnly]
      have hCtl1 : isCtl (.inr (.inl (.inr (.startDR sid)))) := by
        simp [isCtl, bhClassifyGame, bhClassifyGameOnly]
      have hmS1 : 1 ≤ mStart := hqCtl.1.resolve_left (not_not.mpr hCtl1)
      have hqOn' : ∀ r, (mx r).IsQueryBoundP isNonRoKi mOn :=
        fun r => by simpa [hOn0] using hqOn.2 r
      have hqCtl' : ∀ r, (mx r).IsQueryBoundP isCtl (mStart - 1) :=
        fun r => by simpa [hCtl1] using hqCtl.2 r
      have hCurBnd : DrvMirrorBounded b s.2.2 := hDrv ▸ hDrvBnd hMir (by omega) hLens
      dsimp only [handlerImpl, cliAdapterHop1Handle, cliAdapterHandle, cliAdapterKiOrCtlArmHop1,
        cliAdapterKiOrCtlArm, cliQuery, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
        e2eAdapterIface, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart,
        Comp.eval, Expr.eval, Expr.v0, env_get_zero, env_get_succ]
      simp only [StateT.run_mk]; rw [sidOfV_sidV]
      simp only [StateT.run_mk, bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind]
      refine bind_congr_of_forall_mem_support _ fun ⟨optIdx, σ₁, log₁⟩ hm => ?_
      have hCtlStep := ctl_startDR_step_inv P hKi C K qep decT encT hMir sid optIdx hm
      cases optIdx with
      | none =>
        dsimp only [Comp.eval, Expr.eval, Expr.v3, env_get_zero, env_get_succ]
        simp only [pure_bind, simulateQ_pure, StateT.run_pure]
        exact ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart) (mStart := mStart - 1)
          none hCtlStep.2.1 (hDrv.trans (congrArg drvMirrorToV hCtlStep.1.symm))
          hOnLe (hqOn' none) (hCtlStep.1 ▸ hLens) (by omega) (hqCtl' none)
          (by rw [hCtlStep.2.2.1 rfl]; omega) (fun j hj => hsNone j (by omega))
      | some idx =>
        have hGrdEq :
            (guardPromoteHop1Expr S b (decT := decT) (encT := encT)
              (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S),
                cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
              (.snd (.snd .v4)) .v2).eval
              (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid))
                (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))))) =
            (guardPromoteExpr (decT := decT) (encT := encT)
              (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S),
                cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
              (.snd (.snd .v4)) .v2).eval
              (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid))
                (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))))) :=
          eval_guardPromoteHop1Expr_eq b (decT := decT) (encT := encT) _ _ _
            (by simpa only [Expr.eval, Expr.v4, env_get_zero, env_get_succ] using hCurBnd)
        dsimp only [Comp.eval, Expr.v4, Expr.v2] at hGrdEq ⊢
        rw [hGrdEq]; clear hGrdEq
        cases (guardPromoteExpr (decT := decT) (encT := encT)
            (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S),
              cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
            (Expr.var Var.zero.succ.succ.succ.succ).snd.snd
            (Expr.var Var.zero.succ.succ)).eval
            (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid))
              (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))))) with
        | none =>
          dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v4, env_get_zero, env_get_succ]
          simp only [pure_bind, simulateQ_pure, StateT.run_pure]
          exact ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart + 1)
            (mStart := mStart - 1) (some idx) hCtlStep.2.1
            (hDrv.trans (congrArg drvMirrorToV hCtlStep.1.symm))
            hOnLe (hqOn' _) (hCtlStep.1 ▸ hLens) (by omega) (hqCtl' _)
            (by have := (hCtlStep.2.2.2 idx rfl).2; omega) (fun j hj => hsNone j (by omega))
        | some instV =>
          dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v5, env_get_zero, env_get_succ]
          simp only [pure_bind, simulateQ_pure, StateT.run_pure]
          refine ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart + 1)
            (mStart := mStart - 1) (some idx) hCtlStep.2.1
            (hDrv.trans (congrArg drvMirrorToV hCtlStep.1.symm))
            hOnLe (hqOn' _) (hCtlStep.1 ▸ hLens) (by omega) (hqCtl' _)
            (by have := (hCtlStep.2.2.2 idx rfl).2; omega) fun j hj => ?_
          have hne : j ≠ idx := by have := (hCtlStep.2.2.2 idx rfl).1; omega
          simp [hne, hsNone j (by omega)]
    · have hOn0 : ¬ isNonRoKi (.inr (.inr ⟨idx, sq⟩)) := by
        simp [isNonRoKi, bhClassifyGame, bhClassifyGameOnly]
      have hCtl0 : ¬ isCtl (.inr (.inr ⟨idx, sq⟩)) := by
        simp [isCtl, bhClassifyGame, bhClassifyGameOnly]
      have hqOn' : ∀ r, (mx r).IsQueryBoundP isNonRoKi mOn :=
        fun r => by simpa [hOn0] using hqOn.2 r
      have hqCtl' : ∀ r, (mx r).IsQueryBoundP isCtl mStart :=
        fun r => by simpa [hCtl0] using hqCtl.2 r
      dsimp only [handlerImpl, cliAdapterHop1Handle, cliAdapterHandle, adapterNoneSmRespExpr,
        e2eBhAdapterCodec, e2eAdapterCodec, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ]
      by_cases hlt : idx < qStart
      · simp only [hlt, decide_true, eq_self, ↓reduceIte, StateT.run_mk, simulateQ_bind,
          simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
        change ((simulateQ (logDrvImpl P ki C K qep decT encT)
            ((cliAdapterSmDispatch S ℓ decT encT).eval
              (.cons (idx, smQenc sq) (.cons s (.cons (.inr (idx, smQenc sq)) .nil))))).run
            (σ, log) >>= _) =
          ((simulateQ (logDrvImpl P ki C K qep decT encT)
            ((cliAdapterSmDispatch S ℓ decT encT).eval
              (.cons (idx, smQenc sq) (.cons s (.cons (.inr (idx, smQenc sq)) .nil))))).run
            (σ, log) >>= _)
        refine bind_congr_of_forall_mem_support _ fun ⟨⟨rOut, s'⟩, σ₁, log₁⟩ hm => ?_
        obtain ⟨hd', hb', hst', hi', hs'⟩ :=
          smDispatch_preserves_inv P ki C K qep decT encT hInsts hsNone idx sq hm
        exact ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart) (mStart := mStart)
          _ (hb' ▸ hst' ▸ hMir) (hd'.trans (hDrv.trans (congrArg drvMirrorToV hb'.symm)))
          hOnLe (hqOn' _) (hb' ▸ hLens) hSLe (hqCtl' _) hi' hs'
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_mk, pure_bind,
          simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
        have hsIdx : s.1 idx = none := hsNone idx (by omega)
        have hσIdx : σ.insts[idx]? = none := List.getElem?_eq_none (by omega)
        change _ = ((simulateQ (logDrvImpl P ki C K qep decT encT)
            ((cliAdapterSmDispatch S ℓ decT encT).eval
              (.cons (idx, smQenc sq) (.cons s (.cons (.inr (idx, smQenc sq)) .nil))))).run
            (σ, log) >>= _)
        rw [smDispatch_out_of_range_eq P ki C K qep decT encT log hsIdx hσIdx sq, pure_bind]
        exact ih (usedOn := usedOn) (mOn := mOn) (usedStart := usedStart) (mStart := mStart)
          _ hMir hDrv hOnLe (hqOn' _) hLens hSLe (hqCtl' _) hInsts hsNone

/-- **Exact `cliE2EExpWithKiCoinLogged` equality between `cliAdapterHop1Atomic` and `L_bh`**
for any `KiFreshKeys S ki` and `CliGameAdversaryPerInstanceBounded A b qStart qs`. -/
theorem cliE2EExpWithKiCoinLogged_cliAdapterHop1Atomic_eq_L_bh_of_ki (secb : Bool)
    (S : Setup) (P : Primitives)
    {ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT
        ((cliAdapterHop1Atomic S ℓ b qStart decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) := by
  rw [cliAdapterHop1Atomic_eval_eq,
    ← cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh_of_ki secb S P hKi C K ℓ qep
      decT encT (cliGameAdversaryReassoc A)]
  let B := cliGameAdversaryReassoc A
  have hOnRe : B.IsQueryBoundP
      (fun q => bhClassifyGame (fun kq => !(kq matches .roQuery _)) (fun _ => false)
        (fun _ => false) q = true) (M_on b) := by
    by_cases hle : b.q_on ≤ b.q_total
    · rw [show M_on b = b.q_on from Nat.min_eq_left hle]
      refine isQueryBoundP_bhAdvRun _ _ _ A _ ?_
      exact isQueryBoundP_congr_src
        (fun q => by
          rcases q with ((_ | kq) | _) | _
          · simp [bhClassifyComposed]
          · cases kq <;> simp [bhClassifyComposed]
          · simp [bhClassifyComposed]
          · simp [bhClassifyComposed]) hA.1.2.2.2.2.1
    · rw [show M_on b = b.q_total from Nat.min_eq_right (Nat.le_of_not_ge hle)]
      refine isQueryBoundP_bhAdvRun _ _ _ A _ ?_
      refine isQueryBoundP_mono_pred
        (q := fun q => bhClassifyComposed (S := S) (ℓ := ℓ) (PQC := BitVec 512)
          (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true)
        ?_ hA.1.2.2.2.1
      intro q hq
      rcases q with ((_ | _) | _) | _
      · simp [bhClassifyComposed] at hq
      · rfl
      · simp [bhClassifyComposed] at hq
      · simp [bhClassifyComposed] at hq
  have hCtlRe : B.IsQueryBoundP
      (fun q => bhClassifyGame (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart :=
    isQueryBoundP_bhAdvRun _ _ _ A _
      (isQueryBoundP_congr_src
        (fun q => by rcases q with ((_ | _) | _) | _ <;> simp [bhClassifyComposed]) hA.2.1)
  let s₀ : (cliAdapterStateTy S ℓ).denote :=
    ((fun _ => none), ((fun _ => false), ([], ([], ([], [])))))
  have hHopEval :
      (cliAdapterHop1Prog S ℓ b qStart decT encT).eval (fun _ => B) () =
      Prod.fst <$>
        ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1Handle S ℓ b qStart decT encT)) B).run s₀) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliAdapterHop1Prog, cliToModelAdapterProg,
      Comp.eval, Expr.eval, Env.get, s₀]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    rfl
  have hHonEval :
      (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) () =
      Prod.fst <$>
        ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHandle decT encT S ℓ)) B).run s₀) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliToModelAdapterProg, Comp.eval,
      Expr.eval, Env.get, s₀]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    rfl
  have hSimEq : ∀ bBit : Bool,
      ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT)
        ((cliAdapterHop1Prog S ℓ b qStart decT encT).eval (fun _ => B) ())).run
        { b := bBit, st := KeyIndState.empty S secb }) =
      ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT)
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ())).run
        { b := bBit, st := KeyIndState.empty S secb }) := fun bBit => by
    apply WriterT.ext
    have hNil : ∀ oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool,
        WriterT.run ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) oa).run
          { b := bBit, st := KeyIndState.empty S secb }) =
        (fun x => ((x.1, x.2.1), x.2.2)) <$>
          (simulateQ (logDrvImpl P ki C K qep decT encT) oa).run
            ({ b := bBit, st := KeyIndState.empty S secb }, []) := fun oa => by
      rw [← run_coinLogged_eq_logDrvImpl P ki C K qep decT encT oa _ []]
      simp only [Functor.map_map, List.nil_append, Prod.mk.eta]; exact (id_map _).symm
    rw [hNil, hNil]; congr 1
    rw [hHopEval, hHonEval]
    simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure]
    rw [simulateQ_hop1_eq_lst_logDrv P hKi C K qep b qStart decT encT B
      (usedOn := 0) (mOn := M_on b) (usedStart := 0) (mStart := qStart)
      (s := s₀) (σ := { b := bBit, st := KeyIndState.empty S secb }) (log := [])
      (mirrorKiInv_empty _) rfl (Nat.zero_add _).le hOnRe ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      (Nat.zero_add _).le hCtlRe le_rfl (fun _ _ => rfl)]
  unfold cliE2EExpWithKiCoinLogged; simp only [B] at hSimEq; simp only [hSimEq]

theorem cliE2EExpWithKiCoinLogged_cliDslBA_hop1_eq_L_bh (S : Setup) (P : Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        x25519DecT x25519EncT (cliDslBA_hop1 S ℓ b qStart A) =
      cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) :=
  cliE2EExpWithKiCoinLogged_cliAdapterHop1Atomic_eq_L_bh_of_ki true S P
    (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep x25519DecT x25519EncT b qStart qs A hA

theorem bhE2EExpWithKi_cliDslBA_hop1_eq_L_bh (S : Setup) (P : Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CryptoVerification.E2E.bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        x25519DecT x25519EncT (cliDslBA_hop1 S ℓ b qStart A) =
      CryptoVerification.E2E.bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) := by
  have h := congrArg (Prod.fst <$> ·)
    (cliE2EExpWithKiCoinLogged_cliDslBA_hop1_eq_L_bh S P C K ℓ qep b qStart qs A hA)
  rwa [cliE2EExpWithKiCoinLogged_fst, cliE2EExpWithKiCoinLogged_fst] at h

end ExperimentCoupling

end Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
