/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2 -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.Tactics.RdslBoundTactic
import Computational.Proofs.CryptoGames.FSAEAD.HybridLazy
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.E2E.Relabel.GameEq
import Computational.Proofs.E2E.SpkHop1A
import Computational.Proofs.HeadlineV1.CouplingV1
import Computational.Proofs.HeadlineV1.SignedRefineC
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc

/-!
# Weighted AST Size Bounds for `DeliverForge` Reductions

Proves compositional `exprSizeW` and `compSizeW` bounds for the paper-semantics and shifted
`DeliverForge` engines, hooks, and reductions against `reductionSizeBudget`.-/

public section

namespace Computational.Proofs.SessionCostedFig8.DFProgSizeBounds

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget)
open _root_.ReductionDsl (Sig Ops Ty Expr Comp Iface bits reductionSizeBudget)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles
  (exprSizeW compSizeW smOpS smSampS smQueryS ckaOpS ckaSampS ckaQueryS)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds
  (exprSizeW_v0 exprSizeW_v1 exprSizeW_v2 exprSizeW_v3 exprSizeW_v4 exprSizeW_unit exprSizeW_bool
   exprSizeW_nat exprSizeW_add exprSizeW_lt exprSizeW_eqN exprSizeW_not exprSizeW_and exprSizeW_ite
   exprSizeW_pair exprSizeW_fst exprSizeW_snd exprSizeW_inl exprSizeW_inr exprSizeW_some
   exprSizeW_caseOpt exprSizeW_letE exprSizeW_cons exprSizeW_anyB exprSizeW_foldrB
   compSizeW_ret compSizeW_bind compSizeW_ite compSizeW_caseOpt compSizeW_caseSum compSizeW_sample
   bits_one bits_two bits_three bits_le_ratchetCostBudget_of_le_linear
   bits_qep_le_ratchetCostBudget bits_B0_le_ratchetCostBudget size_le_ratchetSizeBudget
   modeCfgEC_injectFullE_sizeW HooksSizeBounded cInTransitE_sizeW_le pureEngineExprs_sizeW_le
   vRecvC_sizeW_le commitEC_sizeW_le implEC_sizeW_le hooksCKAC_sizeBounded hooksPRNGC_sizeBounded
   initCKAEStateC_sizeW_le initPRNGEStateC_sizeW_le hooksFSC_sizeBounded initFSEStateC_sizeW_le)

/-! ## Paper challenge simulator -/

section ChallSimDFPaperSize

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort} {sampKey : ProbComp (Option Key)}
  {sampCoins : ProbComp (Option Coins)} {sampRCoins : ProbComp (Option RCoins)}

set_option maxRecDepth 100000 in
theorem challSimDF'PaperProg_size_le (q qep : ℕ) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    compSizeW smOpS smSampS smQueryS P.init + compSizeW smOpS smSampS smQueryS P.handle +
      compSizeW smOpS smSampS smQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro P
  have hqep1 := bits_succ_le qep
  have hI : compSizeW smOpS smSampS smQueryS P.init ≤ 1000 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    rdsl_ub!
  have hH : compSizeW smOpS smSampS smQueryS P.handle ≤ 50 * bits q + 30 * bits qep + 30000 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    rdsl_ub!
  have hF : compSizeW smOpS smSampS smQueryS P.finish ≤ 10 := by
    simp [P, CryptoGames.SM.challSimDF'PaperProg, compSizeW_ret, exprSizeW_v1]
  have hbq := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q) (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  exact size_le_ratchetSizeBudget (C₀ := 32000) (C₁ := 80) (by omega) (by omega) (by omega)

end ChallSimDFPaperSize

/-! ## Engine and hook size bounds -/

section DFEngineSizeHelpers

open _root_.CryptoGames.SM (healedByE leN orE otherE pGet boolEq posSender posTy maxN maxOptE)
open _root_.CryptoGames.SM.Construction (Header Mode healEpoch)
open _root_.CryptoGames.SM.Engine (HooksC ConfigEC Policy vpTblTy esTy cGsTy cRecTy modeCfgEC
  esG esMk cGsMk cGsSt cGsB cGsWin cGsEpoch cGsIdx cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc
  cGsLeaks cGsCorrs cRecPos cLeakE cSafeChE cSafeInjE cEpMgmtE cRecordE cTrivialE cTrivialB1E
  authOutE cAuthOKE transmitEC challEC injectEC injectECB1 injectECGen deliverForgeEC
  deliverForgeECB1 deliverForgeECGen cCorrAllowedE cCorrAllowedPaperE corrEC corrECPaper
  implEC implECPaper implECDFPaper cAfterCorrE cAfterCorrShiftedE leakDoomE corrECShiftedPaper
  implECShiftedPaperGen implECDFShiftedPaperGen hdrEqE)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation:max "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d
local notation "hdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqT" => CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqdfT" => CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
local notation "psT" => CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E

local syntax:max "cka!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(cka! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))
  | `(ckas! $f:ident) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private theorem healedByE_sizeW_2_eq_3 {S' : Sig} {O' : Ops S'} (opS : O'.Op → ℕ) {Γ'}
    (tL : Expr O' Γ' (.opt .nat)) (t : Expr O' Γ' .nat) :
    exprSizeW opS (healedByE tL 2 t) = exprSizeW opS (healedByE tL 3 t) := by
  simp only [healedByE, leN, exprSizeW_letE, exprSizeW_pair, exprSizeW_caseOpt, exprSizeW_fst,
    exprSizeW_snd, exprSizeW_bool, exprSizeW_not, exprSizeW_lt, exprSizeW_add, exprSizeW_nat,
    exprSizeW_v0, exprSizeW_v1, bits_two, bits_three]

private theorem cSafeInjE_sizeW_2_eq_3 {O' : Ops S_cka} (opS : O'.Op → ℕ) {vpT : Ty S_cka} {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) :
    exprSizeW opS (cSafeInjE 2 s) = exprSizeW opS (cSafeInjE 3 s) := by
  simp only [cSafeInjE, exprSizeW_letE, healedByE_sizeW_2_eq_3]

private theorem cTrivialE_sizeW_2_eq_3 {O' : Ops S_cka} (opS : O'.Op → ℕ) {vpT : Ty S_cka}
    (L : ℕ) {Γ'} (s : Expr O' Γ' (cGsTy vpT)) (pos : Expr O' Γ' posTy) :
    exprSizeW opS (cTrivialE L 2 s pos) = exprSizeW opS (cTrivialE L 3 s pos) := by
  simp only [cTrivialE, orE, exprSizeW_letE, exprSizeW_pair, exprSizeW_ite, exprSizeW_bool,
    exprSizeW_and, exprSizeW_not, healedByE_sizeW_2_eq_3]

theorem hdrEqE_sizeW_le (B0 : ℕ) {Γ'} (c₁ c₂ : Expr OO_cka Γ' hdrCtT) :
    exprSizeW (ckaOpS B0) (hdrEqE c₁ c₂) ≤
      exprSizeW (ckaOpS B0) c₁ + exprSizeW (ckaOpS B0) c₂ + 400 := by
  rdsl_ub!

private theorem cTrivialB1E_sizeW_le_cTrivialE {O' : Ops S_cka} (opS : O'.Op → ℕ) {vpT : Ty S_cka}
    (L tStar : ℕ) {Γ'} (s : Expr O' Γ' (cGsTy vpT)) (pos : Expr O' Γ' posTy) :
    exprSizeW opS (cTrivialB1E L tStar s pos) ≤
      exprSizeW opS (cTrivialE L 3 s pos) +
        4 * exprSizeW opS s + 2 * exprSizeW opS pos + bits tStar + 60 := by
  rdsl_ub! keeping [cTrivialE] using [cTrivialE_sizeW_2_eq_3 opS L]

private theorem injectECGen_sizeW_le_injectEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (opS : (OO_cka).Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L Δ qep tStar : ℕ) (hΔ : Δ = 3 ∨ Δ = 2) (cfg : ConfigEC OO_cka) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtT)) :
    compSizeW opS sS qS (injectECGen b1 hk L Δ qep tStar cfg es arg) ≤
      compSizeW opS sS qS (injectEC hk L 3 qep cfg es arg) + bits tStar + 150 := by
  cases b1 <;> simp only [injectECGen, Bool.false_eq_true, ↓reduceIte]
  · rcases hΔ with rfl | rfl
    · omega
    · simp only [injectEC, compSizeW_bind, compSizeW_ret, compSizeW_ite, compSizeW_caseOpt,
        exprSizeW_pair, orE, exprSizeW_ite, exprSizeW_bool, exprSizeW_not,
        cSafeInjE_sizeW_2_eq_3, cTrivialE_sizeW_2_eq_3]
      omega
  · let vpT := vpT' γvT svT ssvT rsvT
    let Γ3 : List (Ty S_cka) := (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsT ::
      .prod (esTy vpT hsT) (.prod .bool hdrCtT) :: Γ'
    have htr := cTrivialB1E_sizeW_le_cTrivialE opS L tStar (Γ' := Γ3) (esG (.fst .v3))
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
    have hb : exprSizeW opS (esG (O' := OO_cka) (Γ' := Γ3) (.fst .v3)) ≤ 10 := by
      simp only [esG, exprSizeW_fst, exprSizeW_v3]
      omega
    have hc : exprSizeW opS (Expr.pair (O := OO_cka) (Γ := Γ3) (otherE (.fst (.snd .v3)))
        (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) ≤ 25 := by
      simp only [otherE, exprSizeW_pair, exprSizeW_not, exprSizeW_fst, exprSizeW_snd,
        exprSizeW_v0, exprSizeW_v3]
      omega
    simp only [injectECB1, injectEC, compSizeW_bind, compSizeW_ret, compSizeW_ite,
      compSizeW_caseOpt, exprSizeW_pair, orE, exprSizeW_ite, exprSizeW_bool, exprSizeW_not,
      cSafeInjE_sizeW_2_eq_3]
    omega

theorem deliverForgeEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep : ℕ) (mo : Mode)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod hdrCtT hdrCtT))) :
    compSizeW (ckaOpS B0) sS qS (deliverForgeEC hk L 3 qep (modeCfgEC OO_cka mo) es arg) ≤
      60 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        2 * Ho + Hr + 20 * bits L + 5 * bits qep + 5 * bits mo.tStar + 9500 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, hdrEqE, CryptoGames.SM.Engine.vRecvC,
      CryptoGames.SM.Engine.commitEC, modeCfgEC]
    using [cka! cInTransitE_sizeW_le B0 L, cka! hdrEqE_sizeW_le B0,
      vRecvC_sizeW_le hk Ho Hs Hr hhk, commitEC_sizeW_le hk Ho Hs Hr L hhk,
      modeCfgEC_injectFullE_sizeW (O' := OO_cka) (ckaOpS B0) mo]

private theorem deliverForgeECGen_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L Δ qep tStar : ℕ)
    (mo : Mode) (hΔ : Δ = 3 ∨ Δ = 2) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod hdrCtT hdrCtT))) :
    compSizeW (ckaOpS B0) sS qS
      (deliverForgeECGen b1 hk L Δ qep tStar (modeCfgEC OO_cka mo) es arg) ≤
      60 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        2 * Ho + Hr + 20 * bits L + 5 * bits qep + 5 * bits mo.tStar + 5 * bits tStar + 10000 := by
  have hdf := deliverForgeEC_sizeW_le hk Ho Hs Hr L qep mo hhk es arg
  cases b1 <;> simp only [deliverForgeECGen, Bool.false_eq_true, ↓reduceIte]
  · rcases hΔ with rfl | rfl
    · omega
    · have h23 :
          compSizeW (ckaOpS B0) sS qS (deliverForgeEC hk L 2 qep (modeCfgEC OO_cka mo) es arg) =
            compSizeW (ckaOpS B0) sS qS (deliverForgeEC hk L 3 qep (modeCfgEC OO_cka mo) es arg) := by
        simp only [deliverForgeEC, compSizeW_bind, compSizeW_ret, compSizeW_ite,
          compSizeW_caseOpt, exprSizeW_pair, cTrivialE_sizeW_2_eq_3]
      omega
  · let vpT := vpT' γvT svT ssvT rsvT
    let Γ4 : List (Ty S_cka) := (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsT ::
      cRecTy :: .prod (esTy vpT hsT) (.prod .bool (.prod hdrCtT hdrCtT)) :: Γ'
    have htr := cTrivialB1E_sizeW_le_cTrivialE (O' := OO_cka) (ckaOpS B0) L tStar (Γ' := Γ4)
      (esG (.fst .v4))
      (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
    have hs0 : exprSizeW (ckaOpS B0) (esG (O' := OO_cka) (Γ' := Γ4) (.fst .v4)) ≤ 10 := by
      simp only [esG, exprSizeW_fst, exprSizeW_v4, Nat.reduceAdd]
      omega
    have hpos : exprSizeW (ckaOpS B0) (Expr.pair (O := OO_cka) (Γ := Γ4) (otherE (.fst (.snd .v4)))
        (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) ≤ 20 := by
      simp only [otherE, exprSizeW_pair, exprSizeW_not, exprSizeW_fst, exprSizeW_snd,
        exprSizeW_v0, exprSizeW_v4, Nat.reduceAdd]
      omega
    have hle : compSizeW (ckaOpS B0) sS qS
          (deliverForgeECB1 hk L qep tStar (modeCfgEC OO_cka mo) es arg) ≤
        compSizeW (ckaOpS B0) sS qS (deliverForgeEC hk L 3 qep (modeCfgEC OO_cka mo) es arg) +
          bits tStar + 150 := by
      simp only [deliverForgeECB1, deliverForgeEC, compSizeW_bind, compSizeW_ret, compSizeW_ite,
        compSizeW_caseOpt, exprSizeW_pair]
      omega
    omega

private theorem cCorrAllowedPaperE_sizeW_le {O' : Ops S_cka} (opS : O'.Op → ℕ) {vpT : Ty S_cka}
    (L : ℕ) {Γ'} (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    exprSizeW opS (cCorrAllowedPaperE L s p) ≤ exprSizeW opS (cCorrAllowedE L s p) := by
  simp only [cCorrAllowedPaperE, cCorrAllowedE, cGsChall, boolEq, posSender, otherE,
    exprSizeW_letE, exprSizeW_pair, exprSizeW_not, exprSizeW_and, exprSizeW_anyB, exprSizeW_ite,
    exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd]
  omega

theorem implECDFPaper_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep maxSkip : ℕ) (mo : Mode)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqdfT) :
    compSizeW (ckaOpS B0) sS qS (implECDFPaper hk L 3 qep maxSkip (modeCfgEC OO_cka mo) mo.policy es q) ≤
      60 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) q) +
        9 * Ho + 2 * Hs + 3 * Hr + 100 * bits L + 25 * bits qep + 10 * bits maxSkip +
        20 * bits (mo.tL.getD 0) + 30 * bits mo.tStar + 42000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let Γ_sm : List (Ty S_cka) := smqT :: .prod esT smqdfT :: Γ'
  have hca := cCorrAllowedPaperE_sizeW_le (O' := OO_cka) (ckaOpS B0) L (vpT := vpT)
    (Γ' := .prod esT .bool :: .bool :: .prod esT smqT :: Γ_sm) (esG (.fst .v0)) (.snd .v0)
  have hcr : compSizeW (ckaOpS B0) sS qS (corrECPaper hk L mo.policy
      (Γ' := .bool :: .prod esT smqT :: Γ_sm) (.fst .v1) .v0) ≤
      compSizeW (ckaOpS B0) sS qS (corrEC hk L mo.policy
        (Γ' := .bool :: .prod esT smqT :: Γ_sm) (.fst .v1) .v0) := by
    simp only [corrECPaper, corrEC, orE, compSizeW_bind, compSizeW_ret, compSizeW_ite,
      compSizeW_caseOpt, exprSizeW_pair, exprSizeW_ite, exprSizeW_bool, exprSizeW_not]
    omega
  have hp : compSizeW (ckaOpS B0) sS qS (implECPaper hk L 3 qep maxSkip (modeCfgEC OO_cka mo)
      mo.policy (Γ' := Γ_sm) (.fst .v1) .v0) ≤
      compSizeW (ckaOpS B0) sS qS (implEC hk L 3 qep maxSkip (modeCfgEC OO_cka mo)
        mo.policy (Γ' := Γ_sm) (.fst .v1) .v0) := by
    simp only [implECPaper, implEC, compSizeW_bind, compSizeW_ret, compSizeW_caseSum, exprSizeW_pair]
    omega
  have him := implEC_sizeW_le hk Ho Hs Hr L qep maxSkip mo hhk (Γ' := Γ_sm) (.fst .v1) .v0
  have hdf := deliverForgeEC_sizeW_le hk Ho Hs Hr L qep mo hhk
    (Γ' := .prod .bool (.prod hdrCtT hdrCtT) :: .prod esT smqdfT :: Γ') (.fst .v1) .v0
  simp only [exprSizeW_fst, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd] at him hdf
  simp only [implECDFPaper, compSizeW_bind, compSizeW_ret, compSizeW_caseSum, exprSizeW_pair,
    exprSizeW_inl, exprSizeW_inr, exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, Nat.reduceAdd]
  omega

private theorem cAfterCorrShiftedE_sizeW_le_cAfterCorrE {O' : Ops S_cka} (opS : O'.Op → ℕ)
    {vpT : Ty S_cka} (L l : ℕ) {Γ'} (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    exprSizeW opS (cAfterCorrShiftedE L l s p) ≤
      exprSizeW opS (cAfterCorrE L s p) + (40 * bits l + 1000) := by
  have hl1 := bits_mono (Nat.sub_le l 1)
  simp only [cAfterCorrShiftedE, cAfterCorrE, cGsMk, cLeakE, maxOptE, maxN, leN, boolEq, otherE,
    pGet, cRecPos, posSender, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, exprSizeW_letE, exprSizeW_pair, exprSizeW_fst,
    exprSizeW_snd, exprSizeW_ite, exprSizeW_not, exprSizeW_and, exprSizeW_lt, exprSizeW_eqN,
    exprSizeW_add, exprSizeW_nat, exprSizeW_some, exprSizeW_caseOpt, exprSizeW_cons,
    exprSizeW_foldrB, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, bits_one, Nat.reduceAdd]
  omega

private theorem corrECShiftedPaper_sizeW_le_corrEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (opS : (OO_cka).Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l : ℕ) (π : Policy) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (p : Expr OO_cka Γ' .bool) :
    compSizeW opS sS qS (corrECShiftedPaper hk L l π es p) ≤
      compSizeW opS sS qS (corrEC hk L π es p) + 80 * bits l + 2500 := by
  let vpT := vpT' γvT svT ssvT rsvT
  let Γ0 : List (Ty S_cka) := .prod (esTy vpT hsT) .bool :: Γ'
  have hca := cCorrAllowedPaperE_sizeW_le opS L (Γ' := Γ0) (esG (.fst .v0)) (.snd .v0)
  have hac0 := cAfterCorrShiftedE_sizeW_le_cAfterCorrE opS L l (Γ' := Γ0) (esG (.fst .v0)) (.snd .v0)
  have hac2 := cAfterCorrShiftedE_sizeW_le_cAfterCorrE opS L l
    (Γ' := psT :: .prod (.opt psT) hsT :: Γ0) (esG (.fst .v2)) (.snd .v2)
  have hld : exprSizeW opS (leakDoomE L π (Γ' := Γ0) (esG (.fst .v0))
      (cAfterCorrShiftedE L l (esG (.fst .v0)) (.snd .v0))) ≤
      exprSizeW opS (leakDoomE L π (Γ' := Γ0) (esG (.fst .v0))
        (cAfterCorrE L (esG (.fst .v0)) (.snd .v0))) + (40 * bits l + 1000) := by
    simp only [leakDoomE, exprSizeW_letE, exprSizeW_pair]
    omega
  simp only [corrECShiftedPaper, corrEC, esMk, orE, compSizeW_bind, compSizeW_ret, compSizeW_ite,
    compSizeW_caseOpt, exprSizeW_pair, exprSizeW_some, exprSizeW_ite, exprSizeW_bool, exprSizeW_not]
  omega

theorem implECDFShiftedPaperGen_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L l Δ qep maxSkip tStar : ℕ)
    (mo : Mode) (hΔ : Δ = 3 ∨ Δ = 2) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqdfT) :
    compSizeW (ckaOpS B0) sS qS
      (implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar (modeCfgEC OO_cka mo) mo.policy es q) ≤
      60 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) q) +
        9 * Ho + 2 * Hs + 3 * Hr + 100 * bits L + 80 * bits l + 25 * bits qep +
        10 * bits maxSkip + 20 * bits (mo.tL.getD 0) + 30 * bits mo.tStar +
        6 * bits tStar + 46000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let Γ_sm : List (Ty S_cka) := smqT :: .prod esT smqdfT :: Γ'
  let Γ_base : List (Ty S_cka) := .prod esT smqT :: Γ_sm
  let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  have hij := injectECGen_sizeW_le_injectEC (ckaOpS B0) sS qS b1 hk L Δ qep tStar hΔ
    (modeCfgEC OO_cka mo) (Γ' := dlQ :: .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γ_base) (.fst .v2) .v0
  have hcr := corrECShiftedPaper_sizeW_le_corrEC (ckaOpS B0) sS qS hk L l mo.policy
    (Γ' := .bool :: Γ_base) (.fst .v1) .v0
  have hs : compSizeW (ckaOpS B0) sS qS (implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar
      (modeCfgEC OO_cka mo) mo.policy (Γ' := Γ_sm) (.fst .v1) .v0) ≤
      compSizeW (ckaOpS B0) sS qS (implEC hk L 3 qep maxSkip (modeCfgEC OO_cka mo)
        mo.policy (Γ' := Γ_sm) (.fst .v1) .v0) + 80 * bits l + bits tStar + 3000 := by
    have htr : ∀ (Γ0 : List (Ty S_cka)) e a,
        compSizeW (ckaOpS B0) sS qS (transmitEC hk L 2 qep mo.policy (Γ' := Γ0) e a) =
        compSizeW (ckaOpS B0) sS qS (transmitEC hk L 3 qep mo.policy e a) := fun _ _ _ => rfl
    have hch : ∀ (Γ0 : List (Ty S_cka)) e a,
        compSizeW (ckaOpS B0) sS qS (challEC hk L 2 qep (modeCfgEC OO_cka mo) mo.policy (Γ' := Γ0) e a) =
        compSizeW (ckaOpS B0) sS qS (challEC hk L 3 qep (modeCfgEC OO_cka mo) mo.policy e a) := fun _ _ _ => rfl
    rcases hΔ with rfl | rfl <;>
    · simp only [implECShiftedPaperGen, implEC, compSizeW_bind, compSizeW_ret, compSizeW_caseSum,
        exprSizeW_pair, htr, hch]
      omega
  have him := implEC_sizeW_le hk Ho Hs Hr L qep maxSkip mo hhk (Γ' := Γ_sm) (.fst .v1) .v0
  have hdf := deliverForgeECGen_sizeW_le b1 hk Ho Hs Hr L Δ qep tStar mo hΔ hhk
    (Γ' := .prod .bool (.prod hdrCtT hdrCtT) :: .prod esT smqdfT :: Γ') (.fst .v1) .v0
  simp only [exprSizeW_fst, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd] at him hdf
  simp only [implECDFShiftedPaperGen, compSizeW_bind, compSizeW_ret, compSizeW_caseSum,
    exprSizeW_pair, exprSizeW_inl, exprSizeW_inr, exprSizeW_fst, exprSizeW_snd, exprSizeW_v0,
    Nat.reduceAdd]
  omega

private theorem hooksCKAShiftedC_sizeBounded (B0 B l tStar : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksCKAShiftedC B l tStar)
      (10 * bits l + 5 * bits tStar + 6000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le _ _ _ _ _ _ _ := by
    have := bits_succ_le l
    have : bits (l + 2) ≤ bits (l + 1) + 1 := bits_succ_le (l + 1)
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub!
  commit_le _ _ _ _ _ := by
    have := bits_succ_le l
    have : bits (l + 2) ≤ bits (l + 1) + 1 := bits_succ_le (l + 1)
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub!
  reveal_le _ _ _ _ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub!

private theorem hooksFSC_gen_sizeBounded (B0 L B Δcka : ℕ) (hΔ : Δcka = 1 ∨ Δcka = 0)
    (mo : Mode) (j : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksFSC L B Δcka mo j)
      (40 * bits L + 20 * bits j + 6 * bits mo.tStar + 6 * bits mo.tH + 14000) 2000
      (6 * bits B0 + 4 * bits B + 4 * bits L + 5000) := by
  rcases hΔ with rfl | rfl
  · exact ckas! hooksFSC_sizeBounded B0 L B mo j
  · have h := ckas! hooksFSC_sizeBounded B0 L B mo j
    exact ⟨h.startSend_le, h.startRecv_le,
      fun _ _ _ _ _ _ _ _ => by
        dsimp only [CryptoGames.SM.Construction.hooksFSC]
        rdsl_ub!,
      h.fsRecv_le, h.commit_le, h.reveal_le⟩

/-! ## Top-level reduction size bounds -/

private theorem healEpoch_le_add_three {tL : Option ℕ} {t : ℕ} (h : tL.getD 0 ≤ t) :
    healEpoch tL ≤ t + 3 := by
  cases tL <;> simp [healEpoch] at h ⊢
  omega

theorem bind_ret_pair_unit_sizeW_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} {opS : O'.Op → ℕ} {sS : I'.smp.Samp → ℕ}
    {qS : I'.Tag → ℕ} {Γ' : List (Ty S')} {σ : Ty S'} {c : Comp O' I' Γ' σ} {K M : ℕ}
    (hc : compSizeW opS sS qS c ≤ K) (hM : K + 5 ≤ M) :
    compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit .v0))) ≤ M := by
  simp only [compSizeW_bind, compSizeW_ret, exprSizeW_pair, exprSizeW_unit, exprSizeW_v0]
  omega

theorem authOut_ret_gen_sizeW_le {O' : Ops S_cka} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka}
    (opS : O'.Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    (q qep Δ : ℕ) (hΔ : Δ = 3 ∨ Δ = 2) (mo : Mode)
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hqep : qep ≤ 4096 * q + 100000000) :
    compSizeW opS sS qS (Comp.ret (I := I') (Γ := [esTy vpT hsT, .bool])
      (authOutE (q + 1) Δ mo.policy .v0)) ≤ 20 * bits (ratchetCostBudget q qep) + 1000 := by
  have h0 : exprSizeW opS (authOutE (q + 1) Δ mo.policy (Γ' := [esTy vpT hsT, .bool]) .v0) ≤
      exprSizeW opS (Expr.v0 (O := O') (t := esTy vpT hsT) (Γ := [.bool])) +
        10 * bits (q + 1) + 5 * bits (mo.policy.tL.getD 0) + 5 * bits mo.policy.tStar + 400 := by
    rcases hΔ with rfl | rfl
    · exact (pureEngineExprs_sizeW_le opS (q + 1) mo.policy .v0).1
    · have h23 :
          exprSizeW opS (authOutE (q + 1) 2 mo.policy (Γ' := [esTy vpT hsT, .bool]) .v0) =
            exprSizeW opS (authOutE (q + 1) 3 mo.policy (Γ' := [esTy vpT hsT, .bool]) .v0) := by
        simp only [authOutE, CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.validGuessE,
          exprSizeW_letE, exprSizeW_pair, exprSizeW_and, healedByE_sizeW_2_eq_3]
      rw [h23]
      exact (pureEngineExprs_sizeW_le opS (q + 1) mo.policy .v0).1
  have hpolL : mo.policy.tL = mo.tL := rfl
  have hpolS : mo.policy.tStar = mo.tStar := rfl
  rw [hpolL, hpolS] at h0
  simp only [exprSizeW_v0] at h0
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbtS := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tStar) (by omega)
  have hbtL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tL.getD 0) (by omega)
  simp only [compSizeW_ret]
  omega

private theorem implECDF_paperOrShifted_sizeW_le_ratchet {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (shifted b1 : Bool)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (q qep l Δ tStar : ℕ) (mo : Mode) (hΔ : Δ = 3 ∨ Δ = 2) (htStar : tStar < qep + 2)
    (hl : l ≤ tStar) (hmoS : mo.tStar ≤ tStar) (hmoL : mo.tL.getD 0 ≤ tStar)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (80 * bits (ratchetCostBudget q qep) + 15000) 2000
      (14 * bits (ratchetCostBudget q qep) + 5000)) :
    compSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS
      (cond shifted
        (implECDFShiftedPaperGen (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT, smqdfT])
          b1 hk (q + 1) l Δ qep maxForwardJumps tStar (modeCfgEC OO_cka mo) mo.policy .v0 .v1)
        (implECDFPaper (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT, smqdfT])
          hk (q + 1) (2 + 1) qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy .v0 .v1)) ≤
      1050 * bits (ratchetCostBudget q qep) + 250000 := by
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbl := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := l) (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := tStar) (by omega)
  have hbtS := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tStar) (by omega)
  have hbtL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tL.getD 0) (by omega)
  cases shifted <;> dsimp only [cond]
  · rw [show (2 : ℕ) + 1 = 3 from rfl]
    have h0 := implECDFPaper_sizeW_le hk _ 2000 _ (q + 1) qep maxForwardJumps mo hhk
      (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT, smqdfT]) .v0 .v1
    simp only [exprSizeW_v0, exprSizeW_v1] at h0
    omega
  · have h0 := implECDFShiftedPaperGen_sizeW_le b1 hk _ 2000 _ (q + 1) l Δ qep maxForwardJumps
      tStar mo hΔ hhk (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT, smqdfT]) .v0 .v1
    simp only [exprSizeW_v0, exprSizeW_v1] at h0
    omega

private theorem ratchet_df_size_finish {q qep i h f : ℕ}
    (hi : i ≤ 45 * bits (ratchetCostBudget q qep) + 15000)
    (hh : h ≤ 1050 * bits (ratchetCostBudget q qep) + 250000)
    (hf : f ≤ 20 * bits (ratchetCostBudget q qep) + 1000) :
    i + h + f + 600 ≤ reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1150) (by omega) (by omega) (by omega)

theorem redCKAAuthDFShiftedPaperGenProg_size_le
    (q qep Δcka l tStarH t : ℕ) (hΔ : 2 + Δcka = 3 ∨ 2 + Δcka = 2)
    (ht : t < qep + 2) (hl : l ≤ t) (htH : tStarH ≤ t) (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg
      (q + 1) B Δcka qep maxForwardJumps l tStarH t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have hbl := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := l) (by omega)
  have hbtH := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := tStarH) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have htL : mo.tL.getD 0 ≤ t := by dsimp [mo]; omega
  refine ratchet_df_size_finish
    (bind_ret_pair_unit_sizeW_le (K := 9001) (by rdsl_ub!) (by omega))
    (implECDF_paperOrShifted_sizeW_le_ratchet true _ (ckas! CryptoGames.SM.Construction.hooksCKAShiftedC B l tStarH)
      q qep l (2 + Δcka) t mo hΔ ht hl le_rfl htL hqep
      ((hooksCKAShiftedC_sizeBounded B B l tStarH).mono (by omega) le_rfl (by omega)))
    (show compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish ≤ _ from
      authOut_ret_gen_sizeW_le _ _ _ q qep (2 + Δcka) hΔ mo ht htL hqep)

theorem redPRNGAuthDFShiftedPaperGenProg_size_le
    (q qep Δcka l t : ℕ) (authH : Bool) (hΔ : 2 + Δcka = 3 ∨ 2 + Δcka = 2)
    (ht : t < qep + 2) (hl : l ≤ t) (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg
      (q + 1) B Δcka qep maxForwardJumps l t authH
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let mo : Mode := ⟨true, some (l - 1), t⟩
  let moH : Mode := ⟨authH, some (l - 1), t⟩
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hheal := healEpoch_le_add_three (tL := some (l - 1)) (t := t) (by simp; omega)
  have hbtH : bits moH.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (x := healEpoch (some (l - 1))) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have htL : mo.tL.getD 0 ≤ t := by dsimp [mo]; omega
  refine ratchet_df_size_finish
    (bind_ret_pair_unit_sizeW_le (initPRNGEStateC_sizeW_le B moH (.bool false))
      (by simp only [exprSizeW_bool]; dsimp [moH] at *; omega))
    (implECDF_paperOrShifted_sizeW_le_ratchet true _ _ q qep l (2 + Δcka) t mo hΔ ht hl le_rfl
      htL hqep ((hooksPRNGC_sizeBounded B B moH).mono (by dsimp [moH] at *; omega) le_rfl (by omega)))
    (show compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish ≤ _ from
      authOut_ret_gen_sizeW_le _ _ _ q qep (2 + Δcka) hΔ mo ht htL hqep)

theorem redFSAuthDFShiftedPaperGenProg_size_le
    (q qep Δcka j l t : ℕ) (authH : Bool) (hΔ : Δcka = 1 ∨ Δcka = 0)
    (ht : t < qep + 2) (hl : l ≤ t) (hj : j < q) (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg
      (q + 1) B Δcka qep maxForwardJumps j l t authH
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let mo : Mode := ⟨true, some (l - 1), t⟩
  let moH : Mode := ⟨authH, some (l - 1), t⟩
  have hΔ2 : 2 + Δcka = 3 ∨ 2 + Δcka = 2 := by omega
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbj := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := j) (by omega)
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hheal := healEpoch_le_add_three (tL := some (l - 1)) (t := t) (by simp; omega)
  have hbtH : bits moH.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (x := healEpoch (some (l - 1))) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have htL : mo.tL.getD 0 ≤ t := by dsimp [mo]; omega
  refine ratchet_df_size_finish
    (bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) moH j (.bool false))
      (by simp only [exprSizeW_bool]; dsimp [moH] at *; omega))
    (implECDF_paperOrShifted_sizeW_le_ratchet true _ _ q qep l (2 + Δcka) t mo hΔ2 ht hl le_rfl
      htL hqep ((hooksFSC_gen_sizeBounded B (q + 1) B Δcka hΔ moH j).mono
        (by dsimp [moH] at *; omega) le_rfl (by omega)))
    (by
      dsimp only [P, CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg]
      simp only [compSizeW_sample, exprSizeW_unit, ckaSampS]
      omega)

theorem redCKAAuthDFPaperProg_size_le
    (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFPaperProg
      (q + 1) B 1 qep maxForwardJumps tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let mo : Mode := ⟨true, tL, t⟩
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hheal := healEpoch_le_add_three htL
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (x := healEpoch tL) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  refine ratchet_df_size_finish
    (bind_ret_pair_unit_sizeW_le (initCKAEStateC_sizeW_le B mo (.bool false))
      (by simp only [exprSizeW_bool]; omega))
    (implECDF_paperOrShifted_sizeW_le_ratchet false false _ q qep 0 3 t mo (Or.inl rfl) ht
      (Nat.zero_le _) le_rfl htL hqep
      ((hooksCKAC_sizeBounded B B mo).mono (by dsimp [mo] at *; omega) le_rfl (by omega)))
    (show compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish ≤ _ from
      authOut_ret_gen_sizeW_le _ _ _ q qep (2 + 1) (Or.inl rfl) mo ht htL hqep)

theorem redPRNGAuthDFPaperProg_size_le
    (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFPaperProg
      (q + 1) B 1 qep maxForwardJumps tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let mo : Mode := ⟨true, tL, t⟩
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hheal := healEpoch_le_add_three htL
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (x := healEpoch tL) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  refine ratchet_df_size_finish
    (bind_ret_pair_unit_sizeW_le (initPRNGEStateC_sizeW_le B mo (.bool false))
      (by simp only [exprSizeW_bool]; dsimp [mo] at *; omega))
    (implECDF_paperOrShifted_sizeW_le_ratchet false false _ q qep 0 3 t mo (Or.inl rfl) ht
      (Nat.zero_le _) le_rfl htL hqep
      ((hooksPRNGC_sizeBounded B B mo).mono (by dsimp [mo] at *; omega) le_rfl (by omega)))
    (show compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish ≤ _ from
      authOut_ret_gen_sizeW_le _ _ _ q qep (2 + 1) (Or.inl rfl) mo ht htL hqep)

theorem redFSAuthDFPaperProg_size_le
    (q qep j t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSAuthDFPaperProg
      (q + 1) B 1 qep maxForwardJumps j tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 600 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let mo : Mode := ⟨true, tL, t⟩
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbj := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := j) (by omega)
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hheal := healEpoch_le_add_three htL
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (x := healEpoch tL) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  refine ratchet_df_size_finish
    (bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo j (.bool false))
      (by simp only [exprSizeW_bool]; dsimp [mo] at *; omega))
    (implECDF_paperOrShifted_sizeW_le_ratchet false false _ q qep 0 3 t mo (Or.inl rfl) ht
      (Nat.zero_le _) le_rfl htL hqep
      ((hooksFSC_sizeBounded B (q + 1) B mo j).mono (by dsimp [mo] at *; omega) le_rfl (by omega)))
    (by
      dsimp only [P, CryptoGames.SM.Construction.redFSAuthDFPaperProg]
      simp only [compSizeW_sample, exprSizeW_unit, ckaSampS]
      omega)

end DFEngineSizeHelpers

end Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
