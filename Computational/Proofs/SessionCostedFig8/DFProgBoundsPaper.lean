/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8WeightedParts -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase
import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim
import Computational.Proofs.Tactics.RdslBoundTactic
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim -- proof-setup: allow-public-import

/-!
# Cost Bounds for Paper and Shifted Atomic `DeliverForge` Reductions

Compiles the `Paper` and `CasePaper` atomic `DeliverForge` reductions, proves their `GRedBounded`
obligations, and exposes shared shifted/generalized engine cost bounds.-/

public section

namespace Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ops Ty Iface Expr Comp CostedReduction atomicFig8Ops fig8SmIfaceDF
  fig8SmCodecDF ckaTargetIface prngTargetIface fsaeadHeaderIface bits reductionSizeBudget)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded smOpC smSampC smQueryC
  ckaOpC ckaSampC ckaQueryC prngQueryC fsQueryC exprExcessUB compExcessUB
  compCostW_le_cost_add_excessUB cInTransitE_excessUB commitEC_excessUB_le vRecvC_excessUB_le
  modeCfgEC_injectFullE_excessUB optNatLit_excessUB pureEngineExprs_excessUB implEC_excessUB_le
  hooksPRNGC_excessBounded hooksFSC_excessBounded initPRNGEStateC_excessUB_le
  initFSEStateC_excessUB_le)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded authOutE_cost_le
  bits_le_bits_qep_add bits_succ_le hooksFSC_costBounded_linear hooksPRNGC_costBounded
  implEC_cost_le initFSEStateC_cost_le initPRNGEStateC_cost_le v0_cost v1_cost)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound compCostW_le_of_parts
  bits_le_add_one)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound)
open Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
  (challSimDF'PaperProg_size_le redCKAAuthDFPaperProg_size_le redPRNGAuthDFPaperProg_size_le
   redFSAuthDFPaperProg_size_le redCKAAuthDFShiftedPaperGenProg_size_le
   redPRNGAuthDFShiftedPaperGenProg_size_le redFSAuthDFShiftedPaperGenProg_size_le)

section ChallSimDFPaperParts

set_option maxRecDepth 200000

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local notation "simHandleC'DFPaper'" => CryptoGames.SM.simHandleC'DFPaper (init := init)
  (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank)
  (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort) (sampKey := sampKey)
  (sampCoins := sampCoins) (sampRCoins := sampRCoins)

private theorem simHandleC'DFPaper_cost_le' (K qep : ℕ) :
    (simHandleC'DFPaper' K 3 qep).cost ≤ 20 * bits qep + 1800 * K + 17000 := by
  rdsl_ub!

private theorem simHandleC'DFPaper_excessUB_le' (K qep : ℕ) :
    compExcessUB smOpC smSampC smQueryC (simHandleC'DFPaper' K 3 qep) ≤ 400 * K + 1000000 := by
  rdsl_ub!

private theorem challSimDF'PaperProg_parts_le (q qep : ℕ) :
    let P := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro P
  have hi : compCostW smOpC smSampC smQueryC P.init ≤ 700 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (a := 200) (b := 500)
      (by rw [CryptoGames.SM.simInitCDF_cost]; decide)
      (by simp [CryptoGames.SM.simInitCDF, CryptoGames.SM.mMk, smSampC]) (by omega)
  have hf : compCostW smOpC smSampC smQueryC P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (a := 10) (b := 0)
      (by simp only [Comp.cost, v1_cost]; decide) (by rdsl_excess_le) (by omega)
  have hh : compCostW smOpC smSampC smQueryC P.handle ≤ 20 * bits qep + 2200 * (q + 1) + 1017000 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (simHandleC'DFPaper_cost_le' q qep)
      (simHandleC'DFPaper_excessUB_le' q qep) (by omega)
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans
    (const_le_fig8AtomicStepBound (by decide)),
    (Nat.add_le_add_right hh 200000).trans ((le_of_eq (by ring)).trans
      (linear_le_fig8AtomicStepBound (k := 20) (a := 2200) (b := 1217000)
        (q := q) (qep := qep) (by decide) (by decide) (by decide)))⟩

end ChallSimDFPaperParts

section DFEnginePaperAndShiftedParts

set_option maxRecDepth 200000

open _root_.CryptoGames.SM.Construction (Header Mode healEpoch)
open _root_.CryptoGames.SM.Engine (HooksC ConfigEC Policy vpTblTy esTy cGsTy modeCfgEC
  esG esMk cGsMk cGsSt cGsB cGsWin cGsEpoch cGsIdx cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc
  cGsLeaks cGsCorrs cRecPos cLeakE cEpMgmtE cSafeChE cSafeInjE cCompContainsE cCompInsertE
  cCompSetE cTrivialE cTrivialB1E authOutE transmitEC challEC injectEC injectECB1 injectECGen
  deliverForgeEC deliverForgeECB1 deliverForgeECGen cCorrAllowedE cCorrAllowedPaperE corrEC
  corrECPaper corrECShifted corrECShiftedPaper cAfterCorrE cAfterCorrShiftedE leakDoomE
  corrDoomE esH esAbort esSetG esSetH esSetAbort cGsSetWin implEC implECPaper implECDF
  implECDFPaper implECShiftedPaperGen implECDFShiftedPaperGen)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation:max "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d
local notation "hdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqT" => CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqdfT" => CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E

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

theorem implECDFPaper_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (opC : (OO_cka).Op → ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L Δ qep maxSkip : ℕ)
    (cfg : ConfigEC OO_cka) (π : Policy) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqdfT) :
    compCostW opC sC qC (implECDFPaper hk L Δ qep maxSkip cfg π es q) ≤
      compCostW opC sC qC (implECDF hk L Δ qep maxSkip cfg π es q) := by
  let esT := esTy (vpT' γvT svT ssvT rsvT) hsT
  have hca : exprCostW opC (cCorrAllowedPaperE L (esG (.fst
      (.v0 : Expr OO_cka (.prod esT .bool :: .bool :: .prod esT smqT :: smqT :: .prod esT smqdfT :: Γ') _)))
      (.snd .v0)) ≤
      exprCostW opC (cCorrAllowedE L (esG (.fst
        (.v0 : Expr OO_cka (.prod esT .bool :: .bool :: .prod esT smqT :: smqT :: .prod esT smqdfT :: Γ') _)))
        (.snd .v0)) := by
    unfold cCorrAllowedPaperE cCorrAllowedE
    dsimp only [exprCostW]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _) 1
  have hcr : compCostW opC sC qC (corrECPaper hk L π
      (Γ' := .bool :: .prod esT smqT :: smqT :: .prod esT smqdfT :: Γ') (.fst .v1) .v0) ≤
      compCostW opC sC qC (corrEC hk L π
        (Γ' := .bool :: .prod esT smqT :: smqT :: .prod esT smqdfT :: Γ') (.fst .v1) .v0) := by
    unfold corrECPaper corrEC
    dsimp only [compCostW, exprCostW, CryptoGames.SM.orE]
    gcongr
  unfold implECDFPaper implECDF implECPaper implEC
  dsimp only [compCostW, exprCostW]
  gcongr

theorem cAfterCorrShiftedE_cost_le_cAfterCorrE {O' : Ops S_cka} {vpT : Ty S_cka} (L l : ℕ) {Γ'}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (cAfterCorrShiftedE L l s p).cost ≤ (cAfterCorrE L s p).cost + 36 * bits l + 650 := by
  have hl1 := _root_.ReductionDsl.bits_mono (Nat.sub_le l 1)
  have hb1 : bits 1 = 1 := rfl
  simp only [cAfterCorrShiftedE, cAfterCorrE, cGsMk, cLeakE, CryptoGames.SM.maxOptE,
    CryptoGames.SM.maxN, CryptoGames.SM.leN, CryptoGames.SM.boolEq, CryptoGames.SM.otherE,
    CryptoGames.SM.pGet, cRecPos, CryptoGames.SM.posSender, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
    cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.cost, v0_cost, v1_cost,
    Computational.Proofs.ReductionDsl.Fig8SourceCosts.v2_cost, hb1, Nat.reduceAdd]
  omega

theorem corrECShifted_cost_le_corrEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l : ℕ) (π : Policy) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (p : Expr OO_cka Γ' .bool) :
    (corrECShifted hk L l π es p).cost ≤ (corrEC hk L π es p).cost + 72 * bits l + 1300 := by
  let vpT := vpT' γvT svT ssvT rsvT
  let psT := CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γ0 : List (Ty S_cka) := .prod (esTy vpT hsT) .bool :: Γ'
  have hac0 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l
    (Γ' := Γ0) (esG (.fst .v0)) (.snd .v0)
  have hac1 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l
    (Γ' := psT :: .prod (.opt psT) hsT :: Γ0) (esG (.fst .v2)) (.snd .v2)
  simp only [corrECShifted, corrEC, leakDoomE, CryptoGames.SM.orE, esMk, Comp.cost, Expr.cost]
  have hmaxL : ∀ {x y k : ℕ} (a : ℕ), x ≤ y + k → max a x ≤ max a y + k := fun a h => by
    rw [max_add]; exact max_le_max (Nat.le_add_right _ _) h
  have haddR : ∀ {x y k : ℕ} (a : ℕ), x ≤ y + k → x + a ≤ y + a + k := fun a h => by omega
  have haddL : ∀ {x y k : ℕ} (a : ℕ), x ≤ y + k → a + x ≤ a + y + k := fun a h => by omega
  have hboth : ∀ {x1 y1 x2 y2 k1 k2 : ℕ}, x1 ≤ y1 + k1 → x2 ≤ y2 + k2 →
      x1 + x2 ≤ y1 + y2 + (k1 + k2) := fun h1 h2 => by omega
  have hac0' : (cAfterCorrShiftedE L l (esG (.fst .v0)) (.snd .v0) : Expr OO_cka Γ0 _).cost ≤
      (cAfterCorrE L (esG (.fst .v0)) (.snd .v0) : Expr OO_cka Γ0 _).cost + (36 * bits l + 650) := by
    have := hac0; clear * - this; omega
  have hac1' : (cAfterCorrShiftedE L l (esG (.fst .v2)) (.snd .v2) : Expr OO_cka (psT :: .prod (.opt psT) hsT :: Γ0) _).cost ≤
      (cAfterCorrE L (esG (.fst .v2)) (.snd .v2) : Expr OO_cka (psT :: .prod (.opt psT) hsT :: Γ0) _).cost + (36 * bits l + 650) := by
    have := hac1; clear * - this; omega
  have hK : ∀ x : ℕ, x + ((36 * bits l + 650) + (36 * bits l + 650)) = x + 72 * bits l + 1300 :=
    fun x => by clear * -; omega
  rw [← hK]
  apply haddR; apply haddL; apply haddR; apply haddL; apply hmaxL; apply haddR
  apply hboth
  · apply haddR; apply haddR; apply haddR; apply haddR; apply haddR; apply haddL; exact hac0'
  · apply hmaxL; apply haddR; apply haddL; apply haddR; apply haddL; apply hmaxL
    apply haddR; apply haddR; apply haddL; apply haddR; apply haddR; exact hac1'

private theorem add_eq_both {a1 a2 b1 b2 : ℕ} (ha : a1 = a2) (hb : b1 = b2) :
    a1 + b1 + 1 = a2 + b2 + 1 := by omega
private theorem max_eq_right {a1 a2 b c1 c2 : ℕ} (ha : a1 = a2) (hc : c1 = c2) :
    a1 + max b c1 + 1 = a2 + max b c2 + 1 := by omega

theorem transmitEC_cost_2_eq_3 {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L qep : ℕ) (π : Policy) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    (transmitEC hk L 2 qep π es arg).cost = (transmitEC hk L 3 qep π es arg).cost := by
  dsimp only [transmitEC, Comp.cost]
  with_reducible apply add_eq_both rfl
  with_reducible apply max_eq_right rfl
  with_reducible apply max_eq_right <|
    show (cEpMgmtE 2 qep _ _ _).cost = (cEpMgmtE 3 qep _ _ _).cost from rfl
  with_reducible apply max_eq_right rfl
  with_reducible apply add_eq_both rfl
  with_reducible apply max_eq_right rfl
  rfl

theorem challEC_cost_2_eq_3 {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L qep : ℕ) (cfg : ConfigEC OO_cka)
    (π : Policy) {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ'
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    (challEC hk L 2 qep cfg π es arg).cost = (challEC hk L 3 qep cfg π es arg).cost := by
  dsimp only [challEC, Comp.cost]
  with_reducible apply add_eq_both rfl
  with_reducible apply max_eq_right rfl
  with_reducible apply max_eq_right <|
    show (cEpMgmtE 2 qep _ _ _).cost = (cEpMgmtE 3 qep _ _ _).cost from rfl
  with_reducible apply max_eq_right <|
    show (CryptoGames.SM.orE (.not (cSafeChE 2 _ _)) _).cost =
      (CryptoGames.SM.orE (.not (cSafeChE 3 _ _)) _).cost from rfl
  with_reducible apply max_eq_right rfl
  with_reducible apply add_eq_both rfl
  with_reducible apply max_eq_right rfl
  rfl

private theorem implEC_cost_arith
    {c d e f g h1 h2 i j m tr2 tr3 ch2 ch3 del inj2 inj3 cr0 cr1 cr2 bl bt : ℕ}
    (htr : tr2 = tr3) (hch : ch2 = ch3) (hij : inj2 ≤ inj3 + (bt + 81))
    (hcr0 : cr0 ≤ cr1) (hcr1 : cr1 ≤ cr2 + 72 * bl + 1300) :
    c + (d + max (e + max (f + max
      (g + max (tr2 + h1 + 1) (ch2 + h2 + 1) + 1) (del + i + 1) + 1)
      (inj2 + j + 1) + 1) (cr0 + m + 1) + 1) + 1 ≤
    c + (d + max (e + max (f + max
      (g + max (tr3 + h1 + 1) (ch3 + h2 + 1) + 1) (del + i + 1) + 1)
      (inj3 + j + 1) + 1) (cr2 + m + 1) + 1) + 1 + 72 * bl + bt + 1400 := by
  subst htr; subst hch
  set K := 72 * bl + bt + 1400
  have hK : 72 * bl + bt + 1400 = K := rfl
  have h1' : inj2 + j + 1 ≤ inj3 + j + 1 + K := by clear * - hij; omega
  have h2' : cr0 + m + 1 ≤ cr2 + m + 1 + K := by clear * - hcr0 hcr1; omega
  have h3 : max (f + max (g + max (tr2 + h1 + 1) (ch2 + h2 + 1) + 1) (del + i + 1) + 1)
      (inj2 + j + 1) ≤
      max (f + max (g + max (tr2 + h1 + 1) (ch2 + h2 + 1) + 1) (del + i + 1) + 1)
        (inj3 + j + 1) + K := by
    rw [max_add]
    exact max_le_max (Nat.le_add_right _ _) h1'
  have h4 : max (e + max (f + max (g + max (tr2 + h1 + 1) (ch2 + h2 + 1) + 1) (del + i + 1) + 1)
        (inj2 + j + 1) + 1) (cr0 + m + 1) ≤
      max (e + max (f + max (g + max (tr2 + h1 + 1) (ch2 + h2 + 1) + 1) (del + i + 1) + 1)
        (inj3 + j + 1) + 1) (cr2 + m + 1) + K := by
    rw [max_add]
    exact max_le_max (by
      have := Nat.add_le_add_right (Nat.add_le_add_left h3 e) 1
      clear * - this; omega) h2'
  clear * - h4 hK; omega

private theorem implECShiftedPaperGen_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l Δ qep maxSkip tStar : ℕ)
    (cfg : ConfigEC OO_cka) (π : Policy) (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqT) :
    (implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π es q).cost ≤
      (implEC hk L 3 qep maxSkip cfg π es q).cost + 72 * bits l + bits tStar + 1400 := by
  let Γ_base := .prod (esTy (vpT' γvT svT ssvT rsvT) hsT) smqT :: Γ'
  let smQ1 := match smqT with | .sum a _ => a | t => t
  let smQ2 := match smQ1 with | .sum a _ => a | t => t
  let smQ3 := match smQ2 with | .sum a _ => a | t => t
  let trQ := match smQ3 with | .sum a _ => a | t => t
  let chQ := match smQ3 with | .sum _ b => b | t => t
  have hcr0 := CryptoGames.SM.Engine.corrECShiftedPaper_cost_le hk L l π
    (Γ' := .bool :: Γ_base) (.fst .v1) .v0
  have hcr1 := corrECShifted_cost_le_corrEC hk L l π (Γ' := .bool :: Γ_base) (.fst .v1) .v0
  rcases hbΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [implECShiftedPaperGen, implEC, Comp.cost]
    with_reducible exact implEC_cost_arith rfl rfl (Nat.le_add_right _ _) hcr0 hcr1
  · have htr := transmitEC_cost_2_eq_3 hk L qep π
      (Γ' := trQ :: smQ3 :: smQ2 :: smQ1 :: Γ_base) (.fst .v4) .v0
    have hch := challEC_cost_2_eq_3 hk L qep cfg π
      (Γ' := chQ :: smQ3 :: smQ2 :: smQ1 :: Γ_base) (.fst .v4) .v0
    have hij := CryptoGames.SM.Engine.injectECB1_cost_le_injectEC hk L qep tStar cfg
      (Γ' := .prod .bool hdrCtT :: smQ1 :: Γ_base) (.fst .v2) .v0
    dsimp only [implECShiftedPaperGen, implEC, injectECGen, Comp.cost]
    simp only [↓reduceIte]
    with_reducible exact implEC_cost_arith htr hch hij hcr0 hcr1

theorem deliverForgeECGen_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L Δ qep tStar : ℕ)
    (mo : Mode) (hhk : HooksCostBounded hk H) (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod hdrCtT hdrCtT))) :
    (deliverForgeECGen b1 hk L Δ qep tStar (modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + bits qep + bits mo.tStar + bits tStar + 4300 := by
  have hdf := DFProgBoundsBase.deliverForgeEC_cost_le hk H L qep mo hhk es arg
  rcases hbΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [deliverForgeECGen, Bool.false_eq_true, ↓reduceIte]
    omega
  · have hb := CryptoGames.SM.Engine.deliverForgeECB1_cost_le_deliverForgeEC hk L qep tStar
      (modeCfgEC OO_cka mo) es arg
    simp only [deliverForgeECGen, ↓reduceIte]
    omega

theorem deliverForgeECGen_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep tStar : ℕ) (mo : Mode) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod hdrCtT hdrCtT))) :
    compExcessUB (ckaOpC B0) sC qC
      (deliverForgeECGen b1 hk L Δ qep tStar (modeCfgEC OO_cka mo) es arg) ≤
      60 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) +
        2 * Ho + Hr + 500 * L + 2000 := by
  cases b1 <;>
    rdsl_ub! keeping [CryptoGames.SM.Engine.cInTransitE, CryptoGames.SM.Engine.hdrEqE,
        CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.commitEC, modeCfgEC]
      using [cInTransitE_excessUB (vpT := vpT' γvT svT ssvT rsvT) B0 L,
        DFProgBoundsBase.hdrEqE_excessUB B0,
        vRecvC_excessUB_le hk Ho Hs Hr hhk, commitEC_excessUB_le hk Ho Hs Hr L hhk,
        modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo]

set_option linter.unusedSimpArgs false in
theorem corrECShiftedPaper_excessUB_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L l : ℕ) (π : Policy) {Γ'} (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (p : Expr OO_cka Γ' .bool) :
    compExcessUB (ckaOpC B0) sC qC (corrECShiftedPaper hk L l π es p) =
      compExcessUB (ckaOpC B0) sC qC (corrEC hk L π es p) := by
  cases π.auth <;>
    simp only [corrECShiftedPaper, corrEC, ↓reduceIte, Bool.false_eq_true, cCorrAllowedPaperE,
      cCorrAllowedE, cCompContainsE, cCompInsertE, cCompSetE, cAfterCorrShiftedE, cAfterCorrE,
      leakDoomE, corrDoomE, cLeakE, esMk, esG, esH, esAbort, esSetAbort, cGsMk, cGsSt, cGsB, cGsWin,
      cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cRecPos,
      CryptoGames.SM.pGet, CryptoGames.SM.pSet, CryptoGames.SM.orE, CryptoGames.SM.otherE,
      CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.maxOptE, CryptoGames.SM.ltOptE,
      CryptoGames.SM.boolEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
      CryptoGames.SM.posIdx, optNatLit_excessUB, rdsl_excess, Nat.add_zero, Nat.zero_add,
      Nat.mul_zero]

set_option linter.unusedSimpArgs false in
theorem injectECGen_excessUB_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L Δ qep tStar : ℕ) (cfg : ConfigEC OO_cka) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtT)) :
    compExcessUB (ckaOpC B0) sC qC (injectECGen b1 hk L Δ qep tStar cfg es arg) =
      compExcessUB (ckaOpC B0) sC qC (injectEC hk L 3 qep cfg es arg) := by
  cases b1 <;>
    simp only [injectECGen, injectEC, injectECB1, Bool.false_eq_true, ↓reduceIte, cSafeInjE,
      cCompContainsE, cTrivialE, cTrivialB1E, esMk, esG, esH, esAbort, esSetG, esSetH, cGsSetWin,
      cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc,
      cGsLeaks, cGsCorrs, cRecPos, CryptoGames.SM.pGet, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
      CryptoGames.SM.otherE, CryptoGames.SM.leN, CryptoGames.SM.minN, CryptoGames.SM.healedByE,
      CryptoGames.SM.posEq, CryptoGames.SM.boolEq, CryptoGames.SM.posSender,
      CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, rdsl_excess, Nat.add_zero, Nat.zero_add,
      Nat.mul_zero]

private theorem implECShiftedPaperGen_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L l Δ qep maxSkip tStar : ℕ) (mo : Mode)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smqT)
    (hes : exprExcessUB (ckaOpC B0) es = 0) (hq : exprExcessUB (ckaOpC B0) q = 0) :
    compExcessUB (ckaOpC B0) sC qC
      (implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar (modeCfgEC OO_cka mo) mo.policy es q) ≤
      7 * Ho + 2 * Hs + 2 * Hr + 300 * L + 40000 := by
  let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  let Γ_base : List (Ty S_cka) := .prod (esTy (vpT' γvT svT ssvT rsvT) hsT) smqT :: Γ'
  let Γ_s1 : List (Ty S_cka) := .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γ_base
  let Γ_s3 : List (Ty S_cka) := .sum trQ chQ :: .sum (.sum trQ chQ) dlQ :: Γ_s1
  have htr : compExcessUB (ckaOpC B0) sC qC
      (transmitEC hk L Δ qep mo.policy (Γ' := trQ :: Γ_s3) (.fst .v4) .v0) =
      compExcessUB (ckaOpC B0) sC qC
        (transmitEC hk L 3 qep mo.policy (Γ' := trQ :: Γ_s3) (.fst .v4) .v0) := rfl
  have hch : compExcessUB (ckaOpC B0) sC qC
      (challEC hk L Δ qep (modeCfgEC OO_cka mo) mo.policy (Γ' := chQ :: Γ_s3) (.fst .v4) .v0) =
      compExcessUB (ckaOpC B0) sC qC
        (challEC hk L 3 qep (modeCfgEC OO_cka mo) mo.policy (Γ' := chQ :: Γ_s3) (.fst .v4) .v0) := rfl
  have hcr := corrECShiftedPaper_excessUB_eq (B0 := B0) (sC := sC) (qC := qC) hk L l mo.policy
    (Γ' := .bool :: Γ_base) (.fst .v1) .v0
  have hij := injectECGen_excessUB_eq (B0 := B0) (sC := sC) (qC := qC) b1 hk L Δ qep tStar
    (modeCfgEC OO_cka mo) (Γ' := dlQ :: Γ_s1) (.fst .v2) .v0
  have hEq : compExcessUB (ckaOpC B0) sC qC
      (implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar (modeCfgEC OO_cka mo) mo.policy es q) =
      compExcessUB (ckaOpC B0) sC qC
        (implEC hk L 3 qep maxSkip (modeCfgEC OO_cka mo) mo.policy es q) := by
    simp only [implECShiftedPaperGen, implEC, rdsl_excess, htr, hch, hij, hcr]
  rw [hEq]
  have hBase := implEC_excessUB_le hk Ho Hs Hr L qep maxSkip mo hhk es q
  rw [hes, hq] at hBase
  omega

private theorem implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)}
    {qC : I'.Tag → ℕ} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep l Δ : ℕ) (mo : Mode)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar) (hl : l ≤ mo.tStar)
    (hhkC : HooksCostBounded hk (let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
      320 * L + 10 * bits qep + B + 2500))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (300 * (q + 1) + 250000) 2000000
      (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
        6 * bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (implECDFShiftedPaperGen b1 hk (q + 1) l Δ qep maxForwardJumps mo.tStar
        (modeCfgEC OO_cka mo) mo.policy
        (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT, smqdfT]) .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qep := by
  let esT := esTy (vpT' γvT svT ssvT rsvT) hsT
  let dfqT : Ty S_cka := .prod .bool (.prod hdrCtT hdrCtT)
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  let H := 320 * L + 10 * bits qep + B + 2500
  let Ho := 300 * L + 250000
  let Hs := 2000000
  let Hr := 500 * L + 40 * B + 6 * bits B + 5700000
  let Γ0 : List (Ty S_cka) := .prod esT smqdfT :: [esT, smqdfT]
  have hmfj : maxForwardJumps ≤ 25000 := le_rfl
  have htStar_bits := bits_le_bits_qep_add (x := mo.tStar) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := mo.tL.getD 0) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hbB := bits_le_add_one B
  have hC1_0 := implECShiftedPaperGen_cost_le b1 hk L l Δ qep maxForwardJumps mo.tStar
    (modeCfgEC OO_cka mo) mo.policy hbΔ (Γ' := smqT :: Γ0) (.fst .v1) .v0
  have hC1_1 := implEC_cost_le hk H L qep maxForwardJumps mo hhkC (Γ' := smqT :: Γ0) (.fst .v1) .v0
  simp only [v0_cost, v1_cost, Expr.cost, Nat.reduceAdd] at hC1_1
  have hmul : L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) ≤ L * (3 * bits qep + 60) :=
    Nat.mul_le_mul_left L (by omega)
  have hE1 := implECShiftedPaperGen_excessUB_le (B0 := B) b1 hk Ho Hs Hr L l Δ qep maxForwardJumps
    mo.tStar mo hhkE (Γ' := smqT :: Γ0) (.fst .v1) .v0 rfl rfl
  have hW1 := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC qC
    (implECShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
      mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0)
  have hC2 := deliverForgeECGen_cost_le b1 hk H L Δ qep mo.tStar mo hhkC hbΔ
    (Γ' := dfqT :: Γ0) (.fst .v1) .v0
  simp only [v0_cost, v1_cost, Expr.cost, Nat.reduceAdd] at hC2
  have hE2 := deliverForgeECGen_excessUB_le (B0 := B) b1 hk Ho Hs Hr L Δ qep mo.tStar mo hhkE
    (Γ' := dfqT :: Γ0) (.fst .v1) .v0
  simp only [rdsl_excess] at hE2
  have hW2 := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC qC
    (deliverForgeECGen b1 hk L Δ qep mo.tStar (modeCfgEC OO_cka mo)
      (Γ' := dfqT :: Γ0) (.fst .v1) .v0)
  have hOuter : compCostW (ckaOpC B) ckaSampC qC
      (implECDFShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
        mo.policy (Γ' := [esT, smqdfT]) .v0 .v1) ≤
      max (compCostW (ckaOpC B) ckaSampC qC
        (implECShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
          mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0))
        (compCostW (ckaOpC B) ckaSampC qC
          (deliverForgeECGen b1 hk L Δ qep mo.tStar (modeCfgEC OO_cka mo)
            (Γ' := dfqT :: Γ0) (.fst .v1) .v0)) + 20 := by
    dsimp only [implECDFShiftedPaperGen, compCostW, exprCostW, Expr.v0, Expr.v1]
    generalize compCostW (ckaOpC B) ckaSampC qC
      (implECShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
        mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0) = w1
    generalize compCostW (ckaOpC B) ckaSampC qC
      (deliverForgeECGen b1 hk L Δ qep mo.tStar (modeCfgEC OO_cka mo)
        (Γ' := dfqT :: Γ0) (.fst .v1) .v0) = w2
    clear * -
    omega
  unfold fig8AtomicStepBound
  dsimp only [L, B, H, Ho, Hs, Hr] at hOuter hW1 hW2 hC1_0 hC1_1 hE1 hC2 hE2 hmul hbB ⊢
  generalize compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (implECDFShiftedPaperGen b1 hk (q + 1) l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
      mo.policy (Γ' := [esT, smqdfT]) .v0 .v1) = w0 at hOuter ⊢
  generalize compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (implECShiftedPaperGen b1 hk (q + 1) l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
      mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0) = w1 at hOuter hW1
  generalize compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (deliverForgeECGen b1 hk (q + 1) Δ qep mo.tStar (modeCfgEC OO_cka mo)
      (Γ' := dfqT :: Γ0) (.fst .v1) .v0) = w2 at hOuter hW2
  generalize (implECShiftedPaperGen b1 hk (q + 1) l Δ qep maxForwardJumps mo.tStar
    (modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0).cost = c1 at hC1_0 hW1
  generalize (implEC hk (q + 1) 3 qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy
    (Γ' := smqT :: Γ0) (.fst .v1) .v0).cost = c1b at hC1_0 hC1_1
  generalize compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (implECShiftedPaperGen b1 hk (q + 1) l Δ qep maxForwardJumps mo.tStar (modeCfgEC OO_cka mo)
      mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0) = e1 at hE1 hW1
  generalize (deliverForgeECGen b1 hk (q + 1) Δ qep mo.tStar (modeCfgEC OO_cka mo)
    (Γ' := dfqT :: Γ0) (.fst .v1) .v0).cost = c2 at hC2 hW2
  generalize compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (deliverForgeECGen b1 hk (q + 1) Δ qep mo.tStar (modeCfgEC OO_cka mo)
      (Γ' := dfqT :: Γ0) (.fst .v1) .v0) = e2 at hE2 hW2
  generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hE1 hE2 hbB
  generalize (q + 1) * (maxForwardJumps + 1) = Bv at hC1_1 hE1 hC2 hE2 hbB ⊢
  generalize (q + 1) * (3 * bits qep + 60) = Lbq at hmul ⊢
  generalize bits qep = bqep at htStar_bits htL_bits hl_bits hC1_1 hC2 ⊢
  generalize bits mo.tStar = btS at htStar_bits hC1_0 hC1_1 hC2 hmul
  generalize bits (mo.tL.getD 0) = btL at htL_bits hC1_1 hmul
  generalize bits l = bl at hl_bits hC1_0
  clear * - hmfj htStar_bits htL_bits hl_bits hbB hOuter hW1 hW2 hC1_0 hC1_1 hE1 hC2 hE2 hmul
  omega

private theorem hooksCKAShiftedC_costBounded (B l tStar : ℕ) :
    HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksCKAShiftedC B l tStar)
      (5 * bits l + bits tStar + (B + 1) + 530) where
  startSend_le _ _ _ _ _ _ _ := by
    have h1 := bits_succ_le l
    have h2 := bits_succ_le (l + 1)
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub! using [h1, h2]
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by
    have hB := _root_.ReductionDsl.bits_le_succ B
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub! using [hB]
  commit_le _ _ _ _ _ := by
    have h1 := bits_succ_le l
    have h2 := bits_succ_le (l + 1)
    dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]
    rdsl_ub! using [h1, h2]
  reveal_le _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!

private theorem hooksCKAShiftedC_excessBounded (B0 B l tStar : ℕ) :
    HooksExcessBounded B0 ckaSampC ckaQueryC
      (ckas! CryptoGames.SM.Construction.hooksCKAShiftedC B l tStar)
      5000 400000 (20 * B0 + 3 * bits B + 2710000) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAShiftedC]; rdsl_ub!

private theorem hooksFSC_zero_costBounded (L B : ℕ) (mo : Mode) (j : ℕ) :
    HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksFSC L B 0 mo j)
      (300 * L + 20 * (j + 1) + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 2110) := by
  have h1 : HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo j) _ :=
    hooksFSC_costBounded_linear L B mo j
  refine ⟨h1.startSend_le, h1.startRecv_le, fun h ctx p t ss hdr m pair => ?_,
    h1.fsRecv_le, h1.commit_le, h1.reveal_le⟩
  have hsc : ∀ {O' : Ops S_cka} {Γ''}
      (sE : Expr O' Γ'' (cGsTy (CryptoGames.SM.Construction.fsVpTy KC Γ CCoins T I KR RSt K SS RS M E))) pE,
      (cSafeChE 2 sE pE).cost = (cSafeChE 3 sE pE).cost := fun _ _ => rfl
  have hEq : ((ckas! CryptoGames.SM.Construction.hooksFSC L B 0 mo j).fsSend h ctx p t ss hdr m pair).cost =
      ((ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo j).fsSend h ctx p t ss hdr m pair).cost := by
    unfold CryptoGames.SM.Construction.hooksFSC CryptoGames.SM.Construction.fsFsSendC
    dsimp only [Comp.cost, Expr.cost, Nat.reduceAdd]
    rw [hsc]
  rw [hEq]
  exact h1.fsSend_le h ctx p t ss hdr m pair

private theorem authOut_shifted_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka} (B q qep Δ l t : ℕ)
    (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ) (hΔ : Δ = 3 ∨ Δ = 2)
    (ht : t < qep + 2) (hl : l ≤ t) :
    compCostW (ckaOpC B) sC qC
      (Comp.ret (O := OO_cka) (I := I') (Γ := [esTy vpT hsT, .bool])
        (authOutE (q + 1) Δ ({ auth := true, tL := some (l - 1), tStar := t } : Mode).policy .v0)) ≤
      2 * bits qep + 100 * (q + 1) + 500 := by
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have hl1_bits := bits_le_bits_qep_add (x := l - 1) (qep := qep) (by omega)
  have hEq : (authOutE (q + 1) Δ mo.policy (Γ' := [esTy vpT hsT, .bool]) (O' := OO_cka) .v0).cost =
      (authOutE (q + 1) 3 mo.policy (Γ' := [esTy vpT hsT, .bool]) (O' := OO_cka) .v0).cost ∧
      exprExcessUB (ckaOpC B) (authOutE (q + 1) Δ mo.policy (Γ' := [esTy vpT hsT, .bool]) (O' := OO_cka) .v0) =
        exprExcessUB (ckaOpC B) (authOutE (q + 1) 3 mo.policy (Γ' := [esTy vpT hsT, .bool]) (O' := OO_cka) .v0) := by
    rcases hΔ with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hfC0 := authOutE_cost_le (O' := OO_cka) (vpT := vpT) (hsT := hsT) (q + 1) mo.policy
    (Γ' := [esTy vpT hsT, .bool]) .v0
  have hfE0 := (pureEngineExprs_excessUB (ckaOpC B) (q + 1) 3 0 mo.policy
    (Γ' := [esTy vpT hsT, .bool]) (Expr.v0 (O := OO_cka) (t := esTy vpT hsT))).1
  dsimp only [mo, Mode.policy, Option.getD_some] at hEq hfC0 hfE0 ⊢
  refine compCostW_le_of_parts (a := 2 * bits qep + 100 * (q + 1) + 500) (b := 0) ?_ ?_ (by omega)
  · simp only [Comp.cost, v0_cost, hEq.1] at hfC0 ⊢
    omega
  · rdsl_excess_le [hEq.2, hfE0]

private theorem redCKAAuthDFShiftedPaperGenProg_parts_le (q qep Δcka l tStarH t : ℕ)
    (hbΔ : (decide (Δcka = 0) = false ∧ 2 + Δcka = 3) ∨ (decide (Δcka = 0) = true ∧ 2 + Δcka = 2))
    (ht : t < qep + 2) (hl : l ≤ t) (htH : tStarH ≤ t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg
      L B Δcka qep maxForwardJumps l tStarH t
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have hl_bits := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have htSH_bits := bits_le_bits_qep_add (x := tStarH) (qep := qep) (by omega)
  have hhkC := (ckas! hooksCKAShiftedC_costBounded B l tStarH).mono (H' := 320 * L + 10 * bits qep + B + 2500) (by omega)
  have hhkE := (ckas! hooksCKAShiftedC_excessBounded B B l tStarH).mono
    (Ho' := 300 * L + 250000) (Hs' := 2000000)
    (Hr' := 500 * L + 40 * B + 6 * bits B + 5700000) (by omega) (by decide) (by omega)
  refine ⟨?_, ?_⟩
  · have hi : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 4000 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg]
      exact compCostW_le_of_parts (a := 820) (b := 3010) (by rdsl_ub!) (by rdsl_ub!) (by decide)
    have hf : compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish ≤
        2 * bits qep + 100 * (q + 1) + 500 :=
      authOut_shifted_costW_le B q qep (2 + Δcka) l t ckaSampC ckaQueryC
        (hbΔ.imp And.right And.right) ht hl
    exact (Nat.add_le_add (Nat.add_le_add hi hf) le_rfl).trans ((le_of_eq (by ring)).trans
      (linear_le_fig8AtomicStepBound (k := 2) (a := 100) (b := 104500)
        (by decide) (by decide) (by decide)))
  · dsimp only [P, L, B, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg]
    exact implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound
      (decide (Δcka = 0)) _ q qep l (2 + Δcka) mo hbΔ ht (by simp [mo]; omega) hl hhkC hhkE

private theorem redPRNGAuthDFShiftedPaperGenProg_parts_le (q qep Δcka l t : ℕ) (authH : Bool)
    (hbΔ : ((!authH) = false ∧ 2 + Δcka = 3) ∨ ((!authH) = true ∧ 2 + Δcka = 2))
    (ht : t < qep + 2) (hl : l ≤ t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg
      L B Δcka qep maxForwardJumps l t authH
    compCostW (ckaOpC B) ckaSampC prngQueryC P.init +
        compCostW (ckaOpC B) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  let moH : Mode := ⟨authH, some (l - 1), t⟩
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_bits := bits_le_bits_qep_add (x := moH.tH) (qep := qep) (by
    cases authH <;> simp only [moH, Mode.tH, healEpoch] <;> omega)
  have hhkC := (ckas! hooksPRNGC_costBounded B moH).mono (H' := 320 * L + 10 * bits qep + B + 2500)
    (by dsimp only [moH] at ht_bits htH_bits ⊢; omega)
  have hhkE := (ckas! hooksPRNGC_excessBounded B B moH).mono
    (Ho' := 300 * L + 250000) (Hs' := 2000000)
    (Hr' := 500 * L + 40 * B + 6 * bits B + 5700000) (by omega) (by decide) (by omega)
  refine ⟨?_, ?_⟩
  · have hi : compCostW (ckaOpC B) ckaSampC prngQueryC P.init ≤ 5 * bits qep + 5000 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg,
        CryptoGames.PRFPRNG.prngOps]
      have hiC := ckas! initPRNGEStateC_cost_le moH (Γ' := [.unit]) (.bool false)
      have hiE := ckas! initPRNGEStateC_excessUB_le B moH (Γ' := [.unit]) (.bool false)
      refine compCostW_le_of_parts (a := 5 * bits qep + 1000) (b := 3300) ?_ ?_ (by omega)
      · simp only [Comp.cost, Expr.cost, v0_cost] at hiC ⊢
        dsimp only [moH] at ht_bits htH_bits hiC
        omega
      · simp only [rdsl_excess] at hiE ⊢
        dsimp only [moH] at hiE
        omega
    have hf : compCostW (ckaOpC B) ckaSampC prngQueryC P.finish ≤
        2 * bits qep + 100 * (q + 1) + 500 :=
      authOut_shifted_costW_le B q qep (2 + Δcka) l t ckaSampC prngQueryC
        (hbΔ.imp And.right And.right) ht hl
    exact (Nat.add_le_add (Nat.add_le_add hi hf) le_rfl).trans ((le_of_eq (by ring)).trans
      (linear_le_fig8AtomicStepBound (k := 7) (a := 100) (b := 105500)
        (by decide) (by decide) (by decide)))
  · dsimp only [P, L, B, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg,
      CryptoGames.PRFPRNG.prngOps]
    exact implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound
      (!authH) _ q qep l (2 + Δcka) mo hbΔ ht (by simp [mo]; omega) hl hhkC hhkE

private theorem redFSAuthDFShiftedPaperGenProg_parts_le (q qep Δcka j l t : ℕ) (authH : Bool)
    (hbΔ : ((!authH) = false ∧ Δcka = 1) ∨ ((!authH) = true ∧ Δcka = 0))
    (ht : t < qep + 2) (hl : l ≤ t) (hj : j < q) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg
      L B Δcka qep maxForwardJumps j l t authH
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  let moH : Mode := ⟨authH, some (l - 1), t⟩
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have ht_bits := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_bits := bits_le_bits_qep_add (x := moH.tH) (qep := qep) (by
    cases authH <;> simp only [moH, Mode.tH, healEpoch] <;> omega)
  have hjL : j + 1 ≤ L := by omega
  have hhkC : HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksFSC L B Δcka moH j)
      (320 * L + 10 * bits qep + B + 2500) := by
    have h20 : 20 * (j + 1) ≤ 20 * L := Nat.mul_le_mul_left 20 hjL
    rcases hbΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hooksFSC_costBounded_linear L B moH j).mono
        (by dsimp only [moH] at ht_bits htH_bits ⊢; omega)
    · exact (hooksFSC_zero_costBounded L B moH j).mono
        (by dsimp only [moH] at ht_bits htH_bits ⊢; omega)
  have hhkE : HooksExcessBounded B ckaSampC fsQueryC
      (ckas! CryptoGames.SM.Construction.hooksFSC L B Δcka moH j)
      (300 * L + 250000) 2000000 (500 * L + 40 * B + 6 * bits B + 5700000) := by
    have h1 := ckas! hooksFSC_excessBounded B L B moH j
    rcases hbΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h1
    · exact ⟨h1.startSend_le, h1.startRecv_le, h1.fsSend_le, h1.fsRecv_le, h1.commit_le, h1.reveal_le⟩
  have hbΔ' : ((!authH) = false ∧ 2 + Δcka = 3) ∨ ((!authH) = true ∧ 2 + Δcka = 2) := by
    rcases hbΔ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, rfl⟩
  refine ⟨?_, ?_⟩
  · have hi : compCostW (ckaOpC B) ckaSampC fsQueryC P.init ≤ 4 * bits qep + 500 * (q + 1) + 8000 := by
      dsimp only [P, CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg,
        CryptoGames.PRFPRNG.prngOps]
      have hiC := ckas! initFSEStateC_cost_le L moH j (Γ' := [.unit]) (.bool false)
      have hiE := ckas! initFSEStateC_excessUB_le B L moH j (Γ' := [.unit]) (.bool false)
      refine compCostW_le_of_parts (a := 4 * bits qep + 220 * L + 2100) (b := 200 * L + 5100)
        ?_ ?_ (by dsimp only [L]; omega)
      · have h12 : 12 * (j + 1) ≤ 12 * L := Nat.mul_le_mul_left 12 hjL
        simp only [Comp.cost, Expr.cost, v0_cost] at hiC ⊢
        dsimp only [moH] at ht_bits htH_bits hiC
        omega
      · simp only [rdsl_excess] at hiE ⊢
        dsimp only [moH] at hiE
        omega
    have hf : compCostW (ckaOpC B) ckaSampC fsQueryC P.finish ≤ 300 := by
      dsimp only [P, CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg,
        CryptoGames.PRFPRNG.prngOps]
      exact compCostW_le_of_parts (a := 10) (b := 210)
        (by simp only [Comp.cost, Expr.cost]; decide) (by rdsl_excess_le [ckaSampC]) (by decide)
    exact (Nat.add_le_add (Nat.add_le_add hi hf) le_rfl).trans ((le_of_eq (by ring)).trans
      (linear_le_fig8AtomicStepBound (k := 4) (a := 500) (b := 108300)
        (by decide) (by decide) (by decide)))
  · dsimp only [P, L, B, CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg,
      CryptoGames.PRFPRNG.prngOps]
    exact implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound
      (!authH) _ q qep l (2 + Δcka) mo hbΔ' ht (by simp [mo]; omega) hl hhkC hhkE

private theorem redCKAAuthDFShiftedPaperGenProg_totalQueries_le
    (L B Δcka qep maxSkip l tStarH t q : ℕ) :
    (ckas! CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg
      L B Δcka qep maxSkip l tStarH t).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  dsimp only [CostedReduction.totalQueries,
    CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg, Comp.queries]
  rw [CryptoGames.SM.Construction.implECDFShiftedPaper_hooksCKAShiftedC_queries]
  simp only [CryptoGames.SM.Construction.initCKAShiftedEStateC, Comp.queries]
  omega

private theorem redPRNGAuthDFShiftedPaperGenProg_totalQueries_le
    (L B Δcka qep maxSkip l t : ℕ) (authH : Bool) (q : ℕ) :
    (ckas! CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg
      L B Δcka qep maxSkip l t authH).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  dsimp only [CostedReduction.totalQueries,
    CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg, Comp.queries]
  rw [CryptoGames.SM.Construction.initPRNGEStateC_queries,
    CryptoGames.SM.Construction.implECDFShiftedPaper_hooksPRNGC_queries]
  omega

private theorem redFSAuthDFShiftedPaperGenProg_totalQueries_le
    (L B Δcka qep maxSkip j l t : ℕ) (authH : Bool) (q : ℕ) :
    (ckas! CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg
      L B Δcka qep maxSkip j l t authH).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  dsimp only [CostedReduction.totalQueries,
    CryptoGames.SM.Construction.redFSAuthDFShiftedPaperGenProg, Comp.queries]
  rw [CryptoGames.SM.Construction.initFSEStateC_queries,
    CryptoGames.SM.Construction.implECDFShiftedPaper_hooksFSC_queries]
  omega

end DFEnginePaperAndShiftedParts

section ConcretePaperAtomicProgs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local instance : Inhabited Pt := ⟨0⟩

local notation "Fig8SpecDF'" =>
  CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

@[expose] def challSimDF'PaperAtomicProg (qep q : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIfaceDF ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  Bundles.compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam
    (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep)

@[expose] def redCKAAuthDFPaperAtomicProg (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFPaperProg (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redCKAAuthDFCasePaperAtomicProg (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (if 2 ≤ t ∧ tL = some (t - 2) then
      CryptoGames.SM.Construction.redCKAAuthDFShiftedDir2PaperProg
        (q + 1) B0 qep maxForwardJumps (t - 1) t
    else if 3 ≤ t ∧ tL = some (t - 3) then
      CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg
        (q + 1) B0 1 qep maxForwardJumps (t - 2) t
    else
      CryptoGames.SM.Construction.redCKAAuthDFPaperProg
        (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redPRNGAuthDFPaperAtomicProg (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFPaperProg (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redPRNGAuthDFCasePaperAtomicProg (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (if 2 ≤ t ∧ tL = some (t - 2) then
      CryptoGames.SM.Construction.redPRNGAuthDFShiftedDir2PaperProg
        (q + 1) B0 qep maxForwardJumps (t - 1) t
    else if 3 ≤ t ∧ tL = some (t - 3) then
      CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperProg
        (q + 1) B0 1 qep maxForwardJumps (t - 2) t
    else
      CryptoGames.SM.Construction.redPRNGAuthDFPaperProg
        (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redFSAuthDFPaperAtomicProg (qep q j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redFSAuthDFPaperProg (q + 1) B0 1 qep maxForwardJumps j tL t)

@[expose] def redFSAuthDFCasePaperAtomicProg (qep q j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      Fig8SpecDF' (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (if 2 ≤ t ∧ tL = some (t - 2) then
      CryptoGames.SM.Construction.redFSAuthDFShiftedDir2PaperProg
        (q + 1) B0 qep maxForwardJumps j (t - 1) t
    else if 3 ≤ t ∧ tL = some (t - 3) then
      CryptoGames.SM.Construction.redFSAuthDFShiftedPaperProg
        (q + 1) B0 1 qep maxForwardJumps j (t - 2) t
    else
      CryptoGames.SM.Construction.redFSAuthDFPaperProg
        (q + 1) B0 1 qep maxForwardJumps j tL t)

theorem challSimDF'PaperAtomicProg_gRedBounded (qep q : ℕ)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (challSimDF'PaperAtomicProg Dh encPt C ℓ encT idOf lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) :=
  DFProgBoundsBase.compileSmDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam
    (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep) q qep q
    (challSimDF'PaperProg_parts_le q qep)
    ((Nat.add_le_add_left (by decide) _).trans (challSimDF'PaperProg_size_le q qep hqep))
    (CryptoGames.SM.challSimDF'PaperProg_totalQueries q (2 + 1) qep q).le

theorem redCKAAuthDFPaperAtomicProg_gRedBounded (qep q : ℕ) (t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFPaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redCKAAuthDFPaperAtomicProg]
  exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 + 2 * q)
    ⟨(DFProgBoundsBase.redCKAAuthDFProg_parts_le_of_getD q qep t tL ht htL).1,
     (Nat.add_le_add_right (implECDFPaper_costW_le _ _ _ _ _ _ _ _ _ _ .v0 .v1) 200000).trans
       (DFProgBoundsBase.redCKAAuthDFProg_parts_le_of_getD q qep t tL ht htL).2⟩
    ((Nat.add_le_add_left (by decide) _).trans (redCKAAuthDFPaperProg_size_le q qep t tL ht htL hqep))
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFPaperProg_totalQueries]; omega)

theorem redCKAAuthDFCasePaperAtomicProg_gRedBounded (qep q : ℕ) (t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  unfold redCKAAuthDFCasePaperAtomicProg
  split_ifs
  · exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
      (redCKAAuthDFShiftedPaperGenProg_parts_le q qep 0 (t - 1) 0 t (Or.inr ⟨rfl, rfl⟩) ht (Nat.sub_le t 1) (Nat.zero_le t))
      ((Nat.add_le_add_left (by decide) _).trans
        (redCKAAuthDFShiftedPaperGenProg_size_le q qep 0 (t - 1) 0 t (Or.inr rfl) ht (Nat.sub_le t 1) (Nat.zero_le t) hqep))
      (redCKAAuthDFShiftedPaperGenProg_totalQueries_le _ _ _ _ _ _ _ _ _)
  · exact DFProgBoundsBase.compileCkaDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
      (redCKAAuthDFShiftedPaperGenProg_parts_le q qep 1 (t - 2) t t (Or.inl ⟨rfl, rfl⟩) ht (Nat.sub_le t 2) le_rfl)
      ((Nat.add_le_add_left (by decide) _).trans
        (redCKAAuthDFShiftedPaperGenProg_size_le q qep 1 (t - 2) t t (Or.inl rfl) ht (Nat.sub_le t 2) le_rfl hqep))
      (redCKAAuthDFShiftedPaperGenProg_totalQueries_le _ _ _ _ _ _ _ _ _)
  · exact redCKAAuthDFPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q t tL ht htL hqep

theorem redPRNGAuthDFPaperAtomicProg_gRedBounded (qep q : ℕ) (t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFPaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redPRNGAuthDFPaperAtomicProg]
  exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 + 2 * q)
    ⟨(DFProgBoundsBase.redPRNGAuthDFProg_parts_le_of_getD q qep t tL ht htL).1,
     (Nat.add_le_add_right (implECDFPaper_costW_le _ _ _ _ _ _ _ _ _ _ .v0 .v1) 200000).trans
       (DFProgBoundsBase.redPRNGAuthDFProg_parts_le_of_getD q qep t tL ht htL).2⟩
    ((Nat.add_le_add_left (by decide) _).trans (redPRNGAuthDFPaperProg_size_le q qep t tL ht htL hqep))
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFPaperProg_totalQueries]; omega)

theorem redPRNGAuthDFCasePaperAtomicProg_gRedBounded (qep q : ℕ) (t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  unfold redPRNGAuthDFCasePaperAtomicProg
  split_ifs
  · exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
      (redPRNGAuthDFShiftedPaperGenProg_parts_le q qep 0 (t - 1) t false (Or.inr ⟨rfl, rfl⟩) ht (Nat.sub_le t 1))
      ((Nat.add_le_add_left (by decide) _).trans
        (redPRNGAuthDFShiftedPaperGenProg_size_le q qep 0 (t - 1) t false (Or.inr rfl) ht (Nat.sub_le t 1) hqep))
      (redPRNGAuthDFShiftedPaperGenProg_totalQueries_le _ _ _ _ _ _ _ _ _)
  · exact DFProgBoundsBase.compilePrngDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
      (redPRNGAuthDFShiftedPaperGenProg_parts_le q qep 1 (t - 2) t true (Or.inl ⟨rfl, rfl⟩) ht (Nat.sub_le t 2))
      ((Nat.add_le_add_left (by decide) _).trans
        (redPRNGAuthDFShiftedPaperGenProg_size_le q qep 1 (t - 2) t true (Or.inl rfl) ht (Nat.sub_le t 2) hqep))
      (redPRNGAuthDFShiftedPaperGenProg_totalQueries_le _ _ _ _ _ _ _ _ _)
  · exact redPRNGAuthDFPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q t tL ht htL hqep

theorem redFSAuthDFPaperAtomicProg_gRedBounded (qep q j : ℕ) (t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redFSAuthDFPaperAtomicProg Dh encPt C ℓ encT idOf lam qep q j tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redFSAuthDFPaperAtomicProg]
  exact DFProgBoundsBase.compileFsDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (2 * q)
    ⟨(DFProgBoundsBase.redFSAuthDFProg_parts_le_of_getD q qep j t tL ht htL hj).1,
     (Nat.add_le_add_right (implECDFPaper_costW_le _ _ _ _ _ _ _ _ _ _ .v0 .v1) 200000).trans
       (DFProgBoundsBase.redFSAuthDFProg_parts_le_of_getD q qep j t tL ht htL hj).2⟩
    ((Nat.add_le_add_left (by decide) _).trans (redFSAuthDFPaperProg_size_le q qep j t tL ht htL hj hqep))
    (by rw [CryptoGames.SM.Construction.redFSAuthDFPaperProg_totalQueries]; omega)

theorem redFSAuthDFCasePaperAtomicProg_gRedBounded (qep q j : ℕ) (t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redFSAuthDFCasePaperAtomicProg Dh encPt C ℓ encT idOf lam qep q j tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFCasePaperAtomicProg
  split_ifs
  · exact DFProgBoundsBase.compileFsDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 * q)
      (redFSAuthDFShiftedPaperGenProg_parts_le q qep 0 j (t - 1) t false (Or.inr ⟨rfl, rfl⟩) ht (Nat.sub_le t 1) hj)
      ((Nat.add_le_add_left (by decide) _).trans
        (redFSAuthDFShiftedPaperGenProg_size_le q qep 0 j (t - 1) t false (Or.inr rfl) ht (Nat.sub_le t 1) hj hqep))
      (redFSAuthDFShiftedPaperGenProg_totalQueries_le _ _ _ _ _ _ _ _ _ _)
  · exact DFProgBoundsBase.compileFsDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 * q)
      (redFSAuthDFShiftedPaperGenProg_parts_le q qep 1 j (t - 2) t true (Or.inl ⟨rfl, rfl⟩) ht (Nat.sub_le t 2) hj)
      ((Nat.add_le_add_left (by decide) _).trans
        (redFSAuthDFShiftedPaperGenProg_size_le q qep 1 j (t - 2) t true (Or.inl rfl) ht (Nat.sub_le t 2) hj hqep))
      (redFSAuthDFShiftedPaperGenProg_totalQueries_le _ _ _ _ _ _ _ _ _ _)
  · exact redFSAuthDFPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q j t tL ht htL hj hqep

end ConcretePaperAtomicProgs

end Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
