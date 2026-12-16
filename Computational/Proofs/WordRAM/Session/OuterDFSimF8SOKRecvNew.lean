/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedStepDispatchC, recvHookOfBranchesC, recvNewOfFwdC, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, smRTFitsTS, outerSessTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK -- proof-setup: allow-public-import CryptoQuerySuite appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase -- proof-setup: allow-public-import spqrSiteD1600, outerSessXS, RawSnapsWF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import kemTrackReachShp, smRTFitsTS_of_arms_lt1M appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase -- proof-setup: allow-public-import F8QuerySuite, F8Reach appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame -- proof-setup: allow-public-import knownSeedBudget, semFwdHookAtomicC_sessOK, recvSameBranchAtomicC_sessOK appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `SessOK` Step Walk for `simFig8` New-Epoch Receive, `recvHookOfBranchesC`, & Halted Receive Arm (`OuterDFSimF8SOKRecvNew`)

**Not trusted.** Completes the `SessOK` verification of the `simFig8` receive handler and halted
receive dispatch arm for `SESS-ODF-1` (`#51`) within `outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ +
2 ^ 42 * (q + 2)` at `spqrSiteD1600`, delegating shared step-walk sub-engines to
`OuterDFRegimeSimStep`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (orE otherE pGet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (B Comp Env Expr GhostStT PtT SMTag Ty atomicSessionOps atomicSig
  e2eSessionCodec fig8CtT fig8SmIface lctT recvResultT smQT smQenc smRT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (isZeroPtOptAtomicE parseOutT
  parseRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet mEpoch scBase ssChains
  ssHonest ssMir ssPq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE mkCAtomicE noneOutE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT
  recvNewOfFwdC recvNewRangeBadE recvNewSCAmbE recvNewSaltEqE recvOutT recvRefuseE recvSameInpT
  rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (recvSameBranchAtomicC
  semFwdHookAtomicC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (noGrowE)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (findRevHonestIdxE_poly_sessOK
  isZeroPtOptAtomicE_poly_sessOK kemOnDeliverPostAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (eval_v0 eval_v1 eval_v2 eval_v3
  fig8Ct_wireAndHon_of_parts fits64 fits_q_bounds fits_w100 get_succ_eq_envTl get_zero_eq_envHd
  haltedRecvArm_poly_sessOK nextEp_add1_poly_sessOK rangeBadCore_poly_sessOK
  recvRefuseCore_poly_sessOK saltEqCore_poly_sessOK scAmbCore_poly_sessOK wireFig8CtShp_mono)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestBytesShp honestFig8CtShp natCap outerPrimCap outerSessXS simFullShp skCap spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (liftSessReE_caseOpt_sessOK
  liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_renameM liftSessReE)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8QuerySuite F8Reach f8ReachShp
  f8ReachShp_mono f8QuerySuite_toPolyPrim f8SessQueryCodeAll_opCap_suite)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (findChainIdxE_sessOK
  fits_of_le_outerSessXS honestFindE_sessOK knownSeedBudget liftSessReC_caseOpt_sessOK
  liftSessReC_ite_sessOK liftSessReE_and_sessOK liftSessReE_not_sessOK liftSessReE_orE_sessOK
  mSafeInjE_sessOK mkCE_pred_sessOK natCap_mono noGrow_sessOK recvSameBranchAtomicC_sessOK
  sat_bytes32_of_len_le sat_optPt sat_simFullShpAmb_of_simFullShp
  sat_simFullShp_succ_of_simFullShpAmb semFwdHookAtomicC_sessOK simFullShpAmb wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerSessTS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap
  fig8ChalAnsA_opCap sessOpAnsCap)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

private abbrev f8PostOut (ℓ q j : ℕ) {Pt : Type} [BitCodec Pt]
    (out : (recvOutT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2

private abbrev f8BranchCore (ℓ q j W_cap : ℕ) {Pt : Type} [BitCodec Pt]
    (s : (simFullT ℓ Pt).denote) (wv : Bytes) (isDel : Bool)
    (par : (parseOutT ℓ Pt).denote) (hon? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) s ∧ RawSnapsWF s.2.2.2 ∧
  wv.length ≤ W_cap ∧ (isDel = true → wv.length ≤ L_honest ℓ) ∧
  Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) par.1 ∧
  par.2.2.2.2.1 ≤ natCap (j + 1) ∧ par.2.2.2.2.2.1.1.length ≤ wv.length ∧
  (∀ c0, hon? = some c0 →
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)

section F8RecvNew

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" =>
  sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8ReFn" =>
  sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
local notation "lF8E" => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "lF8C" => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt

private theorem ng {hw0 : 0 < w} {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))}
    {qc : QueryCode f8BaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} (e : Expr aSessOps Γ t) (hng : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 e) Q 0 :=
  noGrow_sessOK e hng hpost

private theorem ngT {hw0 : 0 < w} {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))}
    {qc : QueryCode f8BaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    (e : Expr aSessOps Γ t) (hng : noGrowE e = true := by rfl) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 e) (fun _ _ => True) 0 :=
  noGrow_sessOK e hng (fun _ _ _ => trivial)

private theorem callSub1C_f8 {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop} {Pa : a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Barg Bc : ℕ}
    {c : Comp aSessOps (withAtomicSmp (fig8SmIface ℓ Pt)) [a] t} {argE : Expr aSessOps Γ a}
    (harg : SOKw A (WD16 hw0 qc) P (lF8E hw0 argE) (fun _ va => Pa va) Barg)
    (hc : SOKw A (WD16 hw0 qc) (fun ρ₀ => Pa (envHd ρ₀))
      (lF8C hw0 c) (fun _ y => ∀ ρ, P ρ → Q ρ y) Bc) :
    SOKw A (WD16 hw0 qc) P (lF8C hw0 (callSub1C c argE)) Q (Barg + Bc) := by
  dsimp only [callSub1C, wkTop1Comp]; rw [liftSessReC_bind, liftSessReC_renameM]
  exact SessOK.bind (Qb := Q) harg
    ((hc.renameM (P' := fun ρ₁ : Env (a :: Γ) => P (envTl ρ₁) ∧ Pa (envHd ρ₁))
      (Q' := fun ρ₁ y => Q (envTl ρ₁) y) _ fun ρ hp hρ => by
        rcases ρ with _ | ⟨x, tl⟩
        refine ⟨.cons x .nil, hp.2, ⟨hρ.1, trivial⟩, ?_, fun _ hy => hy tl hp.1⟩
        intro _ v; cases v with | zero => rfl | succ v' => nomatch v'))

private theorem f8RejAmb {hw0 : 0 < w} {q j B : ℕ}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (sE : Expr aSessOps Γ (simFullT ℓ Pt))
    (hng : noGrowE sE = true := by rfl)
    (hs : ∀ ρ, P ρ →
      SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (sE.eval ρ) ∧
      RawSnapsWF (sE.eval ρ).2.2.2) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 (rejOutE sE)) (fun _ out => f8PostOut ℓ q j out) B :=
  (ng (rejOutE sE) (by simp only [rejOutE, noGrowE, hng, Bool.and_self]) fun ρ hp _ =>
    ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb (hs ρ hp).1, (hs ρ hp).2⟩) <~ (Nat.zero_le B)

theorem recvNewEvictedE_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {ep1E : Expr aSessOps Γ .nat} {Bh Bep : ℕ}
    (hhon : SOKw A (WD16 hw0 qc) P (lF8E hw0 honestCE) (fun _ _ => True) Bh)
    (hep : SOKw A (WD16 hw0 qc) P (lF8E hw0 ep1E) (fun _ _ => True) Bep) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 (recvNewEvictedE honestCE ep1E))
      (fun _ _ => True) (Bh + Bep) := by
  dsimp only [recvNewEvictedE, eLet]
  exact (liftSessReE_letE_sessOK (t := .bool) (Qb := fun _ _ => True)
    (liftSessReE_pair_sessOK hhon hep)
    (liftSessReE_caseOpt_sessOK (t := .bool) (Q := fun _ _ => True)
      (ng (.fst .v0) rfl (fun _ _ _ _ _ => trivial))
      (ngT (.bool false) rfl)
      (ngT (.not (.eqN (.fst (.fst .v0)) (.snd .v1))) rfl))) <~T (by omega)

theorem recvNewSCAmbE_sessOK (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))} {qc : QueryCode f8BaseI}
    (q j : ℕ) (hncFit : Fits w (natCap (j + 1)))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool} {Bs Bq : ℕ}
    (hs : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sCE)
      (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2) Bs)
    (hq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) Bq) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (recvNewSCAmbE sCE qBE))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧
        RawSnapsWF sC'.2.2.2) (Bs + Bq) :=
  scAmbCore_poly_sessOK false (q := q) (j := j) hw64 hncFit hs hq

/-! ## §1. New-Epoch Branch (`recvNewOfFwdC`) & `recvHookOfBranchesC` -/

private theorem recvNewOfFwdC_f8 [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
    (L qep B_cap T Kc q j W_cap : ℕ) (hL64 : L + 1 < 2 ^ 64) (hKc64 : Kc < 2 ^ 64)
    (hB64 : B_cap < 2 ^ 64) (hnc62 : natCap j ≤ 2 ^ 62) (hL1 : Fits w (L + 1))
    (hqep : Fits w (qep + 1)) (hB : Fits w B_cap) (hTMfjFit : Fits w (T + maxForwardJumps))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hBnc : B_cap ≤ natCap (j + 1)) (hLhLe : L_honest ℓ ≤ W_cap)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) {P : Env [recvNewInpT ℓ Pt] → Prop}
    (hP : ∀ ρ₀, P ρ₀ → let x := envHd ρ₀
      f8BranchCore ℓ q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (semFwdHookAtomicC idA idB L qep B_cap T Kc .v0)))
      (fun _ out => f8PostOut ℓ q j out)
      (L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        knownSeedBudget ℓ w L Kc + 2 ^ 40 + 2 ^ 22) := by
  have hw0 : 0 < w := by omega
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (Nat.le_add_right _ 3) hnc3
  let Bbody : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
    knownSeedBudget ℓ w L Kc + 2 ^ 40 + 32000
  dsimp only [recvNewOfFwdC]
  have hearly : SOKw A (WD16 hw0 qc) P (lF8E hw0 (orE (.and
        (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v0)))))
          (.add (pGet (mEpoch (ssMir (scBase (.fst .v0)))) (.fst (.snd .v0))) (.nat 1)))
        (recvNewSaltEqE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v0)))))
          (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))))
      (isZeroPtOptAtomicE (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))))))
      (fun _ _ => True) (2 ^ 21) :=
    (liftSessReE_orE_sessOK (liftSessReE_and_sessOK
      (recvNewEvictedE_sessOK (ngT _)
        ((nextEp_add1_poly_sessOK (q := q) (j := j) hw64 hncFit (scBase (.fst .v0))
          (.fst (.snd .v0)) rfl rfl fun ρ₀ hp₀ => by
            simp only [scBase, Expr.eval, eval_v0]; exact (hP ρ₀ hp₀).1.1.1) <~T le_rfl))
      (saltEqCore_poly_sessOK (A := A) (qc := qc) hw64 hw192 (ngT _) (ngT _)))
      (isZeroPtOptAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc
        (f8QuerySuite_toPolyPrim hPt hSuite) (ngT _))) <~T (by norm_num)
  have hrej0 := f8RejAmb (A := A) (qc := qc) (P := P) (q := q) (j := j) (B := Bbody) (.fst .v0)
    rfl fun ρ₀ hp₀ => by
      simp only [Expr.eval, eval_v0]; exact ⟨sat_simFullShpAmb_of_simFullShp (hP ρ₀ hp₀).1, (hP ρ₀ hp₀).2.1⟩
  have hambBind := scAmbCore_poly_sessOK false (A := A) (qc := qc) (q := q) (j := j) hw64 hncFit
    (ng (P := P) (Q := fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2)
      (.fst .v0) rfl fun ρ₀ hp₀ _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨(hP ρ₀ hp₀).1, (hP ρ₀ hp₀).2.1⟩) (ngT (.fst (.snd .v0)) rfl)
  let P1 : Env (simFullT ℓ Pt :: [recvNewInpT ℓ Pt]) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁) ∧
      RawSnapsWF (envHd ρ₁).2.2.2)
  have hrej1 := f8RejAmb (A := A) (qc := qc) (P := P1) (q := q) (j := j) (B := Bbody) .v0
    rfl fun ρ₁ hp₁ => by simp only [eval_v0]; exact hp₁.2
  let P2 : Env (PtT :: simFullT ℓ Pt :: [recvNewInpT ℓ Pt]) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hep2 := nextEp_add1_poly_sessOK (A := A) (qc := qc) (q := q) (j := j) hw64 hncFit (P := P2)
    (scBase (.fst .v2)) (.fst (.snd .v2)) rfl rfl fun ρ₂ hp₂ => by
      simp only [scBase, Expr.eval, eval_v2]; exact (hP _ hp₂.1.1).1.1.1
  have hev2 := recvNewEvictedE_sessOK
    (ngT (A := A) (qc := qc) (P := P2) (.snd (.snd (.snd (.snd (.snd .v2)))))) (hep2 <~T le_rfl)
  have hevictProbe := (liftSessReE_and_sessOK hev2
    (liftSessReE_and_sessOK (ngT (.fst (.snd (.snd (.snd .v2)))))
      (liftSessReE_not_sessOK (Q := fun _ _ => True)
        (mSafeInjE_sessOK (A := A) (WD := WD16 hw0 qc) q j
          (fits_mono (Nat.add_le_add_right hncLe 3) hnc3) (P := P2) (sE := ssMir (scBase .v1))
          (ng _ rfl fun ρ₂ hp₂ _ => by simp only [ssMir, scBase, Expr.eval, eval_v1]; exact hp₂.1.2.1.1.1))))) <~T le_rfl
  have hrej2 := f8RejAmb (A := A) (qc := qc) (P := P2) (q := q) (j := j) (B := Bbody) .v1
    rfl fun ρ₂ hp₂ => by simp only [eval_v1]; exact hp₂.1.2
  let Qc2 : Env (PtT :: simFullT ℓ Pt :: [recvNewInpT ℓ Pt]) →
      (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun ρ₂ c' =>
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
    ((envHd (envTl (envTl ρ₂))).2.2.2.1 = true →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')
  have hfb2 := (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hep2
      (ng (A := A) (qc := qc) (P := P2) (Q := fun _ op => SatE (.opt PtT) (1, 768) op)
        (.some .v0) rfl (fun _ _ _ => sat_optPt hPt _)))
    (ng (A := A) (qc := qc) (P := P2)
      (Q := fun ρ₂ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd (envTl (envTl ρ₂))).2.2.1.length)
      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v2]; have hp := hP _ hp₂.1.1
        exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩)).conseq
    (B' := 0) (Q' := Qc2) (fun _ h => h) (fun ρ₂ _ hp₂ ⟨⟨ht1, hT1⟩, hl1, hl2⟩ =>
      let hp := hP _ hp₂.1.1; fig8Ct_wireAndHon_of_parts ht1 hT1 hl1 hl2 hp.2.2.1 hp.2.2.2.1) (by omega)
  have hmkC2 : SOKw A (WD16 hw0 qc) P2 (lF8E hw0
        (mkCAtomicE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v2)))))
          (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1))
          (.some .v0) (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))))) Qc2 16000 :=
    (mkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 Qc2
      (ng (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ₂ hp₂ _ c0 hc0 => by
        simp only [Expr.eval, eval_v2] at hc0
        have hs0 := (hP _ hp₂.1.1).2.2.2.2.2.2.2 c0 hc0
        exact ⟨wireFig8CtShp_mono hs0 hLhLe hncLe, fun _ => wireFig8CtShp_mono hs0 le_rfl hncLe⟩)
      hfb2) <~ (by omega)
  have hc'Arg2 := (liftSessReE_ite_sessOK (Q := Qc2) hev2 (hfb2 <~ (Nat.zero_le 16000)) hmkC2).conseq
    (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hhonArg2 := (liftSessReE_ite_sessOK
    (Q := fun _ opt => ∀ c0, opt = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
    hev2 (ng .none rfl (fun _ _ _ _ h => nomatch h))
    (ng (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ₂ hp₂ _ c0 hc0 => by
      simp only [Expr.eval, eval_v2] at hc0; exact (hP _ hp₂.1.1).2.2.2.2.2.2.2 c0 hc0)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hz2 := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    ng (A := A) (qc := qc) (P := P2) (Q := fun ρ₂ v => v = e.eval ρ₂) e hng (fun _ _ _ => rfl)
  let PaFwd : (fwdHookInpT ℓ Pt).denote → Prop := fun y =>
    SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) y.1 ∧ RawSnapsWF y.1.2.2.2 ∧
    y.2.2.1.length ≤ W_cap ∧
    (y.2.2.2.1 = true → SatE (B 32) (honestBytesShp ℓ) y.2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) y.2.2.2.2.2.2.2.2) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y.2.2.2.2.2.2.1 ∧
    (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2
  have hfwdInp2 := (liftSessReE_pair_sessOK (hz2 .v1 rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd .v2)) rfl)
      (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd .v2))) rfl)
        (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.snd .v2)))) rfl)
          (liftSessReE_pair_sessOK (hz2 .none rfl)
            (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))) rfl)
              (liftSessReE_pair_sessOK (hz2 (.fst (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl)
                (liftSessReE_pair_sessOK hhonArg2 hc'Arg2)))))))).conseq
    (B' := 16000) (Q' := fun _ y => PaFwd y) (fun _ h => h)
    (fun ρ₂ _ hp₂ ⟨hsEq, _, hwEq, hdelEq, _, _, hpqEq, hhonSat, hcWire, hcHon⟩ => by
      simp only [Expr.eval, eval_v1, eval_v2] at hsEq hwEq hdelEq hpqEq
      have hp := hP _ hp₂.1.1; dsimp only [PaFwd]; rw [hsEq, hwEq, hdelEq, hpqEq]
      exact ⟨hp₂.1.2.1, hp₂.1.2.2, hp.2.2.1,
        fun hdel => ⟨sat_bytes32_of_len_le (hp.2.2.2.1 hdel), hcHon hdel⟩,
        hp.2.2.2.2.1, hhonSat, hcWire⟩) (by omega)
  have hcallFwd := (callSub1C_f8 (Q := fun _ out => f8PostOut ℓ q j out) hfwdInp2
    ((semFwdHookAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
        L qep B_cap T Kc q j W_cap hL64 hKc64 hB64 hnc62 hL1 hqep hB hTMfjFit hnc3 hTSk hBnc hWio
        (Γ := [fwdHookInpT ℓ Pt]) (P := fun ρf => PaFwd (envHd ρf)) (inpE := .v0)
        (ng .v0 rfl fun ρf hpf _ => by simp only [eval_v0]; exact hpf)).conseq
      (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)).conseq
    (B' := Bbody) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbody]; linarith)
  have hcaseT := (liftSessReC_caseOpt_sessOK (Qe := fun _ opt => ∀ x : Pt, opt = some x → True)
    (Q := fun _ out => f8PostOut ℓ q j out)
    (ng (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))) rfl (fun _ _ _ _ _ => trivial))
    (hrej1.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (((liftSessReC_ite_sessOK (Q := fun _ out => f8PostOut ℓ q j out) hevictProbe
      (hrej2.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hcallFwd.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le).conseq
      (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le
  have helseEarly := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (.ret (recvNewSCAmbE (.fst .v0) (.fst (.snd .v0)))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => f8PostOut ℓ q j out) hambBind
      ((liftSessReC_ite_sessOK (Q := fun _ out => f8PostOut ℓ q j out)
        (rangeBadCore_poly_sessOK (A := A) (qc := qc) hw64 (P := P1) (ssMir (scBase (.fst .v1)))
          (.fst (.snd .v1)) (.fst (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))) rfl rfl rfl)
        (hrej1.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hcaseT.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le)) <~
      (Nat.zero_add _).le
  exact (liftSessReC_ite_sessOK (Q := fun _ out => f8PostOut ℓ q j out) hearly
    (hrej0.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (helseEarly.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)) <~
    (by dsimp only [Bbody]; linarith)

theorem recvHookOfBranchesC_sessOK [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
    (qep q j W_cap : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) {P : Env [recvHookInpT ℓ Pt] → Prop}
    (hP : ∀ ρ₀, P ρ₀ → SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q
        sameSpec.comp newSpec.comp))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2)
      (q * (750 * ℓ + 2 ^ 31) + 4117 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        (1650 * W_cap + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) +
        knownSeedBudget ℓ w q (25001 * q + 25000) + 2 ^ 40 + 2 ^ 24) := by
  intro fwdSpec sameSpec newSpec
  have hw0 : 0 < w := by omega
  let Bparse : ℕ := 1650 * W_cap + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27
  let Bkdec : ℕ := knownSeedBudget ℓ w q (25001 * q + 25000)
  obtain ⟨hq1Fit, hnc3, hTMfjFit, hTSk, h232nc⟩ := fits_q_bounds hw64 hq32 hj
  have hL64 : q + 1 < 2 ^ 64 := by omega
  have hKc64 : 25001 * q + 25000 < 2 ^ 64 := by omega
  have hB64 : 2 ^ 32 + q + 2 < 2 ^ 64 := by omega
  have hnc62 : natCap j ≤ 2 ^ 62 := by dsimp only [natCap]; linarith
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have hBFit : Fits w (2 ^ 32 + q + 2) := fits64 hw64 hB64
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hBnc : 2 ^ 32 + q + 2 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_w100 hWio
  dsimp only [recvHookOfBranchesC]
  have href : SOKw A (WD16 hw0 qc) P (lF8E hw0 (recvRefuseE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (.fst .v0) (.fst (.snd .v0))
        (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
      (fun ρ b => b = false → (envHd ρ).2.2.2 = true → (envHd ρ).2.2.1.length ≤ L_honest ℓ)
      (q * (150 * ℓ + 2 ^ 27) + 873 * W_cap + 2 ^ 21) := by
    dsimp only [recvRefuseE, otherE]
    exact (recvRefuseCore_poly_sessOK true hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite)
      q q j W_cap hqFit hncj3 hW100 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.snd (.snd (.snd .v0))) scBase (fun _ h => by dsimp only [scBase, noGrowE]; exact h)
      rfl rfl rfl rfl (fun ρ₀ hp₀ => by simp only [scBase, Expr.eval, eval_v0]; exact ⟨(hP ρ₀ hp₀).1.1.1, (hP ρ₀ hp₀).2.2⟩)
      (fun x ρ hx => by dsimp only [scBase, Expr.eval, Expr.v0, Env.get_cons_zero]; rw [hx]; rfl)
      (fun _ x ρ hx => by dsimp only [scBase, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; rw [hx]; rfl)).conseq
      (fun _ h => h) (fun ρ _ _ h hb hd => by
        simpa only [Expr.eval, eval_v0] using h hb (by simpa only [Expr.eval, eval_v0] using hd))
      (by simp only [↓reduceIte]; exact le_rfl)
  let Belse : ℕ := q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bparse + Bkdec + 2 ^ 40 + 2 ^ 23
  have hnoneOut : SOKw A (WD16 hw0 qc) P (lF8E hw0 (noneOutE (.fst .v0)))
      (fun _ out => f8PostOut ℓ q j out) Belse :=
    (ng (noneOutE (.fst .v0)) rfl fun ρ₀ hp₀ _ => by
      simp only [noneOutE, Expr.eval, eval_v0]
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp (hP ρ₀ hp₀).1),
        (hP ρ₀ hp₀).2.1⟩) <~ (Nat.zero_le _)
  let Pref : Env [recvHookInpT ℓ Pt] → Prop := fun ρ₀ =>
    P ρ₀ ∧ ((envHd ρ₀).2.2.2 = true → (envHd ρ₀).2.2.1.length ≤ L_honest ℓ)
  have hparseCall := (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc hCrypto idA idB
    (2 ^ 32) (by norm_num) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0)))
    (.fst (.snd (.snd .v0))) (ngT (P := Pref) _)
    (ng (P := Pref) (Q := fun _ (pq : Bytes) => pq.length ≤ 3600000)
      (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) rfl fun ρ₀ hp₀ _ => by
        refine pq_len_le_3600000_of_sat_pqShp (Pt := Pt) hℓ _ ?_
        simp only [pGet, ssPq, scBase, Expr.eval, eval_v0]
        cases (envHd ρ₀).2.1 <;> [exact (hP ρ₀ hp₀.1).1.1.2.1.1; exact (hP ρ₀ hp₀.1).1.1.2.1.2])
    (ng (P := Pref) (Q := fun (ρ₀ : Env [recvHookInpT ℓ Pt]) (w0 : Bytes) =>
        w0.length ≤ W_cap ∧ w0 = (envHd ρ₀).2.2.1) (.fst (.snd (.snd .v0))) rfl fun ρ₀ hp₀ _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨(hP ρ₀ hp₀.1).2.2, trivial⟩)).conseq
    (B' := Bparse)
    (Q' := fun (ρ₀ : Env [recvHookInpT ℓ Pt]) y => ∀ parsed, y = some parsed →
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
      parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd ρ₀).2.2.1.length)
    (fun _ h => h) (fun ρ₀ _ _ hy parsed hparsed => by
      have hp := hy parsed hparsed; rcases hp.2.2.2.2.2 with ⟨_, rfl, hlen8, _⟩
      exact ⟨hp.2.1, hp.2.2.2.2.1, le_trans (Nat.le_add_right _ 8) hlen8⟩) (by dsimp only [Bparse]; omega)
  let P1 : Env (.opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₁ =>
    Pref (envTl ρ₁) ∧ ∀ parsed, envHd ρ₁ = some parsed →
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
      parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd (envTl ρ₁)).2.2.1.length
  let BafterParse : ℕ := q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40 + 2 ^ 22 + 2 ^ 21
  have hparseNone := f8RejAmb (A := A) (qc := qc) (P := P1) (q := q) (j := j) (B := BafterParse)
    (.fst .v1) rfl fun ρ₁ hp₁ => by
      simp only [Expr.eval, eval_v1]
      exact ⟨sat_simFullShpAmb_of_simFullShp (hP _ hp₁.1.1).1, (hP _ hp₁.1.1).2.1⟩
  let P2 : Env (parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ (SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₂).1 ∧
      (envHd ρ₂).2.2.2.2.1 ≤ 2 ^ 32 ∧ (envHd ρ₂).2.2.2.2.2.1.1.length ≤ (envHd (envTl (envTl ρ₂))).2.2.1.length)
  have hhonLkp := (honestFindE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := P2)
    (ng (.fst .v2) rfl fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v2]; exact (hP _ hp₂.1.1.1).1)
    (ngT (.fst (.snd .v2)))
    (ng (.fst (.snd (.snd .v2))) rfl fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v2]; exact (hP _ hp₂.1.1.1).2.2)) <~
    (by omega : _ ≤ q * (150 * ℓ + 2 ^ 27) + 2 ^ 20)
  let P3 : Env (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: parseOutT ℓ Pt ::
      .opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₃ =>
    P2 (envTl ρ₃) ∧ ∀ c0, envHd ρ₃ = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0
  have hfindCi := (findChainIdxE_sessOK (A := A) (qc := qc) hw64 hw192 (P := P3)
    (csE := pGet (ssChains (scBase (.fst .v3))) (.fst (.snd .v3))) (rkE := .fst (.snd (.snd .v1)))
    (ngT _) (ngT _)).conseq (B' := 2 ^ 20) (Q' := fun _ opt => ∀ x : ℕ, opt = some x → True)
    (fun _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega)
  let Bbranch : ℕ := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40 + 2 ^ 22
  let PaNew : (recvNewInpT ℓ Pt).denote → Prop :=
    fun x => f8BranchCore ℓ q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  have hcallNew := (callSub1C_f8 (Q := fun _ out => f8PostOut ℓ q j out)
    (ng (P := P3) (Q := fun _ x => PaNew x)
      (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3)))
        (.pair (.snd (.snd (.snd .v3))) (.pair .v1 .v0))))) rfl fun ρ₃ hp₃ _ => by
      simp only [Expr.eval, eval_v0, eval_v1, eval_v3]; have hp := hP _ hp₃.1.1.1.1
      exact ⟨hp.1, hp.2.1, hp.2.2, hp₃.1.1.1.2, hp₃.1.2.1, hp₃.1.2.2.1.trans h232nc, hp₃.1.2.2.2, hp₃.2⟩)
    ((recvNewOfFwdC_f8 hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
      q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) q j W_cap
      hL64 hKc64 hB64 hnc62 hq1Fit hqep hBFit hTMfjFit hnc3 hTSk hBnc hLhLe hWio
      (P := fun ρn => PaNew (envHd ρn)) (fun _ h => h)).conseq
      (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)).conseq
    (B' := Bbranch) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbranch]; linarith)
  let P4 : Env (.nat :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: parseOutT ℓ Pt ::
      .opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]) → Prop := fun ρ₄ => P3 (envTl ρ₄) ∧ True
  let PaSame : (recvSameInpT ℓ Pt).denote → Prop :=
    fun x => f8BranchCore ℓ q j W_cap x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
  have hcallSame := (callSub1C_f8 (Q := fun _ out => f8PostOut ℓ q j out)
    (ng (P := P4) (Q := fun _ x => PaSame x)
      (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
        (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
          (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
            (.pair (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
              (.pair .v2 (.pair .v1 .v0)))))) rfl fun ρ₄ hp₄ _ => by
      simp only [Expr.eval, eval_v1, eval_v2, get_zero_eq_envHd, get_succ_eq_envTl]
      have hp := hP _ hp₄.1.1.1.1.1
      exact ⟨hp.1, hp.2.1, hp.2.2, hp₄.1.1.1.1.2, hp₄.1.1.2.1,
        hp₄.1.1.2.2.1.trans h232nc, hp₄.1.1.2.2.2, hp₄.1.2⟩)
    ((recvSameBranchAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
      q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) q j W_cap
      hL64 hKc64 hB64 hnc62 hq1Fit hqep hBFit hTMfjFit hnc3 hTSk hBnc hLhLe hWio
      (Γ := [recvSameInpT ℓ Pt]) (P := fun ρs => PaSame (envHd ρs)) (inpE := .v0)
      (ng .v0 rfl fun ρs hps _ => by simp only [eval_v0]; exact hps)).conseq
      (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)).conseq
    (B' := Bbranch) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbranch]; linarith)
  have hqSum : q * (150 * ℓ + 2 ^ 27) + q * (450 * ℓ + 2 ^ 30) = q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) := by ring
  have hparseSome := ((liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (.ret (honestLookupE C K Dh encPt encT decT lam q (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => f8PostOut ℓ q j out) hhonLkp
      (liftSessReC_caseOpt_sessOK (Qe := fun _ opt => ∀ x : ℕ, opt = some x → True)
        (Q := fun _ out => f8PostOut ℓ q j out) hfindCi
        (hcallNew.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hcallSame.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)))).conseq
    (B' := BafterParse) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bbranch, BafterParse]; linarith)
  have hBparseEq : Bparse = 1650 * W_cap + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27 := rfl
  have hBkdecEq : Bkdec = knownSeedBudget ℓ w q (25001 * q + 25000) := rfl
  have helseRef := ((liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (parseRecvAtomicC (fig8SmIface ℓ Pt) idA idB (2 ^ 32) (.fst (.snd .v0))
      (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => f8PostOut ℓ q j out) hparseCall
      (liftSessReC_caseOpt_sessOK (a := parseOutT ℓ Pt)
        (Qe := fun (ρ₁ : Env (.opt (parseOutT ℓ Pt) :: [recvHookInpT ℓ Pt]))
            (opt : (Ty.opt (parseOutT ℓ Pt)).denote) =>
          ∀ parsed : (parseOutT ℓ Pt).denote, opt = some parsed →
          SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
          parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd (envTl ρ₁)).2.2.1.length)
        (Q := fun _ out => f8PostOut ℓ q j out)
        (ng (P := P1) .v0 rfl fun ρ₁ hp₁ _ => by simp only [eval_v0]; exact hp₁.2)
        (hparseNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hparseSome.conseq (fun ρ₂ ⟨hp₁, hq⟩ => ⟨hp₁, hq (envHd ρ₂) rfl⟩)
          (fun _ _ _ h => h) le_rfl)))).conseq
    (B' := Belse) (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [BafterParse, Belse]; linarith)
  have hqTotal : q * (150 * ℓ + 2 ^ 27) + q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) ≤ q * (750 * ℓ + 2 ^ 31) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (by linarith)
  exact (liftSessReC_ite_sessOK (Q := fun _ out => f8PostOut ℓ q j out) href
    (hnoneOut.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (helseRef.conseq (fun ρ₀ ⟨hp, hnot⟩ => ⟨hp, hnot rfl⟩) (fun _ _ _ h => h) le_rfl)) <~
    (by rw [← hBparseEq, ← hBkdecEq]; dsimp only [Belse]; linarith)

/-! ## §2. Halted Receive Dispatch Arm -/

theorem extractHaltedRecvOptE_sessOK {n : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt)))
      (fun _ opt => ∀ x : Bool × Bytes × Bool, opt = some x → x.2.1.length ≤ L_inj ℓ n) 0 :=
  ng _ rfl fun ρ hp _ x hx => by
    have hq := hP ρ hp; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
    dsimp only [envHd, envTl, e2eSessionCodec] at hq; subst hq; dsimp only [Q_sess] at hQ
    rcases inp with ((((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _)
    · cases hx
    · cases hx
    · dsimp only [extractHaltedRecvOptE, smQenc, Expr.v0, Expr.eval, Env.get] at hx
      injection hx with hx'; rw [← hx']; change c.length ≤ L_inj ℓ n
      have hQ' : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
      have hbv := bv8List_encode_length c
      simp only [List.length_cons, List.length_append] at hQ'; dsimp only [L_inj]; omega
    · dsimp only [extractHaltedRecvOptE, smQenc, Expr.v0, Expr.eval, Env.get] at hx
      injection hx with hx'; rw [← hx']; change c.length ≤ L_inj ℓ n
      have hQ' : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
      have hbv := bv8List_encode_length c
      simp only [List.length_cons, List.length_append] at hQ'; dsimp only [L_inj]; omega
    · cases hx

/-- Concrete `(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)` `SessOK` for the halted receive arm. -/
theorem simHaltedStepDispatchC_recv_opCap_sessOK [Inhabited Pt] {n qep q k : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapDlIj : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (inp : (SessG ℓ).Domain) {P0 : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP0 : ∀ ρ, P0 ρ → F8Reach ℓ q k (envHd ρ)) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
      idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    let recvHookC := recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp
    SessOK (I := reSampI f8BaseI (f8ReFn (by omega))) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (WD16 (by omega) (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (by omega) (sessOpAnsCap ℓ) capTag fig8CapNat))
      (fun ρ₁ : Env (.prod .bool (.prod (B 32) .bool) ::
          [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) =>
        P0 (envTl ρ₁) ∧ (envHd ρ₁).2.1.length ≤ L_inj ℓ n)
      (lF8C (by omega) (.bind (.ret (.ite (.snd (.snd .v0))
            (findRevHonestIdxE q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))) .none))
        (.bind (callSub1C recvHookC (.pair (.fst .v2) .v1))
          (.ret (.pair (.pair .none (.pair (.fst .v0) .none))
            (.pair (.snd .v0) (kemOnDeliverPostAtomicE q (.fst .v2) .v1 (.fst .v0) (.snd .v3))))))))
      (fun _ (v : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)).denote) =>
        F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro fwdSpec sameSpec newSpec recvHookC
  have hw0 : 0 < w := by omega
  let A : AnsPred (reSampI f8BaseI (f8ReFn hw0)) :=
    fig8ChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat
  have hSuite := f8SessQueryCodeAll_opCap_suite (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hw192 capTag
  have hCrypto := f8CryptoQuerySuite_opCap (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw0 capTag
  let j := q - k
  have hjLt : j < q := by omega
  have hjMono : j + 1 ≤ q - (k - 1) := by omega
  have hq1Fit : Fits w (q + 1) := fits64 hw64 (by omega)
  have hWio : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS (qep := qep) hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; linarith)
  let Bparse : ℕ := 1650 * L_inj ℓ n + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27
  let Bkdec : ℕ := knownSeedBudget ℓ w q (25001 * q + 25000)
  let Bchal : ℕ := max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij)
  let PaHook : (recvHookInpT ℓ Pt).denote → Prop := fun x =>
    SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ L_inj ℓ n
  refine haltedRecvArm_poly_sessOK (n := n) (q := q) (k := k)
    (Bfind := q * (150 * ℓ + 2 ^ 27) + 2 ^ 20)
    (Bhook := q * (750 * ℓ + 2 ^ 31) + 4117 * L_inj ℓ n + 90000 * ℓ + Bchal + Bparse + Bkdec + 2 ^ 40 + 2 ^ 24)
    (Bchal := Bchal) (Bcrypto := Bparse + Bkdec)
    (StFPost := fun sf => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sf ∧ RawSnapsWF sf.2.2.2)
    (StHPost := F8Reach ℓ q (k - 1)) hw64 hw192 hℓ hq32 hk0 hkq A qc inp
    (fun sf tr ⟨hsC, hwf⟩ htr =>
      ⟨sat_mono (aEnc ℓ Pt) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt))
        (f8ReachShp ℓ q (j + 1)) (f8ReachShp ℓ q (q - (k - 1))) _ (f8ReachShp_mono hjMono) ⟨hsC, htr⟩, hwf⟩)
    _ _ _
    ((liftSessReE_ite_sessOK (Q := fun _ _ => True) (ngT (.snd (.snd .v0)))
      (findRevHonestIdxE_poly_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit
        (fits_w100 hWio) (honestE := ssHonest (scBase (.fst .v1))) (qBE := .fst .v0)
        (wE := .fst (.snd .v0)) rfl rfl rfl fun ρ₁ hp₁ => by
          simp only [ssHonest, scBase, Expr.eval, eval_v0, eval_v1]
          exact ⟨(hP0 _ hp₁.1).1.1.1.2.2.2.2.1, hp₁.2⟩)
      (ngT .none <~ Nat.zero_le _)) <~ (Nat.zero_add _).le)
    ((callSub1C_f8 (Q := fun _ out => f8PostOut ℓ q j out)
      (ng (Q := fun _ x => PaHook x) (.pair (.fst .v2) .v1) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v1, eval_v2]; have hR := hP0 _ hp₂.1.1
        exact ⟨hR.1.1, hR.2, hp₂.1.2⟩)
      ((recvHookOfBranchesC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite hCrypto
        qep q j (L_inj ℓ n) hq32 hjLt hqep (Nat.le_add_left _ _) hWio
        (P := fun ρh => PaHook (envHd ρh)) (fun _ h => h)).conseq
        (fun _ h => h) (fun _ _ _ h _ _ => h) le_rfl)) <~ (Nat.zero_add _).le)
    ((kemOnDeliverPostAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc
      (f8QuerySuite_toPolyPrim hPt hSuite) q q j hq1Fit (qBE := .fst .v2) (jOptE := .v1)
      (rrOptE := .fst .v0) (trE := .snd .v3) (ngT _) (ngT _) (ngT _) (ng _ rfl fun ρ₃ hp₃ _ => by
        simp only [Expr.eval, eval_v3]; exact (hP0 _ hp₃.1.1.1).1.2)) <~ (by omega : _ ≤ 2 ^ 34))
    le_rfl
    (by have hq : q * (750 * ℓ + 2 ^ 31) ≤ q * (900 * ℓ + 2 ^ 31) := Nat.mul_le_mul_left q (by omega)
        linarith)
    (by dsimp only [Bchal]; rw [max_le_iff]; dsimp only [f8TightChalWeight]; omega)
    (by dsimp only [Bparse, Bkdec, knownSeedBudget, L_honest]
        have hw1 : q * (3 * w + 2 ^ 37) ≤ q * (3 * 192 + 2 ^ 37) := Nat.mul_le_mul_left q (by omega)
        have hw2 : (25001 * q + 25000 + 1) * (w + 2 ^ 20) ≤ (25001 * q + 25001) * (192 + 2 ^ 20) :=
          Nat.mul_le_mul (by omega) (by omega)
        linarith)

end F8RecvNew

abbrev findRevHonestIdxE_sessOK := @AutoSessOuterdfSimRecv.findRevHonestIdxE_poly_sessOK

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
