/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost  -- proof-setup: allow-public-import recvSameBranchAtomicC, semFwdHookAtomicC, and shared receive ASTs appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow, and RAMWidthOK appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK  -- proof-setup: allow-public-import CryptoQuerySuite appears in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase  -- proof-setup: allow-public-import spqrSiteD1600, simFullShp, RawSnapsWF, L_honest, L_inj, natCap, listCap, skCap, and outerSessXS appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import liftSessReE_*_sessOK, pureOp_siteD1600_le, tightSessOpHooks, and smRTFitsTS_of_arms_lt1M appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC and liftSessReE appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv  -- proof-setup: allow-public-import shared target-polymorphic receive SOK engine re-exported for F8 callers
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8QuerySuite, F8Reach, f8ReachShp, f8AnsShp, and fig8SmIface SessOK combinators appear in exported theorems
import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `simFig8` `recvSame` + `semFwdHook` `SessOK` Step Walk (`Session/OuterDFSimF8SOKRecvSame`)

**Not trusted.** Proves the `SessOK` step walk for `simFig8`'s existing-chain receive branch
(`recvSameBranchAtomicC`) and forward hook (`semFwdHookAtomicC`), delegating shared receive
engines to `OuterDFRegimeSimStep` and `AutoSessOuterdfSimRecv`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B Env Expr Iface PlainT PtT SMTag Ty atomicSessionOps atomicSig fig8CtT
  fig8SmIface lctT lpubT recvResultT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame

open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (kDecOutT
  knownSeedDecryptAtomicFastC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  sentEntryT simBaseT simFullT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet getChainDE sOpPure scBase
  scKept scMk scSent scSnaps ssChains ssHonest ssMir)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKInpT
  evalCKSAtomicC fwaC' fwaCi? fwaIsDel fwaPk fwaPq' fwaQ fwaSC fwaW fwdAnsInpT fwdHookInpT fwhC'
  fwhCi? fwhHonest fwhIsDel fwhPk fwhPq' fwhQ fwhSC fwhToAnsInp fwhW honestFindE inTransitHonestE
  isResAcceptedE mkCE onAccBase onAccCi? onAccI onAccIsDel onAccM onAccPk onAccPq' onAccQ onAccT
  onAccW onAcceptInpT onAcceptPureAtomicC onAnsBase onAnsCi? onAnsIsDel onAnsPk onAnsPq' onAnsQ
  onAnsRes onAnsW onAnswerInpT onAnswerPureAtomicC poI poLct poPk poPq' poT? recvOutT
  recvSameBranchAtomicC recvSameInpT resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW
  rsyC rsyCi? rsyPk rsyPq' rsyQ rsyR rsySC rsyW scUpdateKeptRecv semFwdAnswerAtomicC
  semFwdHookAtomicC semResyncAtomicC smRrFullT)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (lctSaltEqOfLctAtomicE_poly_sessOK
  sOpPure_plainDefault_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (len_le_of_sat_bytes32
  natCap_mono noGrowE noGrow_sessOK sat_bytes32_of_len_le sat_keptShp_mono sat_optPt sat_plain
  sat_simBaseShp_succ_of_simBaseShpAmb sat_simFullShpAmb_of_simFullShp
  sat_simFullShp_succ_of_simFullShpAmb simBaseShpAmb simFullShpAmb wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (getChainDE_sessOK ghostChainShp
  ghostRejectsE_sessOK)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (caseChalAns_poly_sessOK
  chalDom_dl_ij_weight_le dlIjChalSwitch_poly_sessOK eqCDelNotSafe_poly_sessOK eval_v0 eval_v1
  eval_v2 eval_v3 evalCKSBody_poly_sessOK fig8Ct_wireAndHon_of_parts fits_hon400 fits_w100
  get_succ_eq_envTl get_zero_eq_envHd ghostChainsAccept_poly_sessOK honestFindBase_poly_sessOK
  onAcceptBody_poly_sessOK scKeptRecvPair_poly_sessOK wireFig8CtShp_mono)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite SnapEntryWF
  knownSeedDecryptAtomicFastC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF honestBytesShp
  honestFig8CtShp keptShp listCap natCap outerPrimCap simBaseShp simFullShp skCap spqrSiteD1600
  tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (liftSessReE_caseOpt_sessOK
  liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReE)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8QuerySuite f8AnsShp
  f8QuerySuite_toPolyPrim liftSessReC_chalQuery_f8_sessOK)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

abbrev liftSessReC_ite_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_ite_rel_sessOK
abbrev liftSessReC_caseOpt_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_caseOpt_rel_sessOK

/-- Dynamic work budget of `knownSeedDecryptAtomicFastC` on honest `deliver` wires (`0 * n`). -/
@[expose] def knownSeedBudget (ℓ w L Kc : ℕ) : ℕ :=
  2500 * L_honest ℓ + L * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37

private abbrev f8RecvPost (ℓ q j : ℕ) {Pt : Type} [BitCodec Pt]
    (out : (recvOutT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
  RawSnapsWF out.2.2.2.2

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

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
local notation "sEnc" => aEnc ℓ Pt

private theorem ng {ιW : Type} {W : OracleSpec ιW} {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD aSessOps (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr aSessOps Γ t) (hng : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e) Q 0 :=
  noGrow_sessOK e hng hpost

private theorem ngT {ιW : Type} {W : OracleSpec ιW} {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD aSessOps (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    (e : Expr aSessOps Γ t) (hng : noGrowE e = true := by rfl) :
    SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e) (fun _ _ => True) 0 :=
  noGrow_sessOK e hng fun _ _ _ => trivial

private theorem f8Refuse {q j B : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (sCE : Expr aSessOps Γ (simFullT ℓ Pt))
    (hng : noGrowE sCE = true)
    (hs : ∀ ρ, P ρ → SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (sCE.eval ρ) ∧
      RawSnapsWF (sCE.eval ρ).2.2.2) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 (.pair (.some (.inl .unit)) sCE))
      (fun _ out => f8RecvPost ℓ q j out) B :=
  (noGrow_sessOK _ (by dsimp only [noGrowE]; simp [hng]) fun ρ hp _ =>
    let ⟨h1, h2⟩ := hs ρ hp; ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb h1, h2⟩) <~
    (Nat.zero_le _)

private theorem f8PackFull {q j Bk : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)}
    {P : Env (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt) :: Γ) → Prop}
    {kpE : Expr aSessOps _ (.prod (keptT ℓ Pt) (keptT ℓ Pt))}
    (sCE : Expr aSessOps _ (simFullT ℓ Pt)) (hngS : noGrowE sCE = true)
    (hpre : ∀ ρ, P ρ →
      SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ).1 ∧
      SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ).2 ∧
      SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (sCE.eval ρ) ∧
      RawSnapsWF (sCE.eval ρ).2.2.2)
    (hkp : SOKw A (WD16 hw0 qc) P (lF8E hw0 kpE)
      (fun _ kp => SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1)) kp) Bk) :
    SOKw A (WD16 hw0 qc) P
      (lF8E hw0 (.pair (.fst .v0) (scMk (.snd .v0) kpE (scSent sCE) (scSnaps sCE))))
      (fun _ out => f8RecvPost ℓ q j out) Bk := by
  dsimp only [scMk]
  have hrr0 := ng (A := A) (WD := WD16 hw0 qc) (P := P) (.fst .v0) rfl fun ρ hp _ => by
    simp only [Expr.eval, eval_v0]; exact (hpre ρ hp).1
  have hb0 := ng (A := A) (WD := WD16 hw0 qc) (P := P) (.snd .v0) rfl fun ρ hp _ => by
    simp only [Expr.eval, eval_v0]; exact (hpre ρ hp).2.1
  have hrest := ng (A := A) (WD := WD16 hw0 qc) (P := P)
    (Q := fun _ (p : (Ty.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt))).denote) =>
      (SatE (.list (sentEntryT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.1 p.1 ∧
      SatE (.list (snapT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.2 p.2) ∧ RawSnapsWF p.2)
    (.pair (scSent sCE) (scSnaps sCE)) (by dsimp only [scSent, scSnaps, noGrowE]; simp [hngS])
    fun ρ hp _ =>
      let ⟨_, _, hs, hwf⟩ := hpre ρ hp
      let hsFull := sat_simFullShp_succ_of_simFullShpAmb hs
      ⟨⟨hsFull.2.2.1, hsFull.2.2.2⟩, hwf⟩
  exact (liftSessReE_pair_sessOK hrr0
    (liftSessReE_pair_sessOK hb0 (liftSessReE_pair_sessOK hkp hrest))).conseq
    (fun _ h => h) (fun _ _ _ ⟨hrr, hb, hk, hss, hwf⟩ => ⟨hrr, ⟨hb, hk, hss⟩, hwf⟩) (by omega)

/-! ## §1. Public `honestFindE_sessOK` & `mkCE_pred_sessOK` -/

theorem honestFindE_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface sSig (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (L q j W_cap : ℕ) (hL : Fits w L) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {Bs Bq Bw : ℕ}
    (hs : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) sCE)
      (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC) Bs)
    (hqP : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) qBE)
      (fun _ _ => True) Bq)
    (hw : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) wE)
      (fun _ wv => wv.length ≤ W_cap) Bw) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (honestFindE L sCE qBE wE))
      (fun _ c? => ∀ c, c? = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Bs + Bq + Bw + L * (150 * ℓ + 2 ^ 27)) := by
  dsimp only [honestFindE, CryptoGames.SM.otherE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eMapOpt]
  exact honestFindBase_poly_sessOK (j := j) true hw64 hw192 hℓ L hL hWio
    (ssHonest (scBase (.fst .v0))) rfl hs hqP hw fun _ _ _ _ _ hs0 p hp => hs0.1.2.2.2.2.1.2 p hp

theorem mkCE_pred_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))} {qc : QueryCode f8BaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {tE : Expr aSessOps Γ .nat} {T?E : Expr aSessOps Γ (.opt PtT)}
    {lctE : Expr aSessOps Γ (lctT (ℓ := ℓ) (Pt := Pt))} {Bh Bfb : ℕ}
    (hhon : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) honestCE)
      (fun ρ c? => ∀ c, c? = some c → Qc ρ c) Bh)
    (hfb : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.pair (.pair tE T?E) lctE)) Qc Bfb) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (mkCE honestCE tE T?E lctE)) Qc
      (Bh + Bfb + 16000) := by
  dsimp only [mkCE, eLet]
  let tTop := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (∀ c, (envHd ρ₁).1 = some c → Qc (envTl ρ₁) c) ∧ Qc (envTl ρ₁) (envHd ρ₁).2
  let P2 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ Qc (envTl (envTl ρ₂)) (envHd ρ₂)
  have hsalt := (lctSaltEqOfLctAtomicE_poly_sessOK (A := A) (qc := qc) hw64 hw192
    (ngT (P := P2) .v0) (ngT (P := P2) (.snd (.snd .v1)))) <~T (by omega : _ ≤ 16000)
  exact (liftSessReE_letE_sessOK (Qb := Qc) (liftSessReE_pair_sessOK hhon hfb)
    ((liftSessReE_caseOpt_sessOK (Q := fun (ρ₁ : Env (tTop :: Γ)) c' => Qc (envTl ρ₁) c')
      (ng (P := P1) (Q := fun ρ₁ opt => ∀ c, opt = some c → Qc (envTl ρ₁) c) (.fst .v0) rfl
        fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.1)
      ((ng (P := P1) (Q := fun ρ₁ c' => Qc (envTl ρ₁) c') (.snd .v0) rfl
        fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.2) <~ (Nat.zero_le 16000))
      ((liftSessReE_ite_sessOK
        (Q := fun (ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) c' => Qc (envTl (envTl ρ₂)) c')
        hsalt
        (ng (P := P2) (Q := fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') .v0 rfl
          fun ρ₂ hp₂ _ => by simp only [eval_v0]; exact hp₂.2)
        (ng (P := P2) (Q := fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') (.snd .v1) rfl
          fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v1]; exact hp₂.1.2.2)) <~
        (by omega : _ ≤ 16000))) <~ (by omega : _ ≤ 16000))) <~ (by omega)

/-! ## §2. Internal `onAccept`, `onAnswer`, `semResync`, `semFwdAnswer`, & Public Hooks -/

private theorem rr_bounds_of_f8AnsShp_dl_ij {j : ℕ} (capTag : SMTag → ℕ) (g₀ : SMTag)
    (hg : g₀ = .dl ∨ g₀ = .ij) (y : ((fig8SmIface ℓ Pt).cod g₀).denote)
    (hs : SatE ((fig8SmIface ℓ Pt).cod g₀) (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y) :
    match g₀ with
    | .dl | .ij => ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
    | _ => True := by
  have hcap : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  rcases hg with rfl | rfl <;> exact fun rr hy => by rw [hy] at hs; exact ⟨hs.1.trans hcap, hs.2.1.trans hcap⟩

section PrivF8Base

variable (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
  (A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64))))
  (qc : QueryCode
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))

include hw64 hw192 hℓ A qc

private theorem onAcceptPureAtomicC_sessOK (L qep' q j W_cap : ℕ)
    (hL1 : Fits w (L + 1)) (hqep : Fits w (qep' + 1))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {inpE : Expr aSessOps Γ (onAcceptInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
      (fun _ x =>
        SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.2.2.2) Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (onAcceptPureAtomicC L qep' inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Binp + L * (150 * ℓ + 2 ^ 27)) := by
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  dsimp only [onAcceptPureAtomicC]; rw [liftSessReC_bind, liftSessReC_bind]
  let P0 : Env (onAcceptInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
    (envHd ρ₀).2.2.1.length ≤ W_cap ∧ (envHd ρ₀).2.2.2.2.1 ≤ natCap (j + 1) ∧
    (envHd ρ₀).2.2.2.2.2.1 ≤ natCap (j + 1) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.2.2.2
  have hchains := ghostChainsAccept_poly_sessOK (j := j) (A := A) (qc := qc) hw64 hnc1 (P := P0)
    (onAccCi? .v0) (onAccPk .v0) (onAccT .v0) (onAccI .v0)
    (pGet (ssChains (onAccBase .v1)) (onAccQ .v1))
    (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)) (onAccI .v1) rfl rfl rfl rfl rfl rfl rfl
    fun ρ₀ hp₀ => by
      have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb hp₀.2.1
      simp only [onAccT, onAccI, pGet, ssChains, onAccBase, onAccQ, Expr.eval, eval_v0, eval_v1]
      have hcs : SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1)))
          (if (envHd ρ₀).2.1 = true then (envHd ρ₀).1.2.2.2.2.2.1.2 else (envHd ρ₀).1.2.2.2.2.2.1.1) := by
        cases (envHd ρ₀).2.1 <;> [exact hs1.2.2.2.2.2.1.1; exact hs1.2.2.2.2.2.1.2]
      exact ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1, fun _ => hcs, fun _ => ⟨hcs, hp₀.2.2.2.2.1⟩⟩
  let P1 : Env (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (envHd ρ₁)
  have hbody := onAcceptBody_poly_sessOK (qep := qep') (L := L) (q := q) (j := j) (W_cap := W_cap)
    (A := A) (qc := qc) hw64 hw192 hℓ hL1 hqep hnc3 hWio (P := P1)
    (onAccBase .v1) .v0 (onAccQ .v1) (onAccIsDel .v1) (onAccW .v1) (onAccT .v1) (onAccI .v1)
    (onAccM .v1) (onAccPq' .v1) (onAccBase .v2) .v1 (onAccQ .v2) (onAccT .v2) (onAccI .v2)
    (onAccM .v2) (onAccPq' .v2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun ρ₁ hp₁ => by
      simp only [onAccBase, onAccW, onAccT, onAccI, onAccPq', Expr.eval, eval_v0, eval_v1]
      exact ⟨hp₁.1.2.1, hp₁.2, hp₁.1.2.2.1, hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1, hp₁.1.2.2.2.2.2⟩)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact (SessOK.bind hinp (SessOK.bind hchains hbody)) <~ (by omega)

private theorem onAnswerPureAtomicC_sessOK (L qep' q j W_cap : ℕ)
    (hL1 : Fits w (L + 1)) (hqep : Fits w (qep' + 1))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {inpE : Expr aSessOps Γ (onAnswerInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
      (fun _ x =>
        SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        x.2.2.1.length ≤ W_cap ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.1 ∧
        ∀ rr, x.2.2.2.2.2.2.2 = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)) Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (onAnswerPureAtomicC L qep' inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Binp + L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400) := by
  let hw0 : 0 < w := by omega
  let outShp : Shp (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)) :=
    (((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))), simBaseShp (Pt := Pt) ℓ q (j + 1))
  let Bans : ℕ := L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400
  dsimp only [onAnswerPureAtomicC]; rw [liftSessReC_bind]
  let P0 : Env (onAnswerInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
    (envHd ρ₀).2.2.1.length ≤ W_cap ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.1 ∧
    ∀ rr, (envHd ρ₀).2.2.2.2.2.2.2 = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
  let tAcc := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
  let P2 : Env (tAcc :: smRrFullT ℓ Pt :: onAnswerInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P0 (envTl (envTl ρ₂)) ∧ (envHd ρ₂).1 ≤ natCap (j + 1) ∧ (envHd ρ₂).2.1 ≤ natCap (j + 1)
  have hmDef : SOKw A (WD16 hw0 qc) P2
      (lF8E hw0 (.caseOpt (.snd (.snd .v0)) (sOpPure .plainDefault .unit) (.snd .v0)))
      (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m) (100 * ℓ + 6400) :=
    (liftSessReE_caseOpt_sessOK (ng (P := P2) (.snd (.snd .v0)) rfl fun _ _ _ _ _ => trivial)
      (sOpPure_plainDefault_sessOK hw64 hw192 hℓ)
      ((ng (.snd .v0) rfl fun _ _ _ => sat_plain _) <~ (Nat.zero_le _))) <~ (by omega)
  have hz := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) e hng (fun ρ₂ _ _ => (rfl : e.eval ρ₂ = e.eval ρ₂))
  have haccInp := (liftSessReE_pair_sessOK (hz (onAnsBase .v2) rfl) (liftSessReE_pair_sessOK (hz (onAnsQ .v2) rfl)
    (liftSessReE_pair_sessOK (hz (onAnsW .v2) rfl) (liftSessReE_pair_sessOK (hz (onAnsIsDel .v2) rfl)
      (liftSessReE_pair_sessOK (hz (.fst .v0) rfl) (liftSessReE_pair_sessOK (hz (.fst (.snd .v0)) rfl)
        (liftSessReE_pair_sessOK hmDef (liftSessReE_pair_sessOK (hz (onAnsCi? .v2) rfl)
          (liftSessReE_pair_sessOK (hz (onAnsPk .v2) rfl) (hz (onAnsPq' .v2) rfl)))))))))).conseq
    (Q' := fun _ (x : (onAcceptInpT ℓ Pt).denote) =>
      SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧ x.2.2.1.length ≤ W_cap ∧
      x.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.2.2.2)
    (B' := 100 * ℓ + 6400) (fun _ h => h)
    (fun ρ₂ _ hp₂ ⟨hb, _, hw1, _, ht1, hi1, _, _, _, hpq1⟩ => by
      simp only [onAnsBase, onAnsW, onAnsPq', Expr.eval, eval_v0, eval_v2] at hb hw1 ht1 hi1 hpq1
      rw [← hb, ← hw1, ← ht1, ← hi1, ← hpq1]
      exact ⟨hp₂.1.2.1, hp₂.1.2.2.1, hp₂.2.1, hp₂.2.2, hp₂.1.2.2.2.1⟩) (by omega)
  exact (SessOK.bind (Qb := fun _ out => SatE _ outShp out) hinp
    (caseChalAns_poly_sessOK (hw0 := hw0) (A := A) (qc := qc) (B := Bans) (P := P0)
      (Qrr := fun _ rr => rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
      (Qout := fun out => SatE _ outShp out)
      (onAnsRes .v0) (.pair (.some (.inl .unit)) (onAnsBase .v0))
      (.pair (.some (.inl .unit)) (onAnsBase .v2)) _
      (ng (P := P0) (onAnsRes .v0) rfl fun ρ₀ hp₀ _ v hv rr hrr => by
        simp only [onAnsRes, Expr.eval, eval_v0] at hv; subst hrr; exact hp₀.2.2.2.2 rr hv)
      ((ng (.pair (.some (.inl .unit)) (onAnsBase .v0)) rfl fun ρ₀ hp₀ _ => by
        simp only [onAnsBase, Expr.eval, eval_v0]; exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₀.2.1⟩) <~
        (Nat.zero_le Bans))
      ((ng (.pair (.some (.inl .unit)) (onAnsBase .v2)) rfl fun ρ₂ hp₂ _ => by
        simp only [onAnsBase, Expr.eval, eval_v2]; exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₂.2.1⟩) <~
        (Nat.zero_le Bans))
      ((onAcceptPureAtomicC_sessOK hw64 hw192 hℓ A qc L qep' q j W_cap hL1 hqep hnc3 hWio haccInp) <~
        (by dsimp only [Bans]; omega)))) <~ (by dsimp only [Bans]; omega)

end PrivF8Base

section PrivF8RS

variable [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
  (idA idB : IdentityKey) (capTag : SMTag → ℕ)
  (A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64))))
  (qc : QueryCode
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
  (hSuite : F8QuerySuite C K Dh encPt encT decT lam w
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64) capTag A qc)

include hw64 hw192 hPt hℓ idA idB capTag A qc hSuite

private theorem semResyncAtomicC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (L qep T q j : ℕ) (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1))
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc3 : Fits w (natCap (j + 1) + 3))
    (hTSk : T + maxForwardJumps ≤ skCap q) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {inpE : Expr aSessOps Γ (resyncInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
      (fun _ x => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧ SatE (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) x.2.2.2.2.2.2.1 ∧
        ∀ r, x.2.2.2.2.2.2.2 = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (semResyncAtomicC idA idB L qep T inpE))
      (fun _ out => f8RecvPost ℓ q j out)
      (Binp + L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38) := by
  let hw0 : 0 < w := by omega
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hncjFit : Fits w (natCap j) := fits_mono ((natCap_mono (Nat.le_succ j)).trans (Nat.le_add_right _ 3)) hnc3
  have hLh400 := fits_hon400 hw64 hℓ; have hLh100 := fits_w100 hLh400
  let Bacc : ℕ := L * (150 * ℓ + 2 ^ 27) + 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37
  let BB : ℕ := L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38
  dsimp only [semResyncAtomicC]; rw [liftSessReC_bind]
  let P0 : Env (resyncInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
    RawSnapsWF (envHd ρ₀).1.2.2.2 ∧ SatE (B 32) (honestBytesShp ℓ) (envHd ρ₀).2.2.1 ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.1 ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₀).2.2.2.2.2.2.1 ∧
    ∀ r, (envHd ρ₀).2.2.2.2.2.2.2 = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  let P1 : Env (kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₁ => P0 (envTl ρ₁) ∧ ((envHd ρ₁).1 ≤ natCap (j + 1) ∧ (envHd ρ₁).2.1 ≤ natCap (j + 1))
  have hdlQry := (liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .dl
      ((), wireFig8CtShp (L_honest ℓ) (natCap j)) rfl
      (SessOK.ret (P := P1) (e := .pair (rsyQ .v1) (rsyC .v1)) A _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ₁ hp₁ _ => by simp only [rsyC, Expr.eval, eval_v1]; exact ⟨trivial, hp₁.1.2.2.2.2.2.1⟩)
        (fun _ _ _ => le_rfl))) <~T
    (by have hd := chalDom_dl_ij_weight_le (Pt := Pt) (ℓ := ℓ) (W_cap := L_honest ℓ) hw64 hw192 hncjFit
        change 0 + 97 * (24 + tyDomBits ((fig8SmIface ℓ Pt).dom .dl) _) + _ ≤ _; linarith :
      _ ≤ 873 * L_honest ℓ + 200000 + f8TightChalWeight w capTag .dl)
  let P2 : Env (.opt (smRrFullT ℓ Pt) :: kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ True
  let tAcc := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
  let P4 : Env (tAcc :: smRrFullT ℓ Pt :: .opt (smRrFullT ℓ Pt) :: kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₄ => P2 (envTl (envTl ρ₄)) ∧ True
  have honAcc := onAcceptPureAtomicC_sessOK hw64 hw192 hℓ A qc L qep q j (L_honest ℓ) hL1 hqep hnc3 hLh100
    (P := P4) (inpE := .pair (scBase (rsySC .v4)) (.pair (rsyQ .v4) (.pair (rsyW .v4) (.pair (.bool true)
      (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.snd (.snd (.snd .v3)))
        (.pair (rsyCi? .v4) (.pair (rsyPk .v4) (rsyPq' .v4))))))))))
    (ng _ rfl fun ρ₄ hp₄ _ => by
      simp only [scBase, rsySC, rsyW, rsyPq', Expr.v4, Expr.eval, eval_v3, get_zero_eq_envHd, get_succ_eq_envTl]
      have hp0 := hp₄.1.1.1
      exact ⟨hp0.2.1.1, len_le_of_sat_bytes32 hp0.2.2.2.1, hp₄.1.1.2.1, hp₄.1.1.2.2, hp0.2.2.2.2.1⟩)
  let P5 : Env (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt) :: tAcc :: smRrFullT ℓ Pt ::
      .opt (smRrFullT ℓ Pt) :: kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₅ => P4 (envTl ρ₅) ∧
      (SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ₅).1 ∧
       SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ₅).2)
  have hretPack := f8PackFull (P := P5) (rsySC .v5) rfl
    (fun ρ₅ hp₅ => by
      simp only [rsySC, Expr.v5, Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]
      exact ⟨hp₅.2.1, hp₅.2.2, hp₅.1.1.1.1.2.1, hp₅.1.1.1.1.2.2.1⟩)
    (scKeptRecvPair_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
      hTMfjFit hnc1 hTSk hLh400 (P := P5) (sCE := rsySC .v5) (qBE := rsyQ .v5) (cE := rsyC .v5)
      rfl rfl rfl fun ρ₅ hp₅ => by
        simp only [rsySC, rsyC, Expr.v5, Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]
        exact ⟨hp₅.1.1.1.1.2.1.2.1, len_le_of_sat_bytes32 hp₅.1.1.1.1.2.2.2.2.2.1.2.2.1.1⟩)
  have hcaseDl := caseChalAns_poly_sessOK (hw0 := hw0) (A := A) (qc := qc) (B := Bacc) (P := P2)
    (Qrr := fun _ _ => True) (Qout := f8RecvPost ℓ q j)
    .v0 (.pair (.some (.inl .unit)) (rsySC .v2)) (.pair (.some (.inl .unit)) (rsySC .v4)) _
    (ng (P := P2) .v0 rfl fun _ _ _ _ _ _ _ => trivial)
    (f8Refuse (B := Bacc) (rsySC .v2) rfl fun ρ₂ hp₂ => by
      simp only [rsySC, Expr.eval, eval_v2]; exact ⟨hp₂.1.1.2.1, hp₂.1.1.2.2.1⟩)
    (f8Refuse (B := Bacc) (rsySC .v4) rfl fun ρ₄ hp₄ => by
      simp only [rsySC, Expr.v4, Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]
      exact ⟨hp₄.1.1.2.1, hp₄.1.1.2.2.1⟩)
    ((liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _).symm ▸
      ((SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) honAcc hretPack) <~
        (by dsimp only [Bacc]; linarith)))
  have hsomeR := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
      (.query SMTag.dl (.pair (rsyQ .v1) (rsyC .v1))) _).symm ▸
    ((SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hdlQry hcaseDl).conseq
      (B' := BB) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [BB, Bacc, L_honest]; linarith))
  exact (SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hinp (liftSessReC_caseOpt_sessOK
    (Qe := fun _ (opt : Option (kDecOutT ℓ Pt).denote) =>
      ∀ r, opt = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    (Q := fun _ out => f8RecvPost ℓ q j out)
    (ng (P := P0) (rsyR .v0) rfl fun ρ₀ hp₀ _ => by simp only [rsyR, Expr.eval, eval_v0]; exact hp₀.2.2.2.2.2.2)
    ((f8Refuse (B := BB) (rsySC .v0) rfl fun ρ₀ hp₀ => by
      simp only [rsySC, Expr.eval, eval_v0]; exact ⟨hp₀.2.1, hp₀.2.2.1⟩).conseq
      (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsomeR.conseq (fun ρ₁ ⟨hp₀, hq⟩ => ⟨hp₀, hq (envHd ρ₁) rfl⟩) (fun _ _ _ h => h) le_rfl))) <~
    (by dsimp only [BB]; linarith)

private theorem semFwdAnswerAtomicC_sessOK (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (L qep T q j W_cap : ℕ) (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1))
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc3 : Fits w (natCap (j + 1) + 3))
    (hTSk : T + maxForwardJumps ≤ skCap q) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {inpE : Expr aSessOps Γ (fwdAnsInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
      (fun _ x => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.1 ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2) Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (semFwdAnswerAtomicC idA idB L qep T inpE))
      (fun _ out => f8RecvPost ℓ q j out)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 14000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + 2 ^ 38) := by
  let hw0 : 0 < w := by omega
  have hL : Fits w L := fits_mono (by omega) hL1
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3; have hW100 := fits_w100 hWio
  dsimp only [semFwdAnswerAtomicC, inTransitHonestE, CryptoGames.SM.isSomeE, CryptoGames.SM.otherE]
  rw [liftSessReC_bind, liftSessReC_bind, liftSessReC_bind]
  let P0 : Env (fwdAnsInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
    RawSnapsWF (envHd ρ₀).1.2.2.2 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.1 ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2
  let Bchal : ℕ := 873 * W_cap + 200000 +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij)
  have hdlArg : SOKw A (WD16 hw0 qc) P0 (.ret (.pair (fwaQ .v0) (fwaC' .v0)))
      (fun _ ve => SatE ((fig8SmIface ℓ Pt).dom .dl) ((), wireFig8CtShp W_cap (natCap (j + 1))) ve) 0 :=
    SessOK.ret A _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ₀ hp₀ _ => by simp only [fwaC', Expr.eval, eval_v0]; exact ⟨trivial, hp₀.2.2.2.2.2⟩)
      (fun _ _ _ => le_rfl)
  have hdW := chalDom_dl_ij_weight_le (Pt := Pt) (ℓ := ℓ) (W_cap := W_cap) hw64 hw192 hncFit
  have hchalIte := dlIjChalSwitch_poly_sessOK (q := q) (j := j) (W_cap := W_cap) (Bchal := Bchal)
    hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) L hL hWio (P := P0)
    (Qres := fun (y : Option (smRrFullT ℓ Pt).denote) =>
      ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
    (sE := fwaSC .v0) (qBE := fwaQ .v0) (c'E := fwaC' .v0) (scBase (.fst .v0)) rfl _ _
    (ng (Q := fun _ s => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) s)
      _ rfl fun ρ₀ hp₀ _ => by simp only [fwaSC, Expr.eval, eval_v0]; exact hp₀.2.1) (ngT _)
    (ng _ rfl fun ρ₀ hp₀ _ => by simp only [fwaC', Expr.eval, eval_v0]; exact len_le_of_sat_bytes32 hp₀.2.2.2.2.2.2.2.1.1)
    (fun _ _ _ _ _ hs0 => hs0.1)
    ((liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .dl
        ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl hdlArg).conseq (B' := Bchal) (fun _ h => h)
      (fun _ y _ hs => rr_bounds_of_f8AnsShp_dl_ij (j := j) capTag .dl (.inl rfl) y hs)
      (by have := le_max_left (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij)
          change 0 + 97 * (24 + tyDomBits (Ty.bool.prod (fig8CtT (ℓ := ℓ) (Pt := Pt))) _) + _ ≤ Bchal
          dsimp only [Bchal]; omega))
    ((liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ij
        ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl hdlArg).conseq (B' := Bchal) (fun _ h => h)
      (fun _ y _ hs => rr_bounds_of_f8AnsShp_dl_ij (j := j) capTag .ij (.inr rfl) y hs)
      (by have := Nat.le_max_right (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij)
          change 0 + 97 * (24 + tyDomBits (Ty.bool.prod (fig8CtT (ℓ := ℓ) (Pt := Pt))) _) + _ ≤ Bchal
          dsimp only [Bchal]; omega))
  let P1 : Env (.opt (smRrFullT ℓ Pt) :: fwdAnsInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ ∀ rr, envHd ρ₁ = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
  have honAns := onAnswerPureAtomicC_sessOK hw64 hw192 hℓ A qc L qep q j W_cap hL1 hqep hnc3 hW100
    (P := P1) (inpE := .pair (scBase (fwaSC .v1)) (.pair (fwaQ .v1) (.pair (fwaW .v1)
      (.pair (fwaIsDel .v1) (.pair (fwaCi? .v1) (.pair (fwaPk .v1) (.pair (fwaPq' .v1) .v0)))))))
    (ng _ rfl fun ρ₁ hp₁ _ => by
      simp only [scBase, fwaSC, fwaW, fwaPq', Expr.eval, eval_v0, eval_v1]
      exact ⟨hp₁.1.2.1.1, hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1, hp₁.2⟩)
  let P2 : Env (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt) ::
      .opt (smRrFullT ℓ Pt) :: fwdAnsInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧
      (SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ₂).1 ∧
       SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ₂).2)
  have hkeptNew := liftSessReE_ite_sessOK (ngT (P := P2) (isResAcceptedE .v1))
    (scKeptRecvPair_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
      hTMfjFit hnc1 hTSk hWio (P := P2) (sCE := fwaSC .v2) (qBE := fwaQ .v2) (cE := fwaC' .v2)
      rfl rfl rfl fun ρ₂ hp₂ => by
        simp only [fwaSC, fwaC', Expr.eval, eval_v2]
        exact ⟨hp₂.1.1.2.1.2.1, len_le_of_sat_bytes32 hp₂.1.1.2.2.2.2.2.2.2.1.1⟩)
    ((ng (scKept (fwaSC .v2)) rfl fun ρ₂ hp₂ _ => by
      simp only [scKept, fwaSC, Expr.eval, eval_v2]
      exact ⟨sat_keptShp_mono (Nat.le_succ j) hp₂.1.1.2.1.2.1.1,
        sat_keptShp_mono (Nat.le_succ j) hp₂.1.1.2.1.2.1.2⟩) <~ (Nat.zero_le _))
  have hretPack := f8PackFull (P := P2) (fwaSC .v2) rfl
    (fun ρ₂ hp₂ => by simp only [fwaSC, Expr.eval, eval_v2]; exact ⟨hp₂.2.1, hp₂.2.2, hp₂.1.1.2.1, hp₂.1.1.2.2.1⟩)
    hkeptNew
  have hLsum : L * (300 * ℓ + 2 ^ 29) + L * (150 * ℓ + 2 ^ 27) ≤ L * (450 * ℓ + 2 ^ 30) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left L (by omega)
  exact (SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hinp
    (SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hchalIte
      (SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) honAns hretPack))) <~
    (by dsimp only [Bchal]; linarith)

end PrivF8RS

/-! ## §3. Public `semFwdHookAtomicC_sessOK` & `recvSameBranchAtomicC_sessOK` -/

/-- **Zero-residual `SessOK` step walk for `semFwdHookAtomicC idA idB L qep B_cap T Kc inpE`**. -/
theorem semFwdHookAtomicC_sessOK [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
    (L qep B_cap T Kc q j W_cap : ℕ) (hL64 : L + 1 < 2 ^ 64) (hKc64 : Kc < 2 ^ 64)
    (hB64 : B_cap < 2 ^ 64) (hnc62 : natCap j ≤ 2 ^ 62) (hL1 : Fits w (L + 1))
    (hqep : Fits w (qep + 1)) (hB : Fits w B_cap) (hTMfjFit : Fits w (T + maxForwardJumps))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hBnc : B_cap ≤ natCap (j + 1)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {inpE : Expr aSessOps Γ (fwdHookInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
      (fun _ x => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧ x.2.2.1.length ≤ W_cap ∧
        (x.2.2.2.1 = true → SatE (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) x.2.2.2.2.2.2.2.2) ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.1 ∧
        (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
          x.2.2.2.2.2.2.2.2) Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        knownSeedBudget ℓ w L Kc + 2 ^ 40) := by
  let hw0 : 0 < w := by omega
  have hL : Fits w L := fits_mono (by omega) hL1
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hW100 := fits_w100 hWio
  have hbC : Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31) := by
    have hc : 400 * (6 * 10 ^ 6 + 2 ^ 22 + 8) + 2 ^ 31 < (2 : ℕ) ^ 64 := by norm_num
    have hle : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 400 * (6 * 10 ^ 6 + 2 ^ 22 + 8) + 2 ^ 31 := by
      dsimp only [L_honest]; linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hle hc) (Nat.pow_le_pow_right (by norm_num) hw64)
  let Bkdec : ℕ := knownSeedBudget ℓ w L Kc
  let Btotal : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40
  let Binner : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 39 + 2 ^ 38
  dsimp only [semFwdHookAtomicC]; rw [liftSessReC_bind]
  let P0 : Env (fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
    RawSnapsWF (envHd ρ₀).1.2.2.2 ∧ (envHd ρ₀).2.2.1.length ≤ W_cap ∧
    ((envHd ρ₀).2.2.2.1 = true → SatE (B 32) (honestBytesShp ℓ) (envHd ρ₀).2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2.2) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.1 ∧
    (∀ c0, (envHd ρ₀).2.2.2.2.2.2.2.1 = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2.2
  have hnoneHon := (semFwdAnswerAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    hcapTag L qep T q j W_cap hL1 hqep hTMfjFit hnc3 hTSk hWio (P := P0) (inpE := fwhToAnsInp .v0)
    (ng _ rfl fun ρ₀ hp₀ _ => by
      simp only [fwhToAnsInp, fwhSC, fwhQ, fwhW, fwhIsDel, fwhCi?, fwhPk, fwhPq', fwhC',
        Expr.eval, eval_v0]
      exact ⟨hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.1, hp₀.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2⟩)).conseq
    (B' := Btotal) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Btotal]; linarith)
  let P1 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₁ => P0 (envTl ρ₁) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₁)
  have hguard := eqCDelNotSafe_poly_sessOK (q := q) (j := j) (W_cap := W_cap) hw64 hw192 hPt hℓ A qc
    (f8QuerySuite_toPolyPrim hPt hSuite) hW100 hncj3 (P := P1)
    .v0 (fwhC' .v1) (fwhIsDel .v1) (ssMir (scBase (fwhSC .v1))) rfl rfl rfl rfl fun ρ₁ hp₁ => by
      simp only [fwhC', ssMir, scBase, fwhSC, Expr.eval, eval_v0, eval_v1]
      exact ⟨len_le_of_sat_bytes32 hp₁.2.2.2.1.1,
        len_le_of_sat_bytes32 hp₁.1.2.2.2.2.2.2.2.2.2.1.1, hp₁.1.2.1.1.1⟩
  let P1del : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₁ => P1 ρ₁ ∧ (envHd (envTl ρ₁)).2.2.2.1 = true
  have hevalCK : SOKw A (WD16 hw0 qc) P1del
      (lF8C hw0 (evalCKSAtomicC idA idB L B_cap T Kc
        (.pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1)))))))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (L * (150 * ℓ + 2 ^ 28) + 60000 * ℓ + 2 ^ 39 + Bkdec) := by
    dsimp only [evalCKSAtomicC]; rw [liftSessReC_bind]
    let Pck : Env (evalCKInpT ℓ Pt :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρc =>
      P1del (envTl ρc) ∧ SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρc).1 ∧
      RawSnapsWF (envHd ρc).1.2.2.2 ∧ SatE (B 32) (honestBytesShp ℓ) (envHd ρc).2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρc).2.2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρc).2.2.2.2
    have hkcall := (knownSeedDecryptAtomicFastC_sessOK hw64 hw192 hPt hℓ (fits_mono (by linarith) hbC) hbC
      hL64 hKc64 hB64 A qc hCrypto idA idB (P := Pck) (scSnaps (.fst .v0)) (.fst (.snd .v0))
      (.fst (.fst (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))
      (ng _ rfl fun ρc hpc _ e he => by
        simp only [scSnaps, Expr.eval, eval_v0] at he
        have heM := List.mem_of_mem_take he
        exact ⟨(hpc.2.1.2.2.2.2 e heM).2.1.trans hnc62, hpc.2.2.1 e heM⟩)
      (ngT _) (ngT _)
      (ng _ rfl fun ρc hpc _ => by simp only [Expr.eval, eval_v0]; exact len_le_of_sat_bytes32 hpc.2.2.2.1)
      (ng _ rfl fun ρc hpc _ => by simp only [Expr.eval, eval_v0]; exact len_le_of_sat_bytes32 hpc.2.2.2.2.2.2.2.1.1)).conseq
      (Q' := fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ B_cap ∧ r.2.1 ≤ B_cap)
      (B' := Bkdec) (fun _ h => h) (fun _ _ _ hy inner r h1 h2 => ⟨(hy inner r h1 h2).1, (hy inner r h1 h2).2.1⟩)
      (by dsimp only [Bkdec, knownSeedBudget]; linarith)
    exact (SessOK.bind
      (ng (P := P1del)
        (Q := fun _ (x : (evalCKInpT ℓ Pt).denote) =>
          SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
          RawSnapsWF x.1.2.2.2 ∧ SatE (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) x.2.2.2.1 ∧
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) x.2.2.2.2)
        (.pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1))))) rfl
        fun ρ₁ hp₁ _ => by
          simp only [fwhSC, fwhW, fwhC', Expr.eval, eval_v0, eval_v1]
          obtain ⟨hwHon, hc'Hon⟩ := hp₁.1.1.2.2.2.2.1 hp₁.2
          exact ⟨hp₁.1.1.2.1, hp₁.1.1.2.2.1, hwHon, hp₁.1.2, hc'Hon⟩)
      (evalCKSBody_poly_sessOK false hw64 hw192 hPt hℓ idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
        hL hB hTMfjFit hnc1 hTSk hBnc (P := Pck) (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0)))) rfl rfl rfl rfl
        (fun ρc hpc => by
          simp only [Expr.eval, eval_v0]
          exact ⟨hpc.2.1, len_le_of_sat_bytes32 hpc.2.2.2.2.1.2.2.1.1,
            hpc.2.2.2.2.2.1.1, len_le_of_sat_bytes32 hpc.2.2.2.2.2.2.2.1.1⟩) hkcall)) <~ (by omega)
  let P2ck : Env (.opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) ::
      fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P1del (envTl ρ₂) ∧ ∀ inner r, envHd ρ₂ = some inner → inner = some r →
      r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  let P3ck : Env (.opt (kDecOutT ℓ Pt) :: .opt (.opt (kDecOutT ℓ Pt)) ::
      fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₃ =>
    P2ck (envTl ρ₃) ∧ ∀ r, envHd ρ₃ = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  have hresync := (semResyncAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    hcapTag L qep T q j hL1 hqep hTMfjFit hnc3 hTSk (P := P3ck)
    (inpE := .pair (fwhSC .v3) (.pair (fwhQ .v3) (.pair (fwhW .v3) (.pair (fwhCi? .v3)
      (.pair (fwhPk .v3) (.pair (fwhPq' .v3) (.pair .v2 .v0)))))))
    (ng _ rfl fun ρ₃ hp₃ _ => by
      simp only [fwhSC, fwhW, fwhPq', Expr.eval, eval_v0, eval_v2, eval_v3]
      have hp1d := hp₃.1.1; obtain ⟨hwHon, _⟩ := hp1d.1.1.2.2.2.2.1 hp1d.2
      exact ⟨hp1d.1.1.2.1, hp1d.1.1.2.2.1, hwHon, hp1d.1.1.2.2.2.2.2.1, hp1d.1.2, hp₃.2⟩)) <~
    (by linarith : _ ≤ L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38)
  have hcaseCK := liftSessReC_caseOpt_sessOK
    (Qe := fun _ (opt : Option (Option (kDecOutT ℓ Pt).denote)) =>
      ∀ inner, opt = some inner → ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    (Q := fun _ out => f8RecvPost ℓ q j out)
    (ng (P := P2ck) .v0 rfl fun ρ₂ hp₂ _ inner h1 r h2 => by simp only [eval_v0] at h1; exact hp₂.2 inner r h1 h2)
    ((f8Refuse (B := L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38)
      (fwhSC .v2) rfl fun ρ₂ hp₂ => by
        simp only [fwhSC, Expr.eval, eval_v2]; exact ⟨hp₂.1.1.1.2.1, hp₂.1.1.1.2.2.1⟩).conseq
      (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hresync.conseq (fun ρ₃ ⟨hp₂, hq⟩ => ⟨hp₂, hq (envHd ρ₃) rfl⟩) (fun _ _ _ h => h) le_rfl)
  have hLsum : L * (150 * ℓ + 2 ^ 28) + L * (150 * ℓ + 2 ^ 27) ≤ L * (450 * ℓ + 2 ^ 30) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left L (by omega)
  have hthenBr := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _).symm ▸
    ((SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hevalCK hcaseCK).conseq
      (B' := Binner) (fun _ h => h) (fun _ _ _ h => h)
      (by have := le_max_left (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij)
          dsimp only [Binner]; linarith))
  have helseBr := (semFwdAnswerAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    hcapTag L qep T q j W_cap hL1 hqep hTMfjFit hnc3 hTSk hWio (P := P1) (inpE := fwhToAnsInp .v1)
    (ng _ rfl fun ρ₁ hp₁ _ => by
      simp only [fwhToAnsInp, fwhSC, fwhQ, fwhW, fwhIsDel, fwhCi?, fwhPk, fwhPq', fwhC',
        Expr.eval, eval_v1]
      exact ⟨hp₁.1.2.1, hp₁.1.2.2.1, hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.2.1, hp₁.1.2.2.2.2.2.2.2⟩)).conseq
    (B' := Binner) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Binner]; linarith)
  have hsomeHon := (liftSessReC_ite_sessOK (Q := fun _ out => f8RecvPost ℓ q j out) hguard
    (hthenBr.conseq (fun _ ⟨h1, h2⟩ => ⟨h1, by simpa only [fwhIsDel, Expr.eval, eval_v1] using h2 rfl⟩)
      (fun _ _ _ h => h) le_rfl)
    (helseBr.conseq (fun _ ⟨h1, _⟩ => h1) (fun _ _ _ h => h) le_rfl)).conseq
    (B' := Btotal) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Binner, Btotal]; linarith)
  exact (SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hinp (liftSessReC_caseOpt_sessOK
    (Qe := fun _ opt => ∀ c0, opt = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
    (Q := fun _ out => f8RecvPost ℓ q j out)
    (ng (P := P0) (fwhHonest .v0) rfl fun ρ₀ hp₀ _ => by
      simp only [fwhHonest, Expr.eval, eval_v0]; exact hp₀.2.2.2.2.2.2.1)
    (hnoneHon.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsomeHon.conseq (fun ρ₁ ⟨hp₀, hq⟩ => ⟨hp₀, hq (envHd ρ₁) rfl⟩) (fun _ _ _ h => h) le_rfl))) <~
    (by dsimp only [Btotal, Bkdec]; linarith)

/-- **Zero-residual `SessOK` step walk for `recvSameBranchAtomicC idA idB L qep B_cap T Kc inpE`**. -/
theorem recvSameBranchAtomicC_sessOK [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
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
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {inpE : Expr aSessOps Γ (recvSameInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
      (fun _ x => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧ RawSnapsWF x.1.2.2.2 ∧
        x.2.2.1.length ≤ W_cap ∧ (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
        x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
        (∀ c0, x.2.2.2.2.2.1 = some c0 →
          SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)) Binp) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (recvSameBranchAtomicC idA idB L qep B_cap T Kc inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧ RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        knownSeedBudget ℓ w L Kc + 2 ^ 40 + 2 ^ 20) := by
  let hw0 : 0 < w := by omega
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  dsimp only [recvSameBranchAtomicC]; rw [liftSessReC_bind]
  let P0 : Env (recvSameInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
    (envHd ρ₀).2.2.1.length ≤ W_cap ∧ ((envHd ρ₀).2.2.2.1 = true → (envHd ρ₀).2.2.1.length ≤ L_honest ℓ) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.1.1 ∧
    (envHd ρ₀).2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
    (envHd ρ₀).2.2.2.2.1.2.2.2.2.2.1.1.length ≤ (envHd ρ₀).2.2.1.length ∧
    (∀ c0, (envHd ρ₀).2.2.2.2.2.1 = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
  have hgE := getChainDE_sessOK hw64 (natCap j)
    (ng (A := A) (WD := WD16 hw0 qc) (P := P0) (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) rfl
      fun ρ₀ hp₀ _ => by
        simp only [pGet, ssChains, scBase, rsmSC, rsmQ, Expr.eval, eval_v0]
        cases (envHd ρ₀).2.1 <;> [exact hp₀.2.1.1.2.2.2.2.2.1.1; exact hp₀.2.1.1.2.2.2.2.2.1.2])
    (ngT (A := A) (WD := WD16 hw0 qc) (P := P0) (rsmCi .v0) rfl)
  have hrej := ghostRejectsE_sessOK hw64 (hgE <~T le_rfl)
    (ngT (A := A) (WD := WD16 hw0 qc) (P := P0) (poI (rsmParsed .v0)) rfl)
  let Bfwd : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
    knownSeedBudget ℓ w L Kc + 2 ^ 40 + 16000
  let Qc : Env (recvSameInpT ℓ Pt :: Γ) → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun ρ₀ c' =>
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
    ((envHd ρ₀).2.2.2.1 = true →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')
  have hfb := (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK
      (liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
        (liftSessReE_snd_sessOK (Q₂ := fun _ (p : ℕ × ℕ × List ℕ) => p.1 ≤ natCap j) hgE
          fun _ _ hg => hg.2.1) fun _ _ hp => hp.trans hncLe)
      (ng (P := P0) (Q := fun _ op => SatE (.opt PtT) (1, 768) op) (poT? (rsmParsed .v0)) rfl
        fun _ _ _ => sat_optPt hPt _))
    (ng (P := P0) (Q := fun ρ₀ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd ρ₀).2.2.1.length)
      (poLct (rsmParsed .v0)) rfl fun ρ₀ hp₀ _ => by
        simp only [poLct, rsmParsed, Expr.eval, eval_v0]
        exact ⟨hp₀.2.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2.1⟩)).conseq
    (Q' := Qc) (B' := 0) (fun _ h => h) (fun ρ₀ _ hp₀ ⟨⟨ht1, hT1⟩, hlct1, hlctLen⟩ =>
      fig8Ct_wireAndHon_of_parts ht1 hT1 hlct1 hlctLen hp₀.2.2.2.1 hp₀.2.2.2.2.1) (by omega)
  have hmkC := (mkCE_pred_sessOK hw64 hw192 Qc (ng (rsmHonest .v0) rfl fun ρ₀ hp₀ _ c0 hc0 => by
      simp only [rsmHonest, Expr.eval, eval_v0] at hc0
      have hsW : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp (L_honest ℓ) (natCap j)) c0 :=
        hp₀.2.2.2.2.2.2.2.2 c0 hc0
      exact ⟨wireFig8CtShp_mono hsW hLhLe hncLe, fun _ => wireFig8CtShp_mono hsW le_rfl hncLe⟩) hfb) <~
    (by omega : _ ≤ 16000)
  have hz := fun {t : Ty sSig} (e : Expr aSessOps _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P0) (Q := fun ρ₀ v => v = e.eval ρ₀) e hng (fun _ _ _ => rfl)
  let Qfwd : (fwdHookInpT ℓ Pt).denote → Prop := fun y =>
    SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) y.1 ∧ RawSnapsWF y.1.2.2.2 ∧
    y.2.2.1.length ≤ W_cap ∧ (y.2.2.2.1 = true → SatE (B 32) (honestBytesShp ℓ) y.2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) y.2.2.2.2.2.2.2.2) ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y.2.2.2.2.2.2.1 ∧
    (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
    SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) y.2.2.2.2.2.2.2.2
  have hfwdInp : SOKw A (WD16 hw0 qc) P0 (lF8E hw0 (.pair (rsmSC .v0) (.pair (rsmQ .v0)
      (.pair (rsmW .v0) (.pair (rsmIsDel .v0) (.pair (.some (rsmCi .v0)) (.pair (poPk (rsmParsed .v0))
        (.pair (poPq' (rsmParsed .v0)) (.pair (rsmHonest .v0) (mkCE (rsmHonest .v0)
          (.fst (.snd (getChainDE (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0))
            (rsmCi .v0)))) (poT? (rsmParsed .v0)) (poLct (rsmParsed .v0))))))))))))
      (fun _ y => Qfwd y) 16000 :=
    (liftSessReE_pair_sessOK (hz (rsmSC .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmQ .v0) rfl)
      (liftSessReE_pair_sessOK (hz (rsmW .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmIsDel .v0) rfl)
        (liftSessReE_pair_sessOK (hz (.some (rsmCi .v0)) rfl)
          (liftSessReE_pair_sessOK (hz (poPk (rsmParsed .v0)) rfl)
            (liftSessReE_pair_sessOK (hz (poPq' (rsmParsed .v0)) rfl)
              (liftSessReE_pair_sessOK (hz (rsmHonest .v0) rfl) hmkC)))))))).conseq
      (Q' := fun _ y => Qfwd y) (fun _ h => h)
      (fun ρ₀ _ hp₀ ⟨hsEq, _, hwEq, hdelEq, _, _, hpqEq, hhonEq, hcWire, hcHon⟩ => by
        simp only [rsmSC, rsmW, rsmIsDel, poPq', rsmParsed, rsmHonest, Expr.eval, eval_v0]
          at hsEq hwEq hdelEq hpqEq hhonEq
        dsimp only [Qfwd]; rw [hsEq, hwEq, hdelEq, hpqEq, hhonEq]
        exact ⟨sat_simFullShpAmb_of_simFullShp hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.1,
          fun hdel => ⟨sat_bytes32_of_len_le (hp₀.2.2.2.2.1 hdel), hcHon hdel⟩,
          hp₀.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2.2, hcWire⟩) (by omega)
  have hfwdBr := (semFwdHookAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
    hCrypto L qep B_cap T Kc q j W_cap hL64 hKc64 hB64 hnc62 hL1 hqep hB hTMfjFit hnc3 hTSk hBnc
    hWio hfwdInp).conseq (B' := Bfwd) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bfwd]; linarith)
  exact (SessOK.bind (Qb := fun _ out => f8RecvPost ℓ q j out) hinp
    (liftSessReC_ite_sessOK (Q := fun _ out => f8RecvPost ℓ q j out) hrej
      ((f8Refuse (B := Bfwd) (rsmSC .v0) rfl fun ρ₀ hp₀ => by
        simp only [rsmSC, Expr.eval, eval_v0]; exact ⟨sat_simFullShpAmb_of_simFullShp hp₀.2.1, hp₀.2.2.1⟩).conseq
        (fun _ ⟨h, _⟩ => h) (fun _ _ _ h => h) le_rfl)
      (hfwdBr.conseq (fun _ ⟨h, _⟩ => h) (fun _ _ _ h => h) le_rfl))) <~ (by dsimp only [Bfwd]; linarith)

end AutoVars

-- Compatibility re-exports for downstream F8 and QFit modules (external & internal)
abbrev bytesEq_honest_ioFits := @AutoSessOuterdfSimRecv.bytesEq_honest_ioFits
abbrev bytesEq_honest_work_le := @AutoSessOuterdfSimRecv.bytesEq_honest_work_le
abbrev encode_opt_recvResult_len_le := @AutoSessOuterdfSimPolyAux.encode_opt_recvResult_len_le
abbrev exprFitsW_of_noGrowE := @AutoSessOuterdfSimPolyBase.exprFitsW_of_noGrowE
abbrev exprWork_of_noOpE := @AutoSessOuterdfSimPolyBase.exprWork_of_noOpE
abbrev findChainIdxE_sessOK := @AutoSessOuterdfSimRecv.findChainIdxE_sessOK
abbrev fits_of_le_outerSessXS := @AutoSessOuterdfSimPolyBase.fits_of_le_outerSessXS
abbrev fits_outerSessXS := @AutoSessOuterdfSimPolyBase.fits_outerSessXS
abbrev getChainDE_sessOK := @AutoSessOuterdfSimRecv.getChainDE_sessOK
abbrev lctSaltEqOfLctAtomicE_sessOK := @AutoSessOuterdfSimPolyAux.lctSaltEqOfLctAtomicE_poly_sessOK
abbrev len_le_of_sat_bytes32 := @AutoSessOuterdfSimPolyBase.len_le_of_sat_bytes32
abbrev liftSessReE_and_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_and_sessOK
abbrev liftSessReE_anyB_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_anyB_sessOK
abbrev liftSessReE_caseSum_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_caseSum_sessOK
abbrev liftSessReE_inl_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_inl_sessOK
abbrev liftSessReE_not_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_not_sessOK
abbrev liftSessReE_orE_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_orE_sessOK
abbrev liftSessReE_pureOp_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_pureOp_sessOK
abbrev listCap_mono := @AutoSessOuterdfSimPolyBase.listCap_mono
abbrev mInTransitE_sessOK := @AutoSessOuterdfSimRecv.mInTransitE_sessOK
abbrev mSafeInjE_sessOK := @AutoSessOuterdfSimRecv.mSafeInjE_sessOK
abbrev natCap_mono := @AutoSessOuterdfSimPolyBase.natCap_mono
abbrev noGrow_sessOK := @AutoSessOuterdfSimPolyBase.noGrow_sessOK
abbrev noOpE_of_noGrowE := @AutoSessOuterdfSimPolyBase.noOpE_of_noGrowE
abbrev qFree_of_noOpE := @AutoSessOuterdfSimPolyBase.qFree_of_noOpE
abbrev sat_bv256 := @AutoSessOuterdfSimPolyBase.sat_bv256
abbrev sat_bytes32_of_len_le := @AutoSessOuterdfSimPolyBase.sat_bytes32_of_len_le
abbrev sat_optPt := @AutoSessOuterdfSimPolyBase.sat_optPt
abbrev sat_plain := @AutoSessOuterdfSimPolyBase.sat_plain
abbrev sat_pt768 := @AutoSessOuterdfSimPolyBase.sat_pt768
abbrev sat_simFullShpAmb_of_simFullShp := @AutoSessOuterdfSimPolyBase.sat_simFullShpAmb_of_simFullShp
abbrev sat_simFullShp_succ_of_simFullShpAmb := @AutoSessOuterdfSimPolyBase.sat_simFullShp_succ_of_simFullShpAmb
abbrev sat_u32 := @AutoSessOuterdfSimPolyBase.sat_u32
abbrev sat_u64 := @AutoSessOuterdfSimPolyBase.sat_u64

export AutoSessOuterdfSimPolyBase (noGrowE noOpE wireBytesShp wireFig8CtShp)
export AutoSessOuterdfSimPolyBase (simBaseShpAmb simFullShpAmb)
export AutoSessOuterdfSimRecv (ghostChainShp)

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
