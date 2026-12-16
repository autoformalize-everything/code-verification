/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost  -- proof-setup: allow-public-import dfStepT, fwdOrElseOptE, fwdMkCE, and fwdHonestCE appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv  -- proof-setup: allow-public-import shared target-polymorphic receive SOK engine
public import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep  -- proof-setup: allow-public-import shared polymorphic receive step functors
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend  -- proof-setup: allow-public-import DFQuerySuite, DFReach, and spqrSiteD1600 appear in exported SessOK theorems

/-!
# DF-Specific Receive Helpers (`OuterDFSimDFSOKRecvBase`)

**Not trusted.** Thin DF-specific companion to `OuterDFRegimeSimStep` and `AutoSessOuterdfSimRecv`,
providing `dfStepShp`, `dfStepShpAmb`, and thin instantiations of `fwdMkCE_pred_sessOK`,
`fwdOrElseOptE_sessOK`, `fwdHonestCE_df_sessOK`, and `optPtEqAtomicE_df_sessOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B Env Expr Iface PtT SMTagDF Ty atomicSessionOps atomicSig fig8CtT
  fig8SmIfaceDF lctT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfStepT
  fwdHonestCE fwdMkCE fwdOrElseOptE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (optPtEqAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet ssHonest)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (dfQuerySuite_toPolyPrim
  noGrow_sessOK sat_ex_mono sat_simFullShpAmb_of_simFullShp sat_simFullShp_succ_of_simFullShpAmb
  simFullShpAmb)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (optPtEqAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (honestFindBase_poly_sessOK
  mkCBase_poly_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (honestFig8CtShp listCap natCap
  simBaseShp simFullShp spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite
  liftSessReE_letE_sessOK liftSessReE_pair_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReE)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB

section DFSpecificRecv

@[expose] def dfStepShp (ℓ q j : ℕ) {Pt : Type} : Shp (dfStepT ℓ Pt) :=
  (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j)))

/-- Shape for `dfStepT ℓ Pt` with explicit `ambCap` ceiling on `ssAmb`. -/
@[expose] def dfStepShpAmb (ℓ q j ambCap : ℕ) {Pt : Type} : Shp (dfStepT ℓ Pt) :=
  (simFullShpAmb ℓ q j ambCap, (listCap q j, honestFig8CtShp ℓ (natCap j)))

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_dfStepShpAmb_of_dfStepShp {q j : ℕ} {st : (dfStepT ℓ Pt).denote}
    (hst : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) st) :
    SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st :=
  ⟨sat_simFullShpAmb_of_simFullShp hst.1, hst.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_dfStepShp_succ_of_dfStepShpAmb {q j : ℕ} {st : (dfStepT ℓ Pt).denote}
    (hst : SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st) :
    SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) st :=
  ⟨sat_simFullShp_succ_of_simFullShpAmb hst.1, sat_ex_mono (Nat.le_succ j) hst.2⟩

theorem fwdMkCE_pred_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {Qt : Env Γ → ℕ → Prop} {QT : Env Γ → Option Pt → Prop}
    {Qlct : Env Γ → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {tE : Expr aSessOps Γ .nat} {T?E : Expr aSessOps Γ (.opt PtT)}
    {lctE : Expr aSessOps Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    {Bh Bt BT Blct : ℕ}
    (hhon : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) honestCE) (fun ρ c? => ∀ c, c? = some c → Qc ρ c) Bh)
    (ht : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) tE) Qt Bt)
    (hT : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) T?E) QT BT)
    (hlct : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) lctE) Qlct Blct)
    (hmk : ∀ ρ t T? lct, P ρ → Qt ρ t → QT ρ T? → Qlct ρ lct → Qc ρ ((t, T?), lct)) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE))
      Qc (Bh + Bt + BT + Blct + 16000) :=
  mkCBase_poly_sessOK hw64 hw192 hhon ht hT hlct hmk

/-- `SessOK` for `fwdOrElseOptE C K Dh encPt encT decT lam e1 e2` (`≤ B1 + B2`). -/
theorem fwdOrElseOptE_sessOK {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD aSessOps (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {α : Ty sSig} {P : Env Γ → Prop}
    {e1 e2 : Expr aSessOps Γ (.opt α)} {Qx : Env Γ → α.denote → Prop} {B1 B2 : ℕ}
    (h1 : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e1) (fun ρ ox => ∀ v, ox = some v → Qx ρ v) B1)
    (h2 : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e2) (fun ρ oy => ∀ v, oy = some v → Qx ρ v) B2) :
    SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (fwdOrElseOptE C K Dh encPt encT decT lam e1 e2))
      (fun ρ oz => ∀ v, oz = some v → Qx ρ v) (B1 + B2) := by
  dsimp only [fwdOrElseOptE, eLet]
  exact (liftSessReE_letE_sessOK (Qb := fun (ρ : Env Γ) oz => ∀ v, oz = some v → Qx ρ v)
    (liftSessReE_pair_sessOK h1 h2)
    (noGrow_sessOK (.caseOpt (.fst .v0) (.snd .v0) (.some .v0)) rfl fun ρ₁ hp₁ _ v hv => by
      rcases ρ₁ with _ | ⟨⟨ox, _⟩, _⟩
      dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hv
      cases ox with
      | none => exact hp₁.2.2 v hv
      | some _ => cases Option.some.inj hv; exact hp₁.2.1 _ rfl)) <~ (by omega)

theorem fwdHonestCE_df_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    (L q j W_cap : ℕ) (hL : Fits w L) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sE : Expr aSessOps Γ (simBaseT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {Bs Bq Bw : ℕ}
    (hs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sE)
      (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) s) Bs)
    (hqP : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) Bq)
    (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ wv => wv.length ≤ W_cap) Bw) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdHonestCE C K Dh encPt encT decT lam L sE qBE wE))
      (fun _ c? => ∀ c, c? = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Bs + Bq + Bw + L * (150 * ℓ + 2 ^ 27)) :=
  honestFindBase_poly_sessOK (j := j) false hw64 hw192 hℓ L hL hWio (ssHonest (.fst .v0)) rfl
    hs hqP hw fun _ _ _ _ _ hs0 p hp => hs0.2.2.2.2.1.2 p hp

theorem optPtEqAtomicE_df_sessOK [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (capTag : SMTagDF → ℕ)
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {a b : Expr aSessOps Γ (.opt PtT)} {Ba Bb : ℕ}
    (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ _ => True) Ba)
    (hb : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) b) (fun _ _ => True) Bb) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (optPtEqAtomicE a b))
      (fun _ _ => True) (Ba + Bb + 2 ^ 20) :=
  optPtEqAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) ha hb

end AutoVars

end DFSpecificRecv

abbrev noGrow_sessOK := @AutoSessOuterdfSimPolyBase.noGrow_sessOK
abbrev defaultMcPlain_df_sessOK := @AutoSessOuterdfSimPolyAux.defaultMcPlain_poly_sessOK
abbrev findRevHonestIdxE_df_sessOK := @AutoSessOuterdfSimRecv.findRevHonestIdxE_poly_sessOK
abbrev lctSaltEqOfLctAtomicE_df_sessOK := @AutoSessOuterdfSimPolyAux.lctSaltEqOfLctAtomicE_poly_sessOK

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase
