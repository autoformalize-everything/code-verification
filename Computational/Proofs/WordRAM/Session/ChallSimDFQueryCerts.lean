/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, liftReC and callMacroAux appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import smDFPureAuxBundle appears in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import sessDynKit, dfSessQueryCode_tight, fig8DFChalAnsA appear in exported theorems
import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim

/-!
# `smDFPureAuxBundle` query call-site certificate surface (`ChallSimDFQueryCerts`)

**Not trusted.** Compact facade exporting `sessOK_callQueryVar`, `smDFSrcSig`, and `smDFSrcIface`
from `SessRestRegimeChallSim`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (smIfaceDF smSig)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Iface Sig Ty atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)

/-- **Bare query macro `Comp.query g (.var .zero)` at a call site** (`callMacroAux`). -/
theorem sessOK_callQueryVar {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt)) (auxT : Ty (atomicSig ℓ Pt))
    (Γ : List (Ty S₁)) (g : I.Tag)
    {QPre : (I.dom g).denote → auxT.denote → Prop}
    {QPost : (I.dom g).denote → auxT.denote → (I.cod g).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr g)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr g)) x y →
      ValFitsW w enc (I.cod g) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (I.dom g :: mapCtx f auxT Γ) =>
        QPre (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)))
      (liftReC C K Dh encPt encT decT lam I hw0
        (callMacroAux f auxT Γ
          (Comp.query (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := withAtomicSmp I) g
            (.var .zero))))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)) y) Bq :=
  SessRestRegimeChallSim.sessOK_callQueryVar f auxT Γ g hWq hA

/-- Source signature of `smDFPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smDFSrcSig (ℓ : ℕ) (Pt : Type) : Sig :=
  smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Source interface of `smDFPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def smDFSrcIface (ℓ : ℕ) (Pt : Type) :=
  smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

end Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts
