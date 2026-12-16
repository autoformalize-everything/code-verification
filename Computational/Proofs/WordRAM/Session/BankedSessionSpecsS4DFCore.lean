/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import WireBij appears in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import WireQDom appears in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampI and reSampR appear in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 -- proof-setup: allow-public-import sessChalQDomWhere re-exported for s4 DF callers
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import sessFig8DFAnsCap and sessFig8DFQPred appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase -- proof-setup: allow-public-import dynInTy appears in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Session.Fig8Compile -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, sessBaseIface, sessReSampFn, and withAtomicSmp appear in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs -- proof-setup: allow-public-import fig8SmRTSer appears in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in DynOuterDFTightExtra signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst -- proof-setup: allow-public-import outerDFQinOf appears in sessFig8DFQPred_to_outerDFQinOf signature
import Computational.Proofs.WordRAM.Session.NatFieldsFit

/-!
# External Seam for `#22` Session Slice `s4` DF Tight-Extra Bridges (`BankedSessionSpecsS4DFCore`)

**Not trusted.** Thin external seam preserving `sessChalQDomWhere`, `DynOuterDFTightExtra`, and
`sessFig8DFQPred_to_outerDFQinOf` for `AutoSessBankedQDom` and Stage 3–4 regime closers.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (BV256 CostedReduction Iface atomicFig8Ops atomicSig fig8CtT fig8SmCodecDF lpubT)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessFig8DFAnsCap sessFig8DFQPred)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed sessBaseIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf)

abbrev sessChalQDomWhere := @AutoSessBankedStage34.sessChalQDomWhere

/-- Packaged tight per-tag `Fig8DFG` output bit-length (`sessFig8DFAnsCap ℓ q n`) and outgoing
challenger `WireQDom` (`sessChalQDomWhere hI n_out qPredOut`) obligation on a dynamic `OuterDF`
reduction `R_dyn` across all `x = ((idA, idB), ())`. -/
structure DynOuterDFTightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop where
  extra : ∀ (idA idB : IdentityKey),
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_dyn))
    let Q_dom := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI n_out qPredOut
    ∃ ReachExtra : ℕ → R_re.σ.denote → Prop,
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
        ReachExtra q v.2) ∧
      (∀ k tq s, k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
          ReachExtra k v.2) ∧
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons ((idA, idB), ()) .nil)) ∧
      (∀ k tq s, k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)))) ∧
      (∀ k s b, k ≤ q → ReachExtra k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil))))

/-- `sessFig8DFQPred ℓ n t` implies `outerDFQinOf Pt ℓ w n t` on any `RAMWordWindow w`. -/
theorem sessFig8DFQPred_to_outerDFQinOf {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) {t : (Fig8DFG Pt ℓ).Domain}
    (ht : sessFig8DFQPred ℓ n t) :
    outerDFQinOf Pt ℓ w n t := by
  obtain ⟨hFit, hNat60⟩ := ht
  have hpow : 2 ^ 60 ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (le_trans (by decide : 60 ≤ 64) hWin.1)
  have hLpub : ∀ (k : ℕ) pub,
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit k
        (lpubT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.lpubV pub) := by
    rintro k ⟨_, _, _, _ | _⟩ <;> exact ⟨trivial, trivial, trivial, trivial⟩
  have hOptBV : ∀ (k : ℕ) (r : Option (BitVec 256)),
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit k
        (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) r := by rintro k (_ | _) <;> exact trivial
  have hCt : ∀ (k : ℕ) (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt),
      c.1.1 < 2 ^ k → c.2.1 < 2 ^ k →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit k
        (fig8CtT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.fig8CtV c) := by
    rintro k ⟨⟨_, _ | _⟩, _, _⟩ h1 h2 <;> exact ⟨⟨h1, trivial⟩, h2, ⟨trivial, trivial⟩, trivial⟩
  have hFitK : ∀ k, 2 ^ 60 ≤ 2 ^ k →
      natFieldsFit k (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t := by
    intro k hk
    rcases t with (((((⟨_, ⟨pub, _⟩, r⟩ | ⟨_, ⟨pub0, _⟩, ⟨pub1, _⟩, r⟩) |
        ⟨_, c⟩) | ⟨_, c⟩) | _) | ⟨_, c1, c2⟩)
    · exact ⟨trivial, ⟨hLpub k pub, trivial⟩, hOptBV k r⟩
    · exact ⟨trivial, ⟨hLpub k pub0, trivial⟩, ⟨hLpub k pub1, trivial⟩, hOptBV k r⟩
    · exact ⟨trivial, hCt k c (lt_of_lt_of_le hNat60.1 hk) (lt_of_lt_of_le hNat60.2 hk)⟩
    · exact ⟨trivial, hCt k c (lt_of_lt_of_le hNat60.1 hk) (lt_of_lt_of_le hNat60.2 hk)⟩
    · exact trivial
    · exact ⟨trivial, hCt k c1 (lt_of_lt_of_le hNat60.1.1 hk) (lt_of_lt_of_le hNat60.1.2 hk),
        hCt k c2 (lt_of_lt_of_le hNat60.2.1 hk) (lt_of_lt_of_le hNat60.2.2 hk)⟩
  exact ⟨hFitK w hpow, hFit, hFitK 60 le_rfl⟩

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore
