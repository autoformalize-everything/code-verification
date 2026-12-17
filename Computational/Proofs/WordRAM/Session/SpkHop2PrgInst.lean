/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 appears in hop2PrgRedK and hop2PrgRedK_runtimeBounds
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessCoinBaseRedParams appears in hop2PrgRedK
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2LiftCtx and Hop2CoinRuntimeBounds appear in exported Hop-2 instances and runtime-bound theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK  -- proof-setup: allow-public-import Hop2RecvExprCerts and DrSimFullCerts appear in exported mode-generic certificate instances
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
import Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.Linarith

/-!
# Tier-1 `hop2PrgRedK` Word-RAM Parameter & Runtime-Bound Instantiation (`#28`)

**Not trusted.** Instantiates the mode-generic Hop-2 `SessOK` certificates (`DrSimFullCerts`,
`Hop2RecvExprCerts`, `Hop2CoinRuntimeBounds`) for `(v1SpkHaltedTier1 …).hop2PrgRedK j`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp atomicSessionOps coinOnlyIface e2eSessionCodec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface liftCompCoins)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrgRedK_of_lt qepClamp)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_drReceiveAtomicC)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_drSendC)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (E2ECompLift)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2Reach embedAtomicSmp
  embedAtomicSmp_empty_eq fits_of_lt64 hop2PrgModeCerts hop2_fits_bundle ok_hop2Finish
  ok_hop2InitBodyTrackC valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2CoinRuntimeBounds Hop2LiftCtx
  hop2CoinLiftCtx hop2CoinRuntimeBounds_of_sessOK mkHop2CoinParamsTight ptEqTagCoin?)
open Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK (ok_dhTargetPtAtomicE
  ok_hasSenderChainE2EE ok_hop2BadAtE2EE ok_hop2LookupE ok_needsDHE2EE
  ok_prepHop2DHStateE2EE_tight ok_sendHalfRealE2EE)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK (Hop2RecvExprCerts)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (DrSimFullCerts)
open Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK (ok_hop2StepTrackC)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (
  v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PrgInst

section SharedCertInstances

private def embedCoinE2ECompLift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) :
    E2ECompLift ℓ Pt C K Dh encPt encT decT lam
      (coinE2EIface (coinOnlyIface ℓ Pt)) (withAtomicSmp ctx.I₀) where
  lift c := embedAtomicSmp ctx.I₀
    (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c)
  ret_eq _ := rfl
  bind_eq _ _ := rfl
  ite_eq _ _ _ := rfl
  caseOpt_eq _ _ _ := rfl
  caseSum_eq _ _ _ := rfl
  iter_eq _ _ _ := rfl

theorem drSimFullCerts_inst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) :
    DrSimFullCerts ctx where
  ok_drSend_coin {epMax} hepFit1 hep144 {Γ} {P} inpE {Ba} hinp :=
    (ok_drSendC ctx hepFit1 hep144 (embedCoinE2ECompLift ctx) inpE hinp).conseq
      (fun _ h => h)
      (fun _ out _ ⟨hg, hlen⟩ => by
        have ha := aEnc_bytes_length ℓ Pt 32 out.2
        exact ⟨hg, hlen, by omega⟩)
      (by omega)
  ok_drReceive {epMax} B_wire hepFit1 hep144 hWireFit {Γ} {P} inpE {Ba} hinp := by
    have hWFit : Fits w (16 * w * (B_wire + 64)) := by
      have hw16 : 16 * w ≤ 3072 := Nat.mul_le_mul_left 16 ctx.hw192
      have hm : 16 * w * (B_wire + 64) ≤ 3072 * (B_wire + 64) :=
        Nat.mul_le_mul_right (B_wire + 64) hw16
      exact lt_of_le_of_lt (hm.trans (by omega)) hWireFit
    exact (ok_drReceiveAtomicC ctx hepFit1 hep144 hWFit inpE hinp).conseq
      (fun _ h => h)
      (fun _ out _ h g' tOut idxOut pt hs => h (g', (tOut, (idxOut, pt))) hs)
      (by omega)

theorem hop2RecvExprCerts_inst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam) :
    Hop2RecvExprCerts hctx where
  ok_hop2LookupE L hLFit {_} {_} lE tE qE hnoL hnoT hnoQ {_} {_} {_} hl ht hq :=
    ok_hop2LookupE hctx L hLFit lE tE qE hnoL hnoT hnoQ hl ht hq
  ok_hasSenderChainE2EE {_} hepFit hep144 {_} hP := ok_hasSenderChainE2EE hctx.base hepFit hep144 hP
  ok_needsDHE2EE {_} hepFit hep144 {_} hP := ok_needsDHE2EE hctx.base hepFit hep144 hP
  ok_sendHalfRealE2EE {_} := ok_sendHalfRealE2EE hctx.base
  ok_dhTargetPtAtomicE {_} {_} srkE hno {_} hsrk := ok_dhTargetPtAtomicE hctx.base srkE hno hsrk
  ok_prepHop2DHStateE2EE_tight {_} hepFit hep144 {_} hP :=
    ok_prepHop2DHStateE2EE_tight hctx.base hepFit hep144 hP
  ok_hop2BadAtE2EE {_} hepFit hep144 B_wire hWireFit {_} hP :=
    ok_hop2BadAtE2EE hctx.base hepFit hep144 B_wire hWireFit hP

theorem hop2_wire4096_fit {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (4096 * n + 512 * ℓ + 2 ^ 24) := by
  have h64 := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have h1 : 512 * ℓ + 2 ^ 24 ≤ 2 ^ 50 * (q + 2) := by
    have : 512 * 10 ^ 6 + 2 ^ 24 ≤ 2 ^ 50 := by decide
    nlinarith
  have h2 : 4096 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have hw65 : 65 ≤ w + 1 := Nat.succ_le_succ hWin.1
    have hq3 : 3 ≤ q + 3 := Nat.le_add_left 3 q
    have hm1 : 2048 * 65 ≤ 2048 * (w + 1) := Nat.mul_le_mul_left 2048 hw65
    have hm2 : 2048 * 65 * 3 ≤ 2048 * (w + 1) * (q + 3) := Nat.mul_le_mul hm1 hq3
    nlinarith
  exact lt_of_le_of_lt (by omega) h64

end SharedCertInstances

section PrgInst

@[expose] noncomputable def hop2PrgRedK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q j : ℕ) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q
    ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK j)

noncomputable def hop2PrgRedK_runtimeBounds {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
  have hWire4096 := hop2_wire4096_fit hWin hℓ hW
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hTag : hctx.ptEqTag? =
      ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) := by
    funext g; rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have hM := hop2PrgModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hdr := drSimFullCerts_inst hctx.base
  have hrecv := hop2RecvExprCerts_inst hctx
  have hOps0 := v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q hj
  have hR : (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK j =
      spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) j := by
    dsimp only [v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj]
    unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  rw [hR] at hOps0 ⊢
  have hbvFit : ∀ v : BitVec 256, ValFitsW w (aEnc ℓ Pt) BV256 v := fun v => by
    change Fits w (BitCodec.encode v).length
    rw [encode_bv_length]; exact fits_of_lt64 hWin.1 256 (by decide)
  exact hop2CoinRuntimeBounds_of_sessOK (ℓ := ℓ) (rIn := .prod BV256 (.prod BV256 BV256))
    hLaw hPt768 hWin (fun x => ⟨hbvFit x.1, hbvFit x.2.1, hbvFit x.2.2⟩)
    (fun t ht => (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1) _ hOps0
    (fun _ rem st => Hop2Reach ℓ w Pt q rem st) (fun _ _ _ _ h => h.1)
    (fun x => by
      have hi := ok_hop2InitBodyTrackC hctx idA idB q n j (P := fun ρ => ρ.get .zero = x)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hi
      have hEmb : ∀ {Γ t}
          (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t),
          embedAtomicSmp hctx.base.I₀ c = c := embedAtomicSmp_empty_eq
      rw [hEmb, hTag] at hi; exact hi)
    (fun x rem t hrem ht => by
      have hs := ok_hop2StepTrackC hctx hM hdr hrecv hℓ hj16 hrem h2qFit h2q144 hWire4096
        hqepFit hnFit t ht
        (P := fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t) (fun _ h => h)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hs; rw [hTag] at hs; exact hs)
    (fun x rem b _ => by
      have hf := ok_hop2Finish hctx q n
        (P := fun ρ => Hop2Reach ℓ w Pt q rem (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hf; rw [hTag] at hf; exact hf)

end PrgInst

end Computational.Proofs.WordRAM.Session.SpkHop2PrgInst
