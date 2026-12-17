/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import transitive re-export for Session callers
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import Classes/qbClasses appear in public definitions
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import Fig8RedParams/OuterDFRedParams appear in SessionCompileParams
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import Fig8UnliftSimHoles/OuterDFUnliftSimHoles appear in SessionSimHoles
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import FsCompileCodeR/compileFsRAMRedsR appear in SessionCompileParams/compileSessionReds
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstSimRW appears in SessionSimHoles
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SpkRedParams/OuterCoinRedParams/SimHoles appear in SessionCompileParams/SessionSimHoles

/-!
# Full `SessionRAMLink` compiler parameter bundles & `.nat`-fit classes (`LinkInst`)

**Not trusted.** Defines `SessionCompileParams`, `compileSessionReds`, `SessionFamilyParams`,
`compileSessionFamily`, `SessionSimHoles`, `natFitClasses`, `sessionClasses`, `natFitClassesAt`,
`SessPresNatFitRest`, and `pos_of_ramWordWindow`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.LinkInst

open OracleComp OracleSpec
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open _root_.CryptoVerification.E2E (SessAdv SessionMaps idsOf v1SessionRedsHaltedClamped)
open _root_.CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SessPrimArgs SessionRAMFamily
  SessionRAMReds SlotG fsQ sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (fig8SmCodec fig8SmCodecDF fsaeadPubCodec fsaeadRatchetCodec slotOtccaCodec)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.ClassesInst (Classes.inter qbClasses qbClasses_adv
  qbClasses_refuse)
open Computational.Proofs.WordRAM.Session.Fig8Compile (Fig8RedParams OuterDFRedParams
  compileFig8Reds compileOuterDF)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftSimHoles
  OuterDFUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCompileCodeR compileFsRAMRedsR)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstSimRW)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinRedParams OuterCoinSimHoles
  SpkRedParams SpkSimHoles compileOuterCoin compileSpkReds)

/-- Compiler code parameters across all 5 slices (`spk`, `fig8`, `fs`, `outerDF`, `outerCoin`) of a
single `SessionRAMReds` member at word width `w` (`0 < w`). -/
structure SessionCompileParams (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (w : ℕ) (hw : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  spk : SpkRedParams ℓ Pt C K Dh encPt encT decT lam
  fig8 : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam
  fs : FsCompileCodeR ℓ Pt C encT w hw
  outerDF : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam
  outerCoin : OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam

/-- **Compile `v1SessionRedsHaltedClamped` into a complete `SessionRAMReds` bundle** at word width
`w` (`0 < w`). -/
@[expose] def compileSessionReds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (P : SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT lam) :
    SessionRAMReds :=
  let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let dDF := compileOuterDF w R P.outerDF
  let dCoin := compileOuterCoin w R P.outerCoin
  { spk := compileSpkReds w R.spk P.spk
    fig8 := compileFig8Reds w R.fig8 P.fig8
    fs := compileFsRAMRedsR ℓ Pt C encT w hw P.fs R.fs
    simFig8 := dDF.simFig8
    simDeliverForge := dDF.simDeliverForge
    epoch0Red := dCoin.epoch0Red
    uniformStartRed := dCoin.uniformStartRed
    challSimDF := dDF.challSimDF
    B_cka := dDF.B_cka
    B_prng := dDF.B_prng
    B_fs := dDF.B_fs
    B_cka_u := dDF.B_cka_u
    B_prng_u := dDF.B_prng_u
    B_fs_u := dDF.B_fs_u }

/-- Family-indexed `SessionCompileParams` across all arguments of `SessionRAMFamily Pt`. -/
abbrev SessionFamilyParams (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (w : ℕ) (hw : 0 < w) : Type :=
  (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT lam

/-- **Compiled `SessionRAMFamily Pt`** built from `SessionFamilyParams`. -/
@[expose] def compileSessionFamily {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (PF : SessionFamilyParams ℓ Pt w hw) : SessionRAMFamily Pt :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    compileSessionReds hw C K idA idB Dh encPt encT decT lam qep q
      (PF C K idA idB Dh encPt encT decT lam qep q)

/-- Per-member simulation holes for `compileSessionReds` at `lam = 0` on class `Kc` and answer-fit
bundle `WF : WFits Pt ℓ`. -/
structure SessionSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (WF : WFits Pt ℓ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (Kc : Classes Pt ℓ)
    (P : SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT 0) : Prop where
  spk : SpkSimHoles hw q Kc.sess Kc.prfFam
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spk P.spk
  fig8 : Fig8UnliftSimHoles WF w q (qep + 1) Kc.f8
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8 P.fig8
  fs : FsInstSimRW (idOf := idsOf idA idB)
    (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) WF w hw (fsQ q) P.fs Kc.fs Kc.pub Kc.slot
  outerDF : OuterDFUnliftSimHoles WF w qep q Kc.sess Kc.df
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q) P.outerDF
  outerCoin : OuterCoinSimHoles hw q Kc.sess
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q) P.outerCoin

/-- Intermediate game-query `.nat`-leaf width predicate bundle. -/
@[expose] def natFitClasses (Pt : Type) [Zero Pt] (ℓ w : ℕ) : Classes Pt ℓ where
  sess _ := True
  f8 X := AllGameQueries (G := Fig8G Pt ℓ) (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X
  df X := AllGameQueries (G := Fig8DFG Pt ℓ) (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) X
  fs X := AllGameQueries (G := FsG Pt ℓ) (natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc) X
  pub X := AllGameQueries (G := FsPubG Pt ℓ) (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X
  slot X := AllGameQueries (G := SlotG Pt ℓ) (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc) X
  prfFam _ := True

/-- Full adversary classes for `SessionRAMLink` inside `RAMWidthOK`. -/
@[expose] def sessionClasses (Pt : Type) [Zero Pt] (ℓ w n q : ℕ) : Classes Pt ℓ :=
  Classes.inter (qbClasses Pt ℓ n q) (natFitClasses Pt ℓ w)

/-- `natFitClasses` guarded by `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`. -/
@[expose] def natFitClassesAt (Pt : Type) [Zero Pt] (ℓ w n qep q : ℕ) : Classes Pt ℓ where
  sess _ := True
  f8 X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).f8 X
  df X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).df X
  fs X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).fs X
  pub X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).pub X
  slot X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).slot X
  prfFam _ := True

/-- Unconditional `SessionRAMLink.adv` for `sessionClasses`. -/
theorem sessionClasses_adv {Pt : Type} [Zero Pt] (ℓ w n q : ℕ) (X : SessAdv ℓ)
    (hq : MakesAtMostQueries X q) (hfit : AllGameQueriesFit n X) :
    (sessionClasses Pt ℓ w n q).sess X :=
  ⟨qbClasses_adv Pt ℓ n q X hq hfit, trivial⟩

/-- Unconditional `SessionRAMLink.refuse` for `sessionClasses`. -/
theorem sessionClasses_refuse {Pt : Type} [Zero Pt] (ℓ w n q : ℕ) (X : SessAdv ℓ)
    (h : (sessionClasses Pt ℓ w n q).sess X) :
    (sessionClasses Pt ℓ w n q).sess (refuseCorrB0 X) :=
  ⟨qbClasses_refuse Pt ℓ n q X h.1, trivial⟩

/-- Remaining 10 `.nat`-leaf preservation obligations for `v1SessionRedsHaltedClamped`. -/
structure SessPresNatFitRest {Pt : Type} [Zero Pt] (ℓ w n qep q : ℕ)
    (M' : SessionMaps Pt ℓ) : Prop where
  multiRed : ∀ la X, (sessionClasses Pt ℓ w n q).pub X → (natFitClasses Pt ℓ w).slot (M'.fs.multiRed la X)
  multiRedAuth : ∀ la X, (sessionClasses Pt ℓ w n q).pub X → (natFitClasses Pt ℓ w).slot (M'.fs.multiRedAuth la X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q + 1, ∀ stage la X, (sessionClasses Pt ℓ w n q).f8 X →
        (natFitClasses Pt ℓ w).fs (M'.fig8.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPriv i X)
  redFSPrivCoin : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPrivCoin i X)
  simFig8 : ∀ X, (sessionClasses Pt ℓ w n q).sess X → (natFitClasses Pt ℓ w).f8 (M'.simFig8 X)
  simDeliverForge : ∀ X, (sessionClasses Pt ℓ w n q).sess X → (natFitClasses Pt ℓ w).df (M'.simDeliverForge X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X → (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 2)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X → (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 3)) t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q, ∀ stage la X, (sessionClasses Pt ℓ w n q).df X →
        (natFitClasses Pt ℓ w).fs (M'.B_fs_u stage la j tL par t X)

/-- Positive word width from `RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
theorem pos_of_ramWordWindow {w : ℕ} (hWin : RAMWordWindow w) : 0 < w := by
  have := hWin.1; omega

end Computational.Proofs.WordRAM.Session.LinkInst
