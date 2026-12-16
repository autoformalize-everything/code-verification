/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import re-exported transitively via DynSessionSlices for BankedSessionChain and AutoSessBankedChain (SessMixMapsPurePreds)
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessionRAMReds and dynSessionRAMFamily appear in public signatures
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.ToMapsCongr

/-!
# Dynamic Session Map Records & `Spk` / `OuterCoin` Query/Agreement Bounds (`DynSessionBounded`)

**Not trusted.** Bridges the `(idA, idB)`-independent dynamic transducer bundle
`dynSessionRAMReds` (`DynIdsTransducers`) to `dynSessionMapsAt`:

1. **Exact `SessionMaps` / `SpkMaps` / `FsMaps` / `Fig8Maps` record equalities (`§1`)**:
   `dynSpkMapsAt`, `dynFsMapsAt`, `dynFig8MapsAt`, `dynSessionMapsAt`, and
   `wrap*RAMReds_toMaps_eq_record`.
2. **Closed `spkLeakRedU` (`AdvEq` + `Congr`) & `dynSpkLeakRedTier1` (`wOpSamp` + `gameQueries`) (`§2`)**:
   `dynPatchInitOnlyRed_totalQueries_eq`, `dynSpkLeakRedTier1_wOpSamp_le`,
   `dynSpkLeakRedTier1_gameQueries_le`, `dynSessionMapsAt_spkLeakRedU_congr`, and
   `dynSessionMapsAt_spkLeakRedU_agree`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes Fig8Maps FsMaps SessionMaps SpkMaps evalSpkLeakRedU
  fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN
  spkLeakRedUBudgetN v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG FsPubG FsRAMReds PrngG PtPrfG
  SaltPrfG SessG SessPrimArgs SessionRAMReds SlotG SpkRAMReds WireG fsQ gameOf runAdv runAdv2
  runCoin runCoin2 sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp CostedReduction GameCodec Iface Ops Sig Ty atomicPureOps atomicSig
  extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_spkLeakRed)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps spkDslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey elimDynComp
  elimDynComp_queries liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  dynPatchInitOnlyRed dynSpkLeakRedTier1 liftRed_dynSpkLeakRedTier1_totalQueries_eq
  patchIdsInComp)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessionRAMReds
  wrapFig8RAMReds wrapFig8RAMReds_toMaps_eq wrapFsRAMReds wrapFsRAMReds_toMaps_eq wrapSpkRAMReds
  wrapSpkRAMReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftSessBaseRed
  liftSessBaseRed_totalQueries ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  compilePureRestAdv_runAdv extractPtPrfBaseWireBij extractPtPrfBase_fwdU)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_spkLeakRedU)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakRedUAtomic_simHoles spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (v1SpkHaltedTier1_spkLeakRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr v1SpkHaltedTier1_spkLeakRed_gameQueries_le)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (runAdv_advEq)

namespace Computational.Proofs.WordRAM.Session.DynSessionBounded

/-! ## §1. Direct Dynamic Map Records (`dyn*MapsAt`) & Exact Record Equalities -/

section DynMapsRecords

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (P : SessPrimArgs ℓ Pt)

/-- Direct evaluation of an `(idA, idB)`-independent `D : SpkRAMReds` on `((idA, idB), x)`. -/
@[expose] def dynSpkMapsAt (w q qep : ℕ) (idA idB : IdentityKey) (D : SpkRAMReds) :
    SpkMaps Pt ℓ where
  spkLeakRed s A :=
    runAdv P (PtPrfG Pt) (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) ()
      w q (q + 1) (spkHopBudgetN q qep ℓ) D.spkLeakRed (fun _ => A) ((idA, idB), s)
  spkLeakRedU F :=
    runAdv P (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w (q + 1) (q + 1)
      (spkLeakRedUBudgetN q) D.spkLeakRedU F ()
  hop2PrgRedK j s A rc :=
    runCoin P (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)) () w q
      (spkHopBudgetN q qep ℓ) (D.hop2PrgRedK j) (fun _ => A) ((idA, idB), (s, rc))
  hop2PrfRedK j s A :=
    runAdv P (PtPrfG Pt) (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) ()
      w q q (spkHopBudgetN q qep ℓ) (D.hop2PrfRedK j) (fun _ => A) ((idA, idB), s)

/-- Direct evaluation of an `(idA, idB)`-independent `F : FsRAMReds` on `((idA, idB), x)`. -/
@[expose] def dynFsMapsAt (w qR qep : ℕ) (idA idB : IdentityKey) (F : FsRAMReds) :
    FsMaps Pt ℓ :=
  let cA := ratchetFsAdapterBudgetN qR qep
  let cH := fsRatchetCostBudgetN qR qep
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  { pubRed A := runAdv P (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) dU () w qR qR cA F.pubRed
      (fun _ => A) ((idA, idB), ())
    prgRedZero m A rc := runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) ()
      w qR cH (F.prgRedZero m) (fun _ => A) ((idA, idB), rc)
    multiRed la A := runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRed la)
      (fun _ => A) ((idA, idB), ())
    slotSaltRed m A := runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA
      (F.slotSaltRed m) (fun _ => A) ((idA, idB), ())
    lSaltRed A := runAdv P SaltPrfG (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lSaltRed
      (fun _ => A) ((idA, idB), ())
    slotWireRed m A := runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA
      (F.slotWireRed m) (fun _ => A) ((idA, idB), ())
    lWireRed A := runAdv P (WireG ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lWireRed
      (fun _ => A) ((idA, idB), ())
    prgRedAuth m A rc := runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) ()
      w qR cH (F.prgRedAuth m) (fun _ => A) ((idA, idB), rc)
    multiRedAuth la A := runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH
      (F.multiRedAuth la) (fun _ => A) ((idA, idB), ()) }

/-- Direct evaluation of an `(idA, idB)`-independent `D : Fig8RAMReds` on `((idA, idB), ())`. -/
@[expose] def dynFig8MapsAt (w q qep : ℕ) (idA idB : IdentityKey) (D : Fig8RAMReds) :
    Fig8Maps Pt ℓ :=
  let c := ratchetCostBudgetN q qep
  let g := gameOf (Fig8G Pt ℓ)
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  { challSim A := runAdv P (Fig8G Pt ℓ) g dU () w q q c D.challSim (fun _ => A) ((idA, idB), ())
    privRedB i A := runAdv P (Fig8G Pt ℓ) g dU () w q q c (D.privRedB i) (fun _ => A) ((idA, idB), ())
    redCKAAuth tL A := runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAAuth tL)
      (fun _ => A) ((idA, idB), ())
    redPRNGAuth tL t A := runAdv P (PrngG Pt) g dU () w q (min (2 + 2 * q) (q + 3)) c
      (D.redPRNGAuth tL t) (fun _ => A) ((idA, idB), ())
    redFSAuth stage la j tL t A := runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c
      (D.redFSAuth stage la j tL t) (fun _ => A) ((idA, idB), ())
    redCKAPriv tL i A := runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAPriv tL i)
      (fun _ => A) ((idA, idB), ())
    redCKAPrivU tL i A := runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAPrivU tL i)
      (fun _ => A) ((idA, idB), ())
    redPRNGPriv tL i A := runAdv P (PrngG Pt) g dU () w q
      (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) c (D.redPRNGPriv tL i) (fun _ => A) ((idA, idB), ())
    redFSPriv i A := runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c (D.redFSPriv i)
      (fun _ => A) ((idA, idB), ())
    redFSPrivCoin i A := runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c
      (D.redFSPrivCoin i) (fun _ => A) ((idA, idB), ()) }

/-- Direct evaluation of an `(idA, idB)`-independent `R : SessionRAMReds` across all 34 fields on
runtime inputs `((idA, idB), x)`. -/
@[expose] def dynSessionMapsAt (w q qep : ℕ) (idA idB : IdentityKey) (R : SessionRAMReds) :
    SessionMaps Pt ℓ :=
  let c := ratchetCostBudgetN q (qep + 1)
  let gS := gameOf (SessG ℓ)
  let gDF := gameOf (Fig8DFG Pt ℓ)
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  { spk := dynSpkMapsAt P w q qep idA idB R.spk
    fig8 := dynFig8MapsAt P w q (qep + 1) idA idB R.fig8
    fs := dynFsMapsAt P w (fsQ q) (qep + 1) idA idB R.fs
    simFig8 A := runAdv P (Fig8G Pt ℓ) gS dU () w q q c R.simFig8 (fun _ => A) ((idA, idB), ())
    simDeliverForge A := runAdv P (Fig8DFG Pt ℓ) gS dU () w q q c R.simDeliverForge
      (fun _ => A) ((idA, idB), ())
    epoch0Red A rc := runCoin P gS ((defaultIdKey, defaultIdKey), rc) () w q c R.epoch0Red
      (fun _ => A) ((idA, idB), rc)
    uniformStartRed A rc := runCoin P gS ((defaultIdKey, defaultIdKey), rc) () w q c
      R.uniformStartRed (fun _ => A) ((idA, idB), rc)
    challSimDF A := runAdv P (Fig8DFG Pt ℓ) gDF dU () w q q c R.challSimDF
      (fun _ => A) ((idA, idB), ())
    B_cka tL t A := runAdv P (CkaG Pt) gDF dU () w q (2 + 2 * q) c (R.B_cka tL t)
      (fun _ => A) ((idA, idB), ())
    B_prng tL t A := runAdv P (PrngG Pt) gDF dU () w q (min (2 + 2 * q) (q + 3)) c (R.B_prng tL t)
      (fun _ => A) ((idA, idB), ())
    B_fs stage la j tL t A := runAdv P (FsG Pt ℓ) gDF dU () w q (min (2 * q) (q + 2)) c
      (R.B_fs stage la j tL t) (fun _ => A) ((idA, idB), ())
    B_cka_u tL par A := runAdv P (CkaG Pt) gDF dU () w q (2 + 2 * q) c (R.B_cka_u tL par)
      (fun _ => A) ((idA, idB), ())
    B_prng_u tL par t A := runAdv P (PrngG Pt) gDF dU () w q (min (2 + 2 * q) (q + 3)) c
      (R.B_prng_u tL par t) (fun _ => A) ((idA, idB), ())
    B_fs_u stage la j tL par t A := runAdv P (FsG Pt ℓ) gDF dU () w q (min (2 * q) (q + 2)) c
      (R.B_fs_u stage la j tL par t) (fun _ => A) ((idA, idB), ()) }

theorem wrapSpkRAMReds_toMaps_eq_record {w : ℕ} (hw : 64 ≤ w) (q qep : ℕ)
    (idA idB : IdentityKey) (D : SpkRAMReds)
    (hr1 : 6 ≤ D.spkLeakRed.r) (hr2 : ∀ j, 6 ≤ (D.hop2PrgRedK j).r)
    (hr3 : ∀ j, 6 ≤ (D.hop2PrfRedK j).r) :
    (wrapSpkRAMReds w idA idB D).toMaps P w q qep = dynSpkMapsAt P w q qep idA idB D := by
  obtain ⟨e1, e2, e3, e4⟩ := wrapSpkRAMReds_toMaps_eq P hw q qep idA idB D hr1 hr2 hr3
  cases hM : (wrapSpkRAMReds w idA idB D).toMaps P w q qep
  dsimp only [dynSpkMapsAt]; rw [hM] at e1 e2 e3 e4
  congr 1
  · funext s A; exact e1 s A
  · funext F; exact e2 F
  · funext j s A rc; exact e3 j s A rc
  · funext j s A; exact e4 j s A

theorem wrapFsRAMReds_toMaps_eq_record {w : ℕ} (hw : 64 ≤ w) (qR qep : ℕ)
    (idA idB : IdentityKey) (F : FsRAMReds)
    (h1 : 6 ≤ F.pubRed.r) (h2 : ∀ m, 6 ≤ (F.prgRedZero m).r)
    (h3 : ∀ la, 6 ≤ (F.multiRed la).r) (h4 : ∀ m, 6 ≤ (F.slotSaltRed m).r)
    (h5 : 6 ≤ F.lSaltRed.r) (h6 : ∀ m, 6 ≤ (F.slotWireRed m).r)
    (h7 : 6 ≤ F.lWireRed.r) (h8 : ∀ m, 6 ≤ (F.prgRedAuth m).r)
    (h9 : ∀ la, 6 ≤ (F.multiRedAuth la).r) :
    (wrapFsRAMReds w idA idB F).toMaps P w qR qep = dynFsMapsAt P w qR qep idA idB F := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
    wrapFsRAMReds_toMaps_eq P hw qR qep idA idB F h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases hM : (wrapFsRAMReds w idA idB F).toMaps P w qR qep
  dsimp only [dynFsMapsAt]; rw [hM] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  congr 1
  · funext A; exact e1 A
  · funext m A rc; exact e2 m A rc
  · funext la A; exact e3 la A
  · funext m A; exact e4 m A
  · funext A; exact e5 A
  · funext m A; exact e6 m A
  · funext A; exact e7 A
  · funext m A rc; exact e8 m A rc
  · funext la A; exact e9 la A

theorem wrapFig8RAMReds_toMaps_eq_record {w : ℕ} (hw : 64 ≤ w) (q qep : ℕ)
    (idA idB : IdentityKey) (D : Fig8RAMReds)
    (h1 : 6 ≤ D.challSim.r) (h2 : ∀ i, 6 ≤ (D.privRedB i).r)
    (h3 : ∀ tL, 6 ≤ (D.redCKAAuth tL).r) (h4 : ∀ tL t, 6 ≤ (D.redPRNGAuth tL t).r)
    (h5 : ∀ stage la j tL t, 6 ≤ (D.redFSAuth stage la j tL t).r)
    (h6 : ∀ tL i, 6 ≤ (D.redCKAPriv tL i).r) (h7 : ∀ tL i, 6 ≤ (D.redCKAPrivU tL i).r)
    (h8 : ∀ tL i, 6 ≤ (D.redPRNGPriv tL i).r) (h9 : ∀ i, 6 ≤ (D.redFSPriv i).r)
    (h10 : ∀ i, 6 ≤ (D.redFSPrivCoin i).r) :
    (wrapFig8RAMReds w idA idB D).toMaps P w q qep = dynFig8MapsAt P w q qep idA idB D := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    wrapFig8RAMReds_toMaps_eq P hw q qep idA idB D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  cases hM : (wrapFig8RAMReds w idA idB D).toMaps P w q qep
  dsimp only [dynFig8MapsAt]; rw [hM] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  congr 1
  · funext A; exact e1 A
  · funext i A; exact e2 i A
  · funext tL A; exact e3 tL A
  · funext tL t A; exact e4 tL t A
  · funext stage la j tL t A; exact e5 stage la j tL t A
  · funext tL i A; exact e6 tL i A
  · funext tL i A; exact e7 tL i A
  · funext tL i A; exact e8 tL i A
  · funext i A; exact e9 i A
  · funext i A; exact e10 i A

end DynMapsRecords

/-! ## §2. Closed `spkLeakRedU` & `dynSpkLeakRedTier1` Query Bounds and Agreements -/

section SpkAndOuterCoinDynamic

private theorem liftStaticC_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    (liftStaticC c).queries w ws = c.queries w ws := by
  induction c <;> simp only [liftStaticC, Comp.queries, *]

private theorem patchIdsInComp_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    (patchIdsInComp c).queries w ws = c.queries w ws := by
  induction c with
  | ret _ => rfl
  | bind _ _ ihc ihk => simp only [patchIdsInComp, Comp.queries, ihc, ihk]
  | _ => exact liftStaticC_queries_eq w ws _

private theorem comp_renameM_queries_local {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
    {t : Ty S} (c : Comp O' I Γ t) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (Comp.renameM ξ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

/-- `dynPatchInitOnlyRed` preserves `totalQueries` identically (`=`) for arbitrary tag/sample
weights `(w, ws)`. -/
theorem dynPatchInitOnlyRed_totalQueries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (dynPatchInitOnlyRed L R₀).totalQueries w ws q = R₀.totalQueries w ws q := by
  dsimp only [dynPatchInitOnlyRed, Computational.Proofs.WordRAM.Session.DynIdsCompile.elimDynInitOnlyRed,
    Computational.Proofs.WordRAM.Session.DynIdsCompile.mkInitOnlyDynRed,
    Computational.Proofs.WordRAM.Session.DynIdBase.elimDynRed, CostedReduction.totalQueries]
  simp only [Comp.queries, comp_renameM_queries_local, elimDynComp_queries, patchIdsInComp_queries_eq,
    Nat.zero_add]

section SpkLeakQueries

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted `wOpSamp` primitive queries of
`dynSpkLeakRedTier1`** across all `ℓ, qep, q : ℕ`. -/
theorem dynSpkLeakRedTier1_wOpSamp_le :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries
      (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  rw [liftSessBaseRed_totalQueries]
  have heq := liftRed_dynSpkLeakRedTier1_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
    (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) q
  have hstat := v1SpkHaltedTier1_spkLeakRed_wOpSamp_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  rw [liftSessBaseRed_totalQueries] at hstat
  dsimp only [v1SpkHaltedTier1] at hstat; rw [mkSpkCostedRedsHalted_spkLeakRed] at hstat
  exact (le_of_eq heq).trans hstat

/-- **Unconditional `q + 1` bound on game-side `extractPtPrfBaseIface` queries of
`dynSpkLeakRedTier1`** across all `ℓ, qep, q : ℕ`. -/
theorem dynSpkLeakRedTier1_gameQueries_le :
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  dsimp only [dynSpkLeakRedTier1]; rw [dynPatchInitOnlyRed_totalQueries_eq]
  have h := v1SpkHaltedTier1_spkLeakRed_gameQueries_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  dsimp only [v1SpkHaltedTier1] at h; rwa [mkSpkCostedRedsHalted_spkLeakRed] at h

end SpkLeakQueries

/-- **Unconditional `AdvEq` congruence of `spkLeakRedU` on `dynSessionMapsAt`**. -/
theorem dynSessionMapsAt_spkLeakRedU_congr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) (idA idB : IdentityKey) (R : SessionRAMReds)
    {F F' : BitVec 256 → OracleComp (unifSpec + PtPrfG Pt) Bool}
    (hFF' : ∀ x, AdvEq (F x) (F' x)) :
    AdvEq ((dynSessionMapsAt P w q qep idA idB R).spk.spkLeakRedU F)
      ((dynSessionMapsAt P w q qep idA idB R).spk.spkLeakRedU F') :=
  runAdv_advEq P (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w (q + 1) (q + 1)
    (spkLeakRedUBudgetN q) R.spk.spkLeakRedU hFF' ()

/-- **Unconditional `AdvEq` agreement of `spkLeakRedU` on `dynSessionMapsAt (dynSessionRAMReds …)`**
against `dslMaps q (v1SessionRedsHaltedClamped …)`. -/
theorem dynSessionMapsAt_spkLeakRedU_agree {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams xSFig8
    let R_cl := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ F, (sessionClassesAbs Pt ℓ w n q).prfFam F →
      AdvEq ((dynSessionMapsAt P_args w q qep idA idB R_dyn).spk.spkLeakRedU F)
        ((dslMaps q R_cl).spk.spkLeakRedU F) := by
  intro hw0 P_args R_dyn R_cl F hF
  have hSpkB := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
    qep q).1.2.1
  have hClampedEq := v1SessionRedsHaltedClamped_spkLeakRedU ℓ C K idA idB Dh encPt encT decT 0 qep q
  dsimp only [dynSessionMapsAt, dynSpkMapsAt, R_dyn, dynSessionRAMReds,
    Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynSpkCompiledReds,
    dslMaps, spkDslMaps, evalSpkLeakRedU]
  rw [hClampedEq]
  exact compilePureRestAdv_runAdv (I := extractPtPrfBaseIface ℓ Pt) (aIn := BV256)
    (extractPtPrfBaseWireBij ℓ Pt) (extractPtPrfBase_fwdU ℓ Pt) (gameOf (PtPrfG Pt))
    (0 : BitVec 256) hw0 (q + 1) (q + 1) (spkLeakRedUBudgetN q) (sessionClassesAbs Pt ℓ w n q).prfFam
    (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT 0 w hw0) (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    (by have h0 := hSpkB.1; rwa [hClampedEq] at h0)
    (by have h0 := hSpkB.2.2.1; rwa [hClampedEq] at h0)
    (spkLeakRedUAtomic_simHoles hLaw hPtFixed C K Dh encPt encT decT hWin hℓ hW) F hF

end SpkAndOuterCoinDynamic

end Computational.Proofs.WordRAM.Session.DynSessionBounded
