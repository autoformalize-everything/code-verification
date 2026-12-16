/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in outerDFParams default
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import ckaSessQueryCode_tight, prngSessQueryCode_tight, fsSessQueryCode_tight, f8ChalQC_tight, mkSessQueryCodeOfChal_cap, and mkSessQueryCodeAll_cap appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import OuterDFSlice, RAMWordWindow, sessionClassesAbs, sharedWF_df, fig8AnsCap, fig8DFAnsCap, and fsAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import OuterDFDslFitHoles and outerDF_slice_congrW_clamped appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFFs  -- proof-setup: allow-public-import OuterDFMultiFsCoreFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import sessSpqrExtCode, dfChalAnsA_at, and fig8ChalAnsA_at appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap and *_opCap QueryCodes/AnsPreds appear in outerDFParams and exported RedGenOK1 theorems
public import Computational.Specifications.Session.AbstractInSec  -- proof-setup: allow-public-import sessionStepTimeMax appears in fig8/outerDF/outerSess stepTime theorems
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps

/-!
# Concrete `OuterDFRedParams`, Tight `QueryCode`s, Session-Width `RedGenOK1 35`, & `hWidth` (`OuterDFSliceInst`)

**Not trusted.** Provides:
1. Unconditional `Fits w` answer-cap discharges (`fits_outerPrimCap`, `fits_fig8AnsCap`,
   `fits_fig8DFAnsCap`, `fits_fsAnsCap`, `fits_fig8CapNat`, `fits_fsCapNat`).
2. Tight `QueryCode` wrappers (`dfChalQC_tight`, `f8ChalQC_tight35`, `dfSessQueryCode_tight`,
   `f8SessQueryCodeAll_tight`, `dfSessQueryCodeAll_tight`), `QueryR` witnesses, and
   `challSimDF_redGenOK1_session`.
3. Parametric `outerDFParamsAt` & canonical `outerDFParams` (`OuterDFRedParams`), `hWidth`
   (`outerDF_hWidth`, `outerSess_hWidth`), and `outerDF_phaseOverhead_le_ratchetCostBudgetN`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction FSAEADTag GameCodec Iface Ops SMTag SMTagDF Sig Ty
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaTargetIface fig8SmCodecDF
  fig8SmIface fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 phaseOverhead)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (OuterDFRedParams SessRedParams
  fig8ToSessOps liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmDFCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap
  mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8 sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at_rQ_le f8ChalQC_at
  f8ChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (sessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_challSimDF_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8SessQueryCodeAll_opCap
  fig8RedGenOK1_df_opCap fits_sessOpAnsCap fsSessQueryCode_opCap
  mkSessQueryCodeAll_opCap_queryR mkSessQueryCodeOfChal_opCap_queryR prngSessQueryCode_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)

namespace Computational.Proofs.WordRAM.Session.OuterDFSliceInst

/-! ## §1. Unconditional `Fits w` Answer-Cap Discharges -/

/-- Uniform primitive-answer bit-length cap (`18 * ℓ + 2 ^ 23`, `0 * n` slope). -/
@[expose] def outerPrimCap (ℓ : ℕ) : ℕ := 18 * ℓ + 2 ^ 23

private theorem fits_of_lt_2_64 {w k : ℕ} (hWin : RAMWordWindow w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hWin.1)

theorem fits_outerPrimCap {ℓ w : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    Fits w (outerPrimCap ℓ) :=
  fits_of_lt_2_64 hWin (by dsimp only [outerPrimCap]; omega)

theorem fits_fig8CapNat {w : ℕ} (hWin : RAMWordWindow w) : Fits w fig8CapNat :=
  fits_of_lt_2_64 hWin (by dsimp only [fig8CapNat]; omega)

theorem fits_fsCapNat {w : ℕ} (hWin : RAMWordWindow w) : Fits w fsCapNat :=
  fits_of_lt_2_64 hWin (by dsimp only [fsCapNat]; omega)

private theorem two_n_ans_fits {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  have hslot : n ≤ sessQueryMaxSlot ℓ n := by dsimp only [sessQueryMaxSlot]; omega
  have hsum : 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤
      2 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by omega
  exact lt_of_le_of_lt (hsum.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 1024 * w))) h48

theorem fits_fig8AnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : SMTag) :
    Fits w (fig8AnsCap ℓ q n g₀) := by
  have h2n := two_n_ans_fits hWin hℓ hW
  cases g₀ with
  | cr => exact fits_of_lt_2_64 hWin (by dsimp only [fig8AnsCap]; omega)
  | tr | ch | dl | ij => exact fits_mono h2n (by dsimp only [fig8AnsCap]; omega)

theorem fits_fig8DFAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : SMTagDF) :
    Fits w (fig8DFAnsCap ℓ q n g₀) := by
  have h2n := two_n_ans_fits hWin hℓ hW
  cases g₀ with
  | cr => exact fits_of_lt_2_64 hWin (by dsimp only [fig8DFAnsCap]; omega)
  | tr | ch | dl | ij | df => exact fits_mono h2n (by dsimp only [fig8DFAnsCap]; omega)

theorem fits_fsAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : FSAEADTag) :
    Fits w (fsAnsCap ℓ q n g₀) := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have h2n := two_n_ans_fits hWin hℓ hW
  cases g₀ with
  | cs | cr => exact fits_of_lt_2_64 hWin (by dsimp only [fsAnsCap]; omega)
  | tr | ch | dl | ij => exact fits_mono h2n (by dsimp only [fsAnsCap]; omega)

/-! ## §2. Tight `67`-Slope `QueryCode`s, `QueryR`, & Session-Width `RedGenOK1 35` -/

/-- Tight challenger `QueryCode` for `fig8SmIfaceDF` (defeq to `OuterDFDeliverForgeLift.dfChalQC_tight`). -/
@[expose] def dfChalQC_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  OuterDFDeliverForgeLift.dfChalQC_tight w hw0 capTag capNat

/-- Tight flat-primitive `QueryCode` on `Fig8DFG Pt ℓ` (`challSimDF`). -/
@[expose] def dfSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
    (dfChalQC_tight w hw0 capTag capNat)

/-- Tight challenger `QueryCode` for `fig8SmIface` (forwards `SessOpAnsCap.f8ChalQC_tight35`). -/
abbrev f8ChalQC_tight35 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  SessOpAnsCap.f8ChalQC_tight35 w hw0 capTag capNat

/-- Tight all-tag `QueryCode` on `Fig8G Pt ℓ` (`simFig8`, including `.spqrChainAddEpoch`). -/
@[expose] def f8SessQueryCodeAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeAll_cap (fig8SmWireBij ℓ Pt) w hw0 capPrim
    (f8ChalQC_tight35 w hw0 capTag capNat)

/-- Tight all-tag `QueryCode` on `Fig8DFG Pt ℓ` (`simDeliverForge`). -/
@[expose] def dfSessQueryCodeAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
    (dfChalQC_tight w hw0 capTag capNat)

theorem f8SessQueryCodeAll_opCap_queryR {ℓ w capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hC : 32 ≤ C_R) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R (reSampQC
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
      (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_queryR hw0 (by omega) (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag g₀
    have heq : (SessOpAnsCap.f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ =
        (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ := by cases g₀ <;> rfl
    omega

theorem dfSessQueryCodeAll_opCap_queryR {ℓ w capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hC : 32 ≤ C_R) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R (reSampQC
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
      (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_queryR hw0 (by omega) (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    dsimp only [SessOpAnsCap.dfChalQC_tight]
    have := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag g₀; omega

theorem dfSessQueryCode_opCap_queryR {ℓ w capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hC : 32 ≤ C_R) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R (reSampQC
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
      (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by omega) (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    dsimp only [SessOpAnsCap.dfChalQC_tight]
    have := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag g₀; omega

/-- Session-width `RedGenOK1 35` for `challSimDF` on `v1SessionRedsHaltedClamped` at
`sessOpAnsCap ℓ`. -/
theorem challSimDF_redGenOK1_session {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt] {n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).challSimDF
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)) f)
      _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0
        (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))) :=
  fig8RedGenOK1_df_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fig8DFAnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (v1SessionRedsHaltedClamped_challSimDF_redOps C K idA idB Dh encPt encT decT lam qep q)

/-! ## §3. Concrete `outerDFParamsAt` & `outerDFParams` (`OuterDFRedParams`) -/

/-- Frame base `FB` above all packed phase inputs (`≤ sessQueryMaxF8 ℓ n`). -/
@[expose] def outerFB (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n + 64

/-- Persistent heap base `HB` (`2 ^ 36` frame slots above `outerFB`). -/
@[expose] def outerHB (ℓ n : ℕ) : ℕ := outerFB ℓ n + 2 ^ 36

/-- Shared frame destination slot (`2 < 4`). -/
@[expose] def outerDst : ℕ := 4

@[expose] def outerSessTD (n : ℕ) : ℕ := 70 * n + 2 ^ 20
@[expose] def outerSessTS (ℓ : ℕ) : ℕ := 4096 * ℓ + 2 ^ 32
@[expose] def outerSessXI (ℓ : ℕ) : ℕ := 2 ^ 20 * ℓ + 2 ^ 36
@[expose] def outerSessXS (ℓ n q : ℕ) : ℕ := 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)
@[expose] def outerSessXF : ℕ := 2 ^ 25

@[expose] def outerDFTD (ℓ n : ℕ) : ℕ := 136 * n + 4096 * ℓ + 2 ^ 32
@[expose] def outerDFTS (ℓ n q : ℕ) : ℕ :=
  if q = 0 then 2048 else 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2)
@[expose] def outerDFXI (ℓ q : ℕ) : ℕ := 2 ^ 20 * ℓ + 2 ^ 32 * (q + 2)
@[expose] def outerDFXS (ℓ n q : ℕ) : ℕ := 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)
@[expose] def outerDFXF : ℕ := 2 ^ 25

/-- Parametric `OuterDFRedParams` across all 9 `OuterDF` families at caller-supplied
`(tD, tS, xDI, xDS, xDF)` on the 7 DF/pure families. -/
@[expose] noncomputable def outerDFParamsAt {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q tD tS xDI xDS xDF : ℕ) :
    OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let FB := outerFB ℓ n
  let HB := outerHB ℓ n
  let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let E_pure := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_simF8 := sessBaseExtCodeC w hw0
    (f8SessQueryCodeAll_opCap w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
  let EC_simDF := sessBaseExtCodeC w hw0
    (dfSessQueryCodeAll_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
  let EC_df := sessBaseExtCodeC w hw0
    (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
  let EC_cka := sessBaseExtCodeC w hw0
    (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
  let EC_prng := sessBaseExtCodeC w hw0
    (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
  let EC_fs := sessBaseExtCodeC w hw0
    (fsSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
  let ccSess := sessPhaseCodecCode ℓ Pt w hw0 FB (outerSessTD n) (outerSessTS ℓ)
  let ccDF := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  let mkDF {ιW : Type} {W : OracleSpec ιW}
      {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
      (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
      (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
      SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    { B := 35, E := E_pure, EC, rc := nativeRC E_pure EC RL ccDF FB HB outerDst xDI xDS xDF }
  { simFig8 :=
      let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) R.simFig8
      { B := 35, E := E_spqr, EC := EC_simF8,
        rc := nativeRC E_spqr EC_simF8 RL ccSess FB HB outerDst
          (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }
    simDeliverForge :=
      let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) R.simDeliverForge
      { B := 35, E := E_spqr, EC := EC_simDF,
        rc := nativeRC E_spqr EC_simDF RL ccSess FB HB outerDst
          (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }
    challSimDF := mkDF EC_df R.challSimDF
    B_cka := fun tL t => mkDF EC_cka (R.B_cka tL t)
    B_prng := fun tL t => mkDF EC_prng (R.B_prng tL t)
    B_fs := fun stage la j tL t => mkDF EC_fs (R.B_fs stage la j tL t)
    B_cka_u := fun tL par => mkDF EC_cka (R.B_cka_u tL par)
    B_prng_u := fun tL par t => mkDF EC_prng (R.B_prng_u tL par t)
    B_fs_u := fun stage la j tL par t => mkDF EC_fs (R.B_fs_u stage la j tL par t) }

/-- Concrete `OuterDFRedParams` bundle for `LinkSlices.OuterDFSlice.outerDF` across all 9
`OuterDF` families (`B = 35`, `RAMMacros.none`, `sessOpAnsCap ℓ`, direct `nativeRC`). -/
@[expose] noncomputable def outerDFParams {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam :=
  outerDFParamsAt ℓ w hw0 n extraTbl C K idA idB Dh encPt encT decT lam qep q
    (outerDFTD ℓ n) (outerDFTS ℓ n q) (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF

/-! ## §4. `hWidth` & Phase-Overhead Bounds for `outerDFParams` -/

/-- Per-phase static DSL cost cap (matching `Fig8RedParamsInst.fig8PhaseCostCap`). -/
@[expose] def outerPhaseCostCap (q : ℕ) : ℕ := 2 ^ 40 * (q + 2)

/-- Uniform per-phase frame budget `Δ` of the DF/pure families. -/
@[expose] def outerDFDelta (ℓ n q : ℕ) : ℕ :=
  outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q)

/-- Uniform per-phase frame budget `Δ` of the session families. -/
@[expose] def outerSessDelta (ℓ n q : ℕ) : ℕ :=
  outerSessTD n + (35 * outerPhaseCostCap q + outerSessXS ℓ n q)

private theorem outer_hWidth_of {ℓ w n qep q Δ tS : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hΔ : Δ ≤ 1020 * n + 2 ^ 21 * ℓ + 2 ^ 46 * (q + 2))
    (htS : tS ≤ 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2)) :
    Fits w (Hmax (outerHB ℓ n) Δ q + tS) := by
  have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hw64 : 64 ≤ w := hWin.1
  show Hmax (outerHB ℓ n) Δ q + tS < 2 ^ w
  have hw' : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hℓQ : ℓ * (q + 2) ≤ 10 ^ 6 * (q + 2) := Nat.mul_le_mul_right _ hℓ.le
  have hΔ' : (q + 2) * Δ ≤ (q + 2) * (1020 * n + 2 ^ 21 * ℓ + 2 ^ 46 * (q + 2)) :=
    Nat.mul_le_mul_left _ hΔ
  dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8]
  nlinarith [Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le ℓ, Nat.zero_le (q * ℓ),
    Nat.zero_le (q * n), Nat.zero_le n]

/-- `hWidth` for the DF/pure families of `outerDFParams`. -/
theorem outerDF_hWidth {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q) :=
  outer_hWidth_of hWin hℓ hW
    (by dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap, outerDFXS]; omega)
    (by unfold outerDFTS; split_ifs <;> omega)

/-- `hWidth` for the session families of `outerDFParams`. -/
theorem outerSess_hWidth {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (outerHB ℓ n) (outerSessDelta ℓ n q) q + outerSessTS ℓ) :=
  outer_hWidth_of hWin hℓ hW
    (by dsimp only [outerSessDelta, outerSessTD, outerPhaseCostCap, outerSessXS]; omega)
    (by dsimp only [outerSessTS]; omega)

/-- Exact `phaseOverhead` sum for `SpkExtCode.nativeRC` (`initPCN` + `q * handlePCN` +
`finishPCN`). -/
theorem nativeRC_phaseOverhead_sum {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF q : ℕ) :
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin =
      (q + 2) * (cc.tD + cc.tS) + xI + q * xS + xF + (27 + 15 * q) := by
  simp only [nativeRC, initPCN, handlePCN, finishPCN, phaseOverhead]; ring

/-- Exact `SessAdvUnliftBoundHoles.hover` fit (`cX = 64836`, `cW = 1024`, `c0 = 0`) for
`outerDFParams` DF/pure families across all `q`, `qep`, `n`, `ℓ < 10 ^ 6`. -/
theorem outerDF_phaseOverhead_le_ratchetCostBudgetN {ℓ qep q n : ℕ} (hℓ : ℓ < 10 ^ 6) :
    (q + 2) * (outerDFTD ℓ n + outerDFTS ℓ n q) + outerDFXI ℓ q + q * outerDFXS ℓ n q +
        outerDFXF + (27 + 15 * q) ≤
      64836 * ratchetCostBudgetN q (qep + 1) + 1024 * (q + 1) * (n + 1) := by
  have hR : 6639471968256 * (q + 1) ^ 2 ≤ 64836 * ratchetCostBudgetN q (qep + 1) := by
    have hF : 25001 ≤ maxForwardJumps + (Nat.log 2 (qep + 1) + 1) := by
      have : maxForwardJumps = 25000 := rfl; omega
    unfold ratchetCostBudgetN
    have hM := Nat.mul_le_mul_left (64836 * 2 ^ 12 * (q + 1) ^ 2) hF
    linarith [hM]
  rcases q with _ | m
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXS, outerDFXF]
    simp only [↓reduceIte]; linarith
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXS, outerDFXF]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hℓm : ℓ * (m + 3) ≤ 10 ^ 6 * (m + 3) := Nat.mul_le_mul_right _ hℓ.le
    nlinarith [Nat.zero_le m, Nat.zero_le n, Nat.zero_le ℓ, Nat.zero_le (m * m),
      Nat.zero_le (m * n), Nat.zero_le (m * ℓ)]

end Computational.Proofs.WordRAM.Session.OuterDFSliceInst
