/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import dummyFig8SmDFRed, clampDFRed, and clampDFFsRed appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesAdapters  -- proof-setup: allow-public-import fig8SrcRDFT and fig8AdaptRDF appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK and combinators appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch, fig8SmDFCodecCode, fig8SmRTSer, and fig8SmRSerCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap, ckaSessQueryCode_tight, prngSessQueryCode_tight, fsSessQueryCode_tight, and ndesTD65 appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import SessOK.of_sokd, liftReC, liftReE, and liftReC_renameM re-exported for C8B/C7C
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8 and fig8DFQueryFit appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import dfChalAnsA_at, dfChalQC_at, and fsChalQC_at appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import RedOps witnesses appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SOKD, sessGateHooks, sessDynKit, and dynX_sess_le_of_sokd appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB and nativeRC appear in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.OuterDFNativeKit
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Tight `Fig8DFG` Codecs, `< 250 * n` `XQ` Bounds, `DFSimPkg`, & `NatCodecHolesRB` Bridge (`OuterDFDeliverForgeLift`)

**Not trusted.** Provides the reusable `DeliverForge` compilation & simulation kit:
* **§1 `Fig8DFRMatch`, `Fig8DFROutBound`, & `192 * n` Split-Arm `SerNatOKP`**.
* **§2 Tight `Fig8DFG` Challenger `QueryCode` (`dfChalQC_tight`, `dfSessQueryCode_tight`, `dfSessQueryCodeAll_tight`)**.
* **§3 Unified `< 250 * n` Query-Weight (`XQ + 6`) Bounds**: one 32-tag primitive bound
  (`mkSessQueryCodeAll_cap_prim_XQ_le_exact`) + generic challenger `ndesTD`/`ndesTD65`/`.cr` lemmas.
* **§4 `LiftReC` Re-exports, `DFSimPkg`, & `NatCodecHolesRB` Bridge**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG advWire gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros RAMProgram)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (Comp CostedReduction Expr FSAEADTag GameCodec Iface PRNGTag PlainT SMTagDF Sig
  Ty atomicFig8Ops atomicSessionOps atomicSig fig8SmCodec fig8SmCodecDF fig8SmIfaceDF
  fsaeadHeaderIface lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (clampDFRed dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm
  grpCod_adm prngCod_adm spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt ptBitsOf sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  fig8SmDFChalPrefix fig8SmDFChalSer fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat flatTimeConst
  fsaeadChalPrefix fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr fsaeadHeaderDom_tyFlat
  grpOpDomSer grpOpDomSer_bits prefixedFlatSer prefixedFlatSer_time_le prngChalPrefix
  prngChalSer prngChalSer_bits_inr prngDom_tyFlat ptDecDomSer ptDecDomSer_bits ptEncDomSer
  ptEncDomSer_bits regQ_ge13 samplePtDomSer samplePtDomSer_bits sessDomSer sessDomTy
  sessDom_tyFlat sessOpFlat sessOpTagBits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat
  symOpDomSer symOpDomSer_bits tyFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr fig8CapNat fig8CrRawT
  fig8CrRawT_adm fig8DFCod_adm_ne_cr)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8ToSessOps_redOps fig8UnliftedOpB
  reSamp_liftSessBaseRed_redOps sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch assoc6Val
  assoc6Val_fig8SmDFQLOfQ fig8DFRMatch_inl_none fig8SmDFCodecCode fig8SmDFQL fig8SmDFQLOfQ
  fig8SmDFQL_adm fig8SmDFQL_layEnc fig8SmDFR_decR_eq_rdec fig8SmRSerCode fig8SmRSerLen
  fig8SmRTSer fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none
  fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP natLeavesFit_fig8SmDFQLOfQ
  nativeWire_decodeOut_eq phaseDesCode_bool_desOK phaseDesCode_unit_desOK
  valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmDFCodecCode_step_desOK_tight
  fig8SmRSerCode_serNatOKP_split fig8SmRTSerBound fsChalQC_tight fsSessQueryCode_tight
  layConst65 layConst65_sLayPt_eq mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap ndesTD65
  primTagXQCap prngSessQueryCode_tight sLayPtC65 tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ fig8SmDFWireBij fsHdrToQ
  fsaeadHeaderWireBij prngToQ prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost dfChalQC_at)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser sessInlineExtCode_extOKOn_false)

/-! ## §1. `Fig8DFRMatch`, `Fig8DFROutBound`, & Tight `192 * n` Split-Arm `SerNatOKP` -/

section OutputMatchAndBits

/-- Per-arm bit-length bound on `(fig8SmRTSer w).bits r`. -/
@[expose] def Fig8DFROutBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    (fig8SmCodecDF ℓ Pt).R.denote → Prop
  | .inl ct? =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ 48 * ℓ + 2 ^ 26
  | .inr (.inl rr?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length ≤
        2 * n + 48 * ℓ + 2 ^ 26
  | .inr (.inr st?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length ≤
        48 * ℓ + 2 ^ 28 * (q + 2)

theorem Fig8DFROutBound.bits_length_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodecDF ℓ Pt).R.denote} (h : Fig8DFROutBound w n q r) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r).length ≤
      2 * n + 48 * ℓ + 2 ^ 28 * (q + 2) := by
  rcases r with _ | (_ | _) <;> exact h.trans (by omega)

/-- Canonical tight step-deserialization budget for `fig8SmDFCodecCode`. -/
@[expose] def dfStepTD (ℓ w n : ℕ) : ℕ := 67 * sessQueryMaxF8 ℓ n + w + 2200

/-- Canonical tight step-serialization budget (`192 * n + …`) for `fig8SmDFCodecCode`. -/
@[expose] def dfStepTS (ℓ w n q : ℕ) : ℕ :=
  192 * n + 2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) + 96 * (48 * ℓ + 2 ^ 26) + 2048

theorem Fig8DFROutBound.tSerBound_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodecDF ℓ Pt).R.denote} (h : Fig8DFROutBound w n q r) :
    fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ dfStepTS ℓ w n q := by
  rcases r with _ | (_ | _)
  · dsimp only [Fig8DFROutBound, fig8SmRTSerBound, dfStepTS] at h ⊢
    have := Nat.mul_le_mul_left 48 h; bound_solve
  · dsimp only [Fig8DFROutBound, fig8SmRTSerBound, dfStepTS] at h ⊢
    have := Nat.mul_le_mul_left 48 h; bound_solve
  · dsimp only [Fig8DFROutBound, fig8SmRTSerBound, dfStepTS] at h ⊢
    have := Nat.mul_le_mul_left (9 * w + 160) h
    have : 2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) =
        2 * ((9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2))) := Nat.mul_assoc _ _ _
    omega

theorem fig8DFROutBound_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl none) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_inl_none]; bound_solve

theorem fig8DFROutBound_inr_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl none)) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_arm1]
  have h1 : (BitCodec.encode (Option.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      fun (pv, m) => (lpubOfV pv, m)) none)).length = 1 := rfl
  bound_solve

theorem fig8DFROutBound_inr_inr_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_arm2]
  have h1 : (BitCodec.encode (Option.map (ReductionDsl.fig8StOfV (ℓ := ℓ) (Pt := Pt))
      none)).length = 1 := rfl
  bound_solve

/-- Regime B `192 * n`-slope `SerNatOKP` for `fig8SmRSerCode` under `Fig8DFROutBound`. -/
theorem fig8SmRSerCode_serNatOKP_outBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w n q : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {o HB Hmax tS : ℕ}
    {P : (fig8SmCodecDF ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (hOut : ∀ r, P r → Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
    (htS : dfStepTS ℓ w n q ≤ tS) (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  fig8SmRSerCode_serNatOKP_split (spec := spec) hw
    (fun r hr => (hOut r hr).tSerBound_le.trans htS) hc

end OutputMatchAndBits

/-! ## §2. Tight `Fig8DFG` Challenger `QueryCode` -/

section TightDFQueryCode

/-- Tight challenger `QueryCode` for `fig8SmIfaceDF`: `ndesTD65` on non-`.cr`, `dfChalQC_at` on `.cr`. -/
@[expose] def dfChalQC_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let base := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let mkNonCr (g₀ : SMTagDF) (hne : g₀ ≠ .cr) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) : ℕ :=
    let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag g₀
    2 * (5 + S0.time x + 5) + Lx + 4 +
      ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt) w (capTag g₀) + 12
  let xq : (g₀ : SMTagDF) → ((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ
    | .tr => mkNonCr .tr (by decide)
    | .ch => mkNonCr .ch (by decide)
    | .dl => mkNonCr .dl (by decide)
    | .ij => mkNonCr .ij (by decide)
    | .df => mkNonCr .df (by decide)
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

/-- Tight flat-tag `QueryCode` for `Fig8DFG` reductions (`challSimDF`). -/
@[expose] def dfSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
    (dfChalQC_tight w hw0 capTag capNat)

/-- Tight all-tag `QueryCode` for `Fig8DFG` reductions including `.spqrChainAddEpoch`. -/
@[expose] def dfSessQueryCodeAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
    (dfChalQC_tight w hw0 capTag capNat)

end TightDFQueryCode

/-! ## §3. Unified `< 250 * n` Query-Weight (`XQ + 6`) Bounds -/

section QueryWeightBounds

/-- Per-tag linear query-extra specification on `qc : QueryCode (sessBaseIface …)`. -/
structure QueryWeightBnd {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (K_q C_prim : ℕ) (wChal : I.Tag → ℕ) : Prop where
  prim_le : ∀ (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
      (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote),
    (∀ g₀, g ≠ .inr (.inr g₀)) → qc.XQ g x + 6 ≤ K_q * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length + C_prim
  chal_le : ∀ (g₀ : I.Tag) (x : (I.dom g₀).denote),
    qc.XQ (.inr (.inr g₀)) x + 6 ≤
      K_q * (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length +
        wChal g₀

/-- `Pt`- and `ℓ`-independent `layK` recursive formula for `sLayPt ℓ Pt t h`. -/
@[expose] def sLayPtK {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → ℕ
  | .unit => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 147
  | .opt t => sLayPtK t + 35
  | .prod t u => sLayPtK t + sLayPtK u + 12
  | .sum t u => sLayPtK t + sLayPtK u + 38
  | .list t => sLayPtK t + 47
  | .tbl _ => 0

theorem layK_sLayPt_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layK (sLayPt ℓ Pt t h) = sLayPtK t
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, aFramePt, Option.getD, layK, Frame.size, sLayPtK]
  | .opt t, h, ha | .list t, h, ha => by
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h ha]
  | .prod t u, h, ha | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h.1 h1, layK_sLayPt_eq u h.2 h2]
  | .tbl _, h, _ => h.elim

theorem crPostExpr_cost_le {ℓ : ℕ} {Pt : Type} (cap : ℕ) :
    (crPostExpr (ℓ := ℓ) (Pt := Pt) cap).cost ≤ 160 * cap + 200 := by
  have hb1 : ReductionDsl.bits 1 = 1 := rfl
  simp only [crPostExpr, Expr.cost, hb1]; omega

/-- Closed arithmetic upper bound on `flatTimeConst` avoiding `navCode` unfolding. -/
@[expose] def flatTimeUpper {S : Sig} : Ty S → ℕ → ℕ
  | .unit, _ => 0
  | .bool, d => 2 * d + 13
  | .nat, d => 2 * d + 42
  | .base _, d => 2 * d + 18
  | .opt t, d => 2 * d + 19 + flatTimeUpper t (d + 1)
  | .prod t u, d => flatTimeUpper t (d + 1) + flatTimeUpper u (d + 1)
  | .sum t u, d => 2 * d + 20 + max (flatTimeUpper t (d + 1)) (flatTimeUpper u (d + 1))
  | .list _, _ | .tbl _, _ => 0

theorem flatTimeConst_le_upper {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := navCode_length_le π; bound_solve [flatTimeConst, flatTimeUpper]
  | .opt t, π => by
      have := navCode_length_le π; have := flatTimeConst_le_upper t (π ++ [false])
      bound_solve [flatTimeConst, flatTimeUpper]
  | .prod t u, π => by
      have := flatTimeConst_le_upper t (π ++ [false])
      have := flatTimeConst_le_upper u (π ++ [true])
      bound_solve [flatTimeConst, flatTimeUpper]
  | .sum t u, π => by
      have := navCode_length_le π
      have := flatTimeConst_le_upper t (π ++ [true])
      have := flatTimeConst_le_upper u (π ++ [true])
      bound_solve [flatTimeConst, flatTimeUpper]

theorem sessDomSer_time_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) {C_f : ℕ}
    (hC : flatTimeUpper (sessDomTy ℓ Pt o) 0 ≤ C_f) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x ≤
      48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length + C_f :=
  (prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([false] ++ sessOpTagBits o) (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) x).trans
    (Nat.add_le_add_left ((flatTimeConst_le_upper _ []).trans hC) _)

section PrimCapBounds

variable {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sBaseWB" => sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I

/-- Arbitrary-slope `(2 * M_q + 1) * |encode q| + (K_cod + 2) * cap` bound on `primTagXQCap`. -/
theorem primTagXQCap_XQ_le_gen (hI : WireBij W I)
    (g : (sBaseI).Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ ((sBaseI).dom g) [])
    (ha : adm ℓ Pt ((sBaseI).cod g) = true) (x : ((sBaseI).dom g).denote)
    {K_cod C_ser M_q : ℕ} (hK : sLayPtK ((sBaseI).cod g) ≤ K_cod)
    (hSer : S0.time x ≤ M_q * (BitCodec.encode ((sBaseWB hI).toQ g x)).length + C_ser) :
    primTagXQCap hI w cap S0 (adm_noTbl _ ha) x + 6 ≤
      (2 * M_q + 1) * (BitCodec.encode ((sBaseWB hI).toQ g x)).length +
        (K_cod + 2) * cap + K_cod + 2 * C_ser + w + 64 := by
  dsimp only [sessBaseIface] at *
  set qlen := (BitCodec.encode ((sBaseWB hI).toQ g x)).length
  let L := sLayPt ℓ Pt ((Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
    (adm_noTbl _ ha)
  have hlayK : layK L ≤ K_cod := by dsimp only [L]; rw [layK_sLayPt_eq _ _ ha]; exact hK
  have := Nat.mul_le_mul_right (cap + 1) (Nat.add_le_add_right hlayK 1)
  have : (K_cod + 1) * (cap + 1) = (K_cod + 1) * cap + K_cod + 1 := by ring
  have : (2 * M_q + 1) * qlen = 2 * (M_q * qlen) + qlen := by ring
  have : cap + (K_cod + 1) * cap = (K_cod + 2) * cap := by ring
  dsimp only [primTagXQCap, ndesTD]
  change 2 * (5 + S0.time x + 5) + (qlen + cap) + 4 + ((layK L + 1) * (cap + 1) + w + 16) + 12 + 6 ≤ _
  omega

/-- Sharp `97 * |encode q| + (K_cod + 2) * cap` bound on `primTagXQCap`. -/
theorem primTagXQCap_XQ_le (hI : WireBij W I)
    (g : (sBaseI).Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ ((sBaseI).dom g) [])
    (ha : adm ℓ Pt ((sBaseI).cod g) = true) (x : ((sBaseI).dom g).denote)
    {K_cod C_ser M_q : ℕ} (hMq : 2 * M_q + 1 ≤ 97) (hK : sLayPtK ((sBaseI).cod g) ≤ K_cod)
    (hSer : S0.time x ≤ M_q * (BitCodec.encode ((sBaseWB hI).toQ g x)).length + C_ser) :
    primTagXQCap hI w cap S0 (adm_noTbl _ ha) x + 6 ≤
      97 * (BitCodec.encode ((sBaseWB hI).toQ g x)).length +
        (K_cod + 2) * cap + K_cod + 2 * C_ser + w + 64 :=
  (primTagXQCap_XQ_le_gen (cap := cap) hI g S0 ha x hK hSer).trans (by
    have := Nat.mul_le_mul_right (BitCodec.encode ((sBaseWB hI).toQ g x)).length hMq; omega)

end PrimCapBounds

/-- Wire-length slope (`4097` on `.spqr .spqrChainAddEpoch`, `97` on all other tags). -/
@[expose] def tagQuerySlope {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ
  | .inl ⟨.inr .spqrChainAddEpoch, _⟩ => 4097
  | _ => 97

private theorem flatPrim_time_of_bits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (op : SessOp) (hop : sessOpFlat op = true) (x : (sessDomTy ℓ Pt op).denote) {bs : List Bool}
    (hC : flatTimeUpper (sessDomTy ℓ Pt op) 0 ≤ 1500)
    (hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] op hop).bits x = bs) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] op hop).time x ≤ 48 * bs.length + 1500 := by
  have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) op hop x hC
  rwa [hb] at ht

section PrimAllBounds

variable {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sBaseWB" => sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I

private theorem flatPrim_XQ_le (hI : WireBij W I)
    (g : (sBaseI).Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ ((sBaseI).dom g) [])
    (ha : adm ℓ Pt ((sBaseI).cod g) = true) (x : ((sBaseI).dom g).denote)
    (hTime : S0.time x ≤ 48 * (BitCodec.encode ((sBaseWB hI).toQ g x)).length + 1500) :
    let K_cod := sLayPtK ((sBaseI).cod g)
    let qlen := (BitCodec.encode ((sBaseWB hI).toQ g x)).length
    primTagXQCap hI w cap S0 (adm_noTbl _ ha) x + 6 ≤
      97 * qlen + (K_cod + 2) * cap + K_cod + w + 3500 :=
  (primTagXQCap_XQ_le_gen (cap := cap) hI g S0 ha x le_rfl hTime).trans (by omega)

/-- Exact per-tag `XQ + 6` bound on all 32 primitive tags + `.samplePt` of
`mkSessQueryCodeAll_cap`, retaining `sLayPtK (cod g)` and tight flat constant `3500`
(`33000` on `.spqrChainAddEpoch`). -/
theorem mkSessQueryCodeAll_cap_prim_XQ_le_exact_tight (hI : WireBij W I) (hw0 : 0 < w)
    (chalQC : QueryCode I) (g : (sBaseI).Tag) (hprim : ∀ g₀, g ≠ .inr (.inr g₀))
    (x : ((sBaseI).dom g).denote) :
    let K_cod := sLayPtK ((sBaseI).cod g)
    let qlen := (BitCodec.encode ((sBaseWB hI).toQ g x)).length
    let c0 := if tagQuerySlope g = 4097 then 33000 else 3500
    (mkSessQueryCodeAll_cap hI w hw0 cap chalQC).XQ g x + 6 ≤
      tagQuerySlope g * qlen + (K_cod + 2) * cap + K_cod + w + c0 := by
  intro K_cod qlen c0
  rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · cases o
    exact flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
      (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) .ptEnc rfl x (by simp [flatTimeUpper])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x))
  · exact flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (symCod_adm o) x
      (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) (.sym o) rfl x
        (by cases o <;> simp only [flatTimeUpper] <;> omega)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x))
  · exact flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inl (.inl (.inr o)), h⟩)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (grpCod_adm o) x
      (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) (.grp o) rfl x
        (by cases o <;> simp only [flatTimeUpper] <;> omega)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x))
  · cases o
    exact flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩)
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
      (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) .ptDec rfl x (by simp [flatTimeUpper])
        (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x))
  · cases o with
    | decEncCheck =>
        have h1 := flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩)
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) rfl x
          (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) (.curve .decEncCheck) rfl x (by simp [flatTimeUpper])
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x))
        dsimp only [mkSessQueryCodeAll_cap, c0, tagQuerySlope, qlen, K_cod] at h1 ⊢; exact h1
    | checkRatchetKeyOnCurve =>
        have h1 := flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) rfl x
          (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) (.curve .checkRatchetKeyOnCurve) rfl x (by simp [flatTimeUpper])
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x))
        dsimp only [mkSessQueryCodeAll_cap, c0, tagQuerySlope, qlen, K_cod] at h1 ⊢; exact h1
  · by_cases ho : spqrOpFlat o = true
    · have hM : tagQuerySlope (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) (.inl ⟨.inr o, h⟩) = 97 := by
        cases o <;> first | exact Bool.noConfusion ho | rfl
      have h1 := flatPrim_XQ_le (cap := cap) hI (.inl ⟨.inr o, h⟩)
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho) (spqrCod_adm o) x
        (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) (.spqr o) ho x
          (by cases o <;> first | exact Bool.noConfusion ho | (simp only [flatTimeUpper]; omega))
          (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x))
      unfold mkSessQueryCodeAll_cap; dsimp only [c0, qlen, K_cod] at h1 ⊢
      simp only [ho, ↓reduceDIte, hM, show (97 : ℕ) ≠ 4097 by decide, ↓reduceIte]; exact h1
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have ht := spqrChainAddEpochDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
      rw [spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x] at ht
      have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
        (.inl ⟨.inr .spqrChainAddEpoch, h⟩)
        (spqrChainAddEpochDomSer w regQ_ge13 [false]) (spqrCod_adm .spqrChainAddEpoch) x
        (K_cod := K_cod) (C_ser := 16384) (M_q := 2048) le_rfl ht
      unfold mkSessQueryCodeAll_cap; dsimp only [c0, tagQuerySlope, qlen] at h1 ⊢
      simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true,
        ↓reduceDIte, ↓reduceIte]
      omega
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first
      | exact Bool.noConfusion h
      | exact flatPrim_XQ_le (cap := cap) hI (.inr (.inl ⟨.base .pt, h⟩))
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
          (flatPrim_time_of_bits (ℓ := ℓ) (Pt := Pt) .samplePt rfl x (by simp [flatTimeUpper])
            (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x))
  · exact (hprim g₀ rfl).elim

/-- Exact per-tag `XQ + 6` bound on all 32 primitive tags + `.samplePt` of `mkSessQueryCodeAll_cap`. -/
theorem mkSessQueryCodeAll_cap_prim_XQ_le_exact (hI : WireBij W I) (hw0 : 0 < w)
    (chalQC : QueryCode I) (g : (sBaseI).Tag) (hprim : ∀ g₀, g ≠ .inr (.inr g₀))
    (x : ((sBaseI).dom g).denote) :
    let K_cod := sLayPtK ((sBaseI).cod g)
    let qlen := (BitCodec.encode ((sBaseWB hI).toQ g x)).length
    (mkSessQueryCodeAll_cap hI w hw0 cap chalQC).XQ g x + 6 ≤
      tagQuerySlope g * qlen + (K_cod + 2) * cap + K_cod + w + 33000 := by
  have h := mkSessQueryCodeAll_cap_prim_XQ_le_exact_tight (cap := cap) hI hw0 chalQC g hprim x
  dsimp only at h ⊢; split_ifs at h <;> omega

end PrimAllBounds

theorem prim_sLayPtK_le_3000 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hprim : ∀ g₀, g ≠ .inr (.inr g₀)) :
    sLayPtK ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) ≤ 3000 := by
  rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · cases o; bound_solve [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
      ReductionDsl.OpQuerySess.sessTbl, ReductionDsl.OpQuerySess.fig8Tbl, ReductionDsl.OpQuerySess.fsTbl,
      ReductionDsl.OpQuerySess.ptEncTbl, ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some, Option.get_some, sLayPtK]
  · cases o <;> bound_solve [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
      ReductionDsl.OpQuerySess.sessTbl, ReductionDsl.OpQuerySess.fig8Tbl, ReductionDsl.OpQuerySess.fsTbl,
      ReductionDsl.OpQuerySess.symTbl, ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some, Option.get_some, sLayPtK]
  · cases o <;> bound_solve [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
      ReductionDsl.OpQuerySess.sessTbl, ReductionDsl.OpQuerySess.fig8Tbl, ReductionDsl.OpQuerySess.grpTbl,
      ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some, Option.get_some, sLayPtK]
  · cases o; bound_solve [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
      ReductionDsl.OpQuerySess.sessTbl, ReductionDsl.OpQuerySess.ptDecTbl, ReductionDsl.OpQuerySess.OpQTbl.sum,
      Option.map_some, Option.get_some, sLayPtK]
  · cases o <;> bound_solve [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
      ReductionDsl.OpQuerySess.sessTbl, ReductionDsl.OpQuerySess.curveTbl, ReductionDsl.OpQuerySess.OpQTbl.sum,
      Option.map_some, Option.get_some, sLayPtK]
  · change sLayPtK (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o) ≤ 3000
    cases o <;> bound_solve [sLayPtK]
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | exact Bool.noConfusion h | bound_solve [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inr, Sum.elim_inl, sLayPtK]
  · exact (hprim g₀ rfl).elim

/-- Universal `97 * |encode q| + (3002 * cap + w + 8000)` bound on all primitive tags of
`mkSessQueryCodeOfChal_cap` (corollary of `mkSessQueryCodeAll_cap_prim_XQ_le_exact_tight`). -/
theorem mkSessQueryCodeOfChal_cap_prim_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hprim : ∀ g₀, g ≠ .inr (.inr g₀))
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeOfChal_cap hI w hw0 cap chalQC).XQ g x + 6 ≤
      97 * (BitCodec.encode
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * cap + w + 8000) := by
  by_cases hadd : ∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩
  · obtain ⟨h, rfl⟩ := hadd
    unfold mkSessQueryCodeOfChal_cap; dsimp only
    simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
    omega
  · have hK := prim_sLayPtK_le_3000 g hprim
    have hAll := mkSessQueryCodeAll_cap_prim_XQ_le_exact_tight (cap := cap) hI hw0 chalQC g hprim x
    have hEq : (mkSessQueryCodeOfChal_cap hI w hw0 cap chalQC).XQ g x =
        (mkSessQueryCodeAll_cap hI w hw0 cap chalQC).XQ g x ∧ tagQuerySlope g = 97 := by
      rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
      · exact nomatch h
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · cases o <;> exact ⟨rfl, rfl⟩
      · have ho : spqrOpFlat o = true := by
          cases o <;> first | exact absurd ⟨h, rfl⟩ hadd | rfl
        have hM : tagQuerySlope (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := I) (.inl ⟨.inr o, h⟩) = 97 := by
          cases o <;> first | exact absurd ⟨h, rfl⟩ hadd | rfl
        refine ⟨?_, hM⟩
        unfold mkSessQueryCodeOfChal_cap mkSessQueryCodeAll_cap; dsimp only
        simp only [ho, ↓reduceDIte]
      · rcases s with _ | _ | (_ | _ | _ | _) <;>
          first | exact Bool.noConfusion h | exact ⟨rfl, rfl⟩
      · exact (hprim g₀ rfl).elim
    rw [hEq.1]; dsimp only at hAll
    rw [hEq.2] at hAll; simp only [show (97 : ℕ) ≠ 4097 by decide, ↓reduceIte] at hAll
    have hK' : sLayPtK ((Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) ≤
        3000 := hK
    have hcap := Nat.mul_le_mul_right cap (Nat.add_le_add_right hK' 2)
    exact hAll.trans (by omega)

/-- Generic serialization time bound for any flat challenger serializer built via `prefixedFlatSer`. -/
theorem prefixedChalSer_time_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (pfx : List Bool) (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true) (x : t.denote) {bs : List Bool}
    (hC : flatTimeUpper t 0 ≤ 1000)
    (hbits : (prefixedFlatSer (w := w) regQ_ge13 pfx t hf).bits x = bs) :
    (prefixedFlatSer (w := w) regQ_ge13 pfx t hf).time x ≤ 48 * bs.length + 1000 := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pfx t hf x
  rw [hbits] at ht
  have hc := (flatTimeConst_le_upper t []).trans hC
  bound_solve

/-- Generic `ndesTD` (`2002 * cap`) challenger `XQ + 6` arithmetic bound. -/
theorem chalQC_ndesTD_XQ_le {ℓ w cap sTime qlen : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {codT : Ty (atomicSig ℓ Pt)} (ha : adm ℓ Pt codT = true)
    (hK : sLayPtK codT ≤ 2000) (hSer : sTime ≤ 48 * qlen + 1000) :
    2 * (5 + sTime + 5) + (qlen + cap) + 4 +
      ndesTD (sLayPt ℓ Pt codT (adm_noTbl _ ha)) w cap + 12 + 6 ≤
      97 * qlen + (2002 * cap + w + 6000) := by
  have hlayK : layK (sLayPt ℓ Pt codT (adm_noTbl _ ha)) ≤ 2000 := by
    rw [layK_sLayPt_eq _ _ ha]; exact hK
  have := Nat.mul_le_mul_right (cap + 1) (Nat.add_le_add_right hlayK 1)
  bound_solve [ndesTD]

/-- Generic `ndesTD65` (`68 * cap`) list-free challenger `XQ + 6` arithmetic bound. -/
theorem chalQC_ndesTD65_XQ_le {ℓ w cap sTime qlen : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {codT : Ty (atomicSig ℓ Pt)} (ha : adm ℓ Pt codT = true)
    (hC65 : sLayPtC65 codT ≤ 2000) (hSer : sTime ≤ 48 * qlen + 1000) :
    2 * (5 + sTime + 5) + (qlen + cap) + 4 +
      ndesTD65 (sLayPt ℓ Pt codT (adm_noTbl _ ha)) w cap + 12 + 6 ≤
      97 * qlen + (68 * cap + w + 6000) := by
  have hL65 : layConst65 (sLayPt ℓ Pt codT (adm_noTbl _ ha)) ≤ 2000 := by
    rw [layConst65_sLayPt_eq _ _ ha]; exact hC65
  bound_solve [ndesTD65]

/-- Generic `.cr` (`9000 * cap`) challenger `XQ + 6` arithmetic bound for `Fig8G` and `Fig8DFG`. -/
theorem chalQC_cr_XQ_le {ℓ w cap sTime qlen : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw192 : w ≤ 192) (hqCr : qlen ≤ 4) (hSer : sTime ≤ 48 * qlen + 1000) :
    2 * (5 + sTime + 5) + (qlen + cap) + 4 +
      ndesTD (sLayPt ℓ Pt (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ fig8CrRawT_adm)) w (qlen + cap) +
      12 + bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) cap).cost + 6 + 6 ≤
      97 * qlen + (9000 * cap + w + 60000) := by
  have hlayK : layK (sLayPt ℓ Pt (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ fig8CrRawT_adm)) ≤
      3000 := by rw [layK_sLayPt_eq _ _ fig8CrRawT_adm]; simp only [sLayPtK]; omega
  have := Nat.mul_le_mul_right (qlen + cap + 1) (Nat.add_le_add_right hlayK 1)
  have hbP : bPost w = 35 := by unfold bPost; simp [hw192]
  have := Nat.mul_le_mul_left 35 (crPostExpr_cost_le (ℓ := ℓ) (Pt := Pt) cap)
  rw [hbP]; bound_solve [ndesTD]

/-- Tight `XQ + 6` bound for `prngSessQueryCode_tight` challenger tags (`97 * |q| + 2002 * cap`). -/
theorem prngSessQueryCode_tight_chal_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (g₀ : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 cap).XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr ((prngWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + (2002 * cap + w + 6000) :=
  chalQC_ndesTD_XQ_le (prngCod_adm g₀) (by cases g₀ <;> simp only [sLayPtK] <;> omega)
    (prefixedChalSer_time_le (w := w) ([true] ++ prngChalPrefix g₀) _
      (prngDom_tyFlat (ℓ := ℓ) (Pt := Pt) g₀) x
      (by cases g₀ <;> bound_solve [flatTimeUpper])
      (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x))

/-- Per-tag challenger weight for `fsChalQC_tight`. -/
@[expose] def fsTightChalWeight (w : ℕ) (capTag : FSAEADTag → ℕ) : FSAEADTag → ℕ
  | .cr => 2002 * capTag .cr + w + 6000
  | g₀ => 68 * capTag g₀ + w + 6000

/-- Tight `XQ + 6` bound across all 6 tags of `fsChalQC_tight`. -/
theorem fsChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (capTag : FSAEADTag → ℕ)
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + fsTightChalWeight w capTag g₀ := by
  have hSer := prefixedChalSer_time_le (w := w) ([true] ++ fsaeadChalPrefix g₀) _
    (fsaeadHeaderDom_tyFlat (ℓ := ℓ) (Pt := Pt) g₀) x
    (by cases g₀ <;> simp only [flatTimeUpper] <;> omega)
    (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x)
  cases g₀ with
  | tr | ch | cs | dl | ij =>
      exact chalQC_ndesTD65_XQ_le (fsaeadHeaderCod_adm _) (by simp only [sLayPtC65]; omega) hSer
  | cr =>
      exact chalQC_ndesTD_XQ_le (fsaeadHeaderCod_adm .cr) (by simp only [sLayPtK]; omega) hSer

/-- Per-tag challenger weight for `dfChalQC_tight`. -/
@[expose] def dfTightChalWeight (w : ℕ) (capTag : SMTagDF → ℕ) : SMTagDF → ℕ
  | .cr => 9000 * capTag .cr + w + 60000
  | g₀ => 68 * capTag g₀ + w + 6000

/-- Tight `XQ + 6` bound across all 6 tags of `dfChalQC_tight`. -/
theorem dfChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hw192 : w ≤ 192)
    (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + dfTightChalWeight w capTag g₀ := by
  have hSer := prefixedChalSer_time_le (w := w) ([true] ++ fig8SmDFChalPrefix g₀) _
    (fig8SmDFDom_tyFlat (ℓ := ℓ) (Pt := Pt) g₀) x
    (by cases g₀ <;> simp only [flatTimeUpper] <;> omega)
    (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x)
  cases g₀ with
  | tr | ch | dl | ij | df =>
      exact chalQC_ndesTD65_XQ_le (fig8DFCod_adm_ne_cr _ (by decide))
        (by simp only [sLayPtC65]; omega) hSer
  | cr =>
      have hqCr : (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length = 4 := by cases x <;> rfl
      exact chalQC_cr_XQ_le hw192 (by omega) hSer

/-- Closed `QueryWeightBnd` instance for `dfSessQueryCode_tight`. -/
theorem dfSessQueryCode_tight_weightBnd {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) :
    QueryWeightBnd (fig8SmDFWireBij ℓ Pt)
      (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)
      97 (3002 * capPrim + w + 8000) (dfTightChalWeight w capTag) :=
  ⟨fun g x hg => mkSessQueryCodeOfChal_cap_prim_XQ_le (fig8SmDFWireBij ℓ Pt) hw0 _ g hg x,
   fun g₀ x => dfChalQC_tight_XQ_le hw0 hw192 capTag g₀ x⟩

end QueryWeightBounds

/-! ## §4. Re-exported `LiftReC` Combinators, `DFSimPkg`, & `NatCodecHolesRB` Bridge -/

export Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE liftReC_bind exprOps_renameM)
export Computational.Proofs.WordRAM.Session.LiftReC (compOps_renameM liftReC_renameM liftReE_renameM)
abbrev SessOK.of_sokd := @Computational.Proofs.WordRAM.Session.LiftReC.SessOK.of_sokd

section DFSimPkgAndBridge

private theorem valFitsW_assoc6Val {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {t0 t1 t2 t3 t4 t5 : Ty S}
    (v : (Ty.sum (Ty.sum (Ty.sum (Ty.sum (Ty.sum t0 t1) t2) t3) t4) t5).denote)
    (h : ValFitsW w enc (.sum (.sum (.sum (.sum (.sum t0 t1) t2) t3) t4) t5) v) :
    ValFitsW w enc (.sum t0 (.sum t1 (.sum t2 (.sum t3 (.sum t4 t5))))) (assoc6Val v) := by
  rcases v with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> exact h

/-- `ValFitsW w` on `(fig8SmCodecDF ℓ Pt).qenc t` from `natFieldsFit w` and `Fits w |encode t|`. -/
theorem valFitsW_qenc_of_natFieldsFit_and_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8DFG Pt ℓ).Domain)
    (hnf : natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t)
    (hfit : Fits w (BitCodec.encode t).length) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
  have h0 : ValFitsW w (aEnc ℓ Pt) (fig8SmDFQL ℓ Pt) (fig8SmDFQLOfQ t) :=
    valFitsW_of_natLeavesFit_and_len (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)
      (fig8SmDFQLOfQ t) (natLeavesFit_fig8SmDFQLOfQ t hnf)
      (by rwa [fig8SmDFQL_layEnc (ℓ := ℓ) (Pt := Pt) t])
  rw [← assoc6Val_fig8SmDFQLOfQ t]; exact valFitsW_assoc6Val _ h0

section DFSimPkgDecl

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)

local notation "dfBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "dfReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
local notation "dfESess" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
local notation "dfRedT" => CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
  (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) Ty.unit Ty.unit Ty.bool Ty.bool
local notation "dfReR" R₀:arg =>
  reSampR dfReFn (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))

/-- Complete simulation package for a `fig8ToSessOps` `DeliverForge` reduction `R₀`. -/
structure DFSimPkg (Ans : AnsPred (reSampI dfBaseI dfReFn)) (qc : QueryCode dfBaseI)
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) (qFuel xI xS xF : ℕ) (R₀ : dfRedT) where
  Reach : ℕ → R₀.σ.denote → Prop
  qinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t)
  reachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s
  reachInit : ∀ v ∈ gsupp _ Ans (wireEval (dfReR R₀).init (.cons () .nil)), Reach qFuel v.2
  reachStep : ∀ k s, k < qFuel → Reach (k + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp _ Ans (wireEval (dfReR R₀).handle
      (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))), Reach k v.2
  fitsInit : compFitsW w (aEnc ℓ Pt) Ans (dfReR R₀).init (.cons () .nil)
  fitsStep : ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) →
    compFitsW w (aEnc ℓ Pt) Ans (dfReR R₀).handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
  fitsFin : ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
    compFitsW w (aEnc ℓ Pt) Ans (dfReR R₀).finish (.cons s (.cons b .nil))
  xInit : ∃ X, CompXB Ans dfESess (reSampEC dfReFn (sessBaseExtCodeC w hw0 qc)) (dfReR R₀).init X ∧
    X (.cons () .nil) ≤ xI
  xStep : ∃ X, CompXB Ans dfESess (reSampEC dfReFn (sessBaseExtCodeC w hw0 qc)) (dfReR R₀).handle X ∧
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) →
      X (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ≤ xS
  xFin : ∃ X, CompXB Ans dfESess (reSampEC dfReFn (sessBaseExtCodeC w hw0 qc)) (dfReR R₀).finish X ∧
    ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      X (.cons s (.cons b .nil)) ≤ xF
  outMatch : ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) →
    ∀ v ∈ gsupp _ Ans (wireEval (dfReR R₀).handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
      Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ 2 * n + 48 * ℓ + 2 ^ 28 * (q + 2)

end DFSimPkgDecl

section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I
local notation "DFRed" => CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
  (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) Ty.unit Ty.unit Ty.bool Ty.bool

/-- Monotonicity of `DFSimPkg` in `(xI, xS, xF)`. -/
def DFSimPkg.mono_bounds {w : ℕ} {hw0 : 0 < w} {n q : ℕ}
    {Ans : AnsPred (reSampI sBaseI (sReFn w hw0))} {qc : QueryCode sBaseI}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qFuel xI xS xF xI' xS' xF' : ℕ} {R₀ : DFRed}
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀)
    (hxI : xI ≤ xI') (hxS : xS ≤ xS') (hxF : xF ≤ xF') :
    DFSimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI' xS' xF' R₀ :=
  { pkg with
    xInit := let ⟨X, hX, hb⟩ := pkg.xInit; ⟨X, hX, hb.trans hxI⟩
    xStep := let ⟨X, hX, hb⟩ := pkg.xStep
      ⟨X, hX, fun k t s hk ht hR hs hq => (hb k t s hk ht hR hs hq).trans hxS⟩
    xFin := let ⟨X, hX, hb⟩ := pkg.xFin
      ⟨X, hX, fun k s b hk hR hs => (hb k s b hk hR hs).trans hxF⟩ }

/-- Master `SessOK → DFSimPkg` constructor. -/
noncomputable def DFSimPkg.of_sessOK {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {n q : ℕ}
    {Ans : AnsPred (reSampI sBaseI (sReFn w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI sBaseI (sReFn w (by omega))) Ans)
    (qc : QueryCode sBaseI) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ}
    (R₀ : DFRed) (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (Reach : ℕ → R₀.σ.denote → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun _ => True) (liftReC C K Dh encPt encT decT lam I (by omega) R₀.init)
      (fun _ v => Reach qFuel v.2) xI)
    (hHandle : ∀ k < qFuel, ∀ t, Q_in t →
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.handle)
        (fun _ v => Reach k v.2 ∧ Fig8DFRMatch t v.1 ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) xS)
    (hFin : ∀ k ≤ qFuel,
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.finish)
        (fun _ _ => True) xF) :
    DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  let hw0 : 0 < w := by omega
  let f := sReFn w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT R₀))
  let kit := sessDynKit hw64 hw192 RAMMacros.none hfin qc
  have hRops := reSamp_liftSessBaseRed_redOps f (fig8ToSessOps_redOps K decT hOps₀)
  { Reach, qinVal := hQinVal, reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs =>
      (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit := let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_of_compOps Ans R_re.init _ hRops.1)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep := let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_of_compOps Ans R_re.handle _ hRops.2.1)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin := let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_of_compOps Ans R_re.finish _ hRops.2.2)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outMatch := fun k t s hk ht hR hs hq v hv =>
      let ⟨_, hm, hob⟩ := (hHandle k hk t ht).post
        (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv
      ⟨hm, hob, hob.bits_length_le⟩ }

/-- `clampDFRed` combinator for `DFSimPkg`. -/
def clampDFRed_dfSimPkg {w : ℕ} (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) {n q : ℕ}
    {Ans : AnsPred (reSampI sBaseI (sReFn w (by omega)))} {qc : QueryCode sBaseI}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qFuel xI xS xF : ℕ} (qep_c : ℕ)
    (base : Option ℕ → ℕ → DFRed) (dummy : DFRed) (tL : Option ℕ) (t : ℕ)
    (hbase : t < qep_c + 2 →
      DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF
        (base tL t))
    (hdummy : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF
      dummy) :
    DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF
      (clampDFRed qep_c base dummy tL t) := by
  have _ := hw64; unfold clampDFRed; split_ifs with ht; exact hbase ht; exact hdummy

end AutoVars

/-- Closed `DFSimPkg` for `dummyFig8SmDFRed` (`xI = 0`, `xS = 0`, `xF = 0`). -/
noncomputable def dummyFig8SmDFRed_dfSimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type}
    {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (n q : ℕ)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (qFuel : ℕ) : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel 0 0 0
      (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  DFSimPkg.of_sessOK hw64 hw192 hfin qc
    (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I))
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩ (fun _ _ => True) hQinVal
    (fun _ _ _ _ => trivial)
    (SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl))
    (fun _ _ t _ => SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ => ⟨trivial, fig8DFRMatch_inl_none t, fig8DFROutBound_inl_none w n q⟩)
      (fun _ _ _ => le_rfl))
    (fun _ _ => SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl))

/-- Generic `DFSimPkg → NatCodecHolesRB` assembly on `fig8SmDFCodecCode` + `nativeRC`. -/
theorem dfSimPkg_to_natCodecHolesRB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀)
    (hGen : let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
        (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay : let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ : let hw0 : 0 < w := by omega
      let R_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let cc := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)))
      cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) () ()).withBridge (wireBridgeT J_re))
      pkg.Reach () qFuel := by
  intro hw0 f J_re BR cc
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨XI, hXI, hbI⟩ := pkg.xInit; obtain ⟨XS, hXS, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF, hbF⟩ := pkg.xFin
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay; obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2200 ≤ tD := by bound_solve [dfStepTD]
  have hccTS : cc.tS = tS := rfl
  refine
    { hw0, extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen, xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := hLayI, layStep := hLayS, layFin := hLayF, width := hWidth
      ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF
      desInit := ?_, desStep := ?_, desFin := ?_, serInit := ?_, serStep := ?_, serFin := ?_
      fitsInit := pkg.fitsInit
      fitsStep := fun k t _ s hk ht _ hR =>
        pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR => pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := pkg.reachInit, reachStep := pkg.reachStep }
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      phaseDesCode_unit_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none _ 1 HB tD (by omega)
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), rfl, ?_⟩
    have hpk := packBits_length_le hw0 (BitCodec.encode ()); rw [encode_unit_length] at hpk
    refine ⟨?_, by simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]; omega⟩
    unfold Fits; simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
      encode_unit_length]; exact Nat.two_pow_pos w
  · refine ⟨fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t,
      fig8SmDFCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none _ 0 HB tD tS
        Q_in (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          exact ⟨hnf, lt_of_le_of_lt hlen hQMaxFit, by bound_solve [dfStepTD]⟩)
        (by omega) (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF),
      fun t ht => by
        obtain ⟨_, hlen⟩ := hQin t ht; have hpk := packBits_length_le hw0 (BitCodec.encode t)
        refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
        · unfold Fits; simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
            MainSecurity.TransducerWireSpec.withBridge]; exact lt_of_le_of_lt hlen hQMaxFit
        · simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
            MainSecurity.TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none _ 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), fun b => ⟨rfl, ?_⟩⟩
    have hpk := packBits_length_le hw0 (BitCodec.encode b); rw [encode_bool_length] at hpk
    have h2w : 2 ≤ 2 ^ w :=
      Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
    refine ⟨?_, by simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]; omega⟩
    unfold Fits; simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
      encode_bool_length]; omega
  · exact ⟨fun bs v => bs = BitCodec.encode v,
      fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) hw0 (by omega)
        (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.init hXI).1 [1] dst (1 + cc.desLen .unit + 5))),
      fun _ r _ => by cases r; rfl⟩
  · intro k t s hk ht hR
    have hs := pkg.reachVal (k + 1) s (by omega) hR; have hqv := pkg.qinVal t ht
    refine ⟨fun r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => let h := pkg.outMatch k t s hk ht hR hs hqv v hv; ⟨h.1, h.2.1⟩,
      fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec J_re) hw0 (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5))),
      fun bs v hv hbs => hbs ▸ fig8SmDFR_decR_eq_rdec hLawfulPt w t v.1
        (pkg.outMatch k t s hk ht hR hs hqv v hv).1⟩
  · intro _ _ _ _ _
    exact ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial,
      fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) hw0 (by omega)
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5))),
      fun bs v _ hbs => hbs ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v⟩

end DFSimPkgAndBridge

end Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
