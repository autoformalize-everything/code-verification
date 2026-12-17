/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds / dynFig8CompiledReds appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight / dynSpkCompiledRedsTight appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap / Red2StaticCap appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1RelocCap / Red2RelocCap / Red1CoinCap / Red2CoinCap / StageRelocPolicy / SessRelocBudget appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / sessRelocBudget_tight33 appear in exported theorem signatures
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightSpk
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightClosers
import Computational.Proofs.WordRAM.Session.TightAdviceS2
import Computational.Proofs.WordRAM.Session.TightAdviceSitesCore

/-!
# Unified Zero-AST-Walk `2 ^ 33` (`1 GiB`) Relocation Caps (`DynSpkRegimeSites`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Specifications/` or `Theorems/`).

Discharges **all `34 / 34` Session reductions** under `relocTightPolicy` at
`sessRelocBudget_tight33` (`D_sess = 2 ^ 33 = 1 GiB`) via uniform length-ratio combinators
(`QueryCodeQHLe L_min` + sharp static caps, **zero AST query-site walking**):
* **SPK (`4 / 4`)**: `spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, `hop2PrfRedK`.
* **FS (`9 / 9`)**: 5 one-stage `XS` + 4 two-stage `S` (`prgRedZero`, `multiRed`,
  `prgRedAuth`, `multiRedAuth` at raw `(130M, 298k)`, `L_min = 171 / 176`).
* **Sim & Epoch0 (`4 / 4`)**: `simFig8`, `simDeliverForge` (`L_min = 110`),
  `epoch0Red`, `uniformStartRed` (`L_min = 114`).
* **Fig8 (`10 / 10`)**: 2 `XS` (`51M, 114k`) + 8 `M1` (`819.1M, 1,557k`), `L_min = 110`.
* **OuterDF (`7 / 7`)**: all 7 `dynOuterDFCompiled_*_sharp` caps, `L_min = 110`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (Fig8RAMReds FsPubG PtPrfG SaltPrfG SessionRAMReds SlotG WireG
  fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig Ty extractPtPrfBaseIface)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeSites

open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red
  compileDynOuterDFRed compileDynOuterSessRed dynFig8CompiledReds dynFig8XS dynFsCompileCodeInst
  dynFsCompiledReds dynOuterDFCompiled mkDynFig8RedParams mkDynOuterDFRedParams
  mkDynOuterSessRedParams)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight dynSpkCompiledRedsTight)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightSpk (epoch0Red_coin33
  epoch0Red_reloc33 hop2PrfRedK_raw_cap hop2PrgRedK_raw_cap spkLeakRedU_tight36 spkLeakRed_raw_cap
  uniformStartRed_coin33 uniformStartRed_reloc33)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileSessAdv)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8QC fsQC prngQC)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (sessBaseReSampFn
  sessCoinBaseReSampFn)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  compilePureRestAdv compileSessBaseAdv)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC reSampEC_sessBase_eq
  reSampEC_sessCoinBase_eq)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (compileSessBaseAdv_hop2_eq
  compileSessCoinBase_hop2_eq)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (liftRestRed_spkLeakU_eq spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessBaseParamsTight
  sessBasePtPrfQueryCodeTight sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap
  SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  Red2CoinCap Red2RelocCap SessRelocBudget StageRelocPolicy)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightClosers (dynFig8CompiledReds_raw
  dynOuterDFCompiled_B_cka_sharp dynOuterDFCompiled_B_cka_u_sharp dynOuterDFCompiled_B_fs_sharp
  dynOuterDFCompiled_B_fs_u_sharp dynOuterDFCompiled_B_prng_sharp dynOuterDFCompiled_B_prng_u_sharp
  dynOuterDFCompiled_challSimDF_sharp dynSessionRAMRedsTight_simDeliverForge_raw
  dynSessionRAMRedsTight_simFig8_raw)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (relocTightPolicy
  sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceS2 (dynFsCompiledReds_tight36
  fs_multiRed_raw fs_prgRed_raw)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesCore (CodecCodeNoQHM ExtNoQHM
  QueryCodeQHLe SampNoQHM ckaSessQueryCode_opCap_qhLe codecCodeNoQHM_dynFig8SmCodecCode
  codecCodeNoQHM_dynFig8SmDFCodecCode codecCodeNoQHM_dynFsPubCC codecCodeNoQHM_dynFsSlotCC
  codecCodeNoQHM_dynSessPhaseCodecCode codecCodeNoQHM_flatPtCodecCode
  codecCodeNoQHM_sessGameCodecCode compileRed2B_sites_gen compileRedB_sites_gen
  dfSessQueryCodeAll_opCap_qhLe dfSessQueryCode_opCap_qhLe extNoQHM_fsEMF extNoQHM_fsEMF0
  extNoQHM_hop2ExtCode extNoQHM_sessPureExtCode extNoQHM_sessSpqrExtCode
  extNoQHM_spkSessPureExtCode f8SessQueryCodeAll_opCap_qhLe f8SessQueryCode_opCap_qhLe
  fsCoinQC_qhLe fsSessQueryCode_opCap_qhLe fsaeadPubQC_qhLe noQHM_atomicSignalMsgParseTbl
  noQHM_atomicSpqrStateSplitTbl noQHM_finishPCN noQHM_fsRatchet2StageRC noQHM_handlePCN
  noQHM_initPCN prngSessQueryCode_opCap_qhLe red1RelocCap_relocTight_of_static_and_lenRatio
  red1RelocCap_relocTight_of_static_and_sites red2RelocCap_relocTight_of_static_and_lenRatio
  saltPrfQC_qhLe sampNoQHM_atomicSampCodeR sampNoQHM_fsAdvSampCode sampNoQHM_fsCoinSampCode
  sampNoQHM_preReSampAtomicSampCode sampNoQHM_sessBaseSampCode sessBasePtPrfQueryCodeTight_qhLe
  sessCoinBaseQueryCodeTight_qhLe slotOtccaQC_qhLe spkPureRestQueryCode_qhLe wireOtccaQC_qhLe)

/-! ## §1. Bundle Records & Generic Zero-AST-Walk Combinators -/

/-- Record packaging the 10 `Fig8` site-aware relocation caps of `SessRedsRelocCapsAt`. -/
structure Fig8RedsRelocCapsAt (P : StageRelocPolicy) (B : SessRelocBudget P) (qep q : ℕ)
    (F : Fig8RAMReds) : Prop where
  challSim : Red1RelocCap P B.tierXS_B B.tierXS_I F.challSim
  privRedB : ∀ i < qep + 2, Red1RelocCap P B.tierXS_B B.tierXS_I (F.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redCKAAuth tL)
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redPRNGAuth tL t)
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → Red1RelocCap P B.tierM1_B B.tierM1_I (F.redFSAuth stage la j tL t)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redCKAPriv tL i)
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redCKAPrivU tL i)
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Red1RelocCap P B.tierM1_B B.tierM1_I (F.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Red1RelocCap P B.tierM1_B B.tierM1_I (F.redFSPrivCoin i)

/-- Record packaging the 7 `OuterDF` site-aware relocation caps of `SessRedsRelocCapsAt`. -/
structure OuterDFRedsRelocCapsAt (P : StageRelocPolicy) (B : SessRelocBudget P) (qep q : ℕ)
    (D : SessionRAMReds) : Prop where
  challSimDF : Red1RelocCap P B.tierXS_B B.tierXS_I D.challSimDF
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_cka tL t)
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_prng tL t)
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1RelocCap P B.tierM2_B B.tierM2_I (D.B_fs stage la j tL t)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_cka_u tL par)
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (D.B_prng_u tL par t)
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j < q → Red1RelocCap P B.tierL_B B.tierL_I (D.B_fs_u stage la j tL par t)

section Combinators

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  {capB capI b l L_min : ℕ}

private theorem reloc1_of_nativeRC (B w : ℕ) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} (hqc : QueryCodeQHLe L_min qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out) {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB HB dst xI xS xF : ℕ)
    (hSt : Red1StaticCap b l
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)))
    (hLpos : 0 < L_min) (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)) := by
  have hSites := compileRedB_sites_gen B w hE hsc hqc R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _) (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_lenRatio hSt hLpos hSites.2.2 hSites.2.1 hbCap hFit

private theorem reloc1_of_nativeRC_sites {qS : ℕ} (B w : ℕ) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} (hqc : QueryCodeQHLe L_min qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out) {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB HB dst xI xS xF : ℕ)
    (hSt : Red1StaticCap b l
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)))
    (hQ : compQueries R.init + compQueries R.handle + compQueries R.finish ≤ qS)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * qS + 1409 * (qS + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)) := by
  have hSites := compileRedB_sites_gen B w hE hsc hqc R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _) (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_sites hSt (hSites.1.trans hQ)
    (hSites.2.1.trans (Nat.add_le_add_right (hSites.1.trans hQ) 3)) hbCap hFit

private theorem red2Coin33_of_tight36 {T : MainSecurity.TwoStageRAMTransducer}
    (hSt : Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L T) :
    Red2CoinCap sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.coin2_S_I T := by
  have h1 := hSt.1; have h2 := hSt.2
  dsimp only [SessChainBudget.tight36] at h1 h2
  dsimp only [Red2CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33]
  exact ⟨by omega, by omega⟩

end Combinators

/-! ## §2. Base `17 / 34` Reductions (SPK `4`, FS `9`, Sim `2`, Epoch0 `2`) -/

section Base17

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]

local notation "B33" => sessRelocBudget_tight33
local notation "R1R" => Red1RelocCap relocTightPolicy
local notation "R2R" => Red2RelocCap relocTightPolicy

omit [DecidableEq Pt] in
private theorem reloc2_of_fsRatchet {w n q capB capI b l L_min : ℕ} {C : Crypto}
    {encT : Pt → PublicKey} (hw0 : 0 < w)
    {ι : Type} {T : OracleSpec ι} {I : Iface (ReductionDsl.atomicSig ℓ Pt) T}
    {rIn : Ty (ReductionDsl.atomicSig ℓ Pt)} (hrIn : rIn.NoTbl)
    {E : ExtCode (ReductionDsl.atomicFsOps ℓ Pt C encT)} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} (hqc : QueryCodeQHLe L_min qc)
    (R : ReductionDsl.TwoStageCostedReduction (ReductionDsl.atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (ReductionDsl.fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hSt : Red2StaticCap b l
      (Computational.Proofs.WordRAM.Compile.CompileSim2.compileRed2B 35 w E
        (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (Computational.Proofs.WordRAM.Session.FsCodeDefs.fsRatchet2StageRC rIn hrIn w hw0 n q E
          (asmExtCodeC sc qc concreteCompMapCfmCode) R)))
    (hLpos : 0 < L_min) (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 6) + 245036 ≤ capI) :
    R2R capB capI
      (Computational.Proofs.WordRAM.Compile.CompileSim2.compileRed2B 35 w E
        (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (Computational.Proofs.WordRAM.Session.FsCodeDefs.fsRatchet2StageRC rIn hrIn w hw0 n q E
          (asmExtCodeC sc qc concreteCompMapCfmCode) R)) := by
  have hrc := noQHM_fsRatchet2StageRC (C := C) (encT := encT) rIn hrIn w hw0 n q E
    (asmExtCodeC sc qc concreteCompMapCfmCode) R
  have hSi := compileRed2B_sites_gen 35 w hE hsc hqc R _
    hrc.1 hrc.2.1 hrc.2.2.1 hrc.2.2.2.1 hrc.2.2.2.2.1 hrc.2.2.2.2.2
  exact red2RelocCap_relocTight_of_static_and_lenRatio hSt hLpos hSi.2.2 hSi.2.1 hbCap hFit

/-- **FS 2/9 (`prgRedZero m`):** `Red2CoinCap tierS_B coin2_S_I`. -/
theorem fs_prgRedZero_coin33 (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w)
    (n qep q : ℕ) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap (B33).tierS_B (B33).coin2_S_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) :=
  red2Coin33_of_tight36 ((dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.1 m hm)

/-- **FS 8/9 (`prgRedAuth m`):** `Red2CoinCap tierS_B coin2_S_I`. -/
theorem fs_prgRedAuth_coin33 (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w)
    (n qep q : ℕ) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap (B33).tierS_B (B33).coin2_S_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) :=
  red2Coin33_of_tight36
    ((dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.2.2.2.1 m hm)

private theorem spk_base4_reloc33 [SampleableType Pt] {w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    let S := dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    R1R (B33).tierM1_B (B33).tierM1_I S.spkLeakRed ∧
    R1R (B33).tierXS_B (B33).tierXS_I S.spkLeakRedU ∧
    (∀ j < spkSwapHybridCount, R1R (B33).tierM2_B (B33).tierM2_I (S.hop2PrgRedK j)) ∧
    (∀ j < spkSwapHybridCount, R1R (B33).tierM2_B (B33).tierM2_I (S.hop2PrfRedK j)) := by
  have hCC := fun FB tD tS => codecCodeNoQHM_sessGameCodecCode ℓ Pt FB w hw0 tD tS
  have hE2 := extNoQHM_hop2ExtCode ℓ Pt C K Dh encPt encT decT lam w
  refine ⟨?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hSt := spkLeakRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
    dsimp only [dynSpkCompiledRedsTight, compileSessBaseAdv, mkSpkSessBaseParamsTight] at hSt ⊢
    exact reloc1_of_nativeRC 35 w
      (extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w (noQHM_atomicSpqrStateSplitTbl ℓ Pt w))
      (sampNoQHM_preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0)
      _ (hCC _ _ _) _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)
  · have hSt := spkLeakRedU_tight36 (n := n) (qep := qep) (q := q) hWin hℓ hPt C K Dh encPt encT
      decT lam hw0
    dsimp only [dynSpkCompiledRedsTight, compilePureRestAdv, spkLeakRedUParams] at hSt ⊢
    rw [liftRestRed_spkLeakU_eq] at hSt ⊢
    exact reloc1_of_nativeRC_sites (qS := 1) 35 w
      (extNoQHM_spkSessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (sampNoQHM_preReSampAtomicSampCode rfl w hw0)
      (spkPureRestQueryCode_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0 _)
      _ (codecCodeNoQHM_flatPtCodecCode ℓ Pt w hw0 _ _)
      _ _ _ _ _ _ hSt le_rfl (by decide) (by decide)
  · have hSt := hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
    dsimp only [dynSpkCompiledRedsTight, dynHop2CoinParamsTight] at hSt ⊢
    rw [compileSessCoinBase_hop2_eq hw0 _, reSampEC_sessCoinBase_eq w hw0 _] at hSt ⊢
    let qc0 := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
    have hqc : QueryCodeQHLe 114
        (I := reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
        { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } :=
      fun g offs dst o =>
        sessCoinBaseQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0 g offs dst o
    exact reloc1_of_nativeRC 35 w hE2 (sampNoQHM_atomicSampCodeR w hw0 rfl) hqc _ (hCC _ _ _)
      _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)
  · have hSt := hop2PrfRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
    dsimp only [dynSpkCompiledRedsTight, dynHop2PtPrfParamsTight] at hSt ⊢
    rw [compileSessBaseAdv_hop2_eq hw0 _, reSampEC_sessBase_eq w hw0 _] at hSt ⊢
    let qc0 := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
    have hqc : QueryCodeQHLe 116
        (I := reSampI _ (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0))
        { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } :=
      fun g offs dst o =>
        sessBasePtPrfQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0 g offs dst o
    exact reloc1_of_nativeRC 35 w hE2 (sampNoQHM_atomicSampCodeR w hw0 rfl) hqc _ (hCC _ _ _)
      _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

local macro "fs_r1_close" w:ident "," st:term "," hE:term "," sc:term "," qc:term "," cc:term : tactic =>
  `(tactic| (
    have hSt := $st
    dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile] at hSt ⊢
    exact reloc1_of_nativeRC 35 $w $hE $sc $qc _ $cc _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)))

local macro "fs_r2_close" hw0:ident "," st:term "," dfn:ident "," hE:term "," sc:term "," qc:term : tactic =>
  `(tactic| (
    have hSt := $st
    dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, $dfn:ident] at hSt ⊢
    exact reloc2_of_fsRatchet $hw0 _ $hE $sc $qc _ hSt (by decide) (by decide) (by decide)))

private theorem fs_base9_allReloc33 (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w)
    (n qep q : ℕ) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    R1R (B33).tierXS_B (B33).tierXS_I F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), R2R (B33).tierS_B (B33).tierS_I (F.prgRedZero m)) ∧
    (∀ la : Bool, R2R (B33).tierS_B (B33).tierS_I (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), R1R (B33).tierXS_B (B33).tierXS_I (F.slotSaltRed m)) ∧
    R1R (B33).tierXS_B (B33).tierXS_I F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), R1R (B33).tierXS_B (B33).tierXS_I (F.slotWireRed m)) ∧
    R1R (B33).tierXS_B (B33).tierXS_I F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), R2R (B33).tierS_B (B33).tierS_I (F.prgRedAuth m)) ∧
    (∀ la : Bool, R2R (B33).tierS_B (B33).tierS_I (F.multiRedAuth la)) := by
  have hFs := dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt
  have hE := extNoQHM_fsEMF ℓ Pt C encT w (noQHM_atomicSignalMsgParseTbl ℓ Pt w)
  have hE0 := extNoQHM_fsEMF0 ℓ Pt C encT w
  have hSlotCC := codecCodeNoQHM_dynFsSlotCC ℓ Pt w hw0 n q
  have hQcS := slotOtccaQC_qhLe ℓ Pt C encT w hw0 n
  have hScC := sampNoQHM_fsCoinSampCode ℓ Pt C encT w hw0
  have hQcC := fsCoinQC_qhLe ℓ Pt C encT w hw0 n
  refine ⟨?_, fun m hm => ?_, fun la => ?_, fun m hm => ?_, ?_, fun m hm => ?_, ?_,
    fun m hm => ?_, fun la => ?_⟩
  · fs_r1_close w, hFs.1, hE, (sampNoQHM_fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0 rfl),
      (fsaeadPubQC_qhLe ℓ Pt C encT w hw0 n q), (codecCodeNoQHM_dynFsPubCC ℓ Pt w hw0 n q)
  · fs_r2_close hw0, (fs_prgRed_raw C encT w hw0 n qep q hWin hℓ hW hPt m hm).1,
      FsCoin2CodeR.compile, hE, hScC, hQcC
  · fs_r2_close hw0, (fs_multiRed_raw C encT w hw0 n qep q hWin hℓ hW hPt la).1,
      FsAdv2Code.compile, hE, (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl), hQcS
  · fs_r1_close w, (hFs.2.2.2.1 m hm), hE,
      (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl), hQcS, hSlotCC
  · fs_r1_close w, hFs.2.2.2.2.1, hE,
      (sampNoQHM_fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0 rfl),
      (saltPrfQC_qhLe ℓ Pt C encT w hw0 n), hSlotCC
  · fs_r1_close w, (hFs.2.2.2.2.2.1 m hm), hE,
      (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl), hQcS, hSlotCC
  · fs_r1_close w, hFs.2.2.2.2.2.2.1, hE0,
      (sampNoQHM_fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0 rfl),
      (wireOtccaQC_qhLe ℓ Pt C encT w hw0 n), hSlotCC
  · fs_r2_close hw0, (fs_prgRed_raw C encT w hw0 n qep q hWin hℓ hW hPt m hm).2,
      FsCoin2CodeR.compile, hE, hScC, hQcC
  · fs_r2_close hw0, (fs_multiRed_raw C encT w hw0 n qep q hWin hℓ hW hPt la).2,
      FsAdv2Code.compile, hE, (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl), hQcS

private theorem sim_base2_reloc33 [Inhabited Pt] [SampleableType Pt] {w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    R1R (B33).tierM1_B (B33).tierM1_I D.simFig8 ∧
    R1R (B33).tierM1_B (B33).tierM1_I D.simDeliverForge := by
  have hE := extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w
    (noQHM_atomicSpqrStateSplitTbl ℓ Pt w)
  have hCC := codecCodeNoQHM_dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0
  refine ⟨?_, ?_⟩
  · have hSt := dynSessionRAMRedsTight_simFig8_raw hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8
    dsimp only [dynSessionRAMRedsTight, dynOuterDFCompiled, compileDynOuterSessRed, compileSessAdv,
      mkDynOuterSessRedParams, sessBaseExtCodeC] at hSt ⊢
    exact reloc1_of_nativeRC 35 w hE (sampNoQHM_sessBaseSampCode w hw0)
      (f8SessQueryCodeAll_opCap_qhLe hw0 _ _ _) _ (hCC _ _ _) _ _ _ _ _ _ hSt
      (by decide) (by decide) (by decide)
  · have hSt := dynSessionRAMRedsTight_simDeliverForge_raw hWin hℓ hW hPt C K Dh encPt encT decT
      lam hw0 hop2PrgParams hop2PrfParams xSFig8
    dsimp only [dynSessionRAMRedsTight, dynOuterDFCompiled, compileDynOuterSessRed, compileSessAdv,
      mkDynOuterSessRedParams, sessBaseExtCodeC] at hSt ⊢
    exact reloc1_of_nativeRC 35 w hE (sampNoQHM_sessBaseSampCode w hw0)
      (dfSessQueryCodeAll_opCap_qhLe hw0 _ _ _) _ (hCC _ _ _) _ _ _ _ _ _ hSt
      (by decide) (by decide) (by decide)

section Base17Exports
variable [Inhabited Pt] [SampleableType Pt] {w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)
include hWin hW hℓ hPt C K Dh encPt encT decT lam hw0

abbrev Base17Pred (rPrg : MainSecurity.TwoStageRAMTransducer → Prop)
    (rEp : MainSecurity.OracleRAMTransducer → Prop) (q : ℕ) (D : SessionRAMReds) : Prop :=
  R1R (B33).tierM1_B (B33).tierM1_I D.spk.spkLeakRed ∧
  R1R (B33).tierXS_B (B33).tierXS_I D.spk.spkLeakRedU ∧
  (∀ j < spkSwapHybridCount, R1R (B33).tierM2_B (B33).tierM2_I (D.spk.hop2PrgRedK j)) ∧
  (∀ j < spkSwapHybridCount, R1R (B33).tierM2_B (B33).tierM2_I (D.spk.hop2PrfRedK j)) ∧
  R1R (B33).tierXS_B (B33).tierXS_I D.fs.pubRed ∧
  (∀ m < 2 * (fsQ q + maxForwardJumps + 2), rPrg (D.fs.prgRedZero m)) ∧
  (∀ la : Bool, R2R (B33).tierS_B (B33).tierS_I (D.fs.multiRed la)) ∧
  (∀ m < 2 * (fsQ q + maxForwardJumps + 2), R1R (B33).tierXS_B (B33).tierXS_I (D.fs.slotSaltRed m)) ∧
  R1R (B33).tierXS_B (B33).tierXS_I D.fs.lSaltRed ∧
  (∀ m < 2 * (fsQ q + maxForwardJumps + 2), R1R (B33).tierXS_B (B33).tierXS_I (D.fs.slotWireRed m)) ∧
  R1R (B33).tierXS_B (B33).tierXS_I D.fs.lWireRed ∧
  (∀ m < 2 * (fsQ q + maxForwardJumps + 2), rPrg (D.fs.prgRedAuth m)) ∧
  (∀ la : Bool, R2R (B33).tierS_B (B33).tierS_I (D.fs.multiRedAuth la)) ∧
  R1R (B33).tierM1_B (B33).tierM1_I D.simFig8 ∧
  R1R (B33).tierM1_B (B33).tierM1_I D.simDeliverForge ∧
  rEp D.epoch0Red ∧ rEp D.uniformStartRed

/-- **Unified `17 / 34` base bundle at `sessRelocBudget_tight33`** (matching `SessRedsRelocCapsAt`). -/
theorem dynSessionBase17_tight33 :
    Base17Pred (Red2CoinCap (B33).tierS_B (B33).coin2_S_I) (Red1CoinCap (B33).tierM1_B (B33).coin1_M1_I) q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q) := by
  have hS := spk_base4_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  have hF := fs_base9_allReloc33 C encT w hw0 n qep q hWin hℓ hW hPt
  have hSim := sim_base2_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
    hF.1, fun m hm => fs_prgRedZero_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
    hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
    fun m hm => fs_prgRedAuth_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
    hF.2.2.2.2.2.2.2.2, hSim.1, hSim.2,
    epoch0Red_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    uniformStartRed_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0⟩

/-- **All-`RelocTight` `17 / 34` base bundle at `sessRelocBudget_tight33`**. -/
theorem dynSessionBase17_allReloc33 :
    Base17Pred (R2R (B33).tierS_B (B33).tierS_I) (R1R (B33).tierM1_B (B33).tierM1_I) q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q) := by
  have hS := spk_base4_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  have hF := fs_base9_allReloc33 C encT w hw0 n qep q hWin hℓ hW hPt
  have hSim := sim_base2_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
    hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2, hSim.1, hSim.2,
    epoch0Red_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    uniformStartRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0⟩

end Base17Exports
end Base17

/-! ## §3. Zero-AST-Walk `10 / 10` `Fig8` & `7 / 7` `OuterDF` Bundles -/

section Fig8AndOuterDF

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
  (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

omit hWin hℓ hW hPt in
private theorem fig8_reloc33_of_raw {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] {capB capI b l : ℕ}
    {I : Iface (ReductionDsl.atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    {qc : QueryCode (Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseIface ℓ Pt W C K Dh
      encPt encT decT lam I)} (hqc : QueryCodeQHLe 110 qc)
    {R₀ : CostedReduction (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp I)
      (CryptoVerification.E2E.RAM.Fig8G Pt ℓ) (ReductionDsl.fig8SmCodec ℓ Pt)
      (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit) .unit .bool .bool} {xS : ℕ}
    (hSt : Red1StaticCap b l (compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ xS))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / 110) + 1409 * (l / 110 + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ xS) := by
  dsimp only [compileDynFig8Red, compileFig8Adv, compileSessAdv, mkDynFig8RedParams,
    mkSessRedParams, sessBaseExtCodeC] at hSt ⊢
  exact reloc1_of_nativeRC 35 w (extNoQHM_sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (sampNoQHM_sessBaseSampCode w hw0) hqc _ (codecCodeNoQHM_dynFig8SmCodecCode w hw0 _ _)
    _ _ _ _ _ _ hSt (by decide) hbCap hFit

omit hWin hℓ hW hPt in
private theorem odf_reloc33_of_raw {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] {capB capI b l : ℕ}
    {I : Iface (ReductionDsl.atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    {qc : QueryCode (Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseIface ℓ Pt W C K Dh
      encPt encT decT lam I)} (hqc : QueryCodeQHLe 110 qc)
    {R₀ : CostedReduction (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp I)
      (CryptoVerification.E2E.RAM.Fig8DFG Pt ℓ) (ReductionDsl.fig8SmCodecDF ℓ Pt)
      (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit) .unit .bool .bool}
    (hSt : Red1StaticCap b l (compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀))
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / 110) + 1409 * (l / 110 + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀) := by
  dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams,
    mkSessRedParams, sessBaseExtCodeC] at hSt ⊢
  exact reloc1_of_nativeRC 35 w (extNoQHM_sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (sampNoQHM_sessBaseSampCode w hw0) hqc _ (codecCodeNoQHM_dynFig8SmDFCodecCode w hw0 _ _)
    _ _ _ _ _ _ hSt (by decide) hbCap hFit

include hWin hℓ hW hPt

/-- **Complete `10 / 10` zero-AST-walk `2 ^ 33` relocation caps for `dynFig8CompiledReds`**. -/
theorem dynFig8CompiledReds_tight33 (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q xS) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hRaw := dynFig8CompiledReds_raw hWin hℓ hW hPt C K Dh encPt encT decT lam xS
  have hqF8 : QueryCodeQHLe 110 (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) :=
    f8SessQueryCode_opCap_qhLe hw0 _ _ _
  have hqCka : QueryCodeQHLe 110 (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) :=
    letI : Inhabited Pt := ⟨0⟩; ckaSessQueryCode_opCap_qhLe hw0 _ _
  have hqPrng : QueryCodeQHLe 110 (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) :=
    prngSessQueryCode_opCap_qhLe hw0 _ _
  have hqFs : QueryCodeQHLe 110 (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) :=
    fsSessQueryCode_opCap_qhLe hw0 _ _ _
  exact
    { challSim := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqF8 hRaw.challSim (by decide) (by decide)
      privRedB i hi := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqF8 (hRaw.privRedB i hi) (by decide) (by decide)
      redCKAAuth tL htL := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqCka (hRaw.redCKAAuth tL htL) (by decide) (by decide)
      redPRNGAuth tL t htL ht := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqPrng (hRaw.redPRNGAuth tL t htL ht) (by decide) (by decide)
      redFSAuth st la j tL t htL ht hj := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqFs (hRaw.redFSAuth st la j tL t htL ht hj) (by decide) (by decide)
      redCKAPriv tL i hi htL := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqCka (hRaw.redCKAPriv tL i hi htL) (by decide) (by decide)
      redCKAPrivU tL i hi htL := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqCka (hRaw.redCKAPrivU tL i hi htL) (by decide) (by decide)
      redPRNGPriv tL i hi htL := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqPrng (hRaw.redPRNGPriv tL i hi htL) (by decide) (by decide)
      redFSPriv i hi := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqFs (hRaw.redFSPriv i hi) (by decide) (by decide)
      redFSPrivCoin i hi := fig8_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqFs (hRaw.redFSPrivCoin i hi) (by decide) (by decide) }

/-- **Complete `7 / 7` zero-AST-walk `2 ^ 33` relocation caps for `OuterDF`** on
`dynSessionRAMRedsTight`. -/
theorem dynOuterDFReds_tight33 (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    OuterDFRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q
        hop2PrgParams hop2PrfParams xSFig8) := by
  have hqDF := dfSessQueryCode_opCap_qhLe (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (sessOpAnsCap ℓ)
    (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n_red)
    Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.fig8CapNat
  have hqCka := ckaSessQueryCode_opCap_qhLe (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  have hqPrng := prngSessQueryCode_opCap_qhLe (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  have hqFs := fsSessQueryCode_opCap_qhLe (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 (sessOpAnsCap ℓ)
    (Computational.Proofs.WordRAM.Session.LinkSlices.fsAnsCap ℓ q n_red)
    Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.fsCapNat
  exact
    { challSimDF := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqDF (dynOuterDFCompiled_challSimDF_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0) (by decide) (by decide)
      B_cka tL t ht htL := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqCka (dynOuterDFCompiled_B_cka_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL t ht htL) (by decide) (by decide)
      B_prng tL t ht htL := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqPrng (dynOuterDFCompiled_B_prng_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL t ht htL) (by decide) (by decide)
      B_fs st la j tL t hj ht htL := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqFs (dynOuterDFCompiled_B_fs_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 st la j hj tL t ht htL) (by decide) (by decide)
      B_cka_u tL par htL := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqCka (dynOuterDFCompiled_B_cka_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL par htL) (by decide) (by decide)
      B_prng_u tL par t htL ht := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqPrng (dynOuterDFCompiled_B_prng_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 tL par t htL ht) (by decide) (by decide)
      B_fs_u st la j tL par t htL ht hj := odf_reloc33_of_raw C K Dh encPt encT decT lam hw0 hqFs (dynOuterDFCompiled_B_fs_u_sharp hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 st la j tL par t htL ht hj) (by decide) (by decide) }

end Fig8AndOuterDF

end Computational.Proofs.WordRAM.Session.DynSpkRegimeSites
