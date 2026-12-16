/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn appears in public #67 closer signatures
public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink -- proof-setup: allow-public-import PrefixSessMPrimRAMWithinSlack and SessionPrefixChainInLeafClassesSlack appear in public #67 closer signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessionPrefixChainInLeafClasses appears in public #67 closer signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChainTight -- proof-setup: allow-public-import DynSessionChainTightInLeafClasses and PrefixSessionChainEnvPkg appear in public #61/#67 closer signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs and sessAllPrimCap appear in public #22 theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynSessionRAMFamilyTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in public #22/#61/#67 signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public #22/#67 theorem signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import SessionRAMLinkWAbs appears in public #67 closer signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr -- proof-setup: allow-public-import Classes and WFits appear in public #67 closer signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.AbstractBridge
import Computational.Proofs.WordRAM.Session.BankedRegimeS1Close
import Computational.Proofs.WordRAM.Session.BankedRegimeS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedRegimeS4Close
import Computational.Proofs.WordRAM.Session.BankedRegimeStage34Sess
import Computational.Proofs.WordRAM.Session.BankedSessionChainGuard
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1LSalt
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PubWire
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap

/-!
# Unconditional 34-Reduction Banked Session Phase Specs & `#61` / `#67` Closers (`BankedSessionSpecsAll`)

**Not trusted.** Master assembly closing Leaf **`#22` (`SESS-REDS-specs`)** across all **34**
dynamic Word-RAM reductions of `dynSessionRAMRedsTight` (`s1` 6 + `s2` 9 + `s3` 10 + `s4` 9) with
**`0` open hypothesis bundles**, **`0` epoch-width binders**, and **`0` wire-cap ceilings**, plus
unconditional **`#61` (`SessionSecureAbstract ℓ`)** and **`#67` (`SessionPrefixChainInLeafClasses` /
`hSessFam`)** closers and closed `0`-binder Regime A/B witnesses:

1. **`dynSessionRAMRedsTight_phaseSpecs_closed{,_at,_ans}` (`§1`)** (with drop-in aliases
   `dynSessionRAMRedsTight_phaseSpecs` and `bankedSessionSpecsAll`):
   * Proves `SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight` at `primImpl = (SessPrimArgs.mk C K
     Dh encPt encT decT 0).impl`, `nAns_sess = sessionGameAnsBound ℓ qep 0` (`= sessionAnsSlack ℓ
     qep`), and `bPrim = fun pq => sessAllPrimCap ℓ pq.1` (plus arbitrary `nAns_sess ≥
     sessionGameAnsBound ℓ qep 0` via `sessionRedsPhaseSpecs_mono_ansSess`).
2. **Unconditional `#61 SESS-CHAIN-1` Closers (`§2`)**:
   * `dynSessionChainTight_closed` (`DynSessionChainTightInLeafClasses sessionAdviceBudget ℓ`) and
     `sessionSecureAbstract_closed : SessionSecureAbstract (Pt := Pt) ℓ` with **`0` residual
     hypotheses**.
3. **`#67 COMP-SESS-1` Prefix-Chain Phase-Specs & `hSessFam` Closers (`§3`)**:
   * `ramWidthOK_sessionRAMTimeMax_io_of_timeH`, `dynSessionRAMRedsTight_prefixPhaseSpecs_zero`
     (bridging `q ≤ qInst` and `nIO = sessionIOBound ℓ qep n`),
     `sessionPrefixChainInLeafClasses{,Slack}_closed_of_env`, and `hSessFam_closed_of_env`.
4. **Closed `0`-Binder `BitVec 256` & Ground `X25519Pt` (`cliSessPrimsA 999999`) Regime A & B
   Witnesses (`§4`)**.

LEAVES: `#22` (`SESS-REDS-specs`), `#61` (`SESS-CHAIN-1`).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (Bytes SessAdv)
open CryptoVerification.E2E.Abstract (ModelPrimBundle
  SessionGroupAndKemOK SessionSecureAbstract SessionSecureAbstractAt cliSessPrimsA
  fsRatchetCostBudgetA
  ratchetCostBudgetA ratchetFsAdapterBudgetA sessGameAnsBudget sessionAdviceBudget sessionAnsSlack
  sessionCostSum sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax
  sessionTimeH spkHopBudgetA spkLeakRedUBudgetA)
open CryptoVerification.E2E.RAM (PrefixCtx PtPrfG SessPrimArgs SessionRAMFamily sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (PrefixSessMPrimRAMWithinSlack
  SessionPrefixChainInLeafClassesSlack)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (PrefixSessMPrimRAMWithin
  SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ramTime_mono ramWidthOK_mono)
open Computational.Proofs.WordRAM.Session.AbstractBridge (ramWidthOK_sessionRAMTimeMax_of_timeH)
open Computational.Proofs.WordRAM.Session.BankedRegimeS1Close
  (dynEpoch0Red_s1Spec_closed_budget dynHop2PrfRedK_s1Spec_closed_budget
   dynHop2PrgRedK_s1Spec_closed_budget dynSessionRAMRedsTight_s1PhaseSpecs_closed_at
   dynSpkLeakRed_s1Spec_closed_budget dynUniformStartRed_s1Spec_closed_budget)
open Computational.Proofs.WordRAM.Session.BankedRegimeS2TwoStage
  (s2TwoStage_multiRedAuth_closed s2TwoStage_multiRed_closed
   s2TwoStage_prgRedAuth_closed s2TwoStage_prgRedZero_closed)
open Computational.Proofs.WordRAM.Session.BankedRegimeS4Close
  (dynOuterDF_phaseSpecs_closed dynSessionRAMRedsTight_fig8_phaseSpecs)
open Computational.Proofs.WordRAM.Session.BankedRegimeStage34Sess
  (dynSimDeliverForge_sessAdv1Spec_closed_budget
   dynSimDeliverForge_sessAdv1Spec_closed_of_slack_at
   dynSimFig8_sessAdv1Spec_closed_budget dynSimFig8_sessAdv1Spec_closed_of_slack_at)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (SessEntryPhaseSpecsAt)
open Computational.Proofs.WordRAM.Session.BankedSessionChainGuard (primCapGuard_of_fixed_width)
open Computational.Proofs.WordRAM.Session.BankedSessionChainTight (DynSessionChainTightInLeafClasses
  PrefixSessionChainEnvPkg dynSessionChainTight_of_phaseSpecs_zero
  sessionPrefixChainInLeafClassesSlack_tight_of_env_and_phaseSpecs
  sessionPrefixChainInLeafClasses_tight_of_env_and_phaseSpecs sessionRedsPhaseSpecs_mono_ansSess)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (sessAllPrimCap_le_spkOpCapTight)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessionRedsPhaseSpecs sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1LSalt
  (dynFsLSaltRed_sessAdv1Spec)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PubWire
  (dynSessionRAMRedsTight_lWireRed_sessAdv1Spec dynSessionRAMRedsTight_pubRed_sessAdv1Spec)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW
  (dynFsSlotSaltRed_sessAdv1Spec dynFsSlotWireRed_sessAdv1Spec)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed (hSessFam_of_tightPrefixChain
  sessionSecureAbstract_of_tightDynChain)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMFamilyTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll

/-! ## §1. Master 34-Field `SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight` -/

private theorem sessAllPrimCap_eq_phaseQ (ℓ : ℕ) (o : SessionPrim.SessOp) :
    sessAllPrimCap ℓ o =
      Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ.sessAllPrimCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;> first | (cases o <;> rfl) | rfl

private theorem sessAllPrimCap_eq_alt (ℓ : ℕ) (o : SessionPrim.SessOp) :
    sessAllPrimCap ℓ o =
      Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;> first | (cases o <;> rfl) | rfl

private theorem fun_sessAllPrimCap_eq_alt (ℓ : ℕ) {Pt : Type} :
    (fun pq : (sessPrimSpec ℓ Pt).Domain =>
      Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1) =
    (fun pq : (sessPrimSpec ℓ Pt).Domain => sessAllPrimCap ℓ pq.1) :=
  funext fun pq => (sessAllPrimCap_eq_alt ℓ pq.1).symm

/-- **Parameterized 34-field `SessionRedsPhaseSpecs` closer on `dynSessionRAMRedsTight`**
at `lam = 0`, `nAns_sess = sessionGameAnsBound ℓ qep 0`, and `bPrim = fun pq => sessAllPrimCap ℓ pq.1`
(`0` epoch-width binders, `0` wire-cap ceilings, `0` open hypothesis bundles). -/
theorem dynSessionRAMRedsTight_phaseSpecs_closed_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT 0).impl := by rfl) :
    let hop2PrgParams := dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w
      (pos_of_ramWordWindow hWin) n_red qep q
    let hop2PrfParams := dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w
      (pos_of_ramWordWindow hWin) n_red qep q
    let xSFig8 := dynFig8XS ℓ n_red q
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n_red qep q hop2PrgParams hop2PrfParams xSFig8)
      (sessionGameAnsBound ℓ qep 0)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hop2PrgParams hop2PrfParams xSFig8
  have hS1 := dynSessionRAMRedsTight_s1PhaseSpecs_closed_at hLaw hPtF hWin hℓ le_rfl hq32 hWRAM
    primImpl C K Dh encPt encT decT 0 (fun pq => sessAllPrimCap ℓ pq.1)
    (fun pq => (sessAllPrimCap_eq_alt ℓ pq.1).symm.le)
    (fun pq => (sessAllPrimCap_eq_phaseQ ℓ pq.1).le.trans (sessAllPrimCap_le_spkOpCapTight ℓ pq.1))
  have hS3 := dynSessionRAMRedsTight_fig8_phaseSpecs hWin hℓ hq32 hWRAM hLaw hPtF
    C K Dh encPt encT decT 0 hPrim hop2PrgParams hop2PrfParams
  have hS4DF := dynOuterDF_phaseSpecs_closed hWin hℓ hq32 hWRAM hLaw hPtF C K Dh encPt encT decT 0
    hPrim hop2PrgParams hop2PrfParams xSFig8
  have hEqCap := fun_sessAllPrimCap_eq_alt (Pt := Pt) ℓ
  exact
    { spkLeakRed := hS1.spkLeakRed
      spkLeakRedU := hS1.spkLeakRedU
      hop2PrgRedK := hS1.hop2PrgRedK
      hop2PrfRedK := hS1.hop2PrfRedK
      challSim := hS3.challSim
      privRedB := hS3.privRedB
      redCKAAuth := hS3.redCKAAuth
      redPRNGAuth := hS3.redPRNGAuth
      redFSAuth := hS3.redFSAuth
      redCKAPriv := hS3.redCKAPriv
      redCKAPrivU := hS3.redCKAPrivU
      redPRNGPriv := hS3.redPRNGPriv
      redFSPriv := hS3.redFSPriv
      redFSPrivCoin := hS3.redFSPrivCoin
      pubRed := dynSessionRAMRedsTight_pubRed_sessAdv1Spec hWin hLaw hPtF hℓ hq32 hWRAM
        C K Dh encPt encT decT 0 primImpl hop2PrgParams hop2PrfParams xSFig8
      prgRedZero := fun m hm => s2TwoStage_prgRedZero_closed hWin hLaw hPtF hℓ hq32 hWRAM C encT hm
      multiRed := fun la => s2TwoStage_multiRed_closed hWin hLaw hPtF hℓ hq32 hWRAM C encT primImpl la
      slotSaltRed := fun m hm => dynFsSlotSaltRed_sessAdv1Spec hWin hLaw hPtF hnMin hℓ hq32 hWRAM
        C K Dh encPt encT decT 0 primImpl hop2PrgParams hop2PrfParams xSFig8 m hm
      lSaltRed := dynFsLSaltRed_sessAdv1Spec hWin hLaw hPtF hnMin hℓ hq32 hWRAM
        C K Dh encPt encT decT 0 primImpl hop2PrgParams hop2PrfParams xSFig8
      slotWireRed := fun m hm => dynFsSlotWireRed_sessAdv1Spec hWin hLaw hPtF hnMin hℓ hq32 hWRAM
        C K Dh encPt encT decT 0 primImpl hop2PrgParams hop2PrfParams xSFig8 m hm
      lWireRed := dynSessionRAMRedsTight_lWireRed_sessAdv1Spec hWin hLaw hPtF hℓ hq32 hWRAM
        C K Dh encPt encT decT 0 primImpl hop2PrgParams hop2PrfParams xSFig8
      prgRedAuth := fun m hm => s2TwoStage_prgRedAuth_closed hWin hLaw hPtF hℓ hq32 hWRAM C encT hm
      multiRedAuth := fun la => s2TwoStage_multiRedAuth_closed hWin hLaw hPtF hℓ hq32 hWRAM C encT primImpl la
      simFig8 := dynSimFig8_sessAdv1Spec_closed_of_slack_at hWin hLaw hPtF hnMin hℓ hq32 hWRAM
        (sessionGameAnsBound ℓ qep 0) le_rfl C K Dh encPt encT decT 0 primImpl
        hop2PrgParams hop2PrfParams xSFig8
      simDeliverForge := dynSimDeliverForge_sessAdv1Spec_closed_of_slack_at hWin hLaw hPtF hnMin
        hℓ hq32 hWRAM (sessionGameAnsBound ℓ qep 0) le_rfl C K Dh encPt encT decT 0 primImpl
        hop2PrgParams hop2PrfParams xSFig8
      epoch0Red := hS1.epoch0Red
      uniformStartRed := hS1.uniformStartRed
      challSimDF := hEqCap ▸ hS4DF.challSimDF
      B_cka := fun tL t ht hsh => hEqCap ▸ hS4DF.B_cka tL t ht hsh
      B_prng := fun tL t ht hsh => hEqCap ▸ hS4DF.B_prng tL t ht hsh
      B_fs := fun stage la j tL t hj ht hsh => hEqCap ▸ hS4DF.B_fs stage la j tL t hj ht hsh
      B_cka_u := fun tL par htL => hEqCap ▸ hS4DF.B_cka_u tL par htL
      B_prng_u := fun tL par t htL ht => hEqCap ▸ hS4DF.B_prng_u tL par t htL ht
      B_fs_u := fun stage la j tL par t htL ht hj =>
        hEqCap ▸ hS4DF.B_fs_u stage la j tL par t htL ht hj }

/-- **Canonical zero-glue 34-field `SessionRedsPhaseSpecs` closer** matching `SessionHeadlineClosed`
(`primImpl := (SessPrimArgs.mk C K Dh encPt encT decT 0).impl`,
`nAns_sess := sessionGameAnsBound ℓ qep 0`, `bPrim := fun pq => sessAllPrimCap ℓ pq.1`). -/
theorem dynSessionRAMRedsTight_phaseSpecs_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q
      (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n_red qep q)
      (sessionGameAnsBound ℓ qep 0)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSessionRAMRedsTight_phaseSpecs_closed_at hWin hLaw hPtF hnMin hℓ hq32 hWRAM
    C K Dh encPt encT decT rfl

/-- Drop-in alias for `dynSessionRAMRedsTight_phaseSpecs_closed`. -/
alias dynSessionRAMRedsTight_phaseSpecs := dynSessionRAMRedsTight_phaseSpecs_closed

/-- Drop-in alias for `dynSessionRAMRedsTight_phaseSpecs_closed`. -/
alias bankedSessionSpecsAll := dynSessionRAMRedsTight_phaseSpecs_closed

/-- Variant lifted to any `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`. -/
theorem dynSessionRAMRedsTight_phaseSpecs_closed_ans {ℓ w n_red qep q nAns_sess : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q
      (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n_red qep q)
      nAns_sess
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  sessionRedsPhaseSpecs_mono_ansSess hnAns
    (dynSessionRAMRedsTight_phaseSpecs_closed hWin hLaw hPtF hnMin hℓ hq32 hWRAM
      C K Dh encPt encT decT)

/-- **Per-query-budget 7-field `SessEntryPhaseSpecsAt` closer on `dynSessionRAMRedsTight`**
at `ansSess = sessGameAnsBudget ℓ qep` (deliver/inject `8 * ℓ + 1024 + 2 * (log₂(qep + 1) + 1)`). -/
theorem dynSessionRAMRedsTight_entryPhaseSpecs_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    SessEntryPhaseSpecsAt ℓ Pt w n_red qep q
      (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        n_red qep q)
      (sessGameAnsBudget ℓ qep)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let primImpl := (SessPrimArgs.mk (ℓ := ℓ) C K Dh encPt encT decT 0).impl
  have hLo := fun pq : (sessPrimSpec ℓ Pt).Domain => (sessAllPrimCap_eq_alt ℓ pq.1).symm.le
  have hHi := fun pq : (sessPrimSpec ℓ Pt).Domain =>
    (sessAllPrimCap_eq_phaseQ ℓ pq.1).le.trans (sessAllPrimCap_le_spkOpCapTight ℓ pq.1)
  exact
    { spkLeakRed := dynSpkLeakRed_s1Spec_closed_budget hLaw hPtF hWin hℓ (fun _ => le_rfl)
        hq32 hWRAM primImpl C K Dh encPt encT decT 0 (fun pq => sessAllPrimCap ℓ pq.1) hLo hHi
      hop2PrgRedK := dynHop2PrgRedK_s1Spec_closed_budget hLaw hPtF hWin hℓ (fun _ => le_rfl)
        hWRAM C K Dh encPt encT decT 0 (fun pq => sessAllPrimCap ℓ pq.1) hLo hHi
      hop2PrfRedK := dynHop2PrfRedK_s1Spec_closed_budget hLaw hPtF hWin hℓ (fun _ => le_rfl)
        hWRAM primImpl C K Dh encPt encT decT 0 (fun pq => sessAllPrimCap ℓ pq.1) hLo hHi
      simFig8 := dynSimFig8_sessAdv1Spec_closed_budget hWin hLaw hPtF hnMin hℓ hq32 hWRAM
        (sessGameAnsBudget ℓ qep) (fun _ => le_rfl) C K Dh encPt encT decT 0 primImpl
      simDeliverForge := dynSimDeliverForge_sessAdv1Spec_closed_budget hWin hLaw hPtF hnMin hℓ
        hq32 hWRAM (sessGameAnsBudget ℓ qep) (fun _ => le_rfl) C K Dh encPt encT decT 0 primImpl
      epoch0Red := dynEpoch0Red_s1Spec_closed_budget hLaw hPtF hWin hℓ (fun _ => le_rfl)
        hq32 hWRAM C K Dh encPt encT decT 0 (fun pq => sessAllPrimCap ℓ pq.1) hLo hHi
      uniformStartRed := dynUniformStartRed_s1Spec_closed_budget hLaw hPtF hWin hℓ
        (fun _ => le_rfl) hq32 hWRAM C K Dh encPt encT decT 0
        (fun pq => sessAllPrimCap ℓ pq.1) hLo hHi }

/-! ## §2. Unconditional `#61 SESS-CHAIN-1` (`DynSessionChainTightInLeafClasses` & `SessionSecureAbstract ℓ`) -/

/-- **Unconditional `DynSessionChainTightInLeafClasses (2 ^ 60) ℓ`** (`0` open premises). -/
theorem dynSessionChainTight_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} :
    DynSessionChainTightInLeafClasses (Pt := Pt) (2 ^ 60) ℓ :=
  dynSessionChainTight_of_phaseSpecs_zero
    (hGuard := fun _ hPtF C K Dh encPt encT decT _ _ w _ =>
      primCapGuard_of_fixed_width ⟨C, K, Dh, encPt, encT, decT, 0⟩ w hPtF)
    (hPhaseSpecsZero := fun hLaw hPtF C K Dh encPt encT decT _ hOK _qep _q hq32
        _w _n _T_A hWin hnMin hW =>
      dynSessionRAMRedsTight_phaseSpecs_closed hWin hLaw hPtF hnMin hOK.plain_bound hq32
        (ramWidthOK_sessionRAMTimeMax_of_timeH hW) C K Dh encPt encT decT)
    (hEntrySpecs := fun hLaw hPtF C K Dh encPt encT decT _ hOK _qep _q hq32
        _w _n _T_A hWin hnMin hW =>
      dynSessionRAMRedsTight_entryPhaseSpecs_closed hWin hLaw hPtF hnMin hOK.plain_bound hq32
        (ramWidthOK_sessionRAMTimeMax_of_timeH hW) C K Dh encPt encT decT)

/-- **Unconditional `#61 SESS-CHAIN-1` Legacy Headline Theorem (`SessionSecureAbstractAt (2 ^ 60) ℓ`,
`0` premises).** -/
theorem sessionSecureAbstract_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ :=
  sessionSecureAbstract_of_tightDynChain (fun _ => dynSessionChainTight_closed)

/-- Alias for `sessionSecureAbstract_closed` at explicit `D_sess = 2 ^ 60`. -/
theorem sessionSecureAbstractAt_60_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ :=
  sessionSecureAbstract_closed ℓ

/-! ## §3. `#67 COMP-SESS-1` Prefix-Chain Phase-Specs & `hSessFam` Closers -/

private theorem sessionCostSum_mono_q {ℓ qep q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    sessionCostSum ℓ qep q₁ ≤ sessionCostSum ℓ qep q₂ := by
  have h1 : ∀ a b c : ℕ, a ≤ b → ratchetCostBudgetA a c ≤ ratchetCostBudgetA b c := by
    intro a b c hab
    unfold ratchetCostBudgetA
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have h2 : ∀ a b c : ℕ, a ≤ b → ratchetFsAdapterBudgetA a c ≤ ratchetFsAdapterBudgetA b c := by
    intro a b c hab
    unfold ratchetFsAdapterBudgetA
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have h3 : ∀ a b c : ℕ, a ≤ b → fsRatchetCostBudgetA a c ≤ fsRatchetCostBudgetA b c := by
    intro a b c hab
    unfold fsRatchetCostBudgetA
    exact min_le_min (h1 a b c hab) (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have h4 : spkHopBudgetA q₁ qep ℓ ≤ spkHopBudgetA q₂ qep ℓ := by
    unfold spkHopBudgetA
    refine min_le_min ?_ ?_
    · exact Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
          (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    · refine Nat.mul_le_mul (by omega) (Nat.add_le_add_right ?_ _)
      refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  have h5 : spkLeakRedUBudgetA q₁ ≤ spkLeakRedUBudgetA q₂ := by
    unfold spkLeakRedUBudgetA; omega
  unfold sessionCostSum
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (h1 _ _ _ (by omega)) (h2 _ _ _ (by omega)))
        (h3 _ _ _ (by omega)))
      h4)
    h5

/-- `RAMWidthOK` at `(16 * sessionTimeH ℓ qep qInst T_ki n, nIO)` implies the `#67`
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q nIO) nIO` side condition for any `q ≤ qInst`. -/
theorem ramWidthOK_sessionRAMTimeMax_io_of_timeH {w ℓ qep q qInst T_ki n : ℕ}
    (hq : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  have hStep : sessionRAMTimeMax ℓ qep q (sessionIOBound ℓ qep n) ≤
      sessionStepTimeMax ℓ qep qInst n :=
    ramTime_mono (sessionCostSum_mono_q hq) (by omega) le_rfl
  refine ramWidthOK_mono ?_ le_rfl hW
  unfold sessionTimeH
  dsimp only
  omega

/-- **`#67` Prefix-Chain `SessionRedsPhaseSpecs` closer at `n_red = sessionIOBound ℓ qep n` and
`nAns_sess = sessionGameAnsBound ℓ qep 0`** (plugs directly into `BankedSessionChainTight`). -/
theorem dynSessionRAMRedsTight_prefixPhaseSpecs_zero {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (δ_dh : ℝ≥0∞)
    (hOK : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (qep q qInst : ℕ) (hqInst : q ≤ qInst) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (w n T_ki : ℕ) (hWin : RAMWordWindow w)
    (hnMin : sessionWireMin ≤ n)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    SessionRedsPhaseSpecs ℓ Pt w nIO qep q
      (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
        nIO qep q)
      (sessionGameAnsBound ℓ qep 0)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  have hnIO : sessionWireMin ≤ sessionIOBound ℓ qep n := by
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  exact dynSessionRAMRedsTight_phaseSpecs_closed hWin hLaw hPtF hnIO hOK.plain_bound hq32
    (ramWidthOK_sessionRAMTimeMax_io_of_timeH hqInst hW) C K Dh encPt encT decT

/-- **`#67` `SessionPrefixChainInLeafClasses` closer** from `PrefixSessionChainEnvPkg` alone. -/
theorem sessionPrefixChainInLeafClasses_closed_of_env {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hEnv :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
        (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki D_B c_pref : ℕ),
        let nAns := sessionGameAnsBound ℓ qep n
        let nIO := sessionIOBound ℓ qep n
        RAMWordWindow w → sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        Fits w D_B →
        ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          PrefixSessMPrimRAMWithin ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
            w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
          let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
          let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
          let T_H := sessionTimeH ℓ qep qInst T_ki n
          let D_H := sessionDescH (2 ^ 60) D_B
          let c_H := c_pref + sessionPrimCap ℓ qep qInst
          Nonempty (PrefixSessionChainEnvPkg P_args w n qep q qInst T_ki D_B c_pref nIO nAns
            oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
            (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H) (fun pq => sessAllPrimCap ℓ pq.1))) :
    SessionPrefixChainInLeafClasses (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainInLeafClasses_tight_of_env_and_phaseSpecs (hEnv := hEnv)
    (hPhaseSpecsZero := dynSessionRAMRedsTight_prefixPhaseSpecs_zero)

/-- **Slack-aware `#67` `SessionPrefixChainInLeafClassesSlack` closer** from
`PrefixSessionChainEnvPkg` alone. -/
theorem sessionPrefixChainInLeafClassesSlack_closed_of_env {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hEnv :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
        (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki D_B c_pref : ℕ),
        let nAns := sessionGameAnsBound ℓ qep n
        let nIO := sessionIOBound ℓ qep n
        RAMWordWindow w → sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        Fits w D_B →
        ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          PrefixSessMPrimRAMWithinSlack ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
            w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
          let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
          let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
          let T_H := sessionTimeH ℓ qep qInst T_ki n
          let D_H := sessionDescH (2 ^ 60) D_B
          let c_H := c_pref + sessionPrimCap ℓ qep qInst
          Nonempty (PrefixSessionChainEnvPkg P_args w n qep q qInst T_ki D_B c_pref nIO nAns
            oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
            (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H) (fun pq => sessAllPrimCap ℓ pq.1))) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainInLeafClassesSlack_tight_of_env_and_phaseSpecs (hEnv := hEnv)
    (hPhaseSpecsZero := dynSessionRAMRedsTight_prefixPhaseSpecs_zero)

/-- **`#67` `hSessFam` closer** reducing `HeadlineCloseReduced.SessionLeafFamilyHoles Pt ℓ`
strictly to `PrefixSessionChainEnvPkg`. -/
theorem hSessFam_closed_of_env {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hEnv :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
        (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki D_B c_pref : ℕ),
        let nAns := sessionGameAnsBound ℓ qep n
        let nIO := sessionIOBound ℓ qep n
        RAMWordWindow w → sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        Fits w D_B →
        ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          PrefixSessMPrimRAMWithin ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
            w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
          let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
          let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
          let T_H := sessionTimeH ℓ qep qInst T_ki n
          let D_H := sessionDescH (2 ^ 60) D_B
          let c_H := c_pref + sessionPrimCap ℓ qep qInst
          Nonempty (PrefixSessionChainEnvPkg P_args w n qep q qInst T_ki D_B c_pref nIO nAns
            oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
            (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H) (fun pq => sessAllPrimCap ℓ pq.1))) :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D :=
  hSessFam_of_tightPrefixChain (fun _ _ _ => sessionPrefixChainInLeafClasses_closed_of_env hEnv)

/-! ## §4. Closed `0`-Binder `BitVec 256` & Ground `X25519Pt` (`cliSessPrimsA 999999`) Regime A/B Witnesses -/

section RegimeWitnesses

private theorem lawful_x25519Pt_local : LawfulBitCodec X25519Pt :=
  lawful_bitCodecPt x25519EncT x25519DecT lawful_publicKey
    (fun ⟨pk, h⟩ => by simp [x25519DecT, x25519EncT, h])

private theorem ramWidthOK_of_mul_lt_pow_local {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- **Closed `0`-binder ground `X25519Pt` (`cliSessPrimsA 999999`) Regime A
(`w = 64, n = 2 ^ 20, qep = 105, q = 100, ℓ = 999999`) witness** inhabiting the full 34-field
`SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight` plus unconditional `SessionSecureAbstract`. -/
theorem dynSessionRAMRedsTight_phaseSpecs_x25519_regimeA :
    let hWin : RAMWordWindow 64 := ⟨le_rfl, by decide⟩
    let sP := cliSessPrimsA 999999
    SessionRedsPhaseSpecs 999999 X25519Pt 64 (2 ^ 20) 105 100
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0).impl
      (dynSessionRAMRedsTight 999999 X25519Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0
        64 (pos_of_ramWordWindow hWin) (2 ^ 20) 105 100)
      (sessionGameAnsBound 999999 105 0)
      (fun pq => sessAllPrimCap 999999 pq.1) ∧
    SessionSecureAbstractAt (Pt := X25519Pt) (2 ^ 60) 999999 :=
  ⟨dynSessionRAMRedsTight_phaseSpecs_closed ⟨le_rfl, by decide⟩ lawful_x25519Pt_local
    x25519Pt_fixed_width_le_512 (by decide) (by decide) (by decide)
    (ramWidthOK_of_mul_lt_pow_local (by decide))
    (cliSessPrimsA 999999).C (cliSessPrimsA 999999).K (cliSessPrimsA 999999).Dh
    (cliSessPrimsA 999999).encPt (cliSessPrimsA 999999).encT (cliSessPrimsA 999999).decT,
   sessionSecureAbstract_closed 999999⟩

/-- **Closed `0`-binder ground `X25519Pt` (`cliSessPrimsA 999999`) wide-word Regime B
(`w = 192, n = 2 ^ 130, qep = 2 ^ 30 + 5, q = 2 ^ 30, ℓ = 999999`) witness** inhabiting the full
34-field `SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight` plus unconditional
`SessionSecureAbstract`. -/
theorem dynSessionRAMRedsTight_phaseSpecs_x25519_regimeB :
    let hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
    let sP := cliSessPrimsA 999999
    SessionRedsPhaseSpecs 999999 X25519Pt 192 (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30)
      (SessPrimArgs.mk sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0).impl
      (dynSessionRAMRedsTight 999999 X25519Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT 0
        192 (pos_of_ramWordWindow hWin) (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30))
      (sessionGameAnsBound 999999 (2 ^ 30 + 5) 0)
      (fun pq => sessAllPrimCap 999999 pq.1) ∧
    SessionSecureAbstractAt (Pt := X25519Pt) (2 ^ 60) 999999 :=
  ⟨dynSessionRAMRedsTight_phaseSpecs_closed ⟨by decide, le_rfl⟩ lawful_x25519Pt_local
    x25519Pt_fixed_width_le_512 (by decide) (by decide) (by decide)
    (ramWidthOK_of_mul_lt_pow_local (by decide))
    (cliSessPrimsA 999999).C (cliSessPrimsA 999999).K (cliSessPrimsA 999999).Dh
    (cliSessPrimsA 999999).encPt (cliSessPrimsA 999999).encT (cliSessPrimsA 999999).decT,
   sessionSecureAbstract_closed 999999⟩

/-- **Closed `BitVec 256` Regime A (`w = 64, n = 2 ^ 20, qep = 105, q = 100, ℓ = 999999`)
34-field `SessionRedsPhaseSpecs` + `SessionSecureAbstract` witness.** -/
theorem dynSessionRAMRedsTight_phaseSpecs_bitVec256_regimeA [SampleableType (BitVec 256)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hWin : RAMWordWindow 64 := ⟨le_rfl, by decide⟩
    SessionRedsPhaseSpecs 999999 (BitVec 256) 64 (2 ^ 20) 105 100
      (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
      (dynSessionRAMRedsTight 999999 (BitVec 256) C K Dh encPt encT decT 0
        64 (pos_of_ramWordWindow hWin) (2 ^ 20) 105 100)
      (sessionGameAnsBound 999999 105 0)
      (fun pq => sessAllPrimCap 999999 pq.1) ∧
    SessionSecureAbstractAt (Pt := BitVec 256) (2 ^ 60) 999999 :=
  ⟨dynSessionRAMRedsTight_phaseSpecs_closed ⟨le_rfl, by decide⟩ (lawfulBitCodec_bitVec 256)
    ⟨256, by decide, fun p => encode_bitVec_length p⟩ (by decide) (by decide) (by decide)
    (ramWidthOK_of_mul_lt_pow_local (by decide)) C K Dh encPt encT decT,
   sessionSecureAbstract_closed 999999⟩

/-- **Closed `BitVec 256` wide-word Regime B (`w = 192, n = 2 ^ 130, qep = 2 ^ 30 + 5,
q = 2 ^ 30, ℓ = 999999`) 34-field `SessionRedsPhaseSpecs` + `SessionSecureAbstract` witness.** -/
theorem dynSessionRAMRedsTight_phaseSpecs_bitVec256_regimeB [SampleableType (BitVec 256)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
    SessionRedsPhaseSpecs 999999 (BitVec 256) 192 (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30)
      (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
      (dynSessionRAMRedsTight 999999 (BitVec 256) C K Dh encPt encT decT 0
        192 (pos_of_ramWordWindow hWin) (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30))
      (sessionGameAnsBound 999999 (2 ^ 30 + 5) 0)
      (fun pq => sessAllPrimCap 999999 pq.1) ∧
    SessionSecureAbstractAt (Pt := BitVec 256) (2 ^ 60) 999999 :=
  ⟨dynSessionRAMRedsTight_phaseSpecs_closed ⟨by decide, le_rfl⟩ (lawfulBitCodec_bitVec 256)
    ⟨256, by decide, fun p => encode_bitVec_length p⟩ (by decide) (by decide) (by decide)
    (ramWidthOK_of_mul_lt_pow_local (by decide)) C K Dh encPt encT decT,
   sessionSecureAbstract_closed 999999⟩

end RegimeWitnesses

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
