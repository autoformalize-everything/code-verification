/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import RedGenOK1 appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import Hmax and LayoutOK appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.ChallSimPkgInst  -- proof-setup: allow-public-import challSim_fig8SimPkg_of_cr and privRedB_fig8SimPkg_of_cr appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed and dynFig8* reductions appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmCodecCode, dynFig8HB, dynFig8XI, and dynFig8XS appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import re-exports dynSinglePair_red* witnesses
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8RMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import ckaQC, fig8Delta, fig8Dst, fig8FB, fig8QC, fig8XF, fig8XI, fsQC, and prngQC appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound, Fig8SimPkg, fig8StepTD, and fig8StepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import ckaCertAns and prngCertAns appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import fig8CertAns appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fig8SmWireBij, fsaeadHeaderWireBij, and prngWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8 appears in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RegimeSimFs
import Computational.Proofs.WordRAM.Session.Fig8RegimeSimPrng
import Computational.Proofs.WordRAM.Session.Fig8SimCkaInst
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic Single-Reduction `DynSinglePair`, Tight `#40/#41` `Fig8SimPkg`, and `NatCodecHolesRB` Closers (`Session/Fig8DynSingleHoles`)

**Not trusted.** Discharges the per-reduction dynamic `DynSinglePair` witnesses, tight `#40/#41`
`xS` simulation packages, shared abstract `NatCodecHolesRB` assembly, and `NatCodecHolesRB` +
`outMatch` + `InvN`-free step/finish bounds for all 9 `dynFig8SingleRed` dynamic reductions
(`#40–#46, #48–#49`) consumed by `#22` `s3`.

LEAVES: none (infrastructure for `#22` `s3`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (CostedReduction Iface atomicFig8Ops atomicSessionOps atomicSig
  ckaTargetIface fig8SmCodec fig8SmIface fsaeadHeaderIface prngTargetIface)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij liftRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimPkgInst (challSim_fig8SimPkg_of_cr
  fig8QC_cr_XQ_le privRedB_fig8SimPkg_of_cr smNonCrBound)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedFSPriv dynFig8RedFSPrivCoin
  dynFig8RedPRNGAuth dynFig8RedPRNGPriv dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8ChallSim_gen_session
  dynFig8HB dynFig8PrivRedB_gen_session dynFig8RedCKAAuth_gen_session
  dynFig8RedCKAPrivU_gen_session dynFig8RedCKAPriv_gen_session
  dynFig8RedFSPrivCoin_gen_session dynFig8RedFSPriv_gen_session
  dynFig8RedPRNGAuth_gen_session dynFig8RedPRNGPriv_gen_session dynFig8SmCodecCode
  dynFig8XI dynFig8XS phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair
  compNodes_dynPureAuxInit_le dynFig8SrcNodes_fits32 dynPureAuxInit_lifted_cost_le
  dynSinglePair_challSim dynSinglePair_init_transfer dynSinglePair_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsRed
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmR_decR_eq_rdec
  fig8SmRTSer fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8Dst fig8FB
  fig8HB fig8PhaseCostCap fig8QC fig8TD fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB
  fig8_hQMaxFit fig8_hWidth fig8_hΔ fig8_htD fig8_htS fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg fig8StepTD
  fig8StepTS fig8SmRSerCode_serNatOKP_outBound')
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns ckaQC_queryR
  prngCertAns prngQC_queryR)
open Computational.Proofs.WordRAM.Session.Fig8SimCkaInst (redCKAAuth_fig8SimPkg
  redCKAPrivU_fig8SimPkg redCKAPriv_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8RegimeSimFs (redFSPrivCoin_fig8SimPkg
  redFSPriv_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_challSim
  fig8SimHCost_privRedB fig8SimHCost_redCKAAuth fig8SimHCost_redCKAPriv
  fig8SimHCost_redCKAPrivU fig8SimHCost_redFSPriv fig8SimHCost_redFSPrivCoin
  fig8SimHCost_redPRNGAuth fig8SimHCost_redPRNGPriv)
open Computational.Proofs.WordRAM.Session.Fig8RegimeSimPrng (clamped_redPRNGAuth_fig8SimPkg
  clamped_redPRNGPriv_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (f8ChalQC_at f8ChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35
  mkSessQueryCodeOfChal_opCap_queryR)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)

namespace Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles

/-! ## §1. Re-Exported `DynSinglePair` Witnesses for `#42–#46, #48–#49` -/

export Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (
  dynSinglePair_redCKAAuth
  dynSinglePair_redPRNGAuth
  dynSinglePair_redCKAPriv
  dynSinglePair_redCKAPrivU
)
export Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (
  dynSinglePair_redPRNGPriv
  dynSinglePair_redFSPriv
  dynSinglePair_redFSPrivCoin
)

/-! ## §2. Tight `xS` (`330 * n + …`) `Fig8SimPkg` Wrappers for `#40 challSim` & `#41 privRedB` -/

/-- Tight `xS` step-extra budget (`330 * n` slope vs `600 * n` in `dynFig8XS`) for `#40 challSim`
and `#41 privRedB` so `134 + 330 + 192 = 656 ≤ 660`. -/
@[expose] def fig8XSTight (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

theorem fig8XSTight_le_dynFig8XS (ℓ n q : ℕ) : fig8XSTight ℓ n q ≤ dynFig8XS ℓ n q := by
  dsimp only [fig8XSTight, dynFig8XS, fig8XS]; omega

private theorem max_smNonCrBound_le_fig8XSTight (ℓ n q : ℕ) :
    max (smNonCrBound ℓ n q) (2 ^ 42 * (q + 2)) ≤ fig8XSTight ℓ n q := by
  dsimp only [smNonCrBound, fig8XSTight]
  exact max_le (by omega) (by omega)

section TightPkgs
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **`#40` (`challSim`) `Fig8SimPkg` at `xS := fig8XSTight ℓ n q`** (`330 * n + …`). -/
noncomputable def challSim_fig8SimPkg_tight :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      n q (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XSTight ℓ n q) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.challSim :=
  (challSim_fig8SimPkg_of_cr hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
    (fig8QC_cr_XQ_le hWin)).mono_bounds le_rfl (max_smNonCrBound_le_fig8XSTight ℓ n q) le_rfl

/-- **`#41` (`privRedB i`) `Fig8SimPkg` at `xS := fig8XSTight ℓ n q`** (`330 * n + …`). -/
noncomputable def privRedB_fig8SimPkg_tight (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      n q (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XSTight ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.privRedB i) :=
  (privRedB_fig8SimPkg_of_cr hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
    (fig8QC_cr_XQ_le hWin) i hi).mono_bounds le_rfl
    (max_smNonCrBound_le_fig8XSTight ℓ n q) le_rfl

end TightPkgs

/-! ## §3. Shared `DynFig8NatCodecHolesRB` Statement & Abstract `NatCodecHolesRB` Assembly -/

section HolesCore
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- Shared 6-tuple `NatCodecHolesRB` + `outMatch` + `InvN`-free step/finish statement on an
abstract lifted/resampled `R_re`. -/
abbrev DynFig8RreHoles6 (hw0 : 0 < w) (hI : WireBij W I)
    (n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop) (idA idB : IdentityKey)
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop :=
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) qFuel ∧
    (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
    (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
      ∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS) ∧
    (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
    (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ k s b, k ≤ qFuel → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))

/-- Shared 6-tuple `NatCodecHolesRB` + `outMatch` + `InvN`-free step/finish statement for any
dynamic `Fig8` reduction `R_dyn` (`#40–#49`). -/
abbrev DynFig8NatCodecHolesRB (hw0 : 0 < w) (hI : WireBij W I)
    (n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop) (idA idB : IdentityKey)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop :=
  DynFig8RreHoles6 hw0 hI n q tD tS FB HB dst xI xS xF Δ qFuel Ans qc Q_in idA idB
    (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn)))

/-- Standard-parameter instantiation of `DynFig8NatCodecHolesRB` on `fig8FB`/`dynFig8HB`/
`fig8Dst`/`dynFig8XI`/`fig8XF`/`fig8Delta`/`fig8QinOf`. -/
abbrev DynFig8StdHolesRB (hWin : RAMWordWindow w) (hI : WireBij W I) (n q xS : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (idA idB : IdentityKey)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop :=
  DynFig8NatCodecHolesRB (pos_of_ramWordWindow hWin) hI n q (fig8StepTD ℓ w n)
    (fig8StepTS ℓ w n q) (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (dynFig8XI ℓ q) xS fig8XF
    (fig8Delta ℓ w n q) q Ans qc (fig8QinOf Pt ℓ w n) idA idB R_dyn

/-- Shared abstract 6-hole `NatCodecHolesRB` builder on `dynFig8SmCodecCode`, reused by both
`dynFig8SimPkg_to_natCodecHolesRB_with_outMatch` (`#40–#46, #48–#49`) and
`Fig8DynFsAuthHoles` (`#47`). -/
theorem natCodecHolesRB_of_abstract_R_re (hw64 : 64 ≤ w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (Reach_dyn : ℕ → R_re.σ.denote → Prop)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ : tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hXInit :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      ∃ XI, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re.init XI ∧
        XI (.cons ((idA, idB), ()) .nil) ≤ xI)
    (hXStep :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      ∃ XS, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re.handle XS ∧
        ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS)
    (hXFin :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      ∃ XF, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil))
    (hFitsStep : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)))
    (hFitsFin : ∀ k s b, k ≤ qFuel → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))
    (hOut : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
        Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
    (hReachInit : ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
      Reach_dyn qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq →
      ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
        Reach_dyn k v.2) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 f J_re BR E_sess EC_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨XI, hXI, hbI⟩ := hXInit
  obtain ⟨XS, hXS, hbS⟩ := hXStep
  obtain ⟨XF, hXF, hbF⟩ := hXFin
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2 ^ 19 ≤ tD := by dsimp only [fig8StepTD, sessQueryMaxF8] at htD; omega
  have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k tq _ s hk htq _ hR => hbS k tq s hk htq hR⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR⟩
      layInit := hLayI, layStep := hLayS, layFin := hLayF, width := hWidth
      ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF
      desInit := ?_, desStep := ?_, desFin := ?_, serInit := ?_, serStep := ?_, serFin := ?_
      fitsInit := hFitsInit
      fitsStep := fun k tq _ s hk htq _ hR => hFitsStep k tq s hk htq hR
      fitsFin := fun k _ s b hk _ hR => hFitsFin k s b hk hR
      reachInit := hReachInit, reachStep := hReachStep }
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hw64 hPt RAMMacros.none
        (compilePhase w E_sess EC_re
          (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
        1 HB tD htD_ge (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length,
          encode_unit_length]
      have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ()))
      rw [hlen] at hpk
      have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
      refine ⟨?_, by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
      unfold Fits
      simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]
      exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) hw64)
  · refine ⟨fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t, ?_, ?_⟩
    · exact fig8SmCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re
          (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 HB tD tS Q_in
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          have hm := Nat.mul_le_mul_left 67 hlen
          dsimp only [fig8StepTD] at htD
          exact ⟨hnf, lt_of_le_of_lt hlen hQMaxFit, by omega⟩)
        (by omega) (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro t ht
      obtain ⟨_, hlen⟩ := hQin t ht
      have hpk := packBits_length_le hw0 (BitCodec.encode t)
      refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
          TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
          TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re
          (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        0 HB tD (by omega) (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w :=
        Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨by unfold Fits; simp only [advWire, nativeWire, TransducerWireSpec.withBridge,
          encode_bool_length]; omega,
        by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)))
  · intro k t s hk ht hR
    refine ⟨fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOut k t s hk ht hR v hv, ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)))
    · intro bs v hv hbs; subst hbs
      exact fig8SmR_decR_eq_rdec hLawfulPt w t v.1 (hOut k t s hk ht hR v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_,
      fun bs v _ hbs => by subst hbs; exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v⟩
    exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
      (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))

/-- **Zero-walk `Fig8SimPkg → NatCodecHolesRB + outMatch + InvN-free step/fin` assembly for
`dynFig8SingleRed R_def`** on `dynFig8SmCodecCode` and runtime input `((idA, idB), ())`. -/
theorem dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (hw64 : 64 ≤ w) (_hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel
      xI xS xF R_id)
    (_hxI3 : 3 ≤ xI)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    DynFig8NatCodecHolesRB (by omega) hI n q tD tS FB HB dst xI xS xF Δ qFuel Ans qc Q_in
      idA idB (dynFig8SingleRed R_def) := by
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_dyn := dynFig8SingleRed R_def
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT R_dyn))
  obtain ⟨hσ, hHdl, hFin, hWireInit, hFitsInit, XI, hXI, hbI⟩ :=
    dynSinglePair_init_transfer hw0 hw64 (K := K) (decT := decT) (Ans := Ans) (qc := qc)
      hpPair pkg.fitsInit pkg.xInit
  rcases R_id with ⟨σ_id, init_id, hdl_id, fin_id⟩
  dsimp only at hσ hHdl hFin; cases hσ; dsimp only at hHdl hFin hWireInit
  have hWireInit' : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).init (.cons () .nil) :=
    eq_of_heq hWireInit
  have hHdlRe : R_re.handle =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).handle = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]; rw [hHdl]
  have hFinRe : R_re.finish =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).finish = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]; rw [hFin]
  obtain ⟨XS, hXS0, hbS⟩ := pkg.xStep; obtain ⟨XF, hXF0, hbF⟩ := pkg.xFin
  have hXS : CompXB Ans E_sess EC_re R_re.handle XS := by rwa [hHdlRe]
  have hXF : CompXB Ans E_sess EC_re R_re.finish XF := by rwa [hFinRe]
  have hOutFree : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 :=
    fun k t s hk ht hR v hv => by
      rw [hHdlRe] at hv
      exact pkg.outMatch k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR)
        (pkg.qinVal t ht) v hv
  have hFitsStepFree : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) := fun k t s hk ht hR => by
    rw [hHdlRe]
    exact pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
  have hFitsFinFree : ∀ k s b, k ≤ qFuel → pkg.Reach k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)) := fun k s b hk hR => by
    rw [hFinRe]; exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
  have hXSEx : ∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
      ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS :=
    ⟨XS, hXS, fun k t s hk ht hR =>
      hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
  have hXFEx : ∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → pkg.Reach k s → XF (.cons s (.cons b .nil)) ≤ xF :=
    ⟨XF, hXF, fun k s b hk hR => hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
  exact ⟨pkg.Reach,
    natCodecHolesRB_of_abstract_R_re (Δ := Δ) hw64 hLawfulPt hPt hI qc idA idB R_re
      pkg.Reach hGen hQin hQMaxFit htD htS_min htS hLay hWidth hΔ
      ⟨XI, hXI, hbI⟩ hXSEx hXFEx hFitsInit hFitsStepFree hFitsFinFree hOutFree
      (fun v hv => by rw [hWireInit'] at hv; exact pkg.reachInit v hv)
      (fun k s hk hR t ht v hv => by rw [hHdlRe] at hv; exact pkg.reachStep k s hk hR t ht v hv),
    hOutFree, hXSEx, hXFEx, hFitsStepFree, hFitsFinFree⟩

/-! ## §4. Concrete `NatCodecHolesRB` + `outMatch` Closers for All 9 `dynFig8SingleRed` Reductions -/

private theorem dynSingle_natCodecHolesRB_of {n qep q xS : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hI : WireBij W I)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hPair : DynSinglePair idA idB R_def R_id)
    (hPkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) xS fig8XF R_id)
    (hQR : QueryR 32 (reSampQC
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes)
    (hCostId :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q)
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    (hΔFn : ∀ {cI cS cF : ℕ},
      cI ≤ fig8PhaseCostCap q → cS ≤ fig8PhaseCostCap q → cF ≤ fig8PhaseCostCap q →
      fig8StepTD ℓ w n + (35 * cI + dynFig8XI ℓ q) ≤ fig8Delta ℓ w n q ∧
      fig8StepTD ℓ w n + (35 * cS + xS) ≤ fig8Delta ℓ w n q ∧
      fig8StepTD ℓ w n + (35 * cF + fig8XF) ≤ fig8Delta ℓ w n q) :
    DynFig8StdHolesRB hWin hI n q xS Ans qc idA idB (dynFig8SingleRed R_def) := by
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0
    (dynFig8SingleRed R_def)
  have hDI : compNodes (dynFig8SingleRed R_def).init ≤ fig8SrcNodes + 9 :=
    (compNodes_dynPureAuxInit_le R_def.init).trans (Nat.add_le_add_right hSrcDef.1 9)
  have hBnd : ∀ {Γ t} (c : ReductionDsl.Comp _ _ Γ t),
      compNodes c ≤ 32 * (fig8SrcNodes + 9) → compReq E_sess EC_re c + 4 ≤ 2 ^ 36 :=
    fun c hc => Nat.add_le_add_right
      ((sess_compReq_le_nodes hWin.1 (by decide) qc hQR c).trans (Nat.mul_le_mul_left 32 hc)) 4
      |>.trans dynFig8SrcNodes_fits32
  have hIB := hBnd R_re.init (hNI.trans (Nat.mul_le_mul_left 32 hDI))
  have hHB := hBnd R_re.handle
    (hNH.trans (Nat.mul_le_mul_left 32 (hSrcDef.2.1.trans (Nat.le_add_right _ 9))))
  have hFB := hBnd R_re.finish
    (hNF.trans (Nat.mul_le_mul_left 32 (hSrcDef.2.2.trans (Nat.le_add_right _ 9))))
  have h36pos : 0 < (2 : ℕ) ^ 36 := by decide
  have hLay3 : LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) := by
    refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩ <;>
      dsimp only [dynFig8HB, fig8HB, fig8Dst] <;> omega
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt hI idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hLay3.1, hLay3.2.1, hLay3.2.2, fig8_hLayHB ℓ n⟩
    (fig8_hWidth hWin hℓ hW) (hΔFn hC1 hC2 hC3)

end HolesCore

private theorem fig8QC_queryR32 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR 32 (reSampQC (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0) (fig8QC C K Dh encPt encT decT lam w hw0 n q)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by decide) (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat)
      hw0 (fig8AnsCap ℓ q n) g₀
    have heq :
        (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ =
        (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ := by
      cases g₀ <;> rfl
    omega

private theorem fsQC_queryR32 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR 32 (reSampQC (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0) (fsQC C K Dh encPt encT decT lam w hw0 n q)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by decide) (fsaeadHeaderWireBij ℓ Pt) _
    (fun _ => by change 1 + 2 ≤ 32; omega)

private theorem fig8_hΔ_tight {ℓ w n q cI cS cF : ℕ}
    (hI : cI ≤ fig8PhaseCostCap q) (hS : cS ≤ fig8PhaseCostCap q)
    (hF : cF ≤ fig8PhaseCostCap q) :
    fig8StepTD ℓ w n + (35 * cI + dynFig8XI ℓ q) ≤ fig8Delta ℓ w n q ∧
    fig8StepTD ℓ w n + (35 * cS + fig8XSTight ℓ n q) ≤ fig8Delta ℓ w n q ∧
    fig8StepTD ℓ w n + (35 * cF + fig8XF) ≤ fig8Delta ℓ w n q := by
  obtain ⟨h1, h2, h3⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hI hS hF
  have hle := fig8XSTight_le_dynFig8XS ℓ n q
  dsimp only [fig8TD, dynFig8XI, dynFig8XS] at h1 h2 h3 hle ⊢
  exact ⟨h1, by omega, h3⟩

private theorem ptLen_le_512 {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 :=
  let ⟨_, hk, hlen⟩ := hPtF
  fun pt => (hlen pt).le.trans hk

section ConcreteWithHq32
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam

/-- **`1 / 9` (`#40 dynFig8ChallSim`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := fig8XSTight ℓ n q`. -/
theorem dynChallSim_natCodecHolesRB_tight :
    DynFig8StdHolesRB hWin (fig8SmWireBij ℓ Pt) n q (fig8XSTight ℓ n q)
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) idA idB
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (fig8SmWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_challSim (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q)
    (challSim_fig8SimPkg_tight hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt encT
      decT lam)
    (fig8QC_queryR32 (pos_of_ramWordWindow hWin))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.1)
    (fig8SimHCost_challSim hWin hW C K idA idB Dh encPt encT decT lam)
    (dynFig8ChallSim_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam)
    fig8_hΔ_tight

/-- **`2 / 9` (`#41 dynFig8PrivRedB i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := fig8XSTight ℓ n q`. -/
theorem dynPrivRedB_natCodecHolesRB_tight (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8StdHolesRB hWin (fig8SmWireBij ℓ Pt) n q (fig8XSTight ℓ n q)
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) idA idB
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (fig8SmWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_privRedB (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q i)
    (privRedB_fig8SimPkg_tight hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt encT
      decT lam i hi)
    (fig8QC_queryR32 (pos_of_ramWordWindow hWin))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.1 i hi))
    (fig8SimHCost_privRedB hWin hW C K idA idB Dh encPt encT decT lam i hi)
    (dynFig8PrivRedB_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam i)
    fig8_hΔ_tight

/-- **`8 / 9` (`#48 dynFig8RedFSPriv i`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedFSPriv_natCodecHolesRB (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8StdHolesRB hWin (fsaeadHeaderWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) idA idB
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (fsaeadHeaderWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redFSPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q i)
    (redFSPriv_fig8SimPkg hWin hLaw hPtF C K idA idB Dh encPt encT decT lam qep q
      hℓ hq32 hW i hi)
    (fsQC_queryR32 (pos_of_ramWordWindow hWin))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.2.2.1 i hi))
    (fig8SimHCost_redFSPriv hWin hW C K idA idB Dh encPt encT decT lam i hi)
    (dynFig8RedFSPriv_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam i)
    fig8_hΔ

/-- **`9 / 9` (`#49 dynFig8RedFSPrivCoin i`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedFSPrivCoin_natCodecHolesRB (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8StdHolesRB hWin (fsaeadHeaderWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) idA idB
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (fsaeadHeaderWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redFSPrivCoin (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
      qep q i)
    (redFSPrivCoin_fig8SimPkg hWin hℓ hq32 hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt
      encT decT lam i hi)
    (fsQC_queryR32 (pos_of_ramWordWindow hWin))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.2.2.2.1 i hi))
    (fig8SimHCost_redFSPrivCoin hWin hW C K idA idB Dh encPt encT decT lam i hi)
    (dynFig8RedFSPrivCoin_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam i)
    fig8_hΔ

end ConcreteWithHq32

section ConcreteNoHq32
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam

/-- **`3 / 9` (`#42 dynFig8RedCKAAuth tL`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedCKAAuth_natCodecHolesRB (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    DynFig8StdHolesRB hWin (ckaWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (ckaWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redCKAAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q tL)
    (redCKAAuth_fig8SimPkg hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt encT
      decT lam tL htL)
    (ckaQC_queryR (pos_of_ramWordWindow hWin) (by decide))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.1 tL htL))
    (fig8SimHCost_redCKAAuth hWin hW C K idA idB Dh encPt encT decT lam tL htL)
    (@dynFig8RedCKAAuth_gen_session ℓ w Pt _ ⟨0⟩ _ _ _ hWin hLaw hPtF hℓ
      C K Dh encPt encT decT lam qep q tL)
    fig8_hΔ

/-- **`4 / 9` (`#43 dynFig8RedCKAPriv tL i`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedCKAPriv_natCodecHolesRB (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8StdHolesRB hWin (ckaWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (ckaWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redCKAPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
      tL i)
    (redCKAPriv_fig8SimPkg hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt encT
      decT lam i hi tL htL)
    (ckaQC_queryR (pos_of_ramWordWindow hWin) (by decide))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.1 i hi tL htL))
    (fig8SimHCost_redCKAPriv hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL)
    (@dynFig8RedCKAPriv_gen_session ℓ w Pt _ ⟨0⟩ _ _ _ hWin hLaw hPtF hℓ
      C K Dh encPt encT decT lam qep q tL i)
    fig8_hΔ

/-- **`5 / 9` (`#44 dynFig8RedCKAPrivU tL i`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedCKAPrivU_natCodecHolesRB (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8StdHolesRB hWin (ckaWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (ckaWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redCKAPrivU (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
      tL i)
    (redCKAPrivU_fig8SimPkg hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt encT
      decT lam i hi tL htL)
    (ckaQC_queryR (pos_of_ramWordWindow hWin) (by decide))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.1 i hi tL htL))
    (fig8SimHCost_redCKAPrivU hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL)
    (@dynFig8RedCKAPrivU_gen_session ℓ w Pt _ ⟨0⟩ _ _ _ hWin hLaw hPtF hℓ
      C K Dh encPt encT decT lam qep q tL i)
    fig8_hΔ

/-- **`6 / 9` (`#45 dynFig8RedPRNGAuth tL t`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedPRNGAuth_natCodecHolesRB (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    DynFig8StdHolesRB hWin (prngWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (prngWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redPRNGAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
      tL t)
    (clamped_redPRNGAuth_fig8SimPkg hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt
      encT decT lam tL htL t ht)
    (prngQC_queryR (pos_of_ramWordWindow hWin) (by decide))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.2.1 tL htL t ht))
    (fig8SimHCost_redPRNGAuth hWin hW C K idA idB Dh encPt encT decT lam tL htL t ht)
    (dynFig8RedPRNGAuth_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q tL t)
    fig8_hΔ

/-- **`7 / 9` (`#46 dynFig8RedPRNGPriv tL i`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedPRNGPriv_natCodecHolesRB (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8StdHolesRB hWin (prngWireBij ℓ Pt) n q (dynFig8XS ℓ n q)
      (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  dynSingle_natCodecHolesRB_of hWin hℓ hW hLaw hPtF (prngWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_redPRNGPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
      tL i)
    (clamped_redPRNGPriv_fig8SimPkg hWin hℓ hW hLaw (ptLen_le_512 hPtF) C K idA idB Dh encPt
      encT decT lam i hi tL htL)
    (prngQC_queryR (pos_of_ramWordWindow hWin) (by decide))
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.2.1 i hi tL htL))
    (fig8SimHCost_redPRNGPriv hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL)
    (dynFig8RedPRNGPriv_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q tL i)
    fig8_hΔ

end ConcreteNoHq32

end Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles
