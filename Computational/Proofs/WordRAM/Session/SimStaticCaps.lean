/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynOuterSessRed appears in exported theorem
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets  -- proof-setup: allow-public-import Fig8BaseQCCaps appears in exported theorem
public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorem
public import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK  -- proof-setup: allow-public-import sessSpqrOpWK appears in exported premises
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sessSmallHmacOpB appears in exported premises
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
import Computational.Proofs.WordRAM.Session.SpkExtCode

/-!
# Static program-size caps for the outer session simulators (`Session/SimStaticCaps`, `#22`)

**Not trusted.** Generic `SessStaticOK` for `compileDynOuterSessRed … (atomicSpqrStateSplitTbl ℓ Pt w)
qc R` (the `simFig8` / `simDeliverForge` fields of `dynSessionRAMRedsTight`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Iface atomicSessionOps atomicSig e2eSessionCodec)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtLC asmExtWC
  concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC queriesIn_reSampC
  reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed
  dynSessPhaseCodecCode mkDynOuterSessRedParams)
open Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps (dynSessPhaseCodecCode_desLen_le
  dynSessPhaseCodecCode_serLen_le dynSessPhaseCodecCode_small)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileRedB_reSampR compileSessAdv
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampEC_sessBaseExtCodeC_eq
  sessBaseExtCodeC sessBaseSampCode_L sessBaseSampCode_W)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  liftSessBaseRed_queriesIn_small nativeRC_pcCaps sessSmallHmacOpB sessSmallTag)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (sessSpqr_compReq_le_nodes_of_req)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDst outerFB outerHB
  outerSessDelta outerSessTD outerSessTS outerSessXF outerSessXI outerSessXS outerSess_hWidth)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps (atomicSpqrStateSplitTbl_bnd
  sessSpqrSplit_extL)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK
  sessSpqrSplit_extWOp_K)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

namespace Computational.Proofs.WordRAM.Session.SimStaticCaps

private theorem compLitW_reSampC' {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} (f : SampFn I) {Γ : List (ReductionDsl.Ty S)}
    {t : ReductionDsl.Ty S} (c : Comp O I Γ t) :
    compLitW (reSampC f c) = compLitW c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [reSampC, compLitW, *]

/-- `outerFB + 1 ≤ 2^192` and `outerHB ≤ 2^192` under the session `hWidth` window. -/
theorem outerSess_FB_HB_le {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    outerFB ℓ n + 1 ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 := by
  have htot := (Nat.lt_of_lt_of_le (outerSess_hWidth (qep := qep) hWin hℓ hW)
    (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  exact ⟨by dsimp only [outerHB] at hHB; omega, hHB⟩

/-- **Generic `SessStaticOK`** for the split-table outer session compile
`compileDynOuterSessRed … (atomicSpqrStateSplitTbl ℓ Pt w) qc R`. -/
theorem compileDynOuterSessRed_split_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps (fun o => sessSmallHmacOpB o = true) R)
    (hOps :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000) RL.init ∧
        CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000) RL.handle ∧
        CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000) RL.finish)
    (hNodes :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
      compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024)
    (hLit :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc) :
    SessStaticOK
      (compileDynOuterSessRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R) := by
  let hw0 := pos_of_ramWordWindow hWin; let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by norm_num [N])
  have hN15 : 15 ≤ N := by norm_num [N]
  have hN512 : 512 ≤ N := by norm_num [N]
  have hℓN : 8 * ℓ ≤ N := by
    have : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  have hcap : wordCap w ≤ N := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; dsimp only [wordCap, N]; omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
    (outerSessTS ℓ)
  let rc := nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
    (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  have hSmL := liftSessBaseRed_queriesIn_small hSmall
  have hSmRe : RedQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => sessSmallTag g = true) R_re :=
    ⟨(queriesIn_reSampC f _ RL.init).2 hSmL.init, (queriesIn_reSampC f _ RL.handle).2 hSmL.handle,
      (queriesIn_reSampC f _ RL.finish).2 hSmL.finish⟩
  have hTeq : compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R =
      Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E EC_c R_re rc := by
    dsimp only [compileDynOuterSessRed, compileSessAdv, mkDynOuterSessRedParams]
    rw [← nativeRC_reSampR f E (sessBaseExtCodeC w hw0 qc) RL cc,
      ← compileRedB_reSampR f 35 w E (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E R_re rc hSmRe
  rw [hTeq]
  have hEW := sessSpqrSplit_extWOp_K (ℓ := ℓ) C K Dh encPt encT decT lam hWin.1 hN15 hwN
  have hEL := sessSpqrSplit_extL (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (C_L := 4225)
    hWin.1 le_rfl
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512) (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtLC 4225 EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtLC _ _ concreteCompMapCfmCode (by decide)
      (sessBaseSampCode_L (by omega) (by decide)) hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hNodesRe : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 562037024 := by
    simpa only [R_re, reSampR, compNodes_reSampC_eq] using hNodes
  have hLitRe : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 210763776 := by
    simpa only [R_re, reSampR, compLitW_reSampC'] using hLit
  have hOpsRe : CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000) R_re.init ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000) R_re.handle ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000) R_re.finish :=
    ⟨(compOps_reSampC f _ RL.init).2 hOps.1, (compOps_reSampC f _ RL.handle).2 hOps.2.1,
      (compOps_reSampC f _ RL.finish).2 hOps.2.2⟩
  have hReqC : ∀ {Γ t} (cm : Comp _ _ Γ t), compReq E EC_c cm ≤ 32 * compNodes cm := fun cm => by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E cm]
    exact sessSpqr_compReq_le_nodes_of_req hWin.1 (by decide : 7 ≤ 32)
      (atomicSpqrStateSplitTbl ℓ Pt w)
      (fun o io ho ra => ((atomicSpqrStateSplitTbl_bnd (ℓ := ℓ) (Pt := Pt) hWin.1 hwN).req_le
        o io ho ra).trans (by omega)) qc hQC.qR cm
  have hLenB : ∀ {Γ t} (cm : Comp _ (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) Γ t),
      Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
        (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        (fun g => sessSmallTag g = true) cm →
      compNodes cm ≤ 562037024 → compLen E EC_re cm ≤ 4225 * 562037024 := fun cm hq hn => by
    dsimp only [EC_re]
    rw [(compileComp_clampQueryCode_eq hw0 sessSmallTag qc E cm hq).1]
    exact (compLen_le_nodes E EC_c (by decide) hEL hECL cm).trans (Nat.mul_le_mul_left _ hn)
  obtain ⟨hFB1, hHB⟩ := outerSess_FB_HB_le (qep := qep) (q := q) hWin hℓ hW
  have hDes : ∀ t, cc.desLen t ≤ 1200 := fun t =>
    dynSessPhaseCodecCode_desLen_le (ℓ := ℓ) (Pt := Pt) (FB := outerFB ℓ n)
      (tD := outerSessTD n) (tS := outerSessTS ℓ) hw0 t
  have hSer : ∀ t, cc.serLen t ≤ 1200 := fun t =>
    dynSessPhaseCodecCode_serLen_le (ℓ := ℓ) (Pt := Pt) (FB := outerFB ℓ n)
      (tD := outerSessTD n) (tS := outerSessTS ℓ) hw0 t
  have hNbig : 1 + 1200 + 5 + 4225 * 562037024 + 7 + 2 + 1200 ≤ N := by norm_num [N]
  have hpc := nativeRC_pcCaps (cP := 2415) (FB := outerFB ℓ n) (HB := outerHB ℓ n)
    (dst := outerDst) (xI := outerSessXI ℓ) (xS := outerSessXS ℓ n q) (xF := outerSessXF)
    hN15 E EC_re R_re cc (dynSessPhaseCodecCode_small hw0 hwN hN512 (hPt.trans hN512) hℓN hFB1)
    (by omega) hHB (by dsimp only [outerDst, N]; norm_num)
    (by have := hDes (dynInTy .unit); have := hSer .unit; omega)
    (by have := hDes (e2eSessionCodec ℓ Pt).Q; have := hSer (e2eSessionCodec ℓ Pt).R; omega)
    (by have := hDes .bool; have := hSer .bool; omega)
    (by have := hDes (dynInTy .unit); have := hSer .unit
        have := hLenB R_re.init hSmRe.init (by omega); omega)
    (by have := hDes (e2eSessionCodec ℓ Pt).Q; have := hSer (e2eSessionCodec ℓ Pt).R
        have := hLenB R_re.handle hSmRe.handle (by omega); omega)
    (by have := hDes .bool; have := hSer .bool
        have := hLenB R_re.finish hSmRe.finish (by omega); omega)
  exact compileRedB_sessStaticOK_of (C := 4225) (cP := 2415) (D := 4) (Qr := 32)
    (Nn := 562037024) (Lw := 210763776) (Wop := 160000) (opW := sessSpqrOpWK ℓ Pt)
    E EC_c R_re rc hN15 (by norm_num [N]) hwN (by decide) hEW hECW hEL hECL
    hpc ⟨le_rfl, le_rfl, le_rfl⟩ ⟨hReqC R_re.init, hReqC R_re.handle, hReqC R_re.finish⟩
    hOpsRe hNodesRe hLitRe (by norm_num [N]) (by norm_num [N]) (by norm_num) (by norm_num)

end Computational.Proofs.WordRAM.Session.SimStaticCaps
