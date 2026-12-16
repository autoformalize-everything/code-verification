/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
import Computational.Proofs.WordRAM.Link.TransducerLink1

/-!
# Hybrid Classical Answer-Budget Bounds, Tag Checker, & Tight `sig`/`gdh` Linkers (`CanonKiHonAt`)

Defines `hybridShcrAnsBudget S` (`2^15` on `.genSPK`/`.initiate*`, `2^10` elsewhere), tag-mask
classification `keyIndQuery_hybridMasks`, 15-instruction fallback `hybridAnsCapFallbackCode`,
O(1)-skipping syntactic response-tag checker `compSmallB`, and tight `2^27` native linkers
`hybrid_sig_link_tight` / `hybrid_gdh_link_tight`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt OracleRAMTransducer RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec
  evalRAMPhase natFieldBits natToBits ramInstrBits ramWireMax unpackWords wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB PU32 Ty Var bundleT dhSecretsT
  drKeyT hdrT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface sidT)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBudget Setup gdhPrimQueryBudget gdhQueryBudget keyIndSpec primSpec
  sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (GapDhNativeRAMWithin GapSigNativeRAMWithin
  SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp projVal
  tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (gdh1KeyActiveKindStateTy gdhKindRoArm liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy
   sigGetFgAtomicE sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (gdh1KeyKindHandleCH sig1KeyKindHandleCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (atomicRNoneE dispatchKeyIndQ ren2 runAt2 shcrKindStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (fgSessCtrTy fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget roParsedShadowAtomicC
   simShadowAtomicTy)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_gdh_rawStats
  keyInd_sig_rawStats)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX (GdhStepStateShort
  canonKiTGdh_handle_short)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT (ki_gdh_fuels_okT ki_sig_fuels_okT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndQueryCapHypsT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (keyIndPqMFRedsTOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX (canonKiTSig_handle_short
  canonKiTSig_init_short_any kiTComp_gsupp_eq_kiTSupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (SigStateShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT (canonKiTGdh_init_short_any
  kiTGdh_phaseFacts_closed kiTSig_phaseFacts_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT
  (sigDdhAnsHonest_to_keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon (DrKeyShort KeyIndRespShort
  LegacyRespShort keyIndResp_encode_len_le_18000 kiTSupp_dispatchKeyIndQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (kiTComp kiTSupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (gdhIn_fit sigIn_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose (keyIndGdhCHT_closed
  keyIndSigCHT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (evalRAMPhase_honest_of_phaseOKG_iso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm1PhaseOK KeyIndBudgetClamped
  clampBudget keyIndAdvOK_clampBudget res1ForAbstract_of_canonArm1 two_pow_18_le_keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest KeyIndAdvOK
  RAMHandleLoopHonestResp SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds keyIndNIO
  pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ValidCapTarget exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_jump exec_load exec_store linkRegs not_isProtectedCapReg_sys regCur regOutLen regOutPtr
  regStage regTmp1 regTmp2 regTmp3 regZero sysReg sysReg_ne unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow ramExec)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (supportHonest)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlLinkGameCtx HndlRAMHandleChainHonestResp
  HndlRAMHandleLoopHonestResp HndlRes1 HndlTightCert1 hndl_gdh_link_tight_gen
  hndl_sig_link_tight_gen mkKeyIndLinkCtxAt)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At (FallbackSpecAt)

/-! ## §1. `hybridShcrAnsBudget S`, Tag Bitmasks, & 15-Instruction Fallback (`hybridAnsCapFallbackCode`) -/

/-- Tight per-query answer-bit budget shared across all three classical hybrid reductions
(`sig`, `gdh`, `shcr`): `2 ^ 15` on `.genSPK` / `.initiateOPK` / `.initiateNoOPK` (bundles and
headers `≤ 18,000` bits), `2 ^ 10` on every other query (keys/statuses `≤ 877` bits). -/
@[expose] def hybridShcrAnsBudget (S : Setup) : KeyIndQuery S → ℕ
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => 2 ^ 15
  | _ => 2 ^ 10

theorem hybridShcrAnsBudget_le_hndl (S : Setup) (b : QueryBudget) (n : ℕ) (q : KeyIndQuery S) :
    hybridShcrAnsBudget S q ≤ hndlKeyIndAnsBudget S b n q := by
  cases q <;> dsimp [hybridShcrAnsBudget, hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega

theorem hybridShcrAnsBudget_le_n {S : Setup} {n : ℕ} (hn : ramWireMin ≤ n) (q : KeyIndQuery S) :
    hybridShcrAnsBudget S q ≤ n := by
  unfold ramWireMin at hn; cases q <;> dsimp [hybridShcrAnsBudget] <;> omega

theorem hybridShcrAnsBudget_ge_1024 (S : Setup) (q : KeyIndQuery S) :
    2 ^ 10 ≤ hybridShcrAnsBudget S q := by
  cases q <;> dsimp [hybridShcrAnsBudget] <;> decide

theorem two_le_hybridShcrAnsBudget (S : Setup) (q : KeyIndQuery S) :
    2 ≤ hybridShcrAnsBudget S q :=
  le_trans (by decide) (hybridShcrAnsBudget_ge_1024 S q)

private theorem nat_and_eq_iff_testBit {x m v k : ℕ} (hm : m < 2 ^ k) (hv : v < 2 ^ k) :
    (x &&& m) = v ↔ ∀ i < k, (x.testBit i && m.testBit i) = v.testBit i := by
  refine ⟨fun h i _ => by rw [← h, Nat.testBit_and], fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.and_false]

private theorem testBit_mem0_of_unpackWords {w len base : ℕ} {mem : ℕ → ℕ} {bs : List Bool}
    (hw : 8 ≤ w) (hUnp : unpackWords w mem base len = bs) {k : ℕ} (hk8 : k < 8) (hkBs : k < bs.length) :
    (mem base).testBit k = bs[k] := by
  have hLen : len = bs.length := by
    have hL := unpackWords_length (w := w) (by omega) mem base len; rw [hUnp] at hL; exact hL.symm
  have hkLen : k < len := hLen ▸ hkBs
  have hG := unpackWords_getElem (w := w) (by omega) mem base len k hkLen
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero] at hG
  have hIdx : (unpackWords w mem base len)[k]'(by rw [unpackWords_length (by omega)]; exact hkLen) =
      bs[k] := by congr 1
  rw [← hG, hIdx]

private def keyIndTagBits : Fin 14 → List Bool
  | 0 => [false, false]
  | 1 => [true, true, false, false]
  | 2 => [true, false, true, true, false, false]
  | 3 => [true, true, true, true, false, false]
  | 4 => [true, false, true, false, true, true, false, false]
  | 5 => [true, true, true, false, true, true, false, false]
  | 6 => [true, false, true, true, true, true, false, false]
  | 7 => [true, true, true, true, true, true, false, false]
  | 8 => [true, false, true, false, true, false, true, true, false, false]
  | 9 => [true, true, true, false, true, false, true, true, false, false]
  | 10 => [true, false, true, true, true, false, true, true, false, false]
  | 11 => [true, true, true, true, true, false, true, true, false, false]
  | 12 => [true, false, true, false, true, true, true, true, false, false]
  | 13 => [true, true, true, false, true, true, true, true, false, false]

private theorem enc_eq_keyIndTagBits (k : Fin 14) : enc k.val = keyIndTagBits k := by
  fin_cases k <;> simp [enc, keyIndTagBits, BitCodec.encode, natToBits]

/-- Prefix-free 8-bit tag classification of the first packed word `mem[base]` of any encoded
`KeyIndQuery S` (shared by `hybridAnsCapFallback_spec` and `ClampResp`):
* `w0 &&& 63 = 13` iff `.genSPK`
* `w0 &&& 253 = 53` iff `.initiateOPK` or `.initiateNoOPK` -/
theorem keyIndQuery_hybridMasks {S : Setup} {w len base : ℕ} {mem : ℕ → ℕ}
    (hw : 8 ≤ w) (gq : KeyIndQuery S)
    (hUnp : unpackWords w mem base len = BitCodec.encode gq) :
    let w0 := mem base
    match gq with
    | .genSPK _ _ => (w0 &&& 63) = 13
    | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) = 53
    | _ => (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 := by
  intro w0
  have hPfx : ∀ (tag : Fin 14), (∃ rest, BitCodec.encode gq = enc tag.val ++ rest) →
      ∀ (k : ℕ) (hk8 : k < 8) (hkT : k < (keyIndTagBits tag).length),
        w0.testBit k = (keyIndTagBits tag)[k] := by
    rintro tag ⟨rest, hEq⟩ k hk8 hkT
    rw [enc_eq_keyIndTagBits tag] at hEq
    have hkBs : k < (BitCodec.encode gq).length := by rw [hEq, List.length_append]; omega
    rw [testBit_mem0_of_unpackWords hw hUnp hk8 hkBs]; simp only [hEq, List.getElem_append_left hkT]
  have hNe : ∀ (tag : Fin 14) (m v k : ℕ), k < 8 → k < (keyIndTagBits tag).length →
      (∃ rest, BitCodec.encode gq = enc tag.val ++ rest) →
      ((keyIndTagBits tag).getD k false && m.testBit k) ≠ v.testBit k → (w0 &&& m) ≠ v := by
    intro tag m v k hk8 hkT hEq hne heq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkT, Option.getD_some] at hne
    apply hne; rw [← hPfx tag hEq k hk8 hkT, ← Nat.testBit_and, heq]
  have hEqM : ∀ (tag : Fin 14) (m v nB : ℕ),
      (∃ rest, BitCodec.encode gq = enc tag.val ++ rest) →
      (m < 2 ^ nB ∧ v < 2 ^ nB ∧ nB ≤ 8 ∧ nB ≤ (keyIndTagBits tag).length ∧
        ∀ i < nB, ((keyIndTagBits tag).getD i false && m.testBit i) = v.testBit i) →
      (w0 &&& m) = v := fun tag m v nB hEq ⟨hm, hv, hn8, hnL, hAll⟩ =>
    (nat_and_eq_iff_testBit hm hv).2 fun i hi => by
      have hG : (keyIndTagBits tag).getD i false = (keyIndTagBits tag)[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hPfx tag hEq i (by omega) (by omega), ← hG]; exact hAll i hi
  have hPair : ∀ (tag : Fin 14) (k1 k2 : ℕ), (∃ r, BitCodec.encode gq = enc tag.val ++ r) →
      (k1 < 8 ∧ k1 < (keyIndTagBits tag).length ∧ k2 < 8 ∧ k2 < (keyIndTagBits tag).length ∧
        ((keyIndTagBits tag).getD k1 false && (63 : ℕ).testBit k1) ≠ (13 : ℕ).testBit k1 ∧
        ((keyIndTagBits tag).getD k2 false && (253 : ℕ).testBit k2) ≠ (53 : ℕ).testBit k2) →
      (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) ≠ 53 :=
    fun tag k1 k2 hE ⟨a, b, c, d, h1, h2⟩ => ⟨hNe tag 63 13 k1 a b hE h1, hNe tag 253 53 k2 c d hE h2⟩
  have hInit : ∀ (tag : Fin 14) (k1 : ℕ), (∃ r, BitCodec.encode gq = enc tag.val ++ r) →
      (k1 < 8 ∧ k1 < (keyIndTagBits tag).length ∧
        ((keyIndTagBits tag).getD k1 false && (63 : ℕ).testBit k1) ≠ (13 : ℕ).testBit k1 ∧
        253 < 2 ^ 8 ∧ 53 < 2 ^ 8 ∧ 8 ≤ 8 ∧ 8 ≤ (keyIndTagBits tag).length ∧
        ∀ i < 8, ((keyIndTagBits tag).getD i false && (253 : ℕ).testBit i) = (53 : ℕ).testBit i) →
      (w0 &&& 63) ≠ 13 ∧ (w0 &&& 253) = 53 :=
    fun tag k1 hE ⟨a, b, h1, h2⟩ => ⟨hNe tag 63 13 k1 a b hE h1, hEqM tag 253 53 8 hE h2⟩
  cases gq with
  | initPrin _ => exact hPair 0 0 0 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | corruptIK _ => exact hPair 1 2 2 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | genSPK _ _ => exact hEqM 2 63 13 6 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | genOPK _ _ _ => exact hPair 3 1 4 ⟨_, by simp [BitCodec.encode, List.append_assoc]; rfl⟩ (by decide)
  | initiateOPK _ _ _ => exact hInit 4 4 ⟨_, by simp [BitCodec.encode, List.append_assoc]; rfl⟩ (by decide)
  | initiateNoOPK _ _ _ => exact hInit 5 1 ⟨_, by simp [BitCodec.encode, List.append_assoc]; rfl⟩ (by decide)
  | acceptOPK _ _ _ _ => exact hPair 6 4 3 ⟨_, by simp [BitCodec.encode, List.append_assoc]; rfl⟩ (by decide)
  | acceptNoOPK _ _ _ _ => exact hPair 7 1 3 ⟨_, by simp [BitCodec.encode, List.append_assoc]; rfl⟩ (by decide)
  | testSession _ => exact hPair 8 4 6 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | roQuery _ => exact hPair 9 1 6 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | revealDhSecrets => exact hPair 10 4 6 ⟨[], by simp [BitCodec.encode]⟩ (by decide)
  | revealSessionKey _ => exact hPair 11 1 6 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | registerKey _ => exact hPair 12 4 6 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)
  | revealSpkSk _ _ => exact hPair 13 1 6 ⟨_, by simp [BitCodec.encode]; rfl⟩ (by decide)

/-- 15-instruction per-query answer-budget dispatcher for `hybridShcrAnsBudget S`
(`fallbackLen = 15 ≤ 21`, `fallbackSteps = 15 ≤ 64`, `≤ 4096` bits). -/
@[expose] def hybridAnsCapFallbackCode {r_R r_A : ℕ} (dfltBase : ℕ) (basePC : ℕ) :
    RAMProgram (linkRegs r_R (r_A + 1)) :=
  [ .load regTmp3 regStage,
    .const regTmp1 63,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 13,
    .branch (.eq regTmp2 regTmp1) (basePC + 13),
    .const regTmp1 253,
    .bin .and regTmp2 regTmp3 regTmp1,
    .const regTmp1 53,
    .branch (.eq regTmp2 regTmp1) (basePC + 13),
    .const regOutPtr dfltBase,
    .store regOutPtr regZero,
    .const regOutLen 2,
    .jump (basePC + 15),
    .const regTmp1 (2 ^ 15),
    .branch (.lt regTmp1 regOutLen) (basePC + 9) ]

private theorem unpackWords_zero_two {w dfltBase : ℕ} (hw : 2 ≤ w) (m : ℕ → ℕ) :
    unpackWords w (Function.update m dfltBase 0) dfltBase 2 = [false, false] := by
  have hL := unpackWords_length (w := w) (by omega) (Function.update m dfltBase 0) dfltBase 2
  refine List.ext_getElem (by simp [hL]) fun i hi1 _ => ?_
  have hi2 : i < 2 := by omega
  rw [unpackWords_getElem (by omega) _ _ 2 i hi2, Nat.div_eq_of_lt (by omega), Nat.add_zero,
    Function.update_self, Nat.zero_testBit]
  interval_cases i <;> rfl

section
attribute [local irreducible] natFieldBits

private theorem hybridAnsCapFallback_bits_le {r_R r_A : ℕ}
    (dfltBase basePC : ℕ) (hDflt : dfltBase < 2 ^ 192) (hPC192 : basePC + 15 < 2 ^ 192) :
    ((hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC).map ramInstrBits).sum ≤
      4096 := by
  have hR : ∀ k (hk : k < 22),
      natFieldBits (sysReg (r_R := r_R) (r_A := r_A + 1) k hk).val ≤ 12 := fun _ hk =>
    (natFieldBits_le_of_lt_pow (k := 5) (by simp [sysReg]; omega)).trans (by decide)
  have hP : ∀ x < 2 ^ 192, natFieldBits x ≤ 386 := fun _ hx =>
    (natFieldBits_le_of_lt_pow hx).trans (by decide)
  have hC : ∀ (v k : ℕ), v < 2 ^ k → natFieldBits v ≤ 2 * k + 2 := fun _ _ => natFieldBits_le_of_lt_pow
  have hR0 := hR 0 (by decide); have hR5 := hR 5 (by decide); have hR14 := hR 14 (by decide)
  have hR15 := hR 15 (by decide); have hR16 := hR 16 (by decide); have hR17 := hR 17 (by decide); have hR18 := hR 18 (by decide)
  have hP0 := hP dfltBase hDflt; have hP9 := hP (basePC + 9) (by omega)
  have hP13 := hP (basePC + 13) (by omega); have hP15 := hP (basePC + 15) (by omega)
  have hC63 := hC 63 6 (by decide); have hC13 := hC 13 4 (by decide); have hC253 := hC 253 8 (by decide)
  have hC53 := hC 53 6 (by decide); have hC2 := hC 2 2 (by decide); have hC15 := hC (2 ^ 15) 16 (by decide)
  simp only [hybridAnsCapFallbackCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ramInstrBits, regZero, regStage, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3]
  linarith

end

section HybridFallback

variable {S : Setup} {r_R r_A : ℕ} {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {w stageBase dfltBase maxTime basePC : ℕ} {p : RAMProgram (linkRegs r_R (r_A + 1))}

private def HybridFbPost (w stageBase dfltBase maxTime basePC : ℕ)
    (p : RAMProgram (linkRegs r_R (r_A + 1))) (gq : KeyIndQuery S) (out_R : List Bool)
    (decR : KeyIndQuery S → List Bool → KeyIndResponse) (c cStart : RAMCfg (linkRegs r_R (r_A + 1))) : Prop :=
  ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (ans_eff : KeyIndResponse),
    ramExec (spec := W) w p maxTime cStart = ramExec (spec := W) w p maxTime c' ∧
    c'.pc = basePC + 15 ∧ ShortAnsAt (keyIndSpec S) (hybridShcrAnsBudget S) gq ans_eff ∧
    (out_R.length ≤ hybridShcrAnsBudget S gq → ans_eff = decR gq out_R) ∧
    c'.data.regs regOutLen ≤ hybridShcrAnsBudget S gq ∧
    BitCodec.encode gq ++ unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
      BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
    ((c'.data.regs regOutPtr = c.data.regs regOutPtr ∧ c'.data.regs regOutLen = c.data.regs regOutLen) ∨
     (dfltBase ≤ c'.data.regs regOutPtr ∧ c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + 1)) ∧
    (∀ addr, (addr < dfltBase ∨ dfltBase + 1 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
    c'.queries = c.queries ∧
    c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪ Finset.Ico dfltBase (dfltBase + 1) ∧
    c'.time ≤ c.time + 15 ∧
    ∀ rg : Fin (linkRegs r_R (r_A + 1)),
      rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) → c'.data.regs rg = c.data.regs rg

private theorem hybridFb_runFallback {gq : KeyIndQuery S} {out_R : List Bool}
    {decR : KeyIndQuery S → List Bool → KeyIndResponse} {c cF : RAMCfg (linkRegs r_R (r_A + 1))}
    (hw : 64 ≤ w)
    (hAt : ∀ i (hi : i < 15) {pc' : ℕ}, pc' = basePC + i →
      p[pc']? = some (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC)[i])
    (hDfltFit : dfltBase + 1 < 2 ^ w) (hTime : c.time + 15 ≤ maxTime) (hZ : c.data.regs regZero = 0)
    (hFpc : cF.pc = basePC + 9) (hFmem : cF.data.mem = c.data.mem) (hFq : cF.queries = c.queries)
    (hFt : cF.time ≤ c.time + 11) (hFtch : cF.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1))
    (hFregs : ∀ rg : Fin (linkRegs r_R (r_A + 1)),
      rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) → cF.data.regs rg = c.data.regs rg)
    (hGt : hybridShcrAnsBudget S gq < out_R.length) :
    HybridFbPost (W := W) w stageBase dfltBase maxTime basePC p gq out_R decR c cF := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hNe_OP_Z : (regOutPtr (r_R := r_R) (r_A := r_A + 1)) ≠ regZero := sysReg_ne (by decide)
  have hNe_OL_OP : (regOutLen (r_R := r_R) (r_A := r_A + 1)) ≠ regOutPtr := sysReg_ne (by decide)
  have hFZ : cF.data.regs regZero = 0 :=
    (hFregs regZero (by simp [regZero, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, sysReg_ne])).trans hZ
  have hs9 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) cF
    (hAt 9 (by decide) hFpc) (show Fits w dfltBase by unfold Fits; omega) (by omega)
  let cF1 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨cF.pc + 1, cF.data.set regOutPtr dfltBase, cF.time + 1, cF.queries, cF.touched⟩
  have hs10 := exec_store (spec := W) (w := w) (p := p) (maxTime := maxTime) (addr := dfltBase) (v := 0) cF1
    (hAt 10 (by decide) (by dsimp [cF1]; omega)) (by simp [cF1, RAMData.set])
    (by simp [cF1, RAMData.set, Function.update_of_ne hNe_OP_Z.symm, hFZ]) (by dsimp [cF1]; omega)
  let cF2 : RAMCfg (linkRegs r_R (r_A + 1)) :=
    ⟨cF1.pc + 1, ⟨cF1.data.regs, Function.update cF1.data.mem dfltBase 0⟩, cF1.time + 1, cF1.queries, insert dfltBase cF1.touched⟩
  have hs11 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) cF2
    (hAt 11 (by decide) (by dsimp [cF2, cF1]; omega)) (lt_of_lt_of_le (by decide : 2 < 2 ^ 64) hPow64) (by dsimp [cF2, cF1]; omega)
  let cF3 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨cF2.pc + 1, cF2.data.set regOutLen 2, cF2.time + 1, cF2.queries, cF2.touched⟩
  have hs12 := exec_jump (spec := W) (w := w) (p := p) (maxTime := maxTime) cF3
    (hAt 12 (by decide) (by dsimp [cF3, cF2, cF1]; omega)) (by dsimp [cF3, cF2, cF1]; omega)
  have hP : cF3.data.regs regOutPtr = dfltBase := by
    simp [cF3, cF2, cF1, RAMData.set, Function.update_of_ne hNe_OL_OP.symm]
  have hL : cF3.data.regs regOutLen = 2 := by simp [cF3, RAMData.set]
  have h1024 := hybridShcrAnsBudget_ge_1024 S gq
  refine ⟨_, .noneResp, hs9.trans (hs10.trans (hs11.trans hs12)), rfl, ?_,
    fun hle => absurd hle (by omega), by dsimp only; rw [hL]; omega, ?_, ?_, ?_, hFq, ?_,
    by dsimp [cF3, cF2, cF1]; omega, ?_⟩
  · unfold ShortAnsAt
    have hNL : (BitCodec.encode KeyIndResponse.noneResp).length = 2 := by simp [BitCodec.encode, enc, natToBits]
    change (BitCodec.encode gq ++ BitCodec.encode KeyIndResponse.noneResp).length ≤ _; rw [List.length_append, hNL]; omega
  · dsimp only; rw [hP, hL]; dsimp only [cF3, cF2, RAMData.set]; rw [unpackWords_zero_two (by omega)]
    change BitCodec.encode gq ++ [false, false] = BitCodec.encode gq ++ BitCodec.encode KeyIndResponse.noneResp
    simp [BitCodec.encode, enc, natToBits]
  · right
    have hWF2 : wordsFor w 2 = 1 := by
      simp only [wordsFor, show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    dsimp only; rw [hP, hL, hWF2]; exact ⟨le_rfl, le_rfl⟩
  · intro addr hOut; dsimp only [cF3, cF2, cF1, RAMData.set]; rw [Function.update_of_ne (by omega), hFmem]
  · intro a ha; dsimp only [cF3, cF2, cF1] at ha; rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha'
    · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    · exact Finset.mem_union_left _ (hFtch ha')
  · intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    dsimp only [cF3, cF2, cF1, RAMData.set]
    rw [Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]; exact hFregs rg (by simp [hrg])

private theorem hybridFb_runCheck15 {gq : KeyIndQuery S} {out_R : List Bool}
    {decR : KeyIndQuery S → List Bool → KeyIndResponse} {c cK : RAMCfg (linkRegs r_R (r_A + 1))}
    (hw : 64 ≤ w)
    (hAt : ∀ i (hi : i < 15) {pc' : ℕ}, pc' = basePC + i →
      p[pc']? = some (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC)[i])
    (hEncPair : BitCodec.encode gq ++ out_R = BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', (keyIndSpec S).Range q'))
    (hOutUnp : unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R)
    (hDfltFit : dfltBase + 1 < 2 ^ w) (hTime : c.time + 15 ≤ maxTime) (hZ : c.data.regs regZero = 0)
    (hKpc : cK.pc = basePC + 13) (hKmem : cK.data.mem = c.data.mem) (hKq : cK.queries = c.queries)
    (hKt : cK.time ≤ c.time + 9) (hKtch : cK.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1))
    (hKregs : ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → cK.data.regs rg = c.data.regs rg)
    (hBud : hybridShcrAnsBudget S gq = 2 ^ 15) :
    HybridFbPost (W := W) w stageBase dfltBase maxTime basePC p gq out_R decR c cK := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hOutLenEq : out_R.length = c.data.regs regOutLen := by rw [← hOutUnp, unpackWords_length (by omega)]
  have hs13 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) cK
    (hAt 13 (by decide) hKpc) (lt_of_lt_of_le (by decide : 2 ^ 15 < 2 ^ 64) hPow64) (by omega)
  let cK1 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨cK.pc + 1, cK.data.set regTmp1 (2 ^ 15), cK.time + 1, cK.queries, cK.touched⟩
  have hKeep : ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → cK1.data.regs rg = c.data.regs rg :=
    fun rg h1 h2 h3 => by simp only [cK1, RAMData.set, Function.update_of_ne h1]; exact hKregs rg h1 h2 h3
  have hT1 : cK1.data.regs regTmp1 = 2 ^ 15 := by simp [cK1, RAMData.set]
  have hOL : cK1.data.regs regOutLen = c.data.regs regOutLen :=
    hKeep regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hOP : cK1.data.regs regOutPtr = c.data.regs regOutPtr :=
    hKeep regOutPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hRegs1 : ∀ rg : Fin (linkRegs r_R (r_A + 1)),
      rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) → cK1.data.regs rg = c.data.regs rg :=
    fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                     exact hKeep rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1
  by_cases hLt : 2 ^ 15 < c.data.regs regOutLen
  · have hs14 := exec_branch_lt_true (spec := W) (w := w) (p := p) (maxTime := maxTime) cK1
      (hAt 14 (by decide) (by dsimp [cK1]; omega)) (by rw [hT1, hOL]; exact hLt) (by dsimp [cK1]; omega)
    obtain ⟨c', ans_eff, hFexec, hRest⟩ := hybridFb_runFallback (S := S) (W := W) (gq := gq) (out_R := out_R) (decR := decR)
      hw hAt hDfltFit hTime hZ (cF := ⟨basePC + 9, cK1.data, cK1.time + 1, cK1.queries, cK1.touched⟩)
      rfl hKmem hKq (by dsimp [cK1]; omega) hKtch hRegs1 (by omega)
    exact ⟨c', ans_eff, hs13.trans (hs14.trans hFexec), hRest⟩
  · have hs14 := exec_branch_lt_false (spec := W) (w := w) (p := p) (maxTime := maxTime) cK1
      (hAt 14 (by decide) (by dsimp [cK1]; omega)) (by rw [hT1, hOL]; omega) (by dsimp [cK1]; omega)
    refine ⟨_, decR gq out_R, hs13.trans hs14, by dsimp [cK1]; omega,
      by unfold ShortAnsAt; rw [← hEncPair, List.length_append]; omega, fun _ => rfl,
      by dsimp only; rw [hOL]; omega,
      by dsimp only; rw [hOP, hOL]; dsimp only [cK1, RAMData.set]; rw [hKmem, hOutUnp, hEncPair],
      Or.inl ⟨hOP, hOL⟩, fun _ _ => hKmem ▸ rfl, hKq, Finset.Subset.trans hKtch Finset.subset_union_left,
      by dsimp [cK1]; omega, hRegs1⟩

private theorem hybridFb_maskCmp {c₀ : RAMCfg (linkRegs r_R (r_A + 1))} {m v : ℕ}
    (hw : 64 ≤ w) (hm : m < 2 ^ 16) (hv : v < 2 ^ 16) (hTime : c₀.time + 3 ≤ maxTime)
    (hi0 : p[c₀.pc]? = some (.const regTmp1 m)) (hi1 : p[c₀.pc + 1]? = some (.bin .and regTmp2 regTmp3 regTmp1))
    (hi2 : p[c₀.pc + 2]? = some (.const regTmp1 v)) :
    let w0 := c₀.data.regs regTmp3
    ∃ c' : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := W) w p maxTime c₀ = ramExec (spec := W) w p maxTime c' ∧
      c'.pc = c₀.pc + 3 ∧ c'.time = c₀.time + 3 ∧ c'.data.mem = c₀.data.mem ∧ c'.queries = c₀.queries ∧
      c'.touched = c₀.touched ∧ c'.data.regs regTmp2 = w0 &&& m ∧ c'.data.regs regTmp1 = v ∧
      ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c₀.data.regs rg := by
  intro w0
  have hF1 : ∀ x < 2 ^ 16, Fits w x := fun _ hx =>
    lt_of_lt_of_le hx (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw))
  have hs0 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) c₀ hi0 (hF1 m hm) (by omega)
  let c1 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨c₀.pc + 1, c₀.data.set regTmp1 m, c₀.time + 1, c₀.queries, c₀.touched⟩
  have hs1 := exec_bin (spec := W) (w := w) (p := p) (maxTime := maxTime) c1 hi1
    (show MainSecurity.RAMBinOp.and.eval (c1.data.regs regTmp3) (c1.data.regs regTmp1) = w0 &&& m by
      have hNe31 : (regTmp3 : Fin (linkRegs r_R (r_A + 1))) ≠ regTmp1 := sysReg_ne (by decide)
      simp [c1, RAMData.set, MainSecurity.RAMBinOp.eval, Function.update_of_ne hNe31, w0])
    (lt_of_le_of_lt Nat.and_le_right (hF1 m hm)) (by dsimp [c1]; omega)
  let c2 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨c1.pc + 1, c1.data.set regTmp2 (w0 &&& m), c1.time + 1, c1.queries, c1.touched⟩
  have hs2 := exec_const (spec := W) (w := w) (p := p) (maxTime := maxTime) c2
    (by simpa [c2, c1, Nat.add_assoc] using hi2) (hF1 v hv) (by dsimp [c2, c1]; omega)
  have hNe21 : (regTmp2 : Fin (linkRegs r_R (r_A + 1))) ≠ regTmp1 := sysReg_ne (by decide)
  refine ⟨_, hs0.trans (hs1.trans hs2), rfl, rfl, rfl, rfl, rfl,
    by simp [c2, RAMData.set, Function.update_of_ne hNe21],
    by simp [RAMData.set], fun rg h1 h2 => by
      simp [c2, c1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]⟩

private theorem hybridFb_prefix {c : RAMCfg (linkRegs r_R (r_A + 1))} (hw : 64 ≤ w)
    (hAt : ∀ i (hi : i < 15) {pc' : ℕ}, pc' = basePC + i →
      p[pc']? = some (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC)[i])
    (hpc : c.pc = basePC) (hStg : c.data.regs regStage = stageBase) (hTime : c.time + 15 ≤ maxTime) :
    let w0 := c.data.mem stageBase
    ∃ c4 : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := W) w p maxTime c = ramExec (spec := W) w p maxTime c4 ∧
      c4.pc = basePC + 4 ∧ c4.time = c.time + 4 ∧ c4.data.mem = c.data.mem ∧ c4.queries = c.queries ∧
      c4.touched = insert stageBase c.touched ∧ c4.data.regs regTmp2 = w0 &&& 63 ∧ c4.data.regs regTmp1 = 13 ∧
      (∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c4.data.regs rg = c.data.regs rg) ∧
      ((w0 &&& 63) ≠ 13 →
        ∃ c8 : RAMCfg (linkRegs r_R (r_A + 1)),
          ramExec (spec := W) w p maxTime c4 = ramExec (spec := W) w p maxTime c8 ∧
          c8.pc = basePC + 8 ∧ c8.time = c.time + 8 ∧ c8.data.mem = c.data.mem ∧ c8.queries = c.queries ∧
          c8.touched = insert stageBase c.touched ∧ c8.data.regs regTmp2 = w0 &&& 253 ∧ c8.data.regs regTmp1 = 53 ∧
          ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c8.data.regs rg = c.data.regs rg) := by
  intro w0
  have hs0 := exec_load (spec := W) (w := w) (p := p) (maxTime := maxTime) c (hAt 0 (by decide) hpc) hStg rfl (by omega)
  let c1 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨c.pc + 1, c.data.set regTmp3 w0, c.time + 1, c.queries, insert stageBase c.touched⟩
  obtain ⟨c4, h14, h4pc, h4t, h4m, h4q, h4tch, h4t2, h4t1, h4r⟩ :=
    hybridFb_maskCmp (W := W) (maxTime := maxTime) (c₀ := c1) (m := 63) (v := 13) hw (by decide) (by decide) (by dsimp [c1]; omega)
      (hAt 1 (by decide) (by dsimp [c1]; omega)) (hAt 2 (by decide) (by dsimp [c1]; omega))
      (hAt 3 (by decide) (by dsimp [c1]; omega))
  have h1t3 : c1.data.regs regTmp3 = w0 := by simp [c1, RAMData.set]
  rw [h1t3] at h4t2
  have h4t3 : c4.data.regs regTmp3 = w0 := by rw [h4r regTmp3 (sysReg_ne (by decide)) (sysReg_ne (by decide)), h1t3]
  have hR4 : ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ regTmp3 → c4.data.regs rg = c.data.regs rg :=
    fun rg h1 h2 h3 => by rw [h4r rg h1 h2]; simp [c1, RAMData.set, Function.update_of_ne h3]
  refine ⟨c4, hs0.trans h14, (by dsimp [c1] at h4pc; omega), (by dsimp [c1] at h4t; omega),
    h4m, h4q, h4tch, h4t2, h4t1, hR4, fun hNe13 => ?_⟩
  have hs4 := exec_branch_eq_false (spec := W) (w := w) (p := p) (maxTime := maxTime) c4
    (hAt 4 (by decide) (by dsimp [c1] at h4pc; omega)) (by rw [h4t2, h4t1]; exact hNe13) (by dsimp [c1] at h4t; omega)
  let c5 : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨c4.pc + 1, c4.data, c4.time + 1, c4.queries, c4.touched⟩
  obtain ⟨c8, h58, h8pc, h8t, h8m, h8q, h8tch, h8t2, h8t1, h8r⟩ :=
    hybridFb_maskCmp (W := W) (maxTime := maxTime) (c₀ := c5) (m := 253) (v := 53) hw (by decide) (by decide) (by dsimp [c5, c1] at h4t ⊢; omega)
      (hAt 5 (by decide) (by dsimp [c5, c1] at h4pc ⊢; omega)) (hAt 6 (by decide) (by dsimp [c5, c1] at h4pc ⊢; omega))
      (hAt 7 (by decide) (by dsimp [c5, c1] at h4pc ⊢; omega))
  refine ⟨c8, hs4.trans h58, (by dsimp [c5, c1] at h8pc h4pc; omega), (by dsimp [c5, c1] at h8t h4t; omega),
    h8m.trans h4m, h8q.trans h4q, h8tch.trans h4tch, by simpa [c5, h4t3] using h8t2, h8t1,
    fun rg h1 h2 h3 => by rw [h8r rg h1 h2]; exact hR4 rg h1 h2 h3⟩

end HybridFallback

/-- Full `FallbackSpecAt` certificate for `hybridAnsCapFallbackCode` against `hybridShcrAnsBudget S`
at `nAnsMin = 2 ^ 10` and `maxAns = n` (`ramWireMin ≤ n`). -/
theorem hybridAnsCapFallback_spec (S : Setup) {r_R r_A : ℕ}
    (w n stageBase dfltBase : ℕ) (hw : 64 ≤ w) (hn : ramWireMin ≤ n) :
    FallbackSpecAt (r_R := r_R) (r_A := r_A) (keyIndSpec S) w (2 ^ 10) n stageBase dfltBase
      1 15 15 (hybridShcrAnsBudget S) (hybridAnsCapFallbackCode dfltBase) where
  len_eq _ := rfl
  steps_le := by decide
  dfltWords_pos := le_rfl
  ans_ge_min := hybridShcrAnsBudget_ge_1024 S
  ans_le_max := hybridShcrAnsBudget_le_n hn
  cap_inert basePC bootDonePC dLen dPCs hBoot hDisj instr hMem := by
    have hV : ∀ k ≤ 15, ValidCapTarget bootDonePC dLen dPCs (basePC + k) := fun k hk =>
      ⟨by omega, fun dPC hd hIn => by rcases hDisj dPC hd with h | h <;> omega⟩
    simp only [hybridAnsCapFallbackCode, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      first | trivial | exact hV _ (by decide)
  bits_le basePC _ hDflt hPC192 := hybridAnsCapFallback_bits_le dfltBase basePC hDflt hPC192
  exec {ιW W _ _ maxTime p} basePC hProg gq out_R decR hEncPair c hpc hZ _ _ hStg hOver
      hStgUnp hOutUnp hDfltFit hTime := by
    have hAt : ∀ i (hi : i < 15) {pc' : ℕ}, pc' = basePC + i →
        p[pc']? = some (hybridAnsCapFallbackCode (r_R := r_R) (r_A := r_A) dfltBase basePC)[i] :=
      fun i hi _ hEq => hEq ▸ by
        simpa [List.getElem?_eq_getElem (show i < (hybridAnsCapFallbackCode dfltBase basePC).length by
          simpa [hybridAnsCapFallbackCode] using hi)] using hProg i hi
    have hTch0 : insert stageBase c.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) := by
      intro a ha; rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha'
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      · exact Finset.mem_union_left _ ha'
    obtain ⟨c4, hPfx0, h4pc, h4t, h4m, h4q, h4tch, h4t2, h4t1, h4regs, step4to7⟩ :=
      hybridFb_prefix (W := W) hw hAt hpc hStg hTime
    have hOutLenEq : out_R.length = c.data.regs regOutLen := by
      rw [← hOutUnp, unpackWords_length (by omega)]
    have hCase : (hybridShcrAnsBudget S gq = 2 ^ 15 ∧
        ((c.data.mem stageBase &&& 63) = 13 ∨ ((c.data.mem stageBase &&& 63) ≠ 13 ∧ (c.data.mem stageBase &&& 253) = 53))) ∨
        (hybridShcrAnsBudget S gq = 2 ^ 10 ∧ (c.data.mem stageBase &&& 63) ≠ 13 ∧ (c.data.mem stageBase &&& 253) ≠ 53) := by
      have hM := keyIndQuery_hybridMasks (by omega) gq hStgUnp; dsimp only at hM
      cases gq with
      | genSPK _ _ => exact Or.inl ⟨rfl, Or.inl hM⟩
      | initiateOPK _ _ _ | initiateNoOPK _ _ _ => exact Or.inl ⟨rfl, Or.inr hM⟩
      | initPrin _ | corruptIK _ | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
      | testSession _ | roQuery _ | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
          exact Or.inr ⟨rfl, hM⟩
    rcases hCase with ⟨hBud, h13 | ⟨hNe13, h53⟩⟩ | ⟨hBud, hNe13, hNe53⟩
    · have hs4 := exec_branch_eq_true (spec := W) (w := w) (p := p) (maxTime := maxTime) c4
        (hAt 4 (by decide) h4pc) (by rw [h4t2, h4t1]; exact h13) (by omega)
      obtain ⟨c', ans_eff, hRest⟩ := hybridFb_runCheck15 (W := W) hw hAt hEncPair hOutUnp hDfltFit hTime hZ
        (cK := ⟨basePC + 13, c4.data, c4.time + 1, c4.queries, c4.touched⟩)
        rfl h4m h4q (by dsimp only; omega) (h4tch ▸ hTch0) h4regs hBud
      exact ⟨c', ans_eff, hPfx0.trans (hs4.trans hRest.1), hRest.2⟩
    · obtain ⟨c8, h48, h8pc, h8t, h8m, h8q, h8tch, h8t2, h8t1, h8regs⟩ := step4to7 hNe13
      have hs8 := exec_branch_eq_true (spec := W) (w := w) (p := p) (maxTime := maxTime) c8
        (hAt 8 (by decide) h8pc) (by rw [h8t2, h8t1]; exact h53) (by omega)
      obtain ⟨c', ans_eff, hRest⟩ := hybridFb_runCheck15 (W := W) hw hAt hEncPair hOutUnp hDfltFit hTime hZ
        (cK := ⟨basePC + 13, c8.data, c8.time + 1, c8.queries, c8.touched⟩)
        rfl h8m h8q (by dsimp only; omega) (h8tch ▸ hTch0) h8regs hBud
      exact ⟨c', ans_eff, hPfx0.trans (h48.trans (hs8.trans hRest.1)), hRest.2⟩
    · obtain ⟨c8, h48, h8pc, h8t, h8m, h8q, h8tch, h8t2, h8t1, h8regs⟩ := step4to7 hNe13
      have hs8 := exec_branch_eq_false (spec := W) (w := w) (p := p) (maxTime := maxTime) c8
        (hAt 8 (by decide) h8pc) (by rw [h8t2, h8t1]; exact hNe53) (by omega)
      obtain ⟨c', ans_eff, hRest⟩ := hybridFb_runFallback (S := S) (W := W) (gq := gq)
        (out_R := out_R) (decR := decR) hw hAt hDfltFit hTime hZ
        (cF := ⟨c8.pc + 1, c8.data, c8.time + 1, c8.queries, c8.touched⟩)
        (by dsimp only; omega) h8m h8q (by dsimp only; omega) (h8tch ▸ hTch0)
        (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                          exact h8regs rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1) (by omega)
      exact ⟨c', ans_eff, hPfx0.trans (h48.trans (hs8.trans hRest.1)), hRest.2⟩

/-! ## §2. `SmallTagKeyIndResp` & `keyIndRespShort_encode_len_le_hybrid` -/

/-- Query classifier: `false` on the 3 bundle/header queries (`.genSPK`, `.initiateOPK`,
`.initiateNoOPK`, budget `2 ^ 15`), `true` on the remaining 11 small-response queries (`2 ^ 10`). -/
@[expose] def isSmallKeyIndQuery {S : Setup} : KeyIndQuery S → Bool
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => false
  | _ => true

/-- Response tag predicate ruling out the 3 large constructors (`.bundleResp`, `.hdrResp`,
`.initUnfreshResp`) and `.dhSecretsResp`. -/
@[expose] def SmallTagKeyIndResp : (keyIndRT (ℓ := 0) (Pt := Empty)).denote → Prop
  | .inr (.inr (.inr (.inr (.inl _)))) => False
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | _ => True

/-- Every `KeyIndRespShort` response whose tag satisfies `SmallTagKeyIndResp` on small queries
encodes in `≤ hybridShcrAnsBudget S q` bits (`≤ 877 ≤ 1024` on small queries, `≤ 18000 ≤ 32768`
on large queries). -/
theorem keyIndRespShort_encode_len_le_hybrid {S : Setup} (q : KeyIndQuery S)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : KeyIndRespShort v)
    (hSmall : isSmallKeyIndQuery q = true → SmallTagKeyIndResp v) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q v)).length ≤ hybridShcrAnsBudget S q := by
  by_cases hs : isSmallKeyIndQuery q = true
  · have hTag := hSmall hs
    rw [show hybridShcrAnsBudget S q = 2 ^ 10 by cases q <;> simp [isSmallKeyIndQuery, hybridShcrAnsBudget] at hs ⊢]
    have b_len : ∀ bs : Bytes, (BitCodec.encode bs).length = 9 * bs.length + 1 := bytes_encode_length
    have tag_len : ∀ k : ℕ, k ≤ 10 → (BitCodec.encode k).length ≤ 12 := fun k hk => by
      interval_cases k <;> simp [BitCodec.encode, natToBits]
    have h1b : ∀ k (a : Bytes), k ≤ 10 → a.length ≤ 32 →
        (BitCodec.encode k ++ BitCodec.encode a).length ≤ 2 ^ 10 := fun k a hk ha => by
      have := tag_len k hk; have := b_len a; simp only [List.length_append]; omega
    have h2b : ∀ k (a b : Bytes), k ≤ 10 → a.length ≤ 32 → b.length ≤ 32 →
        (BitCodec.encode k ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 2 ^ 10 := fun k a b hk ha hb => by
      have := tag_len k hk; have := b_len a; have := b_len b; simp only [List.length_append]; omega
    rcases v with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bu | hd | ⟨dk, hd⟩ | u7 | ⟨rk, ck, pqk⟩ | dh | sk
    · cases u0; exact (tag_len 0 (by decide)).trans (by decide)
    · exact h2b 1 a b (by decide) hv.1 hv.2
    · exact h1b 2 pk (by decide) hv
    · exact h2b 3 a b (by decide) hv.1 hv.2
    · exact False.elim hTag
    · exact False.elim hTag
    · exact False.elim hTag
    · cases u7; exact (tag_len 7 (by decide)).trans (by decide)
    · obtain ⟨d1, d2, d3⟩ := hv
      dsimp only [projVal, SignalPqxdh.LegacyCosted.drKeyT, SignalPqxdh.AtomicLift.projBase] at d1 d2 d3
      have hT := tag_len 8 (by decide); have h1 := b_len rk; have h2 := b_len ck; have h3 := b_len pqk
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pqk)).length ≤ 2 ^ 10
      simp only [List.length_append]; omega
    · exact False.elim hTag
    · exact h1b 10 sk (by decide) hv
  · rw [show hybridShcrAnsBudget S q = 2 ^ 15 by cases q <;> simp [isSmallKeyIndQuery, hybridShcrAnsBudget] at hs ⊢]
    exact (keyIndResp_encode_len_le_18000 q hv).trans (by decide)

/-! ## §3. Fast O(1)-Skipping Syntactic Response-Tag Checker (`compSmallB`) -/

@[expose] def isPB (k : ℕ) : Ty pqAtomicSig → Bool
  | .base (.pbytes m) => decide (m.val = k)
  | _ => false

@[expose] def isPU32 : Ty pqAtomicSig → Bool
  | .base .pu32 => true
  | _ => false

@[expose] def isDrKeyT : Ty pqAtomicSig → Bool
  | .prod a (.prod b c) => isPB 32 a && isPB 32 b && isPB 32 c
  | _ => false

@[expose] def isBundleT : Ty pqAtomicSig → Bool
  | .prod a (.prod b (.prod c (.prod d (.prod (.opt (.prod e f)) (.prod g (.prod h i)))))) =>
      isPB 32 a && isPU32 b && isPB 32 c && isPB 64 d && isPU32 e && isPB 32 f &&
      isPU32 g && isPB 1568 h && isPB 64 i
  | _ => false

@[expose] def isHdrT : Ty pqAtomicSig → Bool
  | .prod a (.prod b (.prod c (.prod (.opt d) (.prod e f)))) =>
      isPB 32 a && isPB 32 b && isPU32 c && isPU32 d && isPU32 e && isPB 1568 f
  | _ => false

@[expose] def isDhSecT : Ty pqAtomicSig → Bool
  | .prod (.list a) (.prod (.list b) (.prod (.list c) (.list d))) =>
      isPB 32 a && isPB 32 b && isPB 32 c && isPB 32 d
  | _ => false

/-- Fast structural test for `t = keyIndRT` (instantly `false` on `.base (.fin _)`, never touching
`Setup` fields). -/
@[expose] def isKiRTy : Ty pqAtomicSig → Bool
  | .sum .unit
      (.sum (.prod a1 b1)
        (.sum a2
          (.sum (.prod a3 b3)
            (.sum a4
              (.sum a5
                (.sum (.prod a6 b6)
                  (.sum .unit
                    (.sum a8
                      (.sum a9 a10))))))))) =>
      isPB 32 a1 && isPB 32 b1 && isPB 32 a2 && isPB 32 a3 && isPB 32 b3 &&
      isBundleT a4 && isHdrT a5 && isDrKeyT a6 && isHdrT b6 &&
      isDrKeyT a8 && isDhSecT a9 && isPB 32 a10
  | _ => false

private theorem isPB_eq {k : ℕ+} {t : Ty pqAtomicSig} (h : isPB k.val t = true) :
    t = PB (ℓ := 0) (Pt := Empty) k := by
  unfold isPB at h; split at h
  · simp only [decide_eq_true_eq] at h; have hm := PNat.eq h; subst hm; rfl
  · cases h

private theorem isPU32_eq {t : Ty pqAtomicSig} (h : isPU32 t = true) :
    t = PU32 (ℓ := 0) (Pt := Empty) := by
  unfold isPU32 at h; split at h
  · rfl
  · cases h

private theorem isDrKeyT_eq {t : Ty pqAtomicSig} (h : isDrKeyT t = true) :
    t = drKeyT (ℓ := 0) (Pt := Empty) := by
  unfold isDrKeyT at h; split at h
  · simp only [Bool.and_eq_true] at h; rw [isPB_eq (k := 32) h.1.1, isPB_eq (k := 32) h.1.2, isPB_eq (k := 32) h.2]
  · cases h

private theorem isBundleT_eq {t : Ty pqAtomicSig} (h : isBundleT t = true) :
    t = bundleT (ℓ := 0) (Pt := Empty) := by
  unfold isBundleT at h; split at h
  · simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hh⟩, hi⟩
    rw [isPB_eq (k := 32) ha, isPU32_eq hb, isPB_eq (k := 32) hc, isPB_eq (k := 64) hd,
      isPU32_eq he, isPB_eq (k := 32) hf, isPU32_eq hg, isPB_eq (k := 1568) hh, isPB_eq (k := 64) hi]
  · cases h

private theorem isHdrT_eq {t : Ty pqAtomicSig} (h : isHdrT t = true) :
    t = hdrT (ℓ := 0) (Pt := Empty) := by
  unfold isHdrT at h; split at h
  · simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩
    rw [isPB_eq (k := 32) ha, isPB_eq (k := 32) hb, isPU32_eq hc, isPU32_eq hd, isPU32_eq he, isPB_eq (k := 1568) hf]
  · cases h

private theorem isDhSecT_eq {t : Ty pqAtomicSig} (h : isDhSecT t = true) :
    t = dhSecretsT (ℓ := 0) (Pt := Empty) := by
  unfold isDhSecT at h; split at h
  · simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    rw [isPB_eq (k := 32) ha, isPB_eq (k := 32) hb, isPB_eq (k := 32) hc, isPB_eq (k := 32) hd]
  · cases h

theorem isKiRTy_eq {t : Ty pqAtomicSig} (h : isKiRTy t = true) :
    t = keyIndRT (ℓ := 0) (Pt := Empty) := by
  unfold isKiRTy at h; split at h
  · simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    rw [isPB_eq (k := 32) h1, isPB_eq (k := 32) h2, isPB_eq (k := 32) h3, isPB_eq (k := 32) h4,
      isPB_eq (k := 32) h5, isBundleT_eq h6, isHdrT_eq h7, isDrKeyT_eq h8, isHdrT_eq h9,
      isDrKeyT_eq h10, isDhSecT_eq h11, isPB_eq (k := 32) h12]
  · cases h

/-- `true` iff `keyIndRT` appears anywhere inside `t`. -/
@[expose] def hasKiR : Ty pqAtomicSig → Bool
  | .prod a b => hasKiR a || hasKiR b
  | .sum a b => isKiRTy (.sum a b) || hasKiR a || hasKiR b
  | .opt a | .list a | .tbl a => hasKiR a
  | _ => false

/-- Suffix types of `keyIndRT` at nesting depth `k = 0..10`. -/
@[expose] def kiRTail (k : ℕ) : Ty pqAtomicSig :=
  let t9 : Ty pqAtomicSig := .sum dhSecretsT (PB 32)
  let t8 : Ty pqAtomicSig := .sum drKeyT t9
  let t7 : Ty pqAtomicSig := .sum .unit t8
  let t6 : Ty pqAtomicSig := .sum (.prod drKeyT hdrT) t7
  let t5 : Ty pqAtomicSig := .sum hdrT t6
  let t4 : Ty pqAtomicSig := .sum bundleT t5
  let t3 : Ty pqAtomicSig := .sum (.prod (PB 32) (PB 32)) t4
  let t2 : Ty pqAtomicSig := .sum (PB 32) t3
  let t1 : Ty pqAtomicSig := .sum (.prod (PB 32) (PB 32)) t2
  match k with
  | 0 => keyIndRT (ℓ := 0) (Pt := Empty)
  | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4 | 5 => t5 | 6 => t6 | 7 => t7 | 8 => t8 | 9 => t9
  | _ => PB 32

/-- Depth-indexed tag-exclusion predicate: for `k = 0`, matches `SmallTagKeyIndResp` by `rfl`. -/
@[expose] def SmallTagTail : (k : ℕ) → (kiRTail k).denote → Prop
  | 0 => SmallTagKeyIndResp
  | 1 => fun v => SmallTagKeyIndResp (.inr v)
  | 2 => fun v => SmallTagKeyIndResp (.inr (.inr v))
  | 3 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr v)))
  | 4 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr v))))
  | 5 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr v)))))
  | 6 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr v))))))
  | 7 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))
  | 8 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v))))))))
  | 9 => fun v => SmallTagKeyIndResp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))))
  | _ + 10 => fun _ => True

/-- Recursive value invariant enforcing `SmallTagKeyIndResp` at every `keyIndRT` occurrence inside
`t` (`True` whenever `hasKiR t = false`). -/
@[expose] def SmallRespVal : (t : Ty pqAtomicSig) → t.denote → Prop
  | .prod a b, (x, y) => SmallRespVal a x ∧ SmallRespVal b y
  | .sum a b, v =>
      if h : isKiRTy (.sum a b) = true then
        SmallTagKeyIndResp (cast (congrArg Ty.denote (isKiRTy_eq h)) v)
      else match v with
        | .inl x => SmallRespVal a x
        | .inr y => SmallRespVal b y
  | .opt _, none => True
  | .opt a, some x => SmallRespVal a x
  | .list a, xs => ∀ x ∈ xs, SmallRespVal a x
  | .tbl a, f => ∀ i, SmallRespVal a (f i)
  | _, _ => True

theorem smallRespVal_of_not_hasKiR :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), hasKiR t = false → SmallRespVal t v
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .base _, _, _ => trivial
  | .prod a b, (x, y), h => by
      simp only [hasKiR, Bool.or_eq_false_iff] at h
      exact ⟨smallRespVal_of_not_hasKiR a x h.1, smallRespVal_of_not_hasKiR b y h.2⟩
  | .sum a b, v, h => by
      simp only [hasKiR, Bool.or_eq_false_iff] at h
      simp only [SmallRespVal, h.1.1, Bool.false_eq_true, ↓reduceDIte]
      cases v with
      | inl x => exact smallRespVal_of_not_hasKiR a x h.1.2
      | inr y => exact smallRespVal_of_not_hasKiR b y h.2
  | .opt _, none, _ => trivial
  | .opt a, some x, h => smallRespVal_of_not_hasKiR a x h
  | .list a, xs, h => fun x _ => smallRespVal_of_not_hasKiR a x h
  | .tbl a, f, h => fun i => smallRespVal_of_not_hasKiR a (f i) h

private theorem smallRespVal_kiRTy (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) :
    SmallRespVal (keyIndRT (ℓ := 0) (Pt := Empty)) v ↔ SmallTagKeyIndResp v := by
  change (if h : isKiRTy (keyIndRT (ℓ := 0) (Pt := Empty)) = true then _ else _) ↔ _
  simp [show isKiRTy (keyIndRT (ℓ := 0) (Pt := Empty)) = true from rfl]

private theorem smallRespVal_sum_elim {a b : Ty pqAtomicSig} {v : (Ty.sum a b).denote}
    (hv : SmallRespVal (.sum a b) v) :
    match v with | .inl x => SmallRespVal a x | .inr y => SmallRespVal b y := by
  by_cases hIs : isKiRTy (.sum a b) = true
  · have hEq := isKiRTy_eq hIs; injection hEq with h1 h2
    cases v with
    | inl x => exact smallRespVal_of_not_hasKiR a x (by rw [h1]; rfl)
    | inr y => exact smallRespVal_of_not_hasKiR b y (by rw [h2]; rfl)
  · cases v <;> simpa [SmallRespVal, hIs] using hv

/-- Environment lift of `SmallRespVal`. -/
@[expose] def EnvSmallVal : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], _ => True
  | t :: _, .cons v ρ => SmallRespVal t v ∧ EnvSmallVal ρ

private theorem envSmallVal_get :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (v : Var Γ t),
      EnvSmallVal ρ → SmallRespVal t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ρ, .succ v, h => envSmallVal_get ρ v h.2

/-- Fast O(1)-skipping, structurally recursive syntactic checker on `Expr`:
- `tail = none`: checks that every `keyIndRT` sub-expression obeys `SmallTagKeyIndResp`,
  skipping immediately (`true`) whenever `hasKiR t = false`.
- `tail = some k`: checks that a `kiRTail k` expression avoids the forbidden tags `{4, 5, 6, 9}`. -/
@[expose] def exprSmallCore : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Option ℕ → Expr pqAtomicOps Γ t → Bool
  | _, t, none, e =>
    if !hasKiR t then true
    else match e with
      | .var _ | .unit | .bool _ | .nat _ | .none | .nil => true
      | .pair a b | .cons a b | .appendL _ a b | .ite _ a b =>
          exprSmallCore none a && exprSmallCore none b
      | .fst a | .snd a | .some a | .take _ a | .tconst a | .tget a _ =>
          exprSmallCore none a
      | .inl a => if isKiRTy t then true else exprSmallCore none a
      | .inr a => if isKiRTy t then exprSmallCore (some 1) a else exprSmallCore none a
      | .letE x b => exprSmallCore none x && exprSmallCore none b
      | .caseOpt x n s | .caseSum x n s =>
          exprSmallCore none x && exprSmallCore none n && exprSmallCore none s
      | .tset m _ a => exprSmallCore none m && exprSmallCore none a
      | _ => false
  | _, _, some k, e =>
    if k ≥ 10 then true
    else match e with
      | .ite _ a b => exprSmallCore (some k) a && exprSmallCore (some k) b
      | .letE x b => exprSmallCore none x && exprSmallCore (some k) b
      | .caseOpt x n s | .caseSum x n s =>
          exprSmallCore none x && exprSmallCore (some k) n && exprSmallCore (some k) s
      | .inl _ => (k != 4) && (k != 5) && (k != 6) && (k != 9)
      | .inr a => exprSmallCore (some (k + 1)) a
      | _ => false

/-- Top-level O(1)-skipping expression checker. -/
@[expose] def exprSmallB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Bool :=
  exprSmallCore none e

private theorem smallTagTail_of_ge10 : ∀ {k : ℕ} {v : (kiRTail k).denote}, k ≥ 10 → SmallTagTail k v
  | _ + 10, _, _ => trivial

private theorem smallRespVal_of_skip {u : Ty pqAtomicSig} {b : Bool} (v : u.denote)
    (h : (if !hasKiR u then true else b) = true) (hElse : b = true → SmallRespVal u v) :
    SmallRespVal u v := by
  split_ifs at h with hK
  · exact smallRespVal_of_not_hasKiR u v (Bool.eq_false_iff.2 (by simpa using hK))
  · exact hElse h

private theorem exprSmallCore_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    (∀ (k : ℕ) (hk : t = kiRTail k),
      exprSmallCore (some k) e = true →
      ∀ ρ' : Env Γ, EnvSmallVal ρ' →
        SmallTagTail k (cast (congrArg Ty.denote hk) (e.eval ρ'))) ∧
    (exprSmallCore none e = true →
      ∀ ρ' : Env Γ, EnvSmallVal ρ' → SmallRespVal t (e.eval ρ')) := by
  have hTF : ∀ {k : ℕ} {v : (kiRTail k).denote}, (if k ≥ 10 then true else false) = true →
      SmallTagTail k v := fun {k} _ h => by
    by_cases hge : k ≥ 10
    · exact smallTagTail_of_ge10 hge
    · simp [hge] at h
  induction e with
  | var v => exact ⟨fun _ _ hT _ _ => hTF hT, fun _ ρ' hρ' => envSmallVal_get ρ' v hρ'⟩
  | op o _ =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun _ _ _ => smallRespVal_of_not_hasKiR _ _ (by cases o <;> rfl)⟩
  | unit | bool _ | nat _ | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | and _ _ | not _ | len _ | anyB _ _ _ =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun _ _ _ => smallRespVal_of_not_hasKiR _ _ rfl⟩
  | none => exact ⟨fun _ _ hT _ _ => hTF hT, fun _ _ _ => trivial⟩
  | nil => exact ⟨fun _ _ hT _ _ => hTF hT, fun _ _ _ _ hx => by cases hx⟩
  | findB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE _ _ => smallRespVal_of_skip _ hE (by simp)⟩
  | fst _ iha =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => (iha.2 h ρ' hρ').1⟩
  | snd _ iha =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => (iha.2 h ρ' hρ').2⟩
  | pair _ _ iha ihb =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => by
        simp only [Bool.and_eq_true] at h; exact ⟨iha.2 h.1 ρ' hρ', ihb.2 h.2 ρ' hρ'⟩⟩
  | some _ iha =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => iha.2 h ρ' hρ'⟩
  | cons _ _ ihx ihl =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h z hz => by
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact ihx.2 h.1 ρ' hρ'
        · exact ihl.2 h.2 ρ' hρ' z hz'⟩
  | take _ _ _ ihl =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h z hz =>
        ihl.2 h ρ' hρ' z (List.mem_of_mem_take hz)⟩
  | appendL _ _ _ iha ihb =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h z hz => by
        simp only [Bool.and_eq_true] at h
        rcases List.mem_append.1 (List.mem_of_mem_take hz) with h1 | h2
        · exact iha.2 h.1 ρ' hρ' z h1
        · exact ihb.2 h.2 ρ' hρ' z h2⟩
  | tconst _ iha =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h _ => iha.2 h ρ' hρ'⟩
  | tget _ _ ihm _ =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ihm.2 h ρ' hρ' _⟩
  | tset _ _ _ ihm _ iha =>
      exact ⟨fun _ _ hT _ _ => hTF hT, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h j => by
        simp only [Bool.and_eq_true] at h; dsimp only [Expr.eval]; split_ifs
        · exact iha.2 h.2 ρ' hρ'
        · exact ihm.2 h.1 ρ' hρ' j⟩
  | inl _ iha =>
      refine ⟨fun k hk hTail _ _ => ?_, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ?_⟩
      · match k with
        | 0 | 1 | 2 | 3 | 7 | 8 => dsimp only [kiRTail, keyIndRT] at hk; injection hk with h1 h2; subst h1 h2; exact trivial
        | 4 | 5 | 6 | 9 => simp [exprSmallCore] at hTail
        | _ + 10 => exact trivial
      · split_ifs at h with hIs
        · have hEq := isKiRTy_eq hIs; dsimp only [keyIndRT] at hEq; injection hEq with h1 h2; subst h1 h2
          exact (smallRespVal_kiRTy _).2 trivial
        · simp [SmallRespVal, hIs]; exact iha.2 h ρ' hρ'
  | inr _ iha =>
      refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ?_⟩
      · match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
            dsimp only [kiRTail, keyIndRT] at hk; injection hk with h1 h2; subst h1 h2
            exact iha.1 _ rfl (by simpa [exprSmallCore] using hTail) ρ' hρ'
        | 9 => dsimp only [kiRTail] at hk; injection hk with h1 h2; subst h1 h2; exact trivial
        | _ + 10 => exact trivial
      · split_ifs at h with hIs
        · have hEq := isKiRTy_eq hIs; dsimp only [keyIndRT] at hEq; injection hEq with h1 h2; subst h1 h2
          exact (smallRespVal_kiRTy _).2 (iha.1 1 rfl h ρ' hρ')
        · simp [SmallRespVal, hIs]; exact iha.2 h ρ' hρ'
  | ite _ _ _ _ iha ihb =>
      refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ?_⟩
      · by_cases hge : k ≥ 10
        · exact smallTagTail_of_ge10 hge
        · subst hk; simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
          dsimp only [Expr.eval]; split_ifs <;> [exact iha.1 k rfl hTail.1 ρ' hρ'; exact ihb.1 k rfl hTail.2 ρ' hρ']
      · simp only [Bool.and_eq_true] at h; dsimp only [Expr.eval]
        split_ifs <;> [exact iha.2 h.1 ρ' hρ'; exact ihb.2 h.2 ρ' hρ']
  | letE x _ ihx ihb =>
      refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ?_⟩
      · by_cases hge : k ≥ 10
        · exact smallTagTail_of_ge10 hge
        · subst hk; simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
          exact ihb.1 k rfl hTail.2 (.cons (x.eval ρ') ρ') ⟨ihx.2 hTail.1 ρ' hρ', hρ'⟩
      · simp only [Bool.and_eq_true] at h; exact ihb.2 h.2 (.cons (x.eval ρ') ρ') ⟨ihx.2 h.1 ρ' hρ', hρ'⟩
  | caseOpt x _ _ ihx ihn ihs =>
      refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ?_⟩
      · by_cases hge : k ≥ 10
        · exact smallTagTail_of_ge10 hge
        · subst hk; simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
          dsimp only [Expr.eval]; have hx := ihx.2 hTail.1.1 ρ' hρ'
          cases hxE : x.eval ρ' with
          | none => exact ihn.1 k rfl hTail.1.2 ρ' hρ'
          | some a => rw [hxE] at hx; exact ihs.1 k rfl hTail.2 (.cons a ρ') ⟨hx, hρ'⟩
      · simp only [Bool.and_eq_true] at h; dsimp only [Expr.eval]; have hx := ihx.2 h.1.1 ρ' hρ'
        cases hxE : x.eval ρ' with
        | none => exact ihn.2 h.1.2 ρ' hρ'
        | some a => rw [hxE] at hx; exact ihs.2 h.2 (.cons a ρ') ⟨hx, hρ'⟩
  | caseSum x _ _ ihx ihl ihr =>
      refine ⟨fun k hk hTail ρ' hρ' => ?_, fun hE ρ' hρ' => smallRespVal_of_skip _ hE fun h => ?_⟩
      · by_cases hge : k ≥ 10
        · exact smallTagTail_of_ge10 hge
        · subst hk; simp only [exprSmallCore, hge, ↓reduceIte, Bool.and_eq_true] at hTail
          dsimp only [Expr.eval]; have hx := ihx.2 hTail.1.1 ρ' hρ'
          cases hxE : x.eval ρ' with
          | inl a => rw [hxE] at hx; exact ihl.1 k rfl hTail.1.2 (.cons a ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩
          | inr b => rw [hxE] at hx; exact ihr.1 k rfl hTail.2 (.cons b ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩
      · simp only [Bool.and_eq_true] at h; dsimp only [Expr.eval]; have hx := ihx.2 h.1.1 ρ' hρ'
        cases hxE : x.eval ρ' with
        | inl a => rw [hxE] at hx; exact ihl.2 h.1.2 (.cons a ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩
        | inr b => rw [hxE] at hx; exact ihr.2 h.2 (.cons b ρ') ⟨smallRespVal_sum_elim hx, hρ'⟩

theorem exprSmallB_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (he : exprSmallB e = true) (ρ : Env Γ) (hρ : EnvSmallVal ρ) :
    SmallRespVal t (e.eval ρ) :=
  (exprSmallCore_sound e).2 he ρ hρ

/-- Fast O(1)-skipping syntactic response-tag checker on `Comp pqAtomicOps I Γ t`. Immediately
returns `true` whenever `hasKiR t = false`, skipping every non-response sub-computation. -/
@[expose] def compSmallB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Bool
  | _, t, c =>
    if !hasKiR t then true
    else match c with
      | .ret e => exprSmallB e
      | .bind c k => compSmallB c && compSmallB k
      | .ite _ c d => compSmallB c && compSmallB d
      | .caseOpt e n s => exprSmallB e && compSmallB n && compSmallB s
      | .caseSum e l r => exprSmallB e && compSmallB l && compSmallB r
      | _ => false

theorem compSmallB_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (A : AnsPred I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB c = true →
      ∀ (ρ : Env Γ), EnvSmallVal ρ →
        ∀ v ∈ gsupp I A (wireEval c ρ), SmallRespVal t v := by
  intro Γ t c
  induction c with
  | ret e =>
      intro hc ρ hρ v hv; rw [mem_gsupp_pure hv]
      exact smallRespVal_of_skip _ hc fun h => exprSmallB_sound e h ρ hρ
  | bind _ _ ih1 ih2 =>
      intro hc ρ hρ v hv
      exact smallRespVal_of_skip _ hc fun h => by
        simp only [Bool.and_eq_true] at h; obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind hv
        exact ih2 h.2 (.cons u ρ) ⟨ih1 h.1 ρ hρ u hu, hρ⟩ v hv'
  | ite _ _ _ ih1 ih2 =>
      intro hc ρ hρ v hv
      exact smallRespVal_of_skip _ hc fun h => by
        simp only [Bool.and_eq_true] at h; dsimp only [wireEval] at hv; split_ifs at hv
        · exact ih1 h.1 ρ hρ v hv
        · exact ih2 h.2 ρ hρ v hv
  | caseOpt e _ _ ihn ihs =>
      intro hc ρ hρ v hv
      exact smallRespVal_of_skip _ hc fun h => by
        simp only [Bool.and_eq_true] at h; have he := exprSmallB_sound e h.1.1 ρ hρ
        dsimp only [wireEval] at hv
        cases hev : e.eval ρ with
        | none => rw [hev] at hv; exact ihn h.1.2 ρ hρ v hv
        | some a => rw [hev] at hv he; exact ihs h.2 (.cons a ρ) ⟨he, hρ⟩ v hv
  | caseSum e _ _ ihl ihr =>
      intro hc ρ hρ v hv
      exact smallRespVal_of_skip _ hc fun h => by
        simp only [Bool.and_eq_true] at h; have he := exprSmallB_sound e h.1.1 ρ hρ
        dsimp only [wireEval] at hv
        cases hev : e.eval ρ with
        | inl a => rw [hev] at hv he; exact ihl h.1.2 (.cons a ρ) ⟨smallRespVal_sum_elim he, hρ⟩ v hv
        | inr b => rw [hev] at hv he; exact ihr h.2 (.cons b ρ) ⟨smallRespVal_sum_elim he, hρ⟩ v hv
  | anyM _ _ _ => intro _ _ _ _ _; exact trivial
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      intro hc _ _ v _; exact smallRespVal_of_skip v hc (by simp)

theorem compSmallB_hom {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface pqAtomicSig T₁} {I₂ : Iface pqAtomicSig T₂}
    (F : ∀ {Γ t}, Comp pqAtomicOps I₁ Γ t → Comp pqAtomicOps I₂ Γ t)
    (hRet : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), F (.ret e) = .ret e)
    (hBind : ∀ {Γ a b} (c : Comp pqAtomicOps I₁ Γ a) (k : Comp pqAtomicOps I₁ (a :: Γ) b),
      F (.bind c k) = .bind (F c) (F k))
    (hIte : ∀ {Γ t} (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps I₁ Γ t),
      F (.ite b c d) = .ite b (F c) (F d))
    (hOpt : ∀ {Γ a t} (e : Expr pqAtomicOps Γ (.opt a)) (n : Comp pqAtomicOps I₁ Γ t)
      (s : Comp pqAtomicOps I₁ (a :: Γ) t), F (.caseOpt e n s) = .caseOpt e (F n) (F s))
    (hSum : ∀ {Γ a b t} (e : Expr pqAtomicOps Γ (.sum a b)) (l : Comp pqAtomicOps I₁ (a :: Γ) t)
      (r : Comp pqAtomicOps I₁ (b :: Γ) t), F (.caseSum e l r) = .caseSum e (F l) (F r)) :
    ∀ {Γ t} (c : Comp pqAtomicOps I₁ Γ t), compSmallB c = true → compSmallB (F c) = true := by
  intro Γ t c; induction c with
  | ret _ => intro hc; rw [hRet]; exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
      intro hc; first | rw [hBind] | rw [hIte]
      unfold compSmallB at hc ⊢; split_ifs at hc ⊢
      · rfl
      · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro hc; first | rw [hOpt] | rw [hSum]
      unfold compSmallB at hc ⊢; split_ifs at hc ⊢
      · rfl
      · simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨hc.1.1, ih1 hc.1.2⟩, ih2 hc.2⟩
  | anyM _ _ _ => intro _; unfold compSmallB; simp [hasKiR]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      intro hc; dsimp only [compSmallB] at hc; split_ifs at hc with hK; unfold compSmallB; simp [hK]

theorem compSmallB_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB c = true →
      compSmallB (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp fQ c) = true :=
  compSmallB_hom (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp fQ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem compSmallB_pqSigDdhToAuthC :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      compSmallB c = true →
      compSmallB (Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.pqSigDdhToAuthC c) = true :=
  compSmallB_hom Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.pqSigDdhToAuthC
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem exprSmallCore_rename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) :
    ∀ {t : Ty pqAtomicSig} (tail : Option ℕ) (e : Expr pqAtomicOps Δ₁ t),
      exprSmallCore tail (exprRename ξ e) = exprSmallCore tail e := by
  intro t tail e; induction e generalizing Δ₂ tail with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | add _ _ | sub _ _ | mulK _ _ | divK _ _
  | modK _ _ | lt _ _ | eqN _ _ | and _ _ | not _ | len _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _
  | foldrB _ _ _ _ => cases tail <;> simp [exprSmallCore, exprRename]
  | fst _ ih | snd _ ih | some _ ih | inl _ ih | inr _ ih | tconst _ ih | take _ _ _ ih | tget _ _ ih _ =>
      cases tail <;> simp [exprSmallCore, exprRename, ih]
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | ite _ _ _ _ ih1 ih2
  | tset _ _ _ ih1 _ ih2 | letE _ _ ih1 ih2 => cases tail <;> simp [exprSmallCore, exprRename, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      cases tail <;> simp [exprSmallCore, exprRename, ih1, ih2, ih3]

private theorem compSmallB_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) :
    ∀ {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Δ₁ t),
      compSmallB (compRename ξ c) = compSmallB c := by
  intro t c; induction c generalizing Δ₂ with
  | ret _ =>
      unfold compSmallB; split_ifs
      · rfl
      · simp only [compRename, exprSmallB, exprSmallCore_rename]
  | bind _ _ ih1 ih2 =>
      unfold compSmallB; split_ifs
      · rfl
      · simp only [compRename, ih1 ξ, ih2 _]
  | ite _ _ _ ih1 ih2 =>
      unfold compSmallB; split_ifs
      · rfl
      · simp only [compRename, ih1 ξ, ih2 ξ]
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      unfold compSmallB; split_ifs
      · rfl
      · simp only [compRename, exprSmallB, exprSmallCore_rename, ih1 _, ih2 _]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => unfold compSmallB; split_ifs <;> rfl

private theorem compSmallB_runAt2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R)
    (ha : exprSmallB aE = true) (hb : exprSmallB bE = true) (hc : compSmallB c = true) :
    compSmallB (runAt2 aE bE c) = true := by
  by_cases hK : hasKiR R = false
  · unfold compSmallB; simp [hK]
  · have hK' : hasKiR R = true := Bool.eq_true_of_not_eq_false hK
    unfold runAt2
    have h3 : compSmallB (compRename (ren2 (Γ := Γ)) c) = true := by rw [compSmallB_rename]; exact hc
    have ha' : exprSmallB (exprRename (Δ := B :: Γ) .succ aE) = true := by
      simp only [exprSmallB, exprSmallCore_rename]; exact ha
    simp only [compSmallB, hK', Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, hb, ha', Bool.and_true]
    split_ifs <;> rfl

/-! ### Small-Arm Certificates for `sig` and `gdh` -/

theorem hasKiR_shcrSt : hasKiR shcrKindStTy = false := by decide

theorem smallTag_of_compSmallB_prod {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {St : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) St))
    (hc : compSmallB c = true) (A : AnsPred I) (ρ : Env Γ) (hρ : EnvSmallVal ρ)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × St.denote}
    (hv : v ∈ gsupp I A (wireEval c ρ)) :
    SmallTagKeyIndResp v.1 :=
  (smallRespVal_kiRTy v.1).1 (compSmallB_sound A c hc ρ hρ v hv).1

private theorem smallTag_of_kiTSupp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {St : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) St))
    (hc : compSmallB c = true) (ρ : Env Γ) (hρ : EnvSmallVal ρ)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × St.denote}
    (hv : v ∈ kiTSupp w hw c ρ) :
    SmallTagKeyIndResp v.1 :=
  smallTag_of_compSmallB_prod (kiTComp w hw c)
    (compSmallB_hom (reSampC _) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _
      (compSmallB_mapQueryComp _ _ (compSmallB_pqSigDdhToAuthC c hc)))
    _ ρ hρ hv

private theorem hasKiR_prod (a b : Ty pqAtomicSig) :
    hasKiR (.prod a b) = (hasKiR a || hasKiR b) := rfl

private theorem compSmallB_bind_runAt2_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C st : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps I [A, B] (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) C))
    (retE : Expr pqAtomicOps (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) C :: Γ) st)
    (hA : hasKiR A = false) (hB : hasKiR B = false) (hSt : hasKiR st = false) (hc : compSmallB c = true) :
    compSmallB (.bind (runAt2 aE bE c) (.ret (.pair (.fst .v0) retE))) = true := by
  have hKi : hasKiR (keyIndRT (ℓ := 0) (Pt := Empty)) = true := rfl
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) st) = true := by rw [hasKiR_prod, hKi, Bool.true_or]
  have hRun := compSmallB_runAt2 aE bE c
    (by unfold exprSmallB exprSmallCore; simp [hA]) (by unfold exprSmallB exprSmallCore; simp [hB]) hc
  unfold compSmallB; simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hRun, by
    unfold compSmallB exprSmallB exprSmallCore
    simp only [hP, hKi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exprSmallCore, Expr.v0, Bool.and_eq_true]
    unfold exprSmallCore; simp [hSt]⟩

private theorem compSmallB_noFg {stTy qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {qAtomTy : Ty pqAtomicSig} {S : Setup}
    (payE : Expr pqAtomicOps [qAtomTy, .prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy))
    (hSt : hasKiR (embedTy stTy) = false) (hPay : hasKiR (embedTy qPayTy) = false)
    (hLeg : compSmallB (mapComp tlSigDdhKeyInd leg) = true) :
    compSmallB (liftSigDdhNoFgArm S payE leg) = true :=
  compSmallB_bind_runAt2_ret (.fst .v1) payE (mapComp tlSigDdhKeyInd leg) _ hSt hPay
    (by rw [hasKiR_prod, hSt, show hasKiR fgShadowAtomicTy = false by decide, Bool.or_false]) hLeg

private theorem compSmallB_sess {stTy qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {qAtomTy : Ty pqAtomicSig} {S : Setup}
    (payE : Expr pqAtomicOps [qAtomTy, .prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy)))
    (hSt : hasKiR (embedTy stTy) = false) (hPay : hasKiR (embedTy qPayTy) = false)
    (hLeg : compSmallB (mapComp tlSigDdhKeyInd leg) = true) :
    compSmallB (liftSigDdhSessArm S payE leg) = true :=
  compSmallB_bind_runAt2_ret (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) payE
    (mapComp tlSigDdhKeyInd leg) _
    (by rw [hasKiR_prod, hSt, show hasKiR ((embedTy (.list _)).prod .nat) = false by decide, Bool.or_false])
    hPay (by rw [hasKiR_prod, hSt, show hasKiR fgShadowAtomicTy = false by decide, Bool.or_false]) hLeg

private theorem smallTag_dispatchKeyIndQ {S : Setup} {w : ℕ} (hw : 0 < w)
    {σ : Ty pqAtomicSig} (hσ : hasKiR σ = false) (st : σ.denote) (t : KeyIndQuery S)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × σ.denote}
    (hv : v ∈ kiTSupp w hw
      (dispatchKeyIndQ (R := .prod (keyIndRT (ℓ := 0) (Pt := Empty)) σ) S .v1
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (ht : isSmallKeyIndQuery t = true)
    (h1 : compSmallB a1 = true) (h2 : compSmallB a2 = true) (h4 : compSmallB a4 = true)
    (h7 : compSmallB a7 = true) (h8 : compSmallB a8 = true) (h9 : compSmallB a9 = true)
    (h10 : compSmallB a10 = true) (h11 : compSmallB a11 = true) (h12 : compSmallB a12 = true)
    (h13 : compSmallB a13 = true) (h14 : compSmallB a14 = true) :
    SmallTagKeyIndResp v.1 := by
  rw [kiTSupp_dispatchKeyIndQ] at hv
  have hEnv : ∀ (A : Ty pqAtomicSig) (hA : hasKiR A = false) (a : A.denote),
      EnvSmallVal (.cons a (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
    fun A hA a => ⟨smallRespVal_of_not_hasKiR A a hA, smallRespVal_of_not_hasKiR σ st hσ,
      smallRespVal_of_not_hasKiR _ _ rfl, trivial⟩
  cases t with
  | genSPK _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _ => simp [isSmallKeyIndQuery] at ht
  | initPrin _ => exact smallTag_of_kiTSupp hw a1 h1 _ (hEnv _ rfl _) hv
  | corruptIK _ => exact smallTag_of_kiTSupp hw a2 h2 _ (hEnv _ rfl _) hv
  | genOPK _ _ _ => exact smallTag_of_kiTSupp hw a4 h4 _ (hEnv _ rfl _) hv
  | acceptOPK _ _ _ _ => exact smallTag_of_kiTSupp hw a7 h7 _ (hEnv _ (by dsimp [hdrT, hasKiR]; rfl) _) hv
  | acceptNoOPK _ _ _ _ => exact smallTag_of_kiTSupp hw a8 h8 _ (hEnv _ (by dsimp [hdrT, hasKiR]; rfl) _) hv
  | testSession _ => exact smallTag_of_kiTSupp hw a9 h9 _ (hEnv _ (by dsimp [sidT, hasKiR]; rfl) _) hv
  | roQuery _ => exact smallTag_of_kiTSupp hw a10 h10 _ (hEnv _ rfl _) hv
  | revealDhSecrets => exact smallTag_of_kiTSupp hw a11 h11 _ (hEnv _ rfl _) hv
  | revealSessionKey _ => exact smallTag_of_kiTSupp hw a12 h12 _ (hEnv _ (by dsimp [sidT, hasKiR]; rfl) _) hv
  | registerKey _ => exact smallTag_of_kiTSupp hw a13 h13 _ (hEnv _ rfl _) hv
  | revealSpkSk _ _ => exact smallTag_of_kiTSupp hw a14 h14 _ (hEnv _ rfl _) hv

private theorem compSmallB_atomicRNone {S : Setup} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a st q : Ty pqAtomicSig} (hSt : hasKiR st = false) :
    compSmallB (I := I) (Γ := [a, st, q]) (.ret (.pair (atomicRNoneE (S := S)) .v1)) = true := by
  have hKi : hasKiR (keyIndRT (ℓ := 0) (Pt := Empty)) = true := rfl
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) st) = true := by rw [hasKiR_prod, hKi, Bool.true_or]
  unfold compSmallB exprSmallB exprSmallCore
  simp [hP, hKi, hSt, show isKiRTy (keyIndRT (ℓ := 0) (Pt := Empty)) = true from rfl,
    exprSmallCore, atomicRNoneE, Expr.v1]

private theorem compSmallB_roBind {S : Setup} {b : QueryBudget} {st : Ty pqAtomicSig}
    (hSt : hasKiR st = false)
    (simE : Expr pqAtomicOps [PB 192, st, (pqKeyIndCodec S).Q] simShadowAtomicTy)
    (retE : Expr pqAtomicOps [.prod (keyIndRT (ℓ := 0) (Pt := Empty)) simShadowAtomicTy, PB 192, st, (pqKeyIndCodec S).Q] st) :
    compSmallB (.bind (runAt2 simE .v0 (roParsedShadowAtomicC gdhLift1Key (keyIndKFuelsOfBudget S b)))
      (.ret (.pair (.fst .v0) retE))) = true :=
  compSmallB_bind_runAt2_ret simE .v0 _ retE (by decide) rfl hSt rfl

private theorem canonKiTSig_handle_smallTag (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (ht : isSmallKeyIndQuery t = true)
    {v : ((pqKeyIndCodec S).R).denote × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hw).handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    SmallTagKeyIndResp v.1 := by
  have hv' : v ∈ kiTSupp w hw (sig1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (sig1KeyKindHandleCH S b) _]
  unfold sig1KeyKindHandleCH at hv'; dsimp only at hv'
  have hS : hasKiR (embedTy Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy) = false := by decide
  have hSt : hasKiR sig1KeyActiveKindStTy = false := by decide
  refine smallTag_dispatchKeyIndQ hw hSt st t hv' ht
    (compSmallB_noFg _ _ hS rfl rfl) (compSmallB_noFg _ _ hS rfl rfl)
    (compSmallB_noFg _ _ hS rfl rfl) (compSmallB_sess _ _ hS (by decide) rfl)
    (compSmallB_sess _ _ hS (by decide) rfl) (compSmallB_noFg _ _ hS (by decide) rfl) ?_
    (compSmallB_atomicRNone hSt) (compSmallB_noFg _ _ hS (by decide) rfl)
    (compSmallB_noFg _ _ hS (by decide) rfl) (compSmallB_noFg _ _ hS rfl rfl)
  unfold sigKindRoArm compSmallB
  have hP : hasKiR (.prod (keyIndRT (ℓ := 0) (Pt := Empty)) sig1KeyActiveKindStTy) = true := by decide
  simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  exact ⟨compSmallB_atomicRNone hSt, compSmallB_roBind hSt (.pair (sigGetFgAtomicE (.fst .v1)) (.snd .v1)) _⟩

private theorem canonKiTGdh_handle_smallTag (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (ht : isSmallKeyIndQuery t = true)
    {v : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hw).handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    SmallTagKeyIndResp v.1 := by
  have hv' : v ∈ kiTSupp w hw (gdh1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (gdh1KeyKindHandleCH S b) _]
  unfold gdh1KeyKindHandleCH at hv'; dsimp only at hv'
  have hS : hasKiR (embedTy Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.gdh1KeyActiveStateTy) = false := by decide
  have hSt : hasKiR gdh1KeyActiveKindStateTy = false := by decide
  exact smallTag_dispatchKeyIndQ hw hSt st t hv' ht
    (compSmallB_noFg _ _ hS rfl rfl) (compSmallB_noFg _ _ hS rfl rfl)
    (compSmallB_noFg _ _ hS rfl rfl) (compSmallB_sess _ _ hS (by decide) rfl)
    (compSmallB_sess _ _ hS (by decide) rfl) (compSmallB_noFg _ _ hS (by decide) rfl)
    (compSmallB_roBind hSt (.pair (.snd (.fst (.fst (.fst .v1)))) (.snd .v1)) _)
    (compSmallB_atomicRNone hSt) (compSmallB_noFg _ _ hS (by decide) rfl)
    (compSmallB_noFg _ _ hS (by decide) rfl) (compSmallB_noFg _ _ hS rfl rfl)

/-! ## §4. Tight `2 ^ 27` Hybrid `sig` & `gdh` Linkers (`hybrid_sig_link_tight`, `hybrid_gdh_link_tight`) -/

section HybridLink

variable {S : Setup} {b : QueryBudget} {w n : ℕ} {rIn out : Ty pqAtomicSig}
  {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
    (_root_.SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote}
  {B : ℕ} {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps}

private theorem unbSup_eq {α : Type} (oa' : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest SigDdhAnsHonest oa' =
      supportHonest SigDdhAnsHonest oa' := by
  unfold Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest supportHonest; congr 2

set_option linter.style.haveILetI false in
private theorem hndlLoop_of_phaseFacts (hGameEq : wire.game = keyIndGame S) (hw0 : 0 < w)
    {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC pqAtomicOps (kiSdJ w hw0)}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out}
    {rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode} {ks : List ℕ}
    (P : letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
         @Arm1PhaseFacts _ _ _ _ _ _ _ _ (kiSdJ w hw0) (kiSdWS w hw0).domCodec (kiSdWS w hw0).pairCodec
           _ _ _ b w n (keyIndNIO n) (keyIndKindCounts b) wire
           (Computational.Proofs.WordRAM.Session.LiftCompile.wireBridgeT (kiSdJ w hw0)) B sEnc
           (keyIndNativeSigDdhAns keyIndAnsCap) E EC Rd rc ks)
    (SInv : Rd.σ.denote → Prop)
    (hLenResp : ∀ (s : Rd.σ.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ n → SInv s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
        (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ SInv v.2) :
    letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
    ∀ k rem snap,
      RAMHandleLoopHonestResp wire
        (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels (compileRedB B w E EC Rd rc) ks)
        w RAMMacros.none 2 n SigDdhAnsHonest k rem snap →
      (∃ s, P.Inv k rem snap s ∧ P.Reach k rem s ∧ SInv s) →
      HndlRAMHandleLoopHonestResp wire
        (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels (compileRedB B w E EC Rd rc) ks)
        w RAMMacros.none 2 n (hybridShcrAnsBudget S) SigDdhAnsHonest k rem snap
  | 0, _, _, _, _ => trivial
  | k + 1, rem, snap, hHon, ⟨s, hInv, hRch, hSInv⟩ => by
      letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
      intro t kk hkind hrem hq p hp
      obtain ⟨hCanon, -, hHonNext⟩ := hHon t kk hkind hrem hq p (unbSup_eq _ ▸ hp)
      obtain ⟨v, hv, hDecEq, hInv', hRch'⟩ := evalRAMPhase_honest_of_phaseOKG_iso (kiSdWS w hw0).wireIso
        w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ Rd.handle _ id _
        (P.step k rem snap s t kk hkind hrem hq hInv hRch) SigDdhAnsHonest
        (sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0)
        (fun out snap' =>
          (∃ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
            (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
            wire.game.decR t out = (pqKeyIndCodec S).rdec t v.1 ∧
            P.Inv k (Function.update rem kk (rem kk - 1)) snap' v.2 ∧
            P.Reach k (Function.update rem kk (rem kk - 1)) v.2))
        (fun _ _ v hv hRel => ⟨v, hv, hRel.1, hRel.2, P.reachStep k rem s t kk hkind hrem hq hRch v hv⟩)
        p (unbSup_eq _ ▸ hp)
      obtain ⟨hLenV, hSInv'⟩ := hLenResp s t (hGameEq ▸ hq) hSInv v hv
      exact ⟨hCanon, by rw [hCanon, hDecEq]; exact hLenV,
        hndlLoop_of_phaseFacts hGameEq hw0 P SInv hLenResp k _ p.2 hHonNext ⟨v.2, hInv', hRch', hSInv'⟩⟩

set_option linter.style.haveILetI false in
private theorem hndlChain_of_phaseFacts {honestIn : rIn.denote → Prop}
    (hGameEq : wire.game = keyIndGame S) (hw0 : 0 < w)
    {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC pqAtomicOps (kiSdJ w hw0)}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out}
    {rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode} {ks : List ℕ}
    (P : letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
         @Arm1PhaseFacts _ _ _ _ _ _ _ _ (kiSdJ w hw0) (kiSdWS w hw0).domCodec (kiSdWS w hw0).pairCodec
           _ _ _ b w n (keyIndNIO n) (keyIndKindCounts b) wire
           (Computational.Proofs.WordRAM.Session.LiftCompile.wireBridgeT (kiSdJ w hw0)) B sEnc
           (keyIndNativeSigDdhAns keyIndAnsCap) E EC Rd rc ks)
    (hHon0 : Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.RAMHandleChainHonestResp wire
      (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels (compileRedB B w E EC Rd rc) ks)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n honestIn SigDdhAnsHonest)
    (hInFit : ∀ x, honestIn x → (wire.cIn.encode x).length ≤ keyIndNIO n) (SInv : Rd.σ.denote → Prop)
    (hInitSInv : ∀ x, ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval Rd.init (.cons x .nil)), SInv v.2)
    (hLenResp : ∀ (s : Rd.σ.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ n → SInv s →
      ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
        (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ SInv v.2) :
    HndlRAMHandleChainHonestResp wire
      (Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels (compileRedB B w E EC Rd rc) ks)
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      honestIn SigDdhAnsHonest := by
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  intro x hx p₀ hp₀
  have hGood0 : ∃ s, P.Inv b.q_total (keyIndKindCounts b) p₀.2 s ∧ P.Reach b.q_total (keyIndKindCounts b) s ∧ SInv s :=
    evalRAMPhase_honest_of_phaseOKG_iso (kiSdWS w hw0).wireIso w RAMMacros.none sEnc
      (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ Rd.init _ id _
      (P.init x (hInFit x hx)) SigDdhAnsHonest (sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0)
      (fun _ snap' => ∃ s, P.Inv b.q_total (keyIndKindCounts b) snap' s ∧ P.Reach b.q_total (keyIndKindCounts b) s ∧ SInv s)
      (fun _ _ v hv hR => ⟨v.2, hR.2, P.reachInit x (hInFit x hx) v hv, hInitSInv x v hv⟩) p₀ (unbSup_eq _ ▸ hp₀)
  exact hndlLoop_of_phaseFacts hGameEq hw0 P SInv hLenResp b.q_total (keyIndKindCounts b) p₀.2
    (hHon0 x hx p₀ (unbSup_eq _ ▸ hp₀)) hGood0

private theorem mkHybridKeyIndCtxAt {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {addrBound T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    HndlLinkGameCtx (keyIndSpec S) S P b addrBound w n n (hybridShcrAnsBudget S) (keyIndNIO n)
      b.q_ro T_A D_A (keyIndKindCounts b) (keyIndGame S) A.1.run (KeyIndAdvOK S b) :=
  mkKeyIndLinkCtxAt hP hSpqr hw hAddrLo hAddrHi hn hnMax le_rfl (by unfold keyIndNIO; omega) hOK hDA A hA

end HybridLink

private theorem mkHndlRes1_hybrid {S : Setup} {b : QueryBudget} {w n : ℕ}
    {ιW₂ ιT : Type} {W₂ : OracleSpec ιW₂} {T : OracleSpec ιT} {In Out : Type}
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [BitCodec (Σ q : (primSpec + W₂).Domain, (primSpec + W₂).Range q)]
    [∀ i, Inhabited (W₂.Range i)]
    {m : ℕ} {honIn : In → Prop}
    {honAns : (q : (primSpec + W₂).Domain) → (primSpec + W₂).Range q → Prop}
    {chalPreds : Fin m → (primSpec + W₂).Domain → Bool} {chalCaps : Fin m → ℕ}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + W₂) T In Unit Bool Out}
    {R : OracleRAMTransducer} (hR : R.r ≤ 256)
    (hArm : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes.CanonArm1PhaseOK S b w n
      (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget honIn honAns chalPreds chalCaps
      wire R (KeyIndAdvOK S (clampBudget b)))
    (hHon : HndlRAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
      n (hybridShcrAnsBudget S) honIn honAns) :
    HndlRes1 S b w n (hybridShcrAnsBudget S) (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget honIn honAns chalPreds chalCaps wire R (KeyIndAdvOK S b) :=
  let hResPlain := res1ForAbstract_of_canonArm1 (D_red := 256 * R.descBits)
    le_rfl hR (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  { budgetAndChain := hResPlain.budgetAndChain
    honestResp := hHon
    queryCaps := fun x hx hxLen oa hBnd hAdvOK j =>
      hResPlain.queryCaps x hx hxLen oa hBnd (keyIndAdvOK_clampBudget hAdvOK) j }

set_option linter.constructorNameAsVariable false in
private theorem kiTSig_hndlHonestResp_hybrid {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    HndlRAMHandleChainHonestResp (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      SigInHonest SigDdhAnsHonest := by
  have hHon0 := (keyIndSigCHT_closed S b w n hs hb).honestResp
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n] at hHon0 ⊢
  exact hndlChain_of_phaseFacts rfl (by have := hs.1.1; omega)
    (kiTSig_phaseFacts_closed S b hs) hHon0 (sigIn_fit (keyIndGame S) n)
    SigStateShort (fun pk _ hv => canonKiTSig_init_short_any S b (by have := hs.1.1; omega) pk hv)
    (fun s t hq hSInv v hv => by
      have hShort := canonKiTSig_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hSInv hq hv
      exact ⟨keyIndRespShort_encode_len_le_hybrid t hShort.1
        (fun ht => canonKiTSig_handle_smallTag S b (by have := hs.1.1; omega) s t ht hv), hShort.2.2.2⟩)

set_option linter.constructorNameAsVariable false in
private theorem kiTGdh_hndlHonestResp_hybrid {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    HndlRAMHandleChainHonestResp (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
      w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      GdhInHonest SigDdhAnsHonest := by
  have hHon0 := (keyIndGdhCHT_closed S b w n hs hb).honestResp
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n] at hHon0 ⊢
  exact hndlChain_of_phaseFacts rfl (by have := hs.1.1; omega)
    (kiTGdh_phaseFacts_closed S b hs hb) hHon0 (gdhIn_fit (keyIndGame S) n)
    GdhStepStateShort (fun uv _ hv => canonKiTGdh_init_short_any S b (by have := hs.1.1; omega) uv hv)
    (fun s t hq hSInv v hv => by
      have hShort := canonKiTGdh_handle_short S b (by have := hs.1.1; omega) hs.2.2.1 s t hSInv hq hv
      exact ⟨keyIndRespShort_encode_len_le_hybrid t hShort.1
        (fun ht => canonKiTGdh_handle_smallTag S b (by have := hs.1.1; omega) s t ht hv), hShort.2.2.2⟩)

set_option linter.constructorNameAsVariable false in
/-- **Tight `2 ^ 27` hybrid `sig` native linker** at `ansA := hybridShcrAnsBudget S`, `nIO := keyIndNIO n`. -/
theorem hybrid_sig_link_tight
    {S : Setup} {P : Primitives} {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    let q_sig := 2 * min S.N_spk_tot S.N_recv
    let q_ddh := gdhQueryBudget S b
    let q_prim := gdhPrimQueryBudget S b
    let R_sig := (canonKeyIndHeadlineRedsT S b w n).sig
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)) (pqxdhDescH (2 ^ 27) D_A) sigNat ∧
      GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig (keyIndGame S) A.1.run b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma P P.isValidDhTriple sigNat := by
  intro q_sig q_ddh q_prim R_sig
  have hF := ki_sig_fuels_okT S b hs (canonKeyIndSplitNums S b) (canonKeyIndSplitOK S b).sig
  have hCH := keyIndSigCHT_closed S b w n hs hb
  have hQC := (keyIndQueryCapHypsT_closed S).sig b w n hs hb
  have hEqR : R_sig = (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).sig := by
    dsimp only [R_sig]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  have hRaw := keyInd_sig_rawStats hs (canonKeyIndHeadlineFuels S b n)
  have hCert : HndlTightCert1 (2 ^ 27) R_sig :=
    hEqR.symm ▸ HndlTightCert1.of_raw (nfbN₀ := 44) (K_pc := 21) hRaw natFieldBits_two_pow_20_le
  have hRes := mkHndlRes1_hybrid (R := R_sig) (by rw [hEqR, hRaw.r_eq]; decide)
    ⟨hEqR.symm ▸ hF.1, hEqR.symm ▸ hF.2.1, hEqR.symm ▸ hF.2.2, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
    (kiTSig_hndlHonestResp_hybrid hs hb)
  exact hndl_sig_link_tight_gen (mkHybridKeyIndCtxAt hP hSpqr hs.1 hAddrLo hAddrHi hs.2.1 hs.2.2.1 hOK hDA A hA)
    hCert (2 ^ 10) 15 15
    (fun {r_A} dfltB basePC => hybridAnsCapFallbackCode (r_R := R_sig.r) (r_A := r_A) dfltB basePC)
    (by have : 2 ^ 16 ≤ n := hs.2.1; omega) (by decide)
    (fun stageB dfltB _ => hybridAnsCapFallback_spec S w n stageB dfltB hs.1.1 hs.2.1) hRes

set_option linter.constructorNameAsVariable false in
/-- **Tight `2 ^ 27` hybrid `gdh` native linker** at `ansA := hybridShcrAnsBudget S`, `nIO := keyIndNIO n`. -/
theorem hybrid_gdh_link_tight
    {S : Setup} {P : Primitives} {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    let q_ddh := gdhQueryBudget S b
    let q_sig := 2 * min S.N_spk_tot S.N_recv
    let q_prim := gdhPrimQueryBudget S b
    let R_gdh := (canonKeyIndHeadlineRedsT S b w n).gdh
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)) (pqxdhDescH (2 ^ 27) D_A) gdhNat ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh (keyIndGame S) A.1.run b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  intro q_ddh q_sig q_prim R_gdh
  have hF := ki_gdh_fuels_okT S b hs (canonKeyIndSplitNums S b) (canonKeyIndSplitOK S b).gdh
  have hCH := keyIndGdhCHT_closed S b w n hs hb
  have hQC := (keyIndQueryCapHypsT_closed S).gdh b w n hs hb
  have hEqR : R_gdh = (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).gdh := by
    dsimp only [R_gdh]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  have hRaw := keyInd_gdh_rawStats hs (canonKeyIndHeadlineFuels S b n)
  have hCert : HndlTightCert1 (2 ^ 27) R_gdh :=
    hEqR.symm ▸ HndlTightCert1.of_raw (nfbN₀ := 44) (K_pc := 21) hRaw natFieldBits_two_pow_20_le
  have hRes := mkHndlRes1_hybrid (R := R_gdh) (by rw [hEqR, hRaw.r_eq]; decide)
    ⟨hEqR.symm ▸ hF.1, hEqR.symm ▸ hF.2.1, hEqR.symm ▸ hF.2.2, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
    (kiTGdh_hndlHonestResp_hybrid hs hb)
  exact hndl_gdh_link_tight_gen (mkHybridKeyIndCtxAt hP hSpqr hs.1 hAddrLo hAddrHi hs.2.1 hs.2.2.1 hOK hDA A hA)
    hCert (2 ^ 10) 15 15
    (fun {r_A} dfltB basePC => hybridAnsCapFallbackCode (r_R := R_gdh.r) (r_A := r_A) dfltB basePC)
    (by have : 2 ^ 16 ≤ n := hs.2.1; omega) (by decide)
    (fun stageB dfltB _ => hybridAnsCapFallback_spec S w n stageB dfltB hs.1.1 hs.2.1) hRes

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt
