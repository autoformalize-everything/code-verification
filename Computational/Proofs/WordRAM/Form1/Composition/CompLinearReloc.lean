/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (transitive public export for FlatCliModelInstStats)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (compileRed2B appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim2
-- proof-setup: allow-public-import (PrefRelocLinearOK, prefPhaseLenSum appear in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
-- proof-setup: allow-public-import (compTwoOpsInst, prefixLiftQueryCodecSpecInst, guardedRC2Of appear in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
-- proof-setup: allow-public-import (transitive public export for FlatCliModelInstStats)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
-- proof-setup: allow-public-import (extraTblOfTwoOps appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
-- proof-setup: allow-public-import (withKindFuels2 appears in public theorem signatures)
public import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Exact Raw-Program `length`, `descBits`, and Linear-Relocation Closers (`CompLinearReloc`)

Untrusted, proofs only (`std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc

open scoped BigOperators
open _root_.ReductionDsl (atomicPureOps)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMInstr RAMProgram RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open Compile.CompCompile (compLen compReq)
open Compile.CompileSim2 (compileRed2B)
open Compile.ExtAssembleC (concreteExtCodeC)
open Compile.Interface (numRegs)
open CompPlainProg (compilePhase_counts_le plainExt_compFullEMFInst plainGen_atomicSampCodeR
  plainProg_compCdPC plainProg_compFin2PC plainProg_compHandlePC plainProg_compInitPC
  plainProg_compPreSaveQPC plainProg_compResPairPC prefHTag prefMTag prefQTag
  queryCountsOK_prefixLiftQueryCode)
open CompRelocWeight (PrefRelocLinearOK fmaxInstr prefPhaseHaltSum prefPhaseLenSum
  prefPhaseQuerySum prefPhaseRelocWeight25 prefTransducerRelocWeight25 wideSumAt)
open CompTightCompilerBounds (prefixGuarded_raw_stats_of_uCompG)
open CompTightDescBits (redsHalted_prefixRed_cresLe)
open HaltedCompPureKit (compTwoOpsInst)
open HaltedNativeHolesInst (extraTblOfTwoOps)
open HaltedPhaseWrappers (compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR
  compNatTSC compNatTSF compNatTSI)
open HaltedPrefixGuardedClose (guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR)
open HaltedPrefixGuardedDefs (haltedPurePrefixRed2Guarded)
open HaltedQueryCodecInst (hwFour prefixLiftQueryCodecSpecInst)
open Inst1 (hwPos)
open Inst2 (prefixSampCode)
open PureifyOps (compFullEMF)
open Form1.KindFuel (withKindFuels2)

private theorem wideSumAt_eq_wideSum {r : ℕ} (N : ℕ) (p : RAMProgram r) :
    wideSumAt N p = Compile.CodeSize.wideSum N p := by
  have hf : ∀ i : RAMInstr r, fmaxInstr i = Compile.CodeSize.fmax i := fun i => by
    cases i with | branch c _ => cases c <;> rfl | _ => rfl
  induction p with
  | nil => rfl
  | cons i tl ih =>
    simp only [wideSumAt, Compile.CodeSize.wideSum, List.map_cons, List.sum_cons,
      CompRelocWeight.wideBitsAt, Compile.CodeSize.wideBits, hf] at ih ⊢
    omega

theorem haltedPrefixGuarded_raw_len_and_descBits {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart)
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    prefPhaseLenSum R ≤ 2183506 ∧
    R.descBits ≤ 229691774 ∧
    R.descBits ≤ 2 ^ 28 ∧
    R.descBits ≤ 2 ^ 50 ∧
    PrefRelocLinearOK R (2 ^ 28) := by
  intro MP_args twoOps qcs qDR qInst Rp' E EC rc R
  obtain ⟨hLen, hWide, hDesc, hQW⟩ := prefixGuarded_raw_stats_of_uCompG S ℓ P C K qep decT encT
    Dh encPt hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
    (redsHalted_prefixRed_cresLe (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst k)
  let io := sessionIOBound ℓ qep n; let fb := compNatFB io; let hb := compNatHB io
  have hPh := compilePhase_counts_le w E (plainExt_compFullEMFInst ℓ Pt w hWin)
    (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
    (fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s) qcs.qc _ _ _
    (queryCountsOK_prefixLiftQueryCode ℓ Pt MP_args w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23) io)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) fb hb (compReq E EC Rp'.init) 0
    (compLen E EC Rp'.init) (compNatTDI w) compNatTSI 3
  have hP2 := plainProg_compPreSaveQPC S ℓ w Pt (hwFour hWin) fb (compReq E EC Rp'.handlePre) xP
    (compLen E EC Rp'.handlePre) (guardedTDS w io) (guardedTSP io) 3
  have hP3 := plainProg_compCdPC ℓ w Pt (hwPos hWin) fb (compReq E EC Rp'.chDone) 250000
    (compLen E EC Rp'.chDone) (compNatTDC w) compNatTSC 3
  have hP4 := plainProg_compResPairPC S ℓ w Pt (hwPos hWin) fb (compReq E EC Rp'.resume) 0
    (compLen E EC Rp'.resume) (compNatTDR w) guardedTSR 4
  have hP5 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin) fb (compReq E EC Rp'.handlePost) xO
    (compLen E EC Rp'.handlePost) (guardedTDS w io) (guardedTSO io) 3
  have hP6 := plainProg_compFin2PC ℓ w Pt (hwPos hWin) fb (compReq E EC Rp'.finish) xF
    (compLen E EC Rp'.finish) (compNatTDF w) compNatTSF 3
  obtain ⟨hQ1, hH1, hM1⟩ := hPh rc.init hP1.1 hP1.2 Rp'.init
  obtain ⟨hQ2, hH2, hM2⟩ := hPh rc.pre hP2.1 hP2.2 Rp'.handlePre
  obtain ⟨hQ3, hH3, hM3⟩ := hPh rc.cd hP3.1 hP3.2 Rp'.chDone
  obtain ⟨hQ4, hH4, hM4⟩ := hPh rc.res hP4.1 hP4.2 Rp'.resume
  obtain ⟨hQ5, hH5, hM5⟩ := hPh rc.post hP5.1 hP5.2 Rp'.handlePost
  obtain ⟨hQ6, hH6, hM6⟩ := hPh rc.fin hP6.1 hP6.2 Rp'.finish
  have hQSum := hQW (prefQTag ℓ Pt MP_args w (hwPos hWin)) 1 155 (fun _ _ => le_rfl)
    (fun g => by cases g <;> (dsimp only [prefQTag]; omega))
  have hHSum := hQW (prefHTag ℓ Pt MP_args w (hwPos hWin)) 1 154 (fun _ _ => le_rfl)
    (fun g => by cases g <;> (dsimp only [prefHTag]; omega))
  have hMSum := hQW (prefMTag ℓ Pt MP_args w (hwPos hWin)) 0 154 (fun _ _ => le_rfl)
    (fun g => by cases g <;> (dsimp only [prefMTag]; omega))
  have hWideAt : wideSumAt (2 ^ 25) R.initP + wideSumAt (2 ^ 25) R.handlePreP +
      wideSumAt (2 ^ 25) R.chDoneP + wideSumAt (2 ^ 25) R.resumeP +
      wideSumAt (2 ^ 25) R.handlePostP + wideSumAt (2 ^ 25) R.finishP ≤ 15707790 := by
    simp only [wideSumAt_eq_wideSum]; exact hWide
  have hLen' : prefPhaseLenSum R ≤ 2183506 := hLen
  have hDesc' : R.descBits ≤ 229691774 := hDesc
  refine ⟨hLen', hDesc', by omega, by omega,
    ⟨by change numRegs ≤ 256; decide, by omega, by unfold prefPhaseLenSum at hLen' ⊢; omega, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [prefPhaseQuerySum, prefPhaseHaltSum, prefTransducerRelocWeight25,
      prefPhaseRelocWeight25, prefPhaseLenSum, R, withKindFuels2, compileRed2B,
      Compile.TwoStage.mkTwoStage, EC, Rp', MP_args, qDR, qInst] at *
    omega

end Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
