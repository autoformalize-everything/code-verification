/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.FsSpkIoFacts
import Computational.Proofs.Tactics.RdslBoundTactic
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.FsAtomicMacrosCost
import Mathlib.Tactic.Linarith

/-! # Two-stage reduction bounds for `FsAtomicBounds` -/

public section

set_option autoImplicit false

open ReductionDsl (Ty Expr Comp Ops Iface CostedReduction TwoStageCostedReduction
  UniformSamplerTag bits unifSamplers atomicFsOps_sizeHonest atomicBaseSamplers_sizeHonest
  coinOnlyBaseIface slotOtccaTargetIface fsaeadPubTargetIface fsaeadPubCodec fsaeadRatchetCodec
  atomicSig_ioCapSound atomicFsOps_noTbl fsPub_ioHonest fsPrg_ioHonest fsMulti_ioHonest)

namespace Computational.Proofs.ReductionDsl.FsAtomicBounds

open OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lChainPRG lAeadR lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoVerification.LibsignalSession (LCt ratchetFsAdapterBudget fsRatchetCostBudget
  GRedBounded GTwoStageBounded)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy gTwoStageBounded_of_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (exprCostBound compCostBound
  compilePureRed_size_le compilePureRed_totalQueries_le
  compilePureTwoStageRed compilePureTwoStageRed_totalCost_le_UB
  compilePureTwoStageRed_size_le_nodes compilePureTwoStageRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  sampleU64Comp sampleIdealComp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles

private lemma sum_elim_zero {α β : Type} (x : α ⊕ β) :
    Sum.elim (fun _ : α => (0 : ℕ)) (fun _ : β => 0) x = 0 := by cases x <;> rfl

section HybProgBounds

open CryptoGames.FSAEAD.Thm5.Costed

section Abbrevs

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

abbrev lAE := lAeadR C clampedProtoSignalCodec ℓ encT idOf
abbrev lG := lChainPRG C.F
abbrev HSig' (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt
abbrev HSamp' (Pt : Type) (ℓ : ℕ) :=
  unifSamplers (S := HSig' Pt ℓ) CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)
abbrev HybOps' :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := HSig' Pt ℓ)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ss))
      (Ty.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
      (fun pw => PRGScheme.gen (lG C (Prod.fst pw)) (Prod.snd pw)) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := HSig' Pt ℓ)
      (CryptoGames.FSAEAD.Costed.bt .rs)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)
      (CryptoGames.FSAEAD.Costed.bt .ct) (lAE C ℓ encT idOf) 1 Ty.unit (fun _ => ()))
abbrev PrgRedZeroIface' :=
  Iface.withSamp
    (Iface.withSamp (CryptoGames.PRG.Costed.prgIface (HSig' Pt ℓ))
      (CryptoGames.OTCCA.Costed.idealSamplers (S := HSig' Pt ℓ)
        (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (HSamp' Pt ℓ)
abbrev MultiRedIface' :=
  Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface (S := HSig' Pt ℓ)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (HSamp' Pt ℓ)

end Abbrevs

section PrivHelpers

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (HSig' Pt ℓ) T}

local notation "HI" => I₀.withSamp (HSamp' Pt ℓ)
local notation "AE'" => lAE C ℓ encT idOf
local notation "HO" => HybOps' C ℓ encT idOf

private lemma genUpToC_ub_le {Γ}
    {sC : (HI).smp.Samp → ℕ} {qC : (HI).Tag → ℕ}
    (_hsMK : sC (.inr (.base false)) ≤ 260) (_hsCK : sC (.inr (.base true)) ≤ 260)
    {jPos qR : ℕ} (hj : jPos ≤ qR + 25002) (i : Expr HO Γ .nat) (s : Expr HO Γ stTy) :
    compCostBoundUB hybOpCU sC qC (genUpToC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos i s) ≤
      exprCostBoundUB hybOpCU i + exprCostBoundUB hybOpCU s + 45500000 + 5 * qR := by
  have hbJ := bits_le_qR_add_15 hj
  change compCostBoundUB hybOpCU sC qC (genUpToC (I₀ := I₀) AE' (lG C) 1 1 25000 jPos i s) ≤ _
  rdsl_ub!

private lemma chainFromC_ub_le {Γ} {sC : (HI).smp.Samp → ℕ} {qC : (HI).Tag → ℕ}
    (fuel : ℕ) (c : Expr HO Γ .nat) (w : Expr HO Γ _) (m : Expr HO Γ .nat) :
    compCostBoundUB hybOpCU sC qC (chainFromC (I := HI) AE' (lG C) 1 1 fuel c w m) ≤
      exprCostBoundUB hybOpCU c + exprCostBoundUB hybOpCU w + exprCostBoundUB hybOpCU m + 20 + 100 * fuel := by
  rdsl_ub!

private lemma senderKeyBody_ub_le {Γ} {sC : (HI).smp.Samp → ℕ} {qC : (HI).Tag → ℕ}
    (hsCK : sC (.inr (.base true)) ≤ 260) (qR : ℕ) :
    compCostBoundUB hybOpCU sC qC (senderKeyBody (I₀ := I₀) AE' (lG C) 1 1 qR (Γ := Γ)) ≤
      2000 + 150 * qR := by rdsl_ub!

private lemma decIdxBody_ub_le {Γ} {sC : (HI).smp.Samp → ℕ} {qC : (HI).Tag → ℕ}
    {mSlot qR : ℕ} (hm : mSlot ≤ qR + 25002)
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr HO Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000) :
    compCostBoundUB hybOpCU sC qC (decIdxBody (I := HI) AE' (lG C) 1 1 mSlot specialDec (Γ := Γ)) ≤
      1000000 + 10 * qR := by
  have hbM := bits_le_qR_add_15 hm
  cases specialDec <;> dsimp only [decIdxBody]
  · rdsl_ub!
  · rdsl_ub! using [hDec]

private lemma encIdxBody_ub_le {Γ} {sC : (HI).smp.Samp → ℕ} {qC : (HI).Tag → ℕ}
    {mSlot qR : ℕ} (hm : mSlot ≤ qR + 25002)
    (sampleIdeal : ∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _)
    (specialEnc : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hId : ∀ {Δ} (ia : Expr HO Δ _), compCostBoundUB hybOpCU sC qC (sampleIdeal ia) ≤ exprCostBoundUB hybOpCU ia + 2500000)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr HO Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 2600000) :
    compCostBoundUB hybOpCU sC qC (encIdxBody (I := HI) AE' (lG C) 1 1 mSlot sampleIdeal specialEnc (Γ := Γ)) ≤
      8500000 + 10 * qR := by
  have hbM := bits_le_qR_add_15 hm
  cases specialEnc <;> dsimp only [encIdxBody]
  · rdsl_ub! using [hId]
  · rdsl_ub! using [hId, hEnc]

private lemma receiveBody_ub_le {Γ} {sC : (HI).smp.Samp → ℕ} {qC : (HI).Tag → ℕ}
    (hsMK : sC (.inr (.base false)) ≤ 260) (hsCK : sC (.inr (.base true)) ≤ 260)
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr HO Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000) :
    compCostBoundUB hybOpCU sC qC (receiveBody (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)) ≤ 52000000 + 100 * qR := by
  have hbS : bits 25000 ≤ qR + 15 := bits_le_qR_add_15 (by omega)
  have hgu := fun {Δ} i s => genUpToC_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hsMK hsCK hj (Γ := Δ) i s
  have hdec := fun {Δ} => decIdxBody_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hm specialDec hDec (Γ := Δ)
  have hmfj : maxForwardJumps = 25000 := rfl
  rdsl_ub_step! keeping [genUpToC, decIdxBody] using [hgu, hdec]
  simp only [hmfj]; omega

private lemma genUpToC_size_le {Γ} {jPos qR : ℕ} (hj : jPos ≤ qR + 25002)
    (i : Expr HO Γ .nat) (s : Expr HO Γ stTy) :
    (genUpToC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos i s).size ≤
      i.size + s.size + 800 + 2 * bits qR := by
  have hbJ := bits_le_bits_add_16 hj; have := bits_25000_le; have := bits_25001_le
  rdsl_ub_step!; simp only [sum_elim_zero]; omega

private lemma chainFromC_size_le {Γ} (fuel : ℕ)
    (c : Expr HO Γ .nat) (w : Expr HO Γ _) (m : Expr HO Γ .nat) :
    (chainFromC (I := HI) AE' (lG C) 1 1 fuel c w m).size ≤
      c.size + w.size + m.size + 120 + bits fuel := by
  rdsl_ub_step!; simp only [sum_elim_zero]; omega

private lemma senderKeyBody_size_le {Γ} (qR : ℕ) :
    (senderKeyBody (I₀ := I₀) AE' (lG C) 1 1 qR (Γ := Γ)).size ≤ 250 + 2 * bits qR := by
  rdsl_ub_step!; simp only [sum_elim_zero]; omega

private lemma genUpToC_nodes_le {Γ} (jPos : ℕ) (i : Expr HO Γ .nat) (s : Expr HO Γ stTy) :
    (genUpToC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos i s).nodes ≤
      i.nodes + s.nodes + 800 := by rdsl_ub!

private lemma chainFromC_nodes_le {Γ} (fuel : ℕ)
    (c : Expr HO Γ .nat) (w : Expr HO Γ _) (m : Expr HO Γ .nat) :
    (chainFromC (I := HI) AE' (lG C) 1 1 fuel c w m).nodes ≤
      c.nodes + w.nodes + m.nodes + 120 := by rdsl_ub!

private lemma senderKeyBody_nodes_le {Γ} (qR : ℕ) :
    (senderKeyBody (I₀ := I₀) AE' (lG C) 1 1 qR (Γ := Γ)).nodes ≤ 250 := by rdsl_ub!

private lemma receiveBody_size_le {Γ} {jPos mSlot qR : ℕ}
    (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hDec : match specialDec with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).size ≤ x.size + 20) :
    (receiveBody (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)).size ≤ 2500 + 10 * bits qR := by
  have hbM := bits_le_bits_add_16 hm; have := bits_25000_le
  have hgu := fun {Δ} i s => genUpToC_size_le C ℓ encT idOf (I₀ := I₀) hj (Γ := Δ) i s
  cases specialDec <;> dsimp only [receiveBody, decIdxBody]
  · rdsl_ub_step! keeping [genUpToC] using [hgu]; simp only [sum_elim_zero]; omega
  · rdsl_ub_step! keeping [genUpToC] using [hgu, hDec]; simp only [sum_elim_zero]; omega

private lemma hybHandlePreC_size_le {jPos mSlot qR : ℕ}
    (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _)
    (specialEnc : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hId : ∀ {Δ} (ia : Expr HO Δ _), (sampleIdeal ia).size ≤ ia.size + 20)
    (hEnc : match specialEnc with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).size ≤ x.size + 40)
    (hDec : match specialDec with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).size ≤ x.size + 20) :
    (hybHandlePreC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR jPos mSlot la
      sampleIdeal specialEnc specialDec).size ≤ 14000 + 60 * bits qR := by
  have hbM := bits_le_bits_add_16 hm; have := bits_25000_le
  have hgu := fun {Δ} i s => genUpToC_size_le C ℓ encT idOf (I₀ := I₀) hj (Γ := Δ) i s
  have hrcv := fun {Δ} => receiveBody_size_le C ℓ encT idOf (I₀ := I₀) hj hm la specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_size_le C ℓ encT idOf (I₀ := I₀) qR (Γ := Δ)
  cases specialEnc <;> dsimp only [hybHandlePreC, transmitBody, challengeBody, encIdxBody]
  · rdsl_ub_step! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId]
    simp only [sum_elim_zero]; omega
  · rdsl_ub_step! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId, hEnc]
    simp only [sum_elim_zero]; omega

private lemma hybResumeC_size_le (qR : ℕ) (la : Bool) :
    (hybResumeC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR la).size ≤ 1500 + 10 * bits qR := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hbMul : bits (25001 * qR) ≤ bits qR + 16 := by
    have := SizeBudgetBridge.bits_mul_le 25001 qR; have := bits_25001_le; omega
  have hcc := fun {Δ} f c w m => chainFromC_size_le C ℓ encT idOf (I₀ := I₀) f (Γ := Δ) c w m
  have hsk := fun {Δ} => senderKeyBody_size_le C ℓ encT idOf (I₀ := I₀) qR (Γ := Δ)
  rdsl_ub_step! keeping [chainFromC, senderKeyBody] using [hcc, hsk]
  simp only [hmfj, Nat.reduceAdd]; omega

private lemma receiveBody_nodes_le {Γ} (jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hDec : match specialDec with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).nodes ≤ x.nodes + 20) :
    (receiveBody (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)).nodes ≤ 2500 := by
  have hgu := fun {Δ} i s => genUpToC_nodes_le C ℓ encT idOf (I₀ := I₀) jPos (Γ := Δ) i s
  cases specialDec <;> dsimp only [receiveBody, decIdxBody]
  · rdsl_ub! keeping [genUpToC] using [hgu]
  · rdsl_ub! keeping [genUpToC] using [hgu, hDec]

private lemma hybHandlePreC_nodes_le (jPos mSlot qR : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _)
    (specialEnc : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hId : ∀ {Δ} (ia : Expr HO Δ _), (sampleIdeal ia).nodes ≤ ia.nodes + 20)
    (hEnc : match specialEnc with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).nodes ≤ x.nodes + 40)
    (hDec : match specialDec with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).nodes ≤ x.nodes + 20) :
    (hybHandlePreC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR jPos mSlot la
      sampleIdeal specialEnc specialDec).nodes ≤ 14000 := by
  have hgu := fun {Δ} i s => genUpToC_nodes_le C ℓ encT idOf (I₀ := I₀) jPos (Γ := Δ) i s
  have hrcv := fun {Δ} => receiveBody_nodes_le C ℓ encT idOf (I₀ := I₀) jPos mSlot la specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_nodes_le C ℓ encT idOf (I₀ := I₀) qR (Γ := Δ)
  cases specialEnc <;> dsimp only [hybHandlePreC, transmitBody, challengeBody, encIdxBody]
  · rdsl_ub! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId]
  · rdsl_ub! keeping [genUpToC, receiveBody, senderKeyBody] using [hgu, hrcv, hsk, hId, hEnc]

private lemma hybResumeC_nodes_le (qR : ℕ) (la : Bool) :
    (hybResumeC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR la).nodes ≤ 1500 := by
  have hcc := fun {Δ} f c w m => chainFromC_nodes_le C ℓ encT idOf (I₀ := I₀) f (Γ := Δ) c w m
  have hsk := fun {Δ} => senderKeyBody_nodes_le C ℓ encT idOf (I₀ := I₀) qR (Γ := Δ)
  rdsl_ub! keeping [chainFromC, senderKeyBody] using [hcc, hsk]

private lemma genUpToC_queries {Γ} (w : (HI).Tag → ℕ) (jPos : ℕ)
    (i : Expr HO Γ .nat) (s : Expr HO Γ stTy) :
    (genUpToC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos i s).queries w (fun _ => 0) = 0 := by
  simp [genUpToC, genUpToBody, genStepKcBody, callC, Comp.queries]

private lemma receiveBody_queries_le {Γ} (w : (HI).Tag → ℕ) (jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hDec : match specialDec with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).queries w (fun _ => 0) ≤ 1) :
    (receiveBody (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps jPos mSlot la
      specialDec (Γ := Γ)).queries w (fun _ => 0) ≤ 1 := by
  have hg := fun {Δ} i s => genUpToC_queries C ℓ encT idOf (I₀ := I₀) w jPos (Γ := Δ) i s
  cases specialDec
  · simp [receiveBody, decIdxBody, prependNewSkippedBody, callC, Comp.queries, hg]
  · simp only [receiveBody, decIdxBody, prependNewSkippedBody, callC, Comp.queries, hg,
      Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.zero_max, Nat.max_zero, max_le_iff]
    exact ⟨hDec _, hDec _⟩

private lemma hybHandlePreC_queries_le (w : (HI).Tag → ℕ) (jPos mSlot qR : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _)
    (specialEnc : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (specialDec : Option (∀ {Δ}, Expr HO Δ _ → Comp HO HI Δ _))
    (hId : ∀ {Δ} (ia : Expr HO Δ _), (sampleIdeal ia).queries w (fun _ => 0) = 0)
    (hEnc : match specialEnc with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).queries w (fun _ => 0) ≤ 1)
    (hDec : match specialDec with
      | none => True | some f => ∀ {Δ} (x : Expr HO Δ _), (f x).queries w (fun _ => 0) ≤ 1) :
    (hybHandlePreC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR jPos mSlot la
      sampleIdeal specialEnc specialDec).queries w (fun _ => 0) ≤ 1 := by
  have hg := fun {Δ} i s => genUpToC_queries C ℓ encT idOf (I₀ := I₀) w jPos (Γ := Δ) i s
  have hr := fun {Δ} => receiveBody_queries_le C ℓ encT idOf (I₀ := I₀) w jPos mSlot la specialDec hDec (Γ := Δ)
  have hsk : ∀ {Δ}, (senderKeyBody (I₀ := I₀) AE' (lG C) 1 1 qR (Γ := Δ)).queries w (fun _ => 0) = 0 :=
    fun {_} => rfl
  cases specialEnc <;>
    simp only [hybHandlePreC, transmitBody, challengeBody, corruptSenderBody, deliverBody,
      injectBody, encIdxBody, callC, Comp.queries, hg, hsk, hId, Nat.add_zero, Nat.zero_add,
      max_le_iff, Nat.zero_le, true_and, and_true]
  · exact ⟨hr, hr⟩
  · exact ⟨hEnc _, hEnc _, hr, hr⟩

private lemma hybResumeC_queries (w : (HI).Tag → ℕ) (qR : ℕ) (la : Bool) :
    (hybResumeC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR la).queries w (fun _ => 0) = 0 := by
  have hcc : ∀ {Δ} f c wk m,
      (chainFromC (I := HI) AE' (lG C) 1 1 f c wk m (Γ := Δ)).queries w (fun _ => 0) = 0 :=
    fun {_} _ _ _ _ => rfl
  have hsk : ∀ {Δ}, (senderKeyBody (I₀ := I₀) AE' (lG C) 1 1 qR (Γ := Δ)).queries w (fun _ => 0) = 0 :=
    fun {_} => rfl
  simp [hybResumeC, corruptReceiverResumeBody, corruptReceiverDBody, callC, Comp.queries, hcc, hsk]

end PrivHelpers

section PublicHybCost

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

lemma hybHandlePreC_cost_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (hsMK : sC (Sum.inr (UniformSamplerTag.base false)) ≤ 260)
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260)
    {jPos mSlot qR : ℕ} (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (hId : ∀ {Δ} (ia : Expr _ Δ _),
      compCostBoundUB hybOpCU sC qC (sampleIdeal ia) ≤ exprCostBoundUB hybOpCU ia + 2500000)
    (hEnc : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _),
          compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 2600000)
    (hDec : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr _ Δ _),
          compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000) :
    compCostBound hybOpCU sC qC
      (hybHandlePreC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
        sampleIdeal specialEnc specialDec) ≤
      60000000 + 2000 * qR := by
  have hgu := fun {Δ} i s => genUpToC_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hsMK hsCK hj (Γ := Δ) i s
  have henc := fun {Δ} => encIdxBody_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hm sampleIdeal specialEnc
    hId hEnc (Γ := Δ)
  have hrcv := fun {Δ} => receiveBody_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hsMK hsCK hj hm la
    specialDec hDec (Γ := Δ)
  have hsk := fun {Δ} => senderKeyBody_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hsCK qR (Γ := Δ)
  have htr : ∀ {Δ}, compCostBound hybOpCU sC qC
      (transmitBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot
        sampleIdeal specialEnc (Γ := Δ)) ≤ 54500000 + 100 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans
      (by rdsl_ub! keeping [genUpToC, encIdxBody] using [hgu, henc])
  have hch : ∀ {Δ}, compCostBound hybOpCU sC qC
      (challengeBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps jPos mSlot
        sampleIdeal specialEnc (Γ := Δ)) ≤ 54500000 + 100 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans
      (by rdsl_ub! keeping [genUpToC, encIdxBody] using [hgu, henc])
  have hcs : ∀ {Δ}, compCostBound hybOpCU sC qC
      (corruptSenderBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 qR la (Γ := Δ)) ≤
      5000 + 200 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [senderKeyBody] using [hsk])
  have hdl : ∀ {Δ}, compCostBound hybOpCU sC qC
      (deliverBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
        specialDec (Γ := Δ)) ≤ 56000000 + 1000 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [receiveBody] using [hrcv])
  have hij : ∀ {Δ}, compCostBound hybOpCU sC qC
      (injectBody (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR jPos mSlot la
        specialDec (Γ := Δ)) ≤ 56000000 + 1000 * qR :=
    fun {_} => (compCostBound_le_UB _ _ _ _).trans (by rdsl_ub! keeping [receiveBody] using [hrcv])
  rdsl_ub! keeping [transmitBody, challengeBody, corruptSenderBody, deliverBody, injectBody]
    using [htr, hch, hcs, hdl, hij]

lemma hybResumeC_cost_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (HSig' Pt ℓ) T}
    {sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ}
    {qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ}
    (hsCK : sC (Sum.inr (UniformSamplerTag.base true)) ≤ 260) (qR : ℕ) (la : Bool) :
    compCostBound hybOpCU sC qC
      (hybResumeC (I₀ := I₀) (lAE C ℓ encT idOf) (lG C) 1 1 maxForwardJumps qR la) ≤
      20000 + 12000000 * qR := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hcc := fun {Δ} f c w m => chainFromC_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) f (Γ := Δ) c w m
  have hsk := fun {Δ} => senderKeyBody_ub_le C ℓ encT idOf (I₀ := I₀) (sC := sC) (qC := qC) hsCK qR (Γ := Δ)
  refine (compCostBound_le_UB _ _ _ _).trans ?_
  rdsl_ub_step! keeping [chainFromC, senderKeyBody] using [hcc, hsk]
  simp only [hmfj]; omega

end PublicHybCost

end HybProgBounds

section AllProgBounds

open CryptoGames.FSAEAD.Costed
open CryptoGames.FSAEAD.Thm5.Costed

section PrivBounds

variable {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}

local notation "AE'" => lAE C ℓ encT idOf
local notation "RCodec" =>
  ratchetCodec (CK := BitVec 256) (MK := BitVec 256)
    (AD := Header Pt × LibsignalMsgPublicPart) (Pub := Unit) (M := Plain ℓ) (C := LCt)

private lemma hybFinishC_bounds {ι : Type} {T : OracleSpec ι} {I : Iface (HSig' Pt ℓ) T}
    (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ) (la : Bool) :
    compCostBound hybOpCU sC qC (hybFinishC (I := I) AE' (lG C) 1 1 la) ≤ 100 ∧
    (hybFinishC (I := I) AE' (lG C) 1 1 la).size ≤ 100 ∧
    (hybFinishC (I := I) AE' (lG C) 1 1 la).nodes ≤ 50 := by
  refine ⟨(compCostBound_le_UB _ _ _ _).trans ?_, ?_, ?_⟩
  all_goals dsimp only [hybFinishC, orE, beqBoolE, hsLf, hsB, hsWin]; unfold_vars
  · dsimp only [compCostBoundUB, exprCostBoundUB]; omega
  · dsimp only [Comp.size, Expr.size]; omega
  · dsimp only [Comp.nodes, Expr.nodes]; omega

private lemma hybFinishAuthC_bounds {ι : Type} {T : OracleSpec ι} {I : Iface (HSig' Pt ℓ) T}
    (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ) :
    compCostBound hybOpCU sC qC (hybFinishAuthC (I := I) AE' (lG C) 1 1) ≤ 100 ∧
    (hybFinishAuthC (I := I) AE' (lG C) 1 1).size ≤ 100 ∧
    (hybFinishAuthC (I := I) AE' (lG C) 1 1).nodes ≤ 50 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [hybFinishAuthC, compCostBound, exprCostBound]; omega
  · dsimp only [hybFinishAuthC, Comp.size, Expr.size]; omega
  · dsimp only [hybFinishAuthC, Comp.nodes, Expr.nodes]; omega

private lemma hybTwoStage_bounds_core {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₀ : Iface (HSig' Pt ℓ) T} {I₂ : Iface (ReductionDsl.atomicSig ℓ Pt) T}
    {rIn : Ty (HSig' Pt ℓ)}
    (M : FsAtomicMacros.PureMacroBundle (HybOps' C ℓ encT idOf)
      (ReductionDsl.atomicFsOps ℓ Pt C encT) (I₀.withSamp (HSamp' Pt ℓ)) I₂)
    (initC : Comp (HybOps' C ℓ encT idOf) (I₀.withSamp (HSamp' Pt ℓ)) [rIn] (.prod .unit stTy))
    (jPos mSlot qR qOut qep : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ _ → Comp (HybOps' C ℓ encT idOf) (I₀.withSamp (HSamp' Pt ℓ)) Δ _)
    (specialEnc : Option (∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ _ → Comp (HybOps' C ℓ encT idOf) (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (specialDec : Option (∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ _ → Comp (HybOps' C ℓ encT idOf) (I₀.withSamp (HSamp' Pt ℓ)) Δ _))
    (fin : Comp (HybOps' C ℓ encT idOf) (I₀.withSamp (HSamp' Pt ℓ)) [stTy, .bool, .unit] .bool)
    (hQ : mapTy M.baseTy (RCodec).Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy M.baseTy (RCodec).R = (fsaeadRatchetCodec ℓ Pt).R)
    (sC : (I₀.withSamp (HSamp' Pt ℓ)).smp.Samp → ℕ) (qC : (I₀.withSamp (HSamp' Pt ℓ)).Tag → ℕ)
    (w : I₂.Tag → ℕ) (ws : I₂.smp.Samp → ℕ)
    (hOp : ∀ o, (M.opMacro o).cost + 1 ≤ hybOpCU o)
    (hSamp : ∀ s, (M.sampMacro s).cost + 2 ≤ sC s)
    (hQuery : ∀ g, (M.queryMacro g).cost + 2 ≤ qC g)
    (hOpS : ∀ o, (M.opMacro o).size ≤ 650)
    (hSampS : ∀ s, (M.sampMacro s).size + 1 ≤ 650)
    (hQueryS : ∀ g, (M.queryMacro g).size + 1 ≤ 650)
    (hU2 : I₂.uCost ≤ 1000) (hSmpH : ReductionDsl.SampSizeHonest I₂.smp)
    (hIo : ReductionDsl.IoHonest (ReductionDsl.atomicFsOps ℓ Pt C encT) I₂ (fsaeadRatchetCodec ℓ Pt))
    (hsMK : sC (.inr (.base false)) ≤ 260) (hsCK : sC (.inr (.base true)) ≤ 260)
    (hj : jPos ≤ qR + 25002) (hm : mSlot ≤ qR + 25002)
    (hIdC : ∀ {Δ} (ia : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (sampleIdeal ia) ≤ exprCostBoundUB hybOpCU ia + 2500000)
    (hEncC : ∀ f, specialEnc = some f → ∀ {Δ} (x : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 2600000)
    (hDecC : ∀ f, specialDec = some f → ∀ {Δ} (x : Expr _ Δ _), compCostBoundUB hybOpCU sC qC (f x) ≤ exprCostBoundUB hybOpCU x + 70000)
    (hIdS : ∀ {Δ} (ia : Expr _ Δ _), (sampleIdeal ia).size ≤ ia.size + 20)
    (hEncS : ∀ f, specialEnc = some f → ∀ {Δ} (x : Expr _ Δ _), (f x).size ≤ x.size + 40)
    (hDecS : ∀ f, specialDec = some f → ∀ {Δ} (x : Expr _ Δ _), (f x).size ≤ x.size + 20)
    (hIdN : ∀ {Δ} (ia : Expr _ Δ _), (sampleIdeal ia).nodes ≤ ia.nodes + 20)
    (hEncN : ∀ f, specialEnc = some f → ∀ {Δ} (x : Expr _ Δ _), (f x).nodes ≤ x.nodes + 40)
    (hDecN : ∀ f, specialDec = some f → ∀ {Δ} (x : Expr _ Δ _), (f x).nodes ≤ x.nodes + 20)
    (hIC : compCostBound hybOpCU sC qC initC ≤ 500 + qR)
    (hIS : initC.size ≤ 220 + bits qR) (hIN : initC.nodes ≤ 50)
    (hFC : compCostBound hybOpCU sC qC fin ≤ 100) (hFS : fin.size ≤ 100) (hFN : fin.nodes ≤ 50) :
    let R : TwoStageCostedReduction (HybOps' C ℓ encT idOf) (I₀.withSamp (HSamp' Pt ℓ))
        (CryptoGames.FSAEAD.spec _ _ _ _ _) RCodec rIn .unit .bool .unit .unit .bool :=
      { σ := stTy, π := .unit, init := initC
        handlePre := hybHandlePreC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR jPos mSlot la
          sampleIdeal specialEnc specialDec
        chDone := hybChDoneC AE' (lG C) 1 1
        resume := hybResumeC (I₀ := I₀) AE' (lG C) 1 1 maxForwardJumps qR la
        handlePost := hybHandlePostC AE' (lG C) 1 1
        finish := fin }
    (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) M R hQ hR).totalQueries w ws qR ≤ qOut →
    GTwoStageBounded (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) M R hQ hR)
      w ws qR qOut (fsRatchetCostBudget qR qep) := by
  intro R hQry
  refine gTwoStageBounded_of_bounds _ _ _ _ _ _ ?_ ?_ hQry (atomicFsOps_sizeHonest ℓ Pt C encT)
    hSmpH (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) hIo
  · refine (compilePureTwoStageRed_totalCost_le_UB (fsaeadRatchetCodec ℓ Pt) M R hQ hR
      hybOpCU sC qC hOp hSamp hQuery
      (cInit := 500 + qR) (cHandlePre := 60000000 + 2000 * qR) (cHandlePost := 20)
      (cChDone := 10) (cResume := 20000 + 12000000 * qR) (cFin := 100)
      hIC
      (hybHandlePreC_cost_le C ℓ encT idOf hsMK hsCK hj hm la sampleIdeal specialEnc specialDec hIdC
        (by cases specialEnc with | none => trivial | some f => exact hEncC f rfl)
        (by cases specialDec with | none => trivial | some f => exact hDecC f rfl))
      (by dsimp only [R, hybHandlePostC]; unfold_vars; dsimp only [compCostBound, exprCostBound]; omega)
      (by dsimp only [R, hybChDoneC, compCostBound, exprCostBound]; omega)
      (hybResumeC_cost_le C ℓ encT idOf hsCK qR la) hFC qR).trans ?_
    have hcc : (fsaeadRatchetCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [fsaeadRatchetCodec]; omega
    have h1 : max (60000000 + 2000 * qR) 20 = 60000000 + 2000 * qR := by omega
    have h2 : max 10 (20000 + 12000000 * qR) = 20000 + 12000000 * qR := by omega
    rw [h1, h2]
    have hmax : max I₂.uCost (60000000 + 2000 * qR + (fsaeadRatchetCodec ℓ Pt).codecCost) ≤
        61000000 + 2000 * qR := by omega
    have := Nat.mul_le_mul_left qR hmax; have := fs_poly_le_fsRatchetCostBudget qR qep; nlinarith
  · refine (compilePureTwoStageRed_size_le_nodes (fsaeadRatchetCodec ℓ Pt) M R hQ hR 650
      hOpS hSampS hQueryS).trans ?_
    have hPS : R.handlePre.size ≤ 14000 + 60 * bits qR :=
      hybHandlePreC_size_le C ℓ encT idOf (I₀ := I₀) hj hm la sampleIdeal specialEnc specialDec hIdS
        (by cases specialEnc with | none => trivial | some f => exact hEncS f rfl)
        (by cases specialDec with | none => trivial | some f => exact hDecS f rfl)
    have hPN : R.handlePre.nodes ≤ 14000 :=
      hybHandlePreC_nodes_le C ℓ encT idOf (I₀ := I₀) jPos mSlot qR la sampleIdeal specialEnc specialDec hIdN
        (by cases specialEnc with | none => trivial | some f => exact hEncN f rfl)
        (by cases specialDec with | none => trivial | some f => exact hDecN f rfl)
    have hRS : R.resume.size ≤ 1500 + 10 * bits qR := hybResumeC_size_le C ℓ encT idOf (I₀ := I₀) qR la
    have hRN : R.resume.nodes ≤ 1500 := hybResumeC_nodes_le C ℓ encT idOf (I₀ := I₀) qR la
    have hPoS : R.handlePost.size ≤ 20 := by dsimp only [R, hybHandlePostC]; unfold_vars; dsimp only [Comp.size, Expr.size]; omega
    have hPoN : R.handlePost.nodes ≤ 20 := by dsimp only [R, hybHandlePostC]; unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega
    have hCS : R.chDone.size ≤ 20 := by dsimp only [R, hybChDoneC, Comp.size, Expr.size]; omega
    have hCN : R.chDone.nodes ≤ 20 := by dsimp only [R, hybChDoneC, Comp.nodes, Expr.nodes]; omega
    have hIS' : R.init.size ≤ 220 + bits qR := hIS
    have hIN' : R.init.nodes ≤ 50 := hIN
    have hFS' : R.finish.size ≤ 100 := hFS
    have hFN' : R.finish.nodes ≤ 50 := hFN
    refine size_le_fs_budget_of_qR (C₀ := 15000000) (C₁ := 3000) (by omega) (by omega) ?_
    dsimp only [TwoStageCostedReduction.size, TwoStageCostedReduction.nodes]
    omega

private lemma fsPrgRedAtomic_bounds_of_finish (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1))
    (fin : Comp (HybOps' C ℓ encT idOf) (PrgRedZeroIface' C ℓ encT) [stTy, .bool, .unit] .bool)
    (hfCost : compCostBound hybOpCU prgSC Empty.elim fin ≤ 100)
    (hfSize : fin.size ≤ 100) (hfNodes : fin.nodes ≤ 50) :
    GTwoStageBounded
      (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
        (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        { prgRedZeroProg AE' (lG C) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps j with
          finish := fin } rfl rfl)
      Empty.elim (fun _ => 0) qR 0 (fsRatchetCostBudget qR qep) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hj2 : j / 2 ≤ qR + 25002 := by omega
  have hbJ := bits_le_qR_add_15 hj2; have hbitsJ := bits_le_bits_add_16 hj2
  have hb0 : bits 0 = 1 := rfl
  let initC := (prgRedZeroProg AE' (lG C) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps j).init
  let sId : ∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ _ → Comp (HybOps' C ℓ encT idOf) (PrgRedZeroIface' C ℓ encT) Δ _ :=
    fun ia => Comp.sample (I := PrgRedZeroIface' C ℓ encT) (Sum.inl (Sum.inr ())) ia
  refine hybTwoStage_bounds_core (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) initC (j / 2) 0 qR 0 qep
    (CryptoGames.FSAEAD.Thm5.isLookaheadHop j) sId none none fin rfl rfl prgSC Empty.elim Empty.elim
    (fun _ => 0)
    (hybOpMacro_cost_le C ℓ encT idOf hℓ) (prgSampMacro_cost_le C ℓ encT idOf hℓ) (fun e => nomatch e)
    (fun o => by dsimp only [prgZeroMacroBundle]; have := hybOpMacro_size_le C ℓ encT idOf o; omega)
    (fun s => by have := prgSampMacro_size_le C ℓ encT idOf hℓ s; omega) (fun e => nomatch e)
    (by dsimp [coinOnlyBaseIface]; omega)
    (atomicBaseSamplers_sizeHonest ℓ Pt) (fsPrg_ioHonest ℓ Pt C encT)
    (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) hj2 (Nat.zero_le _)
    (fun {Δ} ia => by change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun {Δ} ia => by change ia.size + 1 ≤ ia.size + 20; omega)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun {Δ} ia => by change ia.nodes + 1 ≤ ia.nodes + 20; omega)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (by dsimp only [initC, prgRedZeroProg, initHSE, mkHS]; unfold_vars; dsimp only [compCostBound, exprCostBound, prgSC]; simp only [hb0]; omega)
    (by dsimp only [initC, prgRedZeroProg, initHSE, mkHS]; unfold_vars; dsimp only [Comp.size, Expr.size]; simp only [hb0]; omega)
    (by dsimp only [initC, prgRedZeroProg, initHSE, mkHS]; unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega)
    hfCost hfSize hfNodes ?_
  dsimp only [TwoStageCostedReduction.totalQueries]
  have hz : ∀ {Γ t} (c : Comp (ReductionDsl.atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      c.queries Empty.elim (fun _ => 0) = 0 := by
    intro Γ t c; induction c with | query g _ => exact nomatch g | _ => simp_all [Comp.queries]
  rw [hz, hz, hz, hz, hz, hz]; simp

private lemma fsMultiRedAtomic_bounds_of_finish (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) (la : Bool)
    (fin : Comp (HybOps' C ℓ encT idOf) (MultiRedIface' C ℓ encT) [stTy, .bool, .unit] .bool)
    (hfCost : compCostBound hybOpCU multiSC multiQC fin ≤ 100)
    (hfSize : fin.size ≤ 100) (hfNodes : fin.nodes ≤ 50)
    (hfQ : fin.queries (fun _ => 1) (fun _ => 0) = 0) :
    GTwoStageBounded
      (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
        (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
        { multiRedProg AE' (lG C) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1
            qR maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la with
          finish := fin } rfl rfl)
      (fun _ => 1) (fun _ => 0) qR qR (fsRatchetCostBudget qR qep) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  let N := if la then qR + (maxForwardJumps + 1) else qR
  have hN : N ≤ qR + 25002 := by dsimp [N]; split_ifs <;> omega
  have hb0 : bits 0 = 1 := rfl
  let I₀' := CryptoGames.OTCCA.Costed.otccaIface (S := HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  let initC : Comp (HybOps' C ℓ encT idOf) (I₀'.withSamp (HSamp' Pt ℓ)) [.unit] (.prod .unit stTy) :=
    (multiRedProg AE' (lG C) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1
      qR maxForwardJumps N la).init
  let sId : ∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ (.prod .nat (bt .ad)) →
      Comp (HybOps' C ℓ encT idOf) (I₀'.withSamp (HSamp' Pt ℓ)) Δ (bt .ct) :=
    fun ia => Comp.sample (I := I₀'.withSamp (HSamp' Pt ℓ)) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia
  let sEnc : Option (∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ (.prod (.prod .nat (bt .ad)) (bt .msg)) →
      Comp (HybOps' C ℓ encT idOf) (I₀'.withSamp (HSamp' Pt ℓ)) Δ (bt .ct)) :=
    some fun {Δ} => otSpecialEncC AE' (lG C) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (Γ := Δ)
  let sDec : Option (∀ {Δ}, Expr (HybOps' C ℓ encT idOf) Δ (.prod (.prod .nat (bt .ad)) (bt .ct)) →
      Comp (HybOps' C ℓ encT idOf) (I₀'.withSamp (HSamp' Pt ℓ)) Δ (.opt (bt .msg))) :=
    some fun {Δ} => otSpecialDecC AE' (lG C) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (Γ := Δ)
  refine hybTwoStage_bounds_core (I₀ := I₀') (multiMacroBundle (Pt := Pt) C ℓ encT idOf) initC N N qR qR qep
    la sId sEnc sDec fin rfl rfl multiSC multiQC (fun _ => 1) (fun _ => 0)
    (hybOpMacro_cost_le C ℓ encT idOf hℓ) (multiSampMacro_cost_le C ℓ encT idOf hℓ)
    (multiQueryMacro_cost_le C ℓ encT idOf hℓ)
    (fun o => by dsimp only [multiMacroBundle]; have := hybOpMacro_size_le C ℓ encT idOf o; omega)
    (fun s => by have := multiSampMacro_size_le C ℓ encT idOf hℓ s; omega)
    (fun g => by have := multiQueryMacro_size_le C ℓ encT idOf g; omega)
    (by dsimp [slotOtccaTargetIface]; omega)
    (atomicBaseSamplers_sizeHonest ℓ Pt) (fsMulti_ioHonest ℓ Pt C encT)
    (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega) hN hN
    (fun {Δ} ia => by change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun f hf {Δ} x => by
      cases Option.some.inj hf
      dsimp only [I₀', otSpecialEncC, callC, HybOps', MultiRedIface', Ops.sum,
        CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.OTCCA.Costed.otccaIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, multiSC, multiQC]; omega)
    (fun f hf {Δ} x => by cases Option.some.inj hf; change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000; omega)
    (fun {Δ} ia => by change ia.size + 1 ≤ ia.size + 20; omega)
    (fun f hf {Δ} x => by
      cases Option.some.inj hf
      dsimp only [I₀', otSpecialEncC, callC, HybOps', MultiRedIface', Ops.sum,
        CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.OTCCA.Costed.otccaIface, Iface.withSamp]
      unfold_vars; dsimp only [Comp.size, Expr.size]; omega)
    (fun f hf {Δ} x => by cases Option.some.inj hf; change x.size + 1 ≤ x.size + 20; omega)
    (fun {Δ} ia => by change ia.nodes + 1 ≤ ia.nodes + 20; omega)
    (fun f hf {Δ} x => by cases Option.some.inj hf; dsimp only [I₀', otSpecialEncC, callC]; unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega)
    (fun f hf {Δ} x => by cases Option.some.inj hf; change x.nodes + 1 ≤ x.nodes + 20; omega)
    (by dsimp only [initC, multiRedProg, initHSE, mkHS]; unfold_vars; dsimp only [compCostBound, exprCostBound, multiSC]; simp only [hb0]; omega)
    (by dsimp only [initC, multiRedProg, initHSE, mkHS]; unfold_vars; dsimp only [Comp.size, Expr.size]; simp only [hb0]; omega)
    (by dsimp only [initC, multiRedProg, initHSE, mkHS]; unfold_vars; dsimp only [Comp.nodes, Expr.nodes]; omega)
    hfCost hfSize hfNodes ?_
  refine (compilePureTwoStageRed_totalQueries_le (fsaeadRatchetCodec ℓ Pt)
    (multiMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => 1) (fun _ => 0)
    (fun _ => 1) (fun _ => 0)
    (fun s => by
      rcases s with u | (_ | N' | (_ | _)) <;> try cases u
      all_goals simp [multiMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries])
    (fun g => by cases g <;> simp [multiMacroBundle, Comp.queries]) qR).trans ?_
  have hhq := hybHandlePreC_queries_le C ℓ encT idOf (I₀ := I₀') (fun _ => 1) N N qR la sId sEnc sDec
    (fun {Δ} _ => rfl)
    (fun {Δ} _ => by dsimp only [sEnc, I₀', otSpecialEncC, callC, Comp.queries]; omega)
    (fun {Δ} _ => by dsimp only [sDec, I₀', otSpecialDecC, Comp.queries]; omega)
  have hrq := hybResumeC_queries C ℓ encT idOf (I₀ := I₀') (fun _ => 1) qR la
  dsimp only [TwoStageCostedReduction.totalQueries]
  have hiq : Comp.queries (I := I₀'.withSamp (HSamp' Pt ℓ)) (fun _ => 1) (fun _ => 0) initC = 0 := rfl
  have hcdq : Comp.queries (I := I₀'.withSamp (HSamp' Pt ℓ)) (fun _ => 1) (fun _ => 0)
      (hybChDoneC (I := I₀'.withSamp (HSamp' Pt ℓ)) AE' (lG C) 1 1) = 0 := rfl
  have hhpq : Comp.queries (I := I₀'.withSamp (HSamp' Pt ℓ)) (fun _ => 1) (fun _ => 0)
      (hybHandlePostC (I := I₀'.withSamp (HSamp' Pt ℓ)) AE' (lG C) 1 1) = 0 := rfl
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiq.le
    (Nat.mul_le_mul_left qR (max_le_max hhq hhpq.le)))
    (max_le_max hcdq.le hrq.le)) hfQ.le).trans ?_
  simp

end PrivBounds

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

omit [DecidableEq Pt] in
theorem fsPubRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) :
    GRedBounded (fsPubRedAtomic (Pt := Pt) C ℓ encT) (fun _ => 1) (fun _ => 0) qR qR
      (ratchetFsAdapterBudget qR qep) := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ _ _ _ ?_ ?_ ?_
    (atomicFsOps_sizeHonest ℓ Pt C encT) (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsPub_ioHonest ℓ Pt C encT)
  · dsimp only [fsPubRedAtomic]
    refine (compilePureRed_totalCost_le_UB (fsaeadPubCodec ℓ Pt)
      (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl pubOpC (fun s => nomatch s) (fun _ => 94000)
      (pubOpMacro_cost_le C ℓ encT hℓ) (fun s => nomatch s)
      (fun g => by
        cases g <;>
          (dsimp only [pubMacroBundle, fsaeadIface, mapTy, pubBaseTy]
           simp only [Comp.cost, Expr.cost]; omega))
      (cInit := 10) (cHandle := 1000000) (cFin := 10) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [pubRedProg, compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [pubRedProg, pubHandle, withPubE]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, pubOpC]; omega
    · dsimp only [pubRedProg]; unfold_vars; dsimp only [compCostBound, exprCostBound]; omega
    · have hcc : (fsaeadPubCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [fsaeadPubCodec]; omega
      have hmax : max (fsaeadPubTargetIface ℓ Pt).uCost
          (1000000 + (fsaeadPubCodec ℓ Pt).codecCost) ≤ 1500000 := by
        dsimp [fsaeadPubTargetIface]; omega
      have := Nat.mul_le_mul_left qR hmax; have := fs_poly_le_ratchetFsAdapterBudget qR qep
      nlinarith
  · dsimp only [fsPubRedAtomic]
    refine (compilePureRed_size_le (fsaeadPubCodec ℓ Pt)
      (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl 250 (by omega)
      (pubOpMacro_size_le C ℓ encT) (fun s => nomatch s)
      (pubQueryMacro_size_le C ℓ encT)).trans ?_
    dsimp only [CostedReduction.size, pubRedProg, pubHandle, withPubE]
    unfold_vars; dsimp only [Comp.size, Expr.size, fsOps, reductionSizeBudget_eq]; omega
  · dsimp only [fsPubRedAtomic]
    refine (compilePureRed_totalQueries_le (fsaeadPubCodec ℓ Pt)
      (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl (fun _ => 1) (fun s => nomatch s)
      (fun _ => 1) (fun _ => 0) (fun s => nomatch s)
      (fun g => by cases g <;> simp [pubMacroBundle, Comp.queries]) qR).trans ?_
    simp [CostedReduction.totalQueries, pubRedProg, pubHandle, Comp.queries]

theorem fsPrgRedZeroAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) :
    GTwoStageBounded (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf qR j)
      Empty.elim (fun _ => 0) qR 0 (fsRatchetCostBudget qR qep) := by
  obtain ⟨h1, h2, h3⟩ := hybFinishC_bounds (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (I := PrgRedZeroIface' C ℓ encT) prgSC Empty.elim (CryptoGames.FSAEAD.Thm5.isLookaheadHop j)
  exact fsPrgRedAtomic_bounds_of_finish hℓ qR qep j hj _ h1 h2 h3

theorem fsMultiRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) (la : Bool) :
    GTwoStageBounded (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la)
      (fun _ => 1) (fun _ => 0) qR qR (fsRatchetCostBudget qR qep) := by
  obtain ⟨h1, h2, h3⟩ := hybFinishC_bounds (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (I := MultiRedIface' C ℓ encT) multiSC multiQC la
  exact fsMultiRedAtomic_bounds_of_finish hℓ qR qep la _ h1 h2 h3 rfl

theorem fsPrgRedAuthAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) :
    GTwoStageBounded (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR j)
      Empty.elim (fun _ => 0) qR 0 (fsRatchetCostBudget qR qep) := by
  obtain ⟨h1, h2, h3⟩ := hybFinishAuthC_bounds (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (I := PrgRedZeroIface' C ℓ encT) prgSC Empty.elim
  exact fsPrgRedAtomic_bounds_of_finish hℓ qR qep j hj _ h1 h2 h3

theorem fsMultiRedAuthAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) (la : Bool) :
    GTwoStageBounded (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la)
      (fun _ => 1) (fun _ => 0) qR qR (fsRatchetCostBudget qR qep) := by
  obtain ⟨h1, h2, h3⟩ := hybFinishAuthC_bounds (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (I := MultiRedIface' C ℓ encT) multiSC multiQC
  exact fsMultiRedAtomic_bounds_of_finish hℓ qR qep la _ h1 h2 h3 rfl

end AllProgBounds

end Computational.Proofs.ReductionDsl.FsAtomicBounds
