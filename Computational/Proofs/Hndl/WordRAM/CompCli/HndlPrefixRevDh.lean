/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhAnsBudget appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import InvN, InOK, Hmax appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, RAMPhaseMPrimWordsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import dhSecretsArmS, natSerSufS appear in public defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys -- proof-setup: allow-public-import PrefixKeyKiAndShortInv appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight appears in public static bounds
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public static bounds
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# Zero-Query Sum-Clamped `.revealDhSecrets` Word-RAM Handlers (`HndlPrefixRevDh`)

Builds standalone deterministic zero-query Word-RAM phase programs `revDhPreProg` (Stage 1) and
`revDhPostProg` (Stage 2) that read `(ikDhSks, spkSks, opkSks, ekSks)` from `PrefixExecSigmaTy`
in `regSt` without mutating persistent state, sum-clamping total scalar count to
`nDh := min (min b.q_on b.q_total) S.N_dh`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWordWindow
  ShortAnsAt evalRAMPhase packBits ramCanonQueriesWhere ramProgramBits ramRunPhase
  ramRunWithin supportAnsAt wordsFor)
open _root_.ReductionDsl (Env Expr Sig Ty atomicPureOps atomicSig bits dhSecretsT)
open _root_.SignalPqxdh (Bytes KeyIndResponse QueryBudget Setup)
open CryptoVerification.E2E (keyIndReductionBudget)
open CryptoVerification.E2E.RAM (BhG bhGame)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprLitW wideSum ramProgramBits_le_wide wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP compileExpr_genW
  smallP_append wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono natFieldBits_le_bits)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.Interface (Repr exprFitsW numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extW)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree isQuery noQ_of_block runIn_queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK Repr_valFitsW
  SerHaltPost blockSpec_choose finLoadCode finLoadCode_exec finLoadCode_safe loadCfg ramLoad_eq
  regLen regOut regSt regT regX stStoreCode stStoreCode_exec stStoreCode_safe writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramRunWithin_halt)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_mono Repr_transfer Repr_update
  SafeAll exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow execs_touchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileExpr_okOnT loopBase_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (finLoadCode_instrsTouchedBelow
  ramLoad_touched_lt stStoreCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (NatSerHaltPreS dhSecretsArmS
  dhSecretsArmS_t natSerSufS natSerSufS_length natSerSufS_touched qfree_natSerSufS
  serPreOffCode serPreOffCode_exec serPreOffCode_safe sp_dhSecretsArmS sp_natSerSufS)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (plainExt_loopBase
  plainGen_compileExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS NSerST mem_eq_writeWords_self
  noTblBitSlope noTblConst noTblLen noTblSer noTblSer_bits noTblSer_len noTblSer_time_le
  nsersPrefixed nsersPrefixed_t nwSerCodeS nwSer_serFSOK_of)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (encode_nat_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  ramMPrimCountAt ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.Code (loopC)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_wrConstSeq)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some ramRunWithin_runIn runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)

/-! ## §1. Sum-Clamped `.revealDhSecrets` Extraction Expression -/

section SumClampedExpr

variable (S : Setup) (ℓ : ℕ) (Pt : Type)

/-- Context `[PrefixExecSigmaTy S ℓ Pt, .unit]` for the standalone `.revealDhSecrets` handler. -/
abbrev RevDhCtx : List (Ty (atomicSig ℓ Pt)) := [PrefixExecSigmaTy S ℓ Pt, .unit]

/-- Extract `st : e2eKeyIndStateTy ℓ S` from `s0 : PrefixExecSigmaTy S ℓ Pt`. -/
@[expose] def revDhStE {Γ : List (Ty (atomicSig ℓ Pt))}
    (sE : Expr (atomicPureOps ℓ Pt) Γ (PrefixExecSigmaTy S ℓ Pt)) :
    Expr (atomicPureOps ℓ Pt) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.fst sE))))))

/-- Sum-clamped extraction of `(ikDhSks, spkSks, opkSks, ekSks)` from `PrefixExecSigmaTy S ℓ Pt`,
enforcing total length `≤ nDh` unconditionally via O(1) `Expr.take` (`exprExtra = 0`). -/
@[expose] def extractDhSecretsSumClampedE (nDh : ℕ) :
    Expr (atomicPureOps ℓ Pt) (RevDhCtx S ℓ Pt) (dhSecretsT (ℓ := ℓ) (Pt := Pt)) :=
  let st0 := revDhStE S ℓ Pt (.var .zero)
  let ikE := Expr.mapB (min nDh S.N_id) (.fst (.snd st0)) (.fst (.snd (.var .zero)))
  .letE ikE
    (let st1 := revDhStE S ℓ Pt (.var (.succ .zero))
     let rem1 := Expr.sub (.nat nDh) (.len (.var .zero))
     let spkRaw := Expr.mapB (min nDh S.N_spk_tot) (.fst (.snd (.snd st1)))
       (.fst (.snd (.var .zero)))
     .letE (.take rem1 spkRaw)
       (let st2 := revDhStE S ℓ Pt (.var (.succ (.succ .zero)))
        let rem2 := Expr.sub (.sub (.nat nDh) (.len (.var (.succ .zero)))) (.len (.var .zero))
        let opkRaw := Expr.mapB (min nDh S.N_opk_tot) (.fst (.snd (.snd (.snd st2))))
          (.fst (.snd (.var .zero)))
        .letE (.take rem2 opkRaw)
          (let st3 := revDhStE S ℓ Pt (.var (.succ (.succ (.succ .zero))))
           let rem3 := Expr.sub
             (.sub (.sub (.nat nDh) (.len (.var (.succ (.succ .zero)))))
               (.len (.var (.succ .zero))))
             (.len (.var .zero))
           let ekRaw := Expr.mapB (min nDh S.N_send_tot) (.fst (.snd (.snd (.snd (.snd st3)))))
             (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))))))
           .pair (.var (.succ (.succ .zero)))
             (.pair (.var (.succ .zero))
               (.pair (.var .zero) (.take rem3 ekRaw))))))

/-- Pure value returned by `extractDhSecretsSumClampedE S ℓ Pt nDh` on state `s`. -/
@[expose] def extractDhSecretsVal (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote :=
  (extractDhSecretsSumClampedE S ℓ Pt nDh).eval (.cons s (.cons () .nil))

/-- Corresponding `KeyIndResponse.dhSecretsResp` value for `extractDhSecretsVal`. -/
@[expose] def extractDhSecretsResp (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    KeyIndResponse :=
  let v := extractDhSecretsVal S ℓ Pt nDh s
  .dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2

theorem extractDhSecretsVal_eq (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    let st := s.1.2.2.2.2.2.1
    let l1 := (st.2.1.take (min nDh S.N_id)).map (fun e => e.2.1)
    let l2 := ((st.2.2.1.take (min nDh S.N_spk_tot)).map (fun e => e.2.1)).take (nDh - l1.length)
    let l3 := ((st.2.2.2.1.take (min nDh S.N_opk_tot)).map (fun e => e.2.1)).take
      (nDh - l1.length - l2.length)
    let l4 := ((st.2.2.2.2.1.take (min nDh S.N_send_tot)).map
      (fun e => e.2.2.2.2.2.2.2.2.2.1)).take (nDh - l1.length - l2.length - l3.length)
    extractDhSecretsVal S ℓ Pt nDh s = (l1, (l2, (l3, l4))) := rfl

/-- Unconditional sum bound: the 4 extracted lists ALWAYS have total length `≤ nDh`. -/
theorem extractDhSecretsVal_sum_le (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    let v := extractDhSecretsVal S ℓ Pt nDh s
    v.1.length + v.2.1.length + v.2.2.1.length + v.2.2.2.length ≤ nDh := by
  dsimp only; rw [extractDhSecretsVal_eq]; dsimp only
  simp only [List.length_take, List.length_map]
  omega

/-- Under `PrefixKeyKiAndShortInv`, every scalar in all 4 extracted lists has length `≤ 32` bytes. -/
theorem extractDhSecretsVal_short {nInst : ℕ} (nDh : ℕ)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} (hShort : PrefixKeyKiAndShortInv nInst s) :
    let v := extractDhSecretsVal S ℓ Pt nDh s
    (∀ x ∈ v.1, x.length ≤ 32) ∧ (∀ x ∈ v.2.1, x.length ≤ 32) ∧
    (∀ x ∈ v.2.2.1, x.length ≤ 32) ∧ (∀ x ∈ v.2.2.2, x.length ≤ 32) := by
  dsimp only; rw [extractDhSecretsVal_eq]; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (hShort.1.2.1 e (List.mem_of_mem_take he)).1
  · rintro _ hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
    exact hShort.1.2.2.1 e (List.mem_of_mem_take he)
  · rintro _ hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
    exact hShort.2.stOpk_sk e (List.mem_of_mem_take he)
  · rintro _ hx; obtain ⟨ie, hie, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
    exact (hShort.2.stSess_short ie (List.mem_of_mem_take hie)).2.2.2.1

/-- Lossless honest evaluation when the 4 state tables fit inside Setup capacities and sum `≤ nDh`. -/
theorem extractDhSecretsVal_honest_eq (nDh : ℕ) {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hId : s.1.2.2.2.2.2.1.2.1.length ≤ S.N_id)
    (hSpk : s.1.2.2.2.2.2.1.2.2.1.length ≤ S.N_spk_tot)
    (hOpk : s.1.2.2.2.2.2.1.2.2.2.1.length ≤ S.N_opk_tot)
    (hSend : s.1.2.2.2.2.2.1.2.2.2.2.1.length ≤ S.N_send_tot)
    (hSum : s.1.2.2.2.2.2.1.2.1.length + s.1.2.2.2.2.2.1.2.2.1.length +
      s.1.2.2.2.2.2.1.2.2.2.1.length + s.1.2.2.2.2.2.1.2.2.2.2.1.length ≤ nDh) :
    extractDhSecretsVal S ℓ Pt nDh s =
      (s.1.2.2.2.2.2.1.2.1.map (fun e => e.2.1),
       (s.1.2.2.2.2.2.1.2.2.1.map (fun e => e.2.1),
        (s.1.2.2.2.2.2.1.2.2.2.1.map (fun e => e.2.1),
         s.1.2.2.2.2.2.1.2.2.2.2.1.map (fun e => e.2.2.2.2.2.2.2.2.2.1)))) := by
  rw [extractDhSecretsVal_eq]
  have h1 : s.1.2.2.2.2.2.1.2.1.take (min nDh S.N_id) = s.1.2.2.2.2.2.1.2.1 :=
    List.take_of_length_le (by omega)
  have h2 : s.1.2.2.2.2.2.1.2.2.1.take (min nDh S.N_spk_tot) = s.1.2.2.2.2.2.1.2.2.1 :=
    List.take_of_length_le (by omega)
  have h3 : s.1.2.2.2.2.2.1.2.2.2.1.take (min nDh S.N_opk_tot) = s.1.2.2.2.2.2.1.2.2.2.1 :=
    List.take_of_length_le (by omega)
  have h4 : s.1.2.2.2.2.2.1.2.2.2.2.1.take (min nDh S.N_send_tot) = s.1.2.2.2.2.2.1.2.2.2.2.1 :=
    List.take_of_length_le (by omega)
  rw [h1, h2, h3, h4,
    List.take_of_length_le (by simp only [List.length_map]; omega),
    List.take_of_length_le (by simp only [List.length_map]; omega),
    List.take_of_length_le (by simp only [List.length_map]; omega)]

private theorem extractDhSecretsSumClampedE_exprOps (nDh : ℕ) :
    ExprOps (fun _ => False) (extractDhSecretsSumClampedE S ℓ Pt nDh) := by
  dsimp only [extractDhSecretsSumClampedE, revDhStE, ExprOps]
  repeat (first | exact trivial | constructor)

private theorem extractDhSecretsSumClampedE_exprExtra (nDh : ℕ) (ρ : Env (RevDhCtx S ℓ Pt)) :
    exprExtra (loopBase (atomicPureOps ℓ Pt)) (extractDhSecretsSumClampedE S ℓ Pt nDh) ρ = 0 := by
  dsimp only [extractDhSecretsSumClampedE, revDhStE, exprExtra]
  have hLoop0 : ∀ {α : Type} (K : ℕ) (xs : List α),
      Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs (fun _ => 0) = 0 := by
    intro α K xs
    dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
    generalize xs.take K = ys; induction ys with | nil => rfl | cons _ _ _ => simp
  simp only [hLoop0, Nat.add_zero]

private theorem extractDhSecretsSumClampedE_cost_le (nDh : ℕ) :
    (extractDhSecretsSumClampedE S ℓ Pt nDh).cost ≤ 28 * nDh + 200 := by
  have h1 := Nat.min_le_left nDh S.N_id
  have h2 := Nat.min_le_left nDh S.N_spk_tot
  have h3 := Nat.min_le_left nDh S.N_opk_tot
  have h4 := Nat.min_le_left nDh S.N_send_tot
  have hb : bits nDh ≤ nDh + 1 := by unfold bits; have := Nat.log_le_self 2 nDh; omega
  dsimp only [extractDhSecretsSumClampedE, revDhStE, Expr.cost]; omega

private theorem extractDhSecretsSumClampedE_exprFitsW [BitCodec Pt] (w nDh : ℕ)
    (hnDh : Fits w nDh) (ρ : Env (RevDhCtx S ℓ Pt)) :
    exprFitsW w (aEnc ℓ Pt) (extractDhSecretsSumClampedE S ℓ Pt nDh) ρ := by
  dsimp only [extractDhSecretsSumClampedE, revDhStE, exprFitsW]
  refine ⟨⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩,
    ⟨⟨⟨hnDh, trivial⟩, ⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩⟩,
    ⟨⟨⟨⟨hnDh, trivial⟩, trivial⟩, ⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩⟩,
    ⟨trivial, trivial, trivial, ⟨⟨⟨⟨hnDh, trivial⟩, trivial⟩, trivial⟩,
      ⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩⟩⟩⟩⟩⟩ <;> exact trivial

private theorem extractDhSecretsSumClampedE_len_req_litW (nDh : ℕ) :
    exprLen (loopBase (atomicPureOps ℓ Pt)) (extractDhSecretsSumClampedE S ℓ Pt nDh) ≤ 1200 ∧
    exprReq (loopBase (atomicPureOps ℓ Pt)) (extractDhSecretsSumClampedE S ℓ Pt nDh) ≤ 60 ∧
    exprLitW (extractDhSecretsSumClampedE S ℓ Pt nDh) ≤ 14 * bits nDh + 14 := by
  have hbm : ∀ a b : ℕ, bits (min a b) ≤ bits a := fun a b =>
    Nat.add_le_add_right (Nat.log_mono_right (Nat.min_le_left a b)) 1
  have h1 := hbm nDh S.N_id; have h2 := hbm nDh S.N_spk_tot
  have h3 := hbm nDh S.N_opk_tot; have h4 := hbm nDh S.N_send_tot
  dsimp only [extractDhSecretsSumClampedE, revDhStE, exprLen, exprReq, exprLitW, loopBase,
    Computational.Proofs.WordRAM.Compile.Templates.ListMap.mapBLen,
    Computational.Proofs.WordRAM.Compile.Templates.ListMap.mapBReq]
  refine ⟨by decide, by decide, by clear * - h1 h2 h3 h4; omega⟩

end SumClampedExpr

/-! ## §2. Wire Bit-Length Bounds & `revDhPreSer` / `revDhPostSer` -/

section SerBounds

private theorem encode_bytes_len_le (x : Bytes) (hx : x.length ≤ 32) :
    (BitCodec.encode x).length ≤ 289 := by
  have h : ∀ xs : List UInt8, (BitCodec.encode xs).length = 9 * xs.length + 1 := by
    intro xs; induction xs with
    | nil => rfl
    | cons b bs ih =>
        change (true :: BitCodec.encode b ++ BitCodec.encode bs).length = 9 * (bs.length + 1) + 1
        have hb : (BitCodec.encode b).length = 8 :=
          Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length b.toBitVec
        rw [List.length_append, List.length_cons, hb, ih]; omega
  rw [h x]; omega

private theorem encode_scalar_list_len_le (xs : List Bytes) (hxs : ∀ x ∈ xs, x.length ≤ 32) :
    (BitCodec.encode xs).length ≤ 290 * xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
      change (true :: BitCodec.encode x ++ BitCodec.encode tl).length ≤ 290 * (tl.length + 1) + 1
      have hx := encode_bytes_len_le x (hxs x (by simp))
      have htl := ih (fun y hy => hxs y (by simp [hy]))
      rw [List.length_append, List.length_cons]; omega

private theorem encode_nine_len_le : (BitCodec.encode (9 : ℕ)).length ≤ 10 := by
  rw [encode_nat_len]
  have := Computational.Proofs.WordRAM.Compile.DescBits.natToBits_length_le_bits 9
  have : bits 9 = 4 := by decide
  omega

/-- Exact bit-length upper bound for any `.dhSecretsResp` whose scalars all have length `≤ 32`. -/
theorem encode_dhSecretsResp_len_le (l1 l2 l3 l4 : List Bytes)
    (h1 : ∀ x ∈ l1, x.length ≤ 32) (h2 : ∀ x ∈ l2, x.length ≤ 32)
    (h3 : ∀ x ∈ l3, x.length ≤ 32) (h4 : ∀ x ∈ l4, x.length ≤ 32) :
    (BitCodec.encode (KeyIndResponse.dhSecretsResp l1 l2 l3 l4)).length ≤
      290 * (l1.length + l2.length + l3.length + l4.length) + 14 := by
  change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ _
  have h9 := encode_nine_len_le
  have hl1 := encode_scalar_list_len_le l1 h1; have hl2 := encode_scalar_list_len_le l2 h2
  have hl3 := encode_scalar_list_len_le l3 h3; have hl4 := encode_scalar_list_len_le l4 h4
  simp only [List.length_append]; omega

/-- Stage-2 serializer for `.revealDhSecrets` (`dhSecretsArmS w` at `π = []`). -/
@[expose] def revDhPostSer (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [] :=
  dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := [])

/-- Stage-1 serializer for `.revealDhSecrets` (`false :: revDhPostSer`, non-paused arm). -/
@[expose] def revDhPreSer (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [] :=
  nsersPrefixed regLen_ge13 [false] (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := []))

private theorem revDhPostSer_bits (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPostSer ℓ w Pt).bits v =
      BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  rcases v with ⟨l1, l2, l3, l4⟩
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed]
  rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
    ⟨trivial, trivial, trivial, trivial⟩ [] (l1, (l2, (l3, l4)))]
  change BitCodec.encode (9 : ℕ) ++
    (BitCodec.encode l1 ++ (BitCodec.encode l2 ++ (BitCodec.encode l3 ++ BitCodec.encode l4))) =
    BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4
  simp only [List.append_assoc]

private theorem revDhPreSer_bits (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPreSer ℓ w Pt).bits v =
      false :: BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  change [false] ++ (revDhPostSer ℓ w Pt).bits v = _
  rw [revDhPostSer_bits]; rfl

private theorem revDhPostSer_len_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (revDhPostSer ℓ w Pt).len ≤ 650 := by
  have h9 := encode_nine_len_le
  have hnt := noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ []
  have c0 : (navCode ([] : List Bool)).length = 1 := rfl
  have c1 : (navCode [false]).length ≤ 3 := navCode_length_le [false]
  have c2 : (navCode ([true] ++ [false])).length ≤ 5 := navCode_length_le [true, false]
  have c3 : (navCode ([true] ++ [true] ++ [false])).length ≤ 7 := navCode_length_le [true, true, false]
  have c4 : (navCode ([true] ++ [true] ++ [true])).length ≤ 7 := navCode_length_le [true, true, true]
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed]
  rw [hnt]; simp only [noTblLen, List.nil_append, c0]; omega

private theorem revDhPostSer_time_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPostSer ℓ w Pt).time v ≤
      50 * (BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2)).length + 350 := by
  rw [← revDhPostSer_bits ℓ w Pt v]
  have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ [] v
  have hsl : noTblBitSlope (dhSecretsT (ℓ := ℓ) (Pt := Pt)) = 50 := rfl
  have c1 : (navCode [false]).length ≤ 3 := navCode_length_le [false]
  have c2 : (navCode ([true] ++ [false])).length ≤ 5 := navCode_length_le [true, false]
  have c3 : (navCode ([true] ++ [true] ++ [false])).length ≤ 7 := navCode_length_le [true, true, false]
  have c4 : (navCode ([true] ++ [true] ++ [true])).length ≤ 7 := navCode_length_le [true, true, true]
  have hco : noTblConst (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [] ≤ 300 := by
    simp only [noTblConst, List.nil_append]; omega
  have he9 := encode_nine_len_le
  rw [hsl] at ha
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed] at ha ⊢
  simp only [List.length_append]; omega

private theorem revDhPreSer_time_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPreSer ℓ w Pt).time v ≤
      50 * (BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2)).length + 370 := by
  have h := revDhPostSer_time_le ℓ w Pt v
  dsimp only [revDhPreSer, nsersPrefixed]; dsimp only [revDhPostSer] at h
  simp only [List.length_singleton]; omega

private theorem bhGame_decR_dhSecretsResp (S : Setup) (ℓ : ℕ) (l1 l2 l3 l4 : List Bytes) :
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) :=
      KeyIndResponse.dhSecretsResp l1 l2 l3 l4
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets))
        (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
          (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp) = resp :=
  nativeWire_decodeOut_encode lawful_keyIndResponse _ (KeyIndResponse.dhSecretsResp l1 l2 l3 l4)

private theorem bhAnsBudget_dhSecretsResp_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (l1 l2 l3 l4 : List Bytes)
    (h1 : ∀ x ∈ l1, x.length ≤ 32) (h2 : ∀ x ∈ l2, x.length ≤ 32)
    (h3 : ∀ x ∈ l3, x.length ≤ 32) (h4 : ∀ x ∈ l4, x.length ≤ 32)
    (hSum : l1.length + l2.length + l3.length + l4.length ≤ min (min b.q_on b.q_total) S.N_dh) :
    (BitCodec.encode (KeyIndResponse.dhSecretsResp l1 l2 l3 l4)).length ≤
      hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) := by
  have hLen := encode_dhSecretsResp_len_le l1 l2 l3 l4 h1 h2 h3 h4
  have hBK : min (min b.q_on b.q_total) S.N_dh ≤
      min (min (keyIndReductionBudget S qStart b).q_on
               (keyIndReductionBudget S qStart b).q_total) S.N_dh := by
    dsimp only [keyIndReductionBudget]; omega
  dsimp only [hndlBhAnsBudget]; omega

end SerBounds

/-! ## §3. Standalone Phase Programs (`revDhPreProg`, `revDhPostProg`) & Static Bounds -/

section Programs

/-- Generic standalone zero-query phase program evaluating `extractDhSecretsSumClampedE`,
reloading `regSt := mem[regFp]`, and serializing via `S0`. -/
@[expose] def revDhPhaseProg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) []) :
    RAMProgram numRegs :=
  let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
  let body := compileExpr w (loopBase (atomicPureOps ℓ Pt))
    (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
  let oSuf := 6 + body.length
  let suf := [.load regSt regFp] ++ finLoadCode 2 ++ natSerSufS 0 S0 (oSuf + 4)
  pre ++ body ++ suf ++ [.halt regOut regLen]

/-- Stage-1 standalone `.revealDhSecrets` handler (`false :: encode dhSecretsResp`). -/
@[expose] def revDhPreProg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (FB nDh : ℕ) :
    RAMProgram numRegs :=
  revDhPhaseProg S ℓ w Pt FB nDh (revDhPreSer ℓ w Pt)

/-- Stage-2 standalone `.revealDhSecrets` handler (`encode dhSecretsResp`). -/
@[expose] def revDhPostProg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (FB nDh : ℕ) :
    RAMProgram numRegs :=
  revDhPhaseProg S ℓ w Pt FB nDh (revDhPostSer ℓ w Pt)

private theorem qfree_of_plainProg {r : ℕ} {p : RAMProgram r} (h : PlainProg p) : QFree p := by
  intro i hi
  have hp := List.all_eq_true.mp h i hi
  cases i <;> simp [isPlainInstr, isQuery] at hp ⊢

private theorem advQuerySites_zero_of_qfree {r : ℕ} {p : RAMProgram r} (hq : QFree p) :
    ∀ pc, (advQuerySitesAux pc p).length = 0 := by
  induction p with
  | nil => intro _; rfl
  | cons i rest ih =>
      intro pc
      have hi := hq i (by simp)
      cases i <;> simp only [isQuery, advQuerySitesAux] at hi ⊢ <;>
        first | contradiction | exact ih (fun j hj => hq j (by simp [hj])) (pc + 1)

private theorem advHaltSites_zero_of_plainProg {r : ℕ} {p : RAMProgram r} (hp : PlainProg p) :
    ∀ pc, (advHaltSitesAux pc p).length = 0 := by
  induction p with
  | nil => intro _; rfl
  | cons i rest ih =>
      intro pc
      have hi := List.all_eq_true.mp hp i (by simp)
      have hr : PlainProg rest := List.all_eq_true.mpr fun j hj => List.all_eq_true.mp hp j (by simp [hj])
      cases i <;> simp only [isPlainInstr, advHaltSitesAux] at hi ⊢ <;>
        first | contradiction | exact ih hr (pc + 1)

private theorem advHaltSites_append {r : ℕ} (p₁ p₂ : RAMProgram r) :
    ∀ pc, (advHaltSitesAux pc (p₁ ++ p₂)).length =
      (advHaltSitesAux pc p₁).length + (advHaltSitesAux (pc + p₁.length) p₂).length := by
  induction p₁ with
  | nil => intro pc; simp [advHaltSitesAux]
  | cons i rest ih =>
      intro pc
      have h := ih (pc + 1)
      rw [show pc + 1 + rest.length = pc + (i :: rest).length by simp; omega] at h
      cases i <;> (simp [advHaltSitesAux, h]; try omega)

private theorem plainProg_app {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) := by
  simp only [PlainProg, List.all_cons, Bool.and_eq_true]; exact ⟨hi, hp⟩

private theorem plainProg_iteC {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (iteC cnd o el th) :=
  plainProg_cons rfl (plainProg_app (hel _) (plainProg_cons rfl (hth _)))

private theorem plainProg_loopC {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {body : ℕ → List (RAMInstr numRegs)} (hb : ∀ o', PlainProg (body o')) :
    PlainProg (loopC cnd o body) :=
  plainProg_cons rfl (plainProg_app (hb _) rfl)

private theorem plainProg_wrConstSeq (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b _ ih => cases b <;> exact plainProg_app rfl (ih _)

private theorem plainProg_navCode : ∀ π : List Bool, PlainProg (navCode π)
  | [] => rfl
  | false :: tl | true :: tl => plainProg_app rfl (plainProg_navCode tl)

private theorem plainProg_noTblSer {S₀ : Sig} [ReductionDsl.SigCodec S₀] {w : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (ht : t.NoTbl) (π : List Bool) (o : ℕ),
      PlainProg ((noTblSer (w := w) h13 t ht π).code o)
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons rfl rfl)
  | .unit, _, _, _ => rfl
  | .opt t, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_noTblSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o =>
      plainProg_app (plainProg_noTblSer h13 t ht.1 (π ++ [false]) o)
        (plainProg_noTblSer h13 u ht.2 (π ++ [true]) _)
  | .sum t u, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_noTblSer h13 u ht.2 (π ++ [true]) _))
        (fun _ => plainProg_app rfl (plainProg_noTblSer h13 t ht.1 (π ++ [true]) _))))
  | .list t, ht, π, _ =>
      plainProg_app (plainProg_navCode π)
        (plainProg_app rfl (plainProg_app
          (plainProg_loopC fun _ => plainProg_app rfl (plainProg_app rfl
            (plainProg_app (plainProg_noTblSer h13 t ht [] _) rfl)))
          (plainProg_app rfl rfl)))
  | .tbl _, ht, _, _ => ht.elim

private theorem revDhPostSer_plain (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (o : ℕ) :
    PlainProg ((revDhPostSer ℓ w Pt).code o) :=
  plainProg_app (plainProg_wrConstSeq regLen _ o)
    (plainProg_noTblSer regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
      ⟨trivial, trivial, trivial, trivial⟩ [] _)

private theorem revDhPreSer_plain (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (o : ℕ) :
    PlainProg ((revDhPreSer ℓ w Pt).code o) :=
  plainProg_app (plainProg_wrConstSeq regLen [false] o) (revDhPostSer_plain ℓ w Pt _)

private theorem plainProg_revDhPhase_body {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (FB nDh : ℕ) (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0 : ∀ o, PlainProg (S0.code o)) :
    let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
    let body := compileExpr w (loopBase (atomicPureOps ℓ Pt))
      (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
    let oSuf := 6 + body.length
    let suf := [.load regSt regFp] ++ finLoadCode 2 ++ natSerSufS 0 S0 (oSuf + 4)
    PlainProg (pre ++ body ++ suf) := by
  intro pre body oSuf suf
  have hBody : PlainProg body :=
    plainGen_compileExpr w (loopBase (atomicPureOps ℓ Pt)) (plainExt_loopBase _)
      (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
  have hNatSuf : PlainProg (natSerSufS 0 S0 (oSuf + 4)) := by
    unfold natSerSufS serPreOffCode nwSerCodeS
    exact plainProg_app rfl (plainProg_app rfl (plainProg_app (hS0 _) rfl))
  exact plainProg_app (plainProg_app (show PlainProg pre from rfl) hBody)
    (plainProg_app (show PlainProg ([.load regSt regFp] ++ finLoadCode 2) from rfl) hNatSuf)

private theorem bits_le_194 {x : ℕ} (hx : x < 2 ^ 193) : bits x ≤ 194 := by
  unfold bits
  by_cases h0 : x = 0
  · subst h0; decide
  · have := Nat.log_lt_of_lt_pow h0 hx; omega

private theorem revDhPhaseProg_static_gen (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (hw : w ≤ 192) (hFB : FB < 2 ^ 193) (hnDh : nDh < 2 ^ 193)
    (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0_len : S0.len ≤ 665) (hS0_plain : ∀ o, PlainProg (S0.code o))
    (hS0_sp : ∀ o, o + S0.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (S0.code o)) :
    let p := revDhPhaseProg S ℓ w Pt FB nDh S0
    p.length ≤ 2000 ∧ QFree p ∧ (advQuerySitesAux 0 p).length = 0 ∧
    (advHaltSitesAux 0 p).length = 1 ∧ ramProgramBits p ≤ 1300000 ∧
    relocPhaseBitsTight p ≤ 2300000 := by
  intro p
  let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
  let body := compileExpr w (loopBase (atomicPureOps ℓ Pt))
    (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
  let oSuf := 6 + body.length
  let suf := [.load regSt regFp] ++ finLoadCode 2 ++ natSerSufS 0 S0 (oSuf + 4)
  have hp_eq : p = (pre ++ body ++ suf) ++ [.halt regOut regLen] := rfl
  obtain ⟨hBLen_le, hBReq_le, hBLitW_le⟩ := extractDhSecretsSumClampedE_len_req_litW S ℓ Pt nDh
  have hBodyW := (compileExpr_genW (N := 2 ^ 20) (w := w) (loopBase (atomicPureOps ℓ Pt))
    (by decide) (by omega) (loopBase_extW (atomicPureOps ℓ Pt) (by decide))
    (extractDhSecretsSumClampedE S ℓ Pt nDh)) [0, 1] 2 6 (by simp) (by omega) (by omega)
  have hBodyLen : body.length = exprLen (loopBase (atomicPureOps ℓ Pt))
      (extractDhSecretsSumClampedE S ℓ Pt nDh) := hBodyW.1
  have hSufL : suf.length = 4 + (13 + S0.len) := by
    dsimp only [suf]; rw [List.length_append, natSerSufS_length]; rfl
  have hLen : p.length ≤ 2000 := by
    rw [hp_eq]; simp only [List.length_append, List.length_singleton, hBodyLen, hSufL]
    have : pre.length = 6 := rfl; omega
  have hPlain := plainProg_revDhPhase_body (S := S) FB nDh S0 hS0_plain
  have hQF : QFree p := fun i hi => by
    rw [hp_eq] at hi
    rcases List.mem_append.mp hi with h1 | h2
    · exact qfree_of_plainProg hPlain i h1
    · simp at h2; subst h2; rfl
  have hQS : (advQuerySitesAux 0 p).length = 0 := advQuerySites_zero_of_qfree hQF 0
  have hHS : (advHaltSitesAux 0 p).length = 1 := by
    rw [hp_eq, advHaltSites_append, advHaltSites_zero_of_plainProg hPlain 0]; rfl
  have hBits : ramProgramBits p ≤ 1300000 := by
    have hPreWS : wideSum (2 ^ 20) pre ≤ 2 * bits FB + 2 := by
      have hnb := natFieldBits_le_bits FB
      have hTail : wideSum (2 ^ 20)
          ([.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX] :
            RAMProgram numRegs) = 0 := by decide
      have hPre1 : wideSum (2 ^ 20) [.const regX 0] = 0 := by decide
      have hPre2 : wideSum (2 ^ 20) (stStoreCode FB) =
          if max 1 FB ≤ 2 ^ 20 then 0 else _root_.MainSecurity.natFieldBits (max 1 FB) := by
        change wideSum (2 ^ 20) ([.const regFp FB] ++
          [.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX]) = _
        rw [wideSum_append, hTail, Nat.add_zero]; rfl
      dsimp only [pre]
      rw [wideSum_append, hPre1, hPre2, Nat.zero_add]
      split_ifs <;> [omega; (rw [show max 1 FB = FB by omega]; exact hnb)]
    have hFB_bits := bits_le_194 hFB; have hnDh_bits := bits_le_194 hnDh
    have hSufSP : SmallP (2 ^ 20) suf := by
      dsimp only [suf]; rw [smallP_append]
      exact ⟨by dsimp [finLoadCode]; simp [SmallP, SmallF],
        sp_natSerSufS 0 S0 (oSuf + 4) (by decide) (by omega)
          (by decide) (hS0_sp (oSuf + 4 + 8) (by dsimp [oSuf]; rw [hBodyLen]; omega))⟩
    have hWS_tot : wideSum (2 ^ 20) p ≤ 3200 := by
      rw [hp_eq]
      simp only [wideSum_append, wideSum_of_smallP (by decide : 15 ≤ 2 ^ 20) hSufSP,
        wideSum_of_smallP (by decide : 15 ≤ 2 ^ 20) (by simp [SmallP, SmallF] : SmallP (2 ^ 20) [.halt regOut regLen])]
      have hBW : wideSum (2 ^ 20) body ≤ exprLitW (extractDhSecretsSumClampedE S ℓ Pt nDh) := hBodyW.2
      clear * - hPreWS hFB_bits hnDh_bits hBLitW_le hBW; omega
    have hRP := ramProgramBits_le_wide (2 ^ 20) p
    have hBitsM : bits (p.length + numRegs + 2 ^ 20) ≤ 21 :=
      (bits_mono (by have : numRegs = 16 := rfl; omega : p.length + numRegs + 2 ^ 20 ≤ 2 ^ 21 - 1)).trans (by decide)
    have hMul := Nat.mul_le_mul (Nat.mul_le_mul_left 28 (by clear * - hLen; omega : p.length + 2 ≤ 2002)) hBitsM
    clear * - hRP hMul hWS_tot; omega
  refine ⟨hLen, hQF, hQS, hHS, hBits, ?_⟩
  unfold relocPhaseBitsTight; rw [hQS, hHS]; clear * - hLen hBits; omega

theorem revDhPostProg_static (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (hw : w ≤ 192) (hFB : FB < 2 ^ 193) (hnDh : nDh < 2 ^ 193) :
    let p := revDhPostProg S ℓ w Pt FB nDh
    p.length ≤ 2000 ∧ QFree p ∧ (advQuerySitesAux 0 p).length = 0 ∧
    (advHaltSitesAux 0 p).length = 1 ∧ ramProgramBits p ≤ 1300000 ∧
    relocPhaseBitsTight p ≤ 2300000 :=
  revDhPhaseProg_static_gen S ℓ w Pt FB nDh hw hFB hnDh (revDhPostSer ℓ w Pt)
    ((revDhPostSer_len_le ℓ w Pt).trans (by decide)) (revDhPostSer_plain ℓ w Pt)
    (fun o ho => sp_dhSecretsArmS (by decide) o ho)

theorem revDhPreProg_static (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (hw : w ≤ 192) (hFB : FB < 2 ^ 193) (hnDh : nDh < 2 ^ 193) :
    let p := revDhPreProg S ℓ w Pt FB nDh
    p.length ≤ 2000 ∧ QFree p ∧ (advQuerySitesAux 0 p).length = 0 ∧
    (advHaltSitesAux 0 p).length = 1 ∧ ramProgramBits p ≤ 1300000 ∧
    relocPhaseBitsTight p ≤ 2300000 :=
  revDhPhaseProg_static_gen S ℓ w Pt FB nDh hw hFB hnDh (revDhPreSer ℓ w Pt)
    (by have h := revDhPostSer_len_le ℓ w Pt; dsimp only [revDhPreSer, nsersPrefixed]; dsimp only [revDhPostSer] at h; simp; omega)
    (revDhPreSer_plain ℓ w Pt)
    (fun o ho => by
      dsimp only [revDhPreSer, nsersPrefixed] at ho ⊢; rw [smallP_append]
      exact ⟨sp_wrConstSeq regLen [false] o (by omega), sp_dhSecretsArmS (by decide) _ (by omega)⟩)

end Programs

/-! ## §4. Unified Deterministic Zero-Query Execution Specs -/

section Execution

private theorem qfree_no_query {r : ℕ} {p : RAMProgram r} (hqf : QFree p) {pc : ℕ}
    {ptr len out outLen : Fin r} (h : p[pc]? = some (.query ptr len out outLen)) : False := by
  have := hqf _ (List.mem_of_getElem? h); simp [isQuery] at this

private theorem qfree_phase_zero {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (qBufOK : ℕ → List Bool → Prop) (hqf : QFree p) :
    ∀ fuel c,
      ramMPrimCountAt spec w p T ansW fuel 0 c ∧
      ramMPrimWordsAt spec w p T ansW fuel 0 c ∧
      ramCanonQueriesWhere spec w qBufOK p T ansW fuel c
  | 0, _ => ⟨trivial, trivial, trivial⟩
  | fuel + 1, c => by
      have hStep : ∀ st : _root_.MainSecurity.RAMStep r, match st with
          | .fault | .halt _ _ => True
          | .next c' =>
              ramMPrimCountAt spec w p T ansW fuel 0 c' ∧
              ramMPrimWordsAt spec w p T ansW fuel 0 c' ∧
              ramCanonQueriesWhere spec w qBufOK p T ansW fuel c' := fun st => by
        cases st with | fault | halt _ _ => trivial | next c' => exact qfree_phase_zero spec qBufOK hqf fuel c'
      have hpcCase : ∀ {P : Prop} {Q : Fin r → Fin r → Fin r → Fin r → Prop},
          P → match p[c.pc]? with | some (.query a b d e) => Q a b d e | _ => P := fun hP => by
        cases h : p[c.pc]? with
        | none => exact hP
        | some ins => cases ins with | query _ _ _ _ => exact (qfree_no_query hqf h).elim | _ => exact hP
      refine ⟨fun st _ => ?_, fun st _ => ?_, ⟨hpcCase trivial, fun st _ => ?_⟩⟩
      · cases st with | fault | halt _ _ => trivial | next c' => exact hpcCase (hStep (.next c')).1
      · cases st with | fault | halt _ _ => trivial | next c' => exact hpcCase (hStep (.next c')).2.1
      · cases st with | fault | halt _ _ => trivial | next c' => exact (hStep (.next c')).2.2

private theorem natSerHaltS_spec_regOut_loc {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 3 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPreS w enc extra HB Hm tS St v c →
          SerHaltPost w hw' Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) tSH'
        (fun c => pure (some (gH c))) := by
  have hserB : BlockAt p (o + 3) (nwSerCodeS S0 regX (o + 3)) := blockAt_cons_right hblk (by simp)
  let OutS : ℕ → List ℕ → St.denote → Prop := fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (3 + (5 + S0.len + 5))
        (fun c => ∃ hpv : ℕ × { v : St.denote // Pser v },
          c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c)
        (fun c c' => ∀ hpv : ℕ × { v : St.denote // Pser v },
          (c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c) →
          SerHaltPost w tS Out hpv.2.1 c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) (3 + tS)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := ℕ × { v : St.denote // Pser v }) (fun ⟨hp0, ⟨v, hvP⟩⟩ => ?_)
    have htv := htS v hvP
    obtain ⟨gS, hS⟩ := nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB (hp0 + extra) regX
      (Keep := SerKeepN regLen) (tS := fun u => 5 + S0.time u + 5) (Out := OutS)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    let preC := serPreOffCode (extra + stk)
    have h1' : BlockSpec (spec := spec) w M p o 3
        (fun c => c.data.regs regHp = hp0 ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => c' = execs preC c) 3 (fun c => pure (some (execs preC c))) :=
      block_mono (straight_spec (spec := spec) w M p preC o hblk.left)
        (fun c _ ⟨_, _, _, _, hF⟩ => serPreOffCode_safe w (extra + stk) c (fits_mono hF (by omega)) (fits_mono hF (by omega)))
        (fun _ _ _ _ _ h => h) le_rfl
    have h12 := det_seq h1' (block_mono (t' := tS) hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by dsimp only; omega)) (by
      rintro c - ⟨hhp0, hr, -, hH, hF⟩ - -
      obtain ⟨-, e2, -, -, -, e6, e7⟩ := serPreOffCode_exec (extra + stk) c
      exact ⟨by rw [e6, e7, ← hhp0]; exact hr, by rw [e2, hhp0]; omega, by dsimp only; rw [e2]; exact fits_mono hF (by omega)⟩)
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨hhp0, -, -, hH, hF⟩ - ⟨-, -, ws, ⟨rfl, hlenR⟩, hwsL, hW1, hBelow, -, hHp, -, hKeep⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreOffCode_exec (extra + stk) c
    dsimp only at hwsL
    have hFp := hKeep regFp ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hOutR := hKeep regOut ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hSt := hKeep regSt ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hwf := (packBits_length hw (S0.bits v)).symm
    have hwf_le := wordsFor_le_self w (S0.bits v).length
    have hbt_le := S0.bits_le_time v
    refine ⟨⟨?_, by rw [hOutR, e1, hlenR, hwf]; exact fits_mono hF (by omega),
      by rw [hHp, e3], by rw [hFp, e4], by rw [hSt, e5],
      fun a ha => by rw [hBelow a (by rw [e2]; omega), e7], by rw [hlenR, hwf]; omega⟩, by rw [hOutR, e1, hlenR]; omega⟩
    simp only [haltOut]; rw [hlenR, hOutR, e1, ← e2, mem_eq_writeWords_self hW1, unpackWords_writeWords_packBits hw]
    exact hOut v hvP
  refine ⟨3 + tS, tS, g, by omega, ?_⟩
  rw [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun c _ ⟨v, hvP, hSH⟩ => ⟨(c.data.regs regHp, ⟨v, hvP⟩), rfl, hSH⟩)
    (fun c _ _ _ _ hp v hvP hSH => hp (c.data.regs regHp, ⟨v, hvP⟩) ⟨rfl, hSH⟩) le_rfl

private theorem ramRunWithin_of_det_runIn {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {a b lim fuel tRem : ℕ} {c c' cEnd : RAMCfg r} {out : List Bool}
    (hlim : lim ≤ fuel) (hRun : runIn (spec := spec) w RAMMacros.none p a b lim c = pure (some c'))
    (hCont : ∀ F', tRem ≤ F' →
      ramRunWithin (spec := spec) w RAMMacros.none p fuel F' c' = pure (some (out, cEnd))) :
    ∀ F, (lim - c.time) + tRem ≤ F →
      ramRunWithin (spec := spec) w RAMMacros.none p fuel F c = pure (some (out, cEnd)) := by
  intro F hF
  have h := ramRunWithin_runIn (spec := spec) w RAMMacros.none p a b lim fuel tRem hlim id
    (fun _ => pure (some (out, cEnd))) c F hF (by rw [hRun]; simp)
    (fun c'' hc'' F' hF' => by
      rw [hRun] at hc''; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc''
      subst hc''; simpa using hCont F' hF')
  rw [hRun, obind_pure_some] at h; simpa using h

/-- Deterministic single-path execution of `revDhPhaseProg`: evaluates `pre ++ body ++ suf ++ halt`
in `≤ fuel` steps, producing `cEnd` with exact output `S0.bits v`, `InvN k`, and `touched < S_R`. -/
private theorem revDhPhaseProg_eval {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (FB HB Δ Q S_R nDh tS fuel : ℕ)
    (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0_t : NSerST S0)
    {k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {bs : List Bool}
    (hk : k < Q)
    (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hMem : ∀ a ∈ snap.touched, a < S_R) (hIn : InOK w HB bs) (hLay : LayoutOK FB HB 2 60)
    (hFitsSR : Fits w S_R) (hnDhFit : Fits w nDh)
    (hBodyDelta : 35 * (28 * nDh + 200) ≤ Δ) (hHmaxSR : Hmax HB Δ Q + tS ≤ S_R)
    (htS_le : 3 + (5 + S0.time (extractDhSecretsVal S ℓ Pt nDh s) + 5) ≤ tS)
    (hFuel : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * tS) + 1 ≤ fuel) :
    let p := revDhPhaseProg S ℓ w Pt FB nDh S0
    let out := S0.bits (extractDhSecretsVal S ℓ Pt nDh s)
    ∃ cEnd : RAMCfg numRegs,
      ramRunPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (some (out, cEnd)) ∧
      cEnd.time ≤ fuel ∧ cEnd.queries = 0 ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k ⟨cEnd.data, cEnd.touched⟩ s ∧
      ∀ a ∈ cEnd.touched, a < S_R := by
  intro p out
  have hw0 : 0 < w := by have := hWin.1; omega
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let e_dh := extractDhSecretsSumClampedE S ℓ Pt nDh
  let E := loopBase (atomicPureOps ℓ Pt)
  let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
  let body := compileExpr w E e_dh [0, 1] 2 6
  let oSuf := 6 + body.length
  let loadStFin : RAMProgram numRegs := [.load regSt regFp] ++ finLoadCode 2
  let suf := loadStFin ++ natSerSufS 0 S0 (oSuf + 4)
  let ρ : Env (RevDhCtx S ℓ Pt) := .cons s (.cons () .nil)
  let v_dh := extractDhSecretsVal S ℓ Pt nDh s
  have hp_eq : p = pre ++ body ++ suf ++ [.halt regOut regLen] := rfl
  have hPreLen : pre.length = 6 := rfl
  have hLoadStLen : loadStFin.length = 4 := rfl
  have hSufLen : suf.length = 4 + (13 + S0.len) := by
    dsimp only [suf]; rw [List.length_append, hLoadStLen, natSerSufS_length]
  -- BlockAt witnesses
  have hBlk0 : BlockAt (pre ++ body ++ suf ++ [.halt regOut regLen]) 0 (pre ++ body ++ suf) := BlockAt.left (blockAt_whole _)
  have hBlk1 := BlockAt.left hBlk0
  have hBlkPre : BlockAt p 0 pre := BlockAt.left hBlk1
  have hBlkBody : BlockAt p 6 body := by rw [hp_eq]; simpa only [Nat.zero_add, hPreLen] using BlockAt.right hBlk1
  have hBlkSuf : BlockAt p oSuf suf := by rw [hp_eq]; simpa only [Nat.zero_add, List.length_append, hPreLen] using BlockAt.right hBlk0
  have hBlkLoadSt : BlockAt p oSuf loadStFin := BlockAt.left hBlkSuf
  have hBlkSer : BlockAt p (oSuf + 4) (natSerSufS 0 S0 (oSuf + 4)) := by simpa only [hLoadStLen] using BlockAt.right hBlkSuf
  have hHaltAt : p[oSuf + suf.length]? = some (.halt regOut regLen) := by
    rw [hp_eq, List.getElem?_append_right (by rw [List.length_append, List.length_append, hPreLen])]
    rw [show (pre ++ body ++ suf).length = oSuf + suf.length by rw [List.length_append, List.length_append, hPreLen], Nat.sub_self]; rfl
  -- Geometry & ramLoad
  have hHBSR : HB ≤ S_R := by unfold Hmax at hHmaxSR; omega
  have hHB_fit : Fits w HB := fits_mono hFitsSR hHBSR
  have hFB1_fit : Fits w (FB + 1) := fits_mono hHB_fit (by have := hLay.2.2; omega)
  have hFB2_fit : Fits w (FB + 2) := fits_mono hHB_fit (by have := hLay.2.2; omega)
  have hLoad := ramLoad_eq w HB snap bs hIn hHB_fit
  let c0 := loadCfg w snap bs
  have hc0_tch : ∀ a ∈ c0.touched, a < S_R := ramLoad_touched_lt hLoad hMem (le_trans hIn.2 hHBSR)
  have hHp_lo : HB ≤ c0.data.regs regHp := hInv.1
  have hHp_next : c0.data.regs regHp + Δ ≤ HB + (Q - k + 1) * Δ := by
    have hHi := hInv.2.1
    calc c0.data.regs regHp + Δ ≤ HB + (Q - (k + 1) + 1) * Δ + Δ := Nat.add_le_add_right hHi Δ
      _ = HB + (Q - k + 1) * Δ := by rw [Nat.add_assoc, ← Nat.succ_mul]; exact congrArg (HB + · * Δ) (by omega)
  have hHp_hmax : HB + (Q - k + 1) * Δ ≤ Hmax HB Δ Q := Nat.add_le_add_left (Nat.mul_le_mul_right Δ (by omega)) HB
  -- 1. Prefix `[0, 6)`
  have hPreSafe : SafeAll w pre c0 := ⟨fits_mono hFitsSR (Nat.zero_le _), stStoreCode_safe w FB _ hFB1_fit⟩
  have hPreSpec := straight_spec (spec := spec) w RAMMacros.none p pre 0 hBlkPre
  let c1 := execs pre c0
  have hPreRun : runIn (spec := spec) w RAMMacros.none p 0 6 (c0.time + 6) c0 = pure (some c1) := by
    simpa only [hPreLen, Nat.zero_add, c1] using hPreSpec.run c0 ⟨rfl, hPreSafe⟩ (c0.time + 6) le_rfl
  have hc1_post := hPreSpec.post c0 ⟨rfl, hPreSafe⟩ c1 (by simp [c1])
  have hc1_pc : c1.pc = 6 := by simpa only [hPreLen, Nat.zero_add] using hc1_post.1.1
  have hc1_time : c1.time ≤ 6 := hc1_post.2
  have hc1_exec : c1.data.regs regFp = FB ∧ c1.data.regs regHp = c0.data.regs regHp ∧
      c1.data.regs regSt = c0.data.regs regSt ∧
      c1.data.mem = Function.update (Function.update c0.data.mem FB (c0.data.regs regSt)) (FB + 1) 0 := by
    have hs := stStoreCode_exec FB (exec (.const regX 0) c0)
    simp only [c1, pre, List.singleton_append, execs, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    simp [exec, MainSecurity.RAMData.set, Function.update, regX, regHp, regSt]
  have hc1_tch : ∀ a ∈ c1.touched, a < S_R :=
    ((TouchedBelow.of_eq rfl).trans
      (execs_touchedBelow (stStoreCode_instrsTouchedBelow FB S_R _ (by have := hLay.2.2; omega)))).mem_lt hc0_tch
  have hRepr_c0 := Repr_transfer w (aEnc ℓ Pt) (fun a ha _ => writeWords_input_ge snap.data.mem bs w a (le_trans hIn.2 ha)) le_rfl _ s _ hInv.2.2
  have hRepr_c1 : Repr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (PrefixExecSigmaTy S ℓ Pt) s (c1.data.regs regSt) := by
    rw [hc1_exec.2.1, hc1_exec.2.2.1, hc1_exec.2.2.2]
    exact Repr_update w (aEnc ℓ Pt) (Or.inl (by have := hLay.2.2; omega)) _ _ _
      (Repr_update w (aEnc ℓ Pt) (Or.inl (by have := hLay.2.2; omega)) _ _ _ hRepr_c0)
  -- 2. Body `[6, oSuf)`
  obtain ⟨hBLen_gen, timeE, htimeE_le, hExprOKT_fn⟩ := compileExpr_okOnT (w := w) (B := 35)
    (M := RAMMacros.none) (enc := @sEnc (atomicSig ℓ Pt) _) E (loopBase_extOKOnT (by decide))
    (by decide) hw35 e_dh (extractDhSecretsSumClampedE_exprOps S ℓ Pt nDh)
  have hExprOKT := hExprOKT_fn p [0, 1] 2 60 6 (extractDhSecretsSumClampedE_len_req_litW S ℓ Pt nDh).2.1 hBlkBody
  rw [sEnc_eq_aEnc ℓ Pt] at hExprOKT
  have hTimeE_bound : timeE ρ ≤ 35 * (28 * nDh + 200) := by
    have h1 := htimeE_le ρ; have h2 := extractDhSecretsSumClampedE_exprExtra S ℓ Pt nDh ρ
    have h3 := extractDhSecretsSumClampedE_cost_le S ℓ Pt nDh; dsimp only [E, e_dh] at h1; omega
  obtain ⟨gE, hBodySpec⟩ := hExprOKT.1 ρ HB (spec := spec)
  have hBodyPre1 : FramePre w (aEnc ℓ Pt) ρ [0, 1] HB 2 60 (timeE ρ) c1 ∧ exprFitsW w (aEnc ℓ Pt) e_dh ρ :=
    ⟨⟨⟨by rw [hc1_exec.1, Nat.add_zero, hc1_exec.2.2.2, Function.update_of_ne (by omega),
            Function.update_self, ← hc1_exec.2.2.1]; exact hRepr_c1,
        by rw [hc1_exec.1, hc1_exec.2.2.2, Function.update_self]; rfl, trivial⟩,
      fun i hi => by simp at hi; omega, hLay.2.1, hc1_exec.1 ▸ hLay.2.2, hc1_exec.2.1 ▸ hHp_lo,
      hc1_exec.2.1 ▸ fits_mono hFitsSR (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ s _ hRepr_c1, trivial, trivial⟩⟩,
     extractDhSecretsSumClampedE_exprFitsW S ℓ Pt w nDh hnDhFit ρ⟩
  let c2 := gE c1; have hBLenEq : exprLen E e_dh = body.length := (hBLen_gen [0, 1] 2 6).symm
  have hBodyRun : runIn (spec := spec) w RAMMacros.none p 6 oSuf (c1.time + timeE ρ) c1 = pure (some c2) := by
    simpa only [oSuf, hBLenEq, c2] using hBodySpec.run c1 ⟨hc1_pc, hBodyPre1⟩ (c1.time + timeE ρ) le_rfl
  have hc2_full := hBodySpec.post c1 ⟨hc1_pc, hBodyPre1⟩ c2 (by simp [c2])
  have hc2_pc : c2.pc = oSuf := by simpa only [oSuf, hBLenEq] using hc2_full.1.1
  have hc2_time : c2.time ≤ c1.time + timeE ρ := hc2_full.2
  have hc2_q : c2.queries = 0 := hc2_full.1.2.2.1
  have hc2_disc := hc2_full.1.2.2.2
  have hc2_tch : ∀ a ∈ c2.touched, a < S_R :=
    ((hExprOKT.2 ρ HB (spec := spec) (c1.time + timeE ρ) c1 c2 ⟨hc1_pc, hBodyPre1⟩
      (by rw [show 6 + exprLen E e_dh = oSuf by omega, hBodyRun]; simp)).mono
      (by dsimp only; rw [hc1_exec.2.1]; omega)).mem_lt hc1_tch
  have hc2_memFB : c2.data.mem FB = c0.data.regs regSt := by
    rw [hc2_disc.2.2.2.2 FB (by rw [hc1_exec.2.1]; have := hLay.2.2; omega) (Or.inl (by rw [hc1_exec.1]; omega)),
      hc1_exec.2.2.2, Function.update_of_ne (by omega), Function.update_self]
  have hc2_memBelow : ∀ a, HB ≤ a → a < c0.data.regs regHp → c2.data.mem a = c0.data.mem a := fun a ha1 ha2 => by
    rw [hc2_disc.2.2.2.2 a (hc1_exec.2.1 ▸ ha2) (Or.inr (by rw [hc1_exec.1]; have := hLay.2.2; omega)),
      hc1_exec.2.2.2, Function.update_of_ne (by have := hLay.2.2; omega), Function.update_of_ne (by have := hLay.2.2; omega)]
  -- 3. `[.load regSt regFp] ++ finLoadCode 2` `[oSuf, oSuf + 4)`
  let c2a := exec (.load regSt regFp) c2
  have hc2a_fp : c2a.data.regs regFp = FB := by simp [c2a, exec, MainSecurity.RAMData.set, Function.update_of_ne (by decide : regFp ≠ regSt), hc2_disc.1, hc1_exec.1]
  have hc2a_st : c2a.data.regs regSt = c0.data.regs regSt := by simp [c2a, exec, MainSecurity.RAMData.set, Function.update_self, hc2_disc.1, hc1_exec.1, hc2_memFB]
  have hc2a_hp : c2a.data.regs regHp = c2.data.regs regHp := by simp [c2a, exec, MainSecurity.RAMData.set, Function.update_of_ne (by decide : regHp ≠ regSt)]
  have hLoadStSafe : SafeAll w loadStFin c2 := ⟨trivial, finLoadCode_safe w 2 c2a (fits_mono hHB_fit (by have := hLay.2.2; omega)) (hc2a_fp ▸ hFB2_fit)⟩
  have hLoadStSpec := straight_spec (spec := spec) w RAMMacros.none p loadStFin oSuf hBlkLoadSt
  let c3 := execs loadStFin c2
  have hLoadStRun : runIn (spec := spec) w RAMMacros.none p oSuf (oSuf + 4) (c2.time + 4) c2 = pure (some c3) := by
    simpa only [hLoadStLen, c3] using hLoadStSpec.run c2 ⟨hc2_pc, hLoadStSafe⟩ (c2.time + 4) le_rfl
  have hc3_post := hLoadStSpec.post c2 ⟨hc2_pc, hLoadStSafe⟩ c3 (by simp [c3])
  have hc3_pc : c3.pc = oSuf + 4 := by simpa only [hLoadStLen] using hc3_post.1.1
  have hc3_time : c3.time ≤ c2.time + 4 := hc3_post.2
  have hc3_exec := finLoadCode_exec 2 c2a
  have hc3_tch : ∀ a ∈ c3.touched, a < S_R :=
    (TouchedBelow.trans (fun a ha => by
        simp only [c2a, exec, Finset.mem_sdiff, Finset.mem_insert] at ha
        rcases ha.1 with rfl | hm2
        · rw [hc2_disc.1, hc1_exec.1]; have := hLay.2.2; omega
        · exact absurd hm2 ha.2)
      (execs_touchedBelow (finLoadCode_instrsTouchedBelow 2 S_R c2a (by rw [hc2a_fp]; have := hLay.2.2; omega)))).mem_lt hc2_tch
  -- 4. `natSerSufS 0 S0 (oSuf + 4)` `[oSuf + 4, oSuf + suf.length)`
  have hHp_c3_lo : HB ≤ c3.data.regs regHp := by
    change HB ≤ (execs (finLoadCode 2) c2a).data.regs regHp
    rw [hc3_exec.2.2.1, hc2a_hp]; exact le_trans hHp_lo (hc1_exec.2.1 ▸ hc2_disc.2.1)
  have hHp_c3_hi : c3.data.regs regHp ≤ HB + (Q - k + 1) * Δ := by
    change (execs (finLoadCode 2) c2a).data.regs regHp ≤ _
    rw [hc3_exec.2.2.1, hc2a_hp]; have := hc2_disc.2.2.1; rw [hc1_exec.2.1] at this; omega
  have hNatPre : NatSerHaltPreS w (aEnc ℓ Pt) 0 HB (Hmax HB Δ Q) tS (dhSecretsT (ℓ := ℓ) (Pt := Pt)) v_dh c3 :=
    ⟨by simp only [c3, loadStFin, List.singleton_append, execs]; rw [hc3_exec.1, hc3_exec.2.2.1, Nat.add_zero,
          hc3_exec.2.2.2.2, hc2a_hp, hc2a_fp, ← hc1_exec.1]; exact hc2_disc.2.2.2.1,
     hHp_c3_lo, hHp_c3_hi.trans hHp_hmax, fits_mono hFitsSR hHmaxSR⟩
  obtain ⟨tSH', hw', gH, hSumSer, hSerSpec⟩ := natSerHaltS_spec_regOut_loc (spec := spec) hw0 RAMMacros.none
    (aEnc ℓ Pt) p (oSuf + 4) 0 3 HB (Hmax HB Δ Q) tS S0 (fun v => v = v_dh) (fun bs' _ => bs' = out)
    (fun v hv => by subst hv; omega) (fun v hv => by subst hv; rfl) hBlkSer
  let c4 := gH c3
  have hL4 : oSuf + 4 + (natSerSufS 0 S0 (oSuf + 4)).length = oSuf + suf.length := by rw [hSufLen, natSerSufS_length]; omega
  have hSerRun : runIn (spec := spec) w RAMMacros.none p (oSuf + 4) (oSuf + suf.length) (c3.time + tSH') c3 = pure (some c4) := by
    simpa only [hL4, c4] using hSerSpec.run c3 ⟨hc3_pc, v_dh, rfl, hNatPre⟩ (c3.time + tSH') le_rfl
  have hc4_full := hSerSpec.post c3 ⟨hc3_pc, v_dh, rfl, hNatPre⟩ c4 (by simp [c4])
  have hc4_pc : c4.pc = oSuf + suf.length := by simpa only [hL4] using hc4_full.1.1
  have hc4_time : c4.time ≤ c3.time + tSH' := hc4_full.2
  obtain ⟨hc4_serPost, hc4_regOut_le⟩ := hc4_full.1.2 v_dh rfl hNatPre
  have hc4_q : c4.queries = 0 :=
    (runIn_queries (spec := spec) (w := w) (M := RAMMacros.none) (p := p) (oSuf + 4)
      (oSuf + 4 + (natSerSufS 0 S0 (oSuf + 4)).length) (c3.time + tSH')
      (noQ_of_block hBlkSer (qfree_natSerSufS 0 S0 (oSuf + 4))) c3 c4 (by rw [hL4, hSerRun]; simp)).trans hc2_q
  have hc4_tch : ∀ a ∈ c4.touched, a < S_R :=
    ((natSerSufS_touched (spec := spec) hw0 RAMMacros.none (aEnc ℓ Pt) p (oSuf + 4) 0 3
      HB (Hmax HB Δ Q) tS S0 hS0_t (fun v => v = v_dh) (fun v hv => by subst hv; omega) hBlkSer
      (c3.time + tSH') c3 c4 ⟨hc3_pc, v_dh, rfl, hNatPre⟩ (by rw [hL4, hSerRun]; simp)).mono (by dsimp only; omega)).mem_lt hc3_tch
  -- 5. Final `.halt` & chained `ramRunPhase`
  have hOutW := hc4_serPost.2.2.2.2.2.2
  have hc4_halt_time : c4.time + 1 + wordsFor w (c4.data.regs regLen) ≤ fuel := by omega
  let cEnd : RAMCfg numRegs :=
    ⟨c4.pc, c4.data, c4.time + 1 + wordsFor w (c4.data.regs regLen), c4.queries,
      c4.touched ∪ Finset.Ico (c4.data.regs regOut) (c4.data.regs regOut + wordsFor w (c4.data.regs regLen))⟩
  have hRun4 : ∀ F4, 1 ≤ F4 → ramRunWithin (spec := spec) w RAMMacros.none p fuel F4 c4 = pure (some (out, cEnd)) := fun F4 hF4 => by
    obtain ⟨F4', rfl⟩ : ∃ F4', F4 = F4' + 1 := ⟨F4 - 1, by omega⟩
    rw [ramRunWithin_halt w RAMMacros.none p fuel c4 regOut regLen (hc4_pc ▸ hHaltAt) hc4_serPost.2.1 hc4_halt_time F4']
    exact congrArg (fun x => pure (some (x, cEnd))) hc4_serPost.1
  have hRun3 := ramRunWithin_of_det_runIn (by omega) hSerRun hRun4
  have hRun2 := ramRunWithin_of_det_runIn (by omega) hLoadStRun (fun F hF => hRun3 F (by omega))
  have hRun1 := ramRunWithin_of_det_runIn (by omega) hBodyRun (fun F hF => hRun2 F (by omega))
  have hRun0 : ramRunPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (some (out, cEnd)) := by
    have hc0_t : c0.time = 0 := rfl; unfold ramRunPhase; rw [hLoad]
    exact ramRunWithin_of_det_runIn (by omega) hPreRun (fun F hF => hRun1 F (by omega)) fuel (by omega)
  have hHpEq : c4.data.regs regHp = c3.data.regs regHp := hc4_serPost.2.2.1
  have hStEq : c4.data.regs regSt = c0.data.regs regSt :=
    hc4_serPost.2.2.2.2.1.trans (by change (execs (finLoadCode 2) c2a).data.regs regSt = _; rw [hc3_exec.2.1, hc2a_st])
  refine ⟨cEnd, hRun0, hc4_halt_time, hc4_q, ⟨by change HB ≤ c4.data.regs regHp; omega,
    by change c4.data.regs regHp ≤ HB + (Q - k + 1) * Δ; omega, ?_⟩, fun a ha => ?_⟩
  · change Repr w (aEnc ℓ Pt) HB (c4.data.regs regHp) c4.data.mem (PrefixExecSigmaTy S ℓ Pt) s (c4.data.regs regSt)
    rw [hStEq]
    have hHp_ge0 : c0.data.regs regHp ≤ c4.data.regs regHp := by
      rw [hHpEq]; change c0.data.regs regHp ≤ (execs (finLoadCode 2) c2a).data.regs regHp
      rw [hc3_exec.2.2.1, hc2a_hp]; exact hc1_exec.2.1 ▸ hc2_disc.2.1
    refine Repr_mono w (aEnc ℓ Pt) _ hHp_ge0 _ _ _ (Repr_transfer w (aEnc ℓ Pt) (fun a ha1 ha2 => ?_) le_rfl _ s _ hRepr_c0)
    rw [hc4_serPost.2.2.2.2.2.1 a (lt_of_lt_of_le ha2 (by omega))]
    change (execs (finLoadCode 2) c2a).data.mem a = _; rw [hc3_exec.2.2.2.2]; exact hc2_memBelow a ha1 ha2
  · rcases Finset.mem_union.mp ha with h4 | hI
    · exact hc4_tch a h4
    · have := (Finset.mem_Ico.mp hI).2; omega

/-- Unified deterministic execution certificate for `revDhPreProg` and `revDhPostProg`. -/
private theorem revDhProg_spec_common {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart nIO FB HB Δ Q S_R fuel : ℕ)
    (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0_t : NSerST S0) (hS0_plain : ∀ o, PlainProg (S0.code o))
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    {nInst k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {bs : List Bool}
    (hk : k < Q) (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hShort : PrefixKeyKiAndShortInv nInst s) (hMem : ∀ a ∈ snap.touched, a < S_R)
    (hIn : InOK w HB bs) (hLay : LayoutOK FB HB 2 60) (hFitsSR : Fits w S_R)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ nIO)
    (hDelta : 120 * nIO + 10000000 ≤ Δ) (hHmax : Hmax HB Δ Q + 60 * nIO + 10000000 ≤ S_R)
    (hFuel : 120 * nIO + 10000000 ≤ fuel) {out : List Bool}
    (hBitsEq : S0.bits (extractDhSecretsVal S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s) = out)
    (hSerTime : S0.time (extractDhSecretsVal S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s) ≤
      50 * (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
        (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
        (extractDhSecretsResp S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s)).length + 370) :
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let p := revDhPhaseProg S ℓ w Pt FB nDh S0
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) := extractDhSecretsResp S ℓ Pt nDh s
    let respBits := @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp
    respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp ∧
    BhAnsWordWFSat w S ℓ (.inl (.inl .revealDhSecrets)) resp ∧
    (∃ snap',
      evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (out, snap') ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k snap' s ∧
      (∀ a ∈ snap'.touched, a < S_R)) ∧
    RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs ∧
    RAMPhaseMPrimCountAt spec w p fuel 0 ansW snap bs ∧
    RAMPhaseMPrimWordsAt spec w p fuel 0 ansW snap bs ∧
    ∀ qBufOK, RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansW snap bs := by
  intro nDh p resp respBits
  have hw0 : 0 < w := by have := hWin.1; omega
  have hSum := extractDhSecretsVal_sum_le S ℓ Pt nDh s
  obtain ⟨hs1, hs2, hs3, hs4⟩ := extractDhSecretsVal_short S ℓ Pt nDh hShort
  have hRespLen_nDh : respBits.length ≤ 290 * nDh + 14 :=
    (encode_dhSecretsResp_len_le _ _ _ _ hs1 hs2 hs3 hs4).trans (by omega)
  have hS_R_ge_nDh : nDh ≤ S_R := by clear * - hnDhIO hHmax; omega
  have hHM : Hmax HB Δ Q + (50 * nIO + 2000) ≤ S_R :=
    (show Hmax HB Δ Q + (50 * nIO + 2000) ≤ Hmax HB Δ Q + 60 * nIO + 10000000 by
      rw [Nat.add_assoc (Hmax HB Δ Q)]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right nIO (by decide)) (by decide)) _).trans hHmax
  have hTS : 3 + (5 + S0.time (extractDhSecretsVal S ℓ Pt nDh s) + 5) ≤ 50 * nIO + 2000 := by
    generalize S0.time (extractDhSecretsVal S ℓ Pt nDh s) = tSer at hSerTime ⊢
    generalize respBits.length = rLen at hSerTime hRespLen_nDh
    clear * - hSerTime hRespLen_nDh hnDhIO; omega
  have hFL : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * (50 * nIO + 2000)) + 1 ≤ fuel := by
    have h1 : 290 * nDh ≤ nIO := hnDhIO
    exact (show 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * (50 * nIO + 2000)) + 1 ≤
      120 * nIO + 10000000 by generalize nDh = a at h1 ⊢; clear * - h1; omega).trans hFuel
  have hQF_p : QFree p := fun i hi => by
    rcases List.mem_append.mp hi with h1 | h2
    · exact qfree_of_plainProg (plainProg_revDhPhase_body FB nDh S0 hS0_plain) i h1
    · simp at h2; subst h2; rfl
  obtain ⟨cEnd, hRun0, hcEnd_time, hcEnd_q, hcEnd_inv, hcEnd_tch⟩ :=
    revDhPhaseProg_eval spec hWin FB HB Δ Q S_R nDh (50 * nIO + 2000) fuel S0 hS0_t hk hInv hMem hIn
      hLay hFitsSR (fits_mono hFitsSR hS_R_ge_nDh) (by clear * - hnDhIO hDelta; omega) hHM hTS hFL
  rw [hBitsEq] at hRun0
  have hHaltsAt : RAMPhaseHaltsAt spec w RAMMacros.none p fuel 0 S_R ansW
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s) snap bs := by
    intro o ho; rw [hRun0] at ho
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
    exact ⟨out, cEnd, rfl, hcEnd_time, hcEnd_q.le, touched_card_le_of_lt hcEnd_tch le_rfl, rfl, hcEnd_inv⟩
  have hTchWhere : ∀ {o' : List Bool} {c_end : RAMCfg numRegs},
      some (o', c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < S_R := fun hm => by
    have hm' := supportWhere_subset_support _ _ hm
    rw [hRun0, support_pure, Set.mem_singleton_iff] at hm'
    cases Option.some.inj hm'; exact hcEnd_tch
  exact ⟨bhAnsBudget_dhSecretsResp_le S ℓ b qStart _ _ _ _ hs1 hs2 hs3 hs4 hSum,
    bhGame_decR_dhSecretsResp S ℓ _ _ _ _, trivial,
    ⟨⟨cEnd.data, cEnd.touched⟩, by unfold evalRAMPhase; rw [hRun0]; simp, hcEnd_inv, hcEnd_tch⟩,
    ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
      (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw0 hNE le_rfl hHaltsAt hTchWhere),
    fun _ _ => (qfree_phase_zero spec (fun _ _ => True) hQF_p fuel _).1,
    fun _ _ => (qfree_phase_zero spec (fun _ _ => True) hQF_p fuel _).2.1,
    fun qBufOK _ _ => (qfree_phase_zero spec qBufOK hQF_p fuel _).2.2⟩

/-- Stage-1 `.revealDhSecrets` handler execution spec (`revDhPreProg_spec`). -/
theorem revDhPreProg_spec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart nIO FB HB Δ Q S_R fuel : ℕ)
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    {nInst k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {bs : List Bool}
    (hk : k < Q) (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hShort : PrefixKeyKiAndShortInv nInst s) (hMem : ∀ a ∈ snap.touched, a < S_R)
    (hIn : InOK w HB bs) (hLay : LayoutOK FB HB 2 60) (hFitsSR : Fits w S_R)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ nIO)
    (hDelta : 120 * nIO + 10000000 ≤ Δ) (hHmax : Hmax HB Δ Q + 60 * nIO + 10000000 ≤ S_R)
    (hFuel : 120 * nIO + 10000000 ≤ fuel) :
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let p := revDhPreProg S ℓ w Pt FB nDh
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) := extractDhSecretsResp S ℓ Pt nDh s
    let respBits := @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp
    let out := false :: respBits
    respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp ∧
    BhAnsWordWFSat w S ℓ (.inl (.inl .revealDhSecrets)) resp ∧
    (∃ snap',
      evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (out, snap') ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k snap' s ∧
      (∀ a ∈ snap'.touched, a < S_R)) ∧
    RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs ∧
    RAMPhaseMPrimCountAt spec w p fuel 0 ansW snap bs ∧
    RAMPhaseMPrimWordsAt spec w p fuel 0 ansW snap bs ∧
    ∀ qBufOK, RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansW snap bs :=
  revDhProg_spec_common spec hWin b qStart nIO FB HB Δ Q S_R fuel (revDhPreSer ℓ w Pt)
    (nsersPrefixed_t regLen_ge13 [false] (dhSecretsArmS_t w)) (revDhPreSer_plain ℓ w Pt)
    ansW hNE hk hInv hShort hMem hIn hLay hFitsSR hnDhIO hDelta hHmax hFuel
    (revDhPreSer_bits ℓ w Pt _) (revDhPreSer_time_le ℓ w Pt _)

/-- Stage-2 `.revealDhSecrets` handler execution spec (`revDhPostProg_spec`). -/
theorem revDhPostProg_spec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart nIO FB HB Δ Q S_R fuel : ℕ)
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    {nInst k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {bs : List Bool}
    (hk : k < Q) (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hShort : PrefixKeyKiAndShortInv nInst s) (hMem : ∀ a ∈ snap.touched, a < S_R)
    (hIn : InOK w HB bs) (hLay : LayoutOK FB HB 2 60) (hFitsSR : Fits w S_R)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ nIO)
    (hDelta : 120 * nIO + 10000000 ≤ Δ) (hHmax : Hmax HB Δ Q + 60 * nIO + 10000000 ≤ S_R)
    (hFuel : 120 * nIO + 10000000 ≤ fuel) :
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let p := revDhPostProg S ℓ w Pt FB nDh
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) := extractDhSecretsResp S ℓ Pt nDh s
    let respBits := @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp
    respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp ∧
    BhAnsWordWFSat w S ℓ (.inl (.inl .revealDhSecrets)) resp ∧
    (∃ snap',
      evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (respBits, snap') ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k snap' s ∧
      (∀ a ∈ snap'.touched, a < S_R)) ∧
    RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = respBits ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs ∧
    RAMPhaseMPrimCountAt spec w p fuel 0 ansW snap bs ∧
    RAMPhaseMPrimWordsAt spec w p fuel 0 ansW snap bs ∧
    ∀ qBufOK, RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansW snap bs :=
  revDhProg_spec_common spec hWin b qStart nIO FB HB Δ Q S_R fuel (revDhPostSer ℓ w Pt)
    (dhSecretsArmS_t w) (revDhPostSer_plain ℓ w Pt)
    ansW hNE hk hInv hShort hMem hIn hLay hFitsSR hnDhIO hDelta hHmax hFuel
    (revDhPostSer_bits ℓ w Pt _)
    ((revDhPostSer_time_le ℓ w Pt (extractDhSecretsVal S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s)).trans
      (Nat.add_le_add_left (by decide) _))

end Execution

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh
