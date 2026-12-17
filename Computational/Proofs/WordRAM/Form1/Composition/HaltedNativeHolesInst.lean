/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.WireBijIso
import ProofLib.Solvers

/-!
# Concrete Hole Discharges & Query-Codec Specifications (`HaltedNativeHolesInst`)

Untrusted, proofs only (`Computational/Proofs/`). Provides `RAMWidthOK`/`sessionIOBound` helpers,
`wireBij_impl_to_ans`, `SpqrSplitInlineOp` / `TwoUncoveredInlineOps` / `extraTblOfTwoOps`, and
`CompKindQueryCodecSpec` / `PrefixLiftQueryCodecSpec` with honest-answer bridges.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros RAMWidthOK RAMWordWindow ShortAnsAt
  ansBudgetSum restrictAnsAt)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (bhModelSmDefault)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessG modelDflt)
open _root_.ReductionDsl (Iface Sig atomicPureOps atomicSig recvResultDec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget
  mprim_tightShortAnsAt shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  encodeSessionRecordOp_OK genW_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (QueryLOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface
  prefixWireBij stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUncoveredOp)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

/-! ## §1. Arithmetic, `WireBij`, & 2-Op `extraTbl` Combiner -/

section ArithmeticAndExtraTbl

theorem fits_and_succ_le_193_of_ramWidthOK {w T nIO : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w T nIO) :
    Fits w nIO ∧ nIO + 1 ≤ 2 ^ 193 := by
  have hw64 := hWin.1; have hw192 := hWin.2
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mp (Nat.lt_of_succ_le hW)
  have hpow : 2 ^ w ≤ 2 ^ 193 := Nat.pow_le_pow_right (by decide) (by bound_solve)
  have h1 : nIO + 1 ≤ (T + nIO + 1) * (w + 1) := by bound_solve
  exact ⟨by unfold Fits; bound_solve, h1.trans (hlt.le.trans hpow)⟩

theorem nine_ell_add_23_le_sessionIOBound (ℓ qep n : ℕ) :
    9 * ℓ + 2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  bound_solve [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]

theorem eight_ell_add_1024_le_sessionIOBound (ℓ qep n : ℕ) :
    8 * ℓ + 1024 ≤ sessionIOBound ℓ qep n := by
  bound_solve [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]

theorem eighteen_ell_add_26_le_sessionIOBound (ℓ qep n : ℕ) :
    18 * ℓ + 2 ^ 26 ≤ sessionIOBound ℓ qep n := by
  bound_solve [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]

theorem queryLOn_of_queryL {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {C₁ C₂ : ℕ} {U : I.Tag → Prop} {qc : QueryCode I}
    (hle : C₁ ≤ C₂) (h : QueryL C₁ qc) : QueryLOn C₂ U qc :=
  fun g _ => (h.len_le g).trans hle

theorem wireBij_impl_to_ans {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) : A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (_ : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (_ : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0), v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv; cases eq_of_heq hf; exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

structure SpqrSplitInlineOp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  opSpqrSplit : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit
  okSpqrSplit : opSpqrSplit.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  reqSpqrSplit : ∀ ra, opSpqrSplit.req ra ≤ ra + 7
  lenSpqrSplit : ∀ la, opSpqrSplit.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit
  wSpqrSplit : ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
    GenW (2 ^ 193) (opSpqrSplit.code ga la) (opSpqrSplit.len la) (opSpqrSplit.req ra)
      ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La)

structure TwoUncoveredInlineOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  opSpqrSplit : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit
  opEncSR : InlineOp (atomicPureOps ℓ Pt) .encodeSessionRecord
  okSpqrSplit : opSpqrSplit.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  okEncSR : opEncSR.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  reqSpqrSplit : ∀ ra, opSpqrSplit.req ra ≤ ra + 7
  reqEncSR : ∀ ra, opEncSR.req ra ≤ ra + 7
  lenSpqrSplit : ∀ la, opSpqrSplit.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit
  lenEncSR : ∀ la, opEncSR.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .encodeSessionRecord
  wSpqrSplit : ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
    GenW (2 ^ 193) (opSpqrSplit.code ga la) (opSpqrSplit.len la) (opSpqrSplit.req ra)
      ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La)
  wEncSR : ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
    GenW (2 ^ 193) (opEncSR.code ga la) (opEncSR.len la) (opEncSR.req ra)
      ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .encodeSessionRecord) + La)

section TwoOps
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}

@[expose] def twoUncoveredOfSpqrSplit (hWin : RAMWordWindow w) (sp : SpqrSplitInlineOp ℓ Pt w) :
    TwoUncoveredInlineOps ℓ Pt w where
  opSpqrSplit := sp.opSpqrSplit; opEncSR := encodeSessionRecordOp ℓ Pt w
  okSpqrSplit := sp.okSpqrSplit; okEncSR := encodeSessionRecordOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := sp.reqSpqrSplit; reqEncSR := fun ra => by show max 2 (ra + 1) ≤ ra + 7; bound_solve
  lenSpqrSplit := sp.lenSpqrSplit
  lenEncSR := fun la => by show la + 4171 ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .encodeSessionRecord; bound_solve
  wSpqrSplit := sp.wSpqrSplit
  wEncSR := fun ga la ra La hA =>
    genW_mono_L (genW_encodeSessionRecord (N := 2 ^ 193) (w := w) (by bound_solve)
      (hWin.2.trans (by bound_solve)) ga la ra La hA) (by bound_solve)

@[expose] def extraTblOfTwoOps (T : TwoUncoveredInlineOps ℓ Pt w) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateSplit => some T.opSpqrSplit
  | .encodeSessionRecord => some T.opEncSR
  | _ => none

private theorem extraTblOfTwoOps_elim {T : TwoUncoveredInlineOps ℓ Pt w}
    {P : ∀ o, InlineOp (atomicPureOps ℓ Pt) o → Prop}
    (h1 : P .spqrStateSplit T.opSpqrSplit) (h2 : P .encodeSessionRecord T.opEncSR) :
    ∀ o io, extraTblOfTwoOps T o = some io → P o io := by
  intro o io h; cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; first | exact h1 | exact h2)

theorem extraTblOfTwoOps_ok (T : TwoUncoveredInlineOps ℓ Pt w) :
    ExtraPureMFTblOK ℓ w (extraTblOfTwoOps T) :=
  ⟨extraTblOfTwoOps_elim T.okSpqrSplit T.okEncSR,
   fun o ho => by cases o <;> simp [compUncoveredOp, compMFOpB, InlineTbl.Covers, extraTblOfTwoOps] at ho ⊢⟩

theorem extraTblOfTwoOps_req (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io → ∀ ra, io.req ra ≤ ra + 7 :=
  extraTblOfTwoOps_elim T.reqSpqrSplit T.reqEncSR

theorem extraTblOfTwoOps_len (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io →
      ∀ la, io.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize o :=
  extraTblOfTwoOps_elim T.lenSpqrSplit T.lenEncSR

theorem extraTblOfTwoOps_w (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io → ∀ ga la ra La,
      GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (io.code ga la) (io.len la) (io.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize o) + La) :=
  extraTblOfTwoOps_elim T.wSpqrSplit T.wEncSR

end TwoOps
end ArithmeticAndExtraTbl

/-! ## §2. Honest-Challenger Bridges & Post-`LAns` Query-Codec Specifications -/

section QueryCodecSpecs

private theorem support_sim_liftM {ι ι' α : Type} {W : OracleSpec ι} {W' : OracleSpec ι'}
    (f : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W')))
    (hf : ∀ u, f (.inl u) = (liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') _))
    (pc : ProbComp α) : support (simulateQ f (liftM pc : OracleComp (unifSpec + W) α)) = support pc := by
  have hInl : ∀ (p : ProbComp α),
      simulateQ (fun n => (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) _) : QueryImpl unifSpec _) p =
        (liftM p : OracleComp (unifSpec + W) α) := fun p => by
    induction p using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih
  rw [← hInl pc]
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih => simp only [simulateQ_bind, simulateQ_spec_query, hf n, support_bind, support_query, ih]

private theorem simMPrimAdv_restrict_elim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ} {ιW : Type} {W : OracleSpec ιW}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {P : (q : W.Domain) → W.Range q → Prop}
    {R : (q : (MPrimG ℓ Pt + W).Domain) → (MPrimG ℓ Pt + W).Range q → Prop}
    (hL : ∀ mp a, ShortAnsAt (MPrimGA ℓ Pt) (mprimTightBudget ℓ) mp a → R (.inl mp) a)
    (hR : ∀ wq a, P wq a → R (.inr wq) a)
    (q : (MPrimG ℓ Pt + W).Domain) (a : (MPrimG ℓ Pt + W).Range q)
    (ha : a ∈ support ((restrictAnsPred (spec := W) P ∘ₛ simMPrimAdv ℓ Pt MP W) (.inr q))) : R q a := by
  rw [QueryImpl.apply_compose] at ha
  have hFit := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  rcases q with (pq | sq) | wq
  · dsimp only [simMPrimAdv] at ha; rw [support_sim_liftM _ (fun _ => rfl)] at ha; exact hL (.inl pq) a (hFit (.inl pq) a ha)
  · dsimp only [simMPrimAdv] at ha; rw [support_sim_liftM _ (fun _ => rfl)] at ha; exact hL (.inr sq) a (hFit (.inr sq) a ha)
  · dsimp only [simMPrimAdv] at ha
    change a ∈ support (simulateQ (restrictAnsPred (spec := W) P) (liftM ((unifSpec + W).query (.inr wq)))) at ha
    rw [simulateQ_spec_query] at ha; simp only [restrictAnsPred, support_map, Set.mem_image] at ha
    obtain ⟨⟨_, ha'⟩, _, rfl⟩ := ha; exact hR wq _ ha'

structure CompKindQueryCodecSpec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (cap : ℕ) where
  A : AnsPred (compKindIface S ℓ Pt MP_args w hw0)
  qc : QueryCode (compKindIface S ℓ Pt MP_args w hw0)
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc
  qc_r : QueryR 7 qc
  qc_w : ∀ N, 512 ≤ N → w ≤ N → cap + 1 ≤ N → 8 * ℓ ≤ N → QueryW N qc
  qc_l : QueryL 16000 qc
  A_of_shortAnsAt : 9 * ℓ + 2 ^ 23 ≤ cap → ∀ g x y,
    ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S))
      ((compKindBij S ℓ Pt MP_args w hw0).toQ g x) ((compKindBij S ℓ Pt MP_args w hw0).ansFwd g x y) → A g x y

structure PrefixLiftQueryCodecSpec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (cap : ℕ) where
  A : AnsPred (prefixLiftIface ℓ Pt MP_args w hw0)
  qc : QueryCode (prefixLiftIface ℓ Pt MP_args w hw0)
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc
  qc_r : QueryR 7 qc
  qc_w : ∀ N, 512 ≤ N → w ≤ N → cap + 1 ≤ N → 8 * ℓ ≤ N → QueryW N qc
  qc_l : QueryL 6000 qc
  A_dflt : 8 * ℓ + 1024 ≤ cap → ∀ g z, A g z ((prefixLiftIface ℓ Pt MP_args w hw0).dec g z
    (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault ((prefixLiftIface ℓ Pt MP_args w hw0).enc g z)))
  A_stage1 : 9 * ℓ + 2 ^ 23 ≤ cap → ∀ g z u,
    u ∈ support (stageOneModelImpl MP_args ((prefixLiftIface ℓ Pt MP_args w hw0).enc g z)) →
    A g z ((prefixLiftIface ℓ Pt MP_args w hw0).dec g z u)
  A_of_shortAnsAt_lt33 : 9 * ℓ + 2 ^ 23 ≤ cap → ∀ bSess, bSess ≤ cap → ∀ g x y,
    ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (mprimTightBudget ℓ) (fun _ => bSess))
      ((prefixWireBij ℓ Pt MP_args w hw0).toQ g x) ((prefixWireBij ℓ Pt MP_args w hw0).ansFwd g x y) →
    (match g with
      | .inl (.inr (.inr .dl)) | .inl (.inr (.inr .ij)) =>
          ∀ t i m, y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = some (RecvResult.accepted t i m) →
            t < 2 ^ 32 ∧ i < 2 ^ 33
      | _ => True) → A g x y

theorem CompKindQueryCodecSpec.honest_to_A_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ qep w n : ℕ} {MP : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let e := compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ simMPrimAdv ℓ Pt MP (keyIndSpec S)
    ∀ g z a, a ∈ support (implObs (.inr (e.toQ ⟨g, z⟩))) → qcs.A g z (e.ansBack ⟨g, z⟩ a) := by
  intro e implObs g z a ha
  let B := compKindBij S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  dsimp only [implObs] at ha; rw [AbstractBridge.restrictAnsAt_eq_restrictAnsPred] at ha
  refine qcs.A_of_shortAnsAt (nine_ell_add_23_le_sessionIOBound ℓ qep n) g z (B.ansBack g z a) ?_
  rw [B.fwd_back g z a]
  exact simMPrimAdv_restrict_elim hPt MP hP hSpqr
    (fun mp a h => (shortAnsAt_sum_inl_iff _ _ _ _ mp a).2 h)
    (fun kq a h => (shortAnsAt_sum_inr_iff _ _ _ _ kq a).2 h) (B.toQ g z) a ha

private theorem mprimSessHonest_shortAnsAt {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) (a : (MPrimG ℓ Pt + SessG ℓ).Range q)
    (h : MPrimSessHonest ℓ q a) :
    ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26)) q a := by
  rcases q with mp | wq
  · exact (shortAnsAt_sum_inl_iff (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ)
      (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26) mp a).2 h
  · exact (shortAnsAt_sum_inr_iff (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ)
      (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26) wq a).2
      (le_trans h.1 (Nat.add_le_add_left (ModelSessLeafLink.sessHonestAnsBudget_le ℓ wq) _))

theorem PrefixLiftQueryCodecSpec.honest_to_A_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_args : ModelPrimArgs ℓ Pt} (hw0 : 0 < w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w hw0 (sessionIOBound ℓ qep n)) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)
    ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → qcs.A g z (e.ansBack ⟨g, z⟩ a) := by
  intro e g z a hHon; let B := prefixWireBij ℓ Pt MP_args w hw0
  have hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26))
      (B.toQ g z) (B.ansFwd g z (B.ansBack g z a)) := by
    rw [B.fwd_back g z a]; exact mprimSessHonest_shortAnsAt (B.toQ g z) a hHon
  refine qcs.A_of_shortAnsAt_lt33 (nine_ell_add_23_le_sessionIOBound ℓ qep n)
    (18 * ℓ + 2 ^ 26) (eighteen_ell_add_26_le_sessionIOBound ℓ qep n) g z (B.ansBack g z a) hShort ?_
  rcases g with (⟨_, _⟩ | (s | gS)) | _
  · trivial
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;> try trivial
    all_goals (intro t i m hm; rw [show (B.ansBack _ z a).map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = a from B.fwd_back _ z a] at hm; exact hHon.2 t i m hm)
  · trivial

theorem PrefixLiftQueryCodecSpec.simHonest_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_args : ModelPrimArgs ℓ Pt} (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w hw0 (sessionIOBound ℓ qep n)) :
    let J := prefixLiftIface ℓ Pt MP_args w hw0
    ∀ g z u, u ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
        (J.enc g z)) → qcs.A g z (J.dec g z u) := by
  let MP : ModelPrimBundle ℓ Pt := ⟨MP_args.P, ⟨MP_args.sp.C, MP_args.sp.K, MP_args.sp.Dh,
    MP_args.sp.encPt, MP_args.sp.encT, MP_args.sp.decT, MP_args.sp.lam⟩⟩
  refine wireBij_impl_to_ans (prefixWireBij ℓ Pt MP_args w hw0) _ qcs.A fun g z a ha => ?_
  rw [(simMPrimAdv_eq_sim MP (SessG ℓ)).symm] at ha
  exact qcs.honest_to_A_sessionIO hw0 g z a
    (simMPrimAdv_restrict_elim hPt MP hP hSpqr (fun _ _ h => h) (fun _ _ h => h) _ a ha)

end QueryCodecSpecs

end Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
