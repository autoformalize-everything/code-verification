/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc

/-!
# Evaluation, `CoinSimEquiv`, and `QuerySubsumes` Bridges for Atomic `Fig8CostedReds`

Proves evaluation, `CoinSimEquiv`, `HooksVRInv (RSReach maxForwardJumps)`, and `QuerySubsumes`
bridges for the guarded atomic Figure 8 compilers and `Bundles.fig8RedsInst`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

open OracleSpec OracleComp
open _root_.ReductionDsl (CostedReduction ckaTargetIface prngTargetIface fsaeadHeaderIface)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed_pos)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv
  compilePureAuxRed_eval compilePureAuxRed_coinSimEquiv)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb aeadAtomic fsAtomicB)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.SessionCostedFig8.Bundles (toDenSM toDenCKA
  fig8SmOpsShallow fig8CkaOpsShallow fig8SplitIn_eval fig8AdaptQ_eval_sm fig8AdaptR_eval_sm
  fig8AdaptQDF_eval_sm fig8AdaptRDF_eval_sm fig8AdaptQ_eval_cka fig8AdaptR_eval_cka
  fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka smPureAuxBundle smDFPureAuxBundle
  ckaPureAuxBundle prngPureAuxBundle fsPureAuxBundle smToFig8Adapters smDFToFig8Adapters
  ckaToFig8Adapters ckaDFToFig8Adapters smOpMacro_eval smPureAuxBundle_samp_eval
  smDFPureAuxBundle_samp_eval smPureAuxBundle_query_eval smDFPureAuxBundle_query_eval
  ckaOpMacro_eval ckaPureAuxBundle_samp_coinSimEquiv ckaPureAuxBundle_query_eval
  prngPureAuxBundle_samp_coinSimEquiv prngPureAuxBundle_query_eval
  fsPureAuxBundle_samp_coinSimEquiv fsPureAuxBundle_query_eval fsPureAuxBundle_samp_querySubsumes
  compileSmAtomic compileSmDFAtomic compileCkaAtomic compileCkaDFAtomic
  compilePrngAtomic compilePrngDFAtomic compileFsAtomic compileFsDFAtomic fig8RedsInst)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaIface ckaSMCodec ckaSMCodecDF)
open CryptoGames.PRFPRNG (prngIface prngSMCodec prngSMCodecDF fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lPubOf lChainPRG)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.SM (smIface smIfaceDF smCodec smCodecDF MakesAtMostQueries
  challSimProg_eval privRedBProg_eval)
open CryptoGames.SM.Engine (RSReach HooksVRInv)
open CryptoGames.SM.Construction (Header Mode SchemeAdversary
  hooksCKA hooksCKA_startRecv_rs hooksCKA_commit_vR
  hooksPRNG hooksPRNG_startRecv_rs hooksPRNG_commit_vR
  redCKAAuthBucketProg redCKAPriv redCKAPrivProg redCKAPrivUProg redCKAPrivProg_eval_vr
  redPRNGPriv redPRNGPrivProg redPRNGPrivProg_branch_eval_vr
  redFSPrivUniProg redFSPrivUniCoinProg)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

namespace Computational.Proofs.SessionCostedFig8.BundlesEval

local notation "FMsg" ℓ:arg => LibsignalMsgPublicPart × Plain ℓ
local notation "FCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "FDDH" Pt:arg => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "FSS" => RatchetSenderState (BitVec 256)
local notation "FRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "FSpec" ℓ:arg Pt:arg => CryptoGames.SM.spec (Fig8St Pt) (FMsg ℓ) (BitVec 256) (Fig8C Pt)
local notation "FSpecDF" ℓ:arg Pt:arg => CryptoGames.SM.specDF (Fig8St Pt) (FMsg ℓ) (BitVec 256) (Fig8C Pt)
local notation "FAdv" ℓ:arg Pt:arg => OracleComp (unifSpec + FSpec ℓ Pt) Bool
local notation "FAdvDF" ℓ:arg Pt:arg => OracleComp (unifSpec + FSpecDF ℓ Pt) Bool
local notation "FSchAdv" ℓ:arg Pt:arg => SchemeAdversary (FDDH Pt) Pt (BitVec 256) FSS FRS (FMsg ℓ) (BitVec 256) FCt
local notation "FCkaIf" ℓ:arg Pt:arg => ckaIface (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
  ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "FPrngIf" ℓ:arg Pt:arg => prngIface (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
  ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "FFsIf" ℓ:arg Pt:arg => fsaeadHeaderAdIface (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
  ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "FCkaCd" ℓ:arg Pt:arg => ckaSMCodec (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "FCkaCdDF" ℓ:arg Pt:arg => ckaSMCodecDF (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "FPrngCd" ℓ:arg Pt:arg => prngSMCodec (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt (BitVec 256)
  (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt
local notation "FPrngCdDF" ℓ:arg Pt:arg => prngSMCodecDF (BitVec 256) (FDDH Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256) FSS FRS (FMsg ℓ) FCt

section CompilerEval

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

theorem compileSmAtomic_eval (hℓ : ℓ < 10 ^ 6)
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (smIface Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)) (FSpec ℓ Pt)
      (smCodec Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool) (A : FAdv ℓ Pt) :
    (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R).eval (fun _ => A) () =
      R.eval (fun _ => A) () := by
  unfold compileSmAtomic; rw [guardRed_pos hℓ]
  have h := compilePureAuxRed_eval (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenSM ℓ Pt) () () (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (fun _ => rfl)
    (smOpMacro_eval ℓ Pt C Dh encPt encT idOf lam)
    (smPureAuxBundle_samp_eval ℓ Pt C Dh encPt encT idOf lam)
    (smPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_sm ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => (id_map A).symm) (fun _ => rfl) (outEq := id) (fun _ => rfl)
  rwa [id_map] at h

theorem compileSmDFAtomic_eval (hℓ : ℓ < 10 ^ 6)
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (smIfaceDF Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt)) (FSpecDF ℓ Pt)
      (smCodecDF Unit (Fig8St Pt) Unit (FMsg ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool) (A : FAdvDF ℓ Pt) :
    (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R).eval (fun _ => A) () =
      R.eval (fun _ => A) () := by
  unfold compileSmDFAtomic; rw [guardRed_pos hℓ]
  have h := compilePureAuxRed_eval (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenSM ℓ Pt) () () (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (fun _ => rfl)
    (smOpMacro_eval ℓ Pt C Dh encPt encT idOf lam)
    (smDFPureAuxBundle_samp_eval ℓ Pt C Dh encPt encT idOf lam)
    (smDFPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQDF_eval_sm ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF_eval_sm ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => (id_map A).symm) (fun _ => rfl) (outEq := id) (fun _ => rfl)
  rwa [id_map] at h

local syntax "finish_coinSim! " ident ident ident ident ident ident ident : tactic
local macro_rules
  | `(tactic| finish_coinSim! $fn $B $Ad $hS $hQ $hAQ $hAR) =>
    let iℓ := Lean.mkIdent `ℓ; let iPt := Lean.mkIdent `Pt
    let iC := Lean.mkIdent `C; let iDh := Lean.mkIdent `Dh
    let iePt := Lean.mkIdent `encPt; let ieT := Lean.mkIdent `encT
    let iid := Lean.mkIdent `idOf; let ilam := Lean.mkIdent `lam
    let ihℓ := Lean.mkIdent `hℓ; let iB0 := Lean.mkIdent `B0
    let iR := Lean.mkIdent `R; let iA := Lean.mkIdent `A
    `(tactic| (
      unfold $fn; rw [guardRed_pos $ihℓ];
      have h := compilePureAuxRed_coinSimEquiv
        ($B $iℓ $iPt $iC $iDh $iePt $ieT $iid $ilam $iB0 _)
        ($Ad $iℓ $iPt $iC $iDh $iePt $ieT $iid $ilam) $iR (toDenCKA $iℓ $iPt) () ()
        ($iid .A, $iid .B) (fig8SplitIn_eval $iℓ $iPt $iC $iDh $iePt $ieT $iid $ilam)
        (fun _ => rfl) (ckaOpMacro_eval $iℓ $iPt $iC $iDh $iePt $ieT $iid $ilam $iB0)
        ($hS $iℓ $iPt $iC $iDh $iePt $ieT $iid $ilam $iB0)
        (fun g z => .of_eq ($hQ $iℓ $iPt $iC $iDh $iePt $ieT $iid $ilam $iB0 _ g z))
        ($hAQ $iℓ $iPt $iC $iDh $iePt $ieT $ilam) ($hAR $iℓ $iPt $iC $iDh $iePt $ieT $ilam)
        (fun _ => $iA) (fun _ => $iA) id (fun _ => .of_eq (id_map $iA).symm) (fun _ => rfl)
        (outEq := id) (fun _ => rfl);
      rwa [id_map] at h))

theorem compileCkaAtomic_coinSimEquiv (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FCkaIf ℓ Pt) (FSpec ℓ Pt) (FCkaCd ℓ Pt) .unit .unit .bool .bool) (A : FAdv ℓ Pt) :
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      ((compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  finish_coinSim! compileCkaAtomic ckaPureAuxBundle ckaToFig8Adapters
    ckaPureAuxBundle_samp_coinSimEquiv ckaPureAuxBundle_query_eval fig8AdaptQ_eval_cka fig8AdaptR_eval_cka

theorem compileCkaDFAtomic_coinSimEquiv (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FCkaIf ℓ Pt) (FSpecDF ℓ Pt) (FCkaCdDF ℓ Pt) .unit .unit .bool .bool) (A : FAdvDF ℓ Pt) :
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      ((compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  finish_coinSim! compileCkaDFAtomic ckaPureAuxBundle ckaDFToFig8Adapters
    ckaPureAuxBundle_samp_coinSimEquiv ckaPureAuxBundle_query_eval fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka

theorem compilePrngAtomic_coinSimEquiv (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FPrngIf ℓ Pt) (FSpec ℓ Pt) (FPrngCd ℓ Pt) .unit .unit .bool .bool) (A : FAdv ℓ Pt) :
    CoinSimEquiv (prngTargetIface ℓ Pt).fwdU
      ((compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  finish_coinSim! compilePrngAtomic prngPureAuxBundle ckaToFig8Adapters
    prngPureAuxBundle_samp_coinSimEquiv prngPureAuxBundle_query_eval fig8AdaptQ_eval_cka fig8AdaptR_eval_cka

theorem compilePrngDFAtomic_coinSimEquiv (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FPrngIf ℓ Pt) (FSpecDF ℓ Pt) (FPrngCdDF ℓ Pt) .unit .unit .bool .bool) (A : FAdvDF ℓ Pt) :
    CoinSimEquiv (prngTargetIface ℓ Pt).fwdU
      ((compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  finish_coinSim! compilePrngDFAtomic prngPureAuxBundle ckaDFToFig8Adapters
    prngPureAuxBundle_samp_coinSimEquiv prngPureAuxBundle_query_eval fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka

private theorem compileFsAtomic_coinSimEquiv (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FFsIf ℓ Pt) (FSpec ℓ Pt) (FPrngCd ℓ Pt) .unit .unit .bool .bool) (A : FAdv ℓ Pt) :
    CoinSimEquiv (fsaeadHeaderIface ℓ Pt).fwdU
      ((compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  finish_coinSim! compileFsAtomic fsPureAuxBundle ckaToFig8Adapters
    fsPureAuxBundle_samp_coinSimEquiv fsPureAuxBundle_query_eval fig8AdaptQ_eval_cka fig8AdaptR_eval_cka

theorem compileFsAtomic_querySubsumes (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FFsIf ℓ Pt) (FSpec ℓ Pt) (FPrngCd ℓ Pt) .unit .unit .bool .bool) (A : FAdv ℓ Pt) :
    QuerySubsumes ((compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  unfold compileFsAtomic; rw [guardRed_pos hℓ]
  have h := QuerySubsumes.compilePureAuxRed_querySubsumes
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) () () (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fsPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl)
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => .of_eq (id_map A).symm) (fun _ => rfl)
    (outEq := id) (fun _ => rfl)
  rwa [id_map] at h

theorem compileFsDFAtomic_querySubsumes (hℓ : ℓ < 10 ^ 6) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FFsIf ℓ Pt) (FSpecDF ℓ Pt) (FPrngCdDF ℓ Pt) .unit .unit .bool .bool) (A : FAdvDF ℓ Pt) :
    QuerySubsumes ((compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ())
      (R.eval (fun _ => A) ()) := by
  unfold compileFsDFAtomic; rw [guardRed_pos hℓ]
  have h := QuerySubsumes.compilePureAuxRed_querySubsumes
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) () () (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fsPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl)
    (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => .of_eq (id_map A).symm) (fun _ => rfl)
    (outEq := id) (fun _ => rfl)
  rwa [id_map] at h

end CompilerEval

section ShallowEval

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local instance : Inhabited Pt := ⟨0⟩

private theorem rsReach_take {CK MK : Type} {maxSkip k : ℕ} (B0 : ℕ)
    {v : RatchetReceiverState CK MK} (hv : RSReach maxSkip k v) :
    RSReach maxSkip k { v with skippedKeys := v.skippedKeys.take B0 } :=
  ⟨hv.1, fun kv hkv => hv.2 kv (List.mem_of_mem_take hkv)⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem fsAtomicB_receive_rsReach (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 k : ℕ) {v v' : FRS} {a : Header Pt} {c : FCt}
    {i : ℕ} {m : FMsg ℓ} (hv : RSReach maxForwardJumps k v)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive v a c = some (v', i, m)) :
    i ≤ (k + 1) * (maxForwardJumps + 1) ∧ RSReach maxForwardJumps (k + 1) v' :=
  RSReach.receive ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps k (rsReach_take B0 hv) hrec

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fsRecv_pure_rsReach {ι : Type} {sp : OracleSpec ι} {HS : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (B0 k : ℕ)
    {rs v' : FRS} {hdr : Header Pt} {e : FCt} {i' : ℕ} {m' : FMsg ℓ} {h : HS}
    {res : Option (Option (FRS × ℕ × FMsg ℓ)) × HS} (hVR : RSReach maxForwardJumps k rs)
    (hmem : res ∈ support ((pure (some ((fsAtomicB C ℓ encT idOf B0).receive rs hdr e)) :
      StateT HS (OracleComp sp) _).run h)) (hEq : res.1 = some (some (v', i', m'))) :
    RSReach maxForwardJumps (k + 1) v' := by
  rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
    Option.some.injEq] at hmem
  exact (fsAtomicB_receive_rsReach C ℓ encT idOf B0 k hVR hmem.1.symm).2

omit [Zero Pt] [SampleableType Pt] in
theorem hooksCKA_vrInv_fsAtomicB (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 Δcka : ℕ) (mo : Mode) :
    HooksVRInv (RSReach maxForwardJumps)
      (hooksCKA (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka mo) where
  mono hle hv := hv.mono hle
  startRecv_step := hooksCKA_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt)
    (fsAtomicB C ℓ encT idOf B0) Δcka mo
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
  fsRecv_step _ _ _ _ _ _ _ _ _ hVR hmem _ _ _ hEq :=
    fsRecv_pure_rsReach C ℓ encT idOf B0 _ hVR hmem hEq
  commit_vR :=
    hooksCKA_commit_vR (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka mo

omit [Zero Pt] [SampleableType Pt] in
theorem hooksPRNG_vrInv_fsAtomicB (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 : ℕ) (mo : Mode) :
    HooksVRInv (RSReach maxForwardJumps)
      (hooksPRNG (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo) where
  mono hle hv := hv.mono hle
  startRecv_step := hooksPRNG_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt)
    (fsAtomicB C ℓ encT idOf B0) mo
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
  fsRecv_step _ _ _ _ _ _ _ _ _ hVR hmem _ _ _ hEq :=
    fsRecv_pure_rsReach C ℓ encT idOf B0 _ hVR hmem hEq
  commit_vR :=
    hooksPRNG_commit_vR (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo

omit [Zero Pt] in
private theorem redCKAPrivProg_eval_atomic (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ)
    (A : FSchAdv ℓ Pt) (hqA : MakesAtMostQueries A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    ((redCKAPrivProg (q + 1) B0 1 qep maxForwardJumps tL i :
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (FCkaIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
    redCKAPriv (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
      lam 1 qep tL i A := by
  intro B0
  exact redCKAPrivProg_eval_vr (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
    (q + 1) B0 q 1 qep tL i rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hooksCKA_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 1 ⟨false, tL, i⟩)
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
    (fun _ _ _ _ _ _ hVR hrec => (fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) A q hqA (Nat.le_refl q)

omit [Zero Pt] in
theorem redPRNGPrivProg_branch_eval_atomic (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ)
    (A : FSchAdv ℓ Pt) (hqA : MakesAtMostQueries A q) (b_prng : Bool) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CryptoGames.PRFPRNG.branch (rootPRNG C.F encPt) b_prng
      ((redPRNGPrivProg (q + 1) B0 1 qep maxForwardJumps tL i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FPrngIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
    CryptoGames.PRFPRNG.branch (rootPRNG C.F encPt) b_prng
      (redPRNGPriv (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
        lam 1 qep tL i A) := by
  intro B0
  exact redPRNGPrivProg_branch_eval_vr (dhSchemeFb Dh) (rootPRNG C.F encPt)
    (fsAtomicB C ℓ encT idOf B0) (q + 1) B0 q 1 qep tL i
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hooksPRNG_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 ⟨false, tL, i⟩)
    (RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps)
    (fun _ _ _ _ _ _ hVR hrec => (fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) A q hqA (Nat.le_refl q) b_prng

end ShallowEval

section ConcreteInstEval

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)

local instance : Inhabited Pt := ⟨0⟩
include hℓ

theorem fig8RedsInst_challSim_eval (A : FAdv ℓ Pt) (hqA : MakesAtMostQueries A q) :
    ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).challSim.eval (fun _ => A) ()) =
      CryptoGames.SM.Thm1.challSim (2 + 1) qep A := by
  dsimp only [fig8RedsInst]; rw [compileSmAtomic_eval ℓ Pt C Dh encPt encT idOf lam hℓ]
  exact challSimProg_eval q (2 + 1) qep rfl _ q hqA (Nat.le_refl q)

theorem fig8RedsInst_privRedB_eval (i : ℕ) (A : FAdv ℓ Pt) (hqA : MakesAtMostQueries A q) :
    (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).privRedB i).eval (fun _ => A) ()) =
      CryptoGames.SM.ThmB.privRedB (2 + 1) qep i (lBlank ℓ) A := by
  dsimp only [fig8RedsInst]; rw [compileSmAtomic_eval ℓ Pt C Dh encPt encT idOf lam hℓ]
  exact privRedBProg_eval q (2 + 1) qep i rfl _ q hqA (Nat.le_refl q)

theorem fig8RedsInst_redCKAAuth_coinSimEquiv (tL : Option ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL).eval (fun _ => A) ())
      ((redCKAAuthBucketProg (q + 1) B0 1 qep maxForwardJumps tL :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FCkaIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compileCkaAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem fig8RedsInst_redCKAPriv_coinSimEquiv (tL : Option ℕ) (i : ℕ)
    (A : FSchAdv ℓ Pt) (hqA : MakesAtMostQueries A q) :
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL i).eval (fun _ => A) ())
      (redCKAPriv (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))) lam 1 qep tL i A) := by
  dsimp only [fig8RedsInst]
  rw [← redCKAPrivProg_eval_atomic Dh encPt C ℓ encT idOf lam qep q tL i A hqA]
  exact compileCkaAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ _ _ A

theorem fig8RedsInst_redCKAPrivU_coinSimEquiv (tL : Option ℕ) (i : ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (ckaTargetIface ℓ Pt).fwdU
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL i).eval (fun _ => A) ())
      ((redCKAPrivUProg (q + 1) B0 1 qep maxForwardJumps tL i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FCkaIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compileCkaAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem fig8RedsInst_redPRNGPriv_prog_coinSimEquiv (tL : Option ℕ) (i : ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (prngTargetIface ℓ Pt).fwdU
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL i).eval (fun _ => A) ())
      ((redPRNGPrivProg (q + 1) B0 1 qep maxForwardJumps tL i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FPrngIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compilePrngAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem fig8RedsInst_redFSPriv_coinSimEquiv (i : ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (fsaeadHeaderIface ℓ Pt).fwdU
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i).eval (fun _ => A) ())
      ((redFSPrivUniProg (q + 1) B0 1 qep maxForwardJumps i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FFsIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compileFsAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem fig8RedsInst_redFSPrivCoin_coinSimEquiv (i : ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CoinSimEquiv (fsaeadHeaderIface ℓ Pt).fwdU
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i).eval (fun _ => A) ())
      ((redFSPrivUniCoinProg (q + 1) B0 1 qep maxForwardJumps i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FFsIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compileFsAtomic_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem fig8RedsInst_redFSPriv_querySubsumes (i : ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    QuerySubsumes
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i).eval (fun _ => A) ())
      ((redFSPrivUniProg (q + 1) B0 1 qep maxForwardJumps i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FFsIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compileFsAtomic_querySubsumes ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

theorem fig8RedsInst_redFSPrivCoin_querySubsumes (i : ℕ) (A : FSchAdv ℓ Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    QuerySubsumes
      (((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i).eval (fun _ => A) ())
      ((redFSPrivUniCoinProg (q + 1) B0 1 qep maxForwardJumps i :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (FFsIf ℓ Pt) _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) := by
  intro B0; dsimp only [fig8RedsInst]
  exact compileFsAtomic_querySubsumes ℓ Pt C Dh encPt encT idOf lam hℓ B0 _ A

end ConcreteInstEval

end Computational.Proofs.SessionCostedFig8.BundlesEval
