/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Clamped Init, Static Certs, & Unified State/Response Invariants (`ActiveStateBounds`)

Untrusted, proof-side only (`std3` axioms only). Establishes the structural state and response
invariants for the two native `pqAtomicOps` HNDL reductions:
1. O(1)-clamped `KemIndCca` init (`hndlKemCcaClampedInitC`, `hndlKemCcaClampedRed`) & static
   query-tag / literal-width certificates (§1).
2. `KeyIndQuery` byte lengths & oracle-answer byte bounds (§2).
3. Unified `HndlStateInv`, `HndlRespInv`, & `HndlRespHonest` invariants & bit-length bounds (§3).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface PB Ty Var
  drKeyT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec bits)
open _root_.SignalPqxdh (Bytes KeyIndQuery PreKeyBundleInput QueryBudget Setup
  keyIndSpec kyberCtLen kyberPkLen primSpec)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Hndl (hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget
  hndlKeyIndAnsBound hndlKeyIndAnsBudget kemCcaSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len
  encode_option_none_len encode_option_some_len encode_uint32_session_len
  hkdfDerive96_byte_lens sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (compKSB)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonWidths tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_registerKey_len_le keyIndGame_roQuery_len_le preKeyBundle_bytes_encode_len_ge)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay ptagLay)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqHkdfPrfWireSecW pqKemCcaWireSecW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest KemCcaInHonest
  hkdfPrfOracle kemCcaOracle pqHkdfPrfIface pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (HndlHkdfPrfQueryTag HndlKemCcaQueryTag
  hndlHkdfPrfNativeAns hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt acceptCoreC activeMDh activeMId
  activeMOn activeMOpk activeMRecv activeMSend activeMSpk bindV canonAuthPTagTightB
  canonChalTagB compConstsLe compQueriesInB corruptIKArm eEmptyPb eFinVal ePbLen
  exprConstsLe genChalSlotsC genNormalSlotsC genOPKArm genSpkArm hkdfPrfDecPlug
  hkdfPrfInitPlug hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfInitC hndlKemCcaActiveRed
  hndlKemCcaActiveRed_constsLe hndlKemCcaActiveRed_handle_ksb hndlKemCcaActiveRed_opsB
  hndlKemCcaHandleC hndlKemCcaInitC hndlMaxConst hndlStateT hv initPrinArm initiateCoreC
  kemCcaDecPlug kemCcaInitPlug kemChalInT kemSlotT letV mkState partnerKeysT pqOp
  prfCacheEntryT registerKeyArm revealDhSecretsArm revealSessionKeyArm revealSpkSkArm
  roQueryArm sampBool sampBytes32 sampDRKey96 sampIndex spkEntryT testSessionArm wkV)

/-! ## §1. O(1)-Clamped `KemIndCca` Init & Static Certificates -/

section ClampedAndStatic

/-- O(1)-clamped `init` phase for `hndlKemCcaClampedRed`: checks `(1568, 1568, 32)` byte lengths
via `ePbLen` (13 RAM steps independent of `nIO`); replaces any out-of-range wire input with
`([], [], [])`, while remaining observationally identical on every `KemCcaInHonest` input. -/
@[expose] def hndlKemCcaClampedInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqKemCcaIface [kemChalInT] (.prod .unit (hndlStateT S)) :=
  let chal : Var [kemChalInT] kemChalInT := .zero
  letV (.ite (.and (.eqN (ePbLen 1568 (.fst (hv chal))) (.nat kyberPkLen))
             (.and (.eqN (ePbLen 1568 (.fst (.snd (hv chal)))) (.nat kyberCtLen))
                   (.eqN (ePbLen 32 (.snd (.snd (hv chal)))) (.nat 32))))
         (hv chal)
         (.pair (eEmptyPb 1568) (.pair (eEmptyPb 1568) (eEmptyPb 32)))) fun safeChal =>
  bindV sampBool fun secb =>
  bindV (sampIndex (max (activeMSpk S b) 1)) fun bStar =>
  bindV (sampIndex (max (activeMSend S b) 1)) fun sStar =>
  let st0 := mkState (S := S) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    (hv secb) (hv bStar) (hv sStar) (hv safeChal)
    (.nat 0) (.nat 0) (.nat 0) (.nat 0) (.nat (hndlKemDecQueryBudget S b)) .nil
  .ret (.pair .unit st0)

/-- O(1)-clamped `KemIndCca` active reduction (identical `σ`, `handle`, `finish` to
`hndlKemCcaActiveRed`). -/
@[expose] def hndlKemCcaClampedRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqKemCcaIface (keyIndSpec S) (pqKeyIndCodec S)
      kemChalInT .unit .bool .bool where
  σ := hndlStateT S
  init := hndlKemCcaClampedInitC S b
  handle := hndlKemCcaHandleC S b roMode allowRevealDh
  finish := hndlFinishC S b hybridCheck

/-- Exact `CostedReduction.eval` identity on every `KemCcaInHonest x`. -/
theorem eval_hndlKemCcaClampedRed_eq_of_honest (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    {x : Bytes × Bytes × Bytes} (hx : KemCcaInHonest x) :
    (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval Adv x =
      (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).eval Adv x := by
  obtain ⟨hPk, hCt, hSs⟩ := hx
  have hInit : (hndlKemCcaClampedInitC S b).eval (.cons x .nil) = (hndlKemCcaInitC S b).eval (.cons x .nil) := by
    unfold hndlKemCcaClampedInitC hndlKemCcaInitC letV
    simp only [Comp.eval, pure_bind, Expr.eval, ePbLen, pqOp, hv, HExt.wk, Env.get,
      pqAtomicOps, AtomicPureOp.eval, hPk, hCt, hSs, decide_true, Bool.and_self, ↓reduceIte]; rfl
  unfold CostedReduction.eval CostedReduction.impl
  change ((hndlKemCcaClampedInitC S b).eval (.cons x .nil) >>= _) = ((hndlKemCcaInitC S b).eval (.cons x .nil) >>= _)
  rw [hInit]; rfl

theorem hndlKemCcaClampedRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck) = true := by
  have h := hndlKemCcaActiveRed_opsB S b roMode allowRevealDh hybridCheck
  simp only [redOpsB, hndlKemCcaActiveRed, hndlKemCcaClampedRed, Bool.and_eq_true] at h ⊢
  exact ⟨by as_aux_lemma => kernel_rfl, h.2.1, h.2.2⟩

theorem hndlKemCcaClampedRed_init_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨110, 1800, 4, 0, 12000⟩
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).init = true := by
  as_aux_lemma => kernel_rfl

theorem hndlKemCcaClampedRed_handle_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨11500, 200000, 32, 75, 860000⟩
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).handle = true :=
  hndlKemCcaActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck

theorem hndlKemCcaClampedRed_constsLe (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck
    compConstsLe (hndlMaxConst S b) R.init ∧
    compConstsLe (hndlMaxConst S b) R.handle ∧
    compConstsLe (hndlMaxConst S b) R.finish := by
  have h := hndlKemCcaActiveRed_constsLe S b roMode allowRevealDh hybridCheck
  refine ⟨?_, h.2.1, h.2.2⟩
  have hle : 0 ≤ hndlMaxConst S b ∧ 32 ≤ hndlMaxConst S b ∧ kyberPkLen ≤ hndlMaxConst S b ∧
      kyberCtLen ≤ hndlMaxConst S b ∧ hndlKemDecQueryBudget S b ≤ hndlMaxConst S b := by
    simp only [hndlMaxConst, activeMOn, hndlKemDecQueryBudget, kyberPkLen, kyberCtLen]; omega
  simp only [hndlKemCcaClampedRed, hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex,
    hv, ePbLen, eEmptyPb, pqOp, mkState, compConstsLe, exprConstsLe, hle, and_self]

/-! ### 1.1. `HndlKemCcaQueryTag tightWidths` & `HndlHkdfPrfQueryTag tightWidths` Certificates -/

private theorem canonAuthPTag_of_B (t : _root_.ReductionDsl.PTag)
    (h : canonAuthPTagTightB (.inl t) = true) :
    CanonAuthPTag tightWidths (.inl t) := by
  cases t <;> simp [canonAuthPTagTightB, CanonAuthPTag] at h ⊢ <;> exact h

private theorem queriesIn_of_compQueriesInB_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (U : I.Tag → Prop) (u : I.Tag → Bool)
    (hu : ∀ g, u g = true → U g) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) (h : compQueriesInB u cm = true) : QueriesIn U cm := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g _ => exact hu g h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesInB, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem compQueriesInB_rename_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (u : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compQueriesInB u (compRename ξ c) = compQueriesInB u c := by
  induction c <;> intro Δ ξ <;> simp only [compRename, compQueriesInB, *]

private theorem compQueriesInB_dispatchKeyIndQ_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (u : I.Tag → Bool) (S : Setup) {Γ : List (Ty pqAtomicSig)}
    {R : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (h1 : compQueriesInB u a1 = true) (h2 : compQueriesInB u a2 = true)
    (h3 : compQueriesInB u a3 = true) (h4 : compQueriesInB u a4 = true)
    (h5 : compQueriesInB u a5 = true) (h6 : compQueriesInB u a6 = true)
    (h7 : compQueriesInB u a7 = true) (h8 : compQueriesInB u a8 = true)
    (h9 : compQueriesInB u a9 = true) (h10 : compQueriesInB u a10 = true)
    (h11 : compQueriesInB u a11 = true) (h12 : compQueriesInB u a12 = true)
    (h13 : compQueriesInB u a13 = true) (h14 : compQueriesInB u a14 = true) :
    compQueriesInB u (dispatchKeyIndQ (R := R) S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp only [dispatchKeyIndQ, compQueriesInB, compQueriesInB_rename_loc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, Bool.and_self]

private theorem qb_shared {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compQueriesInB (canonChalTagB C) (initPrinArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (corruptIKArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (genOPKArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (testSessionArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (roQueryArm (C := C) S roMode) = true ∧
    compQueriesInB (canonChalTagB C) (revealDhSecretsArm (C := C) S b allowRevealDh) = true ∧
    compQueriesInB (canonChalTagB C) (revealSessionKeyArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (registerKeyArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (revealSpkSkArm (C := C) S b) = true ∧
    compQueriesInB (canonChalTagB C) (hndlFinishC (C := C) S b hybridCheck) = true :=
  ⟨by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl,
   by cases roMode <;> as_aux_lemma => kernel_rfl,
   by cases allowRevealDh <;> as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl,
   by cases hybridCheck <;> as_aux_lemma => kernel_rfl⟩

private abbrev InitPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ _root_.ReductionDsl.bundleT → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))

private abbrev DecPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ _root_.ReductionDsl.hdrT → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))

private abbrev initOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : InitPlugT C S) :=
  initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q)))) (fun q => .fst q) (fun q => .snd (.snd q)) p

private abbrev initNoOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : InitPlugT C S) :=
  initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q))))) (fun q => .fst q) (fun q => .snd (.snd q)) p

private abbrev accOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : DecPlugT C S) :=
  acceptCoreC S b true
    (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) p

private abbrev accNoOpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : DecPlugT C S) :=
  acceptCoreC S b false
    (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q))) p

private theorem qb_cca (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB kemCcaOracle) (hndlKemCcaClampedInitC S b) = true ∧
    compQueriesInB (canonChalTagB kemCcaOracle) (genSpkArm S b true) = true ∧
    compQueriesInB (canonChalTagB kemCcaOracle) (initOpkArm S b (kemCcaInitPlug S b)) = true ∧
    compQueriesInB (canonChalTagB kemCcaOracle) (initNoOpkArm S b (kemCcaInitPlug S b)) = true ∧
    compQueriesInB (canonChalTagB kemCcaOracle) (accOpkArm S b (kemCcaDecPlug S b)) = true ∧
    compQueriesInB (canonChalTagB kemCcaOracle) (accNoOpkArm S b (kemCcaDecPlug S b)) = true :=
  ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem qb_prf (S : Setup) (b : QueryBudget) :
    compQueriesInB (canonChalTagB hkdfPrfOracle) (hndlHkdfPrfInitC S b) = true ∧
    compQueriesInB (canonChalTagB hkdfPrfOracle) (genSpkArm S b false) = true ∧
    compQueriesInB (canonChalTagB hkdfPrfOracle) (initOpkArm S b (hkdfPrfInitPlug S b)) = true ∧
    compQueriesInB (canonChalTagB hkdfPrfOracle) (initNoOpkArm S b (hkdfPrfInitPlug S b)) = true ∧
    compQueriesInB (canonChalTagB hkdfPrfOracle) (accOpkArm S b (hkdfPrfDecPlug S b)) = true ∧
    compQueriesInB (canonChalTagB hkdfPrfOracle) (accNoOpkArm S b (hkdfPrfDecPlug S b)) = true :=
  ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
   by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩

private theorem redQueriesIn_hndl_generic {C : ChallengerOracle} {rIn : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh hybridCheck embedChal : Bool)
    (U : (pqAuthChalIface C).Tag → Prop)
    (hTag : ∀ g, canonChalTagB C g = true → U g)
    {initC initPlug decPlug}
    (hQ : compQueriesInB (canonChalTagB C) initC = true ∧
      compQueriesInB (canonChalTagB C) (genSpkArm (C := C) S b embedChal) = true ∧
      compQueriesInB (canonChalTagB C) (initOpkArm (C := C) S b initPlug) = true ∧
      compQueriesInB (canonChalTagB C) (initNoOpkArm (C := C) S b initPlug) = true ∧
      compQueriesInB (canonChalTagB C) (accOpkArm (C := C) S b decPlug) = true ∧
      compQueriesInB (canonChalTagB C) (accNoOpkArm (C := C) S b decPlug) = true) :
    RedQueriesIn U
      ({ σ := hndlStateT S, init := initC,
         handle := dispatchKeyIndQ S (.var (.succ .zero))
           (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b embedChal) (genOPKArm S b)
           (initOpkArm S b initPlug) (initNoOpkArm S b initPlug)
           (accOpkArm S b decPlug) (accNoOpkArm S b decPlug)
           (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
           (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b),
         finish := hndlFinishC S b hybridCheck :
         CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool }) := by
  obtain ⟨s0, s1, s3, s8, s9, s10, s11, s12, s13, sf⟩ := qb_shared (C := C) S b roMode allowRevealDh hybridCheck
  obtain ⟨hI, c2, c4, c5, c6, c7⟩ := hQ
  exact ⟨queriesIn_of_compQueriesInB_loc _ _ hTag _ hI,
    queriesIn_of_compQueriesInB_loc _ _ hTag _
      (compQueriesInB_dispatchKeyIndQ_loc _ S s0 s1 c2 s3 c4 c5 c6 c7 s8 s9 s10 s11 s12 s13),
    queriesIn_of_compQueriesInB_loc _ _ hTag _ sf⟩

theorem hndlKemCcaClampedRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck) :=
  redQueriesIn_hndl_generic (rIn := kemChalInT) S b roMode allowRevealDh hybridCheck true _
    (fun g h => by rcases g with (t | _) | ⟨⟩; exact canonAuthPTag_of_B t h; simp [canonChalTagB, canonAuthPTagTightB] at h; trivial)
    (qb_cca S b)

theorem hndlHkdfPrfActiveRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck) :=
  redQueriesIn_hndl_generic (rIn := .unit) S b roMode allowRevealDh hybridCheck false _
    (fun g h => by rcases g with (t | _) | _; exact canonAuthPTag_of_B t h; simp [canonChalTagB, canonAuthPTagTightB] at h; trivial)
    (qb_prf S b)

/-! ### 1.2. Literal Wide-Bit Bounds (`bits_hndlMaxConst_le_194`) -/

theorem bits_hndlMaxConst_le_194 (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192) :
    bits (hndlMaxConst S b) ≤ 194 := by
  have hle : hndlMaxConst S b ≤ 2 ^ 193 := by simp only [hndlMaxConst, activeMOn]; omega
  exact (bits_mono hle).trans (by decide)

end ClampedAndStatic

/-! ## §2. Wire-Query Lengths & Oracle-Answer Byte Bounds -/

section WidthAndWireLengths

/-- All `Bytes` fields inside a wire-bounded `KeyIndQuery` have length `≤ n / 9`. -/
@[expose] def KeyIndQBytesLe {S : Setup} (B : ℕ) : KeyIndQuery S → Prop
  | .initiateOPK _ _ bu | .initiateNoOPK _ _ bu =>
      bu.ikB.length ≤ B ∧ bu.spkB.length ≤ B ∧ bu.spkSig.length ≤ B ∧
      bu.pqspkB.length ≤ B ∧ bu.pqspkSig.length ≤ B ∧
      (∀ p, bu.opkB? = some p → p.2.length ≤ B)
  | .acceptOPK _ _ _ hdr | .acceptNoOPK _ _ _ hdr =>
      hdr.ikAPk.length ≤ B ∧ hdr.ekAPk.length ≤ B ∧ hdr.kemCt.length ≤ B
  | .roQuery sec => sec.length ≤ B
  | .registerKey sk => sk.length ≤ B
  | _ => True

private theorem preKeyBundle_opk_len_le (bu : PreKeyBundleInput) {p : UInt32 × Bytes}
    (hp : bu.opkB? = some p) : 9 * p.2.length + 1 ≤ (BitCodec.encode bu).length := by
  change _ ≤ (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
    BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
    BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
  rw [hp]
  have hOp : (BitCodec.encode (some p : Option (UInt32 × Bytes))).length =
      1 + (BitCodec.encode p.1).length + (BitCodec.encode p.2).length := by
    rw [encode_option_some_len, encode_prod_length]; omega
  simp only [List.length_append, hOp, bytes_encode_length]; omega

private theorem handshakeHdr_bytes_len_ge (hdr : _root_.SignalPqxdh.HandshakeHdr) :
    9 * (hdr.ikAPk.length + hdr.ekAPk.length + hdr.kemCt.length) + 3 ≤
      (BitCodec.encode hdr).length := by
  change _ ≤ (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++ BitCodec.encode hdr.spkId ++
    BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++ BitCodec.encode hdr.kemCt).length
  simp only [List.length_append, bytes_encode_length]; omega

private theorem bundle_bytes_le_of_enc {n : ℕ} (bu : PreKeyBundleInput)
    (hb : (BitCodec.encode bu).length ≤ n) :
    bu.ikB.length ≤ n / 9 ∧ bu.spkB.length ≤ n / 9 ∧ bu.spkSig.length ≤ n / 9 ∧
    bu.pqspkB.length ≤ n / 9 ∧ bu.pqspkSig.length ≤ n / 9 ∧
    (∀ p, bu.opkB? = some p → p.2.length ≤ n / 9) := by
  have hg := preKeyBundle_bytes_encode_len_ge bu
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    fun p hp => by have := preKeyBundle_opk_len_le bu hp; omega⟩

theorem keyIndQ_bytes_le_of_encQ_le {S : Setup} {n : ℕ} {q : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ q).length ≤ n) : KeyIndQBytesLe (n / 9) q := by
  cases q with
  | initiateOPK u i bu | initiateNoOPK u i bu =>
      refine bundle_bytes_le_of_enc bu ?_
      change (_ ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode bu).length ≤ n at hq
      simp only [List.length_append] at hq; omega
  | acceptOPK k j o hdr | acceptNoOPK k j o hdr =>
      change (_ ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++ BitCodec.encode hdr).length ≤ n at hq
      simp only [List.length_append] at hq
      have hg := handshakeHdr_bytes_len_ge hdr
      exact ⟨by omega, by omega, by omega⟩
  | roQuery sec => exact keyIndGame_roQuery_len_le hq
  | registerKey sk => exact keyIndGame_registerKey_len_le hq
  | _ => trivial

/-- Every `Bytes` payload in a `PB m` value whose `sEnc` encoding is `≤ 2 ^ 17` has length `≤ 14563`. -/
theorem bytes_len_le_14563_of_sEnc {m : ℕ+} {bs : Bytes}
    (h : (sEnc (S := pqAtomicSig) (.pbytes m) bs).length ≤ keyIndAnsCap) :
    bs.length ≤ 14563 := by
  rw [sEnc_pbytes_length m bs] at h
  change 9 * bs.length + 1 ≤ 2 ^ 17 at h
  omega

abbrev ptagByteBound (B : ℕ) : (t : _root_.ReductionDsl.PTag) → (t.cod : Ty pqAtomicSig).denote → Prop
  | .x25519, y | .x25519Base, y | .pow8, y | .sigPkGen, y | .sigSign _, y => y.length ≤ B
  | .kemKeyGen, (pk, sk) => pk.length ≤ B ∧ sk.length ≤ B
  | .kemEncaps, none => True
  | .kemEncaps, some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B
  | .kemDecaps, none => True
  | .kemDecaps, some ss => ss.length ≤ B
  | .hkdfDerive96 _, (r, c, p) => r.length ≤ B ∧ c.length ≤ B ∧ p.length ≤ B
  | _, _ => True

/-- Extracted byte-length upper bounds from `hndlKemCcaNativeAns keyIndAnsCap`. -/
@[expose] def KemCcaAnsByteBound (B : ℕ) :
    (g : pqKemCcaIface.Tag) → (pqKemCcaIface.cod g).denote → Prop
  | .inl (.inl t), y => ptagByteBound B t y
  | .inr (), none => True
  | .inr (), some ss => ss.length ≤ B
  | _, _ => True

/-- Extracted byte-length upper bounds from `hndlHkdfPrfNativeAns keyIndAnsCap`. -/
@[expose] def HkdfPrfAnsByteBound (B : ℕ) :
    (g : pqHkdfPrfIface.Tag) → (pqHkdfPrfIface.cod g).denote → Prop
  | .inl (.inl t), y => ptagByteBound B t y
  | .inr _, (r, c, p) => r.length ≤ B ∧ c.length ≤ B ∧ p.length ≤ B
  | _, _ => True

private theorem layEnc_pb (m : ℕ+) (bs : Bytes) :
    layEnc (S := pqAtomicSig) sEnc (pbLay m) bs = sEnc (S := pqAtomicSig) (.pbytes m) bs := by
  unfold pbLay; rw [layEnc]

private theorem layEnc_opt_some {t : Ty pqAtomicSig} (L : Lay t) (x : t.denote) :
    layEnc (S := pqAtomicSig) sEnc (.opt L) (some x) = true :: layEnc sEnc L x := by rw [layEnc]

private theorem layEnc_prod {t₁ t₂ : Ty pqAtomicSig} (L₁ : Lay t₁) (L₂ : Lay t₂)
    (x : t₁.denote) (y : t₂.denote) :
    layEnc (S := pqAtomicSig) sEnc (.prod L₁ L₂) (x, y) = layEnc sEnc L₁ x ++ layEnc sEnc L₂ y := by
  rw [layEnc]

private theorem opt_pb32_len_of_lay {ss : Bytes}
    (h : (layEnc (S := pqAtomicSig) sEnc (pbLay 32).opt (some ss)).length ≤ 2 ^ 17) :
    ss.length ≤ 14563 := by
  rw [layEnc_opt_some, layEnc_pb, List.length_cons, sEnc_pbytes_length] at h; omega

private theorem drKey_len_of_lay {r c p : Bytes}
    (h : (layEnc (S := pqAtomicSig) sEnc ((pbLay 32).prod ((pbLay 32).prod (pbLay 32))) (r, c, p)).length ≤ 2 ^ 17) :
    r.length ≤ 14563 ∧ c.length ≤ 14563 ∧ p.length ≤ 14563 := by
  rw [layEnc_prod, layEnc_prod, layEnc_pb, layEnc_pb, layEnc_pb,
    List.length_append, List.length_append, sEnc_pbytes_length, sEnc_pbytes_length, sEnc_pbytes_length] at h
  exact ⟨by omega, by omega, by omega⟩

private theorem authPTag_byteBound_of_lay (t : _root_.ReductionDsl.PTag)
    {y : ((pqAuthChalIface kemCcaOracle).cod (.inl (.inl t))).denote}
    (h : (layEnc (S := pqAtomicSig) sEnc (authPTagLay (.inl t)) y).length ≤ keyIndAnsCap) :
    KemCcaAnsByteBound 14563 (.inl (.inl t)) y := by
  cases t with
  | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ =>
      simp only [authPTagLay, ptagLay, layEnc_pb] at h
      exact bytes_len_le_14563_of_sEnc h
  | isCanonical | sigVerify _ => trivial
  | kemKeyGen =>
      rcases y with ⟨pk, sk⟩
      dsimp only [authPTagLay, ptagLay, keyIndAnsCap] at h
      rw [layEnc_prod, layEnc_pb, layEnc_pb, List.length_append, sEnc_pbytes_length, sEnc_pbytes_length] at h
      exact ⟨by omega, by omega⟩
  | kemEncaps =>
      rcases y with _ | ⟨ss, ct⟩
      · trivial
      · dsimp only [authPTagLay, ptagLay, keyIndAnsCap] at h
        rw [layEnc_opt_some, layEnc_prod, layEnc_pb, layEnc_pb, List.length_cons, List.length_append,
          sEnc_pbytes_length, sEnc_pbytes_length] at h
        exact ⟨by omega, by omega⟩
  | kemDecaps =>
      rcases y with _ | ss
      · trivial
      · exact opt_pb32_len_of_lay h
  | hkdfDerive96 _ =>
      rcases y with ⟨r, c, p⟩
      exact drKey_len_of_lay h

theorem kemCcaAnsByteBound_of_native {g : pqKemCcaIface.Tag} {x : (pqKemCcaIface.dom g).denote}
    {y : (pqKemCcaIface.cod g).denote} (h : hndlKemCcaNativeAns keyIndAnsCap g x y) :
    KemCcaAnsByteBound 14563 g y := by
  rcases g with (t | fm) | ⟨⟩
  · exact authPTag_byteBound_of_lay t h
  · trivial
  · rcases y with _ | ss
    · trivial
    · exact opt_pb32_len_of_lay h

theorem hkdfPrfAnsByteBound_of_native {g : pqHkdfPrfIface.Tag} {x : (pqHkdfPrfIface.dom g).denote}
    {y : (pqHkdfPrfIface.cod g).denote} (h : hndlHkdfPrfNativeAns keyIndAnsCap g x y) :
    HkdfPrfAnsByteBound 14563 g y := by
  rcases g with (t | _) | tagC
  · exact authPTag_byteBound_of_lay t h
  · trivial
  · rcases y with ⟨_, _, _⟩; cases tagC <;> exact drKey_len_of_lay h

/-- Honest wire-answer predicate lifted onto `pqKemCcaIface` (`AnsPred`). -/
@[expose] def hndlKemCcaHonestAns : AnsPred pqKemCcaIface
  | .inl (.inl .x25519), _, y | .inl (.inl .x25519Base), _, y
  | .inl (.inl .pow8), _, y | .inl (.inl .sigPkGen), _, y => y.length = 32
  | .inl (.inl (.sigSign _)), _, y => y.length = 64
  | .inl (.inl .kemKeyGen), _, (pk, sk) => pk.length = kyberPkLen ∧ sk.length = 3168
  | .inl (.inl .kemEncaps), _, none => True
  | .inl (.inl .kemEncaps), _, some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen
  | .inl (.inl .kemDecaps), _, none => True
  | .inl (.inl .kemDecaps), _, some ss => ss.length = 32
  | .inl (.inl (.hkdfDerive96 _)), _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
  | .inr (), _, none => True
  | .inr (), _, some ss => ss.length = 32
  | _, _, _ => True

/-- Honest wire-answer predicate lifted onto `pqHkdfPrfIface` (`AnsPred`). -/
@[expose] def hndlHkdfPrfHonestAns : AnsPred pqHkdfPrfIface
  | .inl (.inl .x25519), _, y | .inl (.inl .x25519Base), _, y
  | .inl (.inl .pow8), _, y | .inl (.inl .sigPkGen), _, y => y.length = 32
  | .inl (.inl (.sigSign _)), _, y => y.length = 64
  | .inl (.inl .kemKeyGen), _, (pk, sk) => pk.length = kyberPkLen ∧ sk.length = 3168
  | .inl (.inl .kemEncaps), _, none => True
  | .inl (.inl .kemEncaps), _, some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen
  | .inl (.inl .kemDecaps), _, none => True
  | .inl (.inl .kemDecaps), _, some ss => ss.length = 32
  | .inl (.inl (.hkdfDerive96 _)), _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
  | .inr _, _, (r, c, p) => r.length = 32 ∧ c.length = 32 ∧ p.length = 32
  | _, _, _ => True

private theorem primAnsHonest_to_kemCcaHonest {W : CanonWidths} {w : ℕ} (hw0 : 0 < w)
    (t : _root_.ReductionDsl.PTag) (x : (pqKemCcaIface.dom (.inl (.inl t))).denote) :
    let ws := (pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ (a' : (primSpec + kemCcaSpec).Range (ws.wireIso.toQ ⟨.inl (.inl t), x⟩)),
      KemCcaAnsHonest (ws.wireIso.toQ ⟨.inl (.inl t), x⟩) a' →
      hndlKemCcaHonestAns (.inl (.inl t)) x (ws.wireIso.ansBack ⟨.inl (.inl t), x⟩ a') := by
  intro ws; let _ := ws.domCodec; let _ := ws.pairCodec; intro a' hH
  rcases hH with ⟨P, hP, _, ha⟩
  have hPure {α : Type} {a b : α} (h : a ∈ support (pure b : ProbComp α)) : a = b := by
    rw [support_pure] at h; exact h
  cases t with
  | x25519 => rcases x with ⟨sk, pk⟩; obtain rfl := hPure ha; exact hP.x25519_len sk pk
  | x25519Base => obtain rfl := hPure ha; exact hP.x25519Base_len x
  | pow8 => obtain rfl := hPure ha; exact hP.pow8_len x
  | sigPkGen => obtain rfl := hPure ha; rw [hP.sigPkGen_eq_x25519Base]; exact hP.x25519Base_len x
  | sigSign _ => rcases x with ⟨sk, msg, rnd⟩; obtain rfl := hPure ha; exact sigSign_byte_len hP sk msg rnd
  | kemKeyGen => obtain rfl := hPure ha; exact hP.kemKeyGen_valid x
  | kemEncaps =>
      rcases x with ⟨pk, r⟩; obtain rfl := hPure ha
      cases hE : P.kemEncaps pk r with
      | none => trivial
      | some p => exact hP.kemEncaps_len pk r p.1 p.2 hE
  | kemDecaps =>
      rcases x with ⟨sk, ct⟩; obtain rfl := hPure ha
      cases hD : P.kemDecaps sk ct with
      | none => trivial
      | some ss => exact hP.kemDecaps_len sk ct ss hD
  | hkdfDerive96 _ => obtain rfl := hPure ha; exact hkdfDerive96_byte_lens hP x
  | isCanonical | sigVerify _ => trivial

theorem kemCcaAnsHonest_to_hndlKemCcaHonestAns {W : CanonWidths} {w : ℕ} (hw0 : 0 < w) :
    let ws := (pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + kemCcaSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      KemCcaAnsHonest (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlKemCcaHonestAns g x (ws.wireIso.ansBack ⟨g, x⟩ a') := by
  intro ws
  let _ := ws.domCodec; let _ := ws.pairCodec
  intro g x a' hH
  rcases g with (t | fm) | ⟨⟩
  · exact primAnsHonest_to_kemCcaHonest hw0 t x a' hH
  · trivial
  · cases a' with | none => trivial | some _ => exact hH

theorem hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns {W : CanonWidths} {w : ℕ} (hw0 : 0 < w) :
    let ws := (pqHkdfPrfWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + hkdfPrfSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      HkdfPrfAnsHonest (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlHkdfPrfHonestAns g x (ws.wireIso.ansBack ⟨g, x⟩ a') := by
  intro ws
  let _ := ws.domCodec; let _ := ws.pairCodec
  intro g x a' hH
  rcases g with (t | fm) | c
  · have h' := primAnsHonest_to_kemCcaHonest (W := W) hw0 t x a' hH
    cases t <;> first | exact h' | (cases a' <;> exact h')
  · trivial
  · cases c <;> exact hH

end WidthAndWireLengths

/-! ## §3. Unified State & Response Invariants (`HndlStateInv`, `HndlRespInv`, `HndlRespHonest`) -/

section StateAndRespInv

/-- Projection helpers on decoded `(hndlStateT S).denote`. -/
@[expose] def vPrins {S : Setup} (st : (hndlStateT S).denote) := st.1.1.1
@[expose] def vSpks {S : Setup} (st : (hndlStateT S).denote) := st.1.1.2.1
@[expose] def vOpks {S : Setup} (st : (hndlStateT S).denote) := st.1.1.2.2.1
@[expose] def vAdv {S : Setup} (st : (hndlStateT S).denote) := st.1.1.2.2.2
@[expose] def vInitSess {S : Setup} (st : (hndlStateT S).denote) := st.1.2.1
@[expose] def vRespSess {S : Setup} (st : (hndlStateT S).denote) := st.1.2.2
@[expose] def vUsedOpk {S : Setup} (st : (hndlStateT S).denote) := st.2.1.1
@[expose] def vUsedNoOpk {S : Setup} (st : (hndlStateT S).denote) := st.2.1.2.1
@[expose] def vSeenTriples {S : Setup} (st : (hndlStateT S).denote) := st.2.1.2.2
@[expose] def vSecb {S : Setup} (st : (hndlStateT S).denote) := st.2.2.1
@[expose] def vBStar {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.1
@[expose] def vSStar {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.1
@[expose] def vChalIn {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.1
@[expose] def vOnCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.1
@[expose] def vSpkCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.1
@[expose] def vSendCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.2.1
@[expose] def vRecvCnt {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.2.2.1
@[expose] def vRemChal {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.1.2.2.2.2
@[expose] def vPrfCache {S : Setup} (st : (hndlStateT S).denote) := st.2.2.2.2.2.2.2

/-- Byte-length bound on every `Bytes` inside a `drKeyT.denote`. -/
@[expose] def DrKeyLenLe (B : ℕ) (dk : (drKeyT : Ty pqAtomicSig).denote) : Prop :=
  dk.1.length ≤ B ∧ dk.2.1.length ≤ B ∧ dk.2.2.length ≤ B

/-- Byte-length bound on every `Bytes` inside a `partnerKeysT.denote`. -/
@[expose] def PartnerKeysLenLe (B : ℕ) (pk : (partnerKeysT : Ty pqAtomicSig).denote) : Prop :=
  pk.1.length ≤ B ∧ pk.2.1.length ≤ B ∧ pk.2.2.1.length ≤ B ∧
  (∀ x, pk.2.2.2.1 = some x → x.length ≤ B) ∧
  pk.2.2.2.2.1.length ≤ B ∧ pk.2.2.2.2.2.1.length ≤ B ∧ pk.2.2.2.2.2.2.length ≤ B

/-- Unified structural invariant on `(hndlStateT S).denote`, parameterized by `maxChal`
and byte cap `B`. -/
structure HndlStateInv (S : Setup) (b : QueryBudget) (maxChal B : ℕ)
    (st : (hndlStateT S).denote) : Prop where
  onLe : vOnCnt st ≤ activeMOn S b
  spkLe : vSpkCnt st ≤ activeMSpk S b
  sendLe : vSendCnt st ≤ activeMSend S b
  recvLe : vRecvCnt st ≤ activeMRecv S b
  remLe : vRemChal st ≤ maxChal
  bStarLe : vBStar st ≤ activeMSpk S b
  sStarLe : vSStar st ≤ activeMSend S b
  prinsLen : (vPrins st).length ≤ activeMId S b
  spksLen : (vSpks st).length ≤ vSpkCnt st
  opksLen : (vOpks st).length ≤ activeMOpk S b
  advLen : (vAdv st).length ≤ vOnCnt st
  initLen : (vInitSess st).length ≤ vSendCnt st
  respLen : (vRespSess st).length ≤ vRecvCnt st
  uOpkLen : (vUsedOpk st).length ≤ vRecvCnt st
  uNoOpkLen : (vUsedNoOpk st).length ≤ vRecvCnt st
  seenLen : (vSeenTriples st).length ≤ vRecvCnt st
  prfLen : (vPrfCache st).length ≤ vSendCnt st + vRecvCnt st
  dhSum : (vPrins st).length + (vSpks st).length + (vOpks st).length + (vInitSess st).length ≤
    vOnCnt st
  sessSum : vSendCnt st + vRecvCnt st ≤ vOnCnt st
  chalLen : (vChalIn st).1.length ≤ kyberPkLen ∧ (vChalIn st).2.1.length ≤ kyberCtLen ∧
    (vChalIn st).2.2.length ≤ 32
  prinsWf : ∀ e ∈ vPrins st,
    e.1 ≤ S.N_id ∧ e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B
  spksWf : ∀ e ∈ vSpks st,
    e.1.1 ≤ S.N_id ∧ e.1.2 ≤ S.N_recv ∧ e.2.1.1 ≤ activeMSpk S b ∧
    e.2.1.2.1.length = 32 ∧ e.2.1.2.2.1.length ≤ B ∧ e.2.1.2.2.2.length ≤ B ∧
    e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B ∧
    e.2.2.2.2.2.length ≤ activeMSend S b ∧
    (∀ sl ∈ e.2.2.2.2.2,
      sl.1 ≤ activeMSend S b ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)
  opksWf : ∀ e ∈ vOpks st,
    e.1.1 ≤ S.N_id ∧ e.1.2.1 ≤ S.N_recv ∧ e.1.2.2 ≤ S.N_opk ∧
    e.2.1.length = 32 ∧ e.2.2.1.length ≤ B ∧ e.2.2.2.1.length ≤ B
  advWf : ∀ p ∈ vAdv st, p.length ≤ B
  initWf : ∀ s ∈ vInitSess st,
    PartnerKeysLenLe B s.2.1 ∧ s.2.2.1.length = 32 ∧
    DrKeyLenLe B s.2.2.2.1 ∧ DrKeyLenLe B s.2.2.2.2
  respWf : ∀ r ∈ vRespSess st,
    PartnerKeysLenLe B r.2.1 ∧ DrKeyLenLe B r.2.2.1 ∧ DrKeyLenLe B r.2.2.2
  uOpkWf : ∀ k ∈ vUsedOpk st, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_opk
  uNoOpkWf : ∀ k ∈ vUsedNoOpk st, k.1 ≤ S.N_id ∧ k.2.1 ≤ S.N_recv ∧ k.2.2 ≤ S.N_no_opk
  seenWf : ∀ t ∈ vSeenTriples st, t.1 ≤ S.N_id ∧ t.2.2.2.length ≤ 32
  prfWf : ∀ e ∈ vPrfCache st,
    e.1.1 ≤ activeMSpk S b ∧ e.1.2 ≤ activeMSend S b ∧
    e.2.1.1.length ≤ B ∧ e.2.1.2.1.length ≤ B ∧ e.2.1.2.2.1.length ≤ B ∧
    (∀ x, e.2.1.2.2.2 = some x → x.length ≤ B) ∧ DrKeyLenLe B e.2.2

theorem drKeyLenLe_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {dk : _root_.ReductionDsl.drKeyT.denote}
    (h : DrKeyLenLe B₁ dk) : DrKeyLenLe B₂ dk :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.trans hB⟩

theorem partnerKeysLenLe_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {pk : partnerKeysT.denote} (h : PartnerKeysLenLe B₁ pk) :
    PartnerKeysLenLe B₂ pk :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.1.trans hB, fun x hx => (h.2.2.2.1 x hx).trans hB,
    h.2.2.2.2.1.trans hB, h.2.2.2.2.2.1.trans hB, h.2.2.2.2.2.2.trans hB⟩

theorem hndlStateInv_mono {S : Setup} {b : QueryBudget} {maxChal B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) {st : (hndlStateT S).denote}
    (h : HndlStateInv S b maxChal B₁ st) : HndlStateInv S b maxChal B₂ st :=
  { h with
    prinsWf := fun e he => let ⟨a, b, c, d⟩ := h.prinsWf e he; ⟨a, b, c.trans hB, d.trans hB⟩,
    spksWf := fun e he =>
      let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.spksWf e he
      ⟨h1, h2, h3, h4, h5.trans hB, h6.trans hB, h7.trans hB, h8.trans hB, h9,
        fun sl hsl => let ⟨s1, s2, s3, s4⟩ := h10 sl hsl; ⟨s1, s2.trans hB, s3.trans hB, s4.trans hB⟩⟩,
    opksWf := fun e he =>
      let ⟨h1, h2, h3, h4, h5, h6⟩ := h.opksWf e he; ⟨h1, h2, h3, h4, h5.trans hB, h6.trans hB⟩,
    advWf := fun p hp => (h.advWf p hp).trans hB,
    initWf := fun s hs =>
      let ⟨h1, h2, h3, h4⟩ := h.initWf s hs
      ⟨partnerKeysLenLe_mono hB h1, h2, drKeyLenLe_mono hB h3, drKeyLenLe_mono hB h4⟩,
    respWf := fun r hr =>
      let ⟨h1, h2, h3⟩ := h.respWf r hr
      ⟨partnerKeysLenLe_mono hB h1, drKeyLenLe_mono hB h2, drKeyLenLe_mono hB h3⟩,
    prfWf := fun e he =>
      let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.prfWf e he
      ⟨h1, h2, h3.trans hB, h4.trans hB, h5.trans hB,
        fun x hx => (h6 x hx).trans hB, drKeyLenLe_mono hB h7⟩ }

/-- Additional tight honest-byte-length tracking (for `HndlRAMHandleChainHonestResp` at
`hndlKeyIndAnsBound S b n`). -/
structure HndlStateHonest (S : Setup) (useChal : Bool) (st : (hndlStateT S).denote) : Prop where
  chalCt : useChal = true → (vChalIn st).2.1.length = kyberCtLen
  prinsIk32 : ∀ e ∈ vPrins st, e.2.2.1.length = 32
  spksCt : ∀ e ∈ vSpks st, ∀ sl ∈ e.2.2.2.2.2, sl.2.1.length = kyberCtLen
  initDk32 : ∀ s ∈ vInitSess st, DrKeyLenLe 32 s.2.2.2.1 ∧ DrKeyLenLe 32 s.2.2.2.2
  respDk32 : ∀ r ∈ vRespSess st, DrKeyLenLe 32 r.2.2.1 ∧ DrKeyLenLe 32 r.2.2.2
  prfDk32 : ∀ e ∈ vPrfCache st, DrKeyLenLe 32 e.2.2

theorem HndlStateInv.dhSum_le_activeMDh {S : Setup} {b : QueryBudget} {maxChal B : ℕ}
    {st : (hndlStateT S).denote} (h : HndlStateInv S b maxChal B st) :
    (vPrins st).length + (vSpks st).length + (vOpks st).length + (vInitSess st).length ≤
      activeMDh S b := by
  have h1 : _ ≤ activeMOn S b := le_trans h.dhSum h.onLe
  have hp : (vPrins st).length ≤ S.N_id := le_trans h.prinsLen (Nat.min_le_right _ _)
  have hs : (vSpks st).length ≤ S.N_spk_tot := le_trans h.spksLen (le_trans h.spkLe (Nat.min_le_right _ _))
  have ho : (vOpks st).length ≤ S.N_opk_tot := le_trans h.opksLen (Nat.min_le_right _ _)
  have hi : (vInitSess st).length ≤ S.N_send_tot := le_trans h.initLen (le_trans h.sendLe (Nat.min_le_right _ _))
  exact le_min h1 (by unfold _root_.SignalPqxdh.Setup.N_dh; omega)

/-- Parameterized response byte-length invariant unifying `HndlRespInv` and `HndlRespHonest`. -/
@[expose] def HndlRespBounds (S : Setup) (b : QueryBudget) (b32 b64 bPk bCt : ℕ) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inl () => True
  | .inr (.inl (a, c)) => a.length ≤ b32 ∧ c.length ≤ b32
  | .inr (.inr (.inl a)) => a.length ≤ b32
  | .inr (.inr (.inr (.inl (a, c)))) => a.length ≤ b32 ∧ c.length ≤ b32
  | .inr (.inr (.inr (.inr (.inl bu)))) =>
      bu.1.length ≤ b32 ∧ bu.2.2.1.length ≤ b32 ∧ bu.2.2.2.1.length ≤ b64 ∧
      bu.2.2.2.2.1 = none ∧ bu.2.2.2.2.2.2.1.length ≤ bPk ∧ bu.2.2.2.2.2.2.2.length ≤ b64
  | .inr (.inr (.inr (.inr (.inr (.inl hdr))))) =>
      hdr.1.length ≤ b32 ∧ hdr.2.1.length ≤ b32 ∧ hdr.2.2.2.2.2.length ≤ bCt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hdr))))))) =>
      DrKeyLenLe b32 dk ∧ hdr.1.length ≤ b32 ∧ hdr.2.1.length ≤ b32 ∧ hdr.2.2.2.2.2.length ≤ bCt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLenLe b32 dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, l2, l3, l4)))))))))) =>
      l1.length + l2.length + l3.length + l4.length ≤ activeMDh S b ∧
      (∀ x ∈ l1, x.length = 32) ∧ (∀ x ∈ l2, x.length = 32) ∧
      (∀ x ∈ l3, x.length = 32) ∧ (∀ x ∈ l4, x.length = 32)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ b32

/-- Response invariant for worst-case `hndl*NativeAns keyIndAnsCap` runs (`B = 14563`). -/
@[expose] def HndlRespInv (S : Setup) (b : QueryBudget) (B : ℕ) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inl () => True
  | .inr (.inl (a, c)) => a.length ≤ B ∧ c.length ≤ B
  | .inr (.inr (.inl a)) => a.length ≤ B
  | .inr (.inr (.inr (.inl (a, c)))) => a.length ≤ B ∧ c.length ≤ B
  | .inr (.inr (.inr (.inr (.inl bu)))) =>
      bu.1.length ≤ B ∧ bu.2.2.1.length ≤ B ∧ bu.2.2.2.1.length ≤ B ∧
      bu.2.2.2.2.1 = none ∧ bu.2.2.2.2.2.2.1.length ≤ B ∧ bu.2.2.2.2.2.2.2.length ≤ B
  | .inr (.inr (.inr (.inr (.inr (.inl hdr))))) =>
      hdr.1.length ≤ B ∧ hdr.2.1.length ≤ B ∧ hdr.2.2.2.2.2.length ≤ B
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hdr))))))) =>
      DrKeyLenLe B dk ∧ hdr.1.length ≤ B ∧ hdr.2.1.length ≤ B ∧ hdr.2.2.2.2.2.length ≤ B
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLenLe B dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, l2, l3, l4)))))))))) =>
      l1.length + l2.length + l3.length + l4.length ≤ activeMDh S b ∧
      (∀ x ∈ l1, x.length = 32) ∧ (∀ x ∈ l2, x.length = 32) ∧
      (∀ x ∈ l3, x.length = 32) ∧ (∀ x ∈ l4, x.length = 32)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ B

/-- Tight honest response invariant (exact 32/64/1568 lengths, discharging `hndlKeyIndAnsBound`). -/
@[expose] def HndlRespHonest (S : Setup) (b : QueryBudget) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inl () => True
  | .inr (.inl (a, c)) => a.length ≤ 32 ∧ c.length ≤ 32
  | .inr (.inr (.inl a)) => a.length ≤ 32
  | .inr (.inr (.inr (.inl (a, c)))) => a.length ≤ 32 ∧ c.length ≤ 32
  | .inr (.inr (.inr (.inr (.inl bu)))) =>
      bu.1.length ≤ 32 ∧ bu.2.2.1.length ≤ 32 ∧ bu.2.2.2.1.length ≤ 64 ∧
      bu.2.2.2.2.1 = none ∧ bu.2.2.2.2.2.2.1.length ≤ kyberPkLen ∧ bu.2.2.2.2.2.2.2.length ≤ 64
  | .inr (.inr (.inr (.inr (.inr (.inl hdr))))) =>
      hdr.1.length ≤ 32 ∧ hdr.2.1.length ≤ 32 ∧ hdr.2.2.2.2.2.length ≤ kyberCtLen
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hdr))))))) =>
      DrKeyLenLe 32 dk ∧ hdr.1.length ≤ 32 ∧ hdr.2.1.length ≤ 32 ∧ hdr.2.2.2.2.2.length ≤ kyberCtLen
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLenLe 32 dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, l2, l3, l4)))))))))) =>
      l1.length + l2.length + l3.length + l4.length ≤ activeMDh S b ∧
      (∀ x ∈ l1, x.length = 32) ∧ (∀ x ∈ l2, x.length = 32) ∧
      (∀ x ∈ l3, x.length = 32) ∧ (∀ x ∈ l4, x.length = 32)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ 32

theorem hndlRespInv_to_bounds {S : Setup} {b : QueryBudget} {B : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespInv S b B r) :
    HndlRespBounds S b B B B B r := by
  rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;> exact hr

theorem hndlRespHonest_to_bounds {S : Setup} {b : QueryBudget}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespHonest S b r) :
    HndlRespBounds S b 32 64 kyberPkLen kyberCtLen r := by
  rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;> exact hr

private theorem encode_list_bytes32_len (l : List Bytes) (h : ∀ x ∈ l, x.length = 32) :
    (BitCodec.encode l).length = 290 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : a.length = 32 := h a List.mem_cons_self
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change (true :: (BitCodec.encode a ++ BitCodec.encode t)).length = _
      simp only [List.length_cons, List.length_append, encode_bytes_len, ha, ht]; omega

private theorem encode_nat_tag_le_12 (k : ℕ) (hk : k ≤ 10) : (BitCodec.encode k).length ≤ 12 := by
  refine (encode_nat_length_le k).trans ?_; interval_cases k <;> decide

private theorem encode_opt_u32_len_le (o : Option UInt32) : (BitCodec.encode o).length ≤ 34 := by
  cases o with
  | none => rw [encode_option_none_len]; decide
  | some u => rw [encode_option_some_len, encode_uint32_session_len]; decide

/-- Per-constructor bit-length upper bound formula for `rdec_encode_len_le_of_bounds`. -/
@[expose] def hndlRespBitBound (S : Setup) (b : QueryBudget) (b32 b64 bPk bCt : ℕ) :
    (keyIndRT : Ty pqAtomicSig).denote → ℕ
  | .inr (.inr (.inr (.inr (.inl _)))) => 84 + 18 * b32 + 18 * b64 + 9 * bPk
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 115 + 18 * b32 + 9 * bCt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 118 + 45 * b32 + 9 * bCt
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) =>
      16 + 290 * activeMDh S b
  | _ => 15 + 27 * b32

private theorem encode_drKey_len_le {b32 : ℕ} {dk : (drKeyT : Ty pqAtomicSig).denote}
    (h1 : dk.1.length ≤ b32) (h2 : dk.2.1.length ≤ b32) (h3 : dk.2.2.length ≤ b32) :
    (BitCodec.encode (@_root_.ReductionDsl.drKeyOfV 0 Empty dk)).length ≤ 3 + 27 * b32 := by
  change (BitCodec.encode dk.1 ++ BitCodec.encode dk.2.1 ++ BitCodec.encode dk.2.2).length ≤ _
  simp only [List.length_append, encode_bytes_len dk.1, encode_bytes_len dk.2.1, encode_bytes_len dk.2.2]; omega

private theorem encode_hdr_len_le {b32 bCt : ℕ} {hdr : (_root_.ReductionDsl.hdrT : Ty pqAtomicSig).denote}
    (h1 : hdr.1.length ≤ b32) (h2 : hdr.2.1.length ≤ b32) (h3 : hdr.2.2.2.2.2.length ≤ bCt) :
    (BitCodec.encode (@_root_.ReductionDsl.hdrOfV 0 Empty hdr)).length ≤ 103 + 18 * b32 + 9 * bCt := by
  have ho := encode_opt_u32_len_le hdr.2.2.2.1
  change (BitCodec.encode hdr.1 ++ BitCodec.encode hdr.2.1 ++ BitCodec.encode hdr.2.2.1 ++
    BitCodec.encode hdr.2.2.2.1 ++ BitCodec.encode hdr.2.2.2.2.1 ++ BitCodec.encode hdr.2.2.2.2.2).length ≤ _
  simp only [List.length_append, encode_bytes_len hdr.1, encode_bytes_len hdr.2.1,
    encode_bytes_len hdr.2.2.2.2.2, encode_uint32_session_len hdr.2.2.1, encode_uint32_session_len hdr.2.2.2.2.1]
  omega

/-- Unified per-constructor wire bit-length bound for `(pqKeyIndCodec S).rdec q r` from
`HndlRespBounds S b b32 b64 bPk bCt r` (reused for both honest and tight native bounds). -/
theorem rdec_encode_len_le_of_bounds {S : Setup} {b : QueryBudget} {b32 b64 bPk bCt : ℕ}
    (q : KeyIndQuery S) {r : (keyIndRT : Ty pqAtomicSig).denote}
    (hr : HndlRespBounds S b b32 b64 bPk bCt r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤
      hndlRespBitBound S b b32 b64 bPk bCt r := by
  have ht := encode_nat_tag_le_12
  rcases r with ⟨⟩ | ⟨a, c⟩ | a | ⟨a, c⟩ | bu | hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
  · have := ht 0 (by decide); exact this.trans (by dsimp [hndlRespBitBound]; omega)
  · have := ht 1 (by decide); rcases hr with ⟨ha, hc⟩
    have := encode_bytes_len a; have := encode_bytes_len c
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega
  · have := ht 2 (by decide); have ha : a.length ≤ b32 := hr; have := encode_bytes_len a
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega
  · have := ht 3 (by decide); rcases hr with ⟨ha, hc⟩
    have := encode_bytes_len a; have := encode_bytes_len c
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega
  · rcases bu with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
    rcases hr with ⟨h1, h2, h3, hOpk, h4, h5⟩; dsimp only at h1 h2 h3 hOpk h4 h5; subst hOpk
    have := ht 4 (by decide)
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
      BitCodec.encode spk ++ BitCodec.encode ssig ++ BitCodec.encode (none : Option (UInt32 × Bytes)) ++
      BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
    simp only [hndlRespBitBound, List.length_append, encode_bytes_len ik, encode_bytes_len spk,
      encode_bytes_len ssig, encode_bytes_len pqpk, encode_bytes_len pqsig,
      encode_uint32_session_len sid, encode_uint32_session_len pqid,
      encode_option_none_len]; omega
  · rcases hr with ⟨h1, h2, h3⟩; have := ht 5 (by decide); have := encode_hdr_len_le h1 h2 h3
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode _).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega
  · rcases hr with ⟨⟨hdk1, hdk2, hdk3⟩, h1, h2, h3⟩; have := ht 6 (by decide)
    have := encode_drKey_len_le hdk1 hdk2 hdk3; have := encode_hdr_len_le h1 h2 h3
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode _ ++ BitCodec.encode _).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega
  · have := ht 7 (by decide); exact this.trans (by dsimp [hndlRespBitBound]; omega)
  · rcases hr with ⟨hdk1, hdk2, hdk3⟩; have := ht 8 (by decide); have := encode_drKey_len_le hdk1 hdk2 hdk3
    change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode _).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega
  · rcases hr with ⟨hSum, h1, h2, h3, h4⟩; have := ht 9 (by decide)
    change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ _
    simp only [hndlRespBitBound, List.length_append, encode_list_bytes32_len l1 h1,
      encode_list_bytes32_len l2 h2, encode_list_bytes32_len l3 h3, encode_list_bytes32_len l4 h4]; omega
  · have := ht 10 (by decide); have hskL : sk.length ≤ b32 := hr; have := encode_bytes_len sk
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _
    simp only [hndlRespBitBound, List.length_append]; omega

/-- Exact bit-length bound for `HndlRespHonest`: ALWAYS `≤ hndlKeyIndAnsBound S b n`! -/
theorem hndlRespHonest_encode_len_le {S : Setup} {b : QueryBudget} {n : ℕ}
    (q : KeyIndQuery S) {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespHonest S b r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤ hndlKeyIndAnsBound S b n := by
  refine (rdec_encode_len_le_of_bounds q (hndlRespHonest_to_bounds hr)).trans ?_
  rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;>
    (dsimp only [hndlRespBitBound, hndlKeyIndAnsBound, activeMDh, activeMOn, kyberPkLen, kyberCtLen]
     omega)

/-- Tag-category predicate for `keyIndRT`: `allowBig` permits tags 4/5/6 (`bundleResp`, `hdrResp`,
`initUnfreshResp` ≤ `2 ^ 15`); `allowDh` permits tag 9 (`dhSecretsResp` ≤ `hndlKeyIndAnsBound`). -/
@[expose] def HndlRespTagOK (allowBig allowDh : Bool) :
    (keyIndRT : Ty pqAtomicSig).denote → Prop
  | .inr (.inr (.inr (.inr (.inl _)))) => allowBig = true
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => allowBig = true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => allowBig = true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => allowDh = true
  | _ => True

/-- Query-matched response-tag predicate matching `hndlKeyIndAnsBudget S b n q`. -/
@[expose] def HndlRespTagMatchesQuery {S : Setup} (q : KeyIndQuery S)
    (r : (keyIndRT : Ty pqAtomicSig).denote) : Prop :=
  match q with
  | .genSPK _ _ | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ => HndlRespTagOK true false r
  | .revealDhSecrets => HndlRespTagOK true true r
  | _ => HndlRespTagOK false false r

/-- Per-query exact bit-length bound for `HndlRespHonest`: ALWAYS `≤ hndlKeyIndAnsBudget S b n q`
whenever `HndlRespTagMatchesQuery q r`! -/
theorem hndlRespHonest_encode_len_le_budget {S : Setup} {b : QueryBudget} {n : ℕ}
    (q : KeyIndQuery S) {r : (keyIndRT : Ty pqAtomicSig).denote}
    (hr : HndlRespHonest S b r) (htag : HndlRespTagMatchesQuery q r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q r)).length ≤ hndlKeyIndAnsBudget S b n q := by
  have hb := rdec_encode_len_le_of_bounds q (hndlRespHonest_to_bounds hr)
  have hGe10 : 2 ^ 10 ≤ hndlKeyIndAnsBudget S b n q := by
    cases q <;> dsimp [hndlKeyIndAnsBudget, hndlKeyIndAnsBound] <;> omega
  cases q with
  | genSPK _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
      refine hb.trans ?_
      dsimp only [hndlKeyIndAnsBudget, kyberPkLen, kyberCtLen]
      dsimp only [HndlRespTagMatchesQuery, HndlRespTagOK] at htag
      rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;>
        (dsimp only [hndlRespBitBound]; first | contradiction | omega)
  | revealDhSecrets => exact hndlRespHonest_encode_len_le .revealDhSecrets hr
  | _ =>
      refine hb.trans ?_
      dsimp only [HndlRespTagMatchesQuery, HndlRespTagOK] at htag
      rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _ <;>
        (dsimp only [hndlRespBitBound]; first | contradiction | omega)

/-! ### 3.1. Support Helpers for `sampBytes32`, `sampDRKey96`, `sampIndex`, `genNormalSlotsC`, `genChalSlotsC` -/

theorem mem_gsupp_sampBytes32 {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {bs : Bytes}
    (h : bs ∈ gsupp (pqAuthChalIface C) A (wireEval (sampBytes32 (C := C)) ρ)) :
    bs.length = 32 := by
  simp only [sampBytes32, bindV, wireEval] at h
  obtain ⟨bv, -, hret⟩ := mem_gsupp_bind h
  have hEq := mem_gsupp_pure hret; subst hEq
  exact List.length_ofFn

theorem mem_gsupp_sampDRKey96 {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {dk : (drKeyT : Ty pqAtomicSig).denote}
    (h : dk ∈ gsupp (pqAuthChalIface C) A (wireEval (sampDRKey96 (C := C)) ρ)) :
    DrKeyLenLe 32 dk := by
  simp only [sampDRKey96, bindV, wireEval] at h
  obtain ⟨k1, h1, h⟩ := mem_gsupp_bind h
  obtain ⟨k2, h2, h⟩ := mem_gsupp_bind h
  obtain ⟨k3, h3, hret⟩ := mem_gsupp_bind h
  have hEq := mem_gsupp_pure hret; subst hEq
  simp only [DrKeyLenLe, Expr.eval, hv, HExt.wk, Env.get]
  exact ⟨by rw [mem_gsupp_sampBytes32 h1], by rw [mem_gsupp_sampBytes32 h2],
    by rw [mem_gsupp_sampBytes32 h3]⟩

theorem mem_gsupp_sampIndex_lt {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {N k : ℕ} (hN : 0 < N)
    (h : k ∈ gsupp (pqAuthChalIface C) A (wireEval (sampIndex (C := C) N) ρ)) :
    k < N := by
  have h1 := gsupp_coins_subset A _ h
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  change k ∈ support (if h' : 0 < N then
      letI : NeZero N := ⟨Nat.ne_of_gt h'⟩
      (do let x ← ($ᵗ (Fin N) : ProbComp (Fin N)); pure x.val) else pure 0) at h1
  simp only [hN, ↓reduceDIte, mem_support_bind_iff] at h1
  rcases h1 with ⟨f, -, h2⟩; rw [mem_support_pure_iff] at h2; subst h2; exact f.isLt

theorem mem_gsupp_query {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {g : I.Tag} {e : Expr pqAtomicOps Γ (I.dom g)}
    {ρ : Env Γ} {y : (I.cod g).denote}
    (h : y ∈ gsupp I A (wireEval (Comp.query g e) ρ)) :
    A g (e.eval ρ) y :=
  gsupp_query_inr_subset A g (e.eval ρ) h

private theorem iterM_gsupp_inv {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {α : Type} {f : α → OracleComp (unifSpec + wireSpec I) α}
    {P : ℕ → α → Prop} {init : α} (h0 : P 0 init)
    (hStep : ∀ k a b, P k a → b ∈ gsupp I A (f a) → P (k + 1) b) :
    ∀ k res, res ∈ gsupp I A (_root_.ReductionDsl.iterM f k init) → P k res := by
  intro k
  induction k with
  | zero => intro res h; have he := mem_gsupp_pure h; subst he; exact h0
  | succ k ih =>
      intro res h
      rw [iterM_succ_right] at h
      obtain ⟨a, ha, hb⟩ := mem_gsupp_bind h
      exact hStep k a res (ih a ha) hb

private theorem mem_gsupp_sampIndex_max_le {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} {N k : ℕ}
    (h : k ∈ gsupp (pqAuthChalIface C) A (wireEval (sampIndex (C := C) (max N 1)) ρ)) :
    k ≤ N := by
  have hlt := mem_gsupp_sampIndex_lt (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)) h
  omega

private theorem slotStep_cons_inv {Psl : ℕ → kemSlotT.denote → Prop}
    (hMono : ∀ {k sl}, Psl k sl → Psl (k + 1) sl) {k : ℕ} {a : ℕ × List kemSlotT.denote}
    (ha : a.1 = k ∧ a.2.length ≤ k ∧ ∀ sl ∈ a.2, Psl k sl) {sl0 : kemSlotT.denote}
    (hNew : Psl (k + 1) sl0) :
    (a.1 + 1, sl0 :: a.2).1 = k + 1 ∧ (a.1 + 1, sl0 :: a.2).2.length ≤ k + 1 ∧
      ∀ sl ∈ (a.1 + 1, sl0 :: a.2).2, Psl (k + 1) sl :=
  ⟨by omega, by simp; omega, fun sl hsl => by
    rcases List.mem_cons.mp hsl with rfl | hOld; exact hNew; exact hMono (ha.2.2 sl hOld)⟩

local macro "slot_encaps_step" hM:ident hN:ident a:ident ha:ident hS:ident k:ident : tactic =>
  `(tactic| (
    obtain ⟨_, -, $hS⟩ := mem_gsupp_bind $hS
    obtain ⟨randSs, hRand, $hS⟩ := mem_gsupp_bind $hS
    obtain ⟨enc?, hEncG, $hS⟩ := mem_gsupp_bind $hS
    cases enc? with
    | none =>
        have hEq := mem_gsupp_pure $hS; subst hEq
        exact ⟨by simp [Expr.eval, hv, HExt.wk, ($ha).1], by simp [Expr.eval, hv, HExt.wk]; omega,
          fun sl hsl => $hM (($ha).2.2 sl (by simpa [Expr.eval, hv, HExt.wk, Env.get] using hsl))⟩
    | some p =>
        have hEq := mem_gsupp_pure $hS; subst hEq
        simpa only [ActiveProgs.wkE, exprRename, Expr.eval, hv, HExt.wk, Env.get] using
          slotStep_cons_inv (sl0 := (($a).1, p.2, p.1, randSs)) $hM $ha
            (by rw [($ha).1]; exact $hN $k p.1 p.2 randSs ⟨_, mem_gsupp_query hEncG⟩ (mem_gsupp_sampBytes32 hRand))))

private theorem mem_gsupp_genNormalSlotsC_aux {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Psl : ℕ → kemSlotT.denote → Prop}
    (hMono : ∀ {k sl}, Psl k sl → Psl (k + 1) sl)
    (hNew : ∀ k ss ct randSs, (∃ x, A (.inl (.inl .kemEncaps)) x (some (ss, ct))) → randSs.length = 32 →
      Psl (k + 1) (k, ct, ss, randSs))
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A (wireEval (genNormalSlotsC (C := C) M_send pqPk) ρ)) :
    slots.length ≤ M_send ∧ ∀ sl ∈ slots, Psl M_send sl := by
  simp only [genNormalSlotsC, bindV, wireEval] at h
  obtain ⟨res, hIter, hret⟩ := mem_gsupp_bind h; obtain rfl := mem_gsupp_pure hret
  have hRes := iterM_gsupp_inv
    (P := fun k (acc : ℕ × List kemSlotT.denote) => acc.1 = k ∧ acc.2.length ≤ k ∧ ∀ sl ∈ acc.2, Psl k sl)
    ⟨rfl, le_rfl, fun _ hM => by simp [Expr.eval] at hM⟩
    (fun k a _ ha hStep => by slot_encaps_step hMono hNew a ha hStep k) M_send res hIter
  exact ⟨hRes.2.1, hRes.2.2⟩

theorem mem_gsupp_genNormalSlotsC {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} (hB32 : 32 ≤ B)
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genNormalSlotsC (C := C) M_send pqPk) ρ)) :
    slots.length ≤ M_send ∧
    (∀ sl ∈ slots, sl.1 ≤ M_send ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) := by
  have hRes := mem_gsupp_genNormalSlotsC_aux
    (Psl := fun k sl => sl.1 < k ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)
    (fun ⟨h1, h2, h3, h4⟩ => ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩)
    (fun k ss ct randSs ⟨x, hA⟩ hR =>
      let ⟨hSs, hCt⟩ := hEnc x _ hA; ⟨Nat.lt_succ_self k, hCt, hSs, by dsimp only; omega⟩)
    M_send pqPk ρ h
  exact ⟨hRes.1, fun sl hsl => let ⟨h1, h2, h3, h4⟩ := hRes.2 sl hsl; ⟨Nat.le_of_lt h1, h2, h3, h4⟩⟩

theorem mem_gsupp_genNormalSlotsC_honest {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pqPk : Var Γ₀ (PB 1568)) (ρ : Env Γ) {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genNormalSlotsC (C := C) M_send pqPk) ρ)) :
    ∀ sl ∈ slots, sl.2.1.length = kyberCtLen :=
  (mem_gsupp_genNormalSlotsC_aux (Psl := fun _ sl => sl.2.1.length = kyberCtLen) id
    (fun _ _ _ _ ⟨x, hA⟩ _ => (hEnc x _ hA).2) M_send pqPk ρ h).2

private theorem mem_gsupp_genChalSlotsC_aux {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {Psl : ℕ → kemSlotT.denote → Prop}
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat)
    (ρ : Env Γ)
    (hMono : ∀ {k sl}, Psl k sl → Psl (k + 1) sl)
    (hChal : ∀ k, Psl (k + 1) (k, ρ.get (wkV ctStar), ρ.get (wkV ssStar), ρ.get (wkV ssStar)))
    (hNew : ∀ k ss ct randSs,
      (∃ x, A (.inl (.inl .kemEncaps)) x (some (ss, ct))) → randSs.length = 32 →
      Psl (k + 1) (k, ct, ss, randSs))
    {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genChalSlotsC (C := C) M_send pkStar ctStar ssStar sStar) ρ)) :
    slots.length ≤ M_send ∧ ∀ sl ∈ slots, Psl M_send sl := by
  simp only [genChalSlotsC, bindV, wireEval] at h
  obtain ⟨res, hIter, hret⟩ := mem_gsupp_bind h
  have hEq := mem_gsupp_pure hret; subst hEq
  have hRes := iterM_gsupp_inv
    (P := fun k (acc : ℕ × List kemSlotT.denote) =>
      acc.1 = k ∧ acc.2.length ≤ k ∧ ∀ sl ∈ acc.2, Psl k sl)
    ⟨rfl, le_rfl, fun _ hM => by simp [Expr.eval] at hM⟩
    (fun k a acc ha hStep => by
      split_ifs at hStep
      · obtain rfl := mem_gsupp_pure hStep
        simpa only [Expr.eval, hv, HExt.wk, Env.get] using slotStep_cons_inv hMono ha (ha.1 ▸ hChal k)
      · slot_encaps_step hMono hNew a ha hStep k)
    M_send res hIter
  exact ⟨hRes.2.1, hRes.2.2⟩

theorem mem_gsupp_genChalSlotsC {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {B : ℕ} (hB1568 : kyberCtLen ≤ B)
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length ≤ B ∧ ct.length ≤ B)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat)
    (ρ : Env Γ)
    (hCt : (ρ.get (wkV ctStar)).length ≤ kyberCtLen)
    (hSs : (ρ.get (wkV ssStar)).length ≤ 32)
    {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genChalSlotsC (C := C) M_send pkStar ctStar ssStar sStar) ρ)) :
    slots.length ≤ M_send ∧
    (∀ sl ∈ slots, sl.1 ≤ M_send ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B) := by
  have hB32 : 32 ≤ B := le_trans (by decide : 32 ≤ kyberCtLen) hB1568
  have hRes := mem_gsupp_genChalSlotsC_aux
    (Psl := fun k sl => sl.1 < k ∧ sl.2.1.length ≤ B ∧ sl.2.2.1.length ≤ B ∧ sl.2.2.2.length ≤ B)
    M_send pkStar ctStar ssStar sStar ρ
    (fun ⟨h1, h2, h3, h4⟩ => ⟨Nat.lt_succ_of_lt h1, h2, h3, h4⟩)
    (fun k => ⟨Nat.lt_succ_self k, le_trans hCt hB1568, le_trans hSs hB32, le_trans hSs hB32⟩)
    (fun k ss ct randSs ⟨x, hA⟩ hR =>
      let ⟨hSs', hCt'⟩ := hEnc x _ hA; ⟨Nat.lt_succ_self k, hCt', hSs', by dsimp only; omega⟩) h
  exact ⟨hRes.1, fun sl hsl => let ⟨h1, h2, h3, h4⟩ := hRes.2 sl hsl; ⟨Nat.le_of_lt h1, h2, h3, h4⟩⟩

theorem mem_gsupp_genChalSlotsC_honest {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    (hEnc : ∀ x y, A (.inl (.inl .kemEncaps)) x y → match y with
      | none => True | some (ss, ct) => ss.length = 32 ∧ ct.length = kyberCtLen)
    (M_send : ℕ) {Γ₀ Γ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat)
    (ρ : Env Γ) (hCt : (ρ.get (wkV ctStar)).length = kyberCtLen)
    {slots : List kemSlotT.denote}
    (h : slots ∈ gsupp (pqAuthChalIface C) A
      (wireEval (genChalSlotsC (C := C) M_send pkStar ctStar ssStar sStar) ρ)) :
    ∀ sl ∈ slots, sl.2.1.length = kyberCtLen :=
  (mem_gsupp_genChalSlotsC_aux (Psl := fun _ sl => sl.2.1.length = kyberCtLen)
    M_send pkStar ctStar ssStar sStar ρ id (fun _ => hCt)
    (fun _ _ _ _ ⟨x, hA⟩ _ => (hEnc x _ hA).2) h).2

/-! ### 3.2. `init` Establishes `HndlStateInv` & `HndlStateHonest` -/

private theorem emptyState_inv (S : Setup) (b : QueryBudget) (maxChal B : ℕ)
    (secb : Bool) (bStar sStar : ℕ) (chal : Bytes × Bytes × Bytes)
    (hbL : bStar ≤ activeMSpk S b) (hsL : sStar ≤ activeMSend S b)
    (hChal : chal.1.length ≤ kyberPkLen ∧ chal.2.1.length ≤ kyberCtLen ∧ chal.2.2.length ≤ 32) :
    HndlStateInv S b maxChal B
      (((([], [], [], []), ([], [])), (([], [], []), secb, bStar, sStar, chal,
        (0, 0, 0, 0, maxChal), []))) :=
  { onLe := Nat.zero_le _, spkLe := Nat.zero_le _, sendLe := Nat.zero_le _, recvLe := Nat.zero_le _,
    remLe := le_rfl, bStarLe := hbL, sStarLe := hsL,
    prinsLen := Nat.zero_le _, spksLen := Nat.zero_le _, opksLen := Nat.zero_le _,
    advLen := Nat.zero_le _, initLen := Nat.zero_le _, respLen := Nat.zero_le _,
    uOpkLen := Nat.zero_le _, uNoOpkLen := Nat.zero_le _, seenLen := Nat.zero_le _,
    prfLen := Nat.zero_le _, dhSum := Nat.zero_le _, sessSum := Nat.zero_le _,
    chalLen := hChal,
    prinsWf := (fun _ hM => nomatch hM), spksWf := (fun _ hM => nomatch hM),
    opksWf := (fun _ hM => nomatch hM), advWf := (fun _ hM => nomatch hM),
    initWf := (fun _ hM => nomatch hM), respWf := (fun _ hM => nomatch hM),
    uOpkWf := (fun _ hM => nomatch hM), uNoOpkWf := (fun _ hM => nomatch hM),
    seenWf := (fun _ hM => nomatch hM), prfWf := (fun _ hM => nomatch hM) }

private theorem emptyState_honest (S : Setup) (useChal : Bool) (maxChal : ℕ)
    (secb : Bool) (bStar sStar : ℕ) (chal : Bytes × Bytes × Bytes)
    (hCt : useChal = true → chal.2.1.length = kyberCtLen) :
    HndlStateHonest S useChal
      (((([], [], [], []), ([], [])), (([], [], []), secb, bStar, sStar, chal,
        (0, 0, 0, 0, maxChal), []))) :=
  { chalCt := hCt, prinsIk32 := (fun _ hM => nomatch hM), spksCt := (fun _ hM => nomatch hM),
    initDk32 := (fun _ hM => nomatch hM), respDk32 := (fun _ hM => nomatch hM),
    prfDk32 := (fun _ hM => nomatch hM) }

theorem hndlKemCcaClampedInitC_inv (S : Setup) (b : QueryBudget) (A : AnsPred pqKemCcaIface)
    (B : ℕ) (x : Bytes × Bytes × Bytes) {v : Unit × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqKemCcaIface A (wireEval (hndlKemCcaClampedInitC S b) (.cons x .nil))) :
    HndlStateInv S b (hndlKemDecQueryBudget S b) B v.2 ∧
    (KemCcaInHonest x → HndlStateHonest S true v.2) := by
  simp only [hndlKemCcaClampedInitC, letV, bindV, wireEval] at hv
  obtain ⟨safeChal, hSC, hv⟩ := mem_gsupp_bind hv
  have hSCeq := mem_gsupp_pure hSC
  obtain ⟨secb, -, hv⟩ := mem_gsupp_bind hv
  obtain ⟨bStar, hbStar, hv⟩ := mem_gsupp_bind hv
  obtain ⟨sStar, hsStar, hret⟩ := mem_gsupp_bind hv
  have hEq := mem_gsupp_pure hret; subst hEq
  have hbL := mem_gsupp_sampIndex_max_le hbStar
  have hsL := mem_gsupp_sampIndex_max_le hsStar
  have hSafeLen : safeChal.1.length ≤ kyberPkLen ∧ safeChal.2.1.length ≤ kyberCtLen ∧
      safeChal.2.2.length ≤ 32 := by
    subst hSCeq
    simp only [Expr.eval, ePbLen, eEmptyPb, pqOp, ActiveProgs.hv, HExt.wk, Env.get,
      pqAtomicOps, AtomicPureOp.eval]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨le_of_eq hc.1, le_of_eq hc.2.1, le_of_eq hc.2.2⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨emptyState_inv S b _ B secb bStar sStar safeChal hbL hsL hSafeLen,
    fun ⟨hPk, hCt, hSs⟩ => emptyState_honest S true _ secb bStar sStar safeChal fun _ => by
      subst hSCeq
      simp only [Expr.eval, ePbLen, pqOp, ActiveProgs.hv, HExt.wk, Env.get,
        pqAtomicOps, AtomicPureOp.eval, hPk, hCt, hSs, decide_true, Bool.and_self, ↓reduceIte]⟩

theorem hndlHkdfPrfInitC_inv (S : Setup) (b : QueryBudget) (A : AnsPred pqHkdfPrfIface)
    (B : ℕ) {v : Unit × (hndlStateT S).denote}
    (hv : v ∈ gsupp pqHkdfPrfIface A (wireEval (hndlHkdfPrfInitC S b) (.cons () .nil))) :
    HndlStateInv S b (hndlHkdfPrfQueryBudget S b) B v.2 ∧ HndlStateHonest S false v.2 := by
  simp only [hndlHkdfPrfInitC, bindV, wireEval] at hv
  obtain ⟨secb, -, hv⟩ := mem_gsupp_bind hv
  obtain ⟨bStar, hbStar, hv⟩ := mem_gsupp_bind hv
  obtain ⟨sStar, hsStar, hret⟩ := mem_gsupp_bind hv
  have hEq := mem_gsupp_pure hret; subst hEq
  have hbL := mem_gsupp_sampIndex_max_le hbStar
  have hsL := mem_gsupp_sampIndex_max_le hsStar
  exact ⟨emptyState_inv S b _ B secb bStar sStar ([], [], []) hbL hsL
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    emptyState_honest S false _ secb bStar sStar ([], [], []) (fun h => nomatch h)⟩

end StateAndRespInv

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds
