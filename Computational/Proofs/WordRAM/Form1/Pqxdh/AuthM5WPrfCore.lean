/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.StatefulChal  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge

/-!
# Polymorphic 1-Stage Word-RAM Closing Engine for Audit-M5 PRF Arms (`AuthM5WPrfCore`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Packages ALL single-stage Word-RAM closing boilerplate ONCE for all 4 Audit-M5 PRF arms via:
- **`M5PrfFlavor`**: parameterizes the shared closing engine over `ckFlavor` (`Auth.ckSend`/
  `Auth.ckRecv`, `pqAuthPrimIface`, `ckWire`, `pbPairLay 32 32`, `CkInHonest`, `PrimAnsHonest`)
  and `mkFlavor` (`Auth.mkSend`/`Auth.mkRecv`, `pqPrfMkIface`, `mkWire`, `unitLay`, `UnitInHonest`,
  `MkAnsHonest`).
- **`M5PrfShapePack`** & **`M5PrfStaticPack`**: compact per-arm dynamic-shape and static bundles.
- **`M5PrfArmPack F S`**: unified Word-RAM closing bundle closing `Res1ForAbstract (2 ^ 38)`,
  `PrfChainKey`/`PrfMsgKeys` advantage equality, and all 4 `AuthM5{Ck,Mk}{Send,Recv}Cert` records.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMCfg RAMKindBudget
  RAMMacros RAMSnapshot ShortAnsAt TargetWireBridge TransducerWireSpec WireCodec nativeWire
  ramRunPhase restrictAnsAt specAnsAt stepFuel wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  PrfChainKey PrfMsgKeys Primitives QueryBudget Setup authSpec isPrimQuery isPrimQuery₀
  prfMsgKeysSpec primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authRT pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight authQueryKind
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckAdvOf ckWire mkAdvOf mkWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primElim0 primElimL)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit
  compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (m5PrfKs)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (au_ck_wireRedR_queryCaps
  ckInHonest_encode_le_authNIO primAnsHonest_shortAnsAt wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll
  pqPrfMk_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_ck_adv_eq authM5_mk_adv_eq
  kernel_eq_phasesR_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5CkRecvCert AuthM5CkSendCert
  AuthM5MkRecvCert AuthM5MkSendCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom AuShortPTag
  auMk_shortAnsAt_to_nativeAnsAG auShortPTag_budget_le_authAnsCap
  evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_of_queries_zero
  isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short mkAnsHonest_shortAnsAt
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out
  unitInHonest_mk_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (HonestMkAnsR HonestPrimAnsR
  gsupp_mono_ans pqPrimReSampAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange
  ansBridgeReSamp canonAuthPrimR canonPrfMkR pqAuthPrimWireSecW pqPrfMkWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase (wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 totalQueries_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm1PhaseOK pqCanonQFix pqCanonQKind
  pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canon1_hp_le_hm
  canonSpace_lt_two_pow_w_of_ramWidthOK natFin_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon1Hp
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  auPTagCapG_of_shortAnsAt auPrfMkCapG auPrfMkCapG_le nativeAnsAG pqECNatAuthPrimG
  pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  CkInHonest MkAnsHonest PrimAnsHonest RAMHandleChainHaltsByKind RAMHandleChainHonestResp
  RAMHandleLoopHonestResp Res1ForAbstract SpqrOutBoundedLinear UnboundedAuthSide UnitInHonest
  authNIO isGameKind isQueryBoundP_mono_pred liftChalPred mkChalPreds pqChalAnsBudget
  pqPrimAnsBudget primChalPreds)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK pqAuthPrimAnsBridge
  pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_tS_le
  boolSer_tS_le layW_authQ layW_bool layW_pbPair layW_unit natFinishPC natHandlePC natInitPC natRC
  unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  boolLay boolSer bool_layEnc pbPairLay pbPair_layEnc pbPair_layOK unitLay unitSer unit_layEnc
  valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## §1. Shared Generic Helpers (`rem_step_counts`, `ShortAnsAt → Ans`, `hp2Kind`, `stepFuel`) -/

/-- Per-tag native answer guard on `kiPrJ w hw0` (defeq to `pqPrimReSampAns w hw0`). -/
abbrev auCkAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  pqPrimReSampAns w hw0

/-- Per-tag native answer guard on `reSampI pqPrfMkIface (pqBaseSampFn w hw0)`. -/
@[expose] def auMkAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) :=
  nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0)) (auPrfMkCapG authAnsCap)

theorem auCkAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (auCkAns w hw0) := by
  intro α oa
  refine (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (fun g _ y hy => le_trans hy (auPTagCapG_le (by unfold authAnsCap; decide) g)) oa)

theorem auMkAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) (auMkAns w hw0) := by
  intro α oa
  refine (pqPrfMk_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (I₁ := reSampI pqPrfMkIface (pqBaseSampFn w hw0))
      (A₁ := auMkAns w hw0) (A₂ := pqPrfMkAnsBridge.nativeAnsA authAnsCap)
      (fun g _ y hy => le_trans hy (auPrfMkCapG_le (by unfold authAnsCap; decide) g)) oa)

/-- Domain predicate on `pqAuthPrimIface` (defeq to `AuShortPTag`). -/
abbrev AuCkShortDom : (t : AuthPTag) → t.dom.denote → Prop := AuShortPTag

theorem pos64 {w : ℕ} (h : 64 ≤ w) : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) h
theorem ge6_of_ge64 {w : ℕ} (h : 64 ≤ w) : 6 ≤ w := Nat.le_trans (by decide) h

theorem authGame_kind_Zero_or_One (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  have hkeq : (authGame S).kind t = (authQueryKind t).val := rfl
  rcases h : authQueryKind t with ⟨_ | _ | k, hk⟩
  · simp [hkeq, h]
  · simp [hkeq, h]
  · omega

theorem compQFit_mono_ans_dom {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T}
    {A₁ A₂ : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A₂ Q₁ cm ρ → compQFit A₁ Q₂ cm ρ := by
  have hIter : ∀ {α : Type} (step : α → OracleComp (unifSpec + wireSpec I) α) (j : ℕ) (a₀ : α),
      gsupp I A₁ (_root_.ReductionDsl.iterM step j a₀) ⊆
        gsupp I A₂ (_root_.ReductionDsl.iterM step j a₀) :=
    fun step j a₀ => gsupp_mono_ans hA _
  have hFold : ∀ {α β : Type} (step : α → β → OracleComp (unifSpec + wireSpec I) β)
      (xs : List α) (z₀ : β),
      gsupp I A₁ (_root_.ReductionDsl.foldML step z₀ xs) ⊆
        gsupp I A₂ (_root_.ReductionDsl.foldML step z₀ xs) :=
    fun step xs z₀ => gsupp_mono_ans hA _
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ ⟨hc, hk⟩
      exact ⟨ihc ρ hc, fun x hx => ihk (.cons x ρ) (hk x (gsupp_mono_ans hA _ hx))⟩
  | ite b c d ihc ihd =>
      intro ρ h; dsimp only [compQFit] at h ⊢; split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e n s ihn ihs =>
      intro ρ h; dsimp only [compQFit] at h ⊢; cases he : e.eval ρ <;> rw [he] at h
      · exact ihn ρ h
      · exact ihs _ h
  | caseSum e l r ihl ihr =>
      intro ρ h; dsimp only [compQFit] at h ⊢; cases he : e.eval ρ <;> rw [he] at h
      · exact ihl _ h
      · exact ihr _ h
  | iter m e body ihb =>
      intro ρ h j hj a ha; exact ihb (.cons a ρ) (h j hj a (hIter _ j (e.eval ρ) ha))
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp | consumeFirstM K l p _ ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | foldM K l z fn ihf =>
      intro ρ h j hj x hx acc hacc
      exact ihf (.cons x (.cons acc ρ)) (h j hj x hx acc (hFold _ ((l.eval ρ).take j) (z.eval ρ) hacc))

theorem compQFit_true {S₁ : _root_.ReductionDsl.Sig} {O₁ : _root_.ReductionDsl.Ops S₁}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : _root_.ReductionDsl.Iface S₁ T₁} (A : AnsPred I₁)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    compQFit A (fun _ _ => True) c ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ ih1 ih2 => exact ⟨ih1 ρ, fun x _ => ih2 (.cons x ρ)⟩
  | ite _ _ _ ih1 ih2 => dsimp only [compQFit]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ih1 ih2 => dsimp only [compQFit]; cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _]
  | caseSum e _ _ ih1 ih2 => dsimp only [compQFit]; cases e.eval ρ <;> [exact ih1 _; exact ih2 _]
  | iter _ _ _ ih => intro _ _ _ _; exact ih _
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro _ _; exact ih _
  | foldM _ _ _ _ ih => intro _ _ _ _ _ _; exact ih _

theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w)
    (hw : Computational.Proofs.WordRAM.Compile.CodeSizeFuel.RAMWidthOK w
      (2 * Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by unfold canonSpace at hsp; omega
  refine ⟨hn_lt, ?_⟩
  rw [Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw0]
  have hw0ne : w ≠ 0 := by omega
  have hwf : wordsFor w bs.length ≤ wordsFor w nIO := by
    simp only [wordsFor, hw0ne, ↓reduceIte]; exact Nat.div_le_div_right (by omega)
  dsimp only [pqCanonHB, pqCanonFB]; omega

private theorem phaseOKG_mono_rel {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₁)
    (hImp : ∀ pq b, Rel₁ pq b → Rel₂ pq b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, fun v c' hpc hfd hvg =>
      let ⟨hp1, hp2, hp3, hp4⟩ := h9 v c' hpc hfd hvg
      ⟨hp1, hp2, hp3, hImp _ _ hp4⟩⟩

private theorem guardedQueriesWithin_of_compQFit_le {S₁ : _root_.ReductionDsl.Sig}
    {O₁ : _root_.ReductionDsl.Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : _root_.ReductionDsl.Iface S₁ T₁} (A : AnsPred I₁)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) {Q_cap : ℕ} {Γ : List (Ty S₁)} {t : Ty S₁}
    (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hQ : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.wireQueriesWithin_mono Q (fun _ => 1) _ hle
    (Computational.Proofs.WordRAM.Compile.CompileSim.wireEval_queriesWithin A Q (fun _ => 1)
      (fun _ => 0) cm ρ hQ)

private theorem auCk_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) :
    CompXB (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm
      (exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm) :=
  compXB_exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (auCkAns_gsuppFiniteAll w hw0) cm

theorem pbPairLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (pbPairLay 32 32) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (pbPairLay 32 32) + 2 ≤ 70 := by decide
  have hc : layConst (pbPairLay 32 32) ≤ 29000 := by decide
  have hm := Nat.mul_le_mul hs hlen; simp only [ndesSlopeTD]; omega

private theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 70 * (nIO + 1) + 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]; simp only [boolLay, ndesSlopeTD, laySlope, layConst]; omega

private theorem authQLay_ndesSlopeTD_le {S : Setup} {w n : ℕ} (hw192 : w ≤ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) :
    ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
  have h1 := authQ_ndesSlopeTD_le (w := w) t ht
  change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000; omega

private theorem compilePhase_natHandlePC_indep_t {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (EC : ExtCodeC O I) (FB room xMax lB tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt : Ty S₀}
    (LQ : Lay Qt) (hLQ : LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc
      Computational.Proofs.WordRAM.Compile.Phase.regLen Rt [])
    (dst : ℕ) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    compilePhase w E EC (natHandlePC hw FB room xMax lB tD₁ tS₁ LQ hLQ SR dst) cm =
      compilePhase w E EC (natHandlePC hw FB room xMax lB tD₂ tS₂ LQ hLQ SR dst) cm := rfl

private theorem auCk_tB_on_sum_le (cOn m0 n : ℕ) :
    1925 * cOn + (8800 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) ≤
      10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1) := by omega

private theorem auCk_tB_off_sum_le (cOff n : ℕ) :
    35 * cOff + (10800 * cOff + 30 * (n + 1) + 400000000) ≤
      10835 * cOff + 30 * (n + 1) + 400000000 := by omega

private theorem stepFuel_pqCanonKindList_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : _root_.MainSecurity.GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        _root_.MainSecurity.runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]; rw [hk0]; rfl

private theorem stepFuel_pqCanonKindList_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : _root_.MainSecurity.GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 400000000 + k1 * (n + 1) + 400000) +
        _root_.MainSecurity.runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]; rw [hk1]; rfl

private theorem auCk_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) +
      (7 + (2 + 2 * 480005010)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  have hb2 := Nat.min_le_right (35 * hCost + (4000000000 * (qTot + 1) + 5800000000 + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auCk_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10835 * cOff + 30 * (n + 1) + 400000000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10835 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

private theorem auCk_tSF_max_le (nIO : ℕ) :
    100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega

private theorem auCk_cAOut_len_le {S : Setup} {n : ℕ} (hn_min : authWireMin ≤ n) (bv : Bool) :
    ((ckWire (authGame S)).cAOut.encode bv).length ≤ authNIO n := by
  have h1 : ((ckWire (authGame S)).cAOut.encode bv).length = 1 := by cases bv <;> rfl
  have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hn_min
  have hn := authNIO_ge_n n; omega

private theorem auCk_boolSer_tS_le (w nIO : ℕ) (o : Bool) :
    5 + (boolSer w []).time o + 5 ≤ 100 * (nIO + 1) + 40000000 :=
  le_trans (boolSer_tS_le w nIO o) (by omega)

theorem supportWhere_primHonestR_sub_gsupp {w : ℕ} (hw0 : 0 < w) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) α) :
    let _ := (kiPrWS w hw0).domCodec
    let _ := (kiPrWS w hw0).pairCodec
    let e := (kiPrWS w hw0).wireIso
    supportWhere (fun q y => ∃ a, PrimAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa ⊆
      gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) HonestPrimAnsR oa :=
  supportWhere_subset_gsupp (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
    HonestPrimAnsR _ (fun _ _ _ ⟨a, ha, h⟩ => ⟨a, ha, h⟩) oa

theorem supportWhere_mkHonestR_sub_gsupp {w : ℕ} (hw6 : 6 ≤ w) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface (pqBaseSampFn w (by omega)))) α) :
    let _ := (auMkWS w hw6).domCodec
    let _ := (auMkWS w hw6).pairCodec
    let e := (auMkWS w hw6).wireIso
    supportWhere (fun q y => ∃ a, MkAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa ⊆
      gsupp (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) HonestMkAnsR oa :=
  supportWhere_subset_gsupp (I := reSampI pqPrfMkIface (pqBaseSampFn w (by omega)))
    HonestMkAnsR _ (fun g _ _ ⟨a, ha, h⟩ => by rcases g with t | s <;> exact ⟨a, ha, h⟩) oa

theorem advGameBounded_to_kindBounds {S : Setup} {b : QueryBudget} {q_cap : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) q_cap oa) :
    OracleComp.IsQueryBoundP oa (fun q => q.isRight = true) b.q_total ∧
    OracleComp.IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    OracleComp.IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1) ∧
    Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ q_cap) oa := by
  refine ⟨hAdv.1, ?_, ?_, hAdv.2.2⟩
  · exact isQueryBoundP_mono_pred oa
      (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq]) (hAdv.2.1 0)
  · refine isQueryBoundP_mono_pred oa (fun q hq => ?_) (hAdv.2.1 1)
    rcases q with _ | t
    · cases hq
    · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
      simp [isGameKind, ((authGame_kind_Zero_or_One S t).2.mp hq).1]

theorem rem_step_counts {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2} (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0
    let c1 := authKindCounts b 1 - rem 1
    let rem' := Function.update rem kk (rem kk - 1)
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) ∧
    rem' 0 ≤ authKindCounts b 0 ∧ rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have hu0 := Function.update_self (0 : Fin 2) (rem 0 - 1) rem
    have hu1 := Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) (rem 0 - 1) rem
    rw [hu0, hu1]; have h0 : (authGame S).kind t = 0 := hkind; simp only [h0, ↓reduceIte]
    exact ⟨by omega, fun _ => by omega, fun h => absurd rfl h, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have hu1 := Function.update_self (1 : Fin 2) (rem 1 - 1) rem
    have hu0 := Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) (rem 1 - 1) rem
    rw [hu0, hu1]; have hne : (authGame S).kind t ≠ 0 := by
      have : (authGame S).kind t = 1 := hkind; omega
    simp only [hne, ↓reduceIte]
    exact ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega, by omega, by omega⟩

theorem ckInHonest_encode_and_len {S : Setup} {n : ℕ} {a0 c0 : Bytes}
    (hHon : CkInHonest (a0, c0)) :
    ((ckWire (authGame S)).cIn.encode (a0, c0)).length ≤ authNIO n ∧
      (a0.length ≤ 2 ^ 20 ∧ c0.length ≤ 2 ^ 20) := by
  have henc : (ckWire (authGame S)).cIn.encode (a0, c0) =
      BitCodec.encode a0 ++ BitCodec.encode c0 := rfl
  have h1 := bytes_encode_length a0
  have h2 := bytes_encode_length c0
  have ha0 : a0.length ≤ 32 := hHon.1
  have hc0 : c0.length ≤ 32 := hHon.2
  refine ⟨?_, by omega, by omega⟩
  rw [henc, List.length_append]; unfold authNIO; omega

set_option linter.style.haveILetI false in
theorem m5Ck_shortAnsAt_to_auCkAns (w : ℕ) (hw : 0 < w) :
    letI : BitCodec (wireSpec (kiPrJ w hw)).Domain := (kiPrWS w hw).domCodec
    letI : BitCodec (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote) := (kiPrWS w hw).domCodec
    letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw)).Domain, (wireSpec (kiPrJ w hw)).Range q) :=
      (kiPrWS w hw).pairCodec
    letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote),
        (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
    ∀ g x y, AuCkShortDom g x →
      ShortAnsAt (wireSpec (kiPrJ w hw)) (pqPrimAnsBudget ∘ (kiPrWS w hw).wireIso.toQ) ⟨g, x⟩ y →
      auCkAns w hw g x y :=
  letI : BitCodec (wireSpec (kiPrJ w hw)).Domain := (kiPrWS w hw).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote) := (kiPrWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw)).Domain, (wireSpec (kiPrJ w hw)).Range q) :=
    (kiPrWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw).Tag, ((kiPrJ w hw).dom g).denote),
      (wireSpec (kiPrJ w hw)).Range q) := (kiPrWS w hw).pairCodec
  fun g x y hDom hShort =>
    auPTagCapG_of_shortAnsAt g x y hShort (auShortPTag_budget_le_authAnsCap g x hDom)

theorem m5Prf_tB_on_le_delta0 (b : QueryBudget) (n tB : ℕ) (sp : ArmSplitNums)
    (hb : tB ≤ 10725 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 0 := by
  dsimp only [pqCanonDelta]; omega

theorem m5Prf_tB_off_le_delta1 (b : QueryBudget) (n tB : ℕ) (sp : ArmSplitNums)
    (hb : tB ≤ 10835 * sp.cOff + 30 * (n + 1) + 400000000) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 1 := by
  dsimp only [pqCanonDelta]; omega

theorem m5Prf_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 cInit cFin : ℕ}
    (hs : UnboundedAuthSide S b w n) (sp : ArmSplitNums)
    (hFix : 35 * (cInit + cFin) ≤ 10850 * sp.cFix + 200000000)
    (hSplit : sp.cFix + authKindCounts b 0 * sp.cOn + authKindCounts b 1 * sp.cOff ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let nIO := authNIO n
    let mOn := authKindCounts b 0
    let xFin := 1000000000 + 500000000 * (mOn * (mOn + 1))
    hp2Kind (pqCanonHB w nIO)
      ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000))
      (pqCanonDelta 10850 mOn n 280 100 6800050000 sp 0)
      (pqCanonDelta 10850 mOn n 280 100 6800050000 sp 1) c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have h : pqCanon1Hp w (authNIO n) cInit cFin
      (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)))
      10850 (authKindCounts b 0) n 280 100 6800050000 sp c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n :=
    canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl
      hc0 hc1 (by decide) (by decide) (by decide) (by omega) sp hFix hSplit
  dsimp only [pqCanon1Hp, hp2Kind] at h ⊢
  omega

theorem m5Prf_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let m0 := authKindCounts b 0
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * hCost + (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
      (10725 * sp.cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
    (tD + 5) + tB + (7 + (2 + 2 * 480005010)) + 1 ≤
      stepFuel w tStep (m5PrfKs b n sp) (authGame S) t := by
  dsimp only [m5PrfKs]
  rw [stepFuel_pqCanonKindList_zero w _ 10850 (authKindCounts b 0) n 280 100 6800050000 sp
    (authGame S) t hk0]
  exact auCk_stepFuel_on_arith hCost b.q_total sp.cOn (authKindCounts b 0) n _

theorem m5Prf_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10835 * sp.cOff + 30 * (n + 1) + 400000000)
    (tD + 5) + tB + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w tStep (m5PrfKs b n sp) (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  dsimp only [m5PrfKs]
  rw [stepFuel_pqCanonKindList_one w _ 10850 (authKindCounts b 0) n 280 100 6800050000 sp
    (authGame S) t hk1_eq]
  exact auCk_stepFuel_off_arith hCost b.q_total sp.cOff n _

theorem canonDom1_of_eq_reSampR {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I J : _root_.ReductionDsl.Iface pqAtomicSig T}
    (f : SampFn I) (hJ : J = reSampI I f)
    (Ans' : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (R : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (hR : HEq R (reSampR f Rd))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (AnsJ : AnsPred J) (hAJ : HEq AnsJ (Ans' : AnsPred (reSampI I f)))
    (QJ : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (hQJ : HEq QJ (Q_dom : ∀ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote → Prop))
    (hgw : GuardedQueriesWithin J AnsJ QJ (fun _ => 0) 0 (wireRedR R (fun _ => oa) x)) :
    CanonDom1 f Ans' Q_dom Rd oa x := by
  subst hJ; cases hR; cases hAJ; cases hQJ; exact ⟨hgw⟩

/-! ## §1b. Shared Polymorphic 1-Stage Phase, Kernel, & Chain Engine (`M5PrfCoreInst`) -/

@[expose] def m5PrfDeltaInit (n initCost : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * initCost + 1000000000)

@[expose] def m5PrfDelta0 (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 0

@[expose] def m5PrfDelta1 (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 sp 1

structure M5PrfCoreInst {ιW ιT : Type} (W : OracleSpec.{0, 0} ιW) {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (I : _root_.ReductionDsl.Iface pqAtomicSig T)
    [BitCodec (wireSpec I).Domain]
    [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
    (S : Setup) (b : QueryBudget) (w n : ℕ) (hs : UnboundedAuthSide S b w n)
    (rIn : Ty pqAtomicSig) where
  e : Computational.Proofs.WordRAM.Session.WireTransport.WireIso (wireSpec I) W
  cIn : WireCodec rIn.denote
  bridge : TargetWireBridge W T
  ansBud : W.Domain → ℕ
  InHon : rIn.denote → Prop
  AnsHon : (q : W.Domain) → W.Range q → Prop
  Ans : AnsPred I
  ShortDom : ∀ g : I.Tag, (I.dom g).denote → Prop
  EC : ExtCodeC pqAtomicOps I
  R : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool
  rc : RedCode
  sp : ArmSplitNums
  xFin : ℕ
  tSOn : ℕ
  respOnMax : ℕ
  tBOn : ℕ
  tBOff : ℕ
  LX : Lay rIn
  hLX : LayW w LX
  hnX : NoListLay LX = true
  Reach : ℕ → ℕ → R.σ.denote → Prop
  HonSt : R.σ.denote → Prop
  hRC : rc = _root_.Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC
    (pos64 hs.1.1) (pqAuthEMF w) EC R
    (wordsFor w (authNIO n) + 2) (wordsFor w (authNIO n) + 2 + 3 + 2000000)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
    (70 * (authNIO n + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (authNIO n + 1) + 30000) (100 * (authNIO n + 1) + 40000000)
    LX hLX (unitSer w []) authQLay (layW_authQ hs.1.1) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3
  hGen : RedGenOK1HT (I := I) 35 w RAMMacros.none sEnc Ans (pqAuthEMF w) EC R
  hXBI : CompXB Ans (pqAuthEMF w) EC R.init (exactX Ans (pqAuthEMF w) EC R.init)
  hXBS : CompXB Ans (pqAuthEMF w) EC R.handle (exactX Ans (pqAuthEMF w) EC R.handle)
  hXBF : CompXB Ans (pqAuthEMF w) EC R.finish (exactX Ans (pqAuthEMF w) EC R.finish)
  hReq : compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000
  hHpFin : ∀ c0 c1, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    hp2Kind (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n R.init.cost)
      (m5PrfDelta0 b n sp) (m5PrfDelta1 b n sp) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) + (35 * R.finish.cost + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n
  htSOn_max : tSOn ≤ pqCanonTSMax (authNIO n)
  hSerOn : ∀ t r, (authGame S).kind t = 0 → NoDhSecretsAuth r →
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ respOnMax →
    5 + (authRSer w []).time r + 5 ≤ tSOn
  hTBOn_delta : (70 * (n + 1) + 30000) + tBOn ≤ m5PrfDelta0 b n sp
  hTBOff_delta : (70 * (n + 1) + 30000) + tBOff ≤ m5PrfDelta1 b n sp
  hFuelOn : ∀ t, (authGame S).kind t = 0 →
    ((70 * (n + 1) + 30000) + 5) + tBOn + (7 + (2 + 2 * tSOn)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (m5PrfKs b n sp) (authGame S) t
  hFuelOff : ∀ t, (authGame S).kind t ≠ 0 →
    ((70 * (n + 1) + 30000) + 5) + tBOff + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (m5PrfKs b n sp) (authGame S) t
  hInitIn : ∀ x, (cIn.encode x).length ≤ authNIO n →
    InOK w (pqCanonHB w (authNIO n)) (cIn.encode x) ∧
    cIn.encode x = layEnc sEnc LX x ∧ LayOK sEnc LX x ∧ ValFitsW w sEnc rIn x ∧
    ndesSlopeTD LX w (cIn.encode x).length ≤ 70 * (authNIO n + 1) + 30000 ∧
    exactX Ans (pqAuthEMF w) EC R.init (.cons x .nil) ≤ 1000000000 ∧
    compFitsW w sEnc Ans R.init (.cons x .nil)
  hStepFits : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    compFitsW w sEnc Ans R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))
  hStepOut : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    ∀ v ∈ gsupp I Ans (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧
      Reach (c0 + if (authGame S).kind t = 0 then 1 else 0)
            (c1 + if (authGame S).kind t = 0 then 0 else 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        (if (authGame S).kind t = 0 then respOnMax else 3000)
  hStepTB : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    35 * costAtS R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      exactX Ans (pqAuthEMF w) EC R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then tBOn else tBOff
  hFinFits : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    compFitsW w sEnc Ans R.finish (.cons s (.cons bv .nil))
  hFinEx : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    exactX Ans (pqAuthEMF w) EC R.finish (.cons s (.cons bv .nil)) ≤ xFin
  hShortToAns : ∀ g x y, ShortDom g x → ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y →
    Ans g x y
  hAnsHonShort : ∀ q a, AnsHon q a → ShortAnsAt W ansBud q a
  hInHonLen : ∀ x, InHon x → (cIn.encode x).length ≤ authNIO n
  hInitQ0 : R.init.queries (fun _ => 1) (fun _ => 0) = 0
  hFinQ : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      ShortDom (fun _ => 1) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval R.finish (.cons s (.cons bv .nil)))
  hStepQ0 : ∀ c0 c1 s (t : AuthQuery S),
    c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      ShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
      (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  hStepQ1 : ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
    GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansBud ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      ShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
      (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  hInitReach : ∀ x, (cIn.encode x).length ≤ authNIO n →
    ∀ v ∈ gsupp I Ans (wireEval R.init (.cons x .nil)), Reach 0 0 v.2
  hInitHon : ∀ x, InHon x →
    ∀ v ∈ supportWhere (fun q y => ∃ a, AnsHon (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval R.init (.cons x .nil)), HonSt v.2
  hStepHon : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s → HonSt s →
    ∀ v ∈ supportWhere (fun q y => ∃ a, AnsHon (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonSt v.2

namespace M5PrfCoreInst

variable {ιW ιT : Type} {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  [BitCodec (wireSpec I).Domain]
  [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
  {S : Setup} {b : QueryBudget} {w n : ℕ} {hs : UnboundedAuthSide S b w n}
  {rIn : Ty pqAtomicSig}

abbrev wire (C : M5PrfCoreInst W I S b w n hs rIn) :
    TransducerWireSpec (authSpec S) W T rIn.denote Unit Bool Bool :=
  { cIn := C.cIn, cAIn := nativeWire (), cAOut := nativeWire false, cOut := nativeWire false,
    game := authGame S, bridge := C.bridge }

abbrev R0 (C : M5PrfCoreInst W I S b w n hs rIn) : OracleRAMTransducer :=
  compileRedB 35 w (pqAuthEMF w) C.EC C.R C.rc

private theorem init_core (C : M5PrfCoreInst W I S b w n hs rIn)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n) :
    let nIO := authNIO n
    PhaseOKG w RAMMacros.none sEnc C.Ans C.R0.initP C.R0.tInit
      (RAMSnapshot.empty numRegs) (C.cIn.encode x) C.R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × C.R.σ.denote) =>
        (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
            (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) 0 0
            (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none C.R0.initP C.R0.tInit
          (RAMSnapshot.empty numRegs) (C.cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hw0 : 0 < w := pos64 hs.1.1
  let nIO := authNIO n
  let E := pqAuthEMF w
  obtain ⟨hinI, hxEnc, hxOK, hxFit, htDI, hExI, hFitsI⟩ := C.hInitIn x hx
  have hgI := C.hGen.init C.hXBI
  have hLayI : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.init) :=
    pqCanonLayoutOK C.hReq.1
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hs.2.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + m5PrfDeltaInit n C.R.init.cost ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n := by
    have h0 := C.hHpFin 0 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [hp2Kind_zero] at h0; exact Nat.le_of_add_right_le h0
  have hBoth := natInit_phaseOKG_and_touched_at (I := I)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc C.Ans E C.EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.init)
    (pqCanonHB w nIO + m5PrfDeltaInit n C.R.init.cost)
    (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) 1000000000
    (35 * C.R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 C.rc.init C.R.init)
    hB C.LX C.hLX C.hnX (unitSer w []) (unitSer_t w []) C.R.init hgI le_rfl
    (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut
    hWI hLayI le_rfl hHm0 (C.cIn.encode x) hinI hxEnc hxOK hxFit htDI (unitSer_tS_le w)
    (fun _ => rfl) (Nat.add_le_add_left hExI (35 * C.R.init.cost))
    (by rw [C.hRC]; exact le_rfl) hFitsI
  rw [C.hRC] at hBoth
  dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at hBoth
  refine ⟨?_, ?_⟩
  · dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer]
    rw [C.hRC]; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC]
    exact phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩
  · intro out c_end ho
    dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at ho
    exact hBoth.2 ho

private theorem step_core (C : M5PrfCoreInst W I S b w n hs rIn)
    {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : C.R.σ.denote)
    (t : AuthQuery S) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1
      (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) C.R.σ snap s)
    (hR : C.Reach c0 c1 s) :
    let nIO := authNIO n
    let fuel := stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc C.Ans
      (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
      fuel snap ((authGame S).encQ t) C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × C.R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
            (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1'
            (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
          (ramRunPhase (spec := wireSpec I) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := pos64 hw64
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · exact Nat.succ_le_of_lt (hk0 h0)
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · exact hc1
    · exact Nat.succ_le_of_lt (hk1 h0)
  have hinS := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (le_trans hlen (authNIO_ge_n n))
  have htDS := authQLay_ndesSlopeTD_le hw192 t hlen
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hs.2.2.2.1 hw64 t hinS.1
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then C.tSOn else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then C.respOnMax else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS]; split_ifs
    · exact C.htSOn_max
    · unfold pqCanonTSMax; omega
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hs.2.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩; dsimp only [tS]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen; exact C.hSerOn t r h0 hnoDh hrlen
    · simp only [h0, ↓reduceIte] at hrlen; have := authRSer_tS_le w t hnoDh hrlen; omega
  let E := pqAuthEMF w
  let ρ : Env [C.R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' : hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1' ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n :=
    Nat.le_of_add_right_le (C.hHpFin c0' c1' hc0' hc1')
  have hgS := C.hGen.handleAt C.hXBS
  have hLayS : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.handle) :=
    pqCanonLayoutOK C.hReq.2.1
  let tB := if (authGame S).kind t = 0 then C.tBOn else C.tBOff
  have hPG : ∀ v ∈ gsupp I C.Ans (wireEval C.R.handle ρ), Pser v.1 := fun v hv => by
    obtain ⟨hnoDh, -, hrlen⟩ := C.hStepOut c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR v hv
    exact ⟨hnoDh, hrlen⟩
  have htB_ok : 35 * costAtS C.R.handle ρ + exactX C.Ans E C.EC C.R.handle ρ ≤ tB :=
    C.hStepTB c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1' := by
    dsimp only [c0', c1', tB, tD]; by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left C.hTBOn_delta _
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left C.hTBOff_delta _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t := by
    dsimp only [natHandlePC, tD, tB, tS]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact C.hFuelOn t h0
    · simp only [h0, ↓reduceIte]; exact C.hFuelOff t h0
  have hCodeEq : compilePhase w E C.EC C.rc.step C.R.handle =
      compilePhase w E C.EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) C.R.handle := by
    rw [C.hRC]
    exact compilePhase_natHandlePC_indep_t hw0 E C.EC (pqCanonFB w nIO) (compReq E C.EC C.R.handle) _
      (compLen E C.EC C.R.handle) _ _ tD tS authQLay (layW_authQ hw64) (authRSer w []) 3 C.R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := fun r ⟨hnoDh, _⟩ => by
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n + tS ≤ B_any :=
    le_trans hBS (Nat.le_max_left _ _)
  let pc := natHandlePC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.handle) 0 (compLen E C.EC C.R.handle)
    tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
  have mkStep : ∀ {B_t : ℕ}, pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n + tS ≤ B_t →
      (∀ a ∈ snap.touched, a < B_t) → ∀ {β : Type} (rd : authRT.denote → β) (dec : List Bool → β),
      (∀ r, Pser r → dec ((authRSer w []).bits r) = rd r) →
      PhaseOKG w RAMMacros.none sEnc C.Ans (compilePhase w E C.EC pc C.R.handle)
        (stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t)
        snap ((authGame S).encQ t) C.R.handle ρ id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : authRT.denote × C.R.σ.denote) =>
          dec p.1 = rd v.1 ∧
            NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
              (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1'
              (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.R.σ p.2 v.2) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
          (ramRunPhase (spec := wireSpec I) w RAMMacros.none (compilePhase w E C.EC pc C.R.handle)
            (stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t)
            snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < B_t) := fun {B_t} hB_t hsnap_t {_} rd dec hOut_t =>
    natStep_phaseOKG_and_touched_at (I := I) (B := B_t)
      hw0 RAMMacros.none sEnc C.Ans E C.EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (compReq E C.EC C.R.handle)
      (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0' c1')
      (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (m5PrfKs b n C.sp) (authGame S) t)
      hB_t authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      C.R.handle hgS le_rfl rd dec Pser hPG
      hWS hLayS hΔ_ok hHm' htS_ok hOut_t snap hsnap_t hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok (C.hStepFits c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR)
  refine ⟨by rw [hCodeEq]; exact (mkStep hBS_any hsnap_any ((authCodec S).rdec t)
      ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch out c_end ho => by
      rw [hCodeEq] at ho
      exact (mkStep hBS hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho,
    fun {out c_end} ho => by
      rw [hCodeEq] at ho
      obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
        phaseOKG_q_where_halts_queries w RAMMacros.none sEnc C.Ans (fun _ _ => True) _ _
          snap ((authGame S).encQ t) C.R.handle ρ id _
          (mkStep hBS_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
          (compQFit_true _ _ _) (wireAnsPred C.Ans) (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
      rw [hout_eq, authRSer_bits w [] t (C.hStepOut c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR v hvg).1,
        authGame_decR_encode]⟩

private theorem fin_core (C : M5PrfCoreInst W I S b w n hs rIn)
    {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : C.R.σ.denote) (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 ≤ b.q_total)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1
      (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) C.R.σ snap s)
    (hR : C.Reach c0 c1 s) :
    let nIO := authNIO n
    PhaseOKG w RAMMacros.none sEnc C.Ans C.R0.finishP C.R0.tFin snap
      (C.wire.cAOut.encode bv) C.R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        (C.wire.withBridge (wireBridgeT I)).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
          (ramRunPhase (spec := wireSpec I) w RAMMacros.none C.R0.finishP C.R0.tFin snap
            (C.wire.cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred C.Ans)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none C.R0.finishP C.R0.tFin snap
          (C.wire.cAOut.encode bv)) →
      ∃ o' tail, C.wire.cOut.decode out = some (o', tail)) := by
  have hw0 : 0 < w := pos64 hs.1.1
  let nIO := authNIO n
  have htSF_max := auCk_tSF_max_le nIO
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hs.2.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hinF := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (auCk_cAOut_len_le (S := S) hs.2.1 bv)
  have htDF := boolLay_ndesSlopeTD_le (nIO := nIO) hs.1.2 bv
  have htSF := auCk_boolSer_tS_le w nIO
  let E := pqAuthEMF w
  have hgF := C.hGen.finish C.hXBF
  have hLayF : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.finish) :=
    pqCanonLayoutOK C.hReq.2.2
  have hΔF := C.hHpFin c0 c1 hc0 hc1
  have htBF := Nat.add_le_add_left (C.hFinEx c0 c1 s bv hc0 hc1 hsum hR) (35 * C.R.finish.cost)
  have hFitsF := C.hFinFits c0 c1 s bv hc0 hc1 hsum hR
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E C.EC C.R.finish) C.xFin
    (compLen E C.EC C.R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (boolSer w []) 3
  have hlBF : (compileComp w E C.EC C.R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E C.EC C.R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := C.Ans) (cm := C.R.finish)
    (natDesSerOK_finishVR_at (I := I) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.finish)
      (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
        (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1)
      (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.xFin (compLen E C.EC C.R.finish)
      (35 * C.R.finish.cost + C.xFin) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl (boolSer w [])
      (compileComp w E C.EC C.R.finish pc.offs pc.dst pc.pre.length) hlBF
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp I C.Ans (wireEval C.R.finish (.cons s (.cons bv .nil))))
      (fun _ _ => trivial) hWF hLayF hΔF (fun o _ => htSF o) (fun _ _ => rfl) snap s hInv
      (C.wire.cAOut.encode bv) hinF (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF (fuel := phaseFuel 35 pc C.R.finish) hgF.toGenOKCF pc le_rfl
    snap (C.wire.cAOut.encode bv) (.cons s (.cons bv .nil)) htBF le_rfl id
    (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = (boolSer w []).bits o)
    hdsBits hFitsF
  have hFinTouched := natFin_phaseOKG_and_touched_at (I := I)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc C.Ans E C.EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E C.EC C.R.finish)
    (hp2Kind (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1)
    (pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n) C.xFin (35 * C.R.finish.cost + C.xFin)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (phaseFuel 35 pc C.R.finish)
    hBF boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) C.R.finish hgF le_rfl
    (C.wire.withBridge (wireBridgeT I)).cOut.decodeOut
    (fun _ => True) (b := bv) (s := s) (fun _ _ => trivial) hWF hLayF hΔF (fun o _ => htSF o)
    (fun o _ => by cases o <;> rfl) snap
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer]
    rw [C.hRC]; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC]
    exact phaseOKG_mono_rel hPhaseBits fun p o heq => by rw [heq]; cases o <;> rfl
  · intro hsnap_tch out c_end ho
    dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at ho
    exact (hFinTouched hsnap_tch hInv (C.wire.cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho
  · intro out c_end ho
    dsimp only [R0, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC] at ho
    obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc C.Ans (fun _ _ => True) _ _
        snap (C.wire.cAOut.encode bv) C.R.finish (.cons s (.cons bv .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred C.Ans) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

theorem kernel_eq (C : M5PrfCoreInst W I S b w n hs rIn)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n) :
    let ws := C.wire.withBridge (wireBridgeT I)
    let R_red := withKindFuels C.R0 (m5PrfKs b n C.sp)
    simulateQ (implA I C.Ans) (R_red.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total) =
      simulateQ (implA I C.Ans) (wireRedR C.R (fun _ => oa) x) := by
  let ws := C.wire.withBridge (wireBridgeT I)
  have hK := kernel_eq_phasesR_reach2 C.R w RAMMacros.none sEnc C.Ans
    (fun t => ((authGame S).encQ t).length ≤ n)
    (compilePhase w (pqAuthEMF w) C.EC C.rc.init C.R.init)
    (compilePhase w (pqAuthEMF w) C.EC C.rc.step C.R.handle)
    (compilePhase w (pqAuthEMF w) C.EC C.rc.fin C.R.finish)
    (phaseFuel 35 C.rc.init C.R.init) (phaseFuel 35 C.rc.step C.R.handle)
    (phaseFuel 35 C.rc.fin C.R.finish) (m5PrfKs b n C.sp) ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp) c0 c1
      (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) C.R.σ snap s)
    C.Reach x b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => C.hInitReach x hx v hv)
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv =>
      (C.hStepOut c0 c1 s t hc0 hc1 hklt hk0 hk1 ht hR v hv).2.1)
    (C.init_core x hx).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR =>
      (C.step_core snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv hR => (C.fin_core snap s bv hc0 hc1 hsum hInv hR).1)
    (fun _ => oa) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (implA I C.Ans) (answersIn_implA C.Ans)
  exact hK

theorem chain_halts_and_honestResp (C : M5PrfCoreInst W I S b w n hs rIn) :
    let q_off := b.q_ro + b.q_roRoot
    let nIO := authNIO n
    let R_red := withKindFuels C.R0 (m5PrfKs b n C.sp)
    RAMHandleChainHaltsByKind C.wire R_red w RAMMacros.none 2 b.q_total (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off)
      n nIO (canonSpace S b q_off nIO) C.ansBud ∧
    RAMHandleChainHonestResp C.wire R_red w RAMMacros.none 2 b.q_total (authKindCounts b)
      n C.InHon C.AnsHon := by
  let q_off := b.q_ro + b.q_roRoot; let nIO := authNIO n
  let Sp := canonSpace S b q_off nIO
  let R_red := withKindFuels C.R0 (m5PrfKs b n C.sp)
  let AnsS : AnsPred I := fun g x y =>
    ShortAnsAt (wireSpec I) (C.ansBud ∘ C.e.toQ) ⟨g, x⟩ y ∧ C.Ans g x y
  let Inv := fun (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : C.R.σ.denote) =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    NatInv2Kind w sEnc (pqCanonHB w nIO) (m5PrfDeltaInit n C.R.init.cost)
      (m5PrfDelta0 b n C.sp) (m5PrfDelta1 b n C.sp)
      (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
      (pqCanonHm S b q_off nIO n) C.R.σ snap s
  let Rch := fun (k : ℕ) (rem : Fin 2 → ℕ) (s : C.R.σ.denote) =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    C.Reach (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s
  have hGQ_step : ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      Rch (k + 1) rem s →
      GuardedQueriesWithin I AnsS C.ShortDom (fun _ => 1)
        (pqCanonQKind S b q_off kk) (wireEval C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro k rem s t kk hk hrem hlen ⟨hr0, hr1, hsum, hR2⟩
    fin_cases kk
    · obtain ⟨hlt, hk0, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
      exact C.hStepQ0 _ _ s t (hk0 hk) (Nat.sub_le _ _) hlt hk hlen hR2
    · exact C.hStepQ1 s t hk
  refine ⟨?_, ?_⟩
  · exact handleChainHaltsByKind_of_inv C.wire R_red w RAMMacros.none 2
      b.q_total (authKindCounts b) (pqCanonQFix S b q_off) (pqCanonQKind S b q_off)
      (pqCanonQFix S b q_off) n nIO Sp C.ansBud
      (fun k rem snap => (∀ a ∈ snap.touched, a < Sp) ∧ armGood Inv Rch k rem snap)
      (fun x hx => by
        have hC := C.init_core x hx
        refine ramPhaseHaltsAt_of_phaseOKG_short_wireIso C.e w RAMMacros.none
          sEnc C.Ans C.ShortDom _ _ (pqCanonQFix S b q_off) Sp C.ansBud _ _
          C.R.init (.cons x .nil) id _ _
          (phaseOKG_mono_rel (Rel₂ := fun p z =>
              (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut p.1 = z.1 ∧
                Inv b.q_total (authKindCounts b) p.2 z.2)
            hC.1 fun _ _ ⟨hd, hinv⟩ =>
              ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩)
          C.hShortToAns
          (guardedQueriesWithin_of_queries_zero AnsS C.ShortDom (pqCanonQFix S b q_off) _ _ C.hInitQ0)
          (fun ho => hC.2 ho)
          (fun out _ v ht _ hvg hrel =>
            ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2, le_rfl, le_rfl, by simp,
              by simpa only [Nat.sub_self] using C.hInitReach x hx v hvg⟩))
      (fun k rem snap ⟨hT, s, hI, hRc⟩ bv _ => by
        have hC := C.fin_core snap s bv (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hI.2.2.2 hRc.2.2.2
        refine ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out C.e w RAMMacros.none
          sEnc C.Ans C.ShortDom _ _ (pqCanonQFix S b q_off) Sp C.ansBud snap _
          C.R.finish (.cons s (.cons bv .nil)) id _
          (fun out => ∃ o' tail, C.wire.cOut.decode out = some (o', tail)) _
          hC.1 C.hShortToAns (C.hFinQ _ _ s bv (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hRc.2.2.2)
          (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
          (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩))
      (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen => by
        obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
          rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
        have hC := C.step_core snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
          hI.2.2.2 hRc.2.2.2
        refine ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out C.e w RAMMacros.none
          sEnc C.Ans C.ShortDom _ _ (pqCanonQKind S b q_off kk) Sp C.ansBud snap _
          C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
          (phaseOKG_mono_rel (Rel₂ := fun p v =>
              (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
                Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
            hC.1 fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
          C.hShortToAns (hGQ_step k rem s t kk hk hrem hlen hRc)
          (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
          (fun _ _ v ht hCan _ hvg hrel =>
            ⟨ht, hCan, ht, v.2, hrel.2, hr0', hr1', hsum', by
              rw [he0, he1]
              exact (C.hStepOut _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 v hvg).2.1⟩))
  · let Good_hon := fun k rem (snap : RAMSnapshot numRegs) =>
      ∃ s : C.R.σ.denote, Inv k rem snap s ∧ Rch k rem s ∧ C.HonSt s
    have hLoop : ∀ k rem snap, Good_hon k rem snap →
        RAMHandleLoopHonestResp C.wire R_red w RAMMacros.none 2 n C.AnsHon k rem snap := by
      intro k; induction k with
      | zero => intro _ _ _; trivial
      | succ k ih =>
          rintro rem snap ⟨s, hI, hRc, hSt⟩ t kk hk hrem hlen p hp
          obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
            rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
          have hC := C.step_core snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
            hI.2.2.2 hRc.2.2.2
          have hp' := evalRAMPhase_honest_of_phaseOKG_short_wireIso C.e w
            RAMMacros.none sEnc C.Ans C.ShortDom _ _ (pqCanonQKind S b q_off kk) C.ansBud
            C.AnsHon snap _ C.R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out snap' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              Good_hon k (Function.update rem kk (rem kk - 1)) snap')
            (phaseOKG_mono_rel (Rel₂ := fun p v =>
                (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
                  Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
              hC.1 fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
            C.hAnsHonShort C.hShortToAns (hGQ_step k rem s t kk hk hrem hlen hRc)
            (fun ho => hC.2.2 ho)
            (fun out _ v hCan hvW hvg hrel => by
              obtain ⟨hlenR, hSt'⟩ :=
                C.hStepHon _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 hSt v hvW
              exact ⟨hCan, by have hd : (authGame S).decR t out = (authCodec S).rdec t v.1 := hrel.1
                              rw [hCan, hd]; exact hlenR,
                v.2, hrel.2, ⟨hr0', hr1', hsum', by
                  rw [he0, he1]
                  exact (C.hStepOut _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 v hvg).2.1⟩, hSt'⟩) p hp
          exact ⟨hp'.1, hp'.2.1, ih _ _ hp'.2.2⟩
    intro x hx p₀ hp₀
    have hxFit := C.hInHonLen x hx
    have hC := C.init_core x hxFit
    have hG0 := evalRAMPhase_honest_of_phaseOKG_short_wireIso C.e w
      RAMMacros.none sEnc C.Ans C.ShortDom _ _ (pqCanonQFix S b q_off) C.ansBud
      C.AnsHon (RAMSnapshot.empty numRegs) (C.cIn.encode x)
      C.R.init (.cons x .nil) id _ (fun _ => True)
      (fun _ snap₀ => Good_hon b.q_total (authKindCounts b) snap₀)
      (phaseOKG_mono_rel (Rel₂ := fun p z =>
          (C.wire.withBridge (wireBridgeT I)).cAIn.decodeOut p.1 = z.1 ∧
            Inv b.q_total (authKindCounts b) p.2 z.2)
        hC.1 fun _ _ ⟨hd, hinv⟩ =>
          ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩)
      C.hAnsHonShort C.hShortToAns
      (guardedQueriesWithin_of_queries_zero AnsS C.ShortDom (pqCanonQFix S b q_off) _ _ C.hInitQ0)
      (fun _ => trivial)
      (fun _ _ v _ hvW hvg hrel =>
        ⟨v.2, hrel.2, ⟨le_rfl, le_rfl, by simp,
            by simpa only [Nat.sub_self] using C.hInitReach x hxFit v hvg⟩,
          C.hInitHon x hx v hvW⟩)
      p₀ hp₀
    exact hLoop b.q_total (authKindCounts b) p₀.2 hG0

end M5PrfCoreInst


/-! ## §2. Unified `M5PrfFlavor`, `M5PrfShapePack`, `M5PrfStaticPack`, & `M5PrfArmPack` -/

set_option linter.style.haveILetI false in
/-- Flavor parameters distinguishing the `PrfChainKey` (`ckFlavor`) and `PrfMsgKeys` (`mkFlavor`)
Audit-M5 PRF arms while sharing 100% of the Word-RAM closing engine. -/
structure M5PrfFlavor where
  ιW : Type
  W : OracleSpec.{0, 0} ιW
  ιT : Type
  T : OracleSpec.{0, 0} ιT
  hDomC : BitCodec W.Domain
  hPairC : BitCodec (Σ q : W.Domain, W.Range q)
  I : _root_.ReductionDsl.Iface pqAtomicSig T
  sampFn : ∀ (w : ℕ), 0 < w → SampFn I
  X : Ty pqAtomicSig
  cIn : WireCodec X.denote
  bridge : TargetWireBridge W T
  B_ws : Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec W T I
  ansBr : @Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge
    ιT ιW T I W hDomC hPairC
  capG : I.Tag → ℕ
  ansBud : W.Domain → ℕ
  EC : ∀ (w : ℕ) (hw : 64 ≤ w), ExtCodeC pqAtomicOps (reSampI I (sampFn w (pos64 hw)))
  LX : Lay X
  hLX : ∀ {w : ℕ}, 64 ≤ w → LayW w LX
  hnX : NoListLay LX = true
  InHon : X.denote → Prop
  AnsHon : ∀ q : W.Domain, W.Range q → Prop
  HonAnsR : AnsPred I
  Dom217 : ∀ g : I.Tag, (I.dom g).denote → Prop
  ShortDom : ∀ g : I.Tag, (I.dom g).denote → Prop
  nChal : ℕ
  chalPreds : Fin nChal → W.Domain → Bool
  chalCaps : Setup → QueryBudget → Fin nChal → ℕ
  canonRed : ∀ {S : Setup},
    CostedReduction pqAtomicOps I (authSpec S) (authCodec S) X .unit .bool .bool →
    CostedReduction pqAtomicOps I (authSpec S) (authCodec S) X .unit .bool .bool
  hAnsFin : ∀ (w : ℕ) (hw0 : 0 < w),
    letI := hDomC; letI := hPairC
    GsuppFiniteAll (reSampI I (sampFn w hw0)) (nativeAnsAG (ansBridgeReSamp ansBr (sampFn w hw0)) capG)
  hShortToAns : ∀ (w : ℕ) (hw : 64 ≤ w) g x y, ShortDom g x →
    letI := hDomC; letI := hPairC
    let ws := B_ws.reSamp (sampFn w (pos64 hw))
    letI := ws.domCodec; letI := ws.pairCodec
    ShortAnsAt (wireSpec (reSampI I (sampFn w (pos64 hw))))
      (ansBud ∘ ws.wireIso.toQ) ⟨g, x⟩ y →
    nativeAnsAG (ansBridgeReSamp ansBr (sampFn w (pos64 hw))) capG g x y
  hAnsHonShort : ∀ q a, AnsHon q a →
    letI := hDomC; letI := hPairC
    ShortAnsAt W ansBud q a
  hInHonLen : ∀ (_S : Setup) n x, InHon x → (cIn.encode x).length ≤ authNIO n
  hHonSub : ∀ (w : ℕ) (hw : 64 ≤ w) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI I (sampFn w (pos64 hw)))) α),
    letI := hDomC; letI := hPairC
    let ws := B_ws.reSamp (sampFn w (pos64 hw))
    letI := ws.domCodec; letI := ws.pairCodec
    let e := ws.wireIso
    supportWhere (fun q y => ∃ a, AnsHon (e.toQ q) a ∧ e.ansBack q a = y) oa ⊆
      gsupp (reSampI I (sampFn w (pos64 hw))) HonAnsR oa
  hInitIn : ∀ {S : Setup} {b : QueryBudget} {w n : ℕ} (_hs : UnboundedAuthSide S b w n)
    (x : X.denote), (cIn.encode x).length ≤ authNIO n →
    InOK w (pqCanonHB w (authNIO n)) (cIn.encode x) ∧
    cIn.encode x = layEnc sEnc LX x ∧ LayOK sEnc LX x ∧
    ValFitsW w sEnc X x ∧
    ndesSlopeTD LX w (cIn.encode x).length ≤ 70 * (authNIO n + 1) + 30000

set_option linter.style.haveILetI false in
/-- Re-sampled native answer guard for a flavor `F`. -/
@[expose, reducible] def M5PrfFlavor.Ans (F : M5PrfFlavor) (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI F.I (F.sampFn w hw0)) :=
  letI := F.hDomC; letI := F.hPairC
  nativeAnsAG (ansBridgeReSamp F.ansBr (F.sampFn w hw0)) F.capG

/-- Wire specification for a flavor `F` (defeq to `ckWire`/`mkWire`). -/
@[expose, reducible] def M5PrfFlavor.wire (F : M5PrfFlavor) (S : Setup) :
    TransducerWireSpec (authSpec S) F.W F.T F.X.denote Unit Bool Bool where
  cIn := F.cIn
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := authGame S
  bridge := F.bridge

/-- `PrfChainKey` flavor (`ckSend` & `ckRecv`). -/
@[expose, reducible] noncomputable def ckFlavor : M5PrfFlavor where
  ιW := _
  W := primSpec
  ιT := _
  T := _root_.SignalPqxdh.PrimBaseSpec
  hDomC := inferInstance
  hPairC := inferInstance
  I := pqAuthPrimIface
  sampFn := pqBaseSampFn
  X := .prod (PB 32) (PB 32)
  cIn := nativeWire ([], [])
  bridge := _root_.MainSecurity.RAMBound.unifBridge primSpec
  B_ws := pqAuthPrimWireSecW tightWidths
  ansBr := pqAuthPrimAnsBridge
  capG := auAuthPrimCapG authAnsCap
  ansBud := pqPrimAnsBudget
  EC w hw := pqECNatAuthPrimG w (pos64 hw) authAnsCap
  LX := pbPairLay 32 32
  hLX hw := layW_pbPair (by omega) 32 32
  hnX := rfl
  InHon := CkInHonest
  AnsHon := PrimAnsHonest
  HonAnsR := HonestPrimAnsR
  Dom217 := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
  ShortDom := AuCkShortDom
  nChal := 1
  chalPreds := primChalPreds
  chalCaps S b := ![primQueryBudget S b]
  canonRed R := canonAuthPrimR tightWidths (clampIn1 R)
  hAnsFin w hw0 := auCkAns_gsuppFiniteAll w hw0
  hShortToAns w hw := m5Ck_shortAnsAt_to_auCkAns w (pos64 hw)
  hAnsHonShort := primAnsHonest_shortAnsAt
  hInHonLen S n x hx := ckInHonest_encode_le_authNIO (S := S) n x hx
  hHonSub w hw {_} oa := supportWhere_primHonestR_sub_gsupp (pos64 hw) oa
  hInitIn hs x hx :=
    let hinI := inOK_pqCanonHB_of_len_le (pos64 hs.1.1) hs.2.2.2.2 hx
    let hxEnc : (nativeWire (([] : Bytes), ([] : Bytes))).encode x =
        layEnc sEnc (pbPairLay 32 32) x := (pbPair_layEnc 32 32 x).symm
    ⟨hinI, hxEnc, pbPair_layOK 32 32 x,
      valFitsW_of_noNatList sEnc (pbPairLay 32 32) rfl x (by rw [← hxEnc]; exact hinI.1),
      pbPairLay_ndesSlopeTD_le hs.1.2 hx⟩

/-- `PrfMsgKeys` flavor (`mkSend` & `mkRecv`). -/
@[expose, reducible] noncomputable def mkFlavor : M5PrfFlavor where
  ιW := _
  W := primSpec + prfMsgKeysSpec
  ιT := _
  T := _root_.SignalPqxdh.PrimBaseSpec + prfMsgKeysSpec
  hDomC := inferInstance
  hPairC := inferInstance
  I := pqPrfMkIface
  sampFn := pqBaseSampFn
  X := .unit
  cIn := nativeWire ()
  bridge := _root_.MainSecurity.RAMBound.unifAssocBridge primSpec prfMsgKeysSpec
  B_ws := pqPrfMkWireSecW tightWidths
  ansBr := pqPrfMkAnsBridge
  capG := auPrfMkCapG authAnsCap
  ansBud := pqChalAnsBudget
  EC w hw := pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap
  LX := unitLay
  hLX _ := layW_unit _
  hnX := rfl
  InHon := UnitInHonest
  AnsHon := MkAnsHonest
  HonAnsR := HonestMkAnsR
  Dom217 := AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
  ShortDom := AuMkShortDom
  nChal := 2
  chalPreds := mkChalPreds
  chalCaps S b := ![S.N_recv_tot + 1, primQueryBudget S b]
  canonRed R := canonPrfMkR tightWidths R
  hAnsFin w hw0 := auMkAns_gsuppFiniteAll w hw0
  hShortToAns w hw := auMk_shortAnsAt_to_nativeAnsAG w (ge6_of_ge64 hw)
  hAnsHonShort := mkAnsHonest_shortAnsAt
  hInHonLen _ _ u _ := by cases u; exact Nat.zero_le _
  hHonSub w hw {_} oa := supportWhere_mkHonestR_sub_gsupp (ge6_of_ge64 hw) oa
  hInitIn hs u _ := by
    cases u
    have hbs : (nativeWire ()).encode () = [] := rfl
    exact ⟨inOK_pqCanonHB_of_len_le (pos64 hs.1.1) hs.2.2.2.2 (by rw [hbs]; exact Nat.zero_le _),
      by rw [hbs, unit_layEnc]; rfl, by simp [unitLay, LayOK], trivial,
      by rw [hbs]; simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]
         have := hs.1.2; omega⟩

set_option linter.style.haveILetI false in
/-- Dynamic shape / `exactX` / honest-run obligations for one Audit-M5 PRF arm. -/
structure M5PrfShapePack (F : M5PrfFlavor) (S : Setup)
    (canonR : QueryBudget → (w : ℕ) → (hw : 0 < w) →
      CostedReduction pqAtomicOps (reSampI F.I (F.sampFn w hw))
        (authSpec S) (authCodec S) F.X .unit .bool .bool)
    (sp : QueryBudget → ArmSplitNums) where
  Reach : ∀ b {w} (hw : 0 < w), ℕ → ℕ → (canonR b w hw).σ.denote → Prop
  HonSt : ∀ b {w} (hw : 0 < w), ℕ → (canonR b w hw).σ.denote → Prop
  init_ok : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (x : F.X.denote),
    (F.cIn.encode x).length ≤ authNIO n →
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (F.Ans w hw0) (canonR b w hw0).init (.cons x .nil) ∧
    (∀ (A : AnsPred (reSampI F.I (F.sampFn w hw0)))
      (Q : ∀ g : F.I.Tag, (F.I.dom g).denote → Prop),
      compQFit A Q (canonR b w hw0).init (.cons x .nil)) ∧
    (∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) (F.Ans w hw0)
        (wireEval (canonR b w hw0).init (.cons x .nil)),
      Reach b hw0 n 0 v.2)
  init_exactX : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (x : F.X.denote),
    (F.cIn.encode x).length ≤ authNIO n →
    let hw0 := pos64 hs.1.1
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1)
      (canonR b w hw0).init (.cons x .nil) ≤ 1000000000
  handle_ok : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hsum : c < b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (t : AuthQuery S)
    (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    letI := F.hDomC; letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    letI := ws.domCodec; letI := ws.pairCodec
    let ρ : Env [(canonR b w hw0).σ, (authCodec S).Q] :=
      .cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW w sEnc (F.Ans w hw0) (canonR b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) (F.Ans w hw0)
        (wireEval (canonR b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧ Reach b hw0 n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (F.Ans w hw0) F.Dom217 (canonR b w hw0).handle ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (reSampI F.I (F.sampFn w hw0)))
        (F.ansBud ∘ ws.wireIso.toQ) ⟨g, x⟩ y ∧ F.Ans w hw0 g x y)
      F.ShortDom (canonR b w hw0).handle ρ
  handle_exactX : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hsum : c < b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (t : AuthQuery S)
    (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1)
      (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
          (8800 * (sp b).cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (10800 * (sp b).cOff + 30 * (n + 1) + 400000000)
  finish_ok : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hc : c ≤ b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (bv : Bool),
    let hw0 := pos64 hs.1.1
    letI := F.hDomC; letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    letI := ws.domCodec; letI := ws.pairCodec
    let ρ : Env [(canonR b w hw0).σ, .bool] := .cons s (.cons bv .nil)
    compFitsW w sEnc (F.Ans w hw0) (canonR b w hw0).finish ρ ∧
    compQFit (F.Ans w hw0) F.Dom217 (canonR b w hw0).finish ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (reSampI F.I (F.sampFn w hw0)))
        (F.ansBud ∘ ws.wireIso.toQ) ⟨g, x⟩ y ∧ F.Ans w hw0 g x y)
      F.ShortDom (canonR b w hw0).finish ρ
  finish_exactX : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hc : c ≤ b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (bv : Bool),
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1)
      (canonR b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1))
  stHon_init : ∀ {b w n} (hs : UnboundedAuthSide S b w n) (x : F.X.denote),
    F.InHon x →
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) F.HonAnsR
      (wireEval (canonR b w hw0).init (.cons x .nil)),
    HonSt b hw0 n v.2
  stHon_step : ∀ {b w n c} (hs : UnboundedAuthSide S b w n)
    (_hsum : c < b.q_total)
    {s : (canonR b w (pos64 hs.1.1)).σ.denote}
    (_hR : Reach b (pos64 hs.1.1) n c s) (_hH : HonSt b (pos64 hs.1.1) n s)
    (t : AuthQuery S) (_ht : ((authGame S).encQ t).length ≤ n),
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) F.HonAnsR
      (wireEval (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonSt b hw0 n v.2

set_option linter.style.haveILetI false in
/-- Static cost, `compReq`, and offline-guard obligations for one Audit-M5 PRF arm. -/
structure M5PrfStaticPack (F : M5PrfFlavor) (S : Setup)
    (canonR : QueryBudget → (w : ℕ) → (hw : 0 < w) →
      CostedReduction pqAtomicOps (reSampI F.I (F.sampFn w hw))
        (authSpec S) (authCodec S) F.X .unit .bool .bool)
    (sp : QueryBudget → ArmSplitNums) where
  compReq_le : ∀ b {w : ℕ} (hw : 64 ≤ w),
    let EC := F.EC w hw
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (canonR b w (pos64 hw)).finish ≤ 2000000
  hp_fix_le : ∀ b {w : ℕ} (hw : 0 < w),
    35 * ((canonR b w hw).init.cost + (canonR b w hw).finish.cost) ≤
      10850 * (sp b).cFix + 200000000
  costAtS_on_le : ∀ b w (hw : 0 < w) (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
    authQueryKind t = 0 →
    35 * costAtS (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (sp b).cOn
  costAtS_off_le : ∀ b w (hw : 0 < w) (s : (canonR b w hw).σ.denote) (t : AuthQuery S),
    authQueryKind t = 1 →
    35 * costAtS (canonR b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (sp b).cOff
  handle_kind1_guarded : ∀ b w (hw : 64 ≤ w),
    let hw0 := pos64 hw
    letI := F.hDomC; letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    letI := ws.domCodec; letI := ws.pairCodec
    ∀ (s : (canonR b w hw0).σ.denote) (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (reSampI F.I (F.sampFn w hw0))
        (fun g x y => ShortAnsAt (wireSpec (reSampI F.I (F.sampFn w hw0)))
          (F.ansBud ∘ ws.wireIso.toQ) ⟨g, x⟩ y ∧ F.Ans w hw0 g x y)
        F.ShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))

set_option linter.style.haveILetI false in
/-- Unified Word-RAM closing bundle for all 4 Audit-M5 PRF arms (`ckSend`, `ckRecv`, `mkSend`,
`mkRecv`). -/
structure M5PrfArmPack (F : M5PrfFlavor) (S : Setup) where
  P0 : QueryBudget → CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S)
    F.X .unit .bool .bool
  PH : QueryBudget → CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S)
    F.X .unit .bool .bool
  sp : QueryBudget → ArmSplitNums
  L1 : ℕ
  L2 : ℕ
  L3 : ℕ
  W_sum : ℕ
  Q_raw : ℕ
  H_raw : ℕ
  hL1 : L1 ≤ 2 ^ 22
  hL2 : L2 ≤ 2 ^ 22
  hL3 : L3 ≤ 2 ^ 22
  hDesc : 256 * (3 * (12 + 48) + (L1 + L2 + L3) * 73 + W_sum) ≤ 2 ^ 38
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  redOf : QueryBudget → {w : ℕ} → 64 ≤ w → ℕ → OracleRAMTransducer
  natRC : QueryBudget → {w : ℕ} → 64 ≤ w → ℕ → RedCode
  canonR : QueryBudget → (w : ℕ) → (hw : 0 < w) →
    CostedReduction pqAtomicOps (reSampI F.I (F.sampFn w hw))
      (authSpec S) (authCodec S) F.X .unit .bool .bool
  canonR_eq : ∀ b w (hw : 0 < w), canonR b w hw = reSampR (F.sampFn w hw) (F.canonRed (PH b))
  natRC_eq : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ),
    let nIO := authNIO n
    let mOn := authKindCounts b 0
    let FB := wordsFor w nIO + 2
    let HB := FB + 3 + 2000000
    natRC b hw n =
      _root_.Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC (pos64 hw) (pqAuthEMF w)
        (F.EC w hw) (canonR b w (pos64 hw))
        FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (1000000000 + 500000000 * (mOn * (mOn + 1)))
        (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
        (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
        F.LX (F.hLX hw) (unitSer w []) authQLay (layW_authQ hw) (authRSer w [])
        boolLay (layW_bool w) (boolSer w []) 3
  redOf_eq : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ),
    redOf b hw n =
      withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (F.EC w hw) (canonR b w (pos64 hw)) (natRC b hw n))
        (m5PrfKs b n (sp b))
  red_of_ge64 : ∀ b {w : ℕ} (hw : 64 ≤ w) (n : ℕ), red b w n = redOf b hw n
  rawStats : ∀ {b w n} (hs : UnboundedAuthSide S b w n),
    RawStats1 (2 ^ 22) L1 L2 L3 W_sum Q_raw H_raw 0 (redOf b hs.1.1 n)
  tight : ∀ {b w n}, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  redGenOK : ∀ b {w n} (hs : UnboundedAuthSide S b w n),
    let hw0 := pos64 hs.1.1
    letI := F.hDomC; letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    letI := ws.domCodec; letI := ws.pairCodec
    RedGenOK1HT (I := reSampI F.I (F.sampFn w hw0)) 35 w RAMMacros.none sEnc (F.Ans w hw0)
      (pqAuthEMF w) (F.EC w hs.1.1) (canonR b w hw0)
  fuels_ok : ∀ b {w n} (hs : UnboundedAuthSide S b w n),
    let R := redOf b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n))
  hp_split_le : ∀ b,
    (sp b).cFix + authKindCounts b 0 * (sp b).cOn + authKindCounts b 1 * (sp b).cOff ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)
  init_queries_zero : ∀ b w (hw : 0 < w),
    (canonR b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0
  finish_queries_le : ∀ b w (hw : 0 < w),
    (canonR b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot)
  handle_queries_le : ∀ b w (hw : 0 < w),
    (canonR b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0
  wireRedR_queryCaps : ∀ {b w n} (hs : UnboundedAuthSide S b w n)
    {oa : OracleComp (unifSpec + authSpec S) Bool},
    AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa →
    AuthAdvOK S b oa →
    ∀ (x : F.X.denote), F.InHon x → ∀ j : Fin F.nChal,
      IsQueryBoundP
        (wireRedR (reSampR (F.sampFn w (pos64 hs.1.1)) (F.canonRed (PH b))) (fun _ => oa) x)
        (fun q => wirePred (F.B_ws.reSamp (F.sampFn w (pos64 hs.1.1))) (F.chalPreds j) q = true)
        (F.chalCaps S b j)
  stat : M5PrfStaticPack F S canonR sp
  shape : M5PrfShapePack F S canonR sp

namespace M5PrfArmPack

variable {F : M5PrfFlavor} {S : Setup} (P : M5PrfArmPack F S)

set_option linter.style.haveILetI false in
private def toInst {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    let hw0 := pos64 hs.1.1
    letI := F.hDomC; letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    @M5PrfCoreInst F.ιW F.ιT F.W F.T F.hDomC F.hPairC
      (reSampI F.I (F.sampFn w hw0)) ws.domCodec ws.pairCodec S b w n hs F.X := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  letI := F.hDomC; letI := F.hPairC
  let ws := F.B_ws.reSamp (F.sampFn w hw0)
  letI := ws.domCodec; letI := ws.pairCodec
  have hXB : ∀ {Γ t} (cm : Comp pqAtomicOps (reSampI F.I (F.sampFn w hw0)) Γ t),
      CompXB (F.Ans w hw0) (pqAuthEMF w) (F.EC w hw64) cm
        (exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hw64) cm) :=
    fun cm => compXB_exactX _ _ _ (F.hAnsFin w hw0) cm
  exact
    { e := ws.wireIso
      cIn := F.cIn
      bridge := F.bridge
      ansBud := F.ansBud
      InHon := F.InHon
      AnsHon := F.AnsHon
      Ans := F.Ans w hw0
      ShortDom := F.ShortDom
      EC := F.EC w hw64
      R := P.canonR b w hw0
      rc := P.natRC b hw64 n
      sp := P.sp b
      xFin := 1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))
      tSOn := 480005010
      respOnMax := 20000000
      tBOn := min (35 * (P.canonR b w hw0).handle.cost +
          (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * (P.sp b).cOn + 4000000000 * (authKindCounts b 0 + 1) +
          5800000000 + 150 * (n + 1))
      tBOff := min (35 * (P.canonR b w hw0).handle.cost +
          (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * (P.sp b).cOff + 30 * (n + 1) + 400000000)
      LX := F.LX
      hLX := F.hLX hw64
      hnX := F.hnX
      Reach := fun c0 c1 s => P.shape.Reach b hw0 n (c0 + c1) s
      HonSt := P.shape.HonSt b hw0 n
      hRC := P.natRC_eq b hw64 n
      hGen := P.redGenOK b hs
      hXBI := hXB _
      hXBS := hXB _
      hXBF := hXB _
      hReq := P.stat.compReq_le b hw64
      hHpFin := fun _ _ hc0 hc1 => m5Prf_hp2Kind_add_fin_le_hm hs (P.sp b)
        (P.stat.hp_fix_le b hw0) (P.hp_split_le b) hc0 hc1
      htSOn_max := by unfold pqCanonTSMax; omega
      hSerOn := fun t r _ hnoDh hrlen => by have := authRSer_tS_le w t hnoDh hrlen; omega
      hTBOn_delta := m5Prf_tB_on_le_delta0 b n _ (P.sp b) (Nat.min_le_right _ _)
      hTBOff_delta := m5Prf_tB_off_le_delta1 b n _ (P.sp b) (Nat.min_le_right _ _)
      hFuelOn := fun t h0 => by
        rw [P.natRC_eq b hw64 n]
        exact m5Prf_stepFuel_ge_on S b n (P.canonR b w hw0).handle.cost (P.sp b) t h0
      hFuelOff := fun t h0 => by
        rw [P.natRC_eq b hw64 n]
        exact m5Prf_stepFuel_ge_off S b n (P.canonR b w hw0).handle.cost (P.sp b) t h0
      hInitIn := fun x hx =>
        let ⟨h1, h2, h3, h4, h5⟩ := F.hInitIn hs x hx
        ⟨h1, h2, h3, h4, h5, P.shape.init_exactX hs x hx, (P.shape.init_ok hs x hx).1⟩
      hStepFits := fun _ _ _ t _ _ hlt _ _ hlen hR => (P.shape.handle_ok hs hlt hR t hlen).1
      hStepOut := fun c0 c1 _ t _ _ hlt _ _ hlen hR v hv => by
        obtain ⟨hnoDh, hR', h2e7, h3k⟩ := (P.shape.handle_ok hs hlt hR t hlen).2.1 v hv
        refine ⟨hnoDh, ?_, ?_⟩
        · have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
              (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by
            split_ifs <;> omega
          rwa [heq]
        · by_cases h0 : (authGame S).kind t = 0
          · simp only [h0, ↓reduceIte]; exact h2e7
          · simp only [h0, ↓reduceIte]; exact h3k ((authGame_kind_Zero_or_One S t).2.mp h0).2
      hStepTB := fun _ _ s t _ _ hlt _ _ hlen hR => by
        have hCostUnif := Nat.mul_le_mul_left 35
          (costAtS_le_cost (P.canonR b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        have hxS := P.shape.handle_exactX hs hlt hR t hlen
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte] at hxS ⊢
          have hc_on := P.stat.costAtS_on_le b w hw0 s t ((authGame_kind_Zero_or_One S t).1.mp h0)
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            (le_trans (Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _)))
              (auCk_tB_on_sum_le (P.sp b).cOn (authKindCounts b 0) n))
        · simp only [h0, ↓reduceIte] at hxS ⊢
          have hc_off := P.stat.costAtS_off_le b w hw0 s t
            ((authGame_kind_Zero_or_One S t).2.mp h0).2
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            (le_trans (Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _)))
              (auCk_tB_off_sum_le (P.sp b).cOff n))
      hFinFits := fun _ _ _ bv _ _ hsum hR => (P.shape.finish_ok hs hsum hR bv).1
      hFinEx := fun _ _ _ bv _ _ hsum hR => P.shape.finish_exactX hs hsum hR bv
      hShortToAns := F.hShortToAns w hw64
      hAnsHonShort := F.hAnsHonShort
      hInHonLen := F.hInHonLen S n
      hInitQ0 := P.init_queries_zero b w hw0
      hFinQ := fun _ _ _ bv _ _ hsum hRc =>
        guardedQueriesWithin_of_compQFit_le (I₁ := reSampI F.I (F.sampFn w hw0)) _ F.ShortDom _ _
          (P.finish_queries_le b w hw0) (P.shape.finish_ok hs hsum hRc bv).2.2
      hStepQ0 := fun _ _ _ t _ _ hlt _ hlen hRc =>
        guardedQueriesWithin_of_compQFit_le (I₁ := reSampI F.I (F.sampFn w hw0)) _ F.ShortDom _ _
          (P.handle_queries_le b w hw0) (P.shape.handle_ok hs hlt hRc t hlen).2.2.2
      hStepQ1 := P.stat.handle_kind1_guarded b w hw64
      hInitReach := fun x hx v hvg => (P.shape.init_ok hs x hx).2.2 v hvg
      hInitHon := fun x hx v hvW => P.shape.stHon_init hs x hx v (F.hHonSub w hw64 _ hvW)
      hStepHon := fun _ _ _ t _ _ hlt _ _ hlen hR hSt v hvW =>
        P.shape.stHon_step hs hlt hR hSt t hlen v (F.hHonSub w hw64 _ hvW) }

set_option linter.style.haveILetI false in
private theorem kernel_of {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (x : F.X.denote) (hHon : F.InHon x) :
    letI := F.hDomC; letI := F.hPairC
    KernelSim1 F.B_ws (F.sampFn w (pos64 hs.1.1)) (nativeAnsAG F.ansBr F.capG)
      (F.canonRed (P.PH b)) (F.wire S) (P.red b w n) w b.q_total oa x := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  letI := F.hDomC; letI := F.hPairC
  let f := F.sampFn w hw0
  letI := F.B_ws.domCodec; letI := F.B_ws.pairCodec
  letI := (F.B_ws.reSamp f).domCodec; letI := (F.B_ws.reSamp f).pairCodec
  rw [P.red_of_ge64 b hw64 n, P.redOf_eq b hw64 n]
  unfold KernelSim1 KernelSim1Aux
  have hK := (P.toInst hs).kernel_eq hQ hQ0 hQ1 hFit x (F.hInHonLen S n x hHon)
  have hA : F.Ans w hw0 = nativeAnsAG F.ansBr F.capG :=
    nativeAnsAG_reSamp_eq F.ansBr f F.capG
  rw [← hA]
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, toInst] at hK
  simp only [P.canonR_eq] at hK ⊢
  exact hK

private theorem dom_gen {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (Ans' : AnsPred F.I) (AnsJ : AnsPred (reSampI F.I (F.sampFn w (pos64 hs.1.1))))
    (hAJ : AnsJ = (Ans' : AnsPred (reSampI F.I (F.sampFn w (pos64 hs.1.1)))))
    (hToAns : ∀ g x y, AnsJ g x y → F.Ans w (pos64 hs.1.1) g x y)
    (Q_dom : ∀ g : F.I.Tag, (F.I.dom g).denote → Prop)
    (hStepQ : ∀ c0 c1 s t, c0 + c1 < b.q_total → ((authGame S).encQ t).length ≤ n →
      P.shape.Reach b (pos64 hs.1.1) n (c0 + c1) s →
      compQFit (I := reSampI F.I (F.sampFn w (pos64 hs.1.1))) AnsJ Q_dom
        (P.canonR b w (pos64 hs.1.1)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinQ : ∀ c0 c1 s bv, c0 + c1 ≤ b.q_total → P.shape.Reach b (pos64 hs.1.1) n (c0 + c1) s →
      compQFit (I := reSampI F.I (F.sampFn w (pos64 hs.1.1))) AnsJ Q_dom
        (P.canonR b w (pos64 hs.1.1)).finish (.cons s (.cons bv .nil)))
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : Computational.Proofs.WordRAM.Compile.CompileSim.AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (x : F.X.denote) (hx : (F.cIn.encode x).length ≤ authNIO n) :
    CanonDom1 (F.sampFn w (pos64 hs.1.1)) Ans' Q_dom (F.canonRed (P.PH b)) oa x := by
  have hw0 : 0 < w := pos64 hs.1.1
  refine canonDom1_of_eq_reSampR (F.sampFn w hw0) rfl Ans' Q_dom (F.canonRed (P.PH b))
    (P.canonR b w hw0) (heq_of_eq (P.canonR_eq b w hw0)) oa x AnsJ (heq_of_eq hAJ) Q_dom HEq.rfl ?_
  exact wireRedR_queriesWithin_reach2 (I := reSampI F.I (F.sampFn w hw0)) AnsJ Q_dom
    (P.canonR b w hw0) (authGame S) (fun t => ((authGame S).encQ t).length ≤ n)
    (fun c0 c1 s => P.shape.Reach b hw0 n (c0 + c1) s) x b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (P.shape.init_ok hs x hx).2.2 v (gsupp_mono_ans hToAns _ hv))
    (fun c0 c1 s t hklt _ _ _ _ ht hRc v hv => by
      have h1 := ((P.shape.handle_ok hs hklt hRc t ht).2.1 v (gsupp_mono_ans hToAns _ hv)).2.1
      have heq : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
          (c1 + if (authGame S).kind t = 0 then 0 else 1) = c0 + c1 + 1 := by split_ifs <;> omega
      rwa [heq])
    ((P.shape.init_ok hs x hx).2.1 AnsJ Q_dom)
    (fun c0 c1 t s hklt _ _ _ _ ht hRc => hStepQ c0 c1 s t hklt ht hRc)
    (fun c0 c1 s bv _ _ hsum hRc => hFinQ c0 c1 s bv hsum hRc) oa hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
private theorem dom_2_17 {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (x : F.X.denote) (hHon : F.InHon x) :
    letI := F.hDomC; letI := F.hPairC
    CanonDom1 (F.sampFn w (pos64 hs.1.1)) (nativeAnsAG F.ansBr F.capG) F.Dom217
      (F.canonRed (P.PH b)) A.1.run x := by
  have hw0 : 0 < w := pos64 hs.1.1
  letI := F.hDomC; letI := F.hPairC
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact P.dom_gen hs (nativeAnsAG F.ansBr F.capG) (F.Ans w hw0)
    (nativeAnsAG_reSamp_eq F.ansBr (F.sampFn w hw0) F.capG) (fun _ _ _ h => h) F.Dom217
    (fun _ _ _ t hklt ht hR => (P.shape.handle_ok hs hklt hR t ht).2.2.1)
    (fun _ _ _ bv hsum hR => (P.shape.finish_ok hs hsum hR bv).2.1)
    A.1.run hQ hQ0 hQ1 hFit x (F.hInHonLen S n x hHon)

set_option linter.style.haveILetI false in
/-- Closes `Res1ForAbstract (2 ^ 38)` for any `M5PrfArmPack F S`. -/
theorem toRes1 {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    letI := F.hDomC; letI := F.hPairC
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      F.ansBud F.InHon F.AnsHon F.chalPreds (F.chalCaps S b) (F.wire S)
      (P.red b w n) (AuthAdvOK S b) := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  letI := F.hDomC; letI := F.hPairC
  rw [P.red_of_ge64 b hw64 n]
  obtain ⟨hf1, hf2, hf3⟩ := P.fuels_ok b hs
  have hCH :
      let q_off := b.q_ro + b.q_roRoot
      RAMHandleChainHaltsByKind (F.wire S) (P.redOf b hw64 n) w RAMMacros.none 2
        b.q_total (authKindCounts b) (pqCanonQFix S b q_off) (pqCanonQKind S b q_off)
        (pqCanonQFix S b q_off) n (authNIO n) (canonSpace S b q_off (authNIO n)) F.ansBud ∧
      RAMHandleChainHonestResp (F.wire S) (P.redOf b hw64 n) w RAMMacros.none 2
        b.q_total (authKindCounts b) n F.InHon F.AnsHon := by
    rw [P.redOf_eq b hw64 n]
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    letI := ws.domCodec; letI := ws.pairCodec
    exact (P.toInst hs).chain_halts_and_honestResp
  refine authM5_res1_of_raw (P.rawStats hs) ⟨hf1, hf2, hf3, hCH.1, hCH.2, ?_⟩
    P.hL1 P.hL2 P.hL3 P.hDesc
  · intro x hHon _ oa hAdv hOK j
    let f : SampFn F.I := F.sampFn w hw0
    let ws := F.B_ws.reSamp f
    letI := ws.domCodec; letI := ws.pairCodec
    obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
    have hSim := P.kernel_of hs hQ hQ0 hQ1 hFit x hHon
    rw [P.red_of_ge64 b hw64 n] at hSim
    let AnsP : AnsPred F.I := fun g x' y =>
      (∃ a : F.W.Range (F.B_ws.toQ g x'),
        ShortAnsAt F.W F.ansBud (F.B_ws.toQ g x') a ∧ F.B_ws.ansBack g x' a = y) ∧
      nativeAnsAG F.ansBr F.capG g x' y
    have hImp : ∀ g x' y, AnsP g x' y →
        ShortAnsAt (wireSpec (reSampI F.I f)) (F.ansBud ∘ ws.wireIso.toQ) ⟨g, x'⟩ y ∧
        F.Ans w hw0 g x' y := by
      rintro g x' y ⟨⟨a, ha, rfl⟩, hn⟩
      have heq := nativeAnsAG_reSamp_eq F.ansBr f F.capG
      exact ⟨(shortAnsAt_wireIso_iff ws.wireIso F.ansBud ⟨g, x'⟩ a).mp ha,
        cast (congrFun (congrFun (congrFun heq.symm g) x') _) hn⟩
    have hDom : CanonDom1 f AnsP F.ShortDom (F.canonRed (P.PH b)) oa x :=
      P.dom_gen hs AnsP AnsP rfl (fun g x' y h => (hImp g x' y h).2) F.ShortDom
        (fun _ _ _ t hklt ht hR => compQFit_mono_ans_dom (I := reSampI F.I f) hImp (fun _ _ h => h)
          (P.canonR b w hw0).handle _ (P.shape.handle_ok hs hklt hR t ht).2.2.2)
        (fun _ _ _ bv hsum hR => compQFit_mono_ans_dom (I := reSampI F.I f) hImp (fun _ _ h => h)
          (P.canonR b w hw0).finish _ (P.shape.finish_ok hs hsum hR bv).2.2)
        oa hQ hQ0 hQ1 hFit x (F.hInHonLen S n x hHon)
    exact isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short F.B_ws f
      (nativeAnsAG F.ansBr F.capG) F.ShortDom F.ansBud (F.chalPreds j)
      (F.canonRed (P.PH b)) (F.wire S) (P.redOf b hw64 n) w b.q_total oa x
      (fun g x' a hq ha => by
        have h1 := F.hShortToAns w hw64 g x' (F.B_ws.ansBack g x' a) hq
          ((shortAnsAt_wireIso_iff ws.wireIso F.ansBud ⟨g, x'⟩ a).mp ha)
        have heq := nativeAnsAG_reSamp_eq F.ansBr f F.capG
        exact cast (congrFun (congrFun (congrFun heq g) x') _) h1)
      hSim hDom (P.wireRedR_queryCaps hs hAdv hOK x hHon j)

/-- Helper supplying `wireRedR_queryCaps` for `ckFlavor` directly from `q_prim`. -/
theorem ck_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (PH : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (hq : PH.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (x : Bytes × Bytes) (j : Fin 1) :
    IsQueryBoundP
      (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1)) (ckFlavor.canonRed PH)) (fun _ => oa) x)
      (fun q => wirePred (ckFlavor.B_ws.reSamp (pqBaseSampFn w (pos64 hs.1.1)))
        (ckFlavor.chalPreds j) q = true)
      (ckFlavor.chalCaps S b j) :=
  au_ck_wireRedR_queryCaps (pos64 hs.1.1) (clampIn1 PH)
    ((totalQueries_clampIn1 _ _ PH b.q_total).trans_le hq) oa hAdv.1 x j

/-- Closes `PrfChainKey` advantage equality for any `M5PrfArmPack ckFlavor S`. -/
theorem toCkAdvEq (P : M5PrfArmPack ckFlavor S)
    (hRng : ∀ b, RedQueriesIn (AuthPTagInRange tightWidths) (P.PH b))
    (hQPrim : ∀ b, (P.PH b).totalQueries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hElim : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b) (a c : Bytes),
      simulateQ (primElim0 P') ((P.PH b).eval (fun _ => A.1.run) (a, c)) =
        simulateQ (primElim0 P') ((P.P0 b).eval (fun _ => A.1.run) (a, c)))
    {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (P' : Primitives) (hP : CryptoWellFormedPrimitivesδ P') (hSpqr : SpqrOutBoundedLinear P') :
    PrfChainKey P' (ckAdvOf w (P.red b w n) (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
      PrfChainKey P'
        { dist := fun mkSeed ck => (P.P0 b).eval (fun _ => A.1.run) (mkSeed, ck)
          q_prf := 1
          q_prim := primQueryBudget S b } := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact authM5_ck_adv_eq hs.1 (P.P0 b) (P.PH b) (hRng b) hP hSpqr
    (fun a c hac => P.kernel_of hs hQ hQ0 hQ1 hFit (a, c) hac)
    (fun a c hac => P.dom_2_17 hs A hFit (a, c) hac)
    (hElim b P' A)
    (fun a c => ((P.PH b).queryBound_eval (fun q => isPrimQuery₀ q = true)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight (fun _ _ _ => Nat.le_refl 1)
      (fun n => (OracleComp.isQueryBoundP_query_iff (spec := _root_.SignalPqxdh.PrimBaseSpec)
        (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h))
      (fun _ => A.1.run) b.q_total
      (fun _ => isQueryBoundP_mono_pred _
        (fun q hq => by cases q <;> simp [ReductionDsl.isGameQuery] at hq ⊢) hQ)
      (a, c)).mono (hQPrim b))

/-- Closes `PrfMsgKeys` advantage equality for any `M5PrfArmPack mkFlavor S`. -/
theorem toMkAdvEq (P : M5PrfArmPack mkFlavor S)
    (hRng : ∀ b, RedQueriesIn (PrfMkTagInRange tightWidths) (P.PH b))
    (hQPrim : ∀ b, (P.PH b).totalQueries _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hQPrf : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      IsQueryBoundP ((P.P0 b).eval (fun _ => A.1.run) ())
        (fun q => q.isRight = true) (S.N_recv_tot + 1))
    (hElim : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b),
      simulateQ (primElimL prfMsgKeysSpec P') ((P.PH b).eval (fun _ => A.1.run) ()) =
        simulateQ (primElimL prfMsgKeysSpec P') ((P.P0 b).eval (fun _ => A.1.run) ()))
    {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (P' : Primitives) (hP : CryptoWellFormedPrimitivesδ P') (hSpqr : SpqrOutBoundedLinear P') :
    PrfMsgKeys P' (mkAdvOf w (P.red b w n) (authGame S) A.1.run b.q_total
        (S.N_recv_tot + 1) (primQueryBudget S b)) =
      PrfMsgKeys P'
        { run := (P.P0 b).eval (fun _ => A.1.run) ()
          q_prf := S.N_recv_tot + 1
          q_prim := primQueryBudget S b } := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact authM5_mk_adv_eq hs.1 (P.P0 b) (P.PH b) (hRng b) hP hSpqr
    (P.kernel_of hs hQ hQ0 hQ1 hFit () trivial) (P.dom_2_17 hs A hFit () trivial)
    (hElim b P' A)
    (((P.PH b).queryBound_eval (fun q => isPrimQuery q = true)
      _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight samplerZeroQueryWeight
      (fun g _ hx => by
        rcases g with _ | _
        · simp [_root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight]
        · simp [isPrimQuery] at hx)
      (fun n => by
        change IsQueryBoundP (liftM (OracleSpec.query
          (spec := _root_.SignalPqxdh.PrimBaseSpec + prfMsgKeysSpec) (.inl (.inl n))) :
          OracleComp (_root_.SignalPqxdh.PrimBaseSpec + prfMsgKeysSpec) _)
          (fun qr => isPrimQuery qr = true) 0
        rw [OracleComp.isQueryBoundP_query_iff]; simp [isPrimQuery])
      (fun _ => A.1.run) b.q_total
      (fun _ => isQueryBoundP_mono_pred _
        (fun q hq => by cases q <;> simp [ReductionDsl.isGameQuery] at hq ⊢) hQ)
      ()).mono (hQPrim b))
    (hQPrf b A)

/-- Builds `AuthM5CkSendCert S` from a `ckFlavor` arm pack. -/
def toCkSendCert (P : M5PrfArmPack ckFlavor S)
    (hRng : ∀ b, RedQueriesIn (AuthPTagInRange tightWidths) (P.PH b))
    (hQPrim : ∀ b, (P.PH b).totalQueries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hElim : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b) (a c : Bytes),
      simulateQ (primElim0 P') ((P.PH b).eval (fun _ => A.1.run) (a, c)) =
        simulateQ (primElim0 P') ((P.P0 b).eval (fun _ => A.1.run) (a, c)))
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { dist := fun mkSeed ck => (P.P0 b).eval (fun _ => A.1.run) (mkSeed, ck)
        q_prf := 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.ckSend b A) :
    AuthM5CkSendCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by
    rw [← hEval b A]; exact P.toCkAdvEq hRng hQPrim hElim hs A hFit P' hP hSpqr

/-- Builds `AuthM5CkRecvCert S` from a `ckFlavor` arm pack. -/
def toCkRecvCert (P : M5PrfArmPack ckFlavor S)
    (hRng : ∀ b, RedQueriesIn (AuthPTagInRange tightWidths) (P.PH b))
    (hQPrim : ∀ b, (P.PH b).totalQueries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hElim : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b) (a c : Bytes),
      simulateQ (primElim0 P') ((P.PH b).eval (fun _ => A.1.run) (a, c)) =
        simulateQ (primElim0 P') ((P.P0 b).eval (fun _ => A.1.run) (a, c)))
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { dist := fun mkSeed ck => (P.P0 b).eval (fun _ => A.1.run) (mkSeed, ck)
        q_prf := 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.ckRecv b A) :
    AuthM5CkRecvCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by
    rw [← hEval b A]; exact P.toCkAdvEq hRng hQPrim hElim hs A hFit P' hP hSpqr

/-- Builds `AuthM5MkSendCert S` from a `mkFlavor` arm pack. -/
def toMkSendCert (P : M5PrfArmPack mkFlavor S)
    (hRng : ∀ b, RedQueriesIn (PrfMkTagInRange tightWidths) (P.PH b))
    (hQPrim : ∀ b, (P.PH b).totalQueries _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hQPrf : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      IsQueryBoundP ((P.P0 b).eval (fun _ => A.1.run) ())
        (fun q => q.isRight = true) (S.N_recv_tot + 1))
    (hElim : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b),
      simulateQ (primElimL prfMsgKeysSpec P') ((P.PH b).eval (fun _ => A.1.run) ()) =
        simulateQ (primElimL prfMsgKeysSpec P') ((P.P0 b).eval (fun _ => A.1.run) ()))
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { run := (P.P0 b).eval (fun _ => A.1.run) ()
        q_prf := S.N_recv_tot + 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.mkSend b A) :
    AuthM5MkSendCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by
    rw [← hEval b A]; exact P.toMkAdvEq hRng hQPrim hQPrf hElim hs A hFit P' hP hSpqr

/-- Builds `AuthM5MkRecvCert S` from a `mkFlavor` arm pack. -/
def toMkRecvCert (P : M5PrfArmPack mkFlavor S)
    (hRng : ∀ b, RedQueriesIn (PrfMkTagInRange tightWidths) (P.PH b))
    (hQPrim : ∀ b, (P.PH b).totalQueries _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (hQPrf : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      IsQueryBoundP ((P.P0 b).eval (fun _ => A.1.run) ())
        (fun q => q.isRight = true) (S.N_recv_tot + 1))
    (hElim : ∀ b (P' : Primitives) (A : BoundedAdv (AuthAdversary S) b),
      simulateQ (primElimL prfMsgKeysSpec P') ((P.PH b).eval (fun _ => A.1.run) ()) =
        simulateQ (primElimL prfMsgKeysSpec P') ((P.P0 b).eval (fun _ => A.1.run) ()))
    (hEval : ∀ b (A : BoundedAdv (AuthAdversary S) b),
      { run := (P.P0 b).eval (fun _ => A.1.run) ()
        q_prf := S.N_recv_tot + 1
        q_prim := primQueryBudget S b } =
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily S).R.eval.mkRecv b A) :
    AuthM5MkRecvCert S where
  red := P.red
  tight _ _ _ hs := P.tight hs
  res _ _ _ hs := P.toRes1 hs
  adv_eq b _ _ hs A hFit P' hP hSpqr := by
    rw [← hEval b A]; exact P.toMkAdvEq hRng hQPrim hQPrf hElim hs A hFit P' hP hSpqr

end M5PrfArmPack

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
