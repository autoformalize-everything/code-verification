/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.PqMFSampR

/-! # Kernel-Reduced `evalCompDXG` Arm Certificates & `exactX ≤ dynX` Bridge (`PqCanonKiShcrCerts`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp
  tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (atomicRNoneE
  roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6 shcrCorruptLeg shcrGenOpkLeg
  shcrInitPrin1KeyLeg shcrKindStTy shcrRegKeyLeg shcrRevDhLeg shcrRevSpkLeg
  shcrRoListAtomicE shcrSetRoRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrAcceptPostRoCH
  shcrAcceptPreRoCH shcrInitiatePostRoCH shcrInitiatePreRoCH shcrKindResumeCH tryPauseHC)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (dynX_reSampC_le)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkSOut bcapQCk
  bcapQCk_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK CompHooks
  EnvBShp EnvBShpOK FuelPoly LoopCapTag OpHook compLoopCaps evalCompDXG evalExprDXG natOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok capShp
  capShp_ok layFlat sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK CompHooksOK
  evalCompDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT ansBridgeReSamp
  castPB mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPTagQueryG wdX
  widenAeadDomG widenDmkDomG widenPBEX widenSigDomG widenSpqrRecvDomG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB Sig Ty Var drKeyT hdrT
  pqAtomicOps pqAtomicSig pqPrimIface)
open SignalPqxdh (Setup)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open SignalPqxdh.Security.ReductionDsl.KeyInd (SCS accQTy initQTy keyIndRespEntryTy
  keyIndRespTy keyIndSessionEntryTy keyIndStateTy pauseTy sessionIdTy shcrStTy
  spkBundleEntryTy)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open ReductionDsl.CostAlg.IoWork (ExprCalls)

abbrev CTy := Ty pqAtomicSig
abbrev CCtx := List CTy
abbrev CE := Expr pqAtomicOps
abbrev CC := Comp pqAtomicOps pqPrimIface
abbrev CCA := Comp pqAtomicOps pqAuthPrimIface

@[expose] def canonX {Γ : CCtx} {t : CTy} (c : CCA Γ t) : CCA Γ t :=
  mapQueryComp (canonAuthPTagQueryG wdX tightWidths (fun g e => ReductionDsl.Comp.query (I := pqAuthPrimIface) g e)) c

@[expose] def eraseLoopsE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Expr O Γ t
  | _, _, e@(.var _) | _, _, e@(.unit) | _, _, e@(.bool _)
  | _, _, e@(.nat _) | _, _, e@(.none) | _, _, e@(.nil) => e
  | _, _, .add a b => .add (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .sub a b => .sub (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .mulK k a => .mulK k (eraseLoopsE a)
  | _, _, .divK k a => .divK k (eraseLoopsE a)
  | _, _, .modK k a => .modK k (eraseLoopsE a)
  | _, _, .lt a b => .lt (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .eqN a b => .eqN (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .and a b => .and (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .not a => .not (eraseLoopsE a)
  | _, _, .ite c a b => .ite (eraseLoopsE c) (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .pair a b => .pair (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .fst a => .fst (eraseLoopsE a)
  | _, _, .snd a => .snd (eraseLoopsE a)
  | _, _, .inl a => .inl (eraseLoopsE a)
  | _, _, .inr a => .inr (eraseLoopsE a)
  | _, _, .some a => .some (eraseLoopsE a)
  | _, _, .caseOpt e n s => .caseOpt (eraseLoopsE e) (eraseLoopsE n) (eraseLoopsE s)
  | _, _, .caseSum e l r => .caseSum (eraseLoopsE e) (eraseLoopsE l) (eraseLoopsE r)
  | _, _, .letE x b => .letE (eraseLoopsE x) (eraseLoopsE b)
  | _, _, .op o a => .op o (eraseLoopsE a)
  | _, _, .cons x l => .cons (eraseLoopsE x) (eraseLoopsE l)
  | _, _, .len l => .len (eraseLoopsE l)
  | _, _, .take n l => .take (eraseLoopsE n) (eraseLoopsE l)
  | _, _, .appendL _ a b => .appendL 0 (eraseLoopsE a) (eraseLoopsE b)
  | _, _, .findB _ l p => .findB 0 (eraseLoopsE l) (eraseLoopsE p)
  | _, _, .anyB _ l p => .anyB 0 (eraseLoopsE l) (eraseLoopsE p)
  | _, _, .mapB _ l f => .mapB 0 (eraseLoopsE l) (eraseLoopsE f)
  | _, _, .foldrB _ l z f => .foldrB 0 (eraseLoopsE l) (eraseLoopsE z) (eraseLoopsE f)
  | _, _, .tconst a => .tconst (eraseLoopsE a)
  | _, _, .tget m i => .tget (eraseLoopsE m) (eraseLoopsE i)
  | _, _, .tset m i a => .tset (eraseLoopsE m) (eraseLoopsE i) (eraseLoopsE a)

@[expose] def eraseLoopsC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O I Γ t
  | _, _, .ret e => .ret (eraseLoopsE e)
  | _, _, .bind c k => .bind (eraseLoopsC c) (eraseLoopsC k)
  | _, _, .ite b c d => .ite (eraseLoopsE b) (eraseLoopsC c) (eraseLoopsC d)
  | _, _, .caseOpt e n s => .caseOpt (eraseLoopsE e) (eraseLoopsC n) (eraseLoopsC s)
  | _, _, .caseSum e l r => .caseSum (eraseLoopsE e) (eraseLoopsC l) (eraseLoopsC r)
  | _, _, .sample s e => .sample s (eraseLoopsE e)
  | _, _, .query g e => .query g (eraseLoopsE e)
  | _, _, .iter _ e body => .iter 0 (eraseLoopsE e) (eraseLoopsC body)
  | _, _, .findM _ l p => .findM 0 (eraseLoopsE l) (eraseLoopsC p)
  | _, _, .anyM _ l p => .anyM 0 (eraseLoopsE l) (eraseLoopsC p)
  | _, _, .mapM _ l f => .mapM 0 (eraseLoopsE l) (eraseLoopsC f)
  | _, _, .consumeFirstM _ l p mk => .consumeFirstM 0 (eraseLoopsE l) (eraseLoopsC p) (eraseLoopsE mk)
  | _, _, .foldM _ l z f => .foldM 0 (eraseLoopsE l) (eraseLoopsE z) (eraseLoopsC f)

@[expose] def exprLoopCapsP {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .letE a b | _, _, .tget a b => exprLoopCapsP a ++ exprLoopCapsP b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => exprLoopCapsP a
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprLoopCapsP a ++ exprLoopCapsP b ++ exprLoopCapsP c
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p => K :: (exprLoopCapsP l ++ exprLoopCapsP p)
  | _, _, .foldrB K l z f => K :: (exprLoopCapsP l ++ exprLoopCapsP z ++ exprLoopCapsP f)

@[expose] def compLoopCapsP {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → List ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLoopCapsP e
  | _, _, .bind c k => compLoopCapsP c ++ compLoopCapsP k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprLoopCapsP b ++ compLoopCapsP c ++ compLoopCapsP d
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b =>
      K :: (exprLoopCapsP e ++ compLoopCapsP b)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsP l ++ compLoopCapsP p ++ exprLoopCapsP mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsP l ++ exprLoopCapsP z ++ compLoopCapsP f)

private theorem eraseLoopsE_exprRename {Δ₁ Δ₂ : CCtx} {t : CTy}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (e : CE Δ₁ t) :
    eraseLoopsE (exprRename ξ e) = exprRename ξ (eraseLoopsE e) := by
  induction e generalizing Δ₂ <;> simp [exprRename, eraseLoopsE, *]

theorem eraseLoopsC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Δ₁ Δ₂ : CCtx} {t : CTy} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps I Δ₁ t) :
    eraseLoopsC (compRename ξ c) = compRename ξ (eraseLoopsC c) := by
  induction c generalizing Δ₂ <;> simp [compRename, eraseLoopsC, eraseLoopsE_exprRename, *]

theorem eraseLoopsC_pqPrimToAuthC {Γ : CCtx} {t : CTy} (c : CC Γ t) :
    eraseLoopsC (pqPrimToAuthC c) = pqPrimToAuthC (eraseLoopsC c) := by
  induction c <;> simp [pqPrimToAuthC, eraseLoopsC, *]

private theorem eraseLoopsE_widenPBEX (k M : ℕ+) {Γ : CCtx} (e : CE Γ (PBT k)) :
    eraseLoopsE (widenPBEX k M e) = widenPBEX k M (eraseLoopsE e) := by
  have hC : ∀ {a b : ℕ+} (h : a = b) (x : CE Γ (PBT a)),
      eraseLoopsE (castPB h x) = castPB h (eraseLoopsE x) := fun h _ => by cases h; rfl
  unfold widenPBEX
  split_ifs with h _
  · exact hC h e
  · simp only [hC, eraseLoopsE]
  · rfl

local macro "erW" : tactic =>
  `(tactic| (
    split_ifs with h
    · first | (cases h; rfl) | (rcases h with ⟨h1, h2⟩; cases h1; cases h2; rfl)
    · simp [eraseLoopsE, wdX, eraseLoopsE_widenPBEX]))

private theorem eraseLoopsC_canonQuery (W : CanonWidths) {Γ : CCtx} (g : AuthPTag) (e : CE Γ g.dom) :
    eraseLoopsC (canonAuthPTagQueryG wdX W (fun t' e' => ReductionDsl.Comp.query (I := pqAuthPrimIface) t' e') g e) =
    canonAuthPTagQueryG wdX W (fun t' e' => ReductionDsl.Comp.query (I := pqAuthPrimIface) t' e') g (eraseLoopsE e) := by
  have hS (m M) (x : CE Γ _) :
      eraseLoopsE (widenSigDomG wdX m M x) = widenSigDomG wdX m M (eraseLoopsE x) := by
    unfold widenSigDomG; erW
  have hR (c M) (x : CE Γ _) :
      eraseLoopsE (widenSpqrRecvDomG wdX c M x) = widenSpqrRecvDomG wdX c M (eraseLoopsE x) := by
    unfold widenSpqrRecvDomG; erW
  have hD (s M) (x : CE Γ _) :
      eraseLoopsE (widenDmkDomG wdX s M x) = widenDmkDomG wdX s M (eraseLoopsE x) := by
    unfold widenDmkDomG; erW
  have hA (a b A B) (x : CE Γ _) :
      eraseLoopsE (widenAeadDomG wdX a b A B x) = widenAeadDomG wdX a b A B (eraseLoopsE x) := by
    unfold widenAeadDomG; erW
  rcases g with t | t
  · cases t <;> simp only [canonAuthPTagQueryG, eraseLoopsC, wdX, hS, eraseLoopsE_widenPBEX]
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys _ => simp only [canonAuthPTagQueryG, eraseLoopsC, hD]
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      dsimp only [canonAuthPTagQueryG]
      split_ifs with h
      · first | (rcases h with ⟨rfl, rfl⟩; rfl) | (subst h; simp only [eraseLoopsC, hR, hA])
      · simp only [eraseLoopsC, eraseLoopsE, wdX, eraseLoopsE_widenPBEX, hR, hA]

theorem eraseLoopsC_canonX {Γ : CCtx} {t : CTy} (c : CCA Γ t) :
    eraseLoopsC (canonX c) = canonX (eraseLoopsC c) := by
  unfold canonX
  induction c with
  | query g e => exact eraseLoopsC_canonQuery tightWidths g e
  | _ => simp [mapQueryComp, eraseLoopsC, *]

theorem evalExprDXG_eraseLoopsE (H : OpHook) :
    ∀ {Γ : CCtx} {t : CTy} (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : CE Γ t),
      evalExprDXG H cs sh (eraseLoopsE e) = evalExprDXG H cs sh e := by
  intro _ _ cs sh e
  induction e generalizing cs <;> simp [eraseLoopsE, evalExprDXG, *]

theorem evalCompDXG_eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (H : OpHook) (CH : CompHooks I) :
    ∀ {Γ : CCtx} {t : CTy} (cs : List LoopCapTag) (sh : EnvBShp Γ) (c : Comp pqAtomicOps I Γ t),
      evalCompDXG H CH cs sh (eraseLoopsC c) = evalCompDXG H CH cs sh c := by
  intro _ _ cs sh c
  induction c generalizing cs <;> simp [eraseLoopsC, evalCompDXG, evalExprDXG_eraseLoopsE, *]

@[expose] def bytesBot (b : BLin) : (t : CTy) → BShp t
  | .base (.pbytes _) | .base (.bytes _) => b
  | .base _ => ⟨0, 0⟩
  | .nat => none
  | .prod t u | .sum t u => (bytesBot b t, bytesBot b u)
  | .opt t | .list t | .tbl t => bytesBot b t
  | .unit | .bool => ()

@[expose] def kiRawAns : AnsPred pqAuthPrimIface := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap

@[expose] def kiRawBitsQ (w : ℕ) (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote) : ℕ :=
  49 * (MainSecurity.BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + 68 * keyIndAnsCap + w + 14306

@[expose] def kiRawTightSiteD (w : ℕ) : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, kiRawBitsQ w⟩

@[expose] def kiQFuel (a : BLin) : FuelPoly :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks.FuelPoly.lin (49 * a.c + 68 * keyIndAnsCap + 192 + 14306) (49 * a.kq)

@[expose] def kiQOut (g : pqAuthPrimIface.Tag) (sh : BShp (pqAuthPrimIface.dom g)) :
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g)) :=
  if layFlat (pqAuthPrimAnsBridge.codLay g) then
    (bcapQCk g sh).map fun a => (kiQFuel a, capShp (keyIndAnsCap / 9) _)
  else none

@[expose] def kiRawCH : CompHooks pqAuthPrimIface := ⟨auCkSOut, kiQOut⟩

private theorem kiShcr_sOut_ok (F : AuthKindFuels) (M L : ℕ) (opX : ∀ o, (pqAtomicOps.dom o).denote → ℕ)
    (qW : ∀ g, (pqAuthPrimIface.dom g).denote → ℕ) (s : pqAuthPrimIface.smp.Samp)
    (sh : BShp (pqAuthPrimIface.smp.sDom s)) (r : FuelPoly × BShp (pqAuthPrimIface.smp.sTy s))
    (hr : auCkSOut s sh = some r) (x : (pqAuthPrimIface.smp.sDom s).denote) :
    (⟨opX, fun _ _ => 6, qW⟩ : SiteD pqAtomicOps pqAuthPrimIface).s s x ≤ r.1.eval F M L ∧
    ∀ y ∈ support (pqAuthPrimIface.smp.samp s x), BShpOK L (pqAuthPrimIface.smp.sTy s) r.2 y := by
  cases s <;> cases hr <;> refine ⟨by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.const], fun y hy => ?_⟩
  · trivial
  · simpa [BShpOK, natOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] using sampleIndex_le _ y hy
  · rename_i b
    cases b <;> trivial

private theorem kiRawCH_ok (F : AuthKindFuels) (M L : ℕ) {w : ℕ} (hw0 : 0 < w) (hw2 : w ≤ 192) :
    CompHooksOK F M L kiRawAns (kiRawTightSiteD w) kiRawCH := by
  refine ⟨fun s sh r hr x _ => kiShcr_sOut_ok F M L _ _ s sh r hr x, fun g sh r hr x hx => ?_⟩
  simp only [kiRawCH, kiQOut] at hr
  split at hr
  · rename_i hf
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    refine ⟨?_, fun y hy => capShp_ok L _ _ y hf hy⟩
    have hE := bcapQCk_ok hw0 L g sh a x ha hx
    simp only [kiRawTightSiteD, kiRawBitsQ, kiQFuel, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks.FuelPoly.lin, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] at hE ⊢
    rw [Nat.mul_assoc 49 a.kq L]
    omega
  · cases hr

@[expose] def kiRawHonestAns : AnsPred pqAuthPrimIface
  | .inl .x25519, _, y | .inl .x25519Base, _, y | .inl .pow8, _, y | .inl .sigPkGen, _, y => y.length = 32
  | .inl (.sigSign _), _, y => y.length = 64
  | .inl .isCanonical, _, _ | .inl (.sigVerify _), _, _ => True
  | .inl .kemKeyGen, _, y => y.1.length = 1568 ∧ y.2.length = 3168
  | .inl .kemEncaps, _, y => ∀ p, y = some p → p.1.length = 32 ∧ p.2.length = 1568
  | .inl .kemDecaps, _, y => ∀ p, y = some p → p.length = 32
  | .inl (.hkdfDerive96 _), _, y => y.1.length = 32 ∧ y.2.1.length = 32 ∧ y.2.2.length = 32
  | .inr _, _, _ => False

@[expose] def kiHonestSiteD : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF 64).opX, fun _ _ => 6, fun _ _ => 0⟩

@[expose] def kiHonestQOut : (g : pqAuthPrimIface.Tag) → BShp (pqAuthPrimIface.dom g) →
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g))
  | .inl .kemKeyGen, _ => some (.zero, (⟨1568, 0⟩, ⟨3168, 0⟩))
  | .inl .kemEncaps, _ => some (.zero, (⟨32, 0⟩, ⟨1568, 0⟩))
  | .inl _, _ => some (.zero, capShp 64 _)
  | .inr _, _ => none

@[expose] def kiHonestCH : CompHooks pqAuthPrimIface := ⟨auCkSOut, kiHonestQOut⟩

private theorem kiHonestCH_ok (F : AuthKindFuels) (M L : ℕ) :
    CompHooksOK F M L kiRawHonestAns kiHonestSiteD kiHonestCH := by
  have hle : ∀ {k n : ℕ}, k ≤ n → k ≤ n + 0 * L := fun _ => by omega
  refine ⟨fun s sh r hr x _ => kiShcr_sOut_ok F M L _ _ s sh r hr x, fun g sh r hr x _ => ?_⟩
  rcases g with pt | _
  · cases pt <;> simp only [kiHonestCH, kiHonestQOut, Option.some.injEq] at hr <;>
      subst hr <;> refine ⟨Nat.zero_le _, fun y hy => ?_⟩
    case isCanonical | sigVerify => trivial
    case x25519 | x25519Base | pow8 | sigPkGen | sigSign => exact hle (n := 64) (hy.le.trans (by decide))
    case kemKeyGen => exact ⟨hle (n := 1568) hy.1.le, hle (n := 3168) hy.2.le⟩
    case kemEncaps => exact fun p hp => ⟨hle (n := 32) (hy p hp).1.le, hle (n := 1568) (hy p hp).2.le⟩
    case kemDecaps => exact fun p hp => hle (n := 64) ((hy p hp).le.trans (by decide))
    case hkdfDerive96 =>
      exact ⟨hle (n := 64) (hy.1.le.trans (by decide)), hle (n := 64) (hy.2.1.le.trans (by decide)),
        hle (n := 64) (hy.2.2.le.trans (by decide))⟩
  · cases hr

@[expose] def respBShp (B B1568 : ℕ) : (t : CTy) → BShp t
  | .base (.pbytes m) | .base (.bytes m) => if m.val = 1568 then ⟨B1568, 0⟩ else ⟨B, 0⟩
  | .base _ => ⟨0, 0⟩
  | .nat => none
  | .prod t u | .sum t u => (respBShp B B1568 t, respBShp B B1568 u)
  | .opt t | .list t | .tbl t => respBShp B B1568 t
  | .unit | .bool => ()

@[expose] def kiShcrStShp (B B1568 B3168 : ℕ) : BShp shcrKindStTy :=
  let c0 : BLin := ⟨0, 0⟩
  let cB : BLin := ⟨B, 0⟩
  let c15 : BLin := ⟨B1568, 0⟩
  let c31 : BLin := ⟨B3168, 0⟩
  let cSQ : BLin := ⟨32 + 5 * B, 1⟩
  let cQ : BLin := ⟨0, 1⟩
  let dk : BShp (drKeyT (ℓ := 0) (Pt := Empty)) := bytesBot cB _
  let sid : BShp (embedTy sessionIdTy) := bytesBot c0 _
  let hdr : BShp (hdrT (ℓ := 0) (Pt := Empty)) := (cB, (cB, (c0, (c0, (c0, c15)))))
  let spk : BShp (embedTy (.prod (.prod .nat .nat) spkBundleEntryTy)) :=
    ((none, none), (cB, (cB, (cB, (c31, (c15, (cB, ())))))))
  let sess : BShp (embedTy keyIndSessionEntryTy) :=
    (sid, (none, (cB, (cB, (cB, (cQ, ((), ((), ((), (cB, ((), (dk, (dk, (hdr, ((), ())))))))))))))))
  let resp : BShp (embedTy keyIndRespEntryTy) :=
    (sid, (cB, (cB, (cB, (c15, (bytesBot cQ _, ((), (dk, (dk, ((), ()))))))))))
  let base : BShp (embedTy keyIndStateTy) :=
    ((), (bytesBot cB _, (spk, (bytesBot cB _, (sess, (resp,
      (bytesBot c0 _, (bytesBot c0 _, (bytesBot cQ _, ((cSQ, dk), (⟨B, 1⟩, ⟨B, 1⟩)))))))))))
  let shcr : BShp (embedTy shcrStTy) :=
    (base, ((none, none), (⟨1568, 0⟩, (⟨3168, 0⟩, (none, ((none, (sid, (cQ, (c15, cB)))),
      ((none, (none, (none, (c15, (c31, (cQ, cB)))))), (none, ⟨1568, 1⟩))))))))
  (shcr, (none, (none, ((cSQ, dk), (none, (none, none))))))

@[expose] def stShpRaw : BShp shcrKindStTy := kiShcrStShp 14563 14563 14563
@[expose] def stShpHon : BShp shcrKindStTy := kiShcrStShp 64 1568 3168
@[expose] def rShpRaw (t : CTy) : BShp t := respBShp 14563 14563 t
@[expose] def rShpHon (t : CTy) : BShp t := respBShp 64 1568 t
@[expose] def kiPauseShp (B : ℕ) : BShp (embedTy pauseTy) :=
  (bytesBot ⟨0, 0⟩ _, (bytesBot ⟨0, 1⟩ _, bytesBot ⟨B, 0⟩ _))

@[expose] def polyLe (a b : FuelPoly) : Bool :=
  a.c.ble b.c && a.kOn.ble b.kOn && a.kOn2.ble b.kOn2 && a.kDh.ble b.kDh && a.kDh2.ble b.kDh2 &&
  a.kRo.ble b.kRo && a.kH.ble b.kH && a.kL.ble b.kL && a.kHL.ble b.kHL && a.kOnL.ble b.kOnL &&
  a.kDhL.ble b.kDhL

theorem polyLe_eval {a b : FuelPoly} (h : polyLe a b = true) (F : AuthKindFuels) (M L : ℕ) :
    a.eval F M L ≤ b.eval F M L := by
  simp only [polyLe, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval]; gcongr

@[expose] def certPairOK {Γ : CCtx} {t : CTy}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp Γ) (out1 out2 : BShp t) (fp : FuelPoly)
    (c : CCA Γ t) : Bool :=
  match evalCompDXG auMkOpH kiRawCH cs sh1 c, evalCompDXG auMkOpH kiHonestCH cs sh2 c with
  | some (p1, s1, []), some (_, s2, []) => polyLe p1 fp && Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BShp.le t s1 out1 && Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BShp.le t s2 out2
  | _, _ => false

theorem certPairOK_congr_erase {Γ : CCtx} {t : CTy}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp Γ) (out1 out2 : BShp t) (fp : FuelPoly)
    (c c₀ : CCA Γ t) (he : eraseLoopsC c = eraseLoopsC c₀) :
    certPairOK cs sh1 sh2 out1 out2 fp c = certPairOK cs sh1 sh2 out1 out2 fp c₀ := by
  unfold certPairOK
  rw [← evalCompDXG_eraseLoopsC auMkOpH kiRawCH cs sh1 c,
      ← evalCompDXG_eraseLoopsC auMkOpH kiHonestCH cs sh2 c, he,
      evalCompDXG_eraseLoopsC auMkOpH kiRawCH cs sh1 c₀,
      evalCompDXG_eraseLoopsC auMkOpH kiHonestCH cs sh2 c₀]

theorem certPairOK_congr_cXP {Γ : CCtx} {t : CTy}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp Γ) (out1 out2 : BShp t) (fp : FuelPoly)
    (c c₀ : CC Γ t) (he : eraseLoopsC c = eraseLoopsC c₀) :
    certPairOK cs sh1 sh2 out1 out2 fp (canonX (pqPrimToAuthC c)) =
      certPairOK cs sh1 sh2 out1 out2 fp (canonX (pqPrimToAuthC c₀)) :=
  certPairOK_congr_erase cs sh1 sh2 out1 out2 fp _ _ (by
    rw [eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, he,
      ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX])

theorem certPairOK_sound {Γ : CCtx} {t : CTy}
    (F : AuthKindFuels) (M L1 L2 : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {cs : List LoopCapTag} {sh1 sh2 : EnvBShp Γ} {out1 out2 : BShp t} {fp : FuelPoly}
    {c : CCA Γ t} (hc : certPairOK cs sh1 sh2 out1 out2 fp c = true)
    (hk : CapsOK F M (compLoopCaps c ++ []) cs) (ρ : Env Γ) :
    (EnvBShpOK L1 sh1 ρ →
      dynX kiRawAns (kiRawTightSiteD w) c ρ ≤ fp.eval F M L1 ∧
      ∀ y ∈ gsupp pqAuthPrimIface kiRawAns (wireEval c ρ), BShpOK L1 t out1 y) ∧
    (EnvBShpOK L2 sh2 ρ →
      ∀ y ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ), BShpOK L2 t out2 y) := by
  unfold certPairOK at hc
  split at hc
  · rename_i p1 s1 p2 s2 hev1 hev2
    simp only [Bool.and_eq_true] at hc
    exact ⟨fun hρ1 =>
        let hs1 := (evalCompDXG_sound F M L1 kiRawAns (kiRawTightSiteD w) auMkOpH (auMkOpH_ok F M L1 hw64)
          kiRawCH (kiRawCH_ok F M L1 (by omega) hw192) c cs sh1 (p1, s1, []) hev1 [] hk).2 ρ hρ1
        ⟨hs1.1.trans (polyLe_eval hc.1.1 F M L1), fun y hy => Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.BShp.le_ok L1 t s1 out1 y hc.1.2 (hs1.2 y hy)⟩,
      fun hρ2 y hy =>
        let hs2 := (evalCompDXG_sound F M L2 kiRawHonestAns kiHonestSiteD auMkOpH (auMkOpH_ok F M L2 (by decide))
          kiHonestCH (kiHonestCH_ok F M L2) c cs sh2 (p2, s2, []) hev2 [] hk).2 ρ hρ2
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.BShp.le_ok L2 t s2 out2 y hc.2 (hs2.2 y hy)⟩
  · cases hc

@[expose] def kiS0 : Setup := ⟨0, 0, 0, 0, 0, 0⟩
abbrev kiRTy : CTy := embedTy keyIndRespTy
abbrev tryPauseBody (S : Setup) (M : ℕ) (opk : Bool) :=
  tryPauseHC S M opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy]) .zero .zero

@[expose] def roArm2G (K : ℕ) : CC [PB 192, shcrKindStTy] (.prod kiRTy shcrKindStTy) :=
  .bind (roShadowQueryC tlPrimKeyInd K (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0)
    (.bind (runAt3 (.fst .v0) (.fst (.snd .v0)) (.fst .v2) (mapComp tlPrimKeyInd shcrSetRoRespC))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))

@[expose] def initArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    CC [embedTy initQTy, shcrKindStTy] (.prod kiRTy shcrKindStTy) :=
  .bind (runAt2 (.fst .v1) .v0 (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S M opk)))
    (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
      (.bind (roShadowQueryC tlPrimKeyInd K (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S M)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))

@[expose] def initArmPre2G (S : Setup) (M K : ℕ) (opk : Bool) :
    CC [embedTy initQTy, shcrKindStTy]
      (.sum (.prod kiRTy shcrKindStTy) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))) :=
  .bind (runAt2 (.fst .v1) .v0 (mapComp tlPrimKeyInd (tryPauseBody S M opk)))
    (.caseOpt .v0
      (.bind (compRename (fun {t} (v : Var [_, _] t) => .succ v) (initArmPost2G S M K opk)) (.ret (.inl .v0)))
      (.ret (.inr (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v0))))))))) (.pair .v0 .v3)))))

@[expose] def accArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    CC [embedTy accQTy, shcrKindStTy] (.prod kiRTy shcrKindStTy) :=
  .bind (runAt2 (.fst .v1) .v0 (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S M opk)))
    (.caseOpt .v0 (.ret (.pair (@atomicRNoneE kiS0 _) .v2))
      (.bind (roShadowQueryC tlPrimKeyInd K (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) .v3 (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S M opk)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))

@[expose] def resume2G (S : Setup) (M K : ℕ) :
    CC [shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)] (.prod kiRTy shcrKindStTy) :=
  shcrKindResumeCH S M K

@[expose] def polyOn : FuelPoly :=
  { Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero with c := 255000000, kOn := 271000000, kH := 4600000, kL := 12000, kOnL := 450 }
@[expose] def polyTryPause : FuelPoly :=
  { Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero with c := 58000000, kOn := 62000000, kL := 4050 }
@[expose] def polyRo : FuelPoly := { Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero with c := 4610, kH := 86, kL := 3, kHL := 63 }
@[expose] def polyResume : FuelPoly :=
  { Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero with c := 86000000, kOn := 148000000, kH := 3700000, kL := 3100, kOnL := 441 }
@[expose] def polyFin : FuelPoly := { Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero with c := 100000, kOn := 30000000, kOnL := 600 }

@[expose] def legCertOK {P : Ty pqSig} (cs : List LoopCapTag)
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS) : Bool :=
  certPairOK cs (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil))
    (.cons stShpHon.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil))
    (rShpRaw _, stShpRaw.1) (rShpHon _, stShpHon.1) polyOn (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd leg)))

theorem legCertOK_congr {P : Ty pqSig} (cs : List LoopCapTag)
    (leg leg₀ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS)
    (he : eraseLoopsC (mapComp tlPrimKeyInd leg) = eraseLoopsC (mapComp tlPrimKeyInd leg₀)) :
    legCertOK cs leg = legCertOK cs leg₀ := certPairOK_congr_cXP cs _ _ _ _ _ _ _ he

local macro "mkLegCert" nm:ident cs:term:max leg:term:max : command =>
  `(theorem $nm (M : ℕ) : legCertOK $cs ($leg M) = true := by
      rw [legCertOK_congr _ ($leg M) ($leg 0) rfl]
      decide +kernel)

mkLegCert cert_initPrin [.kOn] shcrInitPrin1KeyLeg
mkLegCert cert_corrupt [.kOn, .kOn] shcrCorruptLeg
mkLegCert cert_genOpk [.kOn] shcrGenOpkLeg
mkLegCert cert_revDh [] shcrRevDhLeg
mkLegCert cert_revSpk [.kOn, .kOn] shcrRevSpkLeg
theorem cert_regKey : legCertOK [] shcrRegKeyLeg = true := by decide +kernel

private theorem erase_roShadow {Γ : CCtx} (K : ℕ) (roL : CE Γ _) (tbl : CE Γ _) (sec : CE Γ _) :
    eraseLoopsC (roShadowQueryC tlPrimKeyInd K roL tbl sec) =
      eraseLoopsC (roShadowQueryC tlPrimKeyInd 0 roL tbl sec) := rfl

theorem erase_roArm2G (K : ℕ) : eraseLoopsC (roArm2G K) = eraseLoopsC (roArm2G 0) := by
  unfold roArm2G
  simp only [eraseLoopsC, erase_roShadow K]

theorem erase_initArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    eraseLoopsC (initArmPost2G S M K opk) = eraseLoopsC (initArmPost2G kiS0 0 0 opk) := by
  unfold initArmPost2G runAt2 runAt4
  have h1 : eraseLoopsC (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S M opk)) =
      eraseLoopsC (mapComp tlPrimKeyInd (shcrInitiatePreRoCH kiS0 0 opk)) := by cases opk <;> rfl
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_roShadow K, h1]; rfl

theorem erase_initArmPre2G (S : Setup) (M K : ℕ) (opk : Bool) :
    eraseLoopsC (initArmPre2G S M K opk) = eraseLoopsC (initArmPre2G kiS0 0 0 opk) := by
  unfold initArmPre2G runAt2
  have h1 : eraseLoopsC (mapComp tlPrimKeyInd (tryPauseBody S M opk)) =
      eraseLoopsC (mapComp tlPrimKeyInd (tryPauseBody kiS0 0 opk)) := by cases opk <;> rfl
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_initArmPost2G S M K opk, h1]

theorem erase_accArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    eraseLoopsC (accArmPost2G S M K opk) = eraseLoopsC (accArmPost2G kiS0 0 0 opk) := by
  unfold accArmPost2G runAt2 runAt5
  cases opk <;> simp only [eraseLoopsC, eraseLoopsC_compRename, erase_roShadow K] <;> rfl

theorem erase_resume2G (S : Setup) (M K : ℕ) :
    eraseLoopsC (resume2G S M K) = eraseLoopsC (resume2G kiS0 0 0) := by
  unfold resume2G shcrKindResumeCH runAt3 runAt6
  simp only [eraseLoopsC, eraseLoopsC_compRename, erase_roShadow K]; rfl

@[expose] def csTryPause : List LoopCapTag := List.replicate 9 .kOn
@[expose] def csInitPost : List LoopCapTag := List.replicate 9 .kOn ++ [.hCap, .hCap] ++ List.replicate 7 .kOn
@[expose] def csInitPre : List LoopCapTag := csTryPause ++ csInitPost
@[expose] def csAccPost (opk : Bool) : List LoopCapTag :=
  List.replicate (if opk then 8 else 6) .kOn ++ [.hCap, .hCap] ++ List.replicate 4 .kOn
@[expose] def csResume : List LoopCapTag := [.hCap, .hCap] ++ List.replicate 7 .kOn

theorem pqEMF_opX_eq_pqAuthEMF {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp)
    (ho : pqMFOpB o = true) (v : (pqAtomicOps.dom o).denote) :
    (pqEMF w).opX o v = (pqAuthEMF w).opX o v := by
  cases hop : pqMFTbl w o with
  | none => exact absurd hop (pqMFOpB_covers w hw o ho)
  | some op =>
    have h1 : (pqEMF w).opX o v = op.x v := by
      unfold pqEMF Compile.InlineBlobEq.inlineE
      exact Compile.InlineOps.withInlineE_opX_some _ _ hop v
    have h2 : (pqAuthEMF w).opX o v = op.x v := by
      unfold pqAuthEMF pqAuthMFTbl Compile.InlineBlobEq.inlineE
      exact Compile.InlineOps.withInlineE_opX_some _ _
        (by simp [Compile.InlineOps.InlineTbl.orElse, hop]) v
    rw [h1, h2]

theorem ki_exactX_le_rawDynX {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w)
    {Γ : CCtx} {t : CTy} (c : CCA Γ t) (hc : compOpsB pqMFOpB c = true) (ρ : Env Γ) :
    exactX (I := kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) (reSampC (pqBaseSampFn w hw0) c) ρ ≤
      dynX kiRawAns (kiRawTightSiteD w) c ρ := by
  dsimp only [kiPrJ]
  let f := pqBaseSampFn w hw0
  have hOpsR : compOpsB pqMFOpB (reSampC f c) = true := by
    induction c <;> simp_all [reSampC, compOpsB] <;> exact hc
  let W : SiteD pqAtomicOps (reSampI pqAuthPrimIface f) := ⟨(pqAuthEMF w).opX, fun _ _ => 6, kiRawBitsQ w⟩
  refine (exactX_le_dynX ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) W (PqCanonKiShcrLeaves.pqAuthPrim_gsuppFiniteAll f keyIndAnsCap)
      (fun e _ => Compile.CodeSizeDepth.ExprOps (fun o => pqMFOpB o = true) e)
      (fun {_ _} e ρ' he => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x ho => (pqEMF_opX_eq_pqAuthEMF hw o ho x).le) e ρ'
        (exprCalls_of_exprOps e he ρ'))
      (fun s {_} e ρ' _ => (pqECNatReSamp_sampX (I := pqAuthPrimIface) w hw0 f rfl
        (pqAuthPrimQuerySer (w := w) hw0) keyIndAnsCap s (e.eval ρ')).le)
      (fun g {_} e ρ' _ => pqECNatReSamp_queryX_bits_le (I := pqAuthPrimIface) w hw0 f rfl
        (pqAuthPrimQuerySer (w := w) hw0) keyIndAnsCap g (e.eval ρ'))
      (reSampC f c) ρ (sitesOK_of_compOps ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA keyIndAnsCap)
        (reSampC f c) (compOps_of_compOpsB pqMFOpB (reSampC f c) hOpsR) ρ)).trans
    (dynX_reSampC_le (I := pqAuthPrimIface) f
      (fun s x _ hy => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)).subset hy)
      kiRawAns (pqAuthPrim_gsuppFiniteAll pqAuthPrimIface.smp.samp keyIndAnsCap) W c ρ)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts
