/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.SokS
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-! # External Seam Helpers, `CapsOK`, `RelArm`, & `dispatchKeyIndQ` (`PqCanonKiShcrArms`) -/

public section

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename
  exprRename_eval finSidToNatExpr mapComp tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (accPayToNatE
  dispatchKeyIndQ emptyRoAvlE finPairToNatE finTripleToNatE initPayToNatE keyIndCoreFuels
  ren1 ren2 ren3 ren4 ren5 roAvlTy roListAtomicTy roShadowQueryC runAt2 runAt3 runAt4 runAt5
  runAt6 shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg shcrGetRoE shcrInitPrin1KeyLeg
  shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg
  shcrRoArmK shcrRoListAtomicE shcrSetRoRespC shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrAccArmPostKH
  shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitArmPostKH shcrInitArmPreKH
  shcrInitiatePostRoCH shcrInitiatePreRoCH shcrKindResumeCH shcrResumePostRoCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlInsertAtPathC avlSearchB192C sampleDrKey96AtomicC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len
  hkdfDerive96_byte_lens sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename exprFitsW_rename
  wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (canonAuthPrimC_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (compLoopCaps_canonAuthPrimC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK FuelPoly LoopCapTag
  compLoopCaps exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX (csSup_image_le_const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (envReindex envReindex_get)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC mapQueryComp
  pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPrimC_eq_X)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase3 needsClamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (accArmPost2G bytesBot
  canonX csAccPost csInitPost csResume csTryPause exprLoopCapsP initArmPost2G kiRTy kiRawAns
  kiRawHonestAns kiRawTightSiteD kiShcrStShp rShpHon rShpRaw respBShp resume2G roArm2G
  tryPauseBody)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (RespLeaf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename exprWork_rename)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open ReductionDsl (Comp Env Expr Iface PB PTag Ty Var bundleT bundleV hdrT hdrV pqAtomicOps
  pqAtomicSig pqKeyIndCodec pqPrimIface sidV)
open Set (image)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup primImpl primSpec)
open SignalPqxdh.Costed (pqAuthPrimIface)
open SignalPqxdh.LegacyCosted (B)
open SignalPqxdh.Security.RAM (keyIndGame)
open SignalPqxdh.Security.ReductionDsl.KeyInd (keyIndStateTy pauseTy shcrStTy)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open SignalPqxdh.AtomicLift (liftRen)

abbrev L_ki : ℕ := 116509
abbrev KiTy := Ty pqAtomicSig
abbrev KiCtx := List KiTy
abbrev KiE := Expr pqAtomicOps
abbrev KiC := Comp pqAtomicOps pqPrimIface
abbrev KiCA := Comp pqAtomicOps pqAuthPrimIface
abbrev KiShcrSt := shcrStTy
abbrev KiPause := pauseTy
abbrev KiSt := shcrKindStTy
abbrev KiFin (n : ℕ) : KiTy := .base (.fin n)
abbrev KiBundle : KiTy := bundleT (ℓ := 0) (Pt := Empty)
abbrev KiHdr : KiTy := hdrT (ℓ := 0) (Pt := Empty)
abbrev KiQ (S : Setup) : KiTy := (pqKeyIndCodec S).Q
abbrev KiR (S : Setup) : KiTy := (pqKeyIndCodec S).R
abbrev ArmEnv (S : Setup) (A : KiTy) := Env [A, KiSt, KiQ S]
abbrev LegSidT := _root_.SignalPqxdh.LegacyCosted.sidT
abbrev KiAns0 : AnsPred pqAuthPrimIface := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
abbrev tryPauseC (S : Setup) (M : ℕ) (opk : Bool) := mapComp tlPrimKeyInd (tryPauseBody S M opk)
abbrev cXP {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) := canonX (pqPrimToAuthC c)
abbrev eW (w : ℕ) {Γ : KiCtx} {t : KiTy} (e : KiE Γ t) (ρ : Env Γ) : ℕ := exprWork (pqAuthEMF w).opX e ρ
noncomputable abbrev rawDX (w : ℕ) {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) (ρ : Env Γ) : ℕ :=
  dynX kiRawAns (kiRawTightSiteD w) (cXP c) ρ
abbrev PreOutTy (S : Setup) : KiTy :=
  .sum (.prod (KiR S) KiSt) (.prod (PB 1568) (.prod (embedTy KiPause) KiSt))

theorem mem_gsupp_pure_ki {S0 : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} {A : AnsPred I} {α : Type} {a y : α}
    (h : y ∈ gsupp I A (pure a)) : y = a :=
  (RoBothAvlReach.mem_gsupp_pure_iff A).mp h

theorem mem_gsupp_bind_inv_ki {S0 : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} (A : AnsPred I) {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α} {g : α → OracleComp (unifSpec + wireSpec I) β}
    {y : β} (hy : y ∈ gsupp I A (oa >>= g)) :
    ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (g x) :=
  (RoBothAvlReach.mem_gsupp_bind_iff A oa g y).mp hy

private theorem respLeaf_of_respBShp (B0 : ℕ) :
    ∀ (t : KiTy) (v : t.denote),
      BShpOK L_ki t (respBShp B0 (max 1568 B0) t) v → LeafAll (RespLeaf B0) t v
  | .base b, _, h => by
      cases b with
      | pbytes _ | bytes _ =>
        dsimp only [respBShp, BShpOK, AuthMkSimDynXEval.baseOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval, RespLeaf, LeafAll] at h ⊢
        split_ifs with hm <;> simp only [hm, ↓reduceIte] at h <;> omega
      | _ => trivial
  | .nat, _, _ | .unit, _, _ | .bool, _, _ | .opt _, none, _ => trivial
  | .prod t u, (a, b), h => ⟨respLeaf_of_respBShp B0 t a h.1, respLeaf_of_respBShp B0 u b h.2⟩
  | .sum t _, .inl a, h => respLeaf_of_respBShp B0 t a (h.1 a rfl)
  | .sum _ u, .inr b, h => respLeaf_of_respBShp B0 u b (h.2 b rfl)
  | .opt t, some a, h => respLeaf_of_respBShp B0 t a (h a rfl)
  | .list t, _, h => fun x hx => respLeaf_of_respBShp B0 t x (h x hx)
  | .tbl t, f, h => fun i => respLeaf_of_respBShp B0 t (f i) (h i)

theorem resp64 {S : Setup} (r : (KiR S).denote) (h : BShpOK L_ki kiRTy (rShpHon kiRTy) r) :
    LeafAll (RespLeaf 64) (KiR S) r :=
  respLeaf_of_respBShp 64 kiRTy r (by simpa only [rShpHon, show max 1568 64 = 1568 by decide] using h)

theorem resp14563 {S : Setup} (r : (KiR S).denote) (h : BShpOK L_ki kiRTy (rShpRaw kiRTy) r) :
    LeafAll (RespLeaf 14563) (KiR S) r :=
  respLeaf_of_respBShp 14563 kiRTy r (by simpa only [rShpRaw, show max 1568 14563 = 14563 by decide] using h)

theorem bShpOK_bytesBot_of_leafLen {L : ℕ} (hL : 116508 ≤ L) :
    ∀ (t : KiTy) (v : t.denote), LeafAll (RespLeaf 116508) t v → BShpOK L t (bytesBot ⟨0, 1⟩ t) v
  | .base b, v, h => by
      cases b with
      | pbytes _ | bytes _ =>
        dsimp only [bytesBot, BShpOK, AuthMkSimDynXEval.baseOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval, RespLeaf, LeafAll] at h ⊢
        split_ifs at h <;> omega
      | _ => trivial
  | .nat, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .prod t u, (a, b), h => ⟨bShpOK_bytesBot_of_leafLen hL t a h.1, bShpOK_bytesBot_of_leafLen hL u b h.2⟩
  | .sum t _, .inl a, h => ⟨fun _ ha => Sum.inl.inj ha ▸ bShpOK_bytesBot_of_leafLen hL t a h, fun _ hb => (nomatch hb)⟩
  | .sum _ u, .inr b, h => ⟨fun _ ha => (nomatch ha), fun _ hb => Sum.inr.inj hb ▸ bShpOK_bytesBot_of_leafLen hL u b h⟩
  | .opt _, none, _ => fun _ ha => nomatch ha
  | .opt t, some a, h => fun _ ha => Option.some.inj ha ▸ bShpOK_bytesBot_of_leafLen hL t a h
  | .list t, _, h => fun x hx => bShpOK_bytesBot_of_leafLen hL t x (h x hx)
  | .tbl t, f, h => fun i => bShpOK_bytesBot_of_leafLen hL t (f i) (h i)

theorem keyIndQ_respLeaf116508 {S : Setup} {q : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ q).length ≤ 2 ^ 20) :
    LeafAll (RespLeaf 116508) (KiQ S) ((pqKeyIndCodec S).qenc q) := by
  have hrl : ∀ (k : ℕ+) (bs : Bytes), bs.length ≤ 116508 → RespLeaf 116508 (.pbytes k) bs := fun _ _ h => by
    dsimp only [RespLeaf]
    split_ifs <;> omega
  have hTail : ∀ {xs ys : List Bool}, (xs ++ ys).length ≤ 2 ^ 20 → ys.length ≤ 2 ^ 20 := fun h =>
    (Nat.le_add_left _ _).trans (List.length_append ▸ h)
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | revealSpkSk _ _ => trivial
  | testSession s | revealSessionKey s => cases s <;> trivial
  | initiateOPK _ _ bu | initiateNoOPK _ _ bu =>
    have hbu : (MainSecurity.BitCodec.encode bu).length ≤ 2 ^ 20 := hTail hq
    have := PqSigDdhQueryXTight.preKeyBundle_bytes_encode_len_ge bu
    refine ⟨trivial, trivial, hrl 32 bu.ikB (by omega), trivial, hrl 32 bu.spkB (by omega),
      hrl 64 bu.spkSig (by omega), ?_, trivial, hrl 1568 bu.pqspkB (by omega), hrl 64 bu.pqspkSig (by omega)⟩
    change LeafAll (RespLeaf 116508) (.opt (.prod _root_.ReductionDsl.PU32 (PB 32))) bu.opkB?
    rcases hop : bu.opkB? with _ | ⟨oid, pk⟩
    · trivial
    · have h1 : (MainSecurity.BitCodec.encode (some (oid, pk))).length ≤ (MainSecurity.BitCodec.encode bu).length := by
        rw [← hop]
        change _ ≤ (MainSecurity.BitCodec.encode bu.ikB ++ MainSecurity.BitCodec.encode bu.spkId ++ MainSecurity.BitCodec.encode bu.spkB ++
          MainSecurity.BitCodec.encode bu.spkSig ++ MainSecurity.BitCodec.encode bu.opkB? ++ MainSecurity.BitCodec.encode bu.pqspkId ++
          MainSecurity.BitCodec.encode bu.pqspkB ++ MainSecurity.BitCodec.encode bu.pqspkSig).length
        simp only [List.length_append]
        omega
      change (true :: (MainSecurity.BitCodec.encode oid ++ MainSecurity.BitCodec.encode pk)).length ≤ _ at h1
      simp only [List.length_cons, List.length_append, encode_bytes_len] at h1
      exact ⟨trivial, hrl 32 pk (by omega)⟩
  | acceptOPK _ _ _ hd | acceptNoOPK _ _ _ hd =>
    have hhd : (MainSecurity.BitCodec.encode hd).length ≤ 2 ^ 20 := hTail hq
    have : 9 * (hd.ikAPk.length + hd.ekAPk.length + hd.kemCt.length) ≤ (MainSecurity.BitCodec.encode hd).length := by
      change _ ≤ (MainSecurity.BitCodec.encode hd.ikAPk ++ MainSecurity.BitCodec.encode hd.ekAPk ++ MainSecurity.BitCodec.encode hd.spkId ++
        MainSecurity.BitCodec.encode hd.opkId? ++ MainSecurity.BitCodec.encode hd.pqspkId ++ MainSecurity.BitCodec.encode hd.kemCt).length
      simp only [List.length_append, encode_bytes_len]
      omega
    exact ⟨trivial, trivial, trivial, hrl 32 hd.ikAPk (by omega), hrl 32 hd.ekAPk (by omega), trivial,
      (by cases hd.opkId? <;> trivial : LeafAll (RespLeaf 116508) (.opt _root_.ReductionDsl.PU32) hd.opkId?),
      trivial, hrl 1568 hd.kemCt (by omega)⟩
  | roQuery sec => exact hrl 192 sec ((PqSigDdhQueryXTight.keyIndGame_roQuery_len_le hq).trans (by decide))
  | registerKey sk => exact hrl 32 sk ((PqSigDdhQueryXTight.keyIndGame_registerKey_len_le hq).trans (by decide))

abbrev kiHonPull {w : ℕ} (hw0 : 0 < w) :
    ∀ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q → Prop :=
  fun q a => ∃ a', PrimAnsHonest ((kiPrWS w hw0).toQ q.1 q.2) a' ∧ (kiPrWS w hw0).ansBack q.1 q.2 a' = a

private theorem kiRawHonestAns_of_primAnsHonest {w : ℕ} (hw0 : 0 < w) (pt : PTag)
    (x : (pqAuthPrimIface.dom (.inl pt)).denote) (a' : primSpec.Range ((kiPrWS w hw0).toQ (.inl pt) x))
    (hH : PrimAnsHonest ((kiPrWS w hw0).toQ (.inl pt) x) a') :
    kiRawHonestAns (.inl pt) x ((kiPrWS w hw0).ansBack (.inl pt) x a') := by
  obtain ⟨P, hP, _, ha⟩ := hH
  cases pt with
  | isCanonical | sigVerify _ => trivial
  | _ =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha
    first
    | exact hP.x25519_len _ _ | exact hP.x25519Base_len _ | exact hP.pow8_len _
    | exact hP.sigPkGen_eq_x25519Base ▸ hP.x25519Base_len _
    | exact sigSign_byte_len hP _ _ _ | exact hP.kemKeyGen_valid _
    | exact fun p hp => hP.kemEncaps_len _ _ p.1 p.2 hp
    | exact fun p hp => hP.kemDecaps_len _ _ p hp
    | exact hkdfDerive96_byte_lens hP _

open Classical in
theorem supportWhere_reSampC_sub_gsupp_hon {w : ℕ} (hw0 : 0 < w) :
    ∀ {Γ : KiCtx} {t : KiTy} (c : KiCA Γ t),
      QueriesIn (KiPrimInlTag tightWidths) (reSampC (pqBaseSampFn w hw0) c) → ∀ (ρ : Env Γ),
        supportWhere (kiHonPull hw0) (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) ⊆
          gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ) := by
  let J := kiPrJ w hw0
  let W := kiPrWS w hw0
  let Ah : AnsPred J := fun g x a => kiHonPull hw0 ⟨g, x⟩ a
  let Ar : AnsPred J := kiRawHonestAns
  have hSub : ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α) (rem : ℕ),
      GuardedQueriesWithin J Ah (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 0) rem oa →
      supportWhere (kiHonPull hw0) oa ⊆ gsupp J Ar oa := by
    intro _ oa; induction oa using OracleComp.inductionOn with
    | pure _ => exact fun _ _ _ hy => hy ▸ (RoBothAvlReach.mem_gsupp_pure_iff Ar).mpr rfl
    | query_bind q _ ih =>
      intro rem h y hy; rcases q with u | ⟨g, x⟩
      · simp only [GuardedQueriesWithin, run_simulateQ_ansGuard_inl, WireQueriesWithin, construct_query_bind] at h
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hy
        rw [show gsupp J Ar _ = _ from rfl, gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff]
        exact ⟨z, by simp, ih z rem (h z) hz⟩
      · simp only [GuardedQueriesWithin, run_simulateQ_ansGuard_inr, WireQueriesWithin, construct_query_bind] at h
        rw [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, mem_support_bind_iff]
        obtain ⟨_, ⟨_, pt, rfl⟩, hmx⟩ := h; obtain ⟨_, ha1⟩ := Set.mem_iUnion.mp hy
        obtain ⟨⟨a', hHon, rfl⟩, ha2⟩ := Set.mem_iUnion.mp ha1
        have hmx' := hmx (W.ansBack (.inl pt) x a')
        rw [ite_eq_left (⟨a', hHon, rfl⟩ : Ah (.inl pt) x _)] at hmx'
        refine ⟨W.ansBack (.inl pt) x a', by simp; trivial, ?_⟩
        rw [ite_eq_left (kiRawHonestAns_of_primAnsHonest hw0 pt x a' hHon)]
        exact ih _ _ hmx' ha2
  intro _ _ c hQ ρ y hy
  exact gsupp_reSampC_subset (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
    (fun s x _ hy' => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)).subset hy')
    kiRawHonestAns c ρ
    (hSub _ _ (wireEval_queriesWithin Ah (fun g _ => KiPrimInlTag tightWidths g)
      (fun _ => 0) (fun _ => 0) _ ρ (PqCanonKiShcrLeaves.compQFit_of_queriesIn Ah _ hQ ρ)) hy)

theorem init_shcrSt_bShpOK (B0 C1 C2 : ℕ) (bb : Bool) (tb : Option (ℕ × ℕ)) (sIdx : ℕ)
    (pk sk : Bytes) (hpk : pk.length ≤ 1568) (hsk : sk.length ≤ 3168) :
    BShpOK L_ki (embedTy KiShcrSt) (kiShcrStShp B0 C1 C2).1
      ((bb, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))),
       (tb, (pk, (sk, (0, ([], ([], (sIdx, pk)))))))) := by
  have hnil : ∀ {α : Type} {P : α → Prop}, ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
  dsimp only [KiShcrSt, shcrStTy, keyIndStateTy, embedTy, kiShcrStShp, BShpOK]
  exact ⟨⟨trivial, hnil, hnil, hnil, hnil, hnil, hnil, hnil, hnil, hnil, hnil⟩,
    fun _ _ => ⟨trivial, trivial⟩, show pk.length ≤ 1568 + 0 * L_ki by omega,
    show sk.length ≤ 3168 + 0 * L_ki by omega, trivial, hnil, hnil, trivial,
    show pk.length ≤ 1568 + 1 * L_ki by omega⟩

theorem init_roAvl_bShpOK (B0 C1 C2 : ℕ) {Γ : KiCtx} (ρ : Env Γ) :
    BShpOK L_ki roAvlTy (kiShcrStShp B0 C1 C2).2 (emptyRoAvlE.eval ρ) :=
  ⟨trivial, trivial, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
   fun _ => ⟨trivial, trivial, trivial⟩⟩

@[expose] def isKiCapTag : LoopCapTag → Bool
  | .kOn | .hCap => true
  | _ => false

theorem pqPrimToAuthC_compRename {Δ₁ Δ₂ : KiCtx} {t : KiTy}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : KiC Δ₁ t) :
    pqPrimToAuthC (compRename ξ c) = compRename ξ (pqPrimToAuthC c) := by
  induction c generalizing Δ₂ <;> simp [compRename, pqPrimToAuthC, *]

theorem canonX_eq_canonAuthPrimC {Γ : KiCtx} {t : KiTy} (c : KiCA Γ t) :
    canonX c = canonAuthPrimC tightWidths c := (canonAuthPrimC_eq_X tightWidths c).symm

theorem canonX_compRename {Δ₁ Δ₂ : KiCtx} {t : KiTy}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : KiCA Δ₁ t) :
    canonX (compRename ξ c) = compRename ξ (canonX c) := by
  rw [canonX_eq_canonAuthPrimC, canonX_eq_canonAuthPrimC]
  exact canonAuthPrimC_compRename ξ c

theorem canonX_clampPhase3 {t₀ t₁ out : KiTy} (c : KiCA [t₀, t₁, .prod (PB 32) (PB 1568)] out) :
    canonX (clampPhase3 c) = clampPhase3 (canonX c) := by
  unfold clampPhase3
  simp only [show needsClamp (.prod (PB 32) (PB 1568)) = true from rfl, ↓reduceIte]
  change ReductionDsl.Comp.bind (.ret _) (canonX (compRename _ _)) = ReductionDsl.Comp.bind (.ret _) (compRename _ (canonX _))
  rw [canonX_compRename]

theorem wireEval_canonX_rename {Δ₁ Δ₂ : KiCtx} {t : KiTy}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : KiC Δ₁ t)
    (ρ : Env Δ₁) (ρ' : Env Δ₂) (hρ : ∀ {a} (v : Var Δ₁ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (cXP (compRename ξ c)) ρ' = wireEval (cXP c) ρ := by
  dsimp only [cXP]
  rw [pqPrimToAuthC_compRename, canonX_compRename]
  exact wireEval_rename _ ξ ρ ρ' hρ

theorem dynX_canonX_rename (A : AnsPred pqAuthPrimIface) (W : SiteD pqAtomicOps pqAuthPrimIface)
    {Δ₁ Δ₂ : KiCtx} {t : KiTy} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
    (c : KiC Δ₁ t) (ρ : Env Δ₁) (ρ' : Env Δ₂)
    (hρ : ∀ {a} (v : Var Δ₁ a), ρ'.get (ξ v) = ρ.get v) :
    dynX A W (cXP (compRename ξ c)) ρ' = dynX A W (cXP c) ρ := by
  dsimp only [cXP]
  rw [pqPrimToAuthC_compRename, canonX_compRename]
  exact dynX_rename A W _ ξ ρ ρ' hρ

@[expose] def kiAuthF (S : Setup) (b : QueryBudget) : AuthKindFuels :=
  let f := keyIndCoreFuels S b
  ⟨f.M_on, f.M_off, f.M_dh, f.M_sess, f.M_on, f.M_on + 1, f.M_off, f.roCap⟩

@[expose] def polyPre : FuelPoly :=
  { Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero with c := 313000000, kOn := 333000000, kH := 4600000, kL := 16050, kOnL := 450 }

theorem compLoopCaps_pqPrimToAuthC {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) :
    compLoopCaps (pqPrimToAuthC c) = compLoopCaps c := by
  induction c <;> simp [pqPrimToAuthC, compLoopCaps, *]

theorem compLoopCaps_canonX {Γ : KiCtx} {t : KiTy} (c : KiCA Γ t) :
    compLoopCaps (canonX c) = compLoopCaps c :=
  (canonX_eq_canonAuthPrimC c) ▸ compLoopCaps_canonAuthPrimC tightWidths c

private theorem exprLoopCaps_rename {Δ₁ Δ₂ : KiCtx} {t : KiTy}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (e : KiE Δ₁ t) :
    exprLoopCaps (exprRename ξ e) = exprLoopCaps e := by
  induction e generalizing Δ₂ <;> simp [exprRename, exprLoopCaps, *]

theorem compLoopCaps_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Δ₁ Δ₂ : KiCtx} {t : KiTy} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
    (c : Comp pqAtomicOps I Δ₁ t) : compLoopCaps (compRename ξ c) = compLoopCaps c := by
  induction c generalizing Δ₂ <;> simp [compRename, compLoopCaps, exprLoopCaps_rename, *]

private abbrev LegSig := _root_.SignalPqxdh.LegacyCosted.pqSig
private abbrev LegOps := _root_.SignalPqxdh.LegacyCosted.pqxdhOps
private abbrev LegI := _root_.SignalPqxdh.LegacyCosted.pqPrimIface

private noncomputable def legCCaps : {Γ : List (Ty LegSig)} → {t : Ty LegSig} → Comp LegOps LegI Γ t → List ℕ
  | _, _, .ret e => exprLoopCapsP e
  | _, _, .bind c k => legCCaps c ++ legCCaps k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => exprLoopCapsP b ++ legCCaps c ++ legCCaps d
  | _, _, .sample _ _ => []
  | _, _, .query g e => if SignalPqxdh.AtomicLift.keyIndUnsupportedPrimW g == 0 then exprLoopCapsP e else []
  | _, _, .iter n e b | _, _, .findM n e b | _, _, .anyM n e b | _, _, .mapM n e b => n :: (exprLoopCapsP e ++ legCCaps b)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsP l ++ legCCaps p ++ exprLoopCapsP mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsP l ++ exprLoopCapsP z ++ legCCaps f)

private theorem exprLoopCaps_mapExpr {Γ : List (Ty LegSig)} {t : Ty LegSig} (e : Expr LegOps Γ t) :
    exprLoopCaps (SignalPqxdh.AtomicLift.mapExpr e) = exprLoopCapsP e := by
  induction e with
  | op o _ ih => rcases o with o | o <;> cases o <;> exact ih
  | _ => simp [SignalPqxdh.AtomicLift.mapExpr, exprLoopCaps, exprLoopCapsP, *]

private theorem compLoopCaps_mapComp {Γ : List (Ty LegSig)} {t : Ty LegSig} (c : Comp LegOps LegI Γ t) :
    compLoopCaps (mapComp tlPrimKeyInd c) = legCCaps c := by
  induction c with
  | sample s _ => cases s <;> rfl
  | query g e => cases g <;> first | exact exprLoopCaps_mapExpr e | rfl
  | _ => simp [mapComp, compLoopCaps, exprLoopCaps_mapExpr, legCCaps, *]

@[expose] def renHead1 {T0 : KiTy} {Γ : KiCtx} : ∀ {a : KiTy}, Var [T0] a → Var (T0 :: Γ) a
  | _, .zero => .zero

abbrev RoShadowArgTy : KiTy := .prod roListAtomicTy (.prod roAvlTy (.prod (PB 192) (.base (.bytes 192))))

@[expose] def roShadowBody (cap : ℕ) :
    KiC [RoShadowArgTy] (.prod _root_.ReductionDsl.drKeyT (.prod roListAtomicTy roAvlTy)) :=
  .bind (avlSearchB192C cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
    (.caseOpt (.fst .v0)
      (.bind (sampleDrKey96AtomicC rfl)
        (.bind (avlInsertAtPathC cap (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0)
          (.ret (.pair .v1 (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
      (.ret (.pair .v0 (.pair (.fst .v2) (.fst (.snd .v2))))))

theorem roShadow_eq_bind_closed (cap : ℕ) {Γ : KiCtx} (roL : KiE Γ roListAtomicTy) (tbl : KiE Γ roAvlTy) (sec : KiE Γ (PB 192)) :
    roShadowQueryC tlPrimKeyInd cap roL tbl sec =
      .bind (.ret (.pair roL (.pair tbl (.pair sec (aop (.pbytesToBytes 192) sec))))) (compRename renHead1 (roShadowBody cap)) := rfl

private theorem compLoopCaps_roShadow (K : ℕ) {Γ : KiCtx} (roL : KiE Γ roListAtomicTy) (tbl : KiE Γ roAvlTy) (e : KiE Γ (PB 192)) :
    compLoopCaps (roShadowQueryC tlPrimKeyInd K roL tbl e) =
      exprLoopCaps roL ++ exprLoopCaps tbl ++ exprLoopCaps e ++ exprLoopCaps e ++ [avlHeightCap K, avlHeightCap K] := by
  rw [roShadow_eq_bind_closed K]
  simp only [compLoopCaps, exprLoopCaps, compLoopCaps_compRename, List.append_assoc]
  rfl

private theorem exprLoopCaps_roList {Γ : KiCtx} (e : KiE Γ (embedTy KiShcrSt)) : exprLoopCaps (shcrRoListAtomicE e) = exprLoopCaps e := by
  unfold shcrRoListAtomicE
  simp only [exprLoopCaps, exprLoopCaps_rename, exprLoopCaps_mapExpr]
  exact List.append_nil _

theorem capsOK_2g (S : Setup) (b : QueryBudget) (opk : Bool) :
    let f := keyIndCoreFuels S b
    CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP (initArmPost2G S f.M_on f.roCap opk)) ++ []) csInitPost ∧
    CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP (tryPauseC S f.M_on opk)) ++ []) csTryPause ∧
    CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP (accArmPost2G S f.M_on f.roCap opk)) ++ []) (csAccPost opk) ∧
    CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP (resume2G S f.M_on f.roCap)) ++ []) csResume ∧
    CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP (roArm2G f.roCap)) ++ []) [.hCap, .hCap] := by
  intro f
  let M := f.M_on
  let D := min M S.N_dh
  let lPre := [M, M, D, D, M, M, D, M, D]
  let lPost := [D, D, D, M, D, min M S.N_sess_tot, D]
  have ⟨h1, h2, h3, h4, h5, h6⟩ : legCCaps (shcrInitiatePreRoCH S M opk) = lPre ∧
      legCCaps (shcrInitiatePostRoCH S M) = lPost ∧ legCCaps (tryPauseBody S M opk) = lPre ∧
      legCCaps (shcrAcceptPreRoCH S M opk) = (if opk then [M, D, M, M, M, M, M, M] else [M, D, M, M, M, M]) ∧
      legCCaps (shcrAcceptPostRoCH S M opk) = [D, D, D, M] ∧ legCCaps (shcrResumePostRoCH S M) = lPost := by
    cases opk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
    first | unfold initArmPost2G runAt2 runAt4 | unfold tryPauseC | unfold accArmPost2G runAt2 runAt5
          | unfold resume2G shcrKindResumeCH runAt3 runAt6 | unfold roArm2G runAt3
    rw [List.append_nil, compLoopCaps_canonX, compLoopCaps_pqPrimToAuthC]
    simp only [compLoopCaps, exprLoopCaps, compLoopCaps_compRename, exprLoopCaps_rename,
      ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, ReductionDsl.Expr.v3, ReductionDsl.Expr.v4, compLoopCaps_roShadow, exprLoopCaps_roList,
      compLoopCaps_mapComp, h1, h2, h3, h4, h5, h6, lPre, lPost, D, M, List.nil_append, List.append_nil, List.cons_append]
    cases opk <;> (
      dsimp only [csInitPost, csTryPause, csAccPost, csResume, ↓reduceIte, Bool.false_eq_true,
        List.replicate, List.append, CapsOK, AuthMkSimDynXEval.LoopCapTag.ok, kiAuthF]
      generalize f.M_on = M_cap
      generalize f.roCap = K_cap
      repeat (first | exact trivial | refine ⟨Nat.min_le_left _ _, ?_⟩ | refine ⟨le_rfl, ?_⟩)))

theorem capsOK_rep_kOn (S : Setup) (b : QueryBudget) {xs : List ℕ} {cs : List LoopCapTag}
    (n : ℕ) (hx : xs = List.replicate n (keyIndCoreFuels S b).M_on) (hc : cs = List.replicate n .kOn) :
    CapsOK (kiAuthF S b) 0 xs cs := by
  subst hx hc
  induction n with | zero => trivial | succ _ ih => exact ⟨le_rfl, ih⟩

theorem leg_compLoopCaps (S : Setup) (M : ℕ) :
    let r := fun {Γ t} k (lg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) =>
      compLoopCaps (mapComp tlPrimKeyInd lg) = List.replicate k M
    r 1 (shcrInitPrin1KeyLeg M) ∧ r 2 (shcrCorruptLeg M) ∧ r 6 (shcrActiveGenSpkLeg S M) ∧
    r 1 (shcrGenOpkLeg M) ∧ r 6 (shcrTestLeg M) ∧ r 0 (shcrRevDhLeg M) ∧
    r 4 (shcrRevSessLeg M) ∧ r 0 shcrRegKeyLeg ∧ r 2 (shcrRevSpkLeg M) := by
  simp only [compLoopCaps_mapComp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `RelArm` via `compRename` Composition & `dispatchKeyIndQ` Helpers -/

theorem compQFit_ren {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Δ₁ Δ₂ : KiCtx} {t : KiTy} (c : Comp pqAtomicOps I Δ₁ t)
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (ρ₁ : Env Δ₁) (ρ₂ : Env Δ₂)
    (hρ : ∀ {a} (v : Var Δ₁ a), ρ₂.get (ξ v) = ρ₁.get v) :
    compQFit A Q (compRename ξ c) ρ₂ ↔ compQFit A Q c ρ₁ :=
  AuthCoreKReach.compQFit_rename A Q c ξ ρ₁ ρ₂ hρ

abbrev RelArm (w E : ℕ) (P : Prop) {Γ₁ Γ₂ : KiCtx} {R : KiTy}
    (c₁ : KiC Γ₁ R) (ρ₁ : Env Γ₁) (c₂ : KiC Γ₂ R) (ρ₂ : Env Γ₂) : Prop :=
  wireEval (cXP c₁) ρ₁ = wireEval (cXP c₂) ρ₂ ∧
  rawDX w c₁ ρ₁ ≤ E + rawDX w c₂ ρ₂ ∧
  wireEval (pqPrimToAuthC c₁) ρ₁ = wireEval (pqPrimToAuthC c₂) ρ₂ ∧
  (compQFit KiAns0 (AuthPTagArgLen (1000000 + 2 * L_ki)) (pqPrimToAuthC c₂) ρ₂ →
    compQFit KiAns0 (AuthPTagArgLen (1000000 + 2 * L_ki)) (pqPrimToAuthC c₁) ρ₁) ∧
  (P → compFitsW w sEnc KiAns0 (pqPrimToAuthC c₂) ρ₂ → compFitsW w sEnc KiAns0 (pqPrimToAuthC c₁) ρ₁)

theorem sSup_zero_img {α : Type} (S0 : Set α) : sSup ((fun (_ : α) => (0 : ℕ)) '' S0) = 0 :=
  Nat.eq_zero_of_le_zero (csSup_image_le_const fun _ _ => le_rfl)

theorem rawDX_bind_ret {w : ℕ} {Γ : KiCtx} {A B0 : KiTy} (e : KiE Γ A) (k : KiC (A :: Γ) B0) (ρ : Env Γ) :
    rawDX w (.bind (.ret e) k) ρ = eW w e ρ + rawDX w k (.cons (e.eval ρ) ρ) := by
  have hgp : gsupp pqAuthPrimIface kiRawAns (pure (e.eval ρ)) = {e.eval ρ} :=
    Set.ext fun _ => RoBothAvlReach.mem_gsupp_pure_iff kiRawAns
  dsimp only [rawDX, cXP, pqPrimToAuthC, canonX, mapQueryComp, dynX, kiRawTightSiteD, wireEval]
  rw [hgp, Set.image_singleton, csSup_singleton]

section RelArmHelpers
variable {w : ℕ} {P : Prop}

private theorem relArm_mono {E₁ E₂ : ℕ} {Γ₁ Γ₂ : KiCtx} {R : KiTy}
    {c₁ : KiC Γ₁ R} {ρ₁ : Env Γ₁} {c₂ : KiC Γ₂ R} {ρ₂ : Env Γ₂}
    (hE : E₁ ≤ E₂) (h : RelArm w E₁ P c₁ ρ₁ c₂ ρ₂) : RelArm w E₂ P c₁ ρ₁ c₂ ρ₂ :=
  ⟨h.1, h.2.1.trans (Nat.add_le_add_right hE _), h.2.2⟩

private theorem relArm_ret {Γ₁ Γ₂ : KiCtx} {R : KiTy} {e₁ : KiE Γ₁ R} {ρ₁ : Env Γ₁} {e₂ : KiE Γ₂ R} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hw : eW w e₁ ρ₁ = 0) (hf : exprFitsW w sEnc e₁ ρ₁) :
    RelArm w 0 P (.ret e₁) ρ₁ (.ret e₂) ρ₂ :=
  ⟨congrArg pure he, hw.le.trans (Nat.zero_le _), congrArg pure he, fun _ => trivial, fun _ _ => hf⟩

private theorem relArm_bind {E₁ E₂ E : ℕ} (hE : E₁ + E₂ ≤ E) {Γ₁ Γ₂ : KiCtx} {A B0 : KiTy}
    {c₁ : KiC Γ₁ A} {c₂ : KiC Γ₂ A} {k₁ : KiC (A :: Γ₁) B0} {k₂ : KiC (A :: Γ₂) B0} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hc : RelArm w E₁ P c₁ ρ₁ c₂ ρ₂) (hk : ∀ x, RelArm w E₂ P k₁ (.cons x ρ₁) k₂ (.cons x ρ₂)) :
    RelArm w E P (.bind c₁ k₁) ρ₁ (.bind c₂ k₂) ρ₂ :=
  ⟨by change wireEval (cXP c₁) ρ₁ >>= _ = wireEval (cXP c₂) ρ₂ >>= _
      rw [hc.1]; congr 1; funext x; exact (hk x).1,
   by change rawDX w c₁ ρ₁ + sSup ((fun x => rawDX w k₁ (.cons x ρ₁)) '' gsupp _ _ (wireEval (cXP c₁) ρ₁)) ≤
        E + (rawDX w c₂ ρ₂ + sSup ((fun x => rawDX w k₂ (.cons x ρ₂)) '' gsupp _ _ (wireEval (cXP c₂) ρ₂)))
      rw [hc.1]
      have hfin : (gsupp pqAuthPrimIface kiRawAns (wireEval (cXP c₂) ρ₂)).Finite :=
        AuthCoreKReach.pqAuthPrim_gsuppFiniteAll pqAuthPrimIface.smp.samp keyIndAnsCap (wireEval (cXP c₂) ρ₂)
      have hs : sSup ((fun x => rawDX w k₁ (.cons x ρ₁)) '' gsupp pqAuthPrimIface kiRawAns (wireEval (cXP c₂) ρ₂)) ≤
          E₂ + sSup ((fun x => rawDX w k₂ (.cons x ρ₂)) '' gsupp pqAuthPrimIface kiRawAns (wireEval (cXP c₂) ρ₂)) :=
        csSup_image_le_const fun x hx => (hk x).2.1.trans
          (Nat.add_le_add_left (le_csSup (hfin.image (fun x => rawDX w k₂ (.cons x ρ₂))).bddAbove ⟨x, hx, rfl⟩) E₂)
      have := hc.2.1; omega,
   by change wireEval (pqPrimToAuthC c₁) ρ₁ >>= _ = wireEval (pqPrimToAuthC c₂) ρ₂ >>= _
      rw [hc.2.2.1]; congr 1; funext x; exact (hk x).2.2.1,
   fun hq => ⟨hc.2.2.2.1 hq.1, fun x hx => (hk x).2.2.2.1 (hq.2 x (hc.2.2.1 ▸ hx))⟩,
   fun hp hf => ⟨hc.2.2.2.2 hp hf.1, fun x hx =>
     ⟨(hf.2 x (hc.2.2.1 ▸ hx)).1, (hk x).2.2.2.2 hp (hf.2 x (hc.2.2.1 ▸ hx)).2⟩⟩⟩

private theorem relArm_step {E₁ E₂ : ℕ} {Γ₁ Γ₂ : KiCtx} {A B0 : KiTy}
    {e₁ : KiE Γ₁ A} {k₁ : KiC (A :: Γ₁) B0} {ρ₁ : Env Γ₁} {e₂ : KiE Γ₂ A} {k₂ : KiC (A :: Γ₂) B0} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hw : eW w e₁ ρ₁ ≤ E₁ + eW w e₂ ρ₂)
    (hf : P → exprFitsW w sEnc e₂ ρ₂ → exprFitsW w sEnc e₁ ρ₁)
    (hk : RelArm w E₂ P k₁ (.cons (e₁.eval ρ₁) ρ₁) k₂ (.cons (e₂.eval ρ₂) ρ₂)) :
    RelArm w (E₁ + E₂) P (.bind (.ret e₁) k₁) ρ₁ (.bind (.ret e₂) k₂) ρ₂ :=
  ⟨(pure_bind _ _).trans (hk.1.trans (pure_bind _ _).symm),
   by rw [rawDX_bind_ret, rawDX_bind_ret]; have := hk.2.1; omega,
   (pure_bind _ _).trans (hk.2.2.1.trans (pure_bind _ _).symm),
   fun hq => ⟨trivial, fun _ hx => mem_gsupp_pure_ki hx ▸ hk.2.2.2.1 (hq.2 _ ((RoBothAvlReach.mem_gsupp_pure_iff KiAns0).mpr rfl))⟩,
   fun hp hf' => ⟨hf hp hf'.1, fun _ hx =>
     let h2 := hf'.2 _ ((RoBothAvlReach.mem_gsupp_pure_iff KiAns0).mpr rfl)
     mem_gsupp_pure_ki hx ▸ ⟨he.symm ▸ h2.1, hk.2.2.2.2 hp h2.2⟩⟩⟩

private theorem relArm_step0 {E : ℕ} {Γ₁ Γ₂ : KiCtx} {A B0 : KiTy}
    {e₁ : KiE Γ₁ A} {k₁ : KiC (A :: Γ₁) B0} {ρ₁ : Env Γ₁} {e₂ : KiE Γ₂ A} {k₂ : KiC (A :: Γ₂) B0} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hw : eW w e₁ ρ₁ = 0) (hf : exprFitsW w sEnc e₁ ρ₁)
    (hk : RelArm w E P k₁ (.cons (e₁.eval ρ₁) ρ₁) k₂ (.cons (e₂.eval ρ₂) ρ₂)) :
    RelArm w E P (.bind (.ret e₁) k₁) ρ₁ (.bind (.ret e₂) k₂) ρ₂ :=
  Nat.zero_add E ▸ relArm_step he (hw.le.trans (Nat.zero_le _)) (fun _ _ => hf) hk

private theorem relArm_ren {Δ Γ₁ Γ₂ : KiCtx} {R : KiTy} (c : KiC Δ R)
    (ξ₁ : ∀ {a}, Var Δ a → Var Γ₁ a) (ξ₂ : ∀ {a}, Var Δ a → Var Γ₂ a) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hρ : ∀ {a} (v : Var Δ a), ρ₁.get (ξ₁ v) = ρ₂.get (ξ₂ v)) :
    RelArm w 0 P (compRename ξ₁ c) ρ₁ (compRename ξ₂ c) ρ₂ :=
  let ρ0 := envReindex ξ₂ ρ₂
  have h1 : ∀ {a} (v : Var Δ a), ρ₁.get (ξ₁ v) = ρ0.get v := fun v => (hρ v).trans (envReindex_get ξ₂ ρ₂ v).symm
  have h2 : ∀ {a} (v : Var Δ a), ρ₂.get (ξ₂ v) = ρ0.get v := fun v => (envReindex_get ξ₂ ρ₂ v).symm
  ⟨(wireEval_canonX_rename ξ₁ c ρ0 ρ₁ h1).trans (wireEval_canonX_rename ξ₂ c ρ0 ρ₂ h2).symm,
   by dsimp only [rawDX]; rw [dynX_canonX_rename _ _ ξ₁ c ρ0 ρ₁ h1, dynX_canonX_rename _ _ ξ₂ c ρ0 ρ₂ h2]; exact Nat.le_add_left _ _,
   by rw [pqPrimToAuthC_compRename, pqPrimToAuthC_compRename, wireEval_rename _ ξ₁ ρ0 ρ₁ h1, wireEval_rename _ ξ₂ ρ0 ρ₂ h2],
   fun hq => by rw [pqPrimToAuthC_compRename, compQFit_ren _ _ _ ξ₁ ρ0 ρ₁ h1]; rwa [pqPrimToAuthC_compRename, compQFit_ren _ _ _ ξ₂ ρ0 ρ₂ h2] at hq,
   fun _ hf => by rw [pqPrimToAuthC_compRename, compFitsW_rename w sEnc _ _ ξ₁ ρ0 ρ₁ h1]; rwa [pqPrimToAuthC_compRename, compFitsW_rename w sEnc _ _ ξ₂ ρ0 ρ₂ h2] at hf⟩

private theorem relArm_caseOpt {E : ℕ} {Γ₁ Γ₂ : KiCtx} {A R : KiTy}
    {n₁ : KiC (.opt A :: Γ₁) R} {s₁ : KiC (A :: .opt A :: Γ₁) R}
    {n₂ : KiC (.opt A :: Γ₂) R} {s₂ : KiC (A :: .opt A :: Γ₂) R} {u : (ReductionDsl.Ty.opt A).denote} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (h : match u with | none => RelArm w E P n₁ (.cons none ρ₁) n₂ (.cons none ρ₂)
                      | some a => RelArm w E P s₁ (.cons a (.cons (.some a) ρ₁)) s₂ (.cons a (.cons (.some a) ρ₂))) :
    RelArm w E P (.caseOpt .v0 n₁ s₁) (.cons u ρ₁) (.caseOpt .v0 n₂ s₂) (.cons u ρ₂) := by
  cases u <;> exact ⟨h.1, by simpa only [rawDX, cXP, pqPrimToAuthC, canonX, mapQueryComp, dynX,
      kiRawTightSiteD, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Env.get, exprWork, Nat.zero_add, Option.elim_none, Option.elim_some] using h.2.1,
    h.2.2.1, h.2.2.2.1, fun hp hf => ⟨trivial, h.2.2.2.2 hp hf.2⟩⟩

private theorem relArm_caseSum {E : ℕ} {Γ₁ Γ₂ : KiCtx} {A B R : KiTy}
    {l₁ : KiC (A :: .sum A B :: Γ₁) R} {r₁ : KiC (B :: .sum A B :: Γ₁) R}
    {l₂ : KiC (A :: .sum A B :: Γ₂) R} {r₂ : KiC (B :: .sum A B :: Γ₂) R} {u : (ReductionDsl.Ty.sum A B).denote} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (h : match u with | .inl a => RelArm w E P l₁ (.cons a (.cons (.inl a) ρ₁)) l₂ (.cons a (.cons (.inl a) ρ₂))
                      | .inr b => RelArm w E P r₁ (.cons b (.cons (.inr b) ρ₁)) r₂ (.cons b (.cons (.inr b) ρ₂))) :
    RelArm w E P (.caseSum .v0 l₁ r₁) (.cons u ρ₁) (.caseSum .v0 l₂ r₂) (.cons u ρ₂) := by
  cases u <;> exact ⟨h.1, by simpa only [rawDX, cXP, pqPrimToAuthC, canonX, mapQueryComp, dynX,
      kiRawTightSiteD, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Env.get, exprWork, Nat.zero_add, Sum.elim_inl, Sum.elim_inr] using h.2.1,
    h.2.2.1, h.2.2.2.1, fun hp hf => ⟨trivial, h.2.2.2.2 hp hf.2⟩⟩

end RelArmHelpers

theorem dynX_eval_runAt2 {w : ℕ} {Γ : KiCtx} {A B0 R : KiTy}
    (aE : KiE Γ A) (bE : KiE Γ B0) (k : KiC [A, B0] R) (ρ : Env Γ) :
    let ρ' := ReductionDsl.Env.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)
    wireEval (cXP (runAt2 aE bE k)) ρ = wireEval (cXP k) ρ' ∧
    rawDX w (runAt2 aE bE k) ρ = eW w bE ρ + (eW w aE ρ + 0) + rawDX w k ρ' := by
  have he := exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  have hw := exprWork_rename (pqAuthEMF w).opX aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  refine ⟨(pure_bind _ _).trans ((pure_bind _ _).trans (he ▸ wireEval_canonX_rename ren2 k _ _
      (fun | .zero | .succ .zero => rfl))), by
    unfold runAt2
    rw [rawDX_bind_ret, rawDX_bind_ret, he, show eW w (exprRename .succ aE) _ = eW w aE ρ from hw]
    dsimp only [rawDX]
    rw [dynX_canonX_rename kiRawAns (kiRawTightSiteD w) ren2 k
      (ReductionDsl.Env.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) (ReductionDsl.Env.cons (aE.eval ρ) (.cons (bE.eval ρ) ρ))
      (fun | .zero | .succ .zero => rfl)]
    omega⟩

@[expose] def wrapPreInl {S : Setup} {A : KiTy} (c : KiC [A, KiSt, KiQ S] (.prod (KiR S) KiSt)) :
    KiC [A, KiSt, KiQ S] (PreOutTy S) := .bind c (.ret (.inl .v0))

theorem get_wkTop3 {A B0 C X t : KiTy} (x : X.denote) (ρ : Env [A, B0, C]) (v : Var [A, B0, C] t) :
    (ReductionDsl.Env.cons x ρ).get (wkTop3 v) = ρ.get v := by
  rcases v with _ | (_ | (_ | v)) <;> first | rfl | nomatch v

set_option allowUnsafeReducibility true in
attribute [local irreducible] shcrStTy roAvlTy pauseTy

attribute [local irreducible] gsupp supportWhere roShadowBody
  shcrSetRoRespC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrAcceptPreRoCH shcrAcceptPostRoCH
  roShadowQueryC shcrInitPrin1KeyLeg shcrCorruptLeg shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg
  shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg

private theorem relArm_roShadow {w : ℕ} {P : Prop} (K : ℕ) {Γ₁ Γ₂ : KiCtx}
    {s₁ : KiE Γ₁ (embedTy KiShcrSt)} {s₂ : KiE Γ₂ (embedTy KiShcrSt)}
    {t₁ : KiE Γ₁ roAvlTy} {t₂ : KiE Γ₂ roAvlTy} {k₁ : KiE Γ₁ (PB 192)} {k₂ : KiE Γ₂ (PB 192)}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (hs : s₁.eval ρ₁ = s₂.eval ρ₂ := by rfl)
    (ht : t₁.eval ρ₁ = t₂.eval ρ₂ := by rfl) (hk : k₁.eval ρ₁ = k₂.eval ρ₂ := by rfl)
    (hws : eW w s₁ ρ₁ = eW w s₂ ρ₂ := by rfl) (hwt : eW w t₁ ρ₁ = eW w t₂ ρ₂ := by rfl)
    (hwk : eW w k₁ ρ₁ = eW w k₂ ρ₂ := by rfl) (hfs : exprFitsW w sEnc s₁ ρ₁ := by trivial)
    (hft : exprFitsW w sEnc t₁ ρ₁ := by trivial) (hfk : exprFitsW w sEnc k₁ ρ₁ := by trivial) :
    RelArm w 0 P (roShadowQueryC tlPrimKeyInd K (shcrRoListAtomicE s₁) t₁ k₁) ρ₁
      (roShadowQueryC tlPrimKeyInd K (shcrRoListAtomicE s₂) t₂ k₂) ρ₂ := by
  rw [roShadow_eq_bind_closed K, roShadow_eq_bind_closed K]
  let bE := SignalPqxdh.AtomicLift.mapExpr
    (shcrGetRoE (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy]) (.var .zero))
  have hc : ReductionDsl.Env.cons (s₁.eval ρ₁) .nil = ReductionDsl.Env.cons (s₂.eval ρ₂) .nil := congrArg (ReductionDsl.Env.cons · .nil) hs
  have hr : ∀ {Γ} (s : KiE Γ (embedTy KiShcrSt)) (ρ : Env Γ),
      (exprRename ren1 bE).eval (.cons (s.eval ρ) ρ) = bE.eval (.cons (s.eval ρ) .nil) ∧
      eW w (exprRename ren1 bE) (.cons (s.eval ρ) ρ) = eW w bE (.cons (s.eval ρ) .nil) ∧
      (exprFitsW w sEnc (exprRename ren1 bE) (.cons (s.eval ρ) ρ) ↔ exprFitsW w sEnc bE (.cons (s.eval ρ) .nil)) :=
    fun s ρ => ⟨exprRename_eval bE ren1 (.cons (s.eval ρ) .nil) (.cons (s.eval ρ) ρ) (fun | .zero => rfl),
      exprWork_rename (pqAuthEMF w).opX bE ren1 (.cons (s.eval ρ) .nil) (.cons (s.eval ρ) ρ) (fun | .zero => rfl),
      (exprFitsW_rename w sEnc bE ren1 (.cons (s.eval ρ) .nil) (.cons (s.eval ρ) ρ) (fun | .zero => rfl)).to_iff⟩
  have h1 := hr s₁ ρ₁
  have h2 := hr s₂ ρ₂
  have hEv : (ReductionDsl.Expr.pair (shcrRoListAtomicE s₁) (.pair t₁ (.pair k₁ (aop (.pbytesToBytes 192) k₁)))).eval ρ₁ =
      (ReductionDsl.Expr.pair (shcrRoListAtomicE s₂) (.pair t₂ (.pair k₂ (aop (.pbytesToBytes 192) k₂)))).eval ρ₂ := by
    dsimp only [shcrRoListAtomicE, ReductionDsl.Expr.eval, aop]
    rw [h1.1, h2.1, hc, ht, hk]
  exact relArm_step (E₁ := 0) (E₂ := 0) hEv (by
      dsimp only [shcrRoListAtomicE, eW, exprWork, aop] at h1 h2 hws hwt hwk ⊢
      rw [h1.2.1, h2.2.1, hc, hws, hwt, hwk, hk]
      exact Nat.le_add_left _ _)
    (fun _ hf => ⟨⟨hfs, h1.2.2.mpr (hc ▸ h2.2.2.mp hf.1.2)⟩, hft, hfk, ⟨hfk, hk ▸ hf.2.2.2.2⟩⟩)
    (relArm_ren (roShadowBody K) renHead1 renHead1 (.cons _ ρ₁) (.cons _ ρ₂) fun | .zero => hEv)

private theorem relArm_step0_ren {w E : ℕ} {P : Prop} {Γ₁ Γ₂ Δ₁ Δ₂ : KiCtx} {A B0 : KiTy}
    {ξ₁ : ∀ {u}, Var Δ₁ u → Var Γ₁ u} {ξ₂ : ∀ {u}, Var Δ₂ u → Var Γ₂ u}
    {e₁ : KiE Δ₁ A} {e₂ : KiE Δ₂ A} {k₁ : KiC (A :: Γ₁) B0} {k₂ : KiC (A :: Γ₂) B0}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {σ₁ : Env Δ₁} {σ₂ : Env Δ₂}
    (h1 : ∀ {u} (v : Var Δ₁ u), ρ₁.get (ξ₁ v) = σ₁.get v)
    (h2 : ∀ {u} (v : Var Δ₂ u), ρ₂.get (ξ₂ v) = σ₂.get v)
    (he : e₁.eval σ₁ = e₂.eval σ₂) (hw : eW w e₁ σ₁ = 0) (hf : exprFitsW w sEnc e₁ σ₁)
    (hk : RelArm w E P k₁ (.cons (e₁.eval σ₁) ρ₁) k₂ (.cons (e₂.eval σ₂) ρ₂)) :
    RelArm w E P (.bind (.ret (exprRename ξ₁ e₁)) k₁) ρ₁ (.bind (.ret (exprRename ξ₂ e₂)) k₂) ρ₂ :=
  let he1 := exprRename_eval e₁ ξ₁ σ₁ ρ₁ h1
  let he2 := exprRename_eval e₂ ξ₂ σ₂ ρ₂ h2
  relArm_step0 (he1.trans (he.trans he2.symm))
    ((exprWork_rename (pqAuthEMF w).opX e₁ ξ₁ σ₁ ρ₁ h1).trans hw)
    ((exprFitsW_rename w sEnc e₁ ξ₁ σ₁ ρ₁ h1).mpr hf) (he1 ▸ he2 ▸ hk)

local macro "s0r" k:term : term => `(relArm_step0_ren (fun _ => rfl) (fun _ => rfl) rfl rfl trivial $k)
local macro "raB" h1:term:max h2:term:max : term => `(relArm_bind (E₁ := 0) (E₂ := 0) le_rfl $h1 $h2)
local macro "renR" r:term:max : term =>
  `(relArm_ren _ $r $r _ _ fun v => by rcases v with _ | (_ | (_ | (_ | (_ | v)))) <;> first | rfl | nomatch v)

theorem arm_roArmK_rel {w : ℕ} (S : Setup) (K : ℕ) (sec : Bytes) (s : KiSt.denote) (q : (KiQ S).denote) :
    RelArm w 0 True (shcrRoArmK S K) (.cons sec (.cons s (.cons q .nil))) (roArm2G K) (.cons sec (.cons s .nil)) := by
  unfold shcrRoArmK roArm2G runAt3
  exact raB (relArm_roShadow K) fun _ => raB (relArm_step0 rfl rfl trivial (s0r (s0r (renR ren3))))
    fun _ => relArm_ret rfl rfl ⟨trivial, trivial, trivial⟩

theorem arm_initPost_rel {w : ℕ} (S : Setup) (M K N_s : ℕ) (opk : Bool)
    (a : (ReductionDsl.Ty.prod (KiFin S.N_id) (.prod (KiFin N_s) KiBundle)).denote) (s : KiSt.denote) (q : (KiQ S).denote) :
    let ρ : ArmEnv S _ := .cons a (.cons s (.cons q .nil))
    RelArm w (eW w (initPayToNatE N_s S .v0) ρ) (exprFitsW w sEnc (initPayToNatE N_s S .v0) ρ)
      (shcrInitArmPostKH S M K N_s opk) ρ (initArmPost2G S M K opk)
      (.cons ((initPayToNatE N_s S .v0).eval ρ) (.cons s .nil)) := by
  intro ρ
  unfold shcrInitArmPostKH initArmPost2G runAt2 runAt4
  refine relArm_bind (E₁ := eW w (initPayToNatE N_s S .v0) ρ) (E₂ := 0) (Nat.add_zero _).le
    (relArm_mono (Nat.add_zero _).le (relArm_step rfl (Nat.le_add_right _ _) (fun hp _ => hp) (s0r (renR ren2))))
    fun x => relArm_caseSum ?_
  cases x with
  | inl _ => exact relArm_ret rfl rfl ⟨trivial, trivial, trivial⟩
  | inr _ => exact raB (relArm_roShadow K) fun _ =>
      raB (relArm_step0 rfl rfl trivial (s0r (s0r (s0r (renR ren4))))) fun _ => relArm_ret rfl rfl ⟨trivial, trivial, trivial⟩

theorem arm_accPost_rel {w : ℕ} (S : Setup) (M K N_o : ℕ) (opk : Bool)
    (a : (ReductionDsl.Ty.prod (KiFin S.N_id) (.prod (KiFin S.N_recv) (.prod (KiFin N_o) KiHdr))).denote)
    (s : KiSt.denote) (q : (KiQ S).denote) :
    let ρ : ArmEnv S _ := .cons a (.cons s (.cons q .nil))
    RelArm w (2 * eW w (accPayToNatE N_o S .v0) ρ) (exprFitsW w sEnc (accPayToNatE N_o S .v0) ρ)
      (shcrAccArmPostKH S M K N_o opk) ρ (accArmPost2G S M K opk)
      (.cons ((accPayToNatE N_o S .v0).eval ρ) (.cons s .nil)) := by
  intro ρ
  unfold shcrAccArmPostKH accArmPost2G runAt2 runAt5
  set E := eW w (accPayToNatE N_o S .v0) ρ
  refine relArm_bind (E₁ := E) (E₂ := E) (Nat.two_mul E).ge
    (relArm_mono (Nat.add_zero E).le (relArm_step rfl (Nat.le_add_right _ _) (fun hp _ => hp) (s0r (renR ren2))))
    fun u => relArm_caseOpt ?_
  cases u with
  | none => exact relArm_mono (Nat.zero_le _) (relArm_ret rfl rfl ⟨trivial, trivial⟩)
  | some _ =>
    exact relArm_bind (E₁ := 0) (E₂ := E) (Nat.zero_add E).le (relArm_roShadow K) fun _ =>
      relArm_bind (E₁ := E) (E₂ := 0) (Nat.add_zero E).le
        (relArm_mono (Nat.add_zero E).le (relArm_step rfl (Nat.le_add_right _ _)
          (fun hp _ => by dsimp only [accPayToNatE, aop, exprFitsW, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v3, ReductionDsl.Env.get, ρ] at hp ⊢
                          exact hp) (s0r (s0r (s0r (s0r (renR ren5)))))))
        fun _ => relArm_ret rfl rfl ⟨trivial, trivial, trivial⟩

abbrev kiDispatch (S : Setup) (b : QueryBudget) {R : KiTy}
    (wf : ∀ {A : KiTy}, KiC [A, KiSt, KiQ S] (.prod (KiR S) KiSt) → KiC [A, KiSt, KiQ S] R)
    (initA : ∀ N_s, Bool → KiC [.prod (KiFin S.N_id) (.prod (KiFin N_s) KiBundle), KiSt, KiQ S] R) :
    KiC [KiSt, KiQ S] R :=
  let f := keyIndCoreFuels S b
  let lf := fun {A : KiTy} {P} payE leg => wf (shcrLiftLegArmK S (A := A) (P := P) payE leg)
  dispatchKeyIndQ S .v1
    (lf (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on))
    (lf (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on))
    (lf (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on))
    (lf (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on))
    (initA S.N_send_opk true) (initA S.N_send_no_opk false)
    (wf (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true)) (wf (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false))
    (lf (P := LegSidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)) (wf (shcrRoArmK S f.roCap))
    (lf (P := .unit) .unit (shcrRevDhLeg f.M_on)) (lf (P := LegSidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on))
    (lf (P := B 32) .v0 shcrRegKeyLeg) (lf (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on))

theorem shcr1KeyKindHandlePostCH_dispatch_eq (S : Setup) (b : QueryBudget) :
    shcr1KeyKindHandlePostCH S b =
      kiDispatch S b id (fun N_s opk => shcrInitArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_s opk) := rfl

theorem shcr1KeyKindHandlePreCH_dispatch_eq (S : Setup) (b : QueryBudget) :
    shcr1KeyKindHandlePreCH S b =
      kiDispatch S b wrapPreInl (fun N_s opk => shcrInitArmPreKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_s opk) := rfl

abbrev DispatchSteps {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {R : KiTy}
    (P : ∀ {Γ : KiCtx}, Comp pqAtomicOps I Γ R → Env Γ → Prop) : Prop :=
  (∀ {Γ : KiCtx} {A B0 : KiTy} (v : Var Γ (.sum A B0)) (l : Comp pqAtomicOps I (A :: Γ) R)
    (r : Comp pqAtomicOps I (B0 :: Γ) R) (ρ : Env Γ) {a : A.denote},
    ρ.get v = .inl a → P l (.cons a ρ) → P (.caseSum (.var v) l r) ρ) ∧
  (∀ {Γ : KiCtx} {A B0 : KiTy} (v : Var Γ (.sum A B0)) (l : Comp pqAtomicOps I (A :: Γ) R)
    (r : Comp pqAtomicOps I (B0 :: Γ) R) (ρ : Env Γ) {b : B0.denote},
    ρ.get v = .inr b → P r (.cons b ρ) → P (.caseSum (.var v) l r) ρ) ∧
  (∀ {Γ : KiCtx} {A B0 : KiTy} (c : Comp pqAtomicOps I (A :: Γ) R)
    (a : A.denote) (b : B0.denote) (ρ : Env Γ),
    P c (.cons a ρ) → P (compRename wkRen1 c) (.cons a (.cons b ρ)))

attribute [local irreducible] compRename in
theorem dispatchKeyIndQ_elim {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {σ R : KiTy}
    (P : ∀ {Γ : KiCtx}, Comp pqAtomicOps I Γ R → Env Γ → Prop) (d : DispatchSteps P)
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13} (s : σ.denote) (t : KeyIndQuery S)
    (hArm : let tl := ReductionDsl.Env.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)
      match t with
      | .initPrin u => P a0 (.cons u tl) | .corruptIK u => P a1 (.cons u tl)
      | .genSPK u j => P a2 (.cons (u, j) tl) | .genOPK u j o => P a3 (.cons (u, j, o) tl)
      | .initiateOPK u i bu => P a4 (.cons (u, i, bundleV bu) tl)
      | .initiateNoOPK u i bu => P a5 (.cons (u, i, bundleV bu) tl)
      | .acceptOPK k j o hd => P a6 (.cons (k, j, o, hdrV hd) tl)
      | .acceptNoOPK k j l hd => P a7 (.cons (k, j, l, hdrV hd) tl)
      | .testSession sid => P a8 (.cons (sidV sid) tl) | .roQuery sec => P a9 (.cons sec tl)
      | .revealDhSecrets => P a10 (.cons () tl) | .revealSessionKey sid => P a11 (.cons (sidV sid) tl)
      | .registerKey sk => P a12 (.cons sk tl) | .revealSpkSk u j => P a13 (.cons (u, j) tl)) :
    P (dispatchKeyIndQ S .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
  unfold dispatchKeyIndQ
  dsimp only [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
  cases t <;> (
    repeat first
      | refine d.2.2 _ _ _ _ ?_
      | refine d.1 _ _ _ _ rfl ?_
      | refine d.2.1 _ _ _ _ rfl ?_
    exact hArm)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms
