/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedT appear in exported signature
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessFig8QPred appears in exported signature
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import F8ChalNatInv appears in exported signature
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap appears in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow appear in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC appears in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signature
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, sessOpAnsCap appear in exported signature
public import Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred  -- proof-setup: allow-public-import sessChalQPred appears in exported signature
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Mathlib.Tactic.Linarith
import ProofLib.Solvers

/-!
# `#51` Per-Step `sessFig8QPred` Certificate (`SimFig8QPred51`)

**Not trusted.** Proves `#51`'s `hStepQPred` premise (`sessChalQPred (fig8SmWireBij ℓ Pt)
(sessFig8QPred ℓ n)` across `simFig8HaltedRawStepC`) from `F8Reach`, `HonestSerLeF8`,
`F8ChalNatInv (min qep (q + 4))`, and `Q_sess`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (pGet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr GhostStT Iface PtT SMTag Sig Ty U64 Var
  atomicSessionOps atomicSig e2eSessionCodec fig8CtT fig8HdrT fig8SmIface lctT smQT smQenc smRT
  wireSaltCtT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseOutT parseRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE
  simFig8HaltedRawStepC simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow eLet eMapOpt
  eraseFirstNatC eval_listGetDConstE findChainIdxE getChainDE ghostAcceptC mEpoch
  modifyChainAcceptC sOpPure scBase ssChains ssHonest ssMir ssPq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrBody
  simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE mkCAtomicE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT
  recvNewOfFwdC recvOutT recvSameInpT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKSAtomicC
  fwdAnsInpT fwhToAnsInp honestFindE onAcceptPureAtomicC onAnswerPureAtomicC poLct poPk poPq' poT?
  recvSameBranchAtomicC resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW
  semFwdAnswerAtomicC semFwdHookAtomicC semResyncAtomicC)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalSer fig8SmChalSer_bits_inr
  fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessFig8QPred sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 F8ChalNatBase F8ChalNatInv)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bytes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap fits_wire_of_ramWidthOK parseRecvAtomicC_pw_sessOK
  pq_len_le_3600000_of_sat_pqShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestFig8CtShp layEnc_len_le_tyDomBits natCap outerPrimCap outerSessXS simFullShp spqrSiteD1600
  tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (liftSessReE_fst_sessOK
  liftSessReE_ite_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew (findRevHonestIdxE_sessOK
  recvNewEvictedE_sessOK recvNewSCAmbE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (exprFitsW_of_noGrowE
  exprWork_of_noOpE fits_of_le_outerSessXS getChainDE_sessOK ghostChainShp honestFindE_sessOK
  mkCE_pred_sessOK natCap_mono noGrowE noGrow_sessOK noOpE noOpE_of_noGrowE qFree_of_noOpE
  sat_bv256 sat_bytes32_of_len_le sat_optPt sat_u64 wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeBase HonestSerLeF8
  honestSerLe_mem)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred (callSub1C_qFree_qpred
  callSub1C_qpred compQFit_congr liftSessReC_bind_sessOK_qpred liftSessReC_bind_uncond_qpred
  liftSessReC_caseOpt_qFree_qpred liftSessReC_caseOpt_qpred liftSessReC_ite_qpred_uncond
  liftSessReC_qpred_of_queriesIn_false liftSessReC_query_qFree_qpred liftSessReC_ret_bind_qFree_qpred
  liftSessReE_qpred qFree_findChainIdxE queriesIn_parseRecvAtomicC queriesIn_renameM_loc
  sessChalQPred sessOK_qFree_with_eq simFig8HaltedStepSendC_qpred simFig8StepCorrC_qpred)

namespace Computational.Proofs.WordRAM.Session.SimFig8QPred51

/-! ## §1. Private Receive-Subtree Helpers -/

section PrivateHelpers

private theorem foldr_findIdx_lt {α : Type} (p : α → Bool) :
    ∀ (ys : List α) (k : ℕ),
      (ys.foldr (fun x (acc : Option ℕ × ℕ) =>
        (if p x then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 = some k →
      k < ys.length
  | [], _, h => nomatch h
  | x :: ys, k, h => by
      dsimp only [List.foldr] at h; by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact Nat.succ_pos _
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k0, hk0, rfl⟩ := h; exact Nat.succ_lt_succ (foldr_findIdx_lt p ys k0 hk0)

private theorem getD_chain_epoch_lt {ℓ : ℕ} {Pt : Type} :
    ∀ (cs : List (ghostChainT ℓ Pt).denote) (ci : ℕ),
      (∀ g ∈ cs, g.2.1 < 2 ^ 60) → (cs.getD ci (none, (0, (0, [])))).2.1 < 2 ^ 60
  | [], ci, _ => by cases ci <;> exact Nat.two_pow_pos 60
  | g :: _, 0, hcs => hcs g (List.mem_cons_self ..)
  | _ :: rest, ci + 1, hcs =>
      getD_chain_epoch_lt rest ci (fun y hy => hcs y (List.mem_cons_of_mem _ hy))

private def GoodRecvCt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (W_cap nc : ℕ)
    (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c ∧
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c

private theorem GoodRecvCt.mono_nc {ℓ W_cap nc nc' : ℕ} {Pt : Type} [BitCodec Pt]
    (hle : nc ≤ nc') {c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : GoodRecvCt W_cap nc c) : GoodRecvCt W_cap nc' c :=
  ⟨⟨⟨h.1.1.1.trans hle, h.1.1.2⟩, h.1.2.1.trans hle, h.1.2.2⟩, h.2⟩

private theorem wireFig8CtShp_of_wireFig8CtShp {ℓ M W_cap nc : ℕ} {Pt : Type} [BitCodec Pt]
    {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hs0 : Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp M nc) c0)
    (hserLe : c0.2.2.1.1.length ≤ W_cap) :
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) c0 :=
  ⟨hs0.1, hs0.2.1, ⟨sat_bytes32_of_len_le hserLe, hs0.2.2.1.2⟩, hs0.2.2.2⟩

private theorem cap_dl_ij_of_wireLen {ℓ n W_cap : ℕ} (h9 : 9 * W_cap + 1 ≤ n) :
    9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n := by
  dsimp only [sessQueryMaxF8]; bound_solve

private theorem extract_some_len {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : ReductionDsl.Ops (atomicSig ℓ Pt)} (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (st : (simHaltedT ℓ Pt).denote) (x : Bool × Bytes × Bool)
    (hx : (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt) (O' := O')).eval
      (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) = some x) :
    x.2.1.length ≤ L_inj ℓ n ∧ 9 * x.2.1.length + 1 ≤ n := by
  dsimp only [Q_sess] at hQ
  rcases inp with ((((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _)
  · cases hx
  · cases hx
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']; change c.length ≤ L_inj ℓ n ∧ 9 * c.length + 1 ≤ n
    have h1 : (BitCodec.encode c).length ≤ n := by
      change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n at hQ
      simp only [List.length_cons, List.length_append] at hQ; omega
    have h2 := bv8List_encode_length c; dsimp only [L_inj]; omega
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']; change c.length ≤ L_inj ℓ n ∧ 9 * c.length + 1 ≤ n
    have h1 : (BitCodec.encode c).length ≤ n := by
      change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n at hQ
      simp only [List.length_cons, List.length_append] at hQ; omega
    have h2 := bv8List_encode_length c; dsimp only [L_inj]; omega
  · cases hx

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "F8Op" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem queriesIn_false_evalCKSAtomicC [SampleableType Pt] {L B_cap T Kc : ℕ}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr F8Op Γ _) :
    QueriesIn (fun _ => False) (evalCKSAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap T Kc inpE) := by
  dsimp only [evalCKSAtomicC, knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC,
    candFinishIterC, chainSeedIterC, QueriesIn]
  exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem queriesIn_false_onAcceptPureAtomicC [SampleableType Pt] {L qep : ℕ}
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr F8Op Γ _) :
    QueriesIn (fun _ => False) (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) L qep inpE) := by
  dsimp only [onAcceptPureAtomicC, modifyChainAcceptC, ghostAcceptC, eraseFirstNatC, QueriesIn]
  exact ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩

private theorem findChainIdxE_eval_lt_five {Γ : List (Ty (atomicSig ℓ Pt))}
    {csE : Expr F8Op Γ (.list (ghostChainT ℓ Pt))} {rkE : Expr F8Op Γ _} {ρ : Env Γ} {ci : ℕ}
    (hci : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) csE rkE).eval ρ = some ci) : ci < 5 := by
  let cs := csE.eval ρ; let rk := rkE.eval ρ
  let p : (ghostChainT ℓ Pt).denote → Bool := fun g => match g.1 with
    | none => false
    | some pk => (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) .pkEq (.pair (.var .zero) (.var (.succ .zero)))).eval
        (.cons pk (.cons rk .nil))
  have heval : (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) csE rkE).eval ρ =
      ((cs.take 5).foldr (fun g (acc : Option ℕ × ℕ) =>
        (if p g then some 0 else acc.1.map (· + 1), acc.2 + 1)) (none, 0)).1 := by
    dsimp only [findChainIdxE, eLet, Expr.eval, Expr.v0]; congr 1
    exact congrArg (fun f => List.foldr f (none, 0) (cs.take 5))
      (funext fun g => funext fun acc => by
        rcases g with ⟨_ | pk, _⟩ <;> rcases acc with ⟨_ | _, _⟩ <;> rfl)
  rw [heval] at hci
  exact lt_of_lt_of_le (foldr_findIdx_lt p (cs.take 5) ci hci) (List.length_take_le 5 cs)

private theorem honestLookupE_good {Lq qep : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {sCE : Expr F8Op Γ (simFullT ℓ Pt)} {qBE : Expr F8Op Γ .bool} {wE : Expr F8Op Γ (B 32)}
    {ρ : Env Γ} {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc0 : (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) Lq sCE qBE wE).eval ρ = some c0)
    {b : (simBaseT ℓ Pt).denote} (hb : (sCE.eval ρ).1 = b)
    (hHon : HonestSerLeBase (ℓ := ℓ) (Pt := Pt) b) (hNat : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep b) :
    c0.2.2.1.1.length ≤ (wE.eval ρ).length ∧ CtNatLt60 (ℓ := ℓ) (Pt := Pt) c0 := by
  dsimp only [honestLookupE, eLet, eMapOpt, ssHonest, scBase, Expr.v0, Expr.v1, Expr.eval,
    Env.get] at hc0
  rcases hf : List.find? _ (List.take Lq ((Env.cons (t := .prod (simFullT ℓ Pt) (.prod .bool (B 32)))
      (sCE.eval ρ, (qBE.eval ρ, wE.eval ρ)) ρ).get Var.zero).1.1.2.2.2.2.1) with _ | wc
  · rw [hf] at hc0; exact nomatch hc0
  · rw [hf] at hc0; injection hc0 with hc0'; rw [← hc0']
    have hmem : wc ∈ b.2.2.2.2.1 := hb ▸ List.mem_of_mem_take (List.mem_of_find?_eq_some hf)
    have hfS := List.find?_some hf; change (wc.1 == wE.eval ρ && _) = true at hfS
    exact ⟨honestSerLe_mem hHon hmem (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hfS).1),
      hNat.2.2.2.2 wc hmem⟩

section WithBitCodec

variable [BitCodec Pt]

private theorem qd_dl_ij_qpred [SampleableType Pt] {W_cap nc n : ℕ}
    (hnc : nc < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {g₀ : SMTag} (hg : g₀ = .dl ∨ g₀ = .ij) :
    ∀ (x : ((fig8SmIface ℓ Pt).dom g₀).denote),
      (match g₀, x with
        | .dl, (_, c) => GoodRecvCt W_cap nc c
        | .ij, (_, c) => GoodRecvCt W_cap nc c
        | _, _ => False) →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n) (.inr (.inr g₀)) x := by
  have hbnc : ReductionDsl.bits nc ≤ 62 := bits_le_of_lt_pow (by decide : 0 < 62) hnc
  rcases hg with rfl | rfl <;> (
    intro x hx
    obtain ⟨hxSat, hNat⟩ : GoodRecvCt W_cap nc x.2 := by rcases x with ⟨_, _⟩; exact hx
    have hlay := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom _)
      (tyFlat_noTbl _ (fig8SmDom_tyFlat _)) ((), wireFig8CtShp W_cap nc) x ⟨trivial, hxSat⟩
    have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 _ x
    have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] _).bits x).length ≤
        24 + (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom _) (tyFlat_noTbl _ (fig8SmDom_tyFlat _))) x).length := by
      rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
      exact Nat.add_le_add_right (by decide) _
    have hinr : (BitCodec.encode (fig8ToQ ℓ Pt _ x)).length ≤
        (BitCodec.encode (.inr (fig8ToQ ℓ Pt _ x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length := by
      change _ ≤ (true :: BitCodec.encode (fig8ToQ ℓ Pt _ x)).length
      simp only [List.length_cons]; omega
    have htb : 24 + tyDomBits ((fig8SmIface ℓ Pt).dom .dl) ((), wireFig8CtShp W_cap nc) ≤
        9 * W_cap + 1400 := by
      dsimp only [fig8SmIface, CryptoGames.SM.smIface, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
        wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]; linarith
    rw [← hb] at hinr
    have hlen := ((hinr.trans hl).trans (Nat.add_le_add_left hlay 24)).trans (htb.trans hCap)
    rcases x with ⟨_, _⟩; exact ⟨hlen, trivial, hNat⟩)

section WithW

variable {w : ℕ} [SampleableType Pt]

local notation "F8Base" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "F8J" hw0:max =>
  reSampI F8Base (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
local notation "F8QC" => QueryCode F8Base
local notation "LReC" hw0:max c:max => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c
local notation "LReE" hw0:max e:max => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e
local notation "F8Tbl" => sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
local notation "F8QFit" n:max A:max hw0:max c:max ρ:max =>
  compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n)) (LReC hw0 c) ρ

private theorem f8E {n : ℕ} {hw0 : 0 < w} (A : AnsPred (F8J hw0)) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr F8Op Γ t) (ρ : Env Γ) :
    F8QFit n A hw0 (.ret e) ρ :=
  liftSessReE_qpred (fig8SmWireBij ℓ Pt) A e ρ

private theorem f8NoQ {n : ℕ} {hw0 : 0 < w} (A : AnsPred (F8J hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) Γ t)
    (hq : QueriesIn (fun _ => False) c) (ρ : Env Γ) : F8QFit n A hw0 c ρ :=
  liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A c hq ρ

private theorem f8Bind {n : ℕ} {hw0 : 0 < w} {A : AnsPred (F8J hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) Γ a}
    {k : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) (a :: Γ) t} {ρ : Env Γ}
    (hc : F8QFit n A hw0 c ρ) (hk : ∀ v, F8QFit n A hw0 k (.cons v ρ)) :
    F8QFit n A hw0 (.bind c k) ρ :=
  liftSessReC_bind_uncond_qpred (fig8SmWireBij ℓ Pt) hc hk

private theorem f8RetBind {n : ℕ} {hw0 : 0 < w} {A : AnsPred (F8J hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr F8Op Γ a} {k : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) (a :: Γ) t} {ρ : Env Γ}
    (hq : qFree F8Tbl e = true) (hk : F8QFit n A hw0 k (.cons (e.eval ρ) ρ)) :
    F8QFit n A hw0 (.bind (.ret e) k) ρ :=
  liftSessReC_ret_bind_qFree_qpred (fig8SmWireBij ℓ Pt) hq hk

private theorem f8Ite {n : ℕ} {hw0 : 0 < w} {A : AnsPred (F8J hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {b : Expr F8Op Γ .bool}
    {c d : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) Γ t} {ρ : Env Γ}
    (hc : F8QFit n A hw0 c ρ) (hd : F8QFit n A hw0 d ρ) : F8QFit n A hw0 (.ite b c d) ρ :=
  liftSessReC_ite_qpred_uncond (fig8SmWireBij ℓ Pt) hc hd

private theorem f8CaseOpt {n : ℕ} {hw0 : 0 < w} {A : AnsPred (F8J hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {e : Expr F8Op Γ (.opt a)}
    {nc : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) Γ t}
    {sc : Comp F8Op (withAtomicSmp (fig8SmIface ℓ Pt)) (a :: Γ) t} {ρ : Env Γ}
    (hq : qFree F8Tbl e = true) (hn : e.eval ρ = none → F8QFit n A hw0 nc ρ)
    (hs : ∀ x, e.eval ρ = some x → F8QFit n A hw0 sc (.cons x ρ)) :
    F8QFit n A hw0 (.caseOpt e nc sc) ρ :=
  liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt) hq hn hs

private theorem f8Query {n : ℕ} {hw0 : 0 < w} {A : AnsPred (F8J hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {g : SMTag} {e : Expr F8Op Γ ((fig8SmIface ℓ Pt).dom g)}
    {ρ : Env Γ} (hq : qFree F8Tbl e = true)
    (hpred : sessFig8QPred ℓ n ((fig8SmWireBij ℓ Pt).toQ g (e.eval ρ))) :
    F8QFit n A hw0 (.query (I := withAtomicSmp (fig8SmIface ℓ Pt)) g e) ρ :=
  liftSessReC_query_qFree_qpred (fig8SmWireBij ℓ Pt) hq hpred

private theorem semResyncAtomicC_qpred {W_cap j n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (idA idB : IdentityKey) (L qep T : ℕ) (hnc : natCap j < 2 ^ 62)
    (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr F8Op Γ (resyncInpT ℓ Pt)) (hqfInp : qFree F8Tbl inpE = true)
    (ρ : Env Γ) (hc0 : GoodRecvCt W_cap (natCap j) (inpE.eval ρ).2.2.2.2.2.2.1) :
    F8QFit n A hw0 (semResyncAtomicC idA idB L qep T inpE) ρ := by
  dsimp only [semResyncAtomicC]
  exact f8RetBind hqfInp (f8CaseOpt rfl (fun _ => f8E A _ _) fun _ _ =>
    f8Bind (f8Query rfl (qd_dl_ij_qpred (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hnc hCap (Or.inl rfl) _ hc0))
      fun _ => f8NoQ A _ (by
        dsimp only [QueriesIn]
        exact ⟨trivial, trivial, queriesIn_false_onAcceptPureAtomicC _, trivial⟩) _)

private theorem semFwdAnswerAtomicC_qpred {W_cap j n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (idA idB : IdentityKey) (L qep T : ℕ)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr F8Op Γ (fwdAnsInpT ℓ Pt))
    (hqfInp : qFree F8Tbl inpE = true) (ρ : Env Γ)
    (hc' : GoodRecvCt W_cap (natCap (j + 1)) (inpE.eval ρ).2.2.2.2.2.2.2) :
    F8QFit n A hw0 (semFwdAnswerAtomicC idA idB L qep T inpE) ρ := by
  dsimp only [semFwdAnswerAtomicC]
  exact f8RetBind hqfInp (f8Bind
    (f8Ite
      (f8Query rfl (qd_dl_ij_qpred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hnc1 hCap (Or.inl rfl) _ hc'))
      (f8Query rfl (qd_dl_ij_qpred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hnc1 hCap (Or.inr rfl) _ hc')))
    fun _ => f8NoQ A _ (by
      dsimp only [QueriesIn, onAnswerPureAtomicC]
      exact ⟨⟨trivial, trivial, trivial, queriesIn_false_onAcceptPureAtomicC _⟩, trivial⟩) _)

private theorem semFwdHookAtomicC_qpred {W_cap j n : ℕ} {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) {WD : SiteD F8Op (F8J hw0)}
    (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {Binp : ℕ}
    (inpE : Expr F8Op Γ (fwdHookInpT ℓ Pt))
    (hinp : SessOK w (aEnc ℓ Pt) A WD P (LReE hw0 inpE)
      (fun _ x => (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧
        GoodRecvCt W_cap (natCap (j + 1)) x.2.2.2.2.2.2.2.2) Binp)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    F8QFit n A hw0 (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE) ρ := by
  have hnc : natCap j < 2 ^ 62 := lt_of_le_of_lt (natCap_mono (Nat.le_succ j)) hnc1
  dsimp only [semFwdHookAtomicC]
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hinp hp hρ (f8E A inpE ρ)
    fun x ⟨hhon, hc'⟩ _ =>
    f8CaseOpt rfl
      (fun _ => semFwdAnswerAtomicC_qpred A idA idB L qep T hnc1 hCap (fwhToAnsInp .v0) rfl
        (.cons x ρ) hc') fun c0 hopt =>
      f8Ite
        (f8Bind (f8NoQ A _ (queriesIn_false_evalCKSAtomicC idA idB _) _) fun r? =>
          f8CaseOpt rfl (fun _ => f8E A _ _) fun r0 _ =>
            semResyncAtomicC_qpred A idA idB L qep T hnc hCap _ rfl
              (.cons r0 (.cons r? (.cons c0 (.cons x ρ)))) (hhon c0 hopt))
        (semFwdAnswerAtomicC_qpred A idA idB L qep T hnc1 hCap (fwhToAnsInp .v1) rfl
          (.cons c0 (.cons x ρ)) hc')

private abbrev RecvSamePre (W_cap qep q j : ℕ) (x : (recvSameInpT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
  F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧ x.2.2.1.length ≤ W_cap ∧
  x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 ∧ x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
  (∀ c0, x.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0)

private abbrev RecvNewPre (W_cap qep q j : ℕ) (x : (recvNewInpT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
  RawSnapsWF x.1.2.2.2 ∧ F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧
  x.2.2.1.length ≤ W_cap ∧ x.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60 ∧
  x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
  (∀ c0, x.2.2.2.2.2 = some c0 → GoodRecvCt W_cap (natCap j) c0)

private abbrev RecvHookPre (W_cap qep q j : ℕ) (x : (recvHookInpT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
  RawSnapsWF x.1.2.2.2 ∧ HonestSerLeBase (ℓ := ℓ) (Pt := Pt) x.1.1 ∧
  F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep x.1.1 ∧ x.2.2.1.length ≤ W_cap

section RecvSameIrred

attribute [local irreducible] liftSessReC compQFit sessChalQPred

private theorem recvSameBranchAtomicC_qpred {W_cap q j n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (qc : F8QC)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {ρ₀ : Env [recvSameInpT ℓ Pt]} (hp₀ : RecvSamePre W_cap qep q j (envHd ρ₀))
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    F8QFit n A hw0 (recvSameBranchAtomicC idA idB L qep B_cap T Kc .v0) ρ₀ := by
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  rcases ρ₀ with (_ | ⟨x0, _ | _⟩)
  obtain ⟨hSatFull, hNatBase, hWlen, hLctLt60, hLctLen, hHonOpt⟩ := hp₀
  dsimp only [recvSameBranchAtomicC]
  refine f8RetBind rfl ?_
  let ρ₁ : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] := .cons x0 (.cons x0 .nil)
  refine f8Ite (f8E A _ ρ₁) ?_
  let P1 : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → Prop := fun ρ' => envHd ρ' = x0
  let csE : Expr F8Op [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] (.list (ghostChainT ℓ Pt)) :=
    pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)
  have hcs0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1 (LReE hw0 csE)
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs) 0 :=
    noGrow_sessOK _ rfl fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨x, _⟩); have hx : x = x0 := hp'; rw [hx]
      let b0 : Bool := x0.2.1
      change Sat _ _ _ (if b0 = true then x0.1.1.2.2.2.2.2.1.2 else x0.1.1.2.2.2.2.2.1.1)
      cases b0 <;> [exact hSatFull.1.2.2.2.2.2.1.1; exact hSatFull.1.2.2.2.2.2.1.2]
  have hgE := sessOK_qFree_with_eq (W := Fig8G Pt ℓ) rfl
    (getChainDE_sessOK hw64 (natCap j) hcs0 (noGrow_sessOK (P := P1) (rsmCi .v0) rfl (fun _ _ _ => trivial)))
  have hgEpLt : ∀ ρ', P1 ρ' → ((getChainDE csE (rsmCi .v0)).eval ρ').2.1 < 2 ^ 60 := by
    rintro (_ | ⟨x, tl⟩) hp'; have hx : x = x0 := hp'; rw [hx]
    let ρx : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] := .cons x0 tl
    have hcsLen : (csE.eval ρx).length ≤ 5 := by
      let b0 : Bool := x0.2.1
      change (if b0 = true then x0.1.1.2.2.2.2.2.1.2 else x0.1.1.2.2.2.2.2.1.1).length ≤ 5
      cases b0 <;> [exact hSatFull.1.2.2.2.2.2.1.1.1; exact hSatFull.1.2.2.2.2.2.1.2.1]
    have hcsLt : ∀ gc ∈ csE.eval ρx, gc.2.1 < 2 ^ 60 := by
      let b0 : Bool := x0.2.1
      change ∀ gc : (ghostChainT ℓ Pt).denote,
        gc ∈ (if b0 = true then x0.1.1.2.2.2.2.2.1.2 else x0.1.1.2.2.2.2.2.1.1) → gc.2.1 < 2 ^ 60
      cases b0 <;> [exact hNatBase.2.2.1; exact hNatBase.2.2.2.1]
    change ((getChainDE csE (rsmCi .v0)).eval ρx).2.1 < 2 ^ 60
    rw [getChainDE, eval_listGetDConstE 5 csE (rsmCi .v0)
      (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) ρx hcsLen]
    exact getD_chain_epoch_lt (csE.eval ρx) ((rsmCi .v0).eval ρx) hcsLt
  have hgENat : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (LReE hw0 (getChainDE csE (rsmCi .v0)))
      (fun _ (g : (ghostChainT ℓ Pt).denote) =>
        Sat (aEnc ℓ Pt) (ghostChainT ℓ Pt) (ghostChainShp (natCap j)) g ∧ g.2.1 < 2 ^ 60) 0 :=
    hgE.conseq (fun _ h => h) (fun ρ' _ hp' h => ⟨h.1, h.2 ▸ hgEpLt ρ' hp'⟩) le_rfl
  have hgT := liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1) ∧ t < 2 ^ 60)
    (liftSessReE_snd_sessOK (Q₂ := fun _ (p : ℕ × ℕ × List ℕ) => p.1 ≤ natCap j ∧ p.1 < 2 ^ 60)
      hgENat (fun _ _ h => ⟨h.1.2.1, h.2⟩)) (fun _ _ h => ⟨h.1.trans hncLe, h.2⟩)
  let Qc : Env [recvSameInpT ℓ Pt, recvSameInpT ℓ Pt] → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ c' => GoodRecvCt W_cap (natCap (j + 1)) c'
  have hfb := (liftSessReE_pair_sessOK
    (liftSessReE_pair_sessOK hgT (noGrow_sessOK (P := P1)
      (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) op) (poT? (rsmParsed .v0)) rfl
      (fun _ _ _ => sat_optPt hPt _)))
    (noGrow_sessOK (P := P1)
      (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        lct.1 ≤ natCap (j + 1) ∧ lct.1 < 2 ^ 60 ∧ lct.2.1.1.length ≤ x0.2.2.1.length)
      (poLct (rsmParsed .v0)) rfl fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨x, _⟩); have hx : x = x0 := hp'; rw [hx]
        exact ⟨(le_of_lt hLctLt60).trans (Nat.le_add_right _ _), hLctLt60, hLctLen⟩)).conseq
    (Q' := Qc) (B' := 0) (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨htLe, htLt⟩, hT1⟩, hlctLe, hlctLt, hlctLen⟩ =>
      ⟨⟨⟨htLe, hT1⟩, hlctLe, ⟨sat_bytes32_of_len_le (hlctLen.trans hWlen), sat_u64 _⟩,
        sat_bv256 _⟩, ⟨htLt, hlctLt⟩⟩) le_rfl
  have hmkC := (mkCE_pred_sessOK hw64 hw192 Qc
    (noGrow_sessOK (P := P1) (rsmHonest .v0) rfl fun ρ' hp' _ c0 hc0 => by
      rcases ρ' with (_ | ⟨x, _⟩); have hx : x = x0 := hp'; rw [hx] at hc0
      exact (hHonOpt c0 hc0).mono_nc hncLe)
    hfb).conseq (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by bound_solve)
  have hz := fun {t : Ty (atomicSig ℓ Pt)} (e : Expr F8Op _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P1)
      (Q := fun ρ' v => v = e.eval ρ') e hng (fun _ _ _ => rfl)
  have hfwdInp := (liftSessReE_pair_sessOK (hz (rsmSC .v0) rfl) (liftSessReE_pair_sessOK
    (hz (rsmQ .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmW .v0) rfl) (liftSessReE_pair_sessOK
      (hz (rsmIsDel .v0) rfl) (liftSessReE_pair_sessOK (hz (.some (rsmCi .v0)) rfl)
        (liftSessReE_pair_sessOK (hz (poPk (rsmParsed .v0)) rfl) (liftSessReE_pair_sessOK
          (hz (poPq' (rsmParsed .v0)) rfl) (liftSessReE_pair_sessOK
            (hz (rsmHonest .v0) rfl) hmkC)))))))).conseq
    (Q' := fun _ (y : (fwdHookInpT ℓ Pt).denote) =>
      (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧
      GoodRecvCt W_cap (natCap (j + 1)) y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun ρ' _ hp' ⟨_, _, _, _, _, _, _, hhonEq, hcWire⟩ => by
      rcases ρ' with (_ | ⟨x, _⟩); have hx : x = x0 := hp'; rw [hx] at hhonEq
      exact ⟨fun c0 hc0 => hHonOpt c0 (hhonEq.symm.trans hc0), hcWire⟩) le_rfl
  exact semFwdHookAtomicC_qpred A idA idB L qep B_cap T Kc hnc1 hCap _ hfwdInp rfl ⟨hρ₀.1, hρ₀⟩

end RecvSameIrred

private theorem recvNew_ep1_sessOK {q j qep : ℕ} (hw64 : 64 ≤ w) (hqep60 : qep + 2 < 2 ^ 60)
    {hw0 : 0 < w} (A : AnsPred (F8J hw0)) (qc : F8QC) (hncFit : Fits w (natCap (j + 1)))
    (inp0 : (recvNewInpT ℓ Pt).denote)
    (hSatFull : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) inp0.1)
    (hNatBase : F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep inp0.1.1) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] => envHd (envTl (envTl ρ')) = inp0)
      (LReE hw0 (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
      (fun _ ep1 => ep1 ≤ natCap (j + 1) ∧ ep1 < 2 ^ 60) 0 := by
  have h1fit : Fits w 1 := by change 1 < 2 ^ w; bound_solve
  have hnc1Step : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; bound_solve
  let epE : Expr F8Op [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] .nat :=
    pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))
  have hnoAdd : noOpE (.add epE (.nat 1)) = true := by
    dsimp only [noOpE]; simp [noOpE_of_noGrowE epE rfl]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
  have hEv : ∀ ρ' : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt], envHd (envTl (envTl ρ')) = inp0 →
      (epE.eval ρ' : ℕ) ≤ natCap j ∧ (epE.eval ρ' : ℕ) ≤ qep + 1 := by
    rintro (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩) hp'; have hx2 : x2 = inp0 := hp'; rw [hx2]
    change (if inp0.2.1 = true then inp0.1.1.1.2.2.1.2 else inp0.1.1.1.2.2.1.1) ≤ natCap j ∧
      (if inp0.2.1 = true then inp0.1.1.1.2.2.1.2 else inp0.1.1.1.2.2.1.1) ≤ qep + 1
    cases inp0.2.1 <;> [exact ⟨hSatFull.1.1.2.2.1.1, hNatBase.1.1⟩;
                        exact ⟨hSatFull.1.1.2.2.1.2, hNatBase.1.2⟩]
  exact SessOK.ret A _
    (fun ρ' hp' _ => ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) epE rfl ρ', h1fit,
      fits_mono ((Nat.add_le_add_right (hEv ρ' hp').1 1).trans hnc1Step) hncFit⟩)
    (fun ρ' hp' _ => ⟨(Nat.add_le_add_right (hEv ρ' hp').1 1).trans hnc1Step,
      lt_of_le_of_lt (Nat.add_le_add_right (hEv ρ' hp').2 1) hqep60⟩)
    (fun ρ' _ _ => le_of_eq (exprWork_of_noOpE _ _ hnoAdd ρ'))

private theorem recvNew_fwdInp_sessOK {W_cap q j : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (qep : ℕ) (hqep60 : qep + 2 < 2 ^ 60)
    {hw0 : 0 < w} (A : AnsPred (F8J hw0)) (qc : F8QC) (hncFit : Fits w (natCap (j + 1)))
    (inp0 : (recvNewInpT ℓ Pt).denote) (hp0 : RecvNewPre W_cap qep q j inp0) :
    let P2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop :=
      fun ρ' => envHd (envTl (envTl ρ')) = inp0
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (LReE hw0
        (.pair .v1 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
          (.pair (.fst (.snd (.snd (.snd .v2)))) (.pair (.none : Expr F8Op _ (.opt .nat))
            (.pair (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))
              (.pair (.fst (.fst (.snd (.snd (.snd (.snd .v2))))))
                (.pair
                  (.ite (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2)))))
                    (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
                    .none (.snd (.snd (.snd (.snd (.snd .v2))))))
                  (.ite (recvNewEvictedE (.snd (.snd (.snd (.snd (.snd .v2)))))
                    (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1)))
                    (.pair (.pair (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2)))
                      (.nat 1)) (.some .v0))
                      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))))
                    (mkCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                      (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd (.snd .v2)))))
                      (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1))
                      (.some .v0)
                      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))))))))))))))
      (fun _ y => (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧
        GoodRecvCt W_cap (natCap (j + 1)) y.2.2.2.2.2.2.2.2)
      (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 16000)))))))) := by
  intro P2
  obtain ⟨hSatFull, _, hNatBase, hWlen, hLctLt60, hLctLen, hHonOpt⟩ := hp0
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hep1_ok := recvNew_ep1_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hqep60 A qc hncFit inp0 hSatFull hNatBase
  have hz2 := fun {t : Ty (atomicSig ℓ Pt)} (e : Expr F8Op _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2) (Q := fun _ _ => True)
      e hng (fun _ _ _ => trivial)
  have hev2 := recvNewEvictedE_sessOK (hz2 (.snd (.snd (.snd (.snd (.snd .v2))))) rfl)
    (hep1_ok.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  let Qc2 : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] →
      (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun _ c' => GoodRecvCt W_cap (natCap (j + 1)) c'
  have hfb2 := (liftSessReE_pair_sessOK
    (liftSessReE_pair_sessOK hep1_ok (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc)
      (P := P2) (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) op) (.some .v0) rfl
      (fun _ _ _ => sat_optPt hPt _)))
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2)
      (Q := fun _ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        lct.1 ≤ natCap (j + 1) ∧ lct.1 < 2 ^ 60 ∧ lct.2.1.1.length ≤ W_cap)
      (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2))))))))) rfl fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩); have hx2 : x2 = inp0 := hp'; rw [hx2]
        exact ⟨(le_of_lt hLctLt60).trans (Nat.le_add_right _ _), hLctLt60, hLctLen.trans hWlen⟩)).conseq
    (Q' := Qc2) (B' := 0) (fun _ h => h) (fun _ _ _ ⟨⟨⟨htLe, htLt⟩, hT1⟩, hlctLe, hlctLt, hlctW⟩ =>
      ⟨⟨⟨htLe, hT1⟩, hlctLe, ⟨sat_bytes32_of_len_le hlctW, sat_u64 _⟩, sat_bv256 _⟩,
        ⟨htLt, hlctLt⟩⟩) le_rfl
  have hmkC2 := (mkCE_pred_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 hw192 Qc2
    (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
      rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩); have hx2 : x2 = inp0 := hp'
      rw [hx2] at hc0; exact (hHonOpt c0 hc0).mono_nc hncLe)
    hfb2).conseq (B' := 16000) (fun _ h => h) (fun _ _ _ h => h) (by bound_solve)
  have hhonArg2 := (liftSessReE_ite_sessOK (Q := fun (_ : Env [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt]) opt =>
      ∀ c0, opt = some c0 → GoodRecvCt W_cap (natCap j) c0)
      hev2 (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h))
      (noGrow_sessOK (.snd (.snd (.snd (.snd (.snd .v2))))) rfl fun ρ' hp' _ c0 hc0 => by
        rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨x2, _ | _⟩⟩⟩); have hx2 : x2 = inp0 := hp'
        rw [hx2] at hc0; exact hHonOpt c0 hc0)).conseq (B' := 0)
      (fun _ h => h) (fun _ _ _ h => h) (by bound_solve)
  have hc'Arg2 := (liftSessReE_ite_sessOK (Q := Qc2) hev2
      (hfb2.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le 16000)) hmkC2).conseq (B' := 16000)
      (fun _ h => h) (fun _ _ _ h => h) (by bound_solve)
  exact (liftSessReE_pair_sessOK (hz2 .v1 rfl) (liftSessReE_pair_sessOK
    (hz2 (.fst (.snd .v2)) rfl) (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd .v2))) rfl)
      (liftSessReE_pair_sessOK (hz2 (.fst (.snd (.snd (.snd .v2)))) rfl) (liftSessReE_pair_sessOK
        (hz2 .none rfl) (liftSessReE_pair_sessOK
          (hz2 (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))) rfl)
          (liftSessReE_pair_sessOK (hz2 (.fst (.fst (.snd (.snd (.snd (.snd .v2)))))) rfl)
            (liftSessReE_pair_sessOK hhonArg2 hc'Arg2)))))))).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, _, _, _, _, _, hhonSat, hcWire⟩ => ⟨hhonSat, hcWire⟩) le_rfl

section RecvNewIrred

attribute [local irreducible] liftSessReC compQFit sessChalQPred

private theorem recvNewOfFwdC_qpred {W_cap q j n : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (L qep B_cap T Kc : ℕ) (hqep60 : qep + 2 < 2 ^ 60) {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (qc : F8QC)
    (hnc1 : natCap (j + 1) < 2 ^ 62) (hncFit : Fits w (natCap (j + 1)))
    (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n) {ρ₀ : Env [recvNewInpT ℓ Pt]}
    (hp₀ : RecvNewPre W_cap qep q j (envHd ρ₀)) (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    F8QFit n A hw0 (recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (semFwdHookAtomicC idA idB L qep B_cap T Kc .v0)) ρ₀ := by
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩)
  let ρ₀ : Env [recvNewInpT ℓ Pt] := .cons inp0 .nil
  dsimp only [recvNewOfFwdC]; refine f8Ite (f8E A _ ρ₀) ?_
  let P0 : Env [recvNewInpT ℓ Pt] → Prop := fun ρ' =>
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ').1 ∧ RawSnapsWF (envHd ρ').1.2.2.2
  have hambBind := recvNewSCAmbE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 q j hncFit
    (noGrow_sessOK (P := P0) (.fst .v0) rfl fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, _⟩); exact hp')
    (noGrow_sessOK (P := P0) (Q := fun _ _ => True) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hambBind ⟨hp₀.1, hp₀.2.1⟩ hρ₀
    (f8E A _ ρ₀) fun sAmb _ hsAmbFit => f8Ite (f8E A _ _) ?_
  let P1 : Env [simFullT ℓ Pt, recvNewInpT ℓ Pt] → Prop := fun ρ' => envHd (envTl ρ') = inp0
  have hscrTOpt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (LReE hw0 (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))))
      (fun _ (opt : (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))).denote) =>
        ∀ x : (PtT (ℓ := ℓ) (Pt := Pt)).denote, opt = some x → True) 0 :=
    noGrow_sessOK (Q := fun _ (opt : (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))).denote) =>
      ∀ x : (PtT (ℓ := ℓ) (Pt := Pt)).denote, opt = some x → True) _ rfl (fun _ _ _ _ _ => trivial)
  refine liftSessReC_caseOpt_qpred (fig8SmWireBij ℓ Pt) hscrTOpt
    (fun ρ' _ _ => f8E A _ ρ')
    (fun ρ₂ hp₂ hρ₂ => f8Ite (f8E A _ ρ₂) (callSub1C_qpred (fig8SmWireBij ℓ Pt)
      (recvNew_fwdInp_sessOK hw64 hw192 hPt qep hqep60 A qc hncFit inp0 hp₀)
      (fun _ hpf hρf => semFwdHookAtomicC_qpred A idA idB L qep B_cap T Kc hnc1 hCap .v0
        (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc)
          (P := fun (ρ' : Env [fwdHookInpT ℓ Pt]) =>
            (∀ c0, (envHd ρ').2.2.2.2.2.2.2.1 = some c0 → GoodRecvCt W_cap (natCap j) c0) ∧
            GoodRecvCt W_cap (natCap (j + 1)) (envHd ρ').2.2.2.2.2.2.2.2)
          .v0 rfl (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, _⟩); exact hp')) hpf hρf)
      hp₂.1 hρ₂)) rfl ⟨hsAmbFit, hρ₀⟩

end RecvNewIrred

private theorem parseRecv_lift_eq (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (idA idB : IdentityKey) (Bc : ℕ) (qBE : Expr F8Op Γ .bool) (pqE wE : Expr F8Op Γ (B 32)) :
    LReC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (withAtomicSmp (fig8SmIface ℓ Pt)) idA idB Bc qBE pqE wE) =
    LReC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE) := rfl

private theorem recvHook_parseStep {W_cap q j : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (qc : F8QC)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) (inp0 : (recvHookInpT ℓ Pt).denote)
    (hSatFull : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) inp0.1)
    (hWlen : inp0.2.2.1.length ≤ W_cap) :
    let ρ₀ : Env [recvHookInpT ℓ Pt] := .cons inp0 .nil
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ' => ρ' = ρ₀)
      (LReC hw0 (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB (2 ^ 32)
        (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))))
      (fun ρ' opt => ∀ parsed, opt = some parsed →
        parsed.2.2.2.2.1 < 2 ^ 60 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd ρ').2.2.1.length)
      (0 + 0 + 0 + 1650 * W_cap + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) := by
  intro ρ₀
  have hparse0 := parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hWio A qc hCrypto idA idB (2 ^ 32)
    (by bound_solve) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0)))
    (.fst (.snd (.snd .v0)))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) _ rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) _ rfl fun ρ' hp' _ => by
      rw [hp']
      have hpqSat : Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
          (if inp0.2.1 = true then inp0.1.1.2.1.2 else inp0.1.1.2.1.1) := by
        cases inp0.2.1 <;> [exact hSatFull.1.2.1.1; exact hSatFull.1.2.1.2]
      exact pq_len_le_3600000_of_sat_pqShp hℓ _ hpqSat)
    (noGrow_sessOK (P := fun ρ' => ρ' = ρ₀) _ rfl fun ρ' hp' _ => ⟨by rw [hp']; exact hWlen, rfl⟩)
  rw [parseRecv_lift_eq hw0] at hparse0
  exact hparse0.conseq (fun _ h => h) (fun ρ' opt _ hpost parsed hopt => by
    have hpInfo := hpost parsed hopt; rcases hpInfo.2.2.2.2.2 with ⟨w0, hwEq, hlen8, _⟩
    have hwEq' : (envHd ρ').2.2.1 = w0 := by rcases ρ' with (_ | ⟨_, _⟩); exact hwEq
    exact ⟨lt_of_le_of_lt hpInfo.2.2.2.2.1 (by bound_solve),
      hwEq' ▸ le_trans (Nat.le_add_right _ 8) hlen8⟩) le_rfl

private theorem recvHook_honestLkp {W_cap q j : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hqFit : Fits w q)
    (hW100 : Fits w (100 * W_cap + 2 ^ 30)) {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (qc : F8QC)
    (inp0 : (recvHookInpT ℓ Pt).denote) (parseOpt : Option (parseOutT ℓ Pt).denote)
    (parsed : (parseOutT ℓ Pt).denote)
    (hSatFull : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) inp0.1)
    (hWlen : inp0.2.2.1.length ≤ W_cap) :
    let ρ₂ : Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] :=
      .cons parsed (.cons parseOpt (.cons inp0 .nil))
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) (fun ρ' => ρ' = ρ₂)
      (LReE hw0 (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))))
      (fun ρ' opt => (∀ c0, opt = some c0 →
          Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
        opt = (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q (.fst .v2) (.fst (.snd .v2))
          (.fst (.snd (.snd .v2)))).eval ρ')
      (q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
  intro ρ₂
  exact sessOK_qFree_with_eq (W := Fig8G Pt ℓ) rfl
    ((honestFindE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100
      (P := fun ρ' => ρ' = ρ₂) (sCE := .fst .v2) (qBE := .fst (.snd .v2))
      (wE := .fst (.snd (.snd .v2)))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hSatFull)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ' hp' _ => by rw [hp']; exact hWlen)).conseq
      (B' := q * (150 * ℓ + 2 ^ 27) + 2 ^ 20) (fun _ h => h) (fun _ _ _ h => h) (by bound_solve))

private theorem recvHook_afterParse_qpred {W_cap qep q j n : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (hqFit : Fits w q) (hW100 : Fits w (100 * W_cap + 2 ^ 30)) {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (qc : F8QC)
    (sameBranchC : Comp F8Op (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp F8Op (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt))
    (hsame : ∀ ρs, RecvSamePre W_cap qep q j (envHd ρs) → EnvFitsW w (aEnc ℓ Pt) ρs →
      F8QFit n A hw0 sameBranchC ρs)
    (hnew : ∀ ρn, RecvNewPre W_cap qep q j (envHd ρn) → EnvFitsW w (aEnc ℓ Pt) ρn →
      F8QFit n A hw0 newBranchC ρn)
    (inp0 : (recvHookInpT ℓ Pt).denote) (parseOpt : Option (parseOutT ℓ Pt).denote)
    (parsed : (parseOutT ℓ Pt).denote) (hp0 : RecvHookPre W_cap qep q j inp0)
    (hlctLt60 : parsed.2.2.2.2.1 < 2 ^ 60)
    (hlctLen : parsed.2.2.2.2.2.1.1.length ≤ inp0.2.2.1.length)
    (hparsedFit : ValFitsW w (aEnc ℓ Pt) (parseOutT ℓ Pt) parsed)
    (hparseFit : ValFitsW w (aEnc ℓ Pt) (.opt (parseOutT ℓ Pt)) parseOpt)
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) (.cons inp0 .nil)) :
    let ρ₂ : Env [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt] :=
      .cons parsed (.cons parseOpt (.cons inp0 .nil))
    F8QFit n A hw0
      (.bind (.ret (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))))
        (.caseOpt
          (findChainIdxE (pGet (ssChains (scBase (.fst .v3))) (.fst (.snd .v3)))
            (.fst (.snd (.snd .v1))))
          (callSub1C newBranchC
            (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3)))
              (.pair (.snd (.snd (.snd .v3))) (.pair .v1 .v0))))))
          (callSub1C sameBranchC
            (.pair (.fst .v4) (.pair (.fst (.snd .v4)) (.pair (.fst (.snd (.snd .v4)))
              (.pair (.snd (.snd (.snd .v4))) (.pair .v2 (.pair .v1 .v0))))))))) ρ₂ := by
  intro ρ₂
  obtain ⟨hSatFull, hSnapsWF, hHonBase, hNatBase, hWlen⟩ := hp0
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h5lt : (5 : ℕ) < 2 ^ 64 := by omega
  have hhonLkp := recvHook_honestLkp hw64 hw192 hℓ hqFit hW100 A qc inp0 parseOpt parsed
    hSatFull hWlen
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hhonLkp rfl
    ⟨hparsedFit, hparseFit, hρ₀⟩ (liftSessReE_qpred (fig8SmWireBij ℓ Pt) A _ ρ₂)
    fun honOpt ⟨hhonPost, hhonEq⟩ hhonFit => ?_
  have hhonWire : ∀ c0, honOpt = some c0 → GoodRecvCt W_cap (natCap j) c0 := fun c0 hc0 => by
    obtain ⟨hl, hnat0⟩ := honestLookupE_good (hhonEq.symm.trans hc0) rfl hHonBase hNatBase
    exact ⟨wireFig8CtShp_of_wireFig8CtShp (M := L_honest ℓ) (hhonPost c0 hc0)
      (Nat.le_trans hl hWlen), hnat0⟩
  refine liftSessReC_caseOpt_qFree_qpred (fig8SmWireBij ℓ Pt)
    (qFree_findChainIdxE rfl rfl) (ρ := .cons honOpt ρ₂)
    (fun _ => callSub1C_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt)) rfl
      (hnew _ ⟨hSatFull, hSnapsWF, hNatBase, hWlen, hlctLt60, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit⟩, trivial⟩))
    (fun ci hci => callSub1C_qFree_qpred (fig8SmWireBij ℓ Pt) rfl
      (v := (inp0.1, inp0.2.1, inp0.2.2.1, inp0.2.2.2, parsed, honOpt, ci)) rfl
      (hsame _ ⟨hSatFull, hNatBase, hWlen, hlctLt60, hlctLen, hhonWire⟩
        ⟨⟨hρ₀.1.1, hρ₀.1.2.1, hρ₀.1.2.2.1, hρ₀.1.2.2.2, hparsedFit, hhonFit,
          lt_of_lt_of_le (lt_trans (findChainIdxE_eval_lt_five hci) h5lt) h2pow⟩, trivial⟩))

private theorem recvHookOfBranchesC_qpred {W_cap qep q j n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) {hw0 : 0 < w}
    (A : AnsPred (F8J hw0)) (qc : F8QC)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 A qc)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep60 : qep + 2 < 2 ^ 60) (hj : j < q)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) (hCap : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n)
    {ρ₀ : Env [recvHookInpT ℓ Pt]} (hp₀ : RecvHookPre W_cap qep q j (envHd ρ₀))
    (hρ₀ : EnvFitsW w (aEnc ℓ Pt) ρ₀) :
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam idA idB qep q
      fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    F8QFit n A hw0
      (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp) ρ₀ := by
  intro fwdSpec sameSpec newSpec
  rcases ρ₀ with (_ | ⟨inp0, _ | _⟩)
  let ρ₀ : Env [recvHookInpT ℓ Pt] := .cons inp0 .nil
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hnc1 : natCap (j + 1) < 2 ^ 62 := by
    dsimp only [natCap]; have h1 := Nat.mul_le_mul_right 25010 (show j + 1 ≤ 2 ^ 32 by omega)
    have h2 : (2 : ℕ) ^ 60 + 2 ^ 32 * 25010 < 2 ^ 62 := by bound_solve
    exact lt_of_le_of_lt (Nat.add_le_add_left h1 _) h2
  have hncFit : Fits w (natCap (j + 1)) := lt_of_lt_of_le (lt_trans hnc1 (by bound_solve)) h2w
  have hqFit : Fits w q := lt_of_lt_of_le (lt_trans (by omega : q < 2 ^ 32) (by bound_solve)) h2w
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by bound_solve) hWio
  dsimp only [recvHookOfBranchesC]; refine f8Ite (f8E A _ ρ₀) ?_
  have hparseCall := recvHook_parseStep hw64 hw192 hPt hℓ idA idB A qc hCrypto hWio inp0
    hp₀.1 hp₀.2.2.2.2
  have hparseQ : F8QFit n A hw0
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) idA idB (2 ^ 32)
        (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0)))
        (.fst (.snd (.snd .v0)))) ρ₀ := by
    rw [← parseRecv_lift_eq hw0]
    exact f8NoQ A _ (queriesIn_parseRecvAtomicC _ _ idA idB (2 ^ 32) _ _ _) ρ₀
  refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hparseCall rfl hρ₀ hparseQ
    fun parseOpt hparsePost hparseFit =>
    f8CaseOpt rfl (fun _ => f8E A _ _) fun parsed hpOpt => ?_
  have hpOpt' : parseOpt = some parsed := hpOpt
  have hparsedFit : ValFitsW w (aEnc ℓ Pt) (parseOutT ℓ Pt) parsed := by
    rw [hpOpt'] at hparseFit; exact hparseFit
  obtain ⟨hlctLt60, hlctLen⟩ := hparsePost parsed hpOpt'
  exact recvHook_afterParse_qpred hw64 hw192 hℓ hqFit hW100 A qc sameSpec.comp newSpec.comp
    (fun _ hps hρs => recvSameBranchAtomicC_qpred hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2)
      (50000 * q) (25001 * q + 25000) A qc hnc1 hCap hps hρs)
    (fun _ hpn hρn => recvNewOfFwdC_qpred hw64 hw192 hPt idA idB q qep (2 ^ 32 + q + 2)
      (50000 * q) (25001 * q + 25000) hqep60 A qc hnc1 hncFit hCap hpn hρn)
    inp0 parseOpt parsed hp₀ hlctLt60 hlctLen hparsedFit hparseFit hρ₀

end WithW

end WithBitCodec

end PrivateHelpers

/-! ## §2. Exported `#51` Per-Step `sessFig8QPred` Theorem -/

/-- **`#51` `hStepQPred` Discharger** (`BankedSessionSpecsS4SessSlack`). -/
theorem simFig8HaltedRawStepC_sessChalQPred {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote)
      (t : (SessG ℓ).Domain),
      k < q → F8Reach ℓ q (k + 1) s →
      (HonestSerLeF8 s ∧ F8ChalNatInv (ℓ := ℓ) (Pt := Pt) (min qep (q + 4)) s) →
      Q_sess ℓ n t →
      compQFit (I := reSampI
          (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n))
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
            (min qep (q + 4)) q))
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) := by
  have _ := hLaw; have _ := hnMin
  intro idA idB k s t hk hR ⟨hHon, hNat⟩ ht
  obtain ⟨kPt, hk512, hkPt⟩ := hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPt p).trans_le hk512
  let qep_eff := min qep (q + 4)
  have hqep60 : qep_eff + 2 < 2 ^ 60 := by
    have := Nat.min_le_right qep (q + 4); bound_solve
  have hqepEffFit : Fits w (qep_eff + 1) :=
    fits_mono (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hqep
  let hw0 := pos_of_ramWordWindow hWin
  have hkq : k + 1 ≤ q := Nat.succ_le_of_lt hk
  have hfit : EnvFitsW w (aEnc ℓ Pt)
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil) :
        Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) :=
    ⟨f8Reach_valFitsW hWin.1 hℓ hq32 hkq hR, valFitsW_smQenc hWin.1 hℓ hW t ht, trivial⟩
  dsimp only [simFig8HaltedRawStepC, simHaltedStepDispatchC]
  rw [liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ rfl,
    liftSessReC_ite_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ rfl]
  dsimp only [compQFit]; split
  · split
    · exact simFig8HaltedStepSendC_qpred (qep := qep) (qep_eff := qep_eff) (k := k + 1)
        hWin hPt hℓ hq32 (Nat.succ_pos k) hkq hW hqepEffFit C K idA idB Dh encPt encT decT lam
        t ht (P := fun ρ => ρ = .cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        (by rintro ρ rfl; exact ⟨hR, rfl⟩) _ rfl hfit
    · refine simFig8StepCorrC_qpred (q := q) hw0 C K Dh encPt encT decT lam _ ?_ _ _
      exact ⟨⟨trivial, trivial, (queriesIn_renameM_loc _ _ _).mpr
        (by simp only [simFig8StepCorrC, simFig8StepCorrBody, QueriesIn, and_true])⟩, trivial⟩
  · rename_i x hx
    obtain ⟨hLinj, h9n⟩ := extract_some_len t ht s x hx
    let ρ₁ : Env (.prod .bool (.prod (B 32) .bool) ::
        [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) :=
      .cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
    have hρ₁ : EnvFitsW w (aEnc ℓ Pt) ρ₁ :=
      ⟨⟨trivial, valFitsW_bytes_of_le (M := L_inj ℓ n)
        (fits_mono (by omega) (fits_wire_of_ramWidthOK hℓ hW).1) hLinj, trivial⟩, hfit⟩
    let W_cap := x.2.1.length; let j := q - (k + 1)
    have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
    have hq1Fit : Fits w (q + 1) :=
      lt_of_lt_of_le (lt_trans (by omega : q + 1 < 2 ^ 32) (by bound_solve)) h2w
    have hWioInj : Fits w (400 * L_inj ℓ n + 2 ^ 31) := by
      refine fits_of_le_outerSessXS (qep := qep) hWin.1 hℓ hW ?_
      dsimp only [L_inj, L_honest, outerSessXS]; have := Nat.div_le_self n 9; bound_solve
    have hWio : Fits w (400 * W_cap + 2 ^ 31) :=
      fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hLinj) _) hWioInj
    have hW100 : Fits w (100 * L_inj ℓ n + 2 ^ 30) := fits_mono (by bound_solve) hWioInj
    let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    have hCrypto := f8CryptoQuerySuite_opCap (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw0
      (fig8AnsCap ℓ q n)
    let A := fig8ChalAnsA_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    have hjOpt := (liftSessReE_ite_sessOK (Q := fun _ _ => True)
        (noGrow_sessOK (.snd (.snd .v0)) rfl (fun _ _ _ => trivial))
        (findRevHonestIdxE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (A := A) (qc := qc) hWin.1 hWin.2 hℓ q q j (L_inj ℓ n)
          hq1Fit hW100 (P := fun ρ' => ρ' = ρ₁) (honestE := ssHonest (scBase (.fst .v1)))
          (qBE := .fst .v0) (wE := .fst (.snd .v0)) rfl rfl rfl
          fun ρ' hp' => by subst hp'; exact ⟨hR.1.1.1.2.2.2.2.1, hLinj⟩)
        ((noGrow_sessOK .none rfl (fun _ _ _ => trivial)).conseq (fun _ h => h)
          (fun _ _ _ h => h) (Nat.zero_le _))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    refine liftSessReC_bind_sessOK_qpred (fig8SmWireBij ℓ Pt) hjOpt rfl hρ₁ (f8E A _ ρ₁)
      fun jOpt _ hjOptFit => ?_
    let ρ₂ : Env (.opt .nat :: .prod .bool (.prod (B 32) .bool) ::
        [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) := .cons jOpt ρ₁
    have hhookArg := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc)
      (P := fun ρ' => ρ' = ρ₂) (Q := fun _ x' => RecvHookPre W_cap qep_eff q j x')
      (.pair (.fst .v2) .v1) rfl fun ρ' hp' _ => by
        subst hp'; exact ⟨hR.1.1, hR.2, hHon, hNat, le_rfl⟩
    exact f8Bind (callSub1C_qpred (fig8SmWireBij ℓ Pt) hhookArg
        (fun _ hph hρh => recvHookOfBranchesC_qpred hWin.1 hWin.2 hPt hℓ idA idB A qc hCrypto hq32
          hqep60 (by omega) hWio (cap_dl_ij_of_wireLen h9n) hph hρh)
        rfl ⟨hjOptFit, hρ₁⟩)
      (fun _ => f8E A _ _)

end Computational.Proofs.WordRAM.Session.SimFig8QPred51
