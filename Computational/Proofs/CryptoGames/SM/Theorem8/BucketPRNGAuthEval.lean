/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
import Computational.Proofs.ReductionDsl.Notation
import VCVio.OracleComp.EvalDist.Measure

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthEval

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface Env Expr Comp CostedReduction isGameQuery handlerImpl)
open scoped _root_.Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme SMScheme)
open _root_.CryptoGames.CKA
  (CKASort CKASamp CKAOp ckaOps ckaSamplers ckaHdrTy ckaHdrCtTy ckaPsTy ckaPsEnc ckaPsDec ckaSMQ)
open _root_.CryptoGames.PRFPRNG
  (prngSig prngOps prngIface prngSamplers prngSMCodec)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult MakesAtMostQueries authLosingConditionsAvoided
   lastLeakGuessAdmissible ltOpt ltOptE ltOptE_eval letE_eval maxN maxN_eval orE orE_eval
   not_eval isSomeE isSomeE_eval pair_eval pGet pGet_eval partyEnc validGuessE validGuessE_eval
   smRrDec smRrEnc spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks HooksC HooksCAgrees HooksVRInv ConfigEC ConfigECAgrees Policy TComp
   SMEngineInv SMVRInv SMStateBoundedEngine
   mkPartiesE mkPartiesE_eval realPartyE realPartyE_eval
   cRecEnc cGsTy cGsEnc esTy esEnc esG esH esAbort esMk
   cGsSt cGsEpoch cGsIdx cGsTL cGsWin cGsInitE_eval
   cEpMgmtE cEpMgmtE_eval epMgmt_lists_eq cRecordE cRecordE_eval
   cCorrAllowedE cCorrAllowedE_eval cAfterCorrE cAfterCorrE_eval
   cAuthOKE cAuthOKE_eval optNatLit optNatLit_eval
   vpΓ vpRoot vpVS vpVR vpTcurNat vpTblEnc vpEnc
   vSend vSendC vSendC_eval vSend_eq_bind vSendStep1_bounded vRecv_bounded
   commitE abortE transmitE corrE deliverE deliverEC deliverEC_eval injectE injectEC injectEC_eval
   transmitE_inv deliverE_inv injectE_inv corrE_inv implE_vrInv run_liftH_bind
   eval_bind_ret eval_ite eval_caseOpt eval_bind eval_ret)
open _root_.CryptoGames.SM.Engine.RedPRNG (liftP_eq_liftM)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty mkParties sampleT SchemeAdversary
   prngVpTy abortedParties abortedPartiesE abortedPartiesE_eval bucketAuthCfgEC
   query_process_eval query_challPrng_eval query_challPrf_eval query_prngCorr_eval)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak bucketAuthCfg PRNGBucketAuthState resolveCorrRoot liftPBucketAuth
   lookupPRNGBucketAuthF rootPRNGBucketAuthHybrid hooksPRNGBucketAuthHybrid
   initPRNGBucketAuthHybrid PRNGBucketAuthEState isHonestHdrPRNGBucket
   hooksPRNGBucketAuthMain hooksPRNGBucketAuthForgedHdr implPRNGBucketAuthGen
   runPRNGAuthBucketHybridGen redPRNGAuthBucketHybridMain redPRNGAuthBucketHybridForgedHdr
   redPRNGAuthBucketHybrid pbaTableEntryTy prngBucketAuthHsTy prngBucketAuthEsTy
   prngBucketAuthRedEsTy prngBucketAuthStage2RedEsTy prngBucketAuthHsEnc
   postLeakBucketE pbaHsCache pbaHsFTbl pbaHsCorrRoot pbaHsEmptyE
   pbaHsSetCache pbaHsSetFTblAt pbaHsSetCorrRoot resolveCorrRootE pbaTableLookupE
   lookupPRNGBucketAuthFC rootPRNGBucketAuthHybridC prngBucketAuthStartSendC
   prngBucketAuthStartRecvC prngBucketAuthFsSendC prngBucketAuthFsRecvC
   prngBucketAuthCommitC prngBucketAuthRevealC hooksPRNGBucketAuthC isHonestHdrPRNGBucketE
   prngBucketAuthMainStartRecvC prngBucketAuthForgedHdrRevealC hooksPRNGBucketAuthMainC
   hooksPRNGBucketAuthForgedHdrC initPRNGBucketAuthEStateC redPRNGAuthBucketHybridProg)

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff, $xs,*] $(loc)?)

/-! ### Polymorphic `ReductionDsl` evaluation combinators -/

private theorem eval_caseSum_inl {S : Sig} {O : Ops S} {ι} {tspec : OracleSpec ι}
    {I : Iface S tspec} {Γ' t1 t2 u}
    {e : Expr O Γ' (.sum t1 t2)} {c1 : Comp O I (t1 :: Γ') u} {c2 : Comp O I (t2 :: Γ') u}
    {ρ : Env Γ'} {a : Ty.denote t1} (he : e.eval ρ = .inl a) :
    (Comp.caseSum e c1 c2).eval ρ = c1.eval (Env.cons a ρ) := by
  simp [Comp.eval, he]

private theorem eval_caseSum_inr {S : Sig} {O : Ops S} {ι} {tspec : OracleSpec ι}
    {I : Iface S tspec} {Γ' t1 t2 u}
    {e : Expr O Γ' (.sum t1 t2)} {c1 : Comp O I (t1 :: Γ') u} {c2 : Comp O I (t2 :: Γ') u}
    {ρ : Env Γ'} {b : Ty.denote t2} (he : e.eval ρ = .inr b) :
    (Comp.caseSum e c1 c2).eval ρ = c2.eval (Env.cons b ρ) := by
  simp [Comp.eval, he]

private theorem eval_bind_ret_ite {S : Sig} {O : Ops S} {ι} {tspec : OracleSpec ι}
    {I : Iface S tspec} {Γ' a u}
    {e : Expr O Γ' a} {cond : Expr O (a :: Γ') .bool}
    {cT cF : Comp O I (a :: Γ') u} {ρ : Env Γ'} {v : a.denote} {b : Bool}
    (hv : e.eval ρ = v) (hb : cond.eval (.cons v ρ) = b) :
    ((Comp.ret e).bind (Comp.ite cond cT cF)).eval ρ =
      (if b then cT else cF).eval (.cons v ρ) := by
  rw [eval_bind_ret, hv, eval_ite, hb]; cases b <;> rfl

private theorem with_comp_env {S : Sig} {O : Ops S} {ι} {tspec : OracleSpec ι}
    {I : Iface S tspec} {Γ' u β}
    {c : Comp O I Γ' u} {ρ : Env Γ'} {f : Ty.denote u → β} {rhs}
    (h : ∀ ρ' : Env Γ', ρ' = ρ → (f <$> c.eval ρ') = rhs) :
    (f <$> c.eval ρ) = rhs := h ρ rfl

/-! ### Private evaluation bridge under canonical scheme bindings -/

section EvalCore

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
  (prngInit : KR → RSt) (lam : I) (sampKR : ProbComp KR)

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps cka.initA cka.initB cka.send cka.receive prngInit prng.up
    fs.initSender fs.initReceiver fs.send fs.receive
    (· == ·) (· == ·) (· == ·) (· == ·) lam (default : E)
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR ($ᵗ KC) ($ᵗ CCoins) ($ᵗ I) ($ᵗ K)

local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaHsTy" => @prngBucketAuthHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaVpTy" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaRedEsTy" => @prngBucketAuthRedEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaStage2RedEsTy" => @prngBucketAuthStage2RedEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaCodec" => prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaHs" => PRNGBucketAuthState T RSt K I
local notation "pbaES" => EState (VP Γ T (Option RSt) SS RS) M (Header T × E) pbaHs
local notation "pbaSt" => PRNGBucketAuthEState Γ T RSt SS RS M E K I
local notation "pbaSpec" => spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)

private abbrev pbaVpEnc : VP Γ T (Option RSt) SS RS → Ty.denote pbaVpTy :=
  vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I)
    (KR := KR) (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
    (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)

private abbrev pbaRedEsEnc (st : pbaSt) : Ty.denote pbaRedEsTy :=
  (esEnc pbaVpEnc prngBucketAuthHsEnc st.1, st.2)

private abbrev pbaStage2RedEsEnc (fm : Bool) (st : pbaSt) : Ty.denote pbaStage2RedEsTy :=
  (pbaRedEsEnc st, fm)

private def PBAInv (L k : ℕ) (h : pbaHs) : Prop :=
  ∀ t0, (h.fTable t0).length + k ≤ L

private theorem PBAInv.mono {L k k' : ℕ} (hk : k' ≤ k) {h : pbaHs}
    (hInv : PBAInv L k h) : PBAInv L k' h := fun t0 => by have := hInv t0; omega

private theorem PBAInv.len_le {L k : ℕ} {h : pbaHs}
    (hInv : PBAInv L k h) (t0 : ℕ) : (h.fTable t0).length ≤ L := by have := hInv t0; omega

private theorem PBAInv.step {L k : ℕ} {h h' : pbaHs}
    (hInv : PBAInv L (k + 1) h) (hlen : ∀ t0, (h'.fTable t0).length ≤ (h.fTable t0).length + 1) :
    PBAInv L k h' := fun t0 => by have := hInv t0; have := hlen t0; omega

private def pbaNoDoomPolicy : Policy := ⟨false, none, 0⟩

@[local simp] private theorem pbaNoDoomPolicy_leakDoom {St Msg C : Type}
    (g g' : GameState St Msg C) : pbaNoDoomPolicy.leakDoom g g' = false := by
  simp [pbaNoDoomPolicy, Policy.leakDoom]

@[local simp] private theorem pbaNoDoomPolicy_corrDoom {St Msg C : Type}
    (g : GameState St Msg C) (P : Party) : pbaNoDoomPolicy.corrDoom g P = false := by
  simp [pbaNoDoomPolicy, Policy.corrDoom]

private def hkPbaMode (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    Bool → Hooks (PRFPRNG.spec RSt I K) pbaHs Γ T RSt SS RS M E CCoins Γ (Option RSt) SS RS
  | true => hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL t
  | false => hooksPRNGBucketAuthMain cka prng fs Δcka qep tL t

private abbrev hkPbaModeC (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    Bool → HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) pbaHsTy
  | true =>
    hooksPRNGBucketAuthForgedHdrC (ckaInitA := cka.initA) (ckaInitB := cka.initB)
      (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prngInit) (prngUp := prng.up)
      (fsInitSender := fs.initSender) (fsInitReceiver := fs.initReceiver)
      (fsSend := fs.send) (fsReceive := fs.receive)
      (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
      (lam := lam) (defaultE := default)
      (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
      (sampI := $ᵗ I) (sampK := $ᵗ K) L B Δcka qep tL t
  | false =>
    hooksPRNGBucketAuthMainC (ckaInitA := cka.initA) (ckaInitB := cka.initB)
      (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prngInit) (prngUp := prng.up)
      (fsInitSender := fs.initSender) (fsInitReceiver := fs.initReceiver)
      (fsSend := fs.send) (fsReceive := fs.receive)
      (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
      (lam := lam) (defaultE := default)
      (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
      (sampI := $ᵗ I) (sampK := $ᵗ K) L B Δcka qep tL t

private abbrev pbaCfgEC (Δcka : ℕ) (tL : Option ℕ) : ConfigEC OO :=
  bucketAuthCfgEC (ckaInitA := cka.initA) (ckaInitB := cka.initB)
    (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prngInit) (prngUp := prng.up)
    (fsInitSender := fs.initSender) (fsInitReceiver := fs.initReceiver)
    (fsSend := fs.send) (fsReceive := fs.receive)
    (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
    (lam := lam) (defaultE := default) Δcka tL

private abbrev pbaProg (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :=
  redPRNGAuthBucketHybridProg (ckaInitA := cka.initA) (ckaInitB := cka.initB)
    (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prngInit) (prngUp := prng.up)
    (fsInitSender := fs.initSender) (fsInitReceiver := fs.initReceiver)
    (fsSend := fs.send) (fsReceive := fs.receive)
    (eqT := (· == ·)) (eqI := (· == ·)) (eqM := (· == ·)) (eqE := (· == ·))
    (lam := lam) (defaultE := default)
    (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
    (sampI := $ᵗ I) (sampK := $ᵗ K) L B Δcka qep fs.maxSkip tL t

private theorem eval_sample_k {Γ'} (ρ : Env Γ') :
    (@Comp.sample _ _ _ OO II _ CKASamp.k .unit).eval ρ =
      (sampleT K : PRFPRNG.AdversaryComp RSt I K K) := by
  simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, sampleT]
  exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ K)

private theorem eval_sample_ccoins {Γ'} (ρ : Env Γ') :
    (@Comp.sample _ _ _ OO II _ CKASamp.ccoins .unit).eval ρ =
      (sampleT CCoins : PRFPRNG.AdversaryComp RSt I K CCoins) := by
  simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, sampleT]
  exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ CCoins)

private theorem eval_sample_kc {Γ'} (ρ : Env Γ') :
    (@Comp.sample _ _ _ OO II _ CKASamp.kc .unit).eval ρ =
      (sampleT KC : PRFPRNG.AdversaryComp RSt I K KC) := by
  simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, sampleT]
  exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ KC)

private theorem eval_sample_bit {Γ'} (ρ : Env Γ') :
    (@Comp.sample _ _ _ OO II _ CKASamp.bit .unit).eval ρ =
      (sampleT Bool : PRFPRNG.AdversaryComp RSt I K Bool) := by
  simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, sampleT]
  exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ Bool)

/-! #### Basic expression & `fTable` length helpers -/

private theorem pba_foldr_lookup_eq (ik : I) (tbl : List (I × K)) :
    tbl.foldr (fun x (acc : Option K) => if (ik == x.1) = true then some x.2 else acc) none =
      tbl.lookup ik := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩; simp only [List.foldr_cons, List.lookup_cons, ih]; cases ik == k <;> rfl

private theorem postLeakBucketE_eval {O : Ops S} {vpT : Ty S} {VPt : Type}
    (vpEncFn : VPt → vpT.denote) (tL : Option ℕ) {Γ'}
    (ctxE : Expr O Γ' (cGsTy vpT)) (ρ : Env Γ') (ctx : GameState VPt M (Header T × E))
    (hctx : ctxE.eval ρ = cGsEnc (vpT := vpT) vpEncFn ctx) :
    (postLeakBucketE tL ctxE).eval ρ = postLeak tL ctx := by
  unfold postLeakBucketE postLeak
  have hTL : (cGsTL ctxE).eval ρ = ctx.tL := by simp [cGsTL, hctx, cGsEnc, Expr.eval]
  rcases hcur : ctx.tL with _ | cur
  · simp [Expr.eval, hTL, hcur]
  · simp only [Expr.eval, hTL, hcur]
    rw [ltOptE_eval (O' := O) (optNatLit tL) .v0 (Env.cons (t := .nat) cur ρ)]
    simp [optNatLit_eval, Expr.eval, Expr.v0]

private theorem resolveCorrRootE_eval {O : Ops S} {Γ'}
    (hE : Expr O Γ' pbaHsTy) (epE : Expr O Γ' .nat) (σvE : Expr O Γ' (.opt (.base .sig)))
    (ρ : Env Γ') (h : pbaHs) (hh : hE.eval ρ = prngBucketAuthHsEnc h) :
    (resolveCorrRootE hE epE σvE).eval ρ = resolveCorrRoot h (epE.eval ρ) (σvE.eval ρ) := by
  unfold resolveCorrRootE resolveCorrRoot; rw [letE_eval]
  set ep := epE.eval ρ; set σv := σvE.eval ρ
  have h0 : (Expr.pair hE (.pair epE σvE)).eval ρ = (prngBucketAuthHsEnc h, ep, σv) := by
    simp [Expr.eval, hh, ep, σv]
  rw [h0]
  rcases σv with _ | σ
  · rcases hcr : h.corrRoot with _ | ⟨eC, σC⟩
    · simp [prngBucketAuthHsEnc, pbaHsCorrRoot, hcr, Expr.eval, Expr.v0]
    · by_cases hEq : ep = eC <;>
        simp [prngBucketAuthHsEnc, pbaHsCorrRoot, hcr, hEq, BEq.beq, Expr.eval, Expr.v0, Expr.v1]
  · simp [Expr.eval, Expr.v0]

private theorem pbaTableLookupE_eval (L : ℕ) {Γ'}
    (tblE : Expr OO Γ' (.list (@pbaTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') (hL : (tblE.eval ρ).length ≤ L) :
    (pbaTableLookupE L tblE ikE).eval ρ = (tblE.eval ρ).lookup (ikE.eval ρ) := by
  unfold pbaTableLookupE; rw [letE_eval]
  have htake : (tblE.eval ρ).take L = tblE.eval ρ := List.take_of_length_le hL
  simp only [prngOps, ckaOps, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, htake]
  exact pba_foldr_lookup_eq (ikE.eval ρ) (tblE.eval ρ)

private abbrev cacheMatch (h : pbaHs) (t0 : ℕ) (tn0 : T) : Option (Option RSt × K) :=
  match h.cache t0 with
  | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
  | none => none

private theorem pbaCacheMatch_eval {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (tE : Expr OO Γ' .nat)
    (tnE' : Expr OO (.prod (.base CKASort.t) (.prod (.opt (.base CKASort.sig)) (.base CKASort.k)) :: Γ')
      (.base .t))
    (ρ : Env Γ') (h : pbaHs) (t0 : ℕ) (tn0 : T)
    (hh : hE.eval ρ = prngBucketAuthHsEnc h) (ht : tE.eval ρ = t0)
    (htn : ∀ v, tnE'.eval (.cons v ρ) = tn0) :
    (Expr.caseOpt (.tget (pbaHsCache hE) tE) .none
      (.ite (.op (O := OO) CKAOp.eqT (.pair (.fst .v0) tnE')) (.some (.snd .v0)) .none)).eval ρ =
      cacheMatch h t0 tn0 := by
  rcases hcache : h.cache t0 with _ | ⟨tCached, σc, kVal⟩
  · simp [cacheMatch, hh, ht, pbaHsCache, prngBucketAuthHsEnc, hcache, Expr.eval]
  · by_cases hEqT : tCached = tn0 <;>
      simp [cacheMatch, hh, ht, htn, pbaHsCache, prngBucketAuthHsEnc, prngOps, ckaOps, hcache,
        hEqT, BEq.beq, Expr.eval, Expr.v0]

private theorem pbaRealPartyE_eval {Γ'}
    (vpE : Expr OO Γ' pbaVpTy) (σE : Expr OO Γ' (.base .sig))
    (ρ : Env Γ') (vp : VP Γ T (Option RSt) SS RS) (σ : RSt)
    (hvp : vpE.eval ρ = pbaVpEnc vp) (hσ : σE.eval ρ = σ) :
    (realPartyE (O' := OO) vpE (vpΓ vpE) σE (vpVS vpE) (vpVR vpE)).eval ρ =
      ckaPsEnc (realParty vp vp.γ σ vp.vS vp.vR) := by
  have hRP := realPartyE_eval (O' := OO) vpE (vpΓ vpE) σE (vpVS vpE) (vpVR vpE) ρ vp hvp
  have hΓ : (vpΓ vpE).eval ρ = vp.γ := by simp [vpΓ, hvp, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval]
  have hVS : (vpVS vpE).eval ρ = vp.vS := by simp [vpVS, hvp, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval]
  have hVR : (vpVR vpE).eval ρ = vp.vR := by simp [vpVR, hvp, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval]
  rwa [hΓ, hVS, hVR, hσ] at hRP

private theorem lookupPRNGBucketAuthF_fTable_le (t0 : ℕ) (ik : I) (h : pbaHs) :
    ∀ res ∈ support ((lookupPRNGBucketAuthF (T := T) (Sig := RSt) t0 ik).run h),
      ∀ t', (res.2.fTable t').length ≤ (h.fTable t').length + 1 := by
  intro res hmem t'; unfold lookupPRNGBucketAuthF at hmem
  rcases hlk : (h.fTable t0).lookup ik with _ | k
  · supp_simp [hlk, StateT.run_lift] at hmem
    obtain ⟨k', _, rfl⟩ := hmem; by_cases ht' : t' = t0 <;> simp [ht']
  · supp_simp [hlk] at hmem
    subst hmem; exact Nat.le_add_right _ _

private theorem lookupPRNGBucketAuthFC_eval (L : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i))
    (ρ : Env Γ') (h : pbaHs)
    (hh : hE.eval ρ = prngBucketAuthHsEnc h) (hL : (h.fTable (tE.eval ρ)).length ≤ L) :
    (lookupPRNGBucketAuthFC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) L hE tE ikE).eval ρ =
      Prod.map id prngBucketAuthHsEnc <$>
        (lookupPRNGBucketAuthF (T := T) (Sig := RSt) (tE.eval ρ) (ikE.eval ρ)).run h := by
  unfold lookupPRNGBucketAuthFC lookupPRNGBucketAuthF; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set ik0 := ikE.eval ρ
  have h0 : (Expr.pair hE (.pair tE ikE)).eval ρ = (prngBucketAuthHsEnc h, t0, ik0) := by
    simp [Expr.eval, hh, t0, ik0]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod .nat (.base CKASort.i)))
    (prngBucketAuthHsEnc h, t0, ik0) ρ
  have hTbl : (pbaTableLookupE L
      (.tget (pbaHsFTbl (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0))) (.snd (.snd .v0))).eval ρ₁ =
      (h.fTable t0).lookup ik0 := by
    rw [pbaTableLookupE_eval cka prng fs prngInit lam L _ _ ρ₁
      (by simpa [ρ₁, pbaHsFTbl, prngBucketAuthHsEnc, Expr.eval, Expr.v0] using hL)]
    rfl
  rw [eval_caseOpt, hTbl]
  rcases hlk : (h.fTable t0).lookup ik0 with _ | k
  · run_simp [hlk, eval_bind, StateT.run_lift, map_bind]
    rw [eval_sample_k cka prng fs prngInit lam sampKR ρ₁]
    refine bind_congr fun k' => ?_
    set ρ₂ := Env.cons (t := .base CKASort.k) k' ρ₁
    change (Comp.ret _).eval ρ₂ = _
    simp only [eval_ret, pbaHsSetFTblAt, pbaHsCache, pbaHsFTbl, pbaHsCorrRoot,
      prngBucketAuthHsEnc, Prod.map, map_pure, ρ₂, ρ₁, Expr.eval, Env.get, Expr.v0, Expr.v1]
    have hUpd : (fun j => if j = t0 then (ik0, k') :: h.fTable t0 else h.fTable j) =
        Function.update h.fTable t0 ((ik0, k') :: h.fTable t0) := by
      ext j; by_cases hj : j = t0 <;> simp [hj, Function.update]
    rw [hUpd]; rfl
  · simp [ρ₁, hlk, Comp.eval, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, Prod.map, Expr.eval, Expr.v0, Expr.v1]

private theorem rootPRNGBucketAuthHybrid_fTable_le (tL : Option ℕ) (t t0 : ℕ) (pl : Bool)
    (ik0 : I) (σv0 : Option RSt) (h : pbaHs) :
    ∀ res ∈ support ((rootPRNGBucketAuthHybrid (T := T) prng tL t t0 pl ik0 σv0).run h),
      ∀ t', (res.2.fTable t').length ≤ (h.fTable t').length + 1 := by
  intro res hmem t'; unfold rootPRNGBucketAuthHybrid liftPBucketAuth at hmem
  run_simp at hmem
  split_ifs at hmem
  · cases hres : resolveCorrRoot h (t0 - 1) σv0 <;>
      (supp_simp [hres] at hmem;
       subst hmem; exact Nat.le_add_right _ _)
  · cases hres : resolveCorrRoot h (t0 - 1) σv0
    · supp_simp [hres, StateT.run_lift] at hmem
      obtain ⟨_ | _, _, hmem⟩ := hmem <;>
        (supp_simp at hmem; subst hmem; exact Nat.le_add_right _ _)
    · supp_simp [hres] at hmem
      subst hmem; exact Nat.le_add_right _ _
  · supp_simp [StateT.run_lift] at hmem
    obtain ⟨_ | _, _, hmem⟩ := hmem
    · supp_simp at hmem
      subst hmem; exact Nat.le_add_right _ _
    · supp_simp [StateT.run_lift] at hmem
      obtain ⟨_ | _, _, hmem⟩ := hmem <;>
        (supp_simp at hmem;
         subst hmem; exact Nat.le_add_right _ _)
  · supp_simp [StateT.run_lift] at hmem
    obtain ⟨_ | ⟨_, _⟩, _, hmem⟩ := hmem <;>
      (supp_simp at hmem;
       subst hmem; exact Nat.le_add_right _ _)
  · supp_simp [StateT.run_lift] at hmem
    obtain ⟨_ | _, _, hmem⟩ := hmem
    · supp_simp at hmem
      subst hmem; exact Nat.le_add_right _ _
    · supp_simp [StateT.run_lift] at hmem
      obtain ⟨_, _, rfl⟩ := hmem; exact Nat.le_add_right _ _
  · supp_simp [StateT.run_lift] at hmem
    obtain ⟨_ | _, _, hmem⟩ := hmem
    · supp_simp at hmem
      subst hmem; exact Nat.le_add_right _ _
    · supp_simp at hmem
      obtain ⟨⟨kRand, h1⟩, hh1, hmem⟩ := hmem
      supp_simp at hmem
      subst hmem; exact lookupPRNGBucketAuthF_fTable_le t0 ik0 h (kRand, h1) hh1 t'
  · supp_simp [StateT.run_lift] at hmem
    obtain ⟨_ | _, _, hmem⟩ := hmem
    · supp_simp at hmem
      subst hmem; exact Nat.le_add_right _ _
    · supp_simp [StateT.run_lift] at hmem
      obtain ⟨_ | _, _, hmem⟩ := hmem <;>
        (supp_simp at hmem;
         subst hmem; exact Nat.le_add_right _ _)

private theorem rootPRNGBucketAuthHybridC_eval (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (tE : Expr OO Γ' .nat) (plE : Expr OO Γ' .bool)
    (ikE : Expr OO Γ' (.base .i)) (σvE : Expr OO Γ' (.opt (.base .sig)))
    (ρ : Env Γ') (h : pbaHs)
    (hh : hE.eval ρ = prngBucketAuthHsEnc h) (hL : (h.fTable (tE.eval ρ)).length ≤ L) :
    (rootPRNGBucketAuthHybridC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) L tL t hE tE plE ikE σvE).eval ρ =
      Prod.map id prngBucketAuthHsEnc <$>
        (rootPRNGBucketAuthHybrid (T := T) prng tL t
          (tE.eval ρ) (plE.eval ρ) (ikE.eval ρ) (σvE.eval ρ)).run h := by
  unfold rootPRNGBucketAuthHybridC rootPRNGBucketAuthHybrid liftPBucketAuth; dsimp only
  rw [eval_bind_ret]
  set t0 := tE.eval ρ; set pl0 := plE.eval ρ; set ik0 := ikE.eval ρ; set σv0 := σvE.eval ρ
  have h0 : (Expr.pair hE (.pair tE (.pair plE (.pair ikE σvE)))).eval ρ =
      (prngBucketAuthHsEnc h, t0, pl0, ik0, σv0) := by simp [Expr.eval, hh, t0, pl0, ik0, σv0]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod .nat (.prod .bool
      (.prod (.base CKASort.i) (.opt (.base CKASort.sig))))))
    (prngBucketAuthHsEnc h, t0, pl0, ik0, σv0) ρ
  run_simp
  have hRes := resolveCorrRootE_eval (O := OO) (.fst .v0) (.sub (.fst (.snd .v0)) (.nat 1))
    (.snd (.snd (.snd (.snd .v0)))) ρ₁ h rfl
  change (resolveCorrRootE _ _ _).eval ρ₁ = resolveCorrRoot h (t0 - 1) σv0 at hRes
  rw [eval_ite]; change (if decide (t < t0) then _ else _) = _
  by_cases hc0 : t < t0
  · simp only [hc0, decide_true, ↓reduceIte, eval_caseOpt, hRes]
    rcases resolveCorrRoot h (t0 - 1) σv0 with _ | σ <;>
      simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
  · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
    have hC1 : (orE (.fst (.snd (.snd (Expr.v0 (O := OO)))))
        (isSomeE (pbaHsCorrRoot (.fst .v0)))).eval ρ₁ = (pl0 || h.corrRoot.isSome) := by
      simp [ρ₁, orE_eval, isSomeE_eval, pbaHsCorrRoot, prngBucketAuthHsEnc, Expr.eval, Expr.v0]
    rw [hC1]
    by_cases hc1 : (pl0 || h.corrRoot.isSome) = true
    · simp only [hc1, ↓reduceIte, eval_caseOpt, hRes]
      rcases resolveCorrRoot h (t0 - 1) σv0 with _ | σ
      · run_simp [eval_bind, query_prngCorr_eval, StateT.run_lift, map_bind]
        refine bind_congr fun σOpt => ?_; rw [eval_caseOpt]
        rcases σOpt with _ | σOut
        · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
        · simp [ρ₁, Comp.eval, StateT.run_modify, pbaHsSetCorrRoot, pbaHsCache, pbaHsFTbl,
            prngBucketAuthHsEnc, prngOps, ckaOps, Prod.map, Expr.eval, Expr.v0, Expr.v2]
      · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
      change (if decide (t0 = t) then _ else _) = _
      by_cases hc2 : t0 = t
      · simp only [hc2, decide_true, ↓reduceIte]; rw [eval_ite]
        have hC2a : (Expr.and (.bool tL.isSome) (.eqN (.fst (.snd (Expr.v0 (O := OO)))) (.nat (healEpoch tL)))).eval ρ₁ =
            (tL.isSome && decide (t = healEpoch tL)) := by simp [ρ₁, hc2, Expr.eval, Expr.v0]
        rw [hC2a]
        by_cases hc2a : (tL.isSome && decide (t = healEpoch tL)) = true
        · run_simp [hc2a, eval_bind, query_challPrng_eval, StateT.run_lift, map_bind]
          change _ >>= _ = _; refine bind_congr fun kOpt => ?_; rw [eval_caseOpt]
          rcases kOpt with _ | kOut
          · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
          · run_simp [Expr.eval, Expr.v0, eval_bind, query_prngCorr_eval, StateT.run_lift, map_bind]
            refine bind_congr fun σOpt => ?_; rw [eval_caseOpt]
            rcases σOpt with _ | σOut <;>
              simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v2, Expr.v3, Expr.v4]
        · run_simp [hc2a, eval_bind, query_challPrf_eval, StateT.run_lift, map_bind]
          change _ >>= _ = _; refine bind_congr fun skOpt => ?_; rw [eval_caseOpt]
          rcases skOpt with _ | ⟨σOut, kOut⟩ <;>
            simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
        change (if !decide (t0 < healEpoch tL) then _ else _) = _
        by_cases hc3 : (!decide (t0 < healEpoch tL)) = true
        · simp only [hc3, ↓reduceIte]; rw [eval_ite]
          change (if (tL.isSome && decide (t0 = healEpoch tL)) then _ else _) = _
          by_cases hc3a : (tL.isSome && decide (t0 = healEpoch tL)) = true
          · run_simp [hc3a, eval_bind, query_process_eval, StateT.run_lift, map_bind]
            change _ >>= _ = _; refine bind_congr fun pOpt => ?_; rw [eval_caseOpt]
            rcases pOpt with _ | u
            · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
            · run_simp [Expr.eval, Env.get, Expr.v0, eval_bind, StateT.run_lift, map_bind]
              set ρ₂ := Env.cons (t := .base CKASort.k) u
                (Env.cons (t := .opt (.base CKASort.k)) (some u) ρ₁)
              rw [eval_sample_k cka prng fs prngInit lam sampKR ρ₂]; refine bind_congr fun kRand => ?_
              simp [ρ₂, ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v3]
          · run_simp [hc3a, eval_bind, query_process_eval, StateT.run_lift, map_bind]
            change _ >>= _ = _; refine bind_congr fun pOpt => ?_; rw [eval_caseOpt]
            rcases pOpt with _ | u
            · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
            · simp only [Expr.eval, Env.get, Expr.v0, eval_bind, StateT.run_bind, map_bind]
              set ρ₂ := Env.cons (t := .base CKASort.k) u
                (Env.cons (t := .opt (.base CKASort.k)) (some u) ρ₁)
              have hLk := lookupPRNGBucketAuthFC_eval cka prng fs prngInit lam sampKR
                L (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2)))) ρ₂ h rfl hL
              change (lookupPRNGBucketAuthFC _ _ _ _).eval ρ₂ =
                Prod.map id prngBucketAuthHsEnc <$>
                  (lookupPRNGBucketAuthF (T := T) (Sig := RSt) t0 ik0).run h at hLk
              rw [hLk, bind_map_left]; refine bind_congr fun ⟨kRand, h1⟩ => ?_
              simp [ρ₂, Comp.eval, StateT.run_pure, Prod.map, Expr.eval]
        · run_simp [hc3, eval_bind, query_process_eval, StateT.run_lift, map_bind]
          change _ >>= _ = _; refine bind_congr fun pOpt => ?_; rw [eval_caseOpt]
          rcases pOpt with _ | kOut
          · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
          · run_simp [Expr.eval, Expr.v0, eval_bind, query_prngCorr_eval, StateT.run_lift, map_bind]
            refine bind_congr fun σOpt => ?_; rw [eval_caseOpt]
            rcases σOpt with _ | σOut <;>
              simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v2, Expr.v3, Expr.v4]

/-! #### Hook evaluation & boundedness lemmas -/

private theorem prngBucketAuthStartSendC_eval (L k Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (ctxE : Expr OO Γ' (cGsTy pbaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (rE : Expr OO Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (h : pbaHs) (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (hInv : PBAInv L (k + 1) h) (hh : hE.eval ρ = prngBucketAuthHsEnc h)
    (hctx : ctxE.eval ρ = cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx) :
    (prngBucketAuthStartSendC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) L tL t hE ctxE pE tE γE σvE rE).eval ρ =
      Prod.map id prngBucketAuthHsEnc <$>
        ((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startSend
          ctx P (tE.eval ρ) (γE.eval ρ) (σvE.eval ρ) (rE.eval ρ)).run h := by
  unfold prngBucketAuthStartSendC hooksPRNGBucketAuthHybrid; dsimp only; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set γ0 := γE.eval ρ; set σv0 := σvE.eval ρ; set r0 := rE.eval ρ
  have h0 : (Expr.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σvE rE))))).eval ρ =
      (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, t0, γ0, σv0, r0) := by
    simp [Expr.eval, hh, hctx, t0, γ0, σv0, r0]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod (cGsTy pbaVpTy)
      (.prod .nat (.prod (.base CKASort.γ) (.prod (.opt (.base CKASort.sig))
        (.opt (.base CKASort.ccoins)))))))
    (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, t0, γ0, σv0, r0) ρ
  let coinsM : PRFPRNG.AdversaryComp RSt I K CCoins := Option.elim r0 (sampleT CCoins) pure
  have hCoins :
      (Comp.caseOpt (.snd (.snd (.snd (.snd (.snd (Expr.v0 (O := OO)))))))
        (@Comp.sample _ _ _ OO II _ CKASamp.ccoins .unit) (Comp.ret .v0)).eval ρ₁ = coinsM := by
    rw [eval_caseOpt]; simp only [ρ₁, Expr.eval, Expr.v0, coinsM]
    rcases r0 with _ | c
    · exact eval_sample_ccoins cka prng fs prngInit lam sampKR ρ₁
    · simp [Comp.eval, Expr.eval]
  rw [eval_bind, hCoins]
  trans (Prod.map id prngBucketAuthHsEnc <$>
    (coinsM >>=
      fun coins =>
        (do let c := cka.send γ0 coins
            match ← rootPRNGBucketAuthHybrid prng tL t t0 (postLeak tL ctx) c.2.2 σv0 with
            | none => pure none
            | some (σ', kVal) => do
              modify fun (s : pbaHs) =>
                { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
              pure (some (c.1, c.2.1, σ', fs.initSender kVal))).run h))
  swap
  · congr 1; dsimp only [coinsM]; clear_value r0
    rcases r0 with _ | c
    · run_simp [Option.elim_none, StateT.run_lift]
      exact bind_congr fun _ => bind_congr fun ⟨s?, _⟩ => by rcases s? with _ | ⟨_, _⟩ <;> rfl
    · run_simp [Option.elim_some]
      exact bind_congr fun ⟨s?, _⟩ => by rcases s? with _ | ⟨_, _⟩ <;> rfl
  rw [map_bind]; refine bind_congr (m := PRFPRNG.AdversaryComp RSt I K) fun coins => ?_
  set ρ₂ := Env.cons (t := .base CKASort.ccoins) coins ρ₁; rw [eval_bind]
  have hPl := postLeakBucketE_eval (O := OO) pbaVpEnc tL (.fst (.snd .v1)) ρ₂ ctx rfl
  have hIk : (Expr.snd (.snd (.op (O := OO) CKAOp.ckaSend
      (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))).eval ρ₂ = (cka.send γ0 coins).2.2 := by
    simp [ρ₂, ρ₁, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1]
  have hRoot := rootPRNGBucketAuthHybridC_eval cka prng fs prngInit lam sampKR L tL t
    (.fst .v1) (.fst (.snd (.snd .v1))) (postLeakBucketE tL (.fst (.snd .v1)))
    (.snd (.snd (.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
    (.fst (.snd (.snd (.snd (.snd .v1))))) ρ₂ h rfl
    (by simpa [ρ₂, ρ₁, Expr.eval, Expr.v1] using hInv.len_le t0)
  rw [hPl, hIk] at hRoot
  change (rootPRNGBucketAuthHybridC _ _ _ _ _ _ _ _).eval ρ₂ =
    Prod.map id prngBucketAuthHsEnc <$>
      (rootPRNGBucketAuthHybrid (T := T) prng tL t t0 (postLeak tL ctx)
        (cka.send γ0 coins).2.2 σv0).run h at hRoot
  rw [hRoot, bind_map_left, StateT.run_bind, map_bind]
  refine bind_congr fun ⟨stepOpt, h1⟩ => ?_
  set ρ₃ := Env.cons
    (t := (.prod (.opt (.prod (.opt (.base CKASort.sig)) (.base CKASort.k))) pbaHsTy : Ty S))
    (stepOpt, prngBucketAuthHsEnc h1) ρ₂
  change (Comp.caseOpt _ _ _).eval ρ₃ = _; rw [eval_caseOpt]
  rcases stepOpt with _ | ⟨σ', kVal⟩
  · simp [ρ₃, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [Expr.eval, Expr.v0]
    set ρ₄ := Env.cons (t := .prod (.opt (.base CKASort.sig)) (.base CKASort.k)) (σ', kVal) ρ₃
    change (Comp.ret _).eval ρ₄ = _
    run_simp [eval_ret, pbaHsSetCache, pbaHsCache, prngBucketAuthHsEnc, prngOps, ckaOps, Prod.map, map_pure, ρ₄, ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v1, Expr.v2, Expr.v3]
    congr 2; congr 1; ext j; by_cases hj : j = t0 <;> simp [hj, Function.update]

private theorem prngBucketAuthStartSend_bounded (L k Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ)
    (σv0 : Option RSt) (r0 : Option CCoins) (h : pbaHs) (hInv : PBAInv L (k + 1) h) :
    ∀ res ∈ support (((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startSend
        ctx P t0 γ0 σv0 r0).run h), PBAInv L k res.2 := by
  intro res hmem; unfold hooksPRNGBucketAuthHybrid at hmem; dsimp only at hmem
  have hStep : ∀ (coins : CCoins) (stepOpt : Option (Option RSt × K)) (h1 : pbaHs),
      (stepOpt, h1) ∈ support ((rootPRNGBucketAuthHybrid (T := T) prng tL t t0 (postLeak tL ctx)
        (cka.send γ0 coins).2.2 σv0).run h) →
      res ∈ support (StateT.run (match stepOpt with
        | none => pure none
        | some (σ', kVal) => do
          modify fun s : pbaHs => { s with cache := Function.update s.cache t0 (some ((cka.send γ0 coins).2.1, σ', kVal)) }
          pure (some ((cka.send γ0 coins).1, (cka.send γ0 coins).2.1, σ', fs.initSender kVal)) :
        HM (PRFPRNG.spec RSt I K) pbaHs (Option (Γ × T × Option RSt × SS))) h1) →
      PBAInv L k res.2 := fun coins stepOpt h1 hh1 hm => by
    rcases stepOpt with _ | ⟨_, _⟩ <;>
      (supp_simp at hm; subst hm;
       exact hInv.step (rootPRNGBucketAuthHybrid_fTable_le prng tL t t0 (postLeak tL ctx)
         (cka.send γ0 coins).2.2 σv0 h _ hh1))
  rcases r0 with _ | c
  · supp_simp [StateT.run_lift] at hmem
    obtain ⟨coins, _, ⟨stepOpt, h1⟩, hh1, hm⟩ := hmem; exact hStep coins stepOpt h1 hh1 hm
  · supp_simp at hmem
    obtain ⟨⟨stepOpt, h1⟩, hh1, hm⟩ := hmem; exact hStep c stepOpt h1 hh1 hm

private theorem hooksPRNGBucketAuthHybrid_startRecv_run_eq (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ)
    (σv0 : Option RSt) (tn0 : T) (h : pbaHs) :
    (((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startRecv
        ctx P t0 γ0 σv0 tn0).run h) =
      (StateT.run
        (match cacheMatch h t0 tn0 with
        | some (σc, kVal) =>
          pure (some (some ((cka.receive γ0 tn0).1, resolveCorrRoot h t0 σc, fs.initReceiver kVal)))
        | none =>
          if (!(decide (qep + 1 < t0)) && lastLeakGuessAdmissible (2 + Δcka) tL t0) = true then
            if (tL.isSome && decide (t0 = healEpoch tL)) = true then pure none
            else if (postLeak tL ctx || h.corrRoot.isSome || decide (t < t0)) = true then
              match resolveCorrRoot h (t0 - 1) σv0 with
              | none => pure none
              | some σ =>
                pure (some (some ((cka.receive γ0 tn0).1,
                  some (prng.up σ (cka.receive γ0 tn0).2).1,
                  fs.initReceiver (prng.up σ (cka.receive γ0 tn0).2).2)))
            else if t0 = t then do
              let skOpt ← StateT.lift (PRFPRNG.challPrfQuery (State := RSt) (Input := I)
                (Output := K) (cka.receive γ0 tn0).2)
              match skOpt with
              | none => pure none
              | some (σOut, kOut) =>
                pure (some (some ((cka.receive γ0 tn0).1, some σOut, fs.initReceiver kOut)))
            else if (!decide (t0 < healEpoch tL)) = true then do
              let kOut ← lookupPRNGBucketAuthF t0 (cka.receive γ0 tn0).2
              pure (some (some ((cka.receive γ0 tn0).1, none, fs.initReceiver kOut)))
            else pure (some none)
          else pure (some none)) h) := by
  unfold hooksPRNGBucketAuthHybrid liftPBucketAuth cacheMatch; dsimp only
  run_simp
  rcases h.cache t0 with _ | ⟨_, _, _⟩ <;> rfl

private theorem hooksPRNGBucketAuthMain_startRecv_run_eq (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ)
    (σv0 : Option RSt) (tn0 : T) (h : pbaHs) :
    (((hooksPRNGBucketAuthMain cka prng fs Δcka qep tL t).startRecv
        ctx P t0 γ0 σv0 tn0).run h) =
      (StateT.run
        (match cacheMatch h t0 tn0 with
        | some (σc, kVal) =>
          pure (some (some ((cka.receive γ0 tn0).1, resolveCorrRoot h t0 σc, fs.initReceiver kVal)))
        | none =>
          if (!decide (qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0 &&
              (tL.isSome && decide (t0 = healEpoch tL))) = true then pure none
          else pure (some none)) h) := by
  unfold hooksPRNGBucketAuthMain cacheMatch; dsimp only
  run_simp
  rcases h.cache t0 with _ | ⟨_, _, _⟩ <;> rfl

private theorem prngBucketAuthStartRecv_bounded (L k Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ)
    (σv0 : Option RSt) (tn0 : T) (h : pbaHs) (hInv : PBAInv L (k + 1) h) :
    ∀ res ∈ support (((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startRecv
        ctx P t0 γ0 σv0 tn0).run h), PBAInv L k res.2 := by
  intro res hmem; rw [hooksPRNGBucketAuthHybrid_startRecv_run_eq] at hmem
  rcases hhon : cacheMatch h t0 tn0 with _ | ⟨σc, kVal⟩ <;> simp only [hhon] at hmem
  · split_ifs at hmem
    · supp_simp at hmem
      subst hmem; exact hInv.mono (Nat.le_succ k)
    · cases hres : resolveCorrRoot h (t0 - 1) σv0 <;>
        (supp_simp [hres] at hmem;
         subst hmem; exact hInv.mono (Nat.le_succ k))
    · supp_simp [StateT.run_lift] at hmem
      obtain ⟨_ | ⟨_, _⟩, _, hm⟩ := hmem <;>
        (supp_simp at hm;
         subst hm; exact hInv.mono (Nat.le_succ k))
    · supp_simp at hmem
      obtain ⟨⟨kOut, h1⟩, hh1, hm⟩ := hmem
      supp_simp at hm; subst hm
      exact hInv.step (lookupPRNGBucketAuthF_fTable_le t0 (cka.receive γ0 tn0).2 h (kOut, h1) hh1)
    all_goals
      supp_simp at hmem
      subst hmem; exact hInv.mono (Nat.le_succ k)
  · supp_simp at hmem
    subst hmem; exact hInv.mono (Nat.le_succ k)

private theorem prngBucketAuthStartRecvC_eval (L k Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (ctxE : Expr OO Γ' (cGsTy pbaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (tnE : Expr OO Γ' (.base .t))
    (ρ : Env Γ') (h : pbaHs) (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (hInv : PBAInv L (k + 1) h) (hh : hE.eval ρ = prngBucketAuthHsEnc h)
    (hctx : ctxE.eval ρ = cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx) :
    (prngBucketAuthStartRecvC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) L Δcka qep tL t hE ctxE pE tE γE σvE tnE).eval ρ =
      Prod.map id prngBucketAuthHsEnc <$>
        ((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startRecv
          ctx P (tE.eval ρ) (γE.eval ρ) (σvE.eval ρ) (tnE.eval ρ)).run h := by
  rw [hooksPRNGBucketAuthHybrid_startRecv_run_eq]
  unfold prngBucketAuthStartRecvC; dsimp only; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set γ0 := γE.eval ρ; set σv0 := σvE.eval ρ; set tn0 := tnE.eval ρ
  have h0 : (Expr.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σvE tnE))))).eval ρ =
      (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, t0, γ0, σv0, tn0) := by
    simp [Expr.eval, hh, hctx, t0, γ0, σv0, tn0]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod (cGsTy pbaVpTy)
      (.prod .nat (.prod (.base CKASort.γ) (.prod (.opt (.base CKASort.sig)) (.base CKASort.t))))))
    (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, t0, γ0, σv0, tn0) ρ
  rw [eval_caseOpt, pbaCacheMatch_eval cka prng fs prngInit lam
    (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd (.snd .v1)))))
    ρ₁ h t0 tn0 rfl rfl (fun _ => rfl)]
  rcases cacheMatch h t0 tn0 with _ | ⟨σc, kVal⟩ <;> dsimp only
  · rw [eval_ite]
    have hC0 : (Expr.and (.not (.lt (.nat (qep + 1)) (.fst (.snd (.snd (Expr.v0 (O := OO)))))))
        (validGuessE (2 + Δcka) (optNatLit tL) (.fst (.snd (.snd .v0))))).eval ρ₁ =
        (!decide (qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0) := by
      simp [ρ₁, validGuessE_eval, optNatLit_eval, Expr.eval, Expr.v0]
    rw [hC0]
    by_cases hc0 : (!decide (qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0) = true
    · simp only [hc0, ↓reduceIte]; rw [eval_ite]
      change (if (tL.isSome && decide (t0 = healEpoch tL)) then _ else _) = _
      by_cases hc1 : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · simp [ρ₁, hc1, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
        have hPl := postLeakBucketE_eval (O := OO) pbaVpEnc tL (.fst (.snd .v0)) ρ₁ ctx rfl
        have hC2 : (orE (postLeakBucketE tL (.fst (.snd (Expr.v0 (O := OO)))))
            (orE (isSomeE (pbaHsCorrRoot (.fst .v0))) (.lt (.nat t) (.fst (.snd (.snd .v0)))))).eval ρ₁ =
            (postLeak tL ctx || h.corrRoot.isSome || decide (t < t0)) := by
          simp only [orE_eval, isSomeE_eval, hPl, Bool.or_assoc]
          simp [ρ₁, pbaHsCorrRoot, prngBucketAuthHsEnc, Expr.eval, Expr.v0]
        rw [hC2]
        by_cases hc2 : (postLeak tL ctx || h.corrRoot.isSome || decide (t < t0)) = true
        · simp only [hc2, ↓reduceIte, eval_caseOpt]
          have hRes := resolveCorrRootE_eval (O := OO) (.fst .v0)
            (.sub (.fst (.snd (.snd .v0))) (.nat 1)) (.fst (.snd (.snd (.snd (.snd .v0))))) ρ₁ h rfl
          change (resolveCorrRootE _ _ _).eval ρ₁ = resolveCorrRoot h (t0 - 1) σv0 at hRes
          rw [hRes]; rcases resolveCorrRoot h (t0 - 1) σv0 with _ | σ <;>
            simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1]
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
          change (if decide (t0 = t) then _ else _) = _
          have hIk : (Expr.snd (.op (O := OO) CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0)))))))).eval ρ₁ =
              (cka.receive γ0 tn0).2 := by simp [ρ₁, prngOps, ckaOps, Expr.eval, Expr.v0]
          by_cases hc3 : t0 = t
          · run_simp [hc3, decide_true, eval_bind, query_challPrf_eval, StateT.run_lift, map_bind, hIk]
            refine bind_congr fun skOpt => ?_; rw [eval_caseOpt]
            rcases skOpt with _ | ⟨σOut, kOut⟩ <;>
              simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, prngOps, ckaOps,
                Expr.eval, Expr.v0, Expr.v1, Expr.v2]
          · simp only [hc3, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [eval_ite]
            change (if !decide (t0 < healEpoch tL) then _ else _) = _
            by_cases hc4 : (!decide (t0 < healEpoch tL)) = true
            · run_simp [hc4, eval_bind, map_bind]
              have hLk := lookupPRNGBucketAuthFC_eval cka prng fs prngInit lam sampKR L
                (.fst .v0) (.fst (.snd (.snd .v0)))
                (.snd (.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v0))))
                  (.snd (.snd (.snd (.snd (.snd .v0)))))))) ρ₁ h rfl (hInv.len_le t0)
              rw [hIk] at hLk
              change (lookupPRNGBucketAuthFC _ _ _ _).eval ρ₁ =
                Prod.map id prngBucketAuthHsEnc <$>
                  (lookupPRNGBucketAuthF (T := T) (Sig := RSt) t0 (cka.receive γ0 tn0).2).run h at hLk
              rw [hLk, bind_map_left]; refine bind_congr fun ⟨kOut, h1⟩ => ?_
              simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, prngOps, ckaOps, Expr.eval, Expr.v0, Expr.v1]
            · simp [ρ₁, hc4, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · simp [ρ₁, hc0, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · set ρ₂ := Env.cons (t := .prod (.opt (.base CKASort.sig)) (.base CKASort.k)) (σc, kVal) ρ₁
    change (Comp.ret _).eval ρ₂ = _
    have hRes := resolveCorrRootE_eval (O := OO) (.fst .v1) (.fst (.snd (.snd .v1))) (.fst .v0) ρ₂ h rfl
    change (resolveCorrRootE _ _ _).eval ρ₂ = resolveCorrRoot h t0 σc at hRes
    simp only [eval_ret, Expr.eval, hRes]
    simp [ρ₂, ρ₁, prngOps, ckaOps, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]

private theorem prngBucketAuthMainStartRecvC_eval (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (ctxE : Expr OO Γ' (cGsTy pbaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (tnE : Expr OO Γ' (.base .t))
    (ρ : Env Γ') (h : pbaHs) (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (hh : hE.eval ρ = prngBucketAuthHsEnc h) :
    (prngBucketAuthMainStartRecvC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) Δcka qep tL hE ctxE pE tE γE σvE tnE).eval ρ =
      Prod.map id prngBucketAuthHsEnc <$>
        ((hooksPRNGBucketAuthMain cka prng fs Δcka qep tL t).startRecv
          ctx P (tE.eval ρ) (γE.eval ρ) (σvE.eval ρ) (tnE.eval ρ)).run h := by
  rw [hooksPRNGBucketAuthMain_startRecv_run_eq]
  unfold prngBucketAuthMainStartRecvC; dsimp only; rw [eval_bind_ret]
  set t0 := tE.eval ρ; set γ0 := γE.eval ρ; set tn0 := tnE.eval ρ
  have h0 : (Expr.pair hE (.pair tE (.pair γE tnE))).eval ρ =
      (prngBucketAuthHsEnc h, t0, γ0, tn0) := by simp [Expr.eval, hh, t0, γ0, tn0]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod .nat (.prod (.base CKASort.γ) (.base CKASort.t))))
    (prngBucketAuthHsEnc h, t0, γ0, tn0) ρ
  rw [eval_caseOpt, pbaCacheMatch_eval cka prng fs prngInit lam
    (.fst .v0) (.fst (.snd .v0)) (.snd (.snd (.snd .v1))) ρ₁ h t0 tn0 rfl rfl (fun _ => rfl)]
  rcases cacheMatch h t0 tn0 with _ | ⟨σc, kVal⟩ <;> dsimp only
  · rw [eval_ite]
    have hCond : (Expr.and (.and (.not (.lt (.nat (qep + 1)) (.fst (.snd (Expr.v0 (O := OO))))))
            (validGuessE (2 + Δcka) (optNatLit tL) (.fst (.snd .v0))))
          (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL))))).eval ρ₁ =
        (!decide (qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0 &&
          (tL.isSome && decide (t0 = healEpoch tL))) := by
      simp [ρ₁, validGuessE_eval, optNatLit_eval, Expr.eval, Expr.v0]
    rw [hCond]
    by_cases hc : (!decide (qep + 1 < t0) && lastLeakGuessAdmissible (2 + Δcka) tL t0 &&
        (tL.isSome && decide (t0 = healEpoch tL))) = true <;>
      simp [ρ₁, hc, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · set ρ₂ := Env.cons (t := .prod (.opt (.base CKASort.sig)) (.base CKASort.k)) (σc, kVal) ρ₁
    change (Comp.ret _).eval ρ₂ = _
    have hRes := resolveCorrRootE_eval (O := OO) (.fst .v1) (.fst (.snd .v1)) (.fst .v0) ρ₂ h rfl
    change (resolveCorrRootE _ _ _).eval ρ₂ = resolveCorrRoot h t0 σc at hRes
    simp only [eval_ret, Expr.eval, hRes]
    simp [ρ₂, ρ₁, prngOps, ckaOps, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]

private theorem prngBucketAuthRevealC_eval (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (ctxE : Expr OO Γ' (cGsTy pbaVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' pbaVpTy)
    (ρ : Env Γ') (h : pbaHs) (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (vp : VP Γ T (Option RSt) SS RS) (hh : hE.eval ρ = prngBucketAuthHsEnc h)
    (hctx : ctxE.eval ρ = cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx) (hvp : vpE.eval ρ = pbaVpEnc vp) :
    (prngBucketAuthRevealC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) tL hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) prngBucketAuthHsEnc <$>
        ((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).reveal ctx P vp).run h := by
  unfold prngBucketAuthRevealC hooksPRNGBucketAuthHybrid liftPBucketAuth; dsimp only; rw [eval_bind_ret]
  have h0 : (Expr.pair hE (.pair ctxE vpE)).eval ρ =
      (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, pbaVpEnc vp) := by
    simp [Expr.eval, hh, hctx, hvp]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod (cGsTy pbaVpTy) pbaVpTy))
    (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, pbaVpEnc vp) ρ
  run_simp; rw [eval_caseOpt]
  have hRes := resolveCorrRootE_eval (O := OO) (.fst .v0) (vpTcurNat (.snd (.snd .v0)))
    (vpRoot (.snd (.snd .v0))) ρ₁ h rfl
  have hTcur : (vpTcurNat (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.tcur := by
    simp [ρ₁, vpTcurNat, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]
  have hRoot : (vpRoot (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.root := by
    simp [ρ₁, vpRoot, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]
  rw [hTcur, hRoot] at hRes; rw [hRes]
  have hNotIsSome : (!h.corrRoot.isSome) = h.corrRoot.isNone := by cases h.corrRoot <;> rfl
  rcases resolveCorrRoot h vp.tcur vp.root with _ | σ
  · rw [eval_ite]
    have hPl := postLeakBucketE_eval (O := OO) pbaVpEnc tL (.fst (.snd .v0)) ρ₁ ctx rfl
    have hMax : (maxN (.fst (cGsEpoch (.fst (.snd (Expr.v0 (O := OO))))))
        (.snd (cGsEpoch (.fst (.snd .v0))))).eval ρ₁ = max (ctx.epoch .A) (ctx.epoch .B) := by
      simp [ρ₁, maxN_eval, cGsEpoch, cGsEnc, Expr.eval, Expr.v0]
    have hCond :
        (Expr.and (.and (.and (.not (postLeakBucketE tL (.fst (.snd (Expr.v0 (O := OO))))))
            (.not (isSomeE (pbaHsCorrRoot (.fst .v0)))))
            (.not (.lt (vpTcurNat (.snd (.snd .v0))) (.nat (healEpoch tL)))))
          (.eqN (vpTcurNat (.snd (.snd .v0)))
            (maxN (.fst (cGsEpoch (.fst (.snd .v0)))) (.snd (cGsEpoch (.fst (.snd .v0))))))).eval ρ₁ =
        (!postLeak tL ctx && h.corrRoot.isNone && !decide (vp.tcur < healEpoch tL) &&
          (vp.tcur == max (ctx.epoch .A) (ctx.epoch .B))) := by
      simp only [Expr.eval, hPl, hTcur, hMax, isSomeE_eval]
      simp [ρ₁, pbaHsCorrRoot, prngBucketAuthHsEnc, hNotIsSome, BEq.beq, Expr.eval, Expr.v0]
    rw [hCond]
    by_cases hc : (!postLeak tL ctx && h.corrRoot.isNone && !decide (vp.tcur < healEpoch tL) &&
        (vp.tcur == max (ctx.epoch .A) (ctx.epoch .B))) = true
    · run_simp [hc, eval_bind, query_prngCorr_eval, StateT.run_lift, map_bind]
      refine bind_congr fun σOpt => ?_; rw [eval_caseOpt]
      rcases σOpt with _ | σOut
      · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
      · simp only [Expr.eval, Expr.v0]
        set ρ₂ := Env.cons (t := .base CKASort.sig) σOut
          (Env.cons (t := .opt (.base CKASort.sig)) (some σOut) ρ₁)
        change (Comp.ret _).eval ρ₂ = _
        have hRP := pbaRealPartyE_eval cka prng fs prngInit lam (.snd (.snd .v2)) .v0 ρ₂ vp σOut rfl rfl
        have hTcur2 : (vpTcurNat (.snd (.snd (Expr.v2 (O := OO))))).eval ρ₂ = vp.tcur := by
          simp [ρ₂, ρ₁, vpTcurNat, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v2]
        rw [eval_ret]
        simp [ρ₂, ρ₁, pbaHsSetCorrRoot, pbaHsCache, pbaHsFTbl, prngBucketAuthHsEnc,
          StateT.run_modify, Prod.map, Expr.eval, Expr.v2]
        exact ⟨hRP, hTcur2⟩
    · simp [ρ₁, hc, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · set ρ₂ := Env.cons (t := .base CKASort.sig) σ ρ₁; change (Comp.ret _).eval ρ₂ = _
    have hRP := pbaRealPartyE_eval cka prng fs prngInit lam (.snd (.snd .v1)) .v0 ρ₂ vp σ rfl rfl
    have hTcur2 : (vpTcurNat (.snd (.snd (Expr.v1 (O := OO))))).eval ρ₂ = vp.tcur := by
      simp [ρ₂, ρ₁, vpTcurNat, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v1]
    dsimp only [Expr.v0, Expr.v1] at hRP hTcur2; rw [eval_ret]
    rcases hcr : h.corrRoot with _ | cr
    · simp only [ρ₂, ρ₁, prngBucketAuthHsEnc, hcr] at hRP hTcur2
      by_cases hlt : vp.tcur < healEpoch tL <;>
        (simp [ρ₂, ρ₁, isSomeE_eval, hcr, hlt, pbaHsSetCorrRoot, pbaHsCache, pbaHsFTbl,
           pbaHsCorrRoot, prngBucketAuthHsEnc, StateT.run_pure, StateT.run_modify,
           Prod.map, Expr.eval, Expr.v0, Expr.v1];
         rw [hTcur2]; exact ⟨hRP, by simp [hlt]⟩)
    · simp only [ρ₂, ρ₁, prngBucketAuthHsEnc, hcr] at hRP
      simp [ρ₂, ρ₁, isSomeE_eval, hcr, pbaHsCorrRoot, prngBucketAuthHsEnc, StateT.run_pure,
        Prod.map, Expr.eval, Expr.v0, Expr.v1]
      exact hRP

private theorem prngBucketAuthForgedHdrRevealC_eval (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (ctxE : Expr OO Γ' (cGsTy pbaVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' pbaVpTy)
    (ρ : Env Γ') (h : pbaHs) (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (vp : VP Γ T (Option RSt) SS RS) (hh : hE.eval ρ = prngBucketAuthHsEnc h)
    (hctx : ctxE.eval ρ = cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx) (hvp : vpE.eval ρ = pbaVpEnc vp) :
    (prngBucketAuthForgedHdrRevealC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) tL hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) prngBucketAuthHsEnc <$>
        ((hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL t).reveal ctx P vp).run h := by
  unfold prngBucketAuthForgedHdrRevealC hooksPRNGBucketAuthForgedHdr; dsimp only; rw [eval_bind_ret]
  have h0 : (Expr.pair hE (.pair ctxE vpE)).eval ρ =
      (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, pbaVpEnc vp) := by
    simp [Expr.eval, hh, hctx, hvp]
  rw [h0]
  set ρ₁ := Env.cons (t := .prod pbaHsTy (.prod (cGsTy pbaVpTy) pbaVpTy))
    (prngBucketAuthHsEnc h, cGsEnc (vpT := pbaVpTy) pbaVpEnc ctx, pbaVpEnc vp) ρ
  rw [eval_ite]
  have hTcur : (vpTcurNat (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.tcur := by
    simp [ρ₁, vpTcurNat, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]
  have hMax : (maxN (.fst (cGsEpoch (.fst (.snd (Expr.v0 (O := OO))))))
      (.snd (cGsEpoch (.fst (.snd .v0))))).eval ρ₁ = max (ctx.epoch .A) (ctx.epoch .B) := by
    simp [ρ₁, maxN_eval, cGsEpoch, cGsEnc, Expr.eval, Expr.v0]
  have hCond :
      (orE (.not (.lt (vpTcurNat (.snd (.snd (Expr.v0 (O := OO))))) (.nat (healEpoch tL))))
        (.not (.lt (maxN (.fst (cGsEpoch (.fst (.snd .v0))))
          (.snd (cGsEpoch (.fst (.snd .v0))))) (.nat (healEpoch tL))))).eval ρ₁ =
      (!decide (vp.tcur < healEpoch tL) || !decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) := by
    simp [orE_eval, hTcur, hMax, Expr.eval]
  rw [hCond]
  by_cases hc : (!decide (vp.tcur < healEpoch tL) || !decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) = true
  · simp only [hc, ↓reduceIte]; simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [eval_caseOpt]
    have hRoot : (vpRoot (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.root := by
      simp [ρ₁, vpRoot, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]
    rw [hRoot]
    rcases vp.root with _ | σ
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
    · set ρ₂ := Env.cons (t := .base CKASort.sig) σ ρ₁; change (Comp.ret _).eval ρ₂ = _
      have hRP := pbaRealPartyE_eval cka prng fs prngInit lam (.snd (.snd .v1)) .v0 ρ₂ vp σ rfl rfl
      rw [eval_ret]; simp [ρ₂, ρ₁, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]; exact hRP

private theorem isHonestHdrPRNGBucketE_eval {Γ'}
    (hE : Expr OO Γ' pbaHsTy) (hdrE : Expr OO Γ' hdrTy)
    (ρ : Env Γ') (h : pbaHs) (hdr : Header T)
    (hh : hE.eval ρ = prngBucketAuthHsEnc h) (hhdr : hdrE.eval ρ = hdr) :
    (isHonestHdrPRNGBucketE hE hdrE).eval ρ = isHonestHdrPRNGBucket h hdr := by
  unfold isHonestHdrPRNGBucketE isHonestHdrPRNGBucket; rw [letE_eval]
  rcases hdr with ⟨ep0, _ | tn0⟩ <;> rcases hcache : h.cache ep0 with _ | ⟨_, _, _⟩ <;>
    simp [prngBucketAuthHsEnc, pbaHsCache, prngOps, ckaOps, hh, hhdr, hcache,
      Expr.eval, Expr.v0, Expr.v1]

private theorem bucketAuthCfgEC_agrees (Δcka : ℕ) (tL : Option ℕ) :
    ConfigECAgrees (pbaCfgEC cka prng fs prngInit lam Δcka tL) (bucketAuthCfg (M := M) Δcka tL) where
  deliverWin_eq := rfl
  injectFull_eq {_} _ _ := by simp [pbaCfgEC, bucketAuthCfgEC, bucketAuthCfg, validGuessE_eval, optNatLit_eval]
  challOK_eq {_} _ _ := rfl
  challMsg_eq {_} _ _ _ _ _ := by simp only [pbaCfgEC, bucketAuthCfgEC, bucketAuthCfg, Expr.eval, Option.getD_none]

private theorem hkPbaMode_vrInv (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (fm : Bool)
    {VROkStep : ℕ → RS → Prop}
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k)) :
    HooksVRInv VROkStep (hkPbaMode cka prng fs Δcka qep tL t fm) := by
  cases fm
  · refine ⟨hVRHk.mono, ?_, hVRHk.fsRecv_step, hVRHk.commit_vR⟩
    intro ctx P t0 γ0 σv0 tn0 h res hmem γ' σ' rs hrs
    dsimp only [hkPbaMode] at hmem; rw [hooksPRNGBucketAuthMain_startRecv_run_eq] at hmem
    rcases hhon : cacheMatch h t0 tn0 with _ | ⟨σc, kVal⟩ <;> simp only [hhon] at hmem
    · split_ifs at hmem <;>
        (supp_simp at hmem; subst hmem; cases hrs)
    · supp_simp at hmem; subst hmem
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs; rcases hrs with ⟨_, _, rfl⟩; exact hInitR kVal
  · exact ⟨hVRHk.mono, hVRHk.startRecv_step, hVRHk.fsRecv_step, hVRHk.commit_vR⟩

private theorem hkPbaModeC_agrees_vr (L k B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (fm : Bool)
    {VROkStep : ℕ → RS → Prop}
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k0, VROkStep 0 (fs.initReceiver k0))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B) :
    HooksCAgrees prngBucketAuthHsEnc (PBAInv L (k + 1)) (HBoundedPost := PBAInv L k)
      (VROk := VROkStep B_q)
      (hkPbaModeC cka prng fs prngInit lam sampKR L B Δcka qep tL t fm)
      (hkPbaMode cka prng fs Δcka qep tL t fm) := by
  have hVRMode := hkPbaMode_vrInv cka prng fs Δcka qep tL t fm hVRHk hInitR
  refine
    { hBounded_post := fun _ h => h.mono (Nat.le_succ k)
      startSend_eval := fun hE ctxE pE tE γE σE rE ρ h ctx P hInv hh hctx _ => by
        cases fm <;> exact prngBucketAuthStartSendC_eval cka prng fs prngInit lam sampKR
          L k Δcka qep tL t hE ctxE pE tE γE σE rE ρ h ctx P hInv hh hctx
      startSend_bounded := fun ctx P t0 γ0 σv0 r0 h hInv => by
        cases fm <;> exact prngBucketAuthStartSend_bounded cka prng fs L k Δcka qep tL t
          ctx P t0 γ0 σv0 r0 h hInv
      startRecv_eval := fun hE ctxE pE tE γE σE tnE ρ h ctx P hInv hh hctx _ => by
        cases fm
        · exact prngBucketAuthMainStartRecvC_eval cka prng fs prngInit lam sampKR
            Δcka qep tL t hE ctxE pE tE γE σE tnE ρ h ctx P hh
        · exact prngBucketAuthStartRecvC_eval cka prng fs prngInit lam sampKR
            L k Δcka qep tL t hE ctxE pE tE γE σE tnE ρ h ctx P hInv hh hctx
      startRecv_bounded := fun ctx P t0 γ0 σv0 tn0 h hInv res hmem => by
        cases fm
        · dsimp only [hkPbaMode] at hmem; rw [hooksPRNGBucketAuthMain_startRecv_run_eq] at hmem
          rcases hhon : cacheMatch h t0 tn0 with _ | ⟨_, _⟩ <;> simp only [hhon] at hmem
          · split_ifs at hmem <;>
              (supp_simp at hmem;
               subst hmem; exact hInv.mono (Nat.le_succ k))
          · supp_simp at hmem
            subst hmem; exact hInv.mono (Nat.le_succ k)
        · exact prngBucketAuthStartRecv_bounded cka prng fs L k Δcka qep tL t
            ctx P t0 γ0 σv0 tn0 h hInv res hmem
      startRecv_vrOk := fun ctx P t0 γ0 σv0 tn0 h _ res hmem γ' σ' rs hrs =>
        hVRMode.mono (Nat.zero_le B_q) (hVRMode.startRecv_step ctx P t0 γ0 σv0 tn0 h res hmem γ' σ' rs hrs)
      fsSend_eval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hh _ _ => by
        cases fm <;> simp [hkPbaModeC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
          hooksPRNGBucketAuthC, prngBucketAuthFsSendC, hkPbaMode, hooksPRNGBucketAuthMain,
          hooksPRNGBucketAuthForgedHdr, hooksPRNGBucketAuthHybrid,
          prngOps, ckaOps, hh, StateT.run_pure, Prod.map, Expr.eval]
      fsRecv_eval := fun _ _ _ _ rsE hdrE eE _ ρ _ _ _ _ _ hVR hh _ _ _ => by
        cases fm <;>
          (simp only [hkPbaModeC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
             hooksPRNGBucketAuthC, prngBucketAuthFsRecvC, hkPbaMode, hooksPRNGBucketAuthMain,
             hooksPRNGBucketAuthForgedHdr, hooksPRNGBucketAuthHybrid, eval_ret,
             prngOps, ckaOps, hh, StateT.run_pure, map_pure, Prod.map, id_eq, Expr.eval];
           congr 2; rcases hrc : fs.receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) with _ | ⟨_, _, _⟩
           · rfl
           · simp [Nat.min_eq_left (hFsB _ _ _ _ _ _ hVR hrc)])
      fsRecv_bounded := fun _ _ _ _ _ _ _ _ hInv _ hmem => by
        cases fm <;>
          (dsimp only [hkPbaMode, hooksPRNGBucketAuthMain, hooksPRNGBucketAuthForgedHdr,
             hooksPRNGBucketAuthHybrid] at hmem;
           supp_simp at hmem; subst hmem; exact hInv)
      commit_eval := fun _ _ _ _ _ _ _ _ _ _ _ _ hh _ _ _ hnew => by
        cases fm <;> simp [hkPbaModeC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
          hooksPRNGBucketAuthC, prngBucketAuthCommitC, hkPbaMode, hooksPRNGBucketAuthMain,
          hooksPRNGBucketAuthForgedHdr, hooksPRNGBucketAuthHybrid,
          hh, hnew, StateT.run_pure, Prod.map, Expr.eval]
      reveal_eval := fun hE ctxE pE vpE ρ h ctx P vp _ hh hctx _ hvp => by
        cases fm
        · exact prngBucketAuthRevealC_eval cka prng fs prngInit lam sampKR Δcka qep tL t
            hE ctxE pE vpE ρ h ctx P vp hh hctx hvp
        · exact prngBucketAuthForgedHdrRevealC_eval cka prng fs prngInit lam sampKR Δcka qep tL t
            hE ctxE pE vpE ρ h ctx P vp hh hctx hvp }

/-! #### Invariant preservation & `init` / `handle` evaluation bridges -/

private theorem commitE_pbaMode_h_eq (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (fm : Bool)
    (s : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (old new : VP Γ T (Option RSt) SS RS) (pos : Pos) (es : pbaES) :
    ∀ res ∈ support ((commitE (hkPbaMode cka prng fs Δcka qep tL t fm) s P old new pos).run es),
      res.2.h = es.h := by
  intro ⟨cmRes, es'⟩ hmem
  unfold commitE abortE at hmem; rw [run_liftH_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨ans, h'⟩, hcm, hmem⟩ := hmem
  cases fm <;>
    (dsimp only [hkPbaMode, hooksPRNGBucketAuthMain, hooksPRNGBucketAuthForgedHdr,
       hooksPRNGBucketAuthHybrid] at hcm;
     supp_simp [Prod.mk.injEq] at hcm;
     rcases hcm with ⟨rfl, rfl⟩;
     supp_simp [Prod.mk.injEq] at hmem;
     rcases hmem with ⟨_, rfl⟩; rfl)

private theorem hkPbaMode_reveal_fTable_eq (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (fm : Bool)
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party) (vp : VP Γ T (Option RSt) SS RS) (h : pbaHs) :
    ∀ res ∈ support (((hkPbaMode cka prng fs Δcka qep tL t fm).reveal ctx P vp).run h),
      res.2.fTable = h.fTable := by
  intro r0 hr0
  cases fm
  · dsimp only [hkPbaMode, hooksPRNGBucketAuthMain, hooksPRNGBucketAuthHybrid, liftPBucketAuth] at hr0
    run_simp at hr0
    cases hres : resolveCorrRoot h vp.tcur vp.root <;>
      (rw [hres] at hr0; dsimp only at hr0; split_ifs at hr0)
    · supp_simp [StateT.run_lift] at hr0
      obtain ⟨_ | _, _, hr0⟩ := hr0 <;>
        (supp_simp at hr0; subst hr0; rfl)
    all_goals
      supp_simp at hr0; subst hr0; rfl
  · dsimp only [hkPbaMode, hooksPRNGBucketAuthForgedHdr] at hr0
    split_ifs at hr0
    · supp_simp at hr0; subst hr0; rfl
    · cases hroot : vp.root <;>
        (supp_simp [hroot] at hr0; subst hr0; rfl)

private def initPRNGBucketAuthRaw (tL : Option ℕ) (t : ℕ) (b : Bool) :
    PRFPRNG.AdversaryComp RSt I K pbaES := do
  let kc ← sampleT KC
  let (step, h₀) ← (rootPRNGBucketAuthHybrid (T := T) prng tL t 0 false lam none).run {}
  match step with
  | none =>
    let (vA, vB) := abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS) (cka.initA kc) (cka.initB kc)
    pure { g := { st := fun | .A => vA | .B => vB, b := b }, h := h₀, abort := true }
  | some (σv, k) =>
    let (vA, vB) := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv (fs.initSender k) (fs.initReceiver k)
    pure { g := { st := fun | .A => vA | .B => vB, b := b }, h := h₀, abort := false }

private theorem initPRNGBucketAuthEStateC_eval (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (bE : Expr OO Γ' .bool) (ρ : Env Γ') :
    (initPRNGBucketAuthEStateC (sampKR := sampKR) (sampKC := $ᵗ KC) (sampCCoins := $ᵗ CCoins)
        (sampI := $ᵗ I) (sampK := $ᵗ K) L tL t bE).eval ρ =
      esEnc pbaVpEnc prngBucketAuthHsEnc <$>
        initPRNGBucketAuthRaw cka prng fs lam tL t (bE.eval ρ) := by
  unfold initPRNGBucketAuthEStateC initPRNGBucketAuthRaw; rw [eval_bind_ret]
  set b := bE.eval ρ; set ρ₁ := Env.cons (t := (.bool : Ty S)) b ρ
  rw [eval_bind, map_bind, eval_sample_kc cka prng fs prngInit lam sampKR ρ₁]
  refine bind_congr fun kc => ?_
  set ρ₂ := Env.cons (t := (.base .kc : Ty S)) kc ρ₁; rw [eval_bind, map_bind]
  have hEmpty : (pbaHsEmptyE (O := OO)).eval ρ₂ = prngBucketAuthHsEnc ({} : pbaHs) := by
    simp [pbaHsEmptyE, prngBucketAuthHsEnc, Expr.eval]
  have hRoot := rootPRNGBucketAuthHybridC_eval cka prng fs prngInit lam sampKR L tL t
    pbaHsEmptyE (.nat 0) (.bool false) (Expr.op (O := OO) CKAOp.lamI .unit) .none
    ρ₂ ({} : pbaHs) hEmpty (Nat.zero_le L)
  simp only [Expr.eval, prngOps, ckaOps] at hRoot
  rw [hRoot, bind_map_left]; refine bind_congr fun ⟨step, h₀⟩ => ?_
  set ρ₃ := Env.cons (t := (.prod (.opt (.prod (.opt (.base .sig)) (.base .k))) pbaHsTy : Ty S))
    (step, prngBucketAuthHsEnc h₀) ρ₂
  change (Comp.caseOpt _ _ _).eval ρ₃ = _; rw [eval_caseOpt]
  rcases step with _ | ⟨σv, k⟩
  · simp only [Expr.eval, Expr.v0, map_pure]; change (Comp.ret _).eval ρ₃ = _; rw [eval_ret]
    set pAB := abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS) (cka.initA kc) (cka.initB kc)
    have hAbP' : (abortedPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v1)
        (Expr.op (O := OO) CKAOp.ckaInitB .v1)).eval ρ₃ = (pbaVpEnc pAB.1, pbaVpEnc pAB.2) := by
      rw [abortedPartiesE_eval]
      simp [ρ₃, ρ₂, ρ₁, prngOps, ckaOps, pAB, Prod.map, Expr.eval, Expr.v1]
    have hGs := cGsInitE_eval pbaVpEnc (O' := OO)
      (.fst (abortedPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v1) (Expr.op (O := OO) CKAOp.ckaInitB .v1)))
      (.snd (abortedPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v1) (Expr.op (O := OO) CKAOp.ckaInitB .v1)))
      .v2 ρ₃ pAB.1 pAB.2 (by simp [Expr.eval, hAbP']) (by simp [Expr.eval, hAbP'])
    simp only [esMk, pair_eval, hGs]; rfl
  · simp only [Expr.eval, Expr.v0, map_pure]
    set ρ₄ := Env.cons (t := (.prod (.opt (.base .sig)) (.base .k) : Ty S)) (σv, k) ρ₃
    change (Comp.ret _).eval ρ₄ = _; rw [eval_ret]
    set pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv (fs.initSender k) (fs.initReceiver k)
    have hMkP' : (mkPartiesE (O' := OO)
        (Expr.op (O := OO) CKAOp.ckaInitA .v2) (Expr.op (O := OO) CKAOp.ckaInitB .v2)
        (.fst .v0) (Expr.op (O := OO) CKAOp.fsInitSender (.snd .v0))
        (Expr.op (O := OO) CKAOp.fsInitReceiver (.snd .v0))).eval ρ₄ =
        (pbaVpEnc pAB.1, pbaVpEnc pAB.2) := by
      rw [mkPartiesE_eval]
      simp [ρ₄, ρ₃, ρ₂, ρ₁, prngOps, ckaOps, pAB, Prod.map, Expr.eval, Expr.v0, Expr.v2]
    have hGs := cGsInitE_eval pbaVpEnc (O' := OO)
      (.fst (mkPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v2) (Expr.op (O := OO) CKAOp.ckaInitB .v2)
        (.fst .v0) (Expr.op (O := OO) CKAOp.fsInitSender (.snd .v0))
        (Expr.op (O := OO) CKAOp.fsInitReceiver (.snd .v0))))
      (.snd (mkPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v2) (Expr.op (O := OO) CKAOp.ckaInitB .v2)
        (.fst .v0) (Expr.op (O := OO) CKAOp.fsInitSender (.snd .v0))
        (Expr.op (O := OO) CKAOp.fsInitReceiver (.snd .v0))))
      .v3 ρ₄ pAB.1 pAB.2 (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hGs ⊢
    simp only [esMk, pair_eval, hGs]; rfl

private theorem initPRNGBucketAuthRaw_inv (tL : Option ℕ) (t : ℕ) (b : Bool)
    {VROkStep : ℕ → RS → Prop} {L B_q qAdv : ℕ}
    (hqB : qAdv ≤ B_q) (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (hInitR : ∀ k, VROkStep (B_q - qAdv) (fs.initReceiver k)) :
    ∀ es₀ ∈ support (initPRNGBucketAuthRaw cka prng fs lam tL t b),
      PBAInv L qAdv es₀.h ∧ SMEngineInv L B_q qAdv es₀.g ∧ SMVRInv VROkStep B_q qAdv es₀.g := by
  intro es₀ hmem; unfold initPRNGBucketAuthRaw at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨kc, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨step, h₀⟩, hh₀, hmem⟩ := hmem
  have hPBA : PBAInv L qAdv h₀ := fun t' => by
    have hle := rootPRNGBucketAuthHybrid_fTable_le prng tL t 0 false lam none {} (step, h₀) hh₀ t'
    simp only [List.length_nil] at hle; omega
  rcases step with _ | ⟨σv, k⟩ <;>
    (supp_simp at hmem; subst hmem;
     refine ⟨hPBA, (SMEngineInv.init _ b hB1 hBB).mono hqB, fun P ep v hv => ?_⟩)
  · cases P <;> simp [abortedParties] at hv
  · cases P <;> simp only [mkParties] at hv
    · split_ifs at hv; cases hv; exact hInitR _
    · cases hv

private theorem implPRNGBucketAuthGen_tr_eq
    (hk : Hooks (PRFPRNG.spec RSt I K) pbaHs Γ T RSt SS RS M E CCoins Γ (Option RSt) SS RS)
    (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onlyNewForged : Bool)
    (es : pbaES) (winEp : Option ℕ) (P : Party) (m : M) (r : Option CCoins) :
    ((implPRNGBucketAuthGen hk Δcka qep maxSkip tL onlyNewForged)
      (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run (es, winEp) =
      (fun p => (p.1, (p.2, winEp))) <$> (transmitE hk (2 + Δcka) qep pbaNoDoomPolicy (P, m, r)).run es := by
  unfold implPRNGBucketAuthGen transmitE abortE
  run_simp [QueryImpl.add_apply]
  by_cases hab : (es.abort || es.g.win)
  · simp [hab, StateT.run_pure]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
    · simp [StateT.run_pure]
    · simp only [pbaNoDoomPolicy_leakDoom, Bool.false_eq_true, ↓reduceIte]
      rw [run_liftH_bind, map_bind]; run_simp [StateT.run_lift]
      exact bind_congr fun ⟨vsRes, h'⟩ => by rcases vsRes with _ | ⟨_, _⟩ <;> simp [StateT.run_set, StateT.run_modify]

private theorem implPRNGBucketAuthGen_corr_eq
    (hk : Hooks (PRFPRNG.spec RSt I K) pbaHs Γ T RSt SS RS M E CCoins Γ (Option RSt) SS RS)
    (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onlyNewForged : Bool)
    (es : pbaES) (winEp : Option ℕ) (P : Party) :
    ((implPRNGBucketAuthGen hk Δcka qep maxSkip tL onlyNewForged) (.inr (.inr P))).run (es, winEp) =
      (fun p => (p.1, (p.2, winEp))) <$> (corrE hk pbaNoDoomPolicy P).run es := by
  unfold implPRNGBucketAuthGen corrE abortE
  run_simp [QueryImpl.add_apply]
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
  · simp [href, StateT.run_pure]
  · simp only [href, pbaNoDoomPolicy_leakDoom, pbaNoDoomPolicy_corrDoom, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [run_liftH_bind, map_bind]; run_simp [StateT.run_lift]
    exact bind_congr fun ⟨revRes, h'⟩ => by rcases revRes with _ | _ <;> simp [StateT.run_set, StateT.run_modify]

/-! #### Per-query handler evaluation & step-invariant helpers -/

section HandleEval

variable (L k B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (fm : Bool) {VROkStep : ℕ → RS → Prop}

local notation "hkM" => hkPbaMode cka prng fs Δcka qep tL t fm
local notation "hkMC" => hkPbaModeC cka prng fs prngInit lam sampKR L B Δcka qep tL t fm
local notation "progM" => pbaProg cka prng fs prngInit lam sampKR L B Δcka qep tL t
local notation "hAgrees" =>
  HooksCAgrees prngBucketAuthHsEnc (PBAInv L (k + 1)) (HBoundedPost := PBAInv L k)
    (VROk := VROkStep B_q) hkMC hkM

private theorem rdec_pbaHandle_transmit (hHk : hAgrees) (es : pbaES) (winEp : Option ℕ)
    (P : Party) (m : M) (r : Option CCoins)
    (hInv : PBAInv L (k + 1) es.h) (hBound : SMStateBoundedEngine L es.g) :
    let q : (pbaSpec).Domain := .inl (.inl (.inl (.inl (P, m, r))))
    ((fun p => ((pbaCodec).rdec q p.1, p.2)) <$>
      ((progM).handle.eval (.cons (pbaStage2RedEsEnc fm (es, winEp)) (.cons ((pbaCodec).qenc q) .nil)))) =
      Prod.map id (pbaStage2RedEsEnc fm) <$>
        ((implPRNGBucketAuthGen hkM Δcka qep fs.maxSkip tL fm) (.inr q)).run (es, winEp) := by
  intro q; dsimp only [pbaProg, redPRNGAuthBucketHybridProg]
  rw [eval_bind_ret_ite (v := (esEnc pbaVpEnc prngBucketAuthHsEnc es, winEp, fm, (pbaCodec).qenc q)) (b := fm) rfl rfl]
  cases fm <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; rw [implPRNGBucketAuthGen_tr_eq];
     rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl];
     refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_bind_ret];
     have hArg : (Expr.v0 (O := OO)).eval ρ₁ = (partyEnc P, m, r) := by subst hρ₁; rfl
     rw [hArg];
     set ρ₂ := Env.cons (t := .prod .bool (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins))))
       (partyEnc P, m, r) ρ₁;
     unfold transmitE abortE; run_simp;
     change _ <$> (Comp.ite _ _ _).eval ρ₂ = _; rw [eval_ite];
     have hC1 : (orE (esAbort (.fst (Expr.v5 (O := OO)))) (cGsWin (esG (.fst .v5)))).eval ρ₂ =
         (es.abort || es.g.win) := by
       subst hρ₁; simp [ρ₂, orE_eval, esAbort, cGsWin, esG, esEnc, cGsEnc,
         Expr.eval, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]
     rw [hC1];
     by_cases hab : (es.abort || es.g.win)
     · simp only [hab, ↓reduceIte]; subst hρ₁
       simp [q, prngSMCodec, ρ₂, Comp.eval, StateT.run_pure, Prod.map, pbaStage2RedEsEnc, pbaRedEsEnc,
         Expr.eval, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]
     · simp only [hab, Bool.false_eq_true, ↓reduceIte]; rw [eval_caseOpt]
       have hEp : (cEpMgmtE (2 + Δcka) qep (esG (.fst (Expr.v5 (O := OO)))) (.fst .v0)
           (isSomeE (.snd (.snd .v0)))).eval ρ₂ =
           (es.g.epMgmt (2 + Δcka) qep P r.isSome).map (cGsEnc pbaVpEnc) := by
         simpa [ρ₂, isSomeE_eval, Expr.eval, Env.get, Expr.v0] using
           cEpMgmtE_eval pbaVpEnc (O' := OO) (2 + Δcka) qep (esG (.fst .v5)) (.fst .v0)
             (isSomeE (.snd (.snd .v0))) ρ₂ es.g P (by subst hρ₁; rfl) (by subst hρ₁; rfl)
       rw [hEp]
       rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
       · subst hρ₁
         simp [q, prngSMCodec, ρ₂, Comp.eval, StateT.run_pure, Prod.map,
           pbaStage2RedEsEnc, pbaRedEsEnc, Expr.eval, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]
       · simp only [Option.map_some, pbaNoDoomPolicy_leakDoom, Bool.false_eq_true, ↓reduceIte]
         set ρ₃ := Env.cons (t := cGsTy pbaVpTy) (cGsEnc pbaVpEnc s₁) ρ₂
         change _ <$> (Comp.bind (vSendC _ _ _ _ _ _ _ _) _).eval ρ₃ = _; rw [eval_bind]
         have hStP : (pGet (cGsSt (Expr.v0 (O := OO))) (.fst .v1)).eval ρ₃ = pbaVpEnc (s₁.st P) :=
           pGet_eval (cGsSt .v0) (.fst .v1) ρ₃ (fun Q => pbaVpEnc (s₁.st Q)) P rfl rfl
         have hVSend := vSendC_eval rfl prngBucketAuthHsEnc (PBAInv L (k + 1)) _ _ hHk
           (esH (.fst .v6)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1))
           (.fst (.snd .v1)) .none (.snd (.snd .v1))
           ρ₃ es.h s₁ P (s₁.st P) m none r hInv (by subst hρ₁; rfl) rfl rfl hStP rfl rfl rfl
         dsimp only [hkPbaModeC] at hVSend
         rw [hVSend, bind_map_left, run_liftH_bind, map_bind, map_bind, map_bind]
         refine bind_congr fun ⟨vsRes, h'⟩ => ?_
         rcases vsRes with _ | ⟨st', ct⟩
         · subst hρ₁
           simp [q, prngSMCodec, ρ₃, ρ₂, Comp.eval, StateT.run_modify, Prod.map,
             pbaStage2RedEsEnc, pbaRedEsEnc, esMk, esG, esEnc,
             Expr.eval, Expr.v0, Expr.v7, Env.get_cons_zero, Env.get_cons_succ]
         · run_simp [Prod.map, Option.map_some, id_eq, eval_caseOpt, map_pure]
           set ρ₄ := Env.cons (t := .prod pbaVpTy hdrCtTy) (pbaVpEnc st', ct)
             (Env.cons (t := .prod (.opt (.prod pbaVpTy hdrCtTy)) pbaHsTy)
               (some (pbaVpEnc st', ct), prngBucketAuthHsEnc h') ρ₃)
           change _ <$> (Comp.ret _).eval ρ₄ = _
           have hEp4 : (pGet (cGsEpoch (Expr.v2 (O := OO))) (.fst .v3)).eval ρ₄ = s₁.epoch P :=
             pGet_eval (cGsEpoch .v2) (.fst .v3) ρ₄ s₁.epoch P rfl rfl
           have hIdx4 : (pGet (cGsIdx (Expr.v2 (O := OO))) (.fst .v3)).eval ρ₄ = s₁.idx P :=
             pGet_eval (cGsIdx .v2) (.fst .v3) ρ₄ s₁.idx P rfl rfl
           have hRecE : (Expr.pair (.pair (.fst (Expr.v3 (O := OO)))
               (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
               (.pair (.fst (.snd .v3)) (.snd .v0))).eval ρ₄ =
               cRecEnc ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ := by
             simp only [Expr.eval, hEp4, hIdx4]; rfl
           have hRecord := cRecordE_eval pbaVpEnc (O' := OO) L (2 + Δcka) (Expr.v2 (O := OO)) (.fst .v3) (.fst .v0)
             (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
               (.pair (.fst (.snd .v3)) (.snd .v0)))
             (.bool false) ρ₄ s₁ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
             ((epMgmt_lists_eq hep).2.2.1 ▸ hBound.comp_le) rfl rfl rfl hRecE
           simp only [eval_ret, esMk, pair_eval, hRecord]; subst hρ₁
           simp [q, prngSMCodec, ρ₄, ρ₃, ρ₂, pbaStage2RedEsEnc, pbaRedEsEnc,
             esAbort, esEnc, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ])

private theorem rdec_pbaHandle_deliver (hHk : hAgrees) (es : pbaES) (winEp : Option ℕ)
    (P : Party) (c : Header T × E)
    (hInv : PBAInv L (k + 1) es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t₀ v, (es.g.st P).vR t₀ = some v → VROkStep B_q v) :
    let q : (pbaSpec).Domain := .inl (.inl (.inr (P, c)))
    ((fun p => ((pbaCodec).rdec q p.1, p.2)) <$>
      ((progM).handle.eval (.cons (pbaStage2RedEsEnc fm (es, winEp)) (.cons ((pbaCodec).qenc q) .nil)))) =
      Prod.map id (pbaStage2RedEsEnc fm) <$>
        ((implPRNGBucketAuthGen hkM Δcka qep fs.maxSkip tL fm) (.inr q)).run (es, winEp) := by
  intro q; dsimp only [pbaProg, redPRNGAuthBucketHybridProg]
  rw [eval_bind_ret_ite (v := (esEnc pbaVpEnc prngBucketAuthHsEnc es, winEp, fm, (pbaCodec).qenc q)) (b := fm) rfl rfl]
  cases fm <;>
    (simp only [Bool.false_eq_true, ↓reduceIte];
     change _ = Prod.map id (pbaStage2RedEsEnc _) <$>
       (do let (es0, winEp0) : pbaSt ← get
           let (out, es') ← StateT.lift ((deliverE (hkPbaMode cka prng fs Δcka qep tL t _)
             fs.maxSkip (bucketAuthCfg Δcka tL) (P, c)).run es0)
           set (es', winEp0); return out).run (es, winEp);
     rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl];
     refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_bind];
     have hDel := deliverEC_eval prngBucketAuthHsEnc (PBAInv L (k + 1)) _ _ hHk
       L fs.maxSkip (pbaCfgEC cka prng fs prngInit lam Δcka tL) (bucketAuthCfg Δcka tL)
       (bucketAuthCfgEC_agrees cka prng fs prngInit lam Δcka tL) rfl rfl rfl
       (.fst .v3) .v0 ρ₁ es P c hInv hBound hVR (by subst hρ₁; rfl) (by subst hρ₁; rfl);
     dsimp only [hkPbaModeC, pbaCfgEC] at hDel;
     rw [hDel, bind_map_left, map_bind];
     run_simp [StateT.run_lift, map_bind];
     refine bind_congr fun ⟨out, es'⟩ => ?_; subst hρ₁;
     rcases out with _ | (_ | m') <;>
       simp [q, prngSMCodec, pbaStage2RedEsEnc, pbaRedEsEnc, smRrDec, smRrEnc,
         Comp.eval, Prod.map, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ])

private theorem rdec_pbaHandle_inject (hHk : hAgrees) (es : pbaES) (winEp : Option ℕ)
    (P : Party) (c : Header T × E)
    (hInv : PBAInv L (k + 1) es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t₀ v, (es.g.st P).vR t₀ = some v → VROkStep B_q v) :
    let q : (pbaSpec).Domain := .inl (.inr (P, c))
    ((fun p => ((pbaCodec).rdec q p.1, p.2)) <$>
      ((progM).handle.eval (.cons (pbaStage2RedEsEnc fm (es, winEp)) (.cons ((pbaCodec).qenc q) .nil)))) =
      Prod.map id (pbaStage2RedEsEnc fm) <$>
        ((implPRNGBucketAuthGen hkM Δcka qep fs.maxSkip tL fm) (.inr q)).run (es, winEp) := by
  intro q; dsimp only [pbaProg, redPRNGAuthBucketHybridProg]
  rw [eval_bind_ret_ite (v := (esEnc pbaVpEnc prngBucketAuthHsEnc es, winEp, fm, (pbaCodec).qenc q)) (b := fm) rfl rfl]
  cases fm <;>
    (simp only [Bool.false_eq_true, ↓reduceIte];
     change _ = Prod.map id (pbaStage2RedEsEnc _) <$>
       (do let (es0, winEp0) : pbaSt ← get
           let wasWin := es0.g.win
           let (out, es') ← StateT.lift ((injectE (hkPbaMode cka prng fs Δcka qep tL t _)
             (2 + Δcka) qep (bucketAuthCfg Δcka tL) (P, c)).run es0)
           let isNewForged := decide (c.1.1 = (es0.g.st P).tcur + 1) && !isHonestHdrPRNGBucket es0.h c.1
           let winEp' := if !wasWin && es'.g.win && (!_ || isNewForged) then some c.1.1 else winEp0
           set (es', winEp'); return out).run (es, winEp);
     rw [eval_caseSum_inl rfl, eval_caseSum_inr rfl];
     refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_bind];
     have hInj := injectEC_eval prngBucketAuthHsEnc (PBAInv L (k + 1)) _ _ hHk
       L (2 + Δcka) qep (pbaCfgEC cka prng fs prngInit lam Δcka tL) (bucketAuthCfg Δcka tL)
       (bucketAuthCfgEC_agrees cka prng fs prngInit lam Δcka tL) rfl rfl
       (.fst .v2) .v0 ρ₁ es P c hInv hBound hVR (by subst hρ₁; rfl) (by subst hρ₁; rfl);
     dsimp only [hkPbaModeC, pbaCfgEC] at hInj;
     rw [hInj, bind_map_left, map_bind];
     run_simp [StateT.run_lift, map_bind];
     refine bind_congr fun ⟨out, es'⟩ => ?_)
  · subst hρ₁
    rcases out with _ | (_ | m') <;>
      simp [q, prngSMCodec, pbaStage2RedEsEnc, pbaRedEsEnc, smRrDec, smRrEnc,
        cGsWin, esG, esEnc, cGsEnc, Comp.eval, Prod.map,
        Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
  · refine with_comp_env fun ρ₂ hρ₂ => ?_
    have hStP : (pGet (cGsSt (esG (.fst (Expr.v3 (O := OO))))) (.fst .v1)).eval ρ₂ = pbaVpEnc (es.g.st P) :=
      pGet_eval (cGsSt (esG (.fst .v3))) (.fst .v1) ρ₂ (fun Q => pbaVpEnc (es.g.st Q)) P
        (by subst hρ₂; subst hρ₁; rfl) (by subst hρ₂; subst hρ₁; rfl)
    have hHon : (isHonestHdrPRNGBucketE (esH (.fst (Expr.v3 (O := OO)))) (.fst (.snd .v1))).eval ρ₂ =
        isHonestHdrPRNGBucket es.h c.1 :=
      isHonestHdrPRNGBucketE_eval cka prng fs prngInit lam (esH (.fst .v3)) (.fst (.snd .v1)) ρ₂
        es.h c.1 (by subst hρ₂; subst hρ₁; rfl) (by subst hρ₂; subst hρ₁; rfl)
    have hTcur : (vpTcurNat (pGet (cGsSt (esG (.fst (Expr.v3 (O := OO))))) (.fst .v1))).eval ρ₂ =
        (es.g.st P).tcur := by simp [vpTcurNat, hStP, pbaVpEnc, vpTblEnc, vpEnc, Expr.eval]
    generalize isHonestHdrPRNGBucketE (esH (.fst (Expr.v3 (O := OO)))) (.fst (.snd .v1)) = honExpr at hHon ⊢
    generalize vpTcurNat (pGet (cGsSt (esG (.fst (Expr.v3 (O := OO))))) (.fst .v1)) = tcurExpr at hTcur ⊢
    simp only [eval_ret, Expr.eval, hTcur, hHon]
    clear hStP hHon hTcur honExpr tcurExpr; subst hρ₂; subst hρ₁
    rcases out with _ | (_ | m') <;>
      simp [q, prngSMCodec, pbaStage2RedEsEnc, pbaRedEsEnc, smRrDec, smRrEnc,
        cGsWin, esG, esEnc, cGsEnc, Prod.map,
        Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]

private theorem rdec_pbaHandle_corr (hHk : hAgrees) (es : pbaES) (winEp : Option ℕ) (P : Party)
    (hInv : PBAInv L (k + 1) es.h) (hBound : SMStateBoundedEngine L es.g) :
    let q : (pbaSpec).Domain := .inr P
    ((fun p => ((pbaCodec).rdec q p.1, p.2)) <$>
      ((progM).handle.eval (.cons (pbaStage2RedEsEnc fm (es, winEp)) (.cons ((pbaCodec).qenc q) .nil)))) =
      Prod.map id (pbaStage2RedEsEnc fm) <$>
        ((implPRNGBucketAuthGen hkM Δcka qep fs.maxSkip tL fm) (.inr q)).run (es, winEp) := by
  intro q; dsimp only [pbaProg, redPRNGAuthBucketHybridProg]
  rw [eval_bind_ret_ite (v := (esEnc pbaVpEnc prngBucketAuthHsEnc es, winEp, fm, (pbaCodec).qenc q)) (b := fm) rfl rfl]
  cases fm <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; rw [implPRNGBucketAuthGen_corr_eq];
     rw [eval_caseSum_inr rfl]; refine with_comp_env fun ρ₁ hρ₁ => ?_;
     unfold corrE abortE; run_simp;
     change _ <$> (Comp.ite _ _ _).eval ρ₁ = _; rw [eval_ite];
     have hCorrOk : (cCorrAllowedE L (esG (.fst (Expr.v1 (O := OO)))) .v0).eval ρ₁ = es.g.corrAllowed P :=
       cCorrAllowedE_eval pbaVpEnc (O' := OO) L (esG (.fst .v1)) .v0 ρ₁ es.g P
         hBound.trans_le hBound.chall_le hBound.comp_le (by subst hρ₁; rfl) (by subst hρ₁; rfl);
     have hRefuse : (orE (esAbort (.fst (Expr.v1 (O := OO))))
         (orE (cGsWin (esG (.fst .v1))) (.not (cCorrAllowedE L (esG (.fst .v1)) .v0)))).eval ρ₁ =
         (es.abort || es.g.win || !(es.g.corrAllowed P)) := by
       simp only [orE_eval, not_eval, hCorrOk]; subst hρ₁
       simp [esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v1, Bool.or_assoc]
     rw [hRefuse];
     by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
     · simp only [href, ↓reduceIte]; subst hρ₁
       simp [q, prngSMCodec, Comp.eval, StateT.run_pure, Prod.map, pbaStage2RedEsEnc, pbaRedEsEnc,
         Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
     · simp only [href, pbaNoDoomPolicy_leakDoom, pbaNoDoomPolicy_corrDoom, Bool.or_self,
         Bool.false_eq_true, ↓reduceIte, eval_bind]
       have hStP : (pGet (cGsSt (esG (.fst (Expr.v1 (O := OO))))) .v0).eval ρ₁ = pbaVpEnc (es.g.st P) :=
         pGet_eval (cGsSt (esG (.fst .v1))) .v0 ρ₁ (fun Q => pbaVpEnc (es.g.st Q)) P
           (by subst hρ₁; rfl) (by subst hρ₁; rfl)
       have hRev := hHk.reveal_eval (esH (.fst .v1)) (esG (.fst .v1)) .v0
         (pGet (cGsSt (esG (.fst .v1))) .v0) ρ₁ es.h es.g P (es.g.st P) hInv
         (by subst hρ₁; rfl) (by subst hρ₁; rfl) (by subst hρ₁; rfl) hStP
       dsimp only [hkPbaModeC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
         hooksPRNGBucketAuthC] at hRev
       rw [hRev, bind_map_left, run_liftH_bind, map_bind, map_bind, map_bind]
       refine bind_congr fun ⟨revRes, h'⟩ => ?_
       rcases revRes with _ | stOut
       · subst hρ₁
         simp [q, prngSMCodec, Comp.eval, StateT.run_modify, Prod.map, pbaStage2RedEsEnc, pbaRedEsEnc,
           esMk, esG, esEnc, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
       · run_simp [Prod.map, Option.map_some, id_eq, eval_caseOpt, map_pure]
         set ρ₂ := Env.cons (t := psTy) (ckaPsEnc stOut)
           (Env.cons (t := .prod (.opt psTy) pbaHsTy) (some (ckaPsEnc stOut), prngBucketAuthHsEnc h') ρ₁)
         change _ <$> (Comp.ret _).eval ρ₂ = _
         have hAfter2 : (cAfterCorrE L (esG (.fst (Expr.v3 (O := OO)))) .v2).eval ρ₂ =
             cGsEnc pbaVpEnc (es.g.afterCorr P) :=
           cAfterCorrE_eval pbaVpEnc (O' := OO) L (esG (.fst .v3)) .v2 ρ₂ es.g P
             hBound.trans_le hBound.comp_u (by subst hρ₁; rfl) (by subst hρ₁; rfl)
         simp only [eval_ret, esMk, pair_eval, hAfter2]; subst hρ₁
         simp [q, prngSMCodec, ρ₂, pbaStage2RedEsEnc, pbaRedEsEnc, ckaPsDec, ckaPsEnc,
           esAbort, esEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
           Env.get_cons_zero, Env.get_cons_succ])

private theorem rdec_pbaHandle_eval (hHk : hAgrees) (es : pbaES) (winEp : Option ℕ)
    (q : (pbaSpec).Domain) (hInv : PBAInv L (k + 1) es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → VROkStep B_q v) :
    ((fun p => ((pbaCodec).rdec q p.1, p.2)) <$>
      ((progM).handle.eval (.cons (pbaStage2RedEsEnc fm (es, winEp)) (.cons ((pbaCodec).qenc q) .nil)))) =
      Prod.map id (pbaStage2RedEsEnc fm) <$>
        ((implPRNGBucketAuthGen hkM Δcka qep fs.maxSkip tL fm) (.inr q)).run (es, winEp) := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · exact rdec_pbaHandle_transmit cka prng fs prngInit lam sampKR L k B B_q Δcka qep tL t fm hHk es winEp P m r hInv hBound
  · dsimp only [pbaProg, redPRNGAuthBucketHybridProg]
    rw [eval_bind_ret_ite (v := (esEnc pbaVpEnc prngBucketAuthHsEnc es, winEp, fm,
      (pbaCodec).qenc (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) (b := fm) rfl rfl]
    cases fm <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       change _ = Prod.map id (pbaStage2RedEsEnc _) <$> (pure none : StateT _ _ _).run (es, winEp);
       rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl];
       refine with_comp_env fun ρ₁ hρ₁ => ?_; subst hρ₁;
       simp [pbaStage2RedEsEnc, pbaRedEsEnc, Comp.eval, StateT.run_pure, Prod.map,
         Expr.eval, Expr.v4, Env.get_cons_zero, Env.get_cons_succ])
  · exact rdec_pbaHandle_deliver cka prng fs prngInit lam sampKR L k B B_q Δcka qep tL t fm hHk es winEp P c hInv hBound (hVR P)
  · exact rdec_pbaHandle_inject cka prng fs prngInit lam sampKR L k B B_q Δcka qep tL t fm hHk es winEp P c hInv hBound (hVR P)
  · exact rdec_pbaHandle_corr cka prng fs prngInit lam sampKR L k B B_q Δcka qep tL t fm hHk es winEp P hInv hBound

private theorem implPRNGBucketAuthGen_step_inv (hHk : hAgrees)
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k0, VROkStep 0 (fs.initReceiver k0))
    (es : pbaES) (winEp : Option ℕ) (q : (pbaSpec).Domain)
    (hInv : PBAInv L (k + 1) es.h) (hEng : SMEngineInv L B_q (k + 1) es.g)
    (hVR : SMVRInv VROkStep B_q (k + 1) es.g) :
    ∀ res ∈ support (((implPRNGBucketAuthGen hkM Δcka qep fs.maxSkip tL fm) (.inr q)).run (es, winEp)),
      PBAInv L k res.2.1.h ∧ SMEngineInv L B_q k res.2.1.g ∧ SMVRInv VROkStep B_q k res.2.1.g := by
  have hVRMode := hkPbaMode_vrInv cka prng fs Δcka qep tL t fm hVRHk hInitR
  let cfg := bucketAuthCfg (M := M) Δcka tL
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · rw [implPRNGBucketAuthGen_tr_eq]; intro res hmem
    rw [support_map, Set.mem_image] at hmem; obtain ⟨⟨out, es'⟩, htr, rfl⟩ := hmem
    refine ⟨?_, transmitE_inv hkM pbaNoDoomPolicy es (P, m, r) hEng (out, es') htr,
      implE_vrInv hkM hVRMode (maxSkip := fs.maxSkip) cfg pbaNoDoomPolicy es
        (.inl (.inl (.inl (.inl (P, m, r))))) hEng hVR (out, es') htr⟩
    unfold transmitE abortE at htr; run_simp at htr
    by_cases hab : (es.abort || es.g.win)
    · supp_simp [hab, Prod.mk.injEq] at htr
      rcases htr with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ k)
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at htr
      rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
      · supp_simp [hep, Prod.mk.injEq] at htr
        rcases htr with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ k)
      · simp only [hep, pbaNoDoomPolicy_leakDoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at htr
        obtain ⟨⟨vsRes, h'⟩, hvs, htr⟩ := htr
        rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hvs
        obtain ⟨⟨s₁?, h₁⟩, hs1, hvs⟩ := hvs
        have hInv1 := vSendStep1_bounded prngBucketAuthHsEnc (PBAInv L (k + 1)) hkMC hkM hHk s₁ P (s₁.st P) r es.h hInv (s₁?, h₁) hs1
        have hInv' : PBAInv L k h' := by
          rcases s₁? with _ | s₁v
          · supp_simp [Prod.mk.injEq] at hvs
            rcases hvs with ⟨_, rfl⟩; exact hInv1
          · rcases hs1vS : s₁v.vS with _ | v
            · supp_simp [hs1vS, Prod.mk.injEq] at hvs
              rcases hvs with ⟨_, rfl⟩; exact hInv1
            · cases fm <;>
                (dsimp only [hkPbaMode, hooksPRNGBucketAuthMain, hooksPRNGBucketAuthForgedHdr,
                   hooksPRNGBucketAuthHybrid] at hvs;
                 supp_simp [hs1vS, Prod.mk.injEq] at hvs;
                 rcases hvs with ⟨_, rfl⟩; exact hInv1)
        rcases vsRes with _ | ⟨_, _⟩ <;>
          (supp_simp [Prod.mk.injEq] at htr; rcases htr with ⟨_, rfl⟩; exact hInv')
  · intro res hmem
    change res ∈ support ((pure none : StateT _ _ _).run (es, winEp)) at hmem
    supp_simp at hmem; subst hmem
    exact ⟨hInv.mono (Nat.le_succ k), hEng.mono (Nat.le_succ k),
      SMVRInv.mono (VROkStep := VROkStep) hVRMode.mono (Nat.le_succ k) hVR⟩
  · intro res hmem; unfold implPRNGBucketAuthGen at hmem
    supp_simp [QueryImpl.add_apply, StateT.run_lift] at hmem
    obtain ⟨⟨out, es'⟩, hdel, rfl⟩ := hmem
    refine ⟨?_, deliverE_inv hkM cfg es (P, c) hEng (out, es') hdel,
      implE_vrInv hkM hVRMode (Δ := 2 + Δcka) (qep := qep) cfg pbaNoDoomPolicy es
        (.inl (.inl (.inr (P, c)))) hEng hVR (out, es') hdel⟩
    unfold deliverE abortE at hdel; run_simp at hdel
    by_cases hab : (es.abort || es.g.win)
    · supp_simp [hab, Prod.mk.injEq] at hdel
      rcases hdel with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ k)
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hdel
      rcases htr : es.g.inTransit P.other c with _ | r
      · supp_simp [htr, Prod.mk.injEq] at hdel
        rcases hdel with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ k)
      · simp only [htr, run_liftH_bind, mem_support_bind_iff] at hdel
        obtain ⟨⟨vrRes, h'⟩, hvr, hdel⟩ := hdel
        have hInv' := vRecv_bounded prngBucketAuthHsEnc (PBAInv L (k + 1)) hkMC hkM hHk es.g P (es.g.st P) c (some r) es.h hInv (vrRes, h') hvr
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
        · supp_simp [Prod.mk.injEq] at hdel; rcases hdel with ⟨_, rfl⟩; exact hInv'
        · dsimp only at hdel; split_ifs at hdel <;>
            (supp_simp [Prod.mk.injEq] at hdel; rcases hdel with ⟨_, rfl⟩; exact hInv')
        · supp_simp at hdel
          obtain ⟨⟨cmRes, es1⟩, hcm, hdel⟩ := hdel
          have hEqH := commitE_pbaMode_h_eq cka prng fs Δcka qep tL t fm es.g P (es.g.st P) st' r.pos { es with h := h' } (cmRes, es1) hcm
          rcases cmRes with _ | s₁ <;> (try (dsimp only at hdel; split_ifs at hdel)) <;>
            (supp_simp [Prod.mk.injEq] at hdel;
             rcases hdel with ⟨_, hEs⟩; subst hEs; exact hEqH ▸ hInv')
  · intro res hmem; unfold implPRNGBucketAuthGen at hmem
    supp_simp [QueryImpl.add_apply, StateT.run_lift] at hmem
    obtain ⟨⟨out, es'⟩, hinj, rfl⟩ := hmem
    refine ⟨?_, injectE_inv hkM cfg es (P, c) hEng (out, es') hinj,
      implE_vrInv hkM hVRMode (Δ := 2 + Δcka) (qep := qep) (maxSkip := fs.maxSkip) cfg
        pbaNoDoomPolicy es (.inl (.inr (P, c))) hEng hVR (out, es') hinj⟩
    unfold injectE abortE at hinj; run_simp at hinj
    by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka)))
    · supp_simp [href, Prod.mk.injEq] at hinj
      rcases hinj with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ k)
    · simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hinj
      obtain ⟨⟨vrRes, h'⟩, hvr, hinj⟩ := hinj
      have hInv' := vRecv_bounded prngBucketAuthHsEnc (PBAInv L (k + 1)) hkMC hkM hHk es.g P (es.g.st P) c none es.h hInv (vrRes, h') hvr
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · supp_simp [Prod.mk.injEq] at hinj; rcases hinj with ⟨_, rfl⟩; exact hInv'
      · supp_simp [Prod.mk.injEq] at hinj
        rcases hinj with ⟨_, rfl⟩; exact hInv'
      · dsimp only at hinj; split_ifs at hinj
        · supp_simp [Prod.mk.injEq] at hinj
          rcases hinj with ⟨_, rfl⟩; exact hInv'
        · supp_simp at hinj
          obtain ⟨⟨cmRes, es1⟩, hcm, hinj⟩ := hinj
          have hEqH := commitE_pbaMode_h_eq cka prng fs Δcka qep tL t fm es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ { es with h := h' } (cmRes, es1) hcm
          rcases cmRes with _ | s₁ <;>
            (supp_simp [Prod.mk.injEq] at hinj;
             rcases hinj with ⟨_, hEs⟩; subst hEs; exact hEqH ▸ hInv')
        all_goals
          supp_simp [Prod.mk.injEq] at hinj; rcases hinj with ⟨_, rfl⟩; exact hInv'
  · rw [implPRNGBucketAuthGen_corr_eq]; intro res hmem
    rw [support_map, Set.mem_image] at hmem; obtain ⟨⟨out, es'⟩, hcr, rfl⟩ := hmem
    refine ⟨?_, corrE_inv hkM pbaNoDoomPolicy es P hEng (out, es') hcr,
      implE_vrInv hkM hVRMode (Δ := 2 + Δcka) (qep := qep) (maxSkip := fs.maxSkip) cfg
        pbaNoDoomPolicy es (.inr P) hEng hVR (out, es') hcr⟩
    unfold corrE abortE at hcr; run_simp at hcr
    by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
    · supp_simp [href, Prod.mk.injEq] at hcr
      rcases hcr with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ k)
    · simp only [href, Bool.false_eq_true, ↓reduceIte, pbaNoDoomPolicy_leakDoom, pbaNoDoomPolicy_corrDoom, Bool.or_false, run_liftH_bind, mem_support_bind_iff] at hcr
      obtain ⟨⟨revRes, h'⟩, hrev, hcr⟩ := hcr
      have hfEq' := hkPbaMode_reveal_fTable_eq cka prng fs Δcka qep tL t fm es.g P (es.g.st P) es.h (revRes, h') hrev
      rcases revRes with _ | _ <;>
        (supp_simp [Prod.mk.injEq] at hcr;
         rcases hcr with ⟨_, rfl⟩; intro t0; dsimp only; rw [hfEq']; exact (hInv.mono (Nat.le_succ k)) t0)

end HandleEval

private theorem simulateQ_pbaHandle_eq (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (fm : Bool)
    {VROkStep : ℕ → RS → Prop}
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k0, VROkStep 0 (fs.initReceiver k0))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + pbaSpec) α} {qAdv : ℕ},
      oa.IsQueryBoundP (isGameQuery (G := pbaSpec)) qAdv →
      ∀ (st : pbaSt), PBAInv L qAdv st.1.h → SMEngineInv L B_q qAdv st.1.g →
        SMVRInv VROkStep B_q qAdv st.1.g →
        (simulateQ (handlerImpl (C := pbaCodec)
            (pbaProg cka prng fs prngInit lam sampKR L B Δcka qep tL t).handle) oa).run
            (pbaStage2RedEsEnc fm st) =
          (Prod.map id (pbaStage2RedEsEnc fm) <$>
            (simulateQ (implPRNGBucketAuthGen (hkPbaMode cka prng fs Δcka qep tL t fm)
              Δcka qep fs.maxSkip tL fm) oa).run st) ∧
        ∀ res ∈ support ((simulateQ (implPRNGBucketAuthGen
            (hkPbaMode cka prng fs Δcka qep tL t fm) Δcka qep fs.maxSkip tL fm) oa).run st),
          PBAInv L 0 res.2.1.h ∧ SMEngineInv L B_q 0 res.2.1.g := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro qAdv _ st hHB hInv _
    refine ⟨by simp [simulateQ_pure, Prod.map]; rfl, fun res hmem => ?_⟩
    supp_simp at hmem; subst hmem
    exact ⟨hHB.mono (Nat.zero_le qAdv), hInv.mono (Nat.zero_le qAdv)⟩
  | query_bind q mx ih =>
    intro qAdv hq st hHB hInv hVR
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    erw [StateT.run_bind, StateT.run_bind]; dsimp only [liftM, monadLift, MonadLift.monadLift]
    cases q with
    | inl n =>
      have hCoinL : ((handlerImpl (C := pbaCodec)
          (pbaProg cka prng fs prngInit lam sampKR L B Δcka qep tL t).handle) (.inl n)).run
          (pbaStage2RedEsEnc fm st) =
        (fun u => (u, pbaStage2RedEsEnc fm st)) <$>
          query (spec := unifSpec + PRFPRNG.spec RSt I K) (.inl n) := by
        change (StateT.lift (query (spec := unifSpec + PRFPRNG.spec RSt I K) (.inl n))).run _ = _
        rw [map_eq_bind_pure_comp]; rfl
      have hCoinR : ((implPRNGBucketAuthGen (hkPbaMode cka prng fs Δcka qep tL t fm)
          Δcka qep fs.maxSkip tL fm) (.inl n)).run st =
        (fun u => (u, st)) <$> query (spec := unifSpec + PRFPRNG.spec RSt I K) (.inl n) := by
        change (StateT.lift (query (spec := unifSpec + PRFPRNG.spec RSt I K) (.inl n))).run st = _
        rw [map_eq_bind_pure_comp]; rfl
      erw [hCoinL]; rw [hCoinR, bind_map_left]; erw [bind_map_left]; rw [map_bind]
      refine ⟨bind_congr fun u => (ih u (hq.2 u) st hHB hInv hVR).1, fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem; obtain ⟨u, _, hmem⟩ := hmem
      exact (ih u (hq.2 u) st hHB hInv hVR).2 res hmem
    | inr q0 =>
      have hpos : 0 < qAdv := hq.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by omega⟩
      have hqm : ∀ u, (mx u).IsQueryBoundP (isGameQuery (G := pbaSpec)) m :=
        fun u => by simpa [isGameQuery] using hq.2 u
      have hVRMode := hkPbaMode_vrInv cka prng fs Δcka qep tL t fm hVRHk hInitR
      have hVRB : ∀ P t₀ v, (st.1.g.st P).vR t₀ = some v → VROkStep B_q v :=
        fun P t₀ v hv => hVRMode.mono (Nat.sub_le B_q (m + 1)) (hVR P t₀ v hv)
      have hHk_m := hkPbaModeC_agrees_vr cka prng fs prngInit lam sampKR
        L m B B_q Δcka qep tL t fm hVRHk hInitR hFsB
      have hStep : ((handlerImpl (C := pbaCodec)
          (pbaProg cka prng fs prngInit lam sampKR L B Δcka qep tL t).handle) (.inr q0)).run
          (pbaStage2RedEsEnc fm st) =
        Prod.map id (pbaStage2RedEsEnc fm) <$>
          ((implPRNGBucketAuthGen (hkPbaMode cka prng fs Δcka qep tL t fm)
            Δcka qep fs.maxSkip tL fm) (.inr q0)).run st := by
        rcases st with ⟨es, winEp⟩
        have hEval := rdec_pbaHandle_eval cka prng fs prngInit lam sampKR
          L m B B_q Δcka qep tL t fm hHk_m es winEp q0 hHB hInv.toBoundedEngine hVRB
        simp only [handlerImpl, map_eq_bind_pure_comp, Function.comp_def] at hEval ⊢
        exact hEval
      erw [hStep, bind_map_left]; rw [map_bind]
      refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, st₁⟩ hmem => ?_, fun res hmem => ?_⟩
      · obtain ⟨hHB₁, hInv₁, hVR₁⟩ := implPRNGBucketAuthGen_step_inv cka prng fs prngInit lam sampKR
          L m B B_q Δcka qep tL t fm hHk_m hVRHk hInitR st.1 st.2 q0 hHB hInv hVR (u, st₁) hmem
        exact (ih u (hqm u) st₁ hHB₁ hInv₁ hVR₁).1
      · rw [mem_support_bind_iff] at hmem; obtain ⟨⟨u, st₁⟩, hmem₁, hmem₂⟩ := hmem
        obtain ⟨hHB₁, hInv₁, hVR₁⟩ := implPRNGBucketAuthGen_step_inv cka prng fs prngInit lam sampKR
          L m B B_q Δcka qep tL t fm hHk_m hVRHk hInitR st.1 st.2 q0 hHB hInv hVR (u, st₁) hmem₁
        exact (ih u (hqm u) st₁ hHB₁ hInv₁ hVR₁).2 res hmem₂

private theorem simulateQ_sampleT_run_pba {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St α : Type}
    [SampleableType α] (impl : QueryImpl tspec (StateT St ProbComp)) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (sampleT α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  unfold sampleT; rw [← liftComp_eq_liftM]
  induction ($ᵗ α : ProbComp α) using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t0 r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t0) : TComp tspec _) =
        (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t0)) : TComp tspec _) := rfl
    have hrun : ((liftM ((QueryImpl.liftTarget (StateT St ProbComp)
        (QueryImpl.ofLift unifSpec ProbComp) + impl) (.inl t0)) : StateT St ProbComp _)).run st =
      ((liftM (OracleSpec.query t0) : ProbComp _) >>= fun u => pure (u, st)) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rw [hrun]; run_simp [ih]

private theorem rootPRNGBucketAuthHybrid_zero_support_some (tL : Option ℕ) (t : ℕ)
    (kr : KR) (b_prng : Bool) (step : Option (Option RSt × K))
    (h₀ : pbaHs) (sp : PRFPRNG.GameState RSt I K)
    (hmem : ((step, h₀), sp) ∈ support
      ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (PRFPRNG.GameState RSt I K) ProbComp) + PRFPRNG.oracleImpl prng)
        ((rootPRNGBucketAuthHybrid (T := T) prng tL t 0 false lam none).run {})).run
        { σ := prng.init kr, b := b_prng })) :
    ∃ σv k, step = some (σv, k) := by
  unfold rootPRNGBucketAuthHybrid liftPBucketAuth at hmem
  run_simp [Nat.not_lt_zero, Option.isSome_none, Bool.or_false] at hmem
  by_cases hts : 0 = t
  · subst hts
    have hcond' : (tL.isSome && decide (0 = healEpoch tL)) = false := by rcases tL with _ | l <;> simp [healEpoch]
    simp only [↓reduceIte, hcond', Bool.false_eq_true] at hmem
    cases b_prng <;>
      (simp [PRFPRNG.challPrfQuery, PRFPRNG.oracleImpl, PRFPRNG.challPrfImpl, List.lookup,
         StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set, StateT.run_lift,
         StateT.run_modify, StateT.run_monadLift, monadLift_self,
         simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc] at hmem;
       first | (rcases hmem with ⟨⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩) | (rcases hmem with ⟨_, ⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩))
  · simp only [hts, ↓reduceIte] at hmem
    rcases tL with _ | l
    · simp only [show ¬(0 < healEpoch none) by simp [healEpoch], decide_false, Bool.not_false,
        Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hmem
      simp [lookupPRNGBucketAuthF, List.lookup, PRFPRNG.processQuery, PRFPRNG.oracleImpl,
        PRFPRNG.processImpl, PRFPRNG.samIfNec, StateT.run_bind, StateT.run_pure, StateT.run_lift,
        StateT.run_get, StateT.run_set, StateT.run_modify, simulateQ_bind, simulateQ_query,
        simulateQ_pure, map_eq_bind_pure_comp, bind_assoc] at hmem
      rcases hmem with ⟨_, ⟨⟨rfl, _⟩, _⟩, _⟩; exact ⟨_, _, rfl⟩
    · simp only [show 0 < healEpoch (some l) by simp [healEpoch], decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hmem
      simp [PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl,
        PRFPRNG.corrImpl, PRFPRNG.samIfNec, StateT.run_bind, StateT.run_pure, StateT.run_lift,
        StateT.run_get, StateT.run_set, simulateQ_bind, simulateQ_query, simulateQ_pure,
        map_eq_bind_pure_comp, bind_assoc] at hmem
      rcases hmem with ⟨⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩

private theorem redPRNGAuthBucketHybridProg_eval_eq_bind_vr (L B B_q Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) {VROkStep : ℕ → RS → Prop}
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q) :
    (pbaProg cka prng fs prngInit lam sampKR L B Δcka qep tL t).eval (fun _ => A) () =
      (do
        let fm ← sampleT Bool
        let es₀ ← initPRNGBucketAuthRaw cka prng fs lam tL t false
        let (_, es', winEp') ←
          (simulateQ (implPRNGBucketAuthGen (hkPbaMode cka prng fs Δcka qep tL t fm)
            Δcka qep fs.maxSkip tL fm) A).run (es₀, none)
        match winEp' with
        | none => pure false
        | some tWin => pure (!es'.abort && es'.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es'.g)) := by
  have hA' : A.IsQueryBoundP (isGameQuery (G := pbaSpec)) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  dsimp only [CostedReduction.eval, CostedReduction.impl, pbaProg, redPRNGAuthBucketHybridProg]
  rw [eval_bind, eval_sample_bit cka prng fs prngInit lam sampKR _, bind_assoc]
  refine bind_congr fun fm => ?_
  set ρ_fm := Env.cons (t := (.bool : Ty S)) fm (Env.cons (t := (.unit : Ty S)) () .nil)
  rw [eval_bind, initPRNGBucketAuthEStateC_eval cka prng fs prngInit lam sampKR L tL t (.bool false) ρ_fm]
  run_simp [bind_map_left, eval_ret, ρ_fm, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
  refine OracleComp.bind_congr_of_forall_mem_support
    (initPRNGBucketAuthRaw cka prng fs lam tL t false) fun es₀ hes₀ => ?_
  have hVRMode := hkPbaMode_vrInv cka prng fs Δcka qep tL t fm hVRHk hInitR
  obtain ⟨hPBA₀, hInv₀, hVR₀⟩ := initPRNGBucketAuthRaw_inv cka prng fs lam tL t false
    hqB hB1 hBB (fun k => hVRMode.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  obtain ⟨hSim, hSimInv⟩ := simulateQ_pbaHandle_eq cka prng fs prngInit lam sampKR
    L B B_q Δcka qep tL t fm hVRHk hInitR hFsB hA' (es₀, none) hPBA₀ hInv₀ hVR₀
  dsimp only [pbaProg, redPRNGAuthBucketHybridProg, pbaStage2RedEsEnc, pbaRedEsEnc] at hSim
  erw [hSim, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es', winEp'⟩ hes' => ?_
  have hBnd' := (hSimInv (b', es', winEp') hes').2.toBoundedEngine
  dsimp only [Prod.map, id_eq]; rw [eval_bind_ret]
  set ρ_f := Env.cons (t := pbaStage2RedEsTy) (pbaStage2RedEsEnc fm (es', winEp'))
    (Env.cons (t := (.bool : Ty S)) b' .nil)
  change (Comp.caseOpt _ _ _).eval
    (Env.cons (t := pbaRedEsTy) (esEnc pbaVpEnc prngBucketAuthHsEnc es', winEp') ρ_f) = _
  set ρ_f1 := Env.cons (t := pbaRedEsTy) (esEnc pbaVpEnc prngBucketAuthHsEnc es', winEp') ρ_f
  rw [eval_caseOpt]
  rcases winEp' with _ | tWin
  · simp only [ρ_f1, Env.get_cons_zero, eval_ret, Expr.eval]
  · set ρ_w := Env.cons (t := (.nat : Ty S)) tWin ρ_f1; change (Comp.ret _).eval ρ_w = _; rw [eval_ret]
    have hAuthOK := cAuthOKE_eval (vpEncFn := pbaVpEnc) (O' := OO) L (2 + Δcka)
      (optNatLit (O' := OO) tL) (.var .zero) (esG (.fst (.var (.succ .zero)))) ρ_w es'.g
      hBnd'.leaks_le hBnd'.corrs_le rfl
    rw [optNatLit_eval] at hAuthOK
    generalize cAuthOKE (O' := OO) L (2 + Δcka) (optNatLit (O' := OO) tL)
      (.var .zero) (esG (.fst (.var (.succ .zero)))) = authExpr at hAuthOK ⊢
    simp only [Expr.eval, hAuthOK]; clear hAuthOK authExpr
    simp only [ρ_w, ρ_f1, esAbort, esG, cGsWin, esEnc, cGsEnc, Expr.eval,
      Env.get_cons_zero, Env.get_cons_succ, Bool.and_assoc]

end EvalCore

/-! ### Public evaluation bridge -/

section CostedBucketAuth

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
variable
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

/-- Evaluation bridge (`HooksVRInv` / `fromAEADPRG`) for `redPRNGAuthBucketHybridProg`: under
`MakesAtMostQueries A qAdv` and `qAdv ≤ B_q`, the costed program's `PRFPRNG.branch b_prng`
computation equals shallow `redPRNGAuthBucketHybrid`. -/
theorem redPRNGAuthBucketHybridProg_branch_eval_vr_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
    (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·))
    (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q) (b_prng : Bool) :
    PRFPRNG.branch prng b_prng
      ((redPRNGAuthBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
          (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
          (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
          (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
          (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK)
          L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) ()) =
      PRFPRNG.branch prng b_prng (redPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL t A) := by
  subst hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
    heqT heqI heqM heqE hDefaultE hSampKC hSampCCoins hSampI hSampK
  rw [redPRNGAuthBucketHybridProg_eval_eq_bind_vr cka prng fs prngInit lam sampKR
    L B B_q Δcka qep tL t hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB]
  unfold PRFPRNG.branch redPRNGAuthBucketHybrid
  refine bind_congr fun kr => ?_
  rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
  run_simp [simulateQ_sampleT_run_pba]
  refine bind_congr fun fm => ?_
  cases fm <;>
    (simp only [Bool.false_eq_true, ↓reduceIte];
     dsimp only [redPRNGAuthBucketHybridMain, redPRNGAuthBucketHybridForgedHdr,
       runPRNGAuthBucketHybridGen, initPRNGBucketAuthHybrid, initPRNGBucketAuthRaw, hkPbaMode];
     run_simp [StateT.run_lift, simulateQ_sampleT_run_pba];
     refine bind_congr fun kc => ?_;
     refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨step, h₀⟩, sp⟩ hmem => ?_;
     obtain ⟨σv, k, rfl⟩ := rootPRNGBucketAuthHybrid_zero_support_some (T := T)
       prng lam tL t kr b_prng step h₀ sp hmem;
     run_simp;
     exact congrArg (· >>= _) (by congr))

end CostedBucketAuth

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthEval
