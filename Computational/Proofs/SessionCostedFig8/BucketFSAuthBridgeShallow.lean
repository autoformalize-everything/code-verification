/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooks
import Computational.Proofs.ReductionDsl.SM.RedFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow

open OracleSpec OracleComp
open _root_.ReductionDsl (Ops Ty Env Expr Comp CostedReduction handlerImpl isGameQuery)
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun CKASort CKASamp CKAOp ckaOps ckaSamplers ckaHdrCtTy
  ckaPsTy ckaPsEnc ckaPsDec)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps prngSamplers prngSMCodec)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (Pos Record GameState spec MakesAtMostQueries
  authLosingConditionsAvoided partyEnc pGet pGet_eval not_eval orE orE_eval isSomeE
  pair_eval senderOfE senderOfE_eval smRrDec smRrEnc)
open _root_.CryptoGames.SM.Engine (Ctx HM TComp EState VP Hooks HooksCAgrees
  SMEngineInv SMStateBoundedEngine optNatLit vpEnc vpTblEnc cGsTy cGsEnc cRecEnc
  esTy esEnc esMk esG esH esAbort cGsEpoch cGsIdx cGsSt cGsWin
  cEpMgmtE cEpMgmtE_eval cRecordE_eval cCorrAllowedE cCorrAllowedE_eval cAfterCorrE_eval
  cAuthOKE cAuthOKE_eval mkPartiesE mkPartiesE_eval cGsInitE_eval vpTcurNat
  vSend vSendStep1 vSend_eq_bind vRecv vRecvStep1 vRecv_eq_bind vSendC vSendC_eval
  deliverE deliverE_inv deliverEC_eval injectE injectE_inv injectEC_eval commitE abortE
  epMgmt_lists_eq run_liftH_bind eval_ret eval_bind eval_bind_ret eval_ite eval_caseOpt)
open _root_.CryptoGames.SM.Construction (PartyState SchemeAdversary Header FSMultiSpec
  mkParties bucketAuthCfgEC fsClamp sampleT eval_caseSum_inl eval_caseSum_inr
  eval_caseOpt_none eval_caseOpt_some)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsaeadMultiBucketIface
  fsMultiBucketHsTy fsMultiBucketVpTy fsMultiBucketRedEsTy mbHsLfWin mbHsEmptyE
  regSessOptMultiBucketE isHonestHdrMultiBucketE hooksFSMultiBucketAuthC
  initFSMultiBucketAuthEStateC redFSAuthMultiBucketProg)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (bucketAuthCfg)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  FSMultiBucketAuthEState regSessOptMultiBucket rootFSMultiBucketAuth isHonestHdrMultiBucket
  hooksFSMultiBucketAuth initFSMultiBucketAuth implFSMultiBucketAuth redFSAuthMultiBucket
  fsMultiBucketHsEnc FSMultiBucketHBounded FSMultiBucketHBoundedPost FSMultiBucketStepBounded
  bucketAuthCfgEC_agrees mem_support_run_pure mem_support_run_mod
  fsBookStep_mono fsBookStep_apply hooksFSMultiBucketAuth_startSend_preserve
  hooksFSMultiBucketAuth_startRecv_preserve hooksFSMultiBucketAuth_fsSend_preserve
  hooksFSMultiBucketAuth_fsRecv_preserve hooksFSMultiBucketAuth_reveal_preserve)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooks (BucketOpsAgree
  sample_mbIface_eval regSessOptMultiBucketE_eval_pair rootFSMultiBucketAuthC_eval
  isHonestHdrMultiBucketE_eval hooksFSMultiBucketAuthC_agrees)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow)

section Layer3Bridge

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" => prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" => @fsaeadMultiBucketIface KC Γ CCoins T I KR RSt K SS RS M E
  sampKR sampKC sampCCoins sampI sampK
local notation "vpMEnc" => vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I)
  (KR := KR) (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
  (γvT := Ty.base CKASort.γ) (svT := Ty.base CKASort.sig)
  (ssvT := Ty.sum (Ty.base CKASort.ss) Ty.nat) (rsvT := Ty.sum (Ty.base CKASort.rs) Ty.nat)
local notation "hsMBEnc" => fsMultiBucketHsEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR)
  (SS := SS) (RS := RS) (M := M) (T := T) (RSt := RSt) (K := K) (I := I) (E := E)
local notation "SMCodec" => prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E
local notation "OpsAgree" => BucketOpsAgree ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE defaultE
  sampKR sampKC sampCCoins sampI sampK
local notation "MBSt" => FSMultiBucketAuthState T RSt K I E
local notation "MBVP" => VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)
local notation "MBES" => EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
  (FSMultiBucketAuthState T RSt K I E)
local notation "SMQ" => spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)

local syntax:max "cka!" ident : term
local macro_rules
  | `(cka! $fn) =>
    `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $fn) =>
    `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private theorem with_comp_env {S' : _root_.ReductionDsl.Sig} {O' : Ops S'} {ι : Type}
    {spec' : OracleSpec ι} {I' : _root_.ReductionDsl.Iface S' spec'} {Γ'' : List (Ty S')}
    {τ : Ty S'} {β : Type} {f : τ.denote → β} {c : Comp O' I' Γ'' τ} {ρ : Env Γ''}
    {rhs : OracleComp spec' β} (h : ∀ ρ', ρ' = ρ → (f <$> c.eval ρ') = rhs) :
    (f <$> c.eval ρ) = rhs := h ρ rfl

private theorem vSend_preserve_h_only [Inhabited E] {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {γV σV ssV rsV HS : Type} (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {HPre HMid HPost : HS → Prop} (ctx : Ctx γV T σV ssV rsV M E) (P : Party)
    (s : VP γV T σV ssV rsV) (m : M) (pair : Option (M × M)) (r : Option CCoins) (h : HS)
    (hPre : HPre h) (hMid0 : HPre h → HMid h) (hMidPost : ∀ {h1}, HMid h1 → HPost h1)
    (hStart : ∀ t0 γ0 σ0 r0 res, HPre h →
      res ∈ support ((hk.startSend ctx P t0 γ0 σ0 r0).run h) → HMid res.2)
    (hFs : ∀ {h1} t1 v hHdr m' pair' res, HMid h1 →
      res ∈ support ((hk.fsSend ctx P t1 v hHdr m' pair').run h1) → HPost res.2) :
    ∀ res ∈ support ((vSend hk ctx P s m pair r).run h), HPost res.2 := by
  intro ⟨vsRes, h'⟩ hmem
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hStep1 : HMid h₁ := by
    unfold vSendStep1 at hmem1
    by_cases hs : s.id.sendsIn (s.tcur + 1) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmem1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem1
      obtain ⟨⟨ssRes, h₁'⟩, hss, hmem1⟩ := hmem1
      have hM := hStart (s.tcur + 1) s.γ s.root r (ssRes, h₁') hPre hss
      rcases ssRes with _ | ⟨_, _, _, _⟩ <;> (obtain rfl := mem_support_run_pure hmem1; exact hM)
    · obtain rfl := mem_support_run_pure hmem1; exact hMid0 hPre
  rcases s₁? with _ | s₁
  · obtain rfl := mem_support_run_pure hmem2; exact hMidPost hStep1
  · rcases hvS1 : s₁.vS with _ | v <;> simp only [hvS1] at hmem2
    · obtain rfl := mem_support_run_pure hmem2; exact hMidPost hStep1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem2
      obtain ⟨⟨fsRes, h₂⟩, hfs, hmem2⟩ := hmem2
      have hP := hFs s₁.tcur v (s₁.tcur, s₁.curCkaMsg) m pair (fsRes, h₂) hStep1 hfs
      rcases fsRes with _ | ⟨_, _⟩ <;> (obtain rfl := mem_support_run_pure hmem2; exact hP)

private theorem vRecv_preserve_h_only {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {γV σV ssV rsV HS : Type} (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {HPre HMid HPost : HS → Prop} (ctx : Ctx γV T σV ssV rsV M E) (P : Party)
    (s : VP γV T σV ssV rsV) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS)
    (hPre : HPre h) (hMid0 : HPre h → HMid h) (hMidPost : ∀ {h1}, HMid h1 → HPost h1)
    (hStart : ∀ t0 γ0 σ0 Tn res, HPre h →
      res ∈ support ((hk.startRecv ctx P t0 γ0 σ0 Tn).run h) → HMid res.2)
    (hFs : ∀ {h1} t1 v hHdr e rec' res, HMid h1 →
      res ∈ support ((hk.fsRecv ctx P t1 v hHdr e rec').run h1) → HPost res.2) :
    ∀ res ∈ support ((vRecv hk ctx P s c rec).run h), HPost res.2 := by
  intro ⟨vrRes, h'⟩ hmem; rw [vRecv_eq_bind] at hmem
  by_cases h1 : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true <;>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hmem
  · obtain rfl := mem_support_run_pure hmem; exact hMidPost (hMid0 hPre)
  · rw [StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
    have hStep1 : HMid h₁ := by
      unfold vRecvStep1 at hmem1
      by_cases h2 : c.1.1 = s.tcur + 1 <;> simp only [h2, ↓reduceIte] at hmem1
      · rcases hTn : c.1.2 with _ | Tn <;> simp only [hTn] at hmem1
        · obtain rfl := mem_support_run_pure hmem1; exact hMid0 hPre
        · rw [StateT.run_bind, mem_support_bind_iff] at hmem1
          obtain ⟨⟨srRes, h₁'⟩, hsr, hmem1⟩ := hmem1
          have hM := hStart (s.tcur + 1) s.γ s.root Tn (srRes, h₁') hPre hsr
          rcases srRes with _ | _ | ⟨_, _, _⟩ <;>
            (obtain rfl := mem_support_run_pure hmem1; exact hM)
      · obtain rfl := mem_support_run_pure hmem1; exact hMid0 hPre
    rcases s₁? with _ | _ | s₁
    · obtain rfl := mem_support_run_pure hmem2; exact hMidPost hStep1
    · obtain rfl := mem_support_run_pure hmem2; exact hMidPost hStep1
    · rcases hvR1 : s₁.vR c.1.1 with _ | v <;> simp only [hvR1] at hmem2
      · obtain rfl := mem_support_run_pure hmem2; exact hMidPost hStep1
      · rw [StateT.run_bind, mem_support_bind_iff] at hmem2
        obtain ⟨⟨frRes, h₂⟩, hfr, hmem2⟩ := hmem2
        have hP := hFs c.1.1 v c.1 c.2 rec (frRes, h₂) hStep1 hfr
        rcases frRes with _ | _ | ⟨_, _, _⟩ <;>
          (obtain rfl := mem_support_run_pure hmem2; exact hP)

section SchemeFixed

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
  (L B Δcka qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)

local notation "mbHk" => hooksFSMultiBucketAuth L cka prng fs Δcka qep gMain tL par la
local notation "mbProg" => ckas! redFSAuthMultiBucketProg L B Δcka qep fs.maxSkip gMain la tL par

private theorem commitE_fsMultiBucketAuth_eq
    (s : GameState MBVP M (Header T × E)) (P : Party) (old new : MBVP) (pos : Pos) (es : MBES) :
    (commitE mbHk s P old new pos).run es =
      pure (some { s.accept P new pos with st := Function.update (s.accept P new pos).st P new },
        es) := by
  unfold commitE; simp only [pure_bind, run_liftH_bind, hooksFSMultiBucketAuth, StateT.run_pure]

private theorem implFSMultiBucketAuth_step (B_q : ℕ) {m : ℕ} (maxSkip : ℕ)
    (es : MBES) (winEp : Option ℕ) (q_sm : (SMQ).Domain)
    (hInv : SMEngineInv L B_q (m + 1) es.g) (hPre : FSMultiBucketStepBounded B_q (m + 1) es.h) :
    ∀ res ∈ support ((implFSMultiBucketAuth mbHk Δcka qep maxSkip gMain tL (.inr q_sm)).run (es, winEp)),
      FSMultiBucketStepBounded B_q m res.2.1.h ∧ SMEngineInv L B_q m res.2.1.g := by
  have hm1B : m + 1 ≤ B_q := by have := hInv.leaks_le; omega
  have hPost0 := hPre.mono (Nat.le_succ m); have hInvQ := hInv.mono (Nat.le_succ m)
  let HMid : MBSt → Prop := fun h =>
    (∀ t, (h.fTable t).length + m ≤ B_q + 1) ∧ (∀ t, (h.sessions t).length + m ≤ B_q + 1) ∧
    ∀ idx bk, h.book idx = some bk → bk.fsTrans.length + (m + 1) ≤ B_q
  let hk := mbHk; let cfg := bucketAuthCfg (M := M) Δcka tL
  have hMid0 : FSMultiBucketStepBounded B_q (m + 1) es.h → HMid es.h := fun hp =>
    ⟨fun t => by have := hp.1 t; omega, fun t => by have := hp.2.1 t; omega, hp.2.2⟩
  have hMidPost : ∀ {h1}, HMid h1 → FSMultiBucketStepBounded B_q m h1 := fun hm =>
    ⟨hm.1, hm.2.1, fun idx bk hbk => by have := hm.2.2 idx bk hbk; omega⟩
  have hvSend : ∀ ctx P s msg pair r res,
      res ∈ support ((vSend hk ctx P s msg pair r).run es.h) →
      FSMultiBucketStepBounded B_q m res.2 := fun ctx P s msg pair r =>
    vSend_preserve_h_only hk ctx P s msg pair r es.h hPre hMid0 hMidPost
      (fun t0 γ0 σ0 r0 res' hp hss => by
        have hP := hooksFSMultiBucketAuth_startSend_preserve L cka prng fs Δcka qep gMain
          tL par la ctx P t0 γ0 σ0 r0 es.h res' hss
        exact ⟨fun t' => by have := hp.1 t'; have := hP.1 t'; omega,
          fun t' => by have := hp.2.1 t'; have := hP.2.1 t'; omega, by rw [hP.2.2]; exact hp.2.2⟩)
      (fun {h1} t1 v hHdr m' pair' res' hm hfs => by
        have hP := hooksFSMultiBucketAuth_fsSend_preserve L cka prng fs Δcka qep gMain
          tL par la ctx P t1 v hHdr m' pair' h1 res' hfs
        exact ⟨by rw [hP.1]; exact hm.1, by rw [hP.2.1]; exact hm.2.1,
          fsBookStep_apply hm1B hm.2.2 hP.2.2⟩)
  have hvRecv : ∀ ctx P s c rec res,
      res ∈ support ((vRecv hk ctx P s c rec).run es.h) →
      FSMultiBucketStepBounded B_q m res.2 := fun ctx P s c rec =>
    vRecv_preserve_h_only hk ctx P s c rec es.h hPre hMid0 hMidPost
      (fun t0 γ0 σ0 Tn res' hp hsr => by
        have hP := hooksFSMultiBucketAuth_startRecv_preserve L cka prng fs Δcka qep gMain
          tL par la ctx P t0 γ0 σ0 Tn es.h res' hsr
        exact ⟨fun t' => by have := hp.1 t'; have := hP.1 t'; omega,
          fun t' => by have := hp.2.1 t'; have := hP.2.1 t'; omega, by rw [hP.2.2]; exact hp.2.2⟩)
      (fun {h1} t1 v hHdr e rec' res' hm hfr => by
        have hP := hooksFSMultiBucketAuth_fsRecv_preserve L cka prng fs Δcka qep gMain
          tL par la ctx P t1 v hHdr e rec' h1 res' hfr
        exact ⟨by rw [hP.1]; exact hm.1, by rw [hP.2.1]; exact hm.2.1,
          fsBookStep_apply hm1B hm.2.2 (fsBookStep_mono (Nat.zero_le 1) hP.2.2)⟩)
  intro ⟨out, es', winEp'⟩ hmem
  rcases q_sm with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P <;>
    simp only [implFSMultiBucketAuth, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind] at hmem
  · by_cases hab : (es.abort || es.g.win) <;> simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_run_pure hmem); exact ⟨hPost0, hInvQ⟩
    · rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁ <;> simp only [hep] at hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_run_pure hmem); exact ⟨hPost0, hInvQ⟩
      · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vsRes, h'⟩, hvs, hmem⟩ := hmem
        have hPres := hvSend s₁ P (s₁.st P) msg none r (vsRes, h') hvs
        rcases vsRes with _ | ⟨st', ct⟩ <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
             support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem;
           rcases hmem with ⟨_, rfl, rfl⟩)
        · exact ⟨hPres, hInvQ⟩
        · exact ⟨hPres, hInv.epMgmt_record hep st' _ false⟩
  · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, rfl⟩; exact ⟨hPost0, hInvQ⟩
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨out', es1⟩, hmemD, _, hEs, _⟩ := hmem; rw [hEs]
    refine ⟨?_, deliverE_inv hk cfg es (P, c) hInv (out', es1) hmemD⟩
    unfold deliverE abortE at hmemD; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmemD
    by_cases hab : (es.abort || es.g.win) <;> simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmemD
    · obtain rfl := mem_support_run_pure hmemD; exact hPost0
    · rcases htr : es.g.inTransit P.other c with _ | r <;> simp only [htr] at hmemD
      · obtain rfl := mem_support_run_pure hmemD; exact hPost0
      · simp only [run_liftH_bind, mem_support_bind_iff] at hmemD
        obtain ⟨⟨vrRes, h'⟩, hvr, hmemD⟩ := hmemD
        have hPres := hvRecv es.g P (es.g.st P) c (some r) (vrRes, h') hvr
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
        · obtain rfl := mem_support_run_mod hmemD; exact hPres
        · by_cases hmust : ((bucketAuthCfg (M := M) Δcka tL).deliverWin && es.g.mustBeCorrect maxSkip P r) <;>
            simp only [hmust, Bool.false_eq_true, ↓reduceIte] at hmemD
          · obtain rfl := mem_support_run_mod hmemD; exact hPres
          · obtain rfl := mem_support_run_pure hmemD; exact hPres
        · simp only [StateT.run_bind, commitE_fsMultiBucketAuth_eq, StateT.run_modify,
            StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmemD
          rcases hmemD with ⟨_, rfl⟩; exact hPres
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨out', es1⟩, hmemI, _, hEs, _⟩ := hmem; rw [hEs]
    refine ⟨?_, injectE_inv hk cfg es (P, c) hInv (out', es1) hmemI⟩
    unfold injectE abortE at hmemI; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmemI
    by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome ||
        !(es.g.safeInj (2 + Δcka))) <;> simp only [href, Bool.false_eq_true, ↓reduceIte] at hmemI
    · obtain rfl := mem_support_run_pure hmemI; exact hPost0
    · simp only [run_liftH_bind, mem_support_bind_iff] at hmemI
      obtain ⟨⟨vrRes, h'⟩, hvr, hmemI⟩ := hmemI
      have hPres := hvRecv es.g P (es.g.st P) c none (vrRes, h') hvr
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · obtain rfl := mem_support_run_mod hmemI; exact hPres
      · obtain rfl := mem_support_run_pure hmemI; exact hPres
      · by_cases hqep : qep + 1 < t' <;> simp only [hqep, ↓reduceIte] at hmemI
        · obtain rfl := mem_support_run_pure hmemI; exact hPres
        · by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ <;>
            simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmemI
          · simp only [StateT.run_bind, commitE_fsMultiBucketAuth_eq, StateT.run_modify,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmemI
            rcases hmemI with ⟨_, rfl⟩; exact hPres
          · by_cases hf : (bucketAuthCfg (M := M) Δcka tL).injectFull t' <;>
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hmemI
            · obtain rfl := mem_support_run_mod hmemI; exact hPres
            · obtain rfl := mem_support_run_pure hmemI; exact hPres
  · by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P)) <;>
      simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_run_pure hmem); exact ⟨hPost0, hInvQ⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, hrev, hmem⟩ := hmem
      have hP := hooksFSMultiBucketAuth_reveal_preserve L cka prng fs Δcka qep gMain
        tL par la es.g P (es.g.st P) es.h (revRes, h') hrev
      have hPres : FSMultiBucketStepBounded B_q m h' :=
        ⟨by rw [hP.1]; exact hPost0.1, by rw [hP.2.1]; exact hPost0.2.1,
         fsBookStep_apply hm1B hPre.2.2 (fsBookStep_mono (Nat.zero_le 1) hP.2.2)⟩
      rcases revRes with _ | stOut <;>
        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
           support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem;
         rcases hmem with ⟨_, rfl, rfl⟩)
      · exact ⟨hPres, hInvQ⟩
      · exact ⟨hPres, hInv.afterCorr P⟩

private theorem rdec_mbHandle_eval (maxSkip : ℕ) (hOps : OpsAgree cka prng fs B)
    (hHk : HooksCAgrees hsMBEnc (FSMultiBucketHBounded L)
      (HBoundedPost := FSMultiBucketHBoundedPost L) (VROk := fun _ => True)
      (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) mbHk)
    (es : MBES) (winEp : Option ℕ) (q : (SMQ).Domain)
    (hHB : FSMultiBucketHBounded L es.h) (hBound : SMStateBoundedEngine L es.g) :
    ((fun p => ((SMCodec).rdec q p.1, p.2)) <$>
      (ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par).handle.eval
        (.cons (esEnc vpMEnc hsMBEnc es, winEp) (.cons ((SMCodec).qenc q) .nil))) =
      Prod.map id (Prod.map (esEnc vpMEnc hsMBEnc) id) <$>
        (implFSMultiBucketAuth mbHk Δcka qep maxSkip gMain tL (.inr q)).run (es, winEp) := by
  let C := SMCodec
  let hkC := ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la
  let hk := mbHk
  let cfgC := cka! bucketAuthCfgEC Δcka tL
  let cfg := bucketAuthCfg (M := M) Δcka tL
  have hCfg := cka! bucketAuthCfgEC_agrees Δcka tL
  dsimp only [redFSAuthMultiBucketProg]
  set ρ₀ := Env.cons (t := @fsMultiBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E)
    (esEnc vpMEnc hsMBEnc es, winEp) (.cons (C.qenc q) .nil)
  rw [eval_bind_ret]
  erw [show (Expr.pair (.fst (Expr.v0 (O := OO))) (.pair (.snd .v0) .v1)).eval ρ₀ =
      (esEnc vpMEnc hsMBEnc es, winEp, C.qenc q) from rfl]
  set ρ_top := Env.cons (t := .prod _ (.prod (.opt .nat) C.Q))
    (esEnc vpMEnc hsMBEnc es, winEp, C.qenc q) ρ₀
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P <;>
    simp only [implFSMultiBucketAuth, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
      pure_bind, bind_assoc]
  · rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl]
    refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_bind_ret]
    rw [show (Expr.v0 (O := OO)).eval ρ₁ = (partyEnc P, m, r) by subst hρ₁; rfl]
    set ρ₂ := Env.cons (t := .prod .bool (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins))))
      (partyEnc P, m, r) ρ₁
    change _ <$> (Comp.ite _ _ _).eval ρ₂ = _; rw [eval_ite]
    rw [show (orE (esAbort (.fst (Expr.v5 (O := OO)))) (cGsWin (esG (.fst .v5)))).eval ρ₂ =
        (es.abort || es.g.win) by
      subst hρ₁; simp [ρ₂, ρ_top, orE_eval, esAbort, cGsWin, esG, esEnc, cGsEnc,
        Expr.eval, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]]
    by_cases hab : (es.abort || es.g.win) <;> simp only [hab, Bool.false_eq_true, ↓reduceIte]
    · subst hρ₁
      simp [C, ρ₂, ρ_top, ρ₀, Comp.eval, StateT.run_pure, map_pure, Prod.map,
        Expr.eval, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]
    · rw [eval_caseOpt]
      have hIsSome : (isSomeE (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₂ = r.isSome := by
        cases r <;> rfl
      have hEp := cEpMgmtE_eval vpMEnc (O' := OO) (2 + Δcka) qep
        (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0)))
        ρ₂ es.g P (by subst hρ₁; rfl) (by subst hρ₁; rfl)
      rw [hIsSome] at hEp; rw [hEp]; clear hEp hIsSome
      rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
      · subst hρ₁
        simp [C, ρ₂, ρ_top, ρ₀, Comp.eval, StateT.run_pure, map_pure, Prod.map,
          Expr.eval, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]
      · simp only [Option.map_some]
        set ρ₃ := Env.cons (t := cGsTy (@fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E))
          (cGsEnc vpMEnc s₁) ρ₂
        change _ <$> (Comp.bind (vSendC _ _ _ _ _ _ _ _) _).eval ρ₃ = _; rw [eval_bind]
        have hStP := pGet_eval (cGsSt (Expr.v0 (O := OO))) (.fst .v1) ρ₃
          (fun Q => vpMEnc (s₁.st Q)) P rfl rfl
        have hVSend := vSendC_eval hOps.hDefaultE hsMBEnc (FSMultiBucketHBounded L) hkC hk hHk
          (esH (.fst .v6)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1))
          (.fst (.snd .v1)) .none (.snd (.snd .v1))
          ρ₃ es.h s₁ P (s₁.st P) m none r hHB (by subst hρ₁; rfl) rfl rfl hStP rfl rfl rfl
        rw [hVSend, bind_map_left, StateT.run_bind, StateT.run_lift, bind_assoc, map_bind, map_bind]
        refine bind_congr fun ⟨vsRes, h'⟩ => ?_
        rcases vsRes with _ | ⟨st', ct⟩
        · dsimp only [Prod.map, Option.map_none, id_eq]; rw [eval_caseOpt_none rfl]; subst hρ₁
          simp [C, ρ₃, ρ₂, ρ_top, ρ₀, Comp.eval, StateT.run_set, pure_bind, map_pure, Prod.map,
            esMk, esG, esEnc, Expr.eval, Expr.v0, Expr.v7, Env.get_cons_zero, Env.get_cons_succ]
        · dsimp only [Prod.map, Option.map_some, id_eq]; rw [eval_caseOpt_some rfl]
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
          let mVpTy := @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E
          let mbHsTy := @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
          let hdrCtTy := ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
          set ρ₄ := Env.cons (t := .prod mVpTy hdrCtTy) (vpMEnc st', ct)
            (Env.cons (t := .prod (.opt (.prod mVpTy hdrCtTy)) mbHsTy)
              (some (vpMEnc st', ct), hsMBEnc h') ρ₃)
          change _ <$> (Comp.ret _).eval ρ₄ = _
          have hEp4 := pGet_eval (cGsEpoch (Expr.v2 (O := OO))) (.fst .v3) ρ₄ s₁.epoch P rfl rfl
          have hIdx4 := pGet_eval (cGsIdx (Expr.v2 (O := OO))) (.fst .v3) ρ₄ s₁.idx P rfl rfl
          have hRecord := cRecordE_eval vpMEnc (O' := OO) L (2 + Δcka)
            (Expr.v2 (O := OO)) (.fst .v3) (.fst .v0)
            (.pair (.pair (.fst .v3)
              (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
              (.pair (.fst (.snd .v3)) (.snd .v0)))
            (.bool false) ρ₄ s₁ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
            ((epMgmt_lists_eq hep).2.2.1 ▸ hBound.comp_le) rfl rfl rfl
            (by simp only [Expr.eval, hEp4, hIdx4]; rfl)
          simp only [eval_ret, esMk, pair_eval, hRecord]; subst hρ₁
          simp [C, ρ₄, ρ₃, ρ₂, ρ_top, ρ₀, esAbort, esEnc, map_pure, Prod.map,
            Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
  · rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl]
    refine with_comp_env fun ρ₁ hρ₁ => ?_; subst hρ₁
    simp [C, ρ_top, ρ₀, Comp.eval, map_pure, Prod.map, Expr.eval, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
  · rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl]
    refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_bind]
    have hDel := deliverEC_eval hsMBEnc (FSMultiBucketHBounded L) hkC hk hHk
      L maxSkip cfgC cfg hCfg hOps.heqT hOps.heqM hOps.heqE (.fst .v3) .v0 ρ₁ es P c hHB hBound
      (fun _ _ _ => trivial) (by subst hρ₁; rfl) (by subst hρ₁; rfl)
    rw [hDel, bind_map_left, map_bind, map_bind]
    refine bind_congr fun ⟨out, es'⟩ => ?_; subst hρ₁
    rcases out with _ | (_ | m') <;>
      simp [C, ρ_top, ρ₀, smRrDec, smRrEnc, map_pure,
        Comp.eval, Prod.map, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
  · rw [eval_caseSum_inl rfl, eval_caseSum_inr rfl]
    refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_bind]
    have hInj := injectEC_eval hsMBEnc (FSMultiBucketHBounded L) hkC hk hHk
      L (2 + Δcka) qep cfgC cfg hCfg hOps.heqT hOps.heqE (.fst .v2) .v0 ρ₁ es P c hHB hBound
      (fun _ _ _ => trivial) (by subst hρ₁; rfl) (by subst hρ₁; rfl)
    rw [hInj, bind_map_left, map_bind, map_bind]
    refine bind_congr fun ⟨out, es'⟩ => with_comp_env fun ρ₂ hρ₂ => ?_
    have hStP := pGet_eval (cGsSt (esG (.fst (Expr.v3 (O := OO))))) (.fst .v1) ρ₂
      (fun Q => vpMEnc (es.g.st Q)) P (by subst hρ₂; subst hρ₁; rfl) (by subst hρ₂; subst hρ₁; rfl)
    set honExpr := cka! isHonestHdrMultiBucketE (esH (.fst .v3)) (.fst (.snd .v1))
      with hHonDef
    set tcurExpr := vpTcurNat (pGet (cGsSt (esG (.fst (Expr.v3 (O := OO))))) (.fst .v1)) with hTcurDef
    have hHon : honExpr.eval ρ₂ = isHonestHdrMultiBucket es.h c.1 := by
      have hH := cka! isHonestHdrMultiBucketE_eval hOps.heqT
        (esH (.fst .v3)) (.fst (.snd .v1)) ρ₂ es.h
        (by simp [hρ₂, hρ₁, ρ_top, esH, esEnc, Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ])
      rw [show (Expr.fst (.snd (Expr.v1 (O := OO)))).eval ρ₂ = c.1 by
        simp [hρ₂, hρ₁, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]] at hH
      exact hH
    have hTcur : tcurExpr.eval ρ₂ = (es.g.st P).tcur := by
      simp [hTcurDef, vpTcurNat, hStP, vpTblEnc, vpEnc, Expr.eval]
    simp only [eval_ret, orE_eval, Expr.eval, hTcur, hHon]
    clear hStP hHon hTcur hHonDef hTcurDef honExpr tcurExpr; subst hρ₂; subst hρ₁
    rcases out with _ | (_ | m') <;>
      simp [C, ρ_top, ρ₀, smRrDec, smRrEnc, map_pure,
        cGsWin, esG, esEnc, cGsEnc, Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
        Env.get_cons_zero, Env.get_cons_succ]
  · rw [eval_caseSum_inr rfl]
    refine with_comp_env fun ρ₁ hρ₁ => ?_; rw [eval_ite]
    have hCorrOk := cCorrAllowedE_eval (vpEncFn := vpMEnc) (O' := OO) L (esG (.fst .v1)) .v0 ρ₁
      es.g P hBound.trans_le hBound.chall_le hBound.comp_le (by subst hρ₁; rfl) (by subst hρ₁; rfl)
    rw [show (orE (esAbort (.fst (Expr.v1 (O := OO))))
        (orE (cGsWin (esG (.fst .v1))) (.not (cCorrAllowedE L (esG (.fst .v1)) .v0)))).eval ρ₁ =
        (es.abort || es.g.win || !(es.g.corrAllowed P)) by
      simp only [orE_eval, not_eval, hCorrOk]; subst hρ₁
      simp [ρ_top, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v1, Bool.or_assoc]]
    by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P)) <;>
      simp only [href, Bool.false_eq_true, ↓reduceIte]
    · subst hρ₁
      simp [C, ρ_top, ρ₀, Comp.eval, StateT.run_pure, map_pure, Prod.map,
        Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    · rw [eval_bind]
      have hStP := pGet_eval (cGsSt (esG (.fst (Expr.v1 (O := OO))))) .v0 ρ₁
        (fun Q => vpMEnc (es.g.st Q)) P (by subst hρ₁; rfl) (by subst hρ₁; rfl)
      have hRev := hHk.reveal_eval (esH (.fst .v1)) (esG (.fst .v1)) .v0
        (pGet (cGsSt (esG (.fst .v1))) .v0) ρ₁ es.h es.g P (es.g.st P) hHB
        (by subst hρ₁; rfl) (by subst hρ₁; rfl) (by subst hρ₁; rfl) hStP
      dsimp only [hkC, hooksFSMultiBucketAuthC] at hRev
      rw [hRev, bind_map_left, StateT.run_bind, StateT.run_lift, bind_assoc, map_bind, map_bind]
      refine bind_congr fun ⟨revRes, h'⟩ => ?_
      rcases revRes with _ | stOut
      · dsimp only [Prod.map, Option.map_none, id_eq]; rw [eval_caseOpt_none rfl]; subst hρ₁
        simp [C, ρ_top, ρ₀, Comp.eval, StateT.run_set, pure_bind, map_pure, Prod.map,
          esMk, esG, esEnc, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
      · dsimp only [Prod.map, Option.map_some, id_eq]; rw [eval_caseOpt_some rfl]
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
        let mbHsTy := @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
        let psTy := ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
        set ρ₂ := Env.cons (t := psTy) (ckaPsEnc stOut)
          (Env.cons (t := .prod (.opt psTy) mbHsTy) (some (ckaPsEnc stOut), hsMBEnc h') ρ₁)
        change _ <$> (Comp.ret _).eval ρ₂ = _
        have hAfter := cAfterCorrE_eval (vpEncFn := vpMEnc) (O' := OO) L
          (esG (.fst .v3)) .v2 ρ₂ es.g P hBound.trans_le hBound.comp_u
          (by subst hρ₁; rfl) (by subst hρ₁; rfl)
        simp only [eval_ret, esMk, pair_eval, hAfter]; subst hρ₁
        simp [C, ρ₂, ρ_top, ρ₀, ckaPsDec, ckaPsEnc, esAbort, esEnc, map_pure,
          Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]

private theorem simulateQ_implFSMultiBucketAuth_eval (B_q : ℕ) (hB1 : B_q + 1 ≤ L)
    (hOps : OpsAgree cka prng fs B) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + SMQ) α} {qAdv : ℕ},
      oa.IsQueryBoundP (isGameQuery (G := SMQ)) qAdv →
      ∀ (es : MBES) (winEp : Option ℕ),
        FSMultiBucketStepBounded B_q qAdv es.h → SMEngineInv L B_q qAdv es.g →
        (simulateQ (handlerImpl (C := SMCodec) (mbProg).handle) oa).run
            (esEnc vpMEnc hsMBEnc es, winEp) =
          (Prod.map id (Prod.map (esEnc vpMEnc hsMBEnc) id) <$>
            (simulateQ (implFSMultiBucketAuth mbHk Δcka qep fs.maxSkip gMain tL) oa).run (es, winEp)) ∧
        ∀ res ∈ support ((simulateQ (implFSMultiBucketAuth mbHk
            Δcka qep fs.maxSkip gMain tL) oa).run (es, winEp)),
          SMEngineInv L B_q 0 res.2.1.g := by
  have hHk := ckas! hooksFSMultiBucketAuthC_agrees cka prng fs L B Δcka qep gMain tL par la hOps
  let hk := mbHk; let C := SMCodec
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro qAdv _ es winEp _ hInv
    refine ⟨by simp only [simulateQ_pure, StateT.run_pure, Prod.map, map_pure]; rfl,
      fun res hmem => by
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact hInv.mono (Nat.zero_le qAdv)⟩
  | query_bind q mx ih =>
    intro qAdv hq es winEp hHB hInv
    rw [isQueryBoundP_query_bind_iff] at hq
    erw [run_simulateQ_query_bind, run_simulateQ_query_bind, map_bind]
    cases q with
    | inl n =>
      have hCoinL :
          ((handlerImpl (C := C) (mbProg).handle) (.inl n)).run (esEnc vpMEnc hsMBEnc es, winEp) =
          (fun u => (u, (esEnc vpMEnc hsMBEnc es, winEp))) <$>
            query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n) := by
        dsimp only [handlerImpl, redFSAuthMultiBucketProg, fsaeadMultiBucketIface]
        simp [StateT.run_lift, map_eq_bind_pure_comp]
      have hCoinR :
          (implFSMultiBucketAuth hk Δcka qep fs.maxSkip gMain tL (.inl n)).run (es, winEp) =
          (fun u => (u, (es, winEp))) <$>
            query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n) := by
        simp [implFSMultiBucketAuth, StateT.run_lift, map_eq_bind_pure_comp]
      erw [hCoinL, hCoinR, bind_map_left, bind_map_left]
      refine ⟨bind_congr fun u => (ih u (hq.2 u) es winEp hHB hInv).1, fun res hmem => ?_⟩
      rw [bind_map_left, mem_support_bind_iff] at hmem; obtain ⟨u, _, hmem⟩ := hmem
      exact (ih u (hq.2 u) es winEp hHB hInv).2 res hmem
    | inr t =>
      have hpos : 0 < qAdv := hq.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by omega⟩
      have hqm : ∀ u, (mx u).IsQueryBoundP (isGameQuery (G := SMQ)) m :=
        fun u => by simpa [isGameQuery] using hq.2 u
      have hStepEval := ckas! rdec_mbHandle_eval cka prng fs L B Δcka qep gMain la tL par fs.maxSkip
        hOps hHk es winEp t (hHB.toHBounded hB1) hInv.toBoundedEngine
      have hStep :
          ((handlerImpl (C := C) (mbProg).handle) (.inr t)).run (esEnc vpMEnc hsMBEnc es, winEp) =
          Prod.map id (Prod.map (esEnc vpMEnc hsMBEnc) id) <$>
            (implFSMultiBucketAuth hk Δcka qep fs.maxSkip gMain tL (.inr t)).run (es, winEp) := by
        have hLHS :
            ((handlerImpl (C := C) (mbProg).handle) (.inr t)).run (esEnc vpMEnc hsMBEnc es, winEp) =
            ((fun p => (C.rdec t p.1, p.2)) <$>
              (mbProg).handle.eval
                (.cons (esEnc vpMEnc hsMBEnc es, winEp) (.cons (C.qenc t) .nil))) := by
          dsimp only [handlerImpl, StateT.run, StateT.mk]
          simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
        exact hLHS.trans hStepEval
      erw [hStep, bind_map_left]
      refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es₁, winEp₁⟩ hmem => ?_, ?_⟩
      · have hSt := implFSMultiBucketAuth_step cka prng fs L Δcka qep gMain la tL par B_q fs.maxSkip
          es winEp t hInv hHB (u, es₁, winEp₁) hmem
        exact (ih u (hqm u) es₁ winEp₁ hSt.1 hSt.2).1
      · intro res hmem; rw [mem_support_bind_iff] at hmem
        obtain ⟨⟨u, es₁, winEp₁⟩, hmem₁, hmem₂⟩ := hmem
        have hSt := implFSMultiBucketAuth_step cka prng fs L Δcka qep gMain la tL par B_q fs.maxSkip
          es winEp t hInv hHB (u, es₁, winEp₁) hmem₁
        exact (ih u (hqm u) es₁ winEp₁ hSt.1 hSt.2).2 res hmem₂

private def initFSMultiBucketAuthRaw (lam : I) (b : Bool) :
    TComp (FSMultiSpec SS RS T M E) MBES := do
  let kr ← sampleT KR; let kc ← sampleT KC
  let ((σ, kVal, sid), h₁) ←
    (rootFSMultiBucketAuth (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
      prng Δcka qep tL par 0 false lam (prng.init kr)).run {}
  let (optIdx, h₂) := if gMain then regSessOptMultiBucket L true tL 0 sid h₁ else (none, h₁)
  let ssv0 : SS ⊕ ℕ := match optIdx with | none => .inl (fs.initSender kVal) | some sIdx => .inr sIdx
  let rsv0 : RS ⊕ ℕ := match optIdx with | none => .inl (fs.initReceiver kVal) | some sIdx => .inr sIdx
  let pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ ssv0 rsv0
  return { g := { st := fun | .A => pAB.1 | .B => pAB.2, b := b }, h := h₂, abort := false }

private theorem initFSMultiBucketAuthEStateC_eval (hOps : OpsAgree cka prng fs B)
    {Γ'} (bE : Expr OO Γ' .bool) (ρ : Env Γ') :
    (ckas! initFSMultiBucketAuthEStateC L Δcka qep gMain tL par bE).eval ρ =
      esEnc vpMEnc hsMBEnc <$>
        initFSMultiBucketAuthRaw cka prng fs L Δcka qep gMain tL par lam (bE.eval ρ) := by
  let mbHsTy := @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
  unfold initFSMultiBucketAuthEStateC initFSMultiBucketAuthRaw; rw [eval_bind_ret]
  set b := bE.eval ρ; set ρ₁ := Env.cons (t := (.bool : Ty SP)) b ρ
  rw [eval_bind, show (@Comp.sample _ _ _ OO IIM _ CKASamp.kr .unit).eval ρ₁ =
      (sampleT KR : TComp _ KR) from ckas! sample_mbIface_eval .kr ρ₁ hOps.hSampKR, map_bind]
  refine bind_congr fun kr => ?_
  set ρ₂ := Env.cons (t := (.base .kr : Ty SP)) kr ρ₁
  rw [eval_bind, show (@Comp.sample _ _ _ OO IIM _ CKASamp.kc .unit).eval ρ₂ =
      (sampleT KC : TComp _ KC) from ckas! sample_mbIface_eval .kc ρ₂ hOps.hSampKC, map_bind]
  refine bind_congr fun kc => ?_
  set ρ₃ := Env.cons (t := (.base .kc : Ty SP)) kc ρ₂
  have hRoot := ckas! rootFSMultiBucketAuthC_eval prng hOps.hPrngUp hOps.heqI hOps.hSampI hOps.hSampK
    L Δcka qep tL par mbHsEmptyE (.nat 0) (.bool false)
    (Expr.op (O := OO) CKAOp.lamI .unit) (Expr.op (O := OO) CKAOp.prngInit .v1)
    ρ₃ ({} : FSMultiBucketAuthState T RSt K I E) rfl (Nat.zero_le L)
  rw [show (Expr.op (O := OO) CKAOp.prngInit .v1).eval ρ₃ = prng.init kr by
    simp [ρ₃, ρ₂, prngOps, ckaOps, hOps.hPrngInit, Expr.eval, Expr.v1]] at hRoot
  rw [eval_bind, hRoot.1, bind_map_left, map_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨σ, kVal, sid⟩, h₁⟩ hmemR => ?_
  dsimp only
  have hSesL₁ : (h₁.sessions 0).length ≤ L := by
    have hS := (hRoot.2 ((σ, kVal, sid), h₁) hmemR).2.1
    dsimp only at hS; rw [hS]; exact Nat.zero_le L
  set ρ₄ := Env.cons
    (t := .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) mbHsTy)
    ((σ, (kVal, sid)), hsMBEnc h₁) ρ₃
  set regPE : Expr OO _ (.prod (.opt .nat) mbHsTy) :=
    if gMain then cka! regSessOptMultiBucketE L true tL (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
    else .pair .none (.snd .v0)
  set regRes := if gMain then regSessOptMultiBucket L true tL 0 sid h₁ else (none, h₁)
  let optIdx := regRes.1; let h₂ := regRes.2
  let ssv0 : SS ⊕ ℕ := match optIdx with | none => .inl (fs.initSender kVal) | some sIdx => .inr sIdx
  let rsv0 : RS ⊕ ℕ := match optIdx with | none => .inl (fs.initReceiver kVal) | some sIdx => .inr sIdx
  have hReg : regPE.eval ρ₄ = (optIdx, hsMBEnc h₂) := by
    cases gMain
    · rfl
    · simp only [regPE, regRes, optIdx, h₂, ↓reduceIte]
      exact (cka! regSessOptMultiBucketE_eval_pair hOps.heqI L true tL
        (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0))) ρ₄ h₁ rfl hSesL₁).1
  change (Comp.ret _).eval ρ₄ = _; rw [eval_ret]
  set optIdxE : Expr OO _ (.opt .nat) := .fst regPE
  set ssv0E : Expr OO _ (.sum (.base .ss) .nat) :=
    .caseOpt optIdxE (.inl (Expr.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)
  set rsv0E : Expr OO _ (.sum (.base .rs) .nat) :=
    .caseOpt optIdxE (.inl (Expr.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0)
  set pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ ssv0 rsv0
  have hOptIdxE : optIdxE.eval ρ₄ = optIdx := by simp [optIdxE, hReg, Expr.eval]
  have hSsv0E : ssv0E.eval ρ₄ = ssv0 := by
    simp only [ssv0E, ssv0, Expr.eval, hOptIdxE, optIdx]; generalize regRes.1 = oi
    cases oi <;> simp [ρ₄, prngOps, ckaOps, hOps.hFsInitS, Expr.eval, Expr.v0, Env.get_cons_zero]
  have hRsv0E : rsv0E.eval ρ₄ = rsv0 := by
    simp only [rsv0E, rsv0, Expr.eval, hOptIdxE, optIdx]; generalize regRes.1 = oi
    cases oi <;> simp [ρ₄, prngOps, ckaOps, hOps.hFsInitR, Expr.eval, Expr.v0, Env.get_cons_zero]
  set mkPE := mkPartiesE (O' := OO) (γvT := .base .γ) (svT := .base .sig)
    (ssvT := .sum (.base .ss) .nat) (rsvT := .sum (.base .rs) .nat)
    (Expr.op (O := OO) CKAOp.ckaInitA .v1) (Expr.op (O := OO) CKAOp.ckaInitB .v1)
    (.fst (.fst .v0)) ssv0E rsv0E
  have hMkP' : mkPE.eval ρ₄ = (vpMEnc pAB.1, vpMEnc pAB.2) := by
    rw [mkPartiesE_eval]
    simp [hSsv0E, hRsv0E, ρ₄, ρ₃, ρ₂, ρ₁, prngOps, ckaOps, hOps.hInitA, hOps.hInitB, pAB,
      Prod.map, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
  have hGs := cGsInitE_eval vpMEnc (O' := OO) (.fst mkPE) (.snd mkPE) .v3 ρ₄ pAB.1 pAB.2
    (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
  simp only [esMk, pair_eval, hGs, hReg, esEnc, cGsEnc, Expr.eval, pAB,
    ssv0, rsv0, optIdx, h₂, map_pure]; rfl

private theorem initFSMultiBucketAuthRaw_inv (B_q qAdv : ℕ) (lam : I) (b : Bool)
    (hqB : qAdv ≤ B_q) (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L) :
    ∀ es₀ ∈ support (initFSMultiBucketAuthRaw cka prng fs L Δcka qep gMain tL par lam b),
      FSMultiBucketStepBounded B_q qAdv es₀.h ∧ SMEngineInv L B_q qAdv es₀.g := by
  intro es₀ hmem; unfold initFSMultiBucketAuthRaw at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨kr, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨kc, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨⟨σ, kVal, sid⟩, h₁⟩, hmemR, hmem⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem
  set regRes := if gMain then regSessOptMultiBucket L true tL 0 sid h₁ else (none, h₁)
  have hRt := BucketFSAuthShallowBase.rootFSMultiBucketAuth_preserve
    prng Δcka qep tL par 0 false lam (prng.init kr) ({} : FSMultiBucketAuthState T RSt K I E)
    ((σ, kVal, sid), h₁) hmemR
  dsimp only at hRt
  have hReg : regRes.2.fTable = h₁.fTable ∧
      (∀ τ, (regRes.2.sessions τ).length ≤ 1) ∧ regRes.2.book = (fun _ => none) := by
    cases gMain
    · exact ⟨rfl, fun τ => by simp only [regRes, Bool.false_eq_true, ↓reduceIte]; rw [hRt.2.1]; exact Nat.zero_le 1, hRt.2.2⟩
    · have hP := BucketFSAuthShallowBase.regSessOptMultiBucket_preserve L true tL 0 sid h₁
      refine ⟨hP.1, fun τ => ?_, hP.2.2.trans hRt.2.2⟩
      have h1 := hP.2.1 τ; rw [hRt.2.1] at h1
      change ((regSessOptMultiBucket L true tL 0 sid h₁).2.sessions τ).length ≤ 0 + 1 at h1
      simpa only [regRes, ↓reduceIte, zero_add] using h1
  refine ⟨⟨fun τ => ?_, fun τ => ?_, fun sIdx bk hbk => ?_⟩,
    (SMEngineInv.init (Msg := M) (C := Header T × E) _ b hB1 hBB).mono hqB⟩
  · dsimp only; rw [hReg.1]; have hF := hRt.1 τ; change (h₁.fTable τ).length ≤ 0 + 1 at hF; omega
  · dsimp only; have := hReg.2.1 τ; omega
  · dsimp only at hbk; rw [hReg.2.2] at hbk; cases hbk

private theorem redFSAuthMultiBucketProg_eval_clamp (B_q : ℕ)
    (hOps : OpsAgree cka prng (fsClamp B fs) B)
    (hB1 : B_q + 1 ≤ L) (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q) :
    (ckas! redFSAuthMultiBucketProg L B Δcka qep fs.maxSkip gMain la tL par).eval (fun _ => A) () =
      redFSAuthMultiBucket L cka prng (fsClamp B fs) lam Δcka qep gMain la tL par A := by
  have hBB : B_q * B_q ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hRHS : redFSAuthMultiBucket L cka prng (fsClamp B fs) lam Δcka qep gMain la tL par A =
      (do
        let es₀ ← initFSMultiBucketAuthRaw cka prng (fsClamp B fs) L Δcka qep gMain tL par lam false
        let (_, es', winEp') ←
          (simulateQ (implFSMultiBucketAuth
            (hooksFSMultiBucketAuth L cka prng (fsClamp B fs) Δcka qep gMain tL par la)
            Δcka qep (fsClamp B fs).maxSkip gMain tL) A).run (es₀, none)
        if la then return es'.h.lfWin
        else match winEp' with
          | none => return false
          | some tWin =>
            return (!es'.abort && es'.g.win &&
              authLosingConditionsAvoided (2 + Δcka) tL tWin es'.g &&
              (decide (Party.senderOf tWin == Party.A) == par))) := by
    unfold redFSAuthMultiBucket initFSMultiBucketAuth initFSMultiBucketAuthRaw
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun _ => bind_congr fun ⟨⟨_, _, _⟩, _⟩ => rfl
  rw [hRHS]; clear hRHS
  change (CostedReduction.eval
    (ckas! redFSAuthMultiBucketProg L B Δcka qep (fsClamp B fs).maxSkip gMain la tL par)
    (fun _ => A) ()) = _
  dsimp only [CostedReduction.eval, CostedReduction.impl, redFSAuthMultiBucketProg]
  have hInit := ckas! initFSMultiBucketAuthEStateC_eval cka prng (fsClamp B fs) L B Δcka qep gMain
    tL par hOps (.bool false) (Env.cons (t := (.unit : Ty SP)) () .nil)
  rw [eval_bind, hInit]
  simp only [bind_map_left, eval_ret, Expr.eval, Expr.v0, Env.get_cons_zero, bind_assoc, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support
    (initFSMultiBucketAuthRaw cka prng (fsClamp B fs) L Δcka qep gMain tL par lam false)
    fun es₀ hes₀ => ?_
  obtain ⟨hMB₀, hInv₀⟩ := initFSMultiBucketAuthRaw_inv cka prng (fsClamp B fs) L Δcka qep gMain
    tL par B_q qAdv lam false hqB hB1 hBB es₀ hes₀
  obtain ⟨hSim, hSimInv⟩ := ckas! simulateQ_implFSMultiBucketAuth_eval cka prng (fsClamp B fs)
    L B Δcka qep gMain la tL par B_q hB1 hOps hA' es₀ none hMB₀ hInv₀
  dsimp only [redFSAuthMultiBucketProg] at hSim
  erw [hSim, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es', winEp'⟩ hes' => ?_
  have hBnd' := (hSimInv (b', es', winEp') hes').toBoundedEngine
  dsimp only [Prod.map, id_eq]; rw [eval_bind_ret]
  let redEsTy := @fsMultiBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E
  set ρ_f := Env.cons (t := redEsTy) (esEnc vpMEnc hsMBEnc es', winEp')
    (Env.cons (t := (.bool : Ty SP)) b' .nil)
  rw [show (Expr.pair (.fst (Expr.var (O := OO) .zero)) (.snd (.var .zero))).eval ρ_f =
      (esEnc vpMEnc hsMBEnc es', winEp') from rfl]
  set ρ_f1 := Env.cons (t := redEsTy) (esEnc vpMEnc hsMBEnc es', winEp') ρ_f
  rw [eval_ite]
  cases la
  · simp only [Expr.eval, Bool.false_eq_true, ↓reduceIte]
    rcases winEp' with _ | tWin
    · rw [eval_caseOpt_none rfl, eval_ret]; rfl
    · rw [eval_caseOpt_some rfl]
      set ρ_w := Env.cons (t := (.nat : Ty SP)) tWin ρ_f1
      change (Comp.ret _).eval ρ_w = _; rw [eval_ret]
      have hAuthOK := cAuthOKE_eval (vpEncFn := vpMEnc) (O' := OO) L (2 + Δcka)
        (optNatLit (O' := OO) tL) (.var .zero) (esG (.fst .v1)) ρ_w es'.g
        hBnd'.leaks_le hBnd'.corrs_le rfl
      rw [show (optNatLit (O' := OO) tL).eval ρ_w = tL by cases tL <;> rfl] at hAuthOK
      have hSendPar : (Expr.ite (.bool par) (.not (senderOfE (.var .zero)))
          (senderOfE (.var .zero)) : Expr OO _ .bool).eval ρ_w =
          (decide (Party.senderOf tWin == Party.A) == par) := by
        simp only [Expr.eval, senderOfE_eval, ρ_w, Env.get_cons_zero]
        cases par <;> cases Party.senderOf tWin <;> rfl
      generalize cAuthOKE (O' := OO) L (2 + Δcka) (optNatLit (O' := OO) tL)
        (.var .zero) (esG (.fst .v1)) = authExpr at hAuthOK ⊢
      generalize (Expr.ite (.bool par) (.not (senderOfE (.var .zero)))
        (senderOfE (.var .zero)) : Expr OO _ .bool) = parExpr at hSendPar ⊢
      simp only [Expr.eval, hAuthOK, hSendPar]
      simp only [ρ_w, ρ_f1, esAbort, esG, cGsWin, esEnc, cGsEnc, Expr.eval, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, Bool.and_assoc]
  · simp [ρ_f1, Expr.eval, eval_ret, esH, esEnc, fsMultiBucketHsEnc, mbHsLfWin]

end SchemeFixed

end Layer3Bridge

/-- Libsignal instantiation of `redFSAuthMultiBucketProg_eval_clamp`: evaluates
`redFSAuthMultiBucketShallow` to shallow `BucketFSAuthShallowBase.redFSAuthMultiBucket` on
`dhSchemeFb Dh`, `rootPRNG C.F encPt`, and `fsClamp B0 (fsAtomicB C ℓ encT idOf B0)` for any
`B0 : ℕ` whenever `MakesAtMostQueries A q`. -/
public theorem redFSAuthMultiBucketShallow_eval_eq
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
        gMain la tL par).eval (fun _ => A) ()) =
      redFSAuthMultiBucket (q + 1) (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsClamp B0 (fsAtomicB C ℓ encT idOf B0)) lam 1 qep gMain la tL par A := by
  let _ : Inhabited Pt := ⟨0⟩
  exact redFSAuthMultiBucketProg_eval_clamp
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
    (q + 1) B0 1 qep gMain la tL par q
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => by simp [fsClamp],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    le_rfl A q hq le_rfl

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
