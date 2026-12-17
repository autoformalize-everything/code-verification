/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RestrictedReds
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.FSAEADRed -- proof-setup: allow-public-import

/-!
# Short-Message & Guarded-Inject Bounds for `(tL, par)`-Bucket Multi-Session FS-AEAD

Proves `redFSAuthMultiBucketProg_badTrOrCh`, `fsAtomicB_send_short`, and
`redFSAuthMultiBucketProg_guardedMultiInjectShort` for `BucketFSAuthBridge`.
-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthShort

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Env Comp CostedReduction handlerImpl)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (ckaHdrTy ckaHdrCtTy ckaSMCodec)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.PRFPRNG (FSHdrTag prngSig prngOps prngSMCodec fsaeadHeaderAdIface)
open _root_.CryptoGames.SM.Construction (Header PartyState)
open _root_.CryptoGames.SM.Engine (cGsTy cRecTy vpTcurNat vSendC vSendStep1C vRecvC vRecvStep1C
  commitEC deliverEC injectEC eval_bind eval_bind_ret)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  fsInjectLong)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoGames.LibsignalSM.Proofs.RestrictedReds (SafePost)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort (GuardedSMShort)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed (SendMsgsOk badSendMsg)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM (smRespShort smRecvLong)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (multiRespShort multiInjectLong
  GuardedMultiInjectShort)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB
  fsAtomicB fsAtomic aeadAtomic aeadAtomicEnc)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (redFSAuthMultiBucketProg
  fsaeadMultiBucketIface fsMultiBucketHsTy fsMultiBucketVpTy lookupMultiBucketFC
  rootFSMultiBucketAuthC fsMultiBucketAuthStartSendC fsMultiBucketAuthStartRecvC
  fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC fsMultiBucketAuthCommitC
  fsMultiBucketAuthRevealC rangeListBucketC hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC)

/-- Bad `.tr`/`.ch` query predicate flagging non-`ok` `.tr` plaintexts or any `.ch` query. -/
@[expose] public def badTrOrCh {SS RS T M E : Type} (ok : M → Bool) :
    (unifSpec + OracleSpec.sigma (fun _ : ℕ =>
      CryptoGames.FSAEAD.spec SS RS (Header T) M E)).Domain → Bool
  | .inr ⟨_, .inl (.inl (.inl (.inl (.inl ⟨_, m⟩))))⟩ => !ok m
  | .inr ⟨_, .inl (.inl (.inl (.inl (.inr _))))⟩ => true
  | _ => false

private theorem eval_ret' {S : Sig} {O : Ops S} {ι : Type} {T' : OracleSpec ι} {I : Iface S T'}
    {Γ' : List (Ty S)} {τ : Ty S} (e : Expr O Γ' τ) (ρ : Env Γ') :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

private theorem eval_ite' {S : Sig} {O : Ops S} {ι : Type} {T' : OracleSpec ι} {I : Iface S T'}
    {Γ' : List (Ty S)} {τ : Ty S} (b : Expr O Γ' .bool) (c1 c2 : Comp O I Γ' τ) (ρ : Env Γ') :
    (Comp.ite b c1 c2).eval ρ = if b.eval ρ then c1.eval ρ else c2.eval ρ := rfl

private theorem eval_caseOpt' {S : Sig} {O : Ops S} {ι : Type} {T' : OracleSpec ι} {I : Iface S T'}
    {Γ' : List (Ty S)} {α τ : Ty S} (o : Expr O Γ' (.opt α)) (c1 : Comp O I Γ' τ)
    (c2 : Comp O I (α :: Γ') τ) (ρ : Env Γ') :
    (Comp.caseOpt o c1 c2).eval ρ =
      match o.eval ρ with | none => c1.eval ρ | some a => c2.eval (.cons a ρ) := rfl

private theorem eval_caseSum' {S : Sig} {O : Ops S} {ι : Type} {T' : OracleSpec ι} {I : Iface S T'}
    {Γ' : List (Ty S)} {α β τ : Ty S} (s : Expr O Γ' (.sum α β)) (c1 : Comp O I (α :: Γ') τ)
    (c2 : Comp O I (β :: Γ') τ) (ρ : Env Γ') :
    (Comp.caseSum s c1 c2).eval ρ =
      match s.eval ρ with | .inl a => c1.eval (.cons a ρ) | .inr b => c2.eval (.cons b ρ) := rfl

private theorem eval_caseSum_inl {S : Sig} {O : Ops S} {ι : Type} {T' : OracleSpec ι} {I : Iface S T'}
    {Γ' : List (Ty S)} {α β τ : Ty S} (s : Expr O Γ' (.sum α β)) (c1 : Comp O I (α :: Γ') τ)
    (c2 : Comp O I (β :: Γ') τ) (ρ : Env Γ') (a : α.denote) (h : s.eval ρ = .inl a) :
    (Comp.caseSum s c1 c2).eval ρ = c1.eval (.cons a ρ) := by
  simp [Comp.eval, h]

private theorem eval_caseSum_inr {S : Sig} {O : Ops S} {ι : Type} {T' : OracleSpec ι} {I : Iface S T'}
    {Γ' : List (Ty S)} {α β τ : Ty S} (s : Expr O Γ' (.sum α β)) (c1 : Comp O I (α :: Γ') τ)
    (c2 : Comp O I (β :: Γ') τ) (ρ : Env Γ') (b : β.denote) (h : s.eval ρ = .inr b) :
    (Comp.caseSum s c1 c2).eval ρ = c2.eval (.cons b ρ) := by
  simp [Comp.eval, h]

local macro "step_sum" : tactic =>
  `(tactic| repeat first
    | rw [eval_caseSum_inl _ _ _ _ _ rfl]
    | rw [eval_caseSum_inr _ _ _ _ _ rfl])

local macro "step_eval" : tactic =>
  `(tactic| repeat first
    | rw [eval_caseSum']
    | rw [eval_caseOpt']
    | rw [eval_ite']
    | rw [eval_ret'])

private theorem eval_query_isQueryBoundP_zero {S : Sig} {O : Ops S} {ι : Type}
    {T' : OracleSpec.{0, 0} ι} {I : Iface S T'} {Γ' : List (Ty S)} (g : I.Tag)
    (e : Expr O Γ' (I.dom g)) (ρ : Env Γ') (P : ι → Prop) [DecidablePred P]
    (h : ¬ P (I.enc g (e.eval ρ))) :
    ((Comp.query (I := I) g e).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; rw [map_eq_bind_pure_comp, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl h, fun _ => by simp⟩

private theorem eval_query_guardedSafePost {S : Sig} {O : Ops S} {ι : Type}
    {T' : OracleSpec.{0, 0} ι} {I : Iface S T'} {Γ' : List (Ty S)} {g : I.Tag}
    {e : Expr O Γ' (I.dom g)} {ρ : Env Γ'} {RespOk : (q : ι) → T'.Range q → Prop}
    {Q : ι → Prop} {P : (I.cod g).denote → Prop} (hQ : ¬ Q (I.enc g (e.eval ρ)))
    (hP : ∀ u, RespOk (I.enc g (e.eval ρ)) u → P (I.dec g (e.eval ρ) u)) :
    GuardedSafePost RespOk Q P ((Comp.query (I := I) g e).eval ρ) :=
  (GuardedSafePost.query (RespOk := RespOk) (Q := Q) hQ).map _ hP

public theorem isQueryBoundP_of_imp {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {p q : ι → Prop} [DecidablePred p] [DecidablePred q] {k : ℕ}
    (hqp : ∀ x, q x → p x) (h : IsQueryBoundP oa p k) : IsQueryBoundP oa q k :=
  h.of_imp hqp

private theorem isQueryBoundP_bind_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {P : ι → Prop} [DecidablePred P]
    (h1 : oa.IsQueryBoundP P 0) (h2 : ∀ x ∈ support oa, (ob x).IsQueryBoundP P 0) :
    (oa >>= ob).IsQueryBoundP P 0 := by
  simpa using isQueryBoundP_bind h1 h2

public theorem encMsgsOk_shortB_of_atomicShortPubB {SS RS AD Ct : Type} {ℓ : ℕ}
    {R : CryptoGames.FSAEAD.Adversary SS RS AD (LibsignalMsgPublicPart × Plain ℓ) Ct}
    (h : CryptoGames.FSAEAD.EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) R) :
    CryptoGames.FSAEAD.EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) R := by
  refine h.of_imp fun t ht => ?_
  rcases t with _ | (((((⟨_, m⟩ | ⟨_, m₀, m₁⟩) | _) | _) | _) | _)
  · cases ht
  · simp only [CryptoGames.FSAEAD.encBadMsg, Bool.not_eq_true'] at ht ⊢
    cases hat : atomicShortPubB m.1
    · rfl
    · rw [atomicShortPubB_imp_shortB hat] at ht; cases ht
  · simp only [CryptoGames.FSAEAD.encBadMsg, Bool.or_eq_true, Bool.not_eq_true'] at ht ⊢
    rcases ht with h0 | h1
    · left
      cases hat : atomicShortPubB m₀.1
      · rfl
      · rw [atomicShortPubB_imp_shortB hat] at h0; cases h0
    · right
      cases hat : atomicShortPubB m₁.1
      · rfl
      · rw [atomicShortPubB_imp_shortB hat] at h1; cases h1
  all_goals cases ht

section GenericQueries

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" => prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" => @fsaeadMultiBucketIface KC Γ CCoins T I KR RSt K SS RS M E
  sampKR sampKC sampCCoins sampI sampK
local notation "mVpTy" => @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

@[local simp] private theorem lookupMB_q0 (L : ℕ) (w : FSHdrTag → ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i)) :
    (ckas! lookupMultiBucketFC L hE tE ikE).queries w (fun _ => 0) = 0 := by
  simp [lookupMultiBucketFC, Comp.queries]

@[local simp] private theorem rootMB_q0 (L Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (w : FSHdrTag → ℕ) {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat)
    (plE : Expr OO Γ' .bool) (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) :
    (ckas! rootFSMultiBucketAuthC L Δcka qep tL par hE tE plE ikE σE).queries w (fun _ => 0) = 0 := by
  simp [rootFSMultiBucketAuthC, Comp.queries]

@[local simp] private theorem startSendMB_q0 (L Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par : Bool) (w : FSHdrTag → ℕ) {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy)
    (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σE : Expr OO Γ' (.base .sig))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) :
    (ckas! fsMultiBucketAuthStartSendC L Δcka qep gMain tL par hE ctxE pE tE γE σE rE).queries w (fun _ => 0) = 0 := by
  cases gMain <;> simp [fsMultiBucketAuthStartSendC, Comp.queries]

@[local simp] private theorem startRecvMB_q0 (L Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par : Bool) (w : FSHdrTag → ℕ) {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy)
    (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σE : Expr OO Γ' (.base .sig)) (tnE : Expr OO Γ' (.base .t)) :
    (ckas! fsMultiBucketAuthStartRecvC L Δcka qep gMain tL par hE ctxE pE tE γE σE tnE).queries w (fun _ => 0) = 0 := by
  cases gMain <;> simp [fsMultiBucketAuthStartRecvC, Comp.queries]

@[local simp] private theorem initMB_q0 (L Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par : Bool) (w : FSHdrTag → ℕ) {Γ' : List (Ty SP)} (bE : Expr OO Γ' .bool) :
    (ckas! initFSMultiBucketAuthEStateC L Δcka qep gMain tL par bE).queries w (fun _ => 0) = 0 := by
  cases gMain <;> simp [initFSMultiBucketAuthEStateC, Comp.queries]

private def wTrCh : FSHdrTag → ℕ | .tr => 1 | .ch => 1 | _ => 0
@[local simp] private theorem wTrCh_cs : wTrCh .cs = 0 := rfl
@[local simp] private theorem wTrCh_dl : wTrCh .dl = 0 := rfl
@[local simp] private theorem wTrCh_ij : wTrCh .ij = 0 := rfl
@[local simp] private theorem wTrCh_cr : wTrCh .cr = 0 := rfl

private theorem comp_safePost_badTrOrCh (ok : M → Bool) {Γ' : List (Ty SP)} {τ : Ty SP}
    (c : Comp OO IIM Γ' τ) (ρ : Env Γ') (hq : c.queries wTrCh (fun _ => 0) = 0) :
    SafePost (fun t => badTrOrCh (SS := SS) (RS := RS) (T := T) (E := E) ok t = true)
      (fun _ => True) (c.eval ρ) := by
  apply SafePost.of_isQueryBoundP
  have h := Comp.queryBound_eval
    (fun t => badTrOrCh (SS := SS) (RS := RS) (T := T) (E := E) ok t = true) wTrCh (fun _ => 0)
    (fun g x hg => by cases g <;> simp_all [badTrOrCh, wTrCh])
    (fun n => by
      change OracleComp.IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec +
        OracleSpec.sigma (fun _ : ℕ => CryptoGames.FSAEAD.spec SS RS (Header T) M E)) (.inl n))) _ 0
      rw [← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [badTrOrCh]), fun _ => by simp⟩) c ρ
  rwa [hq] at h

private theorem fsMultiBucketAuthFsSendC_safePost_badTrOrCh (ok : M → Bool) (Δcka : ℕ) (la : Bool)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (ssvE : Expr OO Γ' (.sum (.base .ss) .nat))
    (hdrE : Expr OO Γ' hdrTy) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ')
    (hm : ok (mE.eval ρ) = true) (hpair : pairE.eval ρ = none) :
    SafePost (fun t => badTrOrCh (SS := SS) (RS := RS) (T := T) (E := E) ok t = true)
      (fun _ => True) ((ckas! fsMultiBucketAuthFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) := by
  unfold fsMultiBucketAuthFsSendC; rw [eval_bind_ret]; step_eval; split
  · exact SafePost.pure trivial
  · rw [eval_bind]
    refine SafePost.bind (comp_safePost_badTrOrCh ok _ _ (by simp [Comp.queries])) (fun _ _ => ?_)
    step_eval; split_ifs
    · exact SafePost.pure trivial
    · rw [eval_bind]
      refine SafePost.bind (P := fun _ => True) ?_
        (fun _ _ => comp_safePost_badTrOrCh ok _ _ (by simp [Comp.queries]))
      rw [eval_caseOpt']; split
      · refine SafePost.of_isQueryBoundP (eval_query_isQueryBoundP_zero _ _ _ _ ?_)
        simp [fsaeadHeaderAdIface, badTrOrCh, Expr.eval, Expr.v1, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ, hm]
      · next _ hpOpt => simp [Expr.eval, Expr.v2, hpair] at hpOpt

public theorem redFSAuthMultiBucketProg_badTrOrCh
    [Inhabited T] (ok : M → Bool)
    (L B Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hsh : SendMsgsOk ok A) :
    ((ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => badTrOrCh (SS := SS) (RS := RS) (T := T) (E := E) ok t = true) 0 := by
  let R := ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par
  apply SafePost.to_isQueryBoundP (P := fun _ => True)
  unfold CostedReduction.eval CostedReduction.impl
  refine (comp_safePost_badTrOrCh ok R.init (.cons () .nil)
    (by simp [R, redFSAuthMultiBucketProg, Comp.queries])).bind (fun s0 _ => ?_)
  have hSim : SafePost (fun t => badTrOrCh (SS := SS) (RS := RS) (T := T) (E := E) ok t = true)
      (fun _ => True) ((simulateQ (handlerImpl (C := prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E)
        R.handle) A).run s0.2) := by
    refine SafePost.simulateQ_run (I := fun _ => True) (SafePost.of_isQueryBoundP hsh) (fun t hpt st _ => ?_) trivial
    rcases t with u | gq
    · exact (SafePost.query (by simp [badTrOrCh])).bind (fun _ _ => SafePost.pure trivial)
    · refine SafePost.bind (P := fun _ => True) ?_ (fun _ _ => SafePost.pure trivial)
      rcases gq with ((((⟨P, m, r⟩ | q) | q) | q) | P)
      · have hm : ok m = true := by simpa [badSendMsg] using hpt
        dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum; rw [eval_bind_ret]; step_eval
        split_ifs
        · exact SafePost.pure trivial
        · split
          · exact SafePost.pure trivial
          · rw [eval_bind]
            refine SafePost.bind (P := fun _ => True) ?_
              (fun _ _ => comp_safePost_badTrOrCh ok _ _ (by simp [Comp.queries]))
            unfold vSendC; rw [eval_bind_ret, eval_bind]
            refine SafePost.bind (comp_safePost_badTrOrCh ok _ _
              (by simp [vSendStep1C, hooksFSMultiBucketAuthC, Comp.queries])) (fun _ _ => ?_)
            step_eval; split
            · exact SafePost.pure trivial
            · step_eval; split
              · exact SafePost.pure trivial
              · dsimp only [hooksFSMultiBucketAuthC]; rw [eval_bind]
                refine SafePost.bind (fsMultiBucketAuthFsSendC_safePost_badTrOrCh ok Δcka la
                  _ _ _ (vpTcurNat .v1) _ _ _ _ _ ?_ rfl)
                  (fun _ _ => comp_safePost_badTrOrCh ok _ _ (by simp [Comp.queries]))
                simpa [Expr.eval, Expr.v3, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] using hm
      · dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum; rw [eval_ret']; exact SafePost.pure trivial
      · dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum
        exact comp_safePost_badTrOrCh ok _ _ (by simp [deliverEC, vRecvC, vRecvStep1C, commitEC,
          hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC, fsMultiBucketAuthCommitC, Comp.queries])
      · dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum
        exact comp_safePost_badTrOrCh ok _ _ (by simp [injectEC, vRecvC, vRecvStep1C, commitEC,
          hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC, fsMultiBucketAuthCommitC, Comp.queries])
      · dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum
        exact comp_safePost_badTrOrCh ok _ _
          (by simp [fsMultiBucketAuthRevealC, rangeListBucketC, Comp.queries])
  exact hSim.bind (fun pOut _ => comp_safePost_badTrOrCh ok R.finish (.cons pOut.2 (.cons pOut.1 .nil))
    (by simp [R, redFSAuthMultiBucketProg, Comp.queries]))

end GenericQueries

public theorem fsAtomicB_send_short {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B : ℕ) (hℓ : ℓ < 10 ^ 6)
    (v : RatchetSenderState (BitVec 256)) (a : Header Pt) (m : LibsignalMsgPublicPart × Plain ℓ) :
    ((fsAtomicB C ℓ encT idOf B).send v a m).2.2.1.1.length + 8 < 2 ^ 32 := by
  dsimp only [fsAtomicB, fsAtomic, CryptoGames.FSAEAD.fromAEADPRG,
    CryptoGames.AEADScheme.movePubPartToAD, aeadAtomic, aeadAtomicEnc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
    ((List.length_take_le _ _).trans ((Nat.sub_le _ _).trans (List.length_take_le _ _))) 8) (by omega)

private def wIj : FSHdrTag → ℕ | .ij => 1 | _ => 0
@[local simp] private theorem wIj_cs : wIj .cs = 0 := rfl
@[local simp] private theorem wIj_tr : wIj .tr = 0 := rfl
@[local simp] private theorem wIj_ch : wIj .ch = 0 := rfl
@[local simp] private theorem wIj_dl : wIj .dl = 0 := rfl
@[local simp] private theorem wIj_cr : wIj .cr = 0 := rfl

/-- Overlong `.ij` ciphertext predicate on the multi-session FS-AEAD oracle domain. -/
@[expose] public def multiInjectLongB {CK MK T M : Type} :
    (unifSpec + OracleSpec.sigma (fun _ : ℕ =>
      CryptoGames.FSAEAD.spec (RatchetSenderState CK) (RatchetReceiverState CK MK)
        (Header T) M (ℕ × LibsignalCiphertextWithSalt32))).Domain → Bool
  | .inr ⟨_, .inr ⟨_, e⟩⟩ => !decide (e.2.1.1.length < 2 ^ 32)
  | _ => false

section GenericGuardedShort

variable
  {KC Γ CCoins T I KR RSt K CK MK M : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → RatchetSenderState CK} {fsInitReceiver : K → RatchetReceiverState CK MK}
  {fsSend : RatchetSenderState CK → Header T → M →
    RatchetSenderState CK × (ℕ × LibsignalCiphertextWithSalt32)}
  {fsReceive : RatchetReceiverState CK MK → Header T → (ℕ × LibsignalCiphertextWithSalt32) →
    Option (RatchetReceiverState CK MK × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool}
  {eqE : (ℕ × LibsignalCiphertextWithSalt32) → (ℕ × LibsignalCiphertextWithSalt32) → Bool}
  {lam : I} {defaultE : ℕ × LibsignalCiphertextWithSalt32}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K
  (RatchetSenderState CK) (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)
local notation "OO" => prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" => @fsaeadMultiBucketIface KC Γ CCoins T I KR RSt K
  (RatchetSenderState CK) (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)
  sampKR sampKC sampCCoins sampI sampK
local notation "mVpTy" => @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K
  (RatchetSenderState CK) (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)
local notation "mbHsTy" => @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K
  (RatchetSenderState CK) (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K
  (RatchetSenderState CK) (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K
  (RatchetSenderState CK) (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)
local notation "mRecTy" => cRecTy (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I)
  (KR := KR) (RSt := RSt) (K := K) (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK)
  (M := M) (E := ℕ × LibsignalCiphertextWithSalt32)

attribute [local simp] lookupMB_q0 rootMB_q0 startSendMB_q0 startRecvMB_q0 initMB_q0

private theorem guardedSafePost_of_noLong {α : Type}
    {oa : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ =>
      CryptoGames.FSAEAD.spec (RatchetSenderState CK) (RatchetReceiverState CK MK)
        (Header T) M (ℕ × LibsignalCiphertextWithSalt32))) α}
    (h : oa.IsQueryBoundP (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) 0) :
    GuardedSafePost (multiRespShort (CK := CK) (MK := MK) (AD := Header T) (Msg := M))
      (multiInjectLong (CK := CK) (MK := MK) (AD := Header T) (Msg := M)) (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact GuardedSafePost.pure trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have hnb : ¬ multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true :=
      h.1.resolve_right (Nat.not_lt_zero 0)
    have hnl : ¬ multiInjectLong (CK := CK) (MK := MK) (AD := Header T) (Msg := M) t := by
      rcases t with _ | ⟨s, ((((_ | _) | _) | _) | _) | ⟨_, _, e⟩⟩ <;>
        simp_all [multiInjectLongB, multiInjectLong, fsInjectLong]
    exact GuardedSafePost.query_bind hnl (fun u _ => ih u (by simpa [hnb] using h.2 u))

private theorem comp_noIj_isQueryBoundP {Γ' : List (Ty SP)} {τ : Ty SP}
    (c : Comp OO IIM Γ' τ) (ρ : Env Γ') (hq : c.queries wIj (fun _ => 0) = 0) :
    (c.eval ρ).IsQueryBoundP (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) 0 := by
  have h := Comp.queryBound_eval
    (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) wIj (fun _ => 0)
    (fun g x hg => by cases g <;> simp_all [multiInjectLongB, wIj])
    (fun n => by
      change OracleComp.IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec +
        OracleSpec.sigma (fun _ : ℕ => CryptoGames.FSAEAD.spec (RatchetSenderState CK)
          (RatchetReceiverState CK MK) (Header T) M (ℕ × LibsignalCiphertextWithSalt32))) (.inl n))) _ 0
      rw [← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [multiInjectLongB]), fun _ => by simp⟩) c ρ
  rwa [hq] at h

private theorem fsMultiBucketAuthFsSendC_guardedSafePost
    (hFsSendShort : ∀ ss hdr m, (fsSend ss hdr m).2.2.1.1.length + 8 < 2 ^ 32)
    (Δcka : ℕ) (la : Bool) {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy)
    (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (ssvE : Expr OO Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg)) (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') :
    GuardedSafePost (multiRespShort (CK := CK) (MK := MK) (AD := Header T) (Msg := M))
      (multiInjectLong (CK := CK) (MK := MK) (AD := Header T) (Msg := M))
      (fun res => ∀ v' ct, res.1 = some (v', ct) → ct.2.1.1.length + 8 < 2 ^ 32)
      ((ckas! fsMultiBucketAuthFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) := by
  unfold fsMultiBucketAuthFsSendC; rw [eval_bind_ret]; step_eval; split
  · refine GuardedSafePost.pure ?_; rintro _ _ hEq
    simp only [Expr.eval, Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, rfl⟩
    exact hFsSendShort _ _ _
  · rw [eval_bind]
    refine GuardedSafePost.bind (guardedSafePost_of_noLong
      (comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries]))) (fun _ _ => ?_)
    step_eval; split_ifs
    · exact GuardedSafePost.pure (by rintro _ _ hEq; simp [Expr.eval] at hEq)
    · rw [eval_bind]
      refine GuardedSafePost.bind (P := fun ctOpt => ∀ ct, ctOpt = some ct → ct.2.1.1.length + 8 < 2 ^ 32)
        ?_ (fun ctOpt hct => ?_)
      · rw [eval_caseOpt']; split
        · exact eval_query_guardedSafePost (I := IIM) (g := .tr) (by nofun) (fun _ hu ct hEq => hu ct hEq)
        · exact eval_query_guardedSafePost (I := IIM) (g := .ch) (by nofun) (fun _ hu ct hEq => hu ct hEq)
      · step_eval; split
        · exact GuardedSafePost.pure (by rintro _ _ hEq; simp [Expr.eval] at hEq)
        · next ct hOpt =>
          refine GuardedSafePost.pure ?_; rintro _ _ hEq
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq, Prod.mk.injEq] at hEq hOpt
          rcases hEq with ⟨_, rfl⟩; exact hct ct hOpt

private theorem vSendC_guardedSafePost
    (hFsSendShort : ∀ ss hdr m, (fsSend ss hdr m).2.2.1.1.length + 8 < 2 ^ 32)
    (hDefShort : defaultE.2.1.1.length + 8 < 2 ^ 32)
    (L B Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (sE : Expr OO Γ' mVpTy) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') :
    GuardedSafePost (multiRespShort (CK := CK) (MK := MK) (AD := Header T) (Msg := M))
      (multiInjectLong (CK := CK) (MK := MK) (AD := Header T) (Msg := M))
      (fun sendOut => ∀ vp' hc, sendOut.1 = some (vp', hc) → hc.2.2.1.1.length + 8 < 2 ^ 32)
      ((vSendC (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) hE ctxE pE sE mE pairE rE).eval ρ) := by
  unfold vSendC; rw [eval_bind_ret, eval_bind]
  refine GuardedSafePost.bind (guardedSafePost_of_noLong (comp_noIj_isQueryBoundP _ _
    (by simp [vSendStep1C, hooksFSMultiBucketAuthC, Comp.queries]))) (fun _ _ => ?_)
  step_eval; split
  · exact GuardedSafePost.pure (by intro _ _ hEq; simp [Expr.eval] at hEq)
  · step_eval; split
    · refine GuardedSafePost.pure ?_; intro _ _ hEq
      simp only [Expr.eval, Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, rfl⟩
      exact hDefShort
    · dsimp only [hooksFSMultiBucketAuthC]; rw [eval_bind]
      refine GuardedSafePost.bind (fsMultiBucketAuthFsSendC_guardedSafePost hFsSendShort Δcka la
        _ _ _ (vpTcurNat .v1) _ _ _ _ _) (fun _ hfs => ?_)
      step_eval; split
      · exact GuardedSafePost.pure (by intro _ _ hEq; simp [Expr.eval] at hEq)
      · next vct hOpt =>
        refine GuardedSafePost.pure ?_; intro _ _ hEq
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq, Prod.mk.injEq] at hEq hOpt
        rcases hEq with ⟨_, rfl⟩; exact hfs vct.1 vct.2 hOpt

private theorem fsMultiBucketAuthFsRecvC_noIj_of_short (L B : ℕ) (la : Bool) (Δcka : ℕ)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (rsvE : Expr OO Γ' (.sum (.base .rs) .nat))
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt mRecTy))
    (ρ : Env Γ') (he : (eE.eval ρ).2.1.1.length < 2 ^ 32) :
    ((fsMultiBucketAuthFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).eval ρ).IsQueryBoundP
      (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) 0 := by
  dsimp only [fsMultiBucketAuthFsRecvC,
    Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.fsMultiBucketAuthFsRecvC]
  rw [eval_bind_ret]; step_eval; split
  · exact comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries])
  · rw [eval_bind]
    refine isQueryBoundP_bind_zero (comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries])) (fun _ _ => ?_)
    rw [eval_ite']; split_ifs
    · exact comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries])
    · rw [eval_bind]
      refine isQueryBoundP_bind_zero ?_ (fun _ _ => comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries]))
      rw [eval_caseOpt']; split
      · refine eval_query_isQueryBoundP_zero _ _ _ _ ?_
        simpa [fsaeadHeaderAdIface, multiInjectLongB, Expr.eval, Expr.v2, Expr.v1, Expr.v0] using he
      · exact eval_query_isQueryBoundP_zero _ _ _ _ (by simp [multiInjectLongB])

private theorem vRecvC_noIj_of_short (L B Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par la : Bool) {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' mVpTy) (cE : Expr OO Γ' hdrCtTy)
    (recE : Expr OO Γ' (.opt mRecTy)) (ρ : Env Γ') (he : (cE.eval ρ).2.2.1.1.length < 2 ^ 32) :
    ((vRecvC (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) hE ctxE pE sE cE recE).eval ρ).IsQueryBoundP
      (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) 0 := by
  unfold vRecvC; rw [eval_bind_ret]; step_eval; split_ifs
  · simp [isQueryBoundP_pure]
  · rw [eval_bind]
    refine isQueryBoundP_bind_zero (comp_noIj_isQueryBoundP _ _
      (by simp [vRecvStep1C, hooksFSMultiBucketAuthC, Comp.queries])) (fun _ _ => ?_)
    step_eval; split; · simp [isQueryBoundP_pure]
    step_eval; split; · simp [isQueryBoundP_pure]
    step_eval; split; · simp [isQueryBoundP_pure]
    dsimp only [hooksFSMultiBucketAuthC]; rw [eval_bind]
    exact isQueryBoundP_bind_zero
      (fsMultiBucketAuthFsRecvC_noIj_of_short L B la Δcka _ (.fst (.snd .v4))
        (.fst (.snd (.snd .v4))) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))))
        _ _ _ _ _ (by simpa [Expr.eval, Expr.v4] using he))
      (fun _ _ => comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries]))

private theorem deliverEC_noIj_of_short (L B Δcka qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par la : Bool) (cfg : _root_.CryptoGames.SM.Engine.ConfigEC OO) {Γ' : List (Ty SP)}
    (esE : Expr OO Γ' (_root_.CryptoGames.SM.Engine.esTy mVpTy mbHsTy))
    (argE : Expr OO Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ')
    (he : (argE.eval ρ).2.2.2.1.1.length < 2 ^ 32) :
    ((deliverEC (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) L maxSkip cfg esE argE).eval ρ).IsQueryBoundP
      (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) 0 := by
  unfold deliverEC; rw [eval_bind_ret, eval_ite']; split_ifs
  · rw [eval_ret']; simp [isQueryBoundP_pure]
  · rw [eval_caseOpt']; split
    · rw [eval_ret']; simp [isQueryBoundP_pure]
    · rw [eval_bind]
      exact isQueryBoundP_bind_zero
        (vRecvC_noIj_of_short L B Δcka qep gMain tL par la _ _ _ _ _ _ _
          (by simpa [Expr.eval, Expr.v0, Expr.v1, Env.get] using he))
        (fun _ _ => comp_noIj_isQueryBoundP _ _
          (by simp [commitEC, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC, Comp.queries]))

private theorem injectEC_noIj_of_short (L B Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par la : Bool) (cfg : _root_.CryptoGames.SM.Engine.ConfigEC OO) {Γ' : List (Ty SP)}
    (esE : Expr OO Γ' (_root_.CryptoGames.SM.Engine.esTy mVpTy mbHsTy))
    (argE : Expr OO Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ')
    (he : (argE.eval ρ).2.2.2.1.1.length < 2 ^ 32) :
    ((injectEC (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) L (2 + Δcka) qep cfg esE argE).eval ρ).IsQueryBoundP
      (fun t => multiInjectLongB (CK := CK) (MK := MK) (T := T) (M := M) t = true) 0 := by
  unfold injectEC; rw [eval_bind_ret, eval_ite']; split_ifs
  · rw [eval_ret']; simp [isQueryBoundP_pure]
  · rw [eval_bind]
    exact isQueryBoundP_bind_zero
      (vRecvC_noIj_of_short L B Δcka qep gMain tL par la _ _ _ _ _ _ _
        (by simpa [Expr.eval, Expr.v0, Env.get] using he))
      (fun _ _ => comp_noIj_isQueryBoundP _ _
        (by simp [commitEC, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC, Comp.queries]))

public theorem redFSAuthMultiBucketProg_guardedMultiInjectShort
    [Inhabited T]
    (hFsSendShort : ∀ ss hdr m, (fsSend ss hdr m).2.2.1.1.length + 8 < 2 ^ 32)
    (hDefShort : defaultE.2.1.1.length + 8 < 2 ^ 32)
    (L B Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec
      (PartyState Γ T RSt (RatchetSenderState CK) (RatchetReceiverState CK MK))
      M CCoins (Header T × (ℕ × LibsignalCiphertextWithSalt32))) Bool)
    (hg : GuardedSMShort A) :
    GuardedMultiInjectShort
      ((ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par).eval (fun _ => A) ()) := by
  let R := ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par
  unfold GuardedMultiInjectShort CostedReduction.eval CostedReduction.impl
  refine (guardedSafePost_of_noLong (comp_noIj_isQueryBoundP R.init (.cons () .nil)
    (by simp [R, redFSAuthMultiBucketProg, Comp.queries]))).bind (fun s0 _ => ?_)
  have hSim : GuardedSafePost (multiRespShort (CK := CK) (MK := MK) (AD := Header T) (Msg := M))
      (multiInjectLong (CK := CK) (MK := MK) (AD := Header T) (Msg := M)) (fun _ => True)
      ((simulateQ (handlerImpl (C := prngSMCodec KC Γ CCoins T I KR RSt K (RatchetSenderState CK)
        (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)) R.handle) A).run s0.2) := by
    refine GuardedSafePost.simulateQ_run (I := fun _ => True) hg (fun t hpt st _ => ?_) trivial
    rcases t with u | gq
    · exact (GuardedSafePost.query (by simp [multiInjectLong])).bind
        (fun _ _ => GuardedSafePost.pure ⟨by simp [smRespShort], trivial⟩)
    · rcases gq with ((((⟨P, m, r⟩ | q) | ⟨P, hdr, e⟩) | ⟨P, hdr, e⟩) | P)
      · refine GuardedSafePost.bind (P := fun p : _ × _ =>
          smRespShort (.inr (.inl (.inl (.inl (.inl (P, m, r))))))
            ((prngSMCodec KC Γ CCoins T I KR RSt K (RatchetSenderState CK)
              (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)).rdec
              (.inl (.inl (.inl (.inl (P, m, r))))) p.1)) ?_
          (fun p hp => GuardedSafePost.pure ⟨hp, trivial⟩)
        dsimp only [smRespShort, R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec, id]
        rw [eval_bind_ret]; step_sum; rw [eval_bind_ret, eval_ite']; split_ifs
        · rw [eval_ret']; exact GuardedSafePost.pure (by intro _ hc; simp [Expr.eval] at hc)
        · rw [eval_caseOpt']; split
          · rw [eval_ret']; exact GuardedSafePost.pure (by intro _ hc; simp [Expr.eval] at hc)
          · rw [eval_bind]
            refine GuardedSafePost.bind
              (vSendC_guardedSafePost hFsSendShort hDefShort L B Δcka qep gMain tL par la _ _ _ _ _ _ _ _)
              (fun sendOut hSend => ?_)
            step_eval; split
            · exact GuardedSafePost.pure (by intro _ hc; simp [Expr.eval] at hc)
            · next stCt hOpt =>
              refine GuardedSafePost.pure ?_; intro _ hc
              simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hc hOpt
              cases hc; exact hSend stCt.1 stCt.2 hOpt
      · refine GuardedSafePost.bind (P := fun p : _ × _ =>
          smRespShort (.inr (.inl (.inl (.inl (.inr q)))))
            ((prngSMCodec KC Γ CCoins T I KR RSt K (RatchetSenderState CK)
              (RatchetReceiverState CK MK) M (ℕ × LibsignalCiphertextWithSalt32)).rdec
              (.inl (.inl (.inl (.inr q)))) p.1)) ?_
          (fun p hp => GuardedSafePost.pure ⟨hp, trivial⟩)
        dsimp only [smRespShort, R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec, id]
        rw [eval_bind_ret]; step_sum; rw [eval_ret']
        exact GuardedSafePost.pure (by intro _ hc; cases hc)
      · have he : e.2.1.1.length < 2 ^ 32 := Decidable.of_not_not (by simpa [smRecvLong] using hpt)
        refine (guardedSafePost_of_noLong ?_).bind (fun _ _ =>
          GuardedSafePost.pure ⟨by simp [smRespShort], trivial⟩)
        dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum; rw [eval_bind]
        exact isQueryBoundP_bind_zero
          (deliverEC_noIj_of_short L B Δcka qep maxSkip gMain tL par la _ _ _ _ he)
          (fun _ _ => comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries]))
      · have he : e.2.1.1.length < 2 ^ 32 := Decidable.of_not_not (by simpa [smRecvLong] using hpt)
        refine (guardedSafePost_of_noLong ?_).bind (fun _ _ =>
          GuardedSafePost.pure ⟨by simp [smRespShort], trivial⟩)
        dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum; rw [eval_bind]
        exact isQueryBoundP_bind_zero
          (injectEC_noIj_of_short L B Δcka qep gMain tL par la _ _ _ _ he)
          (fun _ _ => comp_noIj_isQueryBoundP _ _ (by simp [Comp.queries]))
      · refine (guardedSafePost_of_noLong ?_).bind (fun _ _ =>
          GuardedSafePost.pure ⟨by simp [smRespShort], trivial⟩)
        dsimp only [R, redFSAuthMultiBucketProg, prngSMCodec, ckaSMCodec]
        rw [eval_bind_ret]; step_sum
        exact comp_noIj_isQueryBoundP _ _
          (by simp [fsMultiBucketAuthRevealC, rangeListBucketC, Comp.queries])
  exact hSim.bind (fun pOut _ => guardedSafePost_of_noLong
    (comp_noIj_isQueryBoundP R.finish (.cons pOut.2 (.cons pOut.1 .nil))
      (by simp [R, redFSAuthMultiBucketProg, Comp.queries])))

end GenericGuardedShort

end Computational.Proofs.SessionCostedFig8.BucketFSAuthShort
