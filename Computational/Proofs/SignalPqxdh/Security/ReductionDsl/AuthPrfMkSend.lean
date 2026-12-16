/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfMkShallow -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic

/-!
# Send Branch of the `PrfMsgKeys` Evaluation Equivalence

Proves that `finishAuthSendMkC` and `authMkSendPreB` evaluate to `finishAuthSendMkPrim` and the
send cases of `mkPre`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthPrf

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.AuthSubHops1to3
open RoKem FgGapDh OracleSpec OracleComp

section Iface

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}

theorem mkS_peel {m : Type → Type} [Monad m] [LawfulMonad m] {α α' γ δ : Type}
    (F : γ → δ) {x : m α} {x' : m α'} (h : α' → α) {g : α → m δ} {g' : α' → m γ}
    (hx : x = h <$> x') (hg : ∀ a, g (h a) = F <$> g' a) :
    x >>= g = F <$> (x' >>= g') := by
  subst hx
  simp only [bind_map_left, map_bind, hg]

theorem mkS_peelS {m : Type → Type} [Monad m] [LawfulMonad m] {α γ δ : Type}
    (F : γ → δ) {x x' : m α} {g : α → m δ} {g' : α → m γ}
    (hx : x = x') (hg : ∀ a, g a = F <$> g' a) :
    x >>= g = F <$> (x' >>= g') := by
  subst hx
  rw [map_bind]
  exact congrArg _ (funext hg)

theorem mkS_ite {m : Type → Type} [Functor m] {γ δ : Type} (F : γ → δ) {c c' : Prop}
    [Decidable c] [Decidable c'] {a b : m δ} {a' b' : m γ} (hc : c ↔ c')
    (h1 : c' → a = F <$> a') (h2 : ¬ c' → b = F <$> b') :
    (if c then a else b) = F <$> (if c' then a' else b') := by
  by_cases h : c'
  · simp only [hc.mpr h, h, ↓reduceIte]
    exact h1 h
  · have h' : ¬ c := fun h' => h (hc.mp h')
    simp only [h, h', ↓reduceIte]
    exact h2 h

theorem mkS_pure {m : Type → Type} [Monad m] [LawfulMonad m] {γ δ : Type} (F : γ → δ)
    {a : δ} {a' : γ} (h : a = F a') : (pure a : m δ) = F <$> pure a' := by
  rw [map_pure, h]

theorem mkS_ite_bind {m : Type → Type} [Monad m] {α β : Type} {c : Prop} [Decidable c]
    (x y : m α) (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

theorem mkS_if_pos {α : Sort _} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by simp [hc]

theorem mkS_if_neg {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [hc]

theorem prfMk_take_map_of_le {α β : Type} {K : Nat} (f : α → β) (l : List α) (h : l.length ≤ K) :
    List.take K (List.map f l) = List.map f l := List.take_of_length_le (by simpa using h)

theorem prfMk_any_sid_iff {S : Setup} (l : List (SessionId S)) (P : sessionIdTy.denote → Bool)
    (sid : SessionId S) (hP : ∀ x, P (sessionIdToVal x) = (sid == x)) :
    (l.map sessionIdToVal).any P = l.contains sid := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.any_cons, hP, ih, List.contains_cons]

theorem finishAuthSendMkC_eval (fhst : Var Γ₁ authHybridStateFixedTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
    (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy))) (isFresh : Expr pqxdhOps Δ .bool)
    (bu : Expr pqxdhOps Δ preKeyBundleTy)
    (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen)) (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen))
    (mks : Expr pqxdhOps Δ msgKeysTy) [h₁ : Ext Γ₁ Δ] (env : Env Δ)
    (hst : AuthHybridStateFixed S) (sidv : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes) (drKeyv : DRKey) (rk1v mkSeedv ck1_1v : Bytes)
    (spqrSaltv? : Option Bytes) (pqMsgv msgPlainv : Bytes) (mk : MessageKeys)
    (hhst : Env.get env (h₁.wk fhst) = authHybridStateFixedToVal hst)
    (hsid : sid.eval env = sessionIdToVal sidv) (huE : uE.eval env = principalEntryToVal uEntry)
    (hpp : pp.eval env = peerPrincipal?.map (Prod.map id principalEntryToVal))
    (hfr : isFresh.eval env = mkFreshPeer peerPrincipal?)
    (hbu : bu.eval env = preKeyBundleToVal bundle) (hm : m01.eval env = (m0, m1))
    (hk : keys6.eval env = (ekASk, (ekAPk, (ss, (kemCt, (ephASk, ephAPk))))))
    (hdr : drKey.eval env = drKeyToVal drKeyv) (hrk : rk1.eval env = rk1v)
    (hms : mkSeed.eval env = mkSeedv) (hck : ck1_1.eval env = ck1_1v)
    (hsa : spqrSalt?.eval env = spqrSaltv?) (hpq : pqMsg.eval env = pqMsgv)
    (hpl : msgPlain.eval env = msgPlainv) (hmk : mks.eval env = msgKeysToVal mk)
    (hB : AuthListsBounded K hst) :
    (finishAuthSendMkC S K fhst sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1
        spqrSalt? pqMsg msgPlain mks).eval env =
      Prod.map authRespToVal authHybridStateFixedToVal <$>
        finishAuthSendMkPrim S sidv uEntry peerPrincipal? bundle m0 m1 ekASk ekAPk ss kemCt
          ephASk ephAPk drKeyv rk1v mkSeedv ck1_1v spqrSaltv? pqMsgv msgPlainv hst mk := by
  unfold finishAuthSendMkC finishAuthSendMkPrim
  repeat' (rw [letV_eval]; simp only [v, ahsfHybrid, ahsBase, peIkAPk, pkbIkB, firstMsgADE_eval,
    Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    hhst, hsid, huE, hpp, hfr, hbu, hm, hk, hdr, hrk, hms, hck, hsa, hpq, hpl, hmk])
  simp only [bindV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    queryPrim_eval, evalPrimQ, evalPrimOp, valToMsgKeys_msgKeysToVal, principalEntryToVal,
    preKeyBundleToVal, bundleV, map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro ct
  rw [finishAuthHybridSendC_eval S K _ _ _ sidv uEntry peerPrincipal? (mkFreshPeer peerPrincipal?)
    bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk drKeyv rk1v [] mkSeedv ck1_1v spqrSaltv?
    pqMsgv mk (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqMsgv) ct msgPlainv
    hst.toAuthHybridState.base.roCache hst.toAuthHybridState.base.rootRoCache hst.toAuthHybridState
    (by simp) (by simp [Expr.eval, asRoCache, asRootRoCache, principalEntryToVal,
      preKeyBundleToVal, bundleV]) hB.spkBundles_le hB.principals_le hB.opkEntries_le]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  apply bind_congr
  intro r
  simp [ahsfRecvCount, ahsfMkSaltCache, Expr.eval, hhst]

private theorem mkS_caseOptV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ υ : PT} (e : Expr pqxdhOps Γ (.opt τ)) (kNone : Comp pqxdhOps I Γ υ)
    (kSome : Var (τ :: Γ) τ → Comp pqxdhOps I (τ :: Γ) υ) (env : Env Γ)
    (val : Option τ.denote) :
    e.eval env = val →
    (caseOptV e kNone kSome).eval env =
      match val with | none => kNone.eval env | some a => (kSome .zero).eval (.cons a env) := by
  intro h
  subst h
  exact caseOptV_eval e kNone kSome env

private theorem mkS_iteC_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {υ : PT} (c : Expr pqxdhOps Γ .bool) (t e : Comp pqxdhOps I Γ υ)
    (env : Env Γ) (b : Bool) (h : c.eval env = b) :
    (Comp.ite c t e).eval env = (if b then t.eval env else e.eval env) := by
  simp only [Comp.eval, h]

private theorem mkS_queryPrim_eq {Γ : List PT} {t : PTag}
    (arg : Expr pqxdhOps Γ t.dom) (env : Env Γ) (val : t.dom.denote) (h : arg.eval env = val) :
    (queryPrim t arg).eval env = evalPrimOp t val := by
  simp only [queryPrim_eval, h, evalPrimQ]

private theorem mkS_sendGuardE_eval {Γ : List PT} (opk : Bool) (x : Expr pqxdhOps Γ sendQTy)
    (env : Env Γ) (u i : Nat) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hx : x.eval env = (u, (i, (preKeyBundleToVal bundle, (m0, m1))))) :
    (sendGuardE opk x).eval env = (if opk then bundle.opkB?.isNone else bundle.opkB?.isSome) := by
  cases opk <;> cases h : bundle.opkB? <;>
    simp [sendGuardE, pkbOpkB?, Expr.eval, hx, preKeyBundleToVal, bundleV, h]

private theorem mkS_sendSidE_eval {Γ : List PT} (opk : Bool) (x : Expr pqxdhOps Γ sendQTy)
    (env : Env Γ) (u i : Nat) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hx : x.eval env = (u, (i, (preKeyBundleToVal bundle, (m0, m1))))) :
    (if opk then Expr.inl (.pair (.fst x) (.fst (.snd x)))
      else .inr (.inl (.pair (.fst x) (.fst (.snd x)))) : Expr pqxdhOps Γ sessionIdTy).eval env =
    (if opk then Sum.inl (u, i) else Sum.inr (Sum.inl (u, i))) := by
  cases opk <;> simp [Expr.eval, hx]

private theorem mkS_usedSend_eval {Γ₁' Γ₂' Δ' : List PT}
    (st : Var Γ₁' authStateTy) (sid : Var Γ₂' sessionIdTy)
    [h₁' : Ext Γ₁' Δ'] [h₂' : Ext Γ₂' Δ'] (env : Env Δ')
    (baseSt : AuthState S) (sidv : SessionId S)
    (hst : Env.get env (h₁'.wk st) = authStateToVal baseSt)
    (hsid : Env.get env (h₂'.wk sid) = sessionIdToVal sidv)
    (hLen : baseSt.usedSendSessions.length ≤ K) :
    (eAny K (asUsedSendSessions (v st)) fun e => sidEq (v e) (v sid)).eval env =
      baseSt.usedSendSessions.contains sidv := by
  have hTake := prfMk_take_map_of_le sessionIdToVal baseSt.usedSendSessions hLen
  simp only [eAny, asUsedSendSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    hst, authStateToVal, hTake]
  refine prfMk_any_sid_iff _ _ _ fun y => ?_
  have hEq := sidEq_eval (.var .zero) (.var (.succ (h₂'.wk sid)))
    (.cons (sessionIdToVal y) env) y sidv rfl (by simp [Expr.eval, Env.get_succ, hsid])
  change (sidEq (.var .zero) (.var (.succ (h₂'.wk sid)))).eval
    (.cons (sessionIdToVal y) env) = (sidv == y)
  rw [hEq, BEq.comm]

private theorem mkS_isFreshE_eval {Γ₁' Δ' : List PT}
    (pp : Var Γ₁' (.opt (.prod .nat principalEntryTy)))
    [h₁' : Ext Γ₁' Δ'] (env : Env Δ') (peerPrincipal? : Option (Nat × PrincipalEntry))
    (hpp : Env.get env (h₁'.wk pp) = peerPrincipal?.map (Prod.map id principalEntryToVal)) :
    (eCaseOpt (v pp) (.bool false) fun p => .not (peCorrupted (.snd (v p)))).eval env =
      mkFreshPeer peerPrincipal? := by
  rcases peerPrincipal? with _ | ⟨pIdx, pEntry⟩ <;>
    simp [eCaseOpt, mkFreshPeer, peCorrupted, v, Expr.eval, Ext.refl_wk, hpp,
      Prod.map, principalEntryToVal]

private theorem mkS_pqspkHonE_eval {Γ₁' Γ₂' Γ₃' Δ' : List PT}
    (pp : Var Γ₁' (.opt (.prod .nat principalEntryTy)))
    (st : Var Γ₂' authStateTy) (bu : Var Γ₃' preKeyBundleTy)
    [h₁' : Ext Γ₁' Δ'] [h₂' : Ext Γ₂' Δ'] [h₃' : Ext Γ₃' Δ'] (env : Env Δ')
    (peerPrincipal? : Option (Nat × PrincipalEntry))
    (baseSt : AuthState S) (bundle : PreKeyBundleInput)
    (hpp : Env.get env (h₁'.wk pp) = peerPrincipal?.map (Prod.map id principalEntryToVal))
    (hst : Env.get env (h₂'.wk st) = authStateToVal baseSt)
    (hbu : Env.get env (h₃'.wk bu) = preKeyBundleToVal bundle)
    (hSpk : baseSt.spkBundles.length ≤ K) :
    (eCaseOpt (v pp) (.bool false) fun p =>
      eAny K (asSpkBundles (v st)) fun b =>
        .and (natEq (.fst (.fst (v b))) (.fst (v p)))
          (bytesBeq 1568 (sbPqspkPk (.snd (v b))) (pkbPqspkB (v bu)))).eval env =
      (peerPrincipal?.map (fun p =>
        baseSt.spkBundles.any
          (fun ((u, _), b) => u == p.1 && b.pqspkPk == bundle.pqspkB))).getD false := by
  have hTakeS := prfMk_take_map_of_le (Prod.map id spkBundleEntryToVal) baseSt.spkBundles hSpk
  rcases peerPrincipal? with _ | ⟨pIdx, pEntry⟩
  · simp [eCaseOpt, v, Expr.eval, hpp]
  · simp [eCaseOpt, eAny, asSpkBundles, sbPqspkPk, pkbPqspkB, natEq_eval, bytesBeq_eval, v,
      Expr.eval, Ext.step_wk, Ext.refl_wk, hpp, hst, hbu, authStateToVal, hTakeS, List.any_map,
      Function.comp_def, Prod.map, spkBundleEntryToVal, preKeyBundleToVal, bundleV]

private theorem mkS_dh4OptC_eval {Γ₁' Γ₂' Δ' : List PT}
    (bu : Var Γ₁' preKeyBundleTy) (ekASk : Var Γ₂' (B 32))
    [h₁' : Ext Γ₁' Δ'] [h₂' : Ext Γ₂' Δ'] (env : Env Δ')
    (bundle : PreKeyBundleInput) (ekv : Bytes)
    (hbu : Env.get env (h₁'.wk bu) = preKeyBundleToVal bundle)
    (hek : Env.get env (h₂'.wk ekASk) = ekv) :
    (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun oP =>
      bindV (queryPrim .x25519 (.pair (v ekASk) (.snd (v oP)))) fun d4 =>
      .ret (.some (v d4)) : Comp pqxdhOps pqPrimIface Δ' (.opt (B 32))).eval env =
    Option.casesOn bundle.opkB? (pure none) (fun (_, opkPk) => do
      let d4 ← primQ (.x25519 ekv opkPk)
      pure (some d4)) := by
  cases hOpkB : bundle.opkB? with
  | none =>
    simp [caseOptV, pkbOpkB?, v, Comp.eval, Expr.eval, hbu, preKeyBundleToVal, bundleV, hOpkB]
  | some oP =>
    rcases oP with ⟨opkId, opkPk⟩
    simp only [caseOptV, bindV, pkbOpkB?, v, Comp.eval, Expr.eval, queryPrim_eval, evalPrimQ,
      Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hbu, hek, preKeyBundleToVal,
      bundleV, hOpkB]

private theorem allocSendSlotE_eval {Γ : List PT}
    (ss : Expr pqxdhOps Γ authSlotStateTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (env : Env Γ) (ssv : AuthSlotState) (s : SessionId S)
    (hss : ss.eval env = authSlotStateToVal ssv)
    (hsid : sid.eval env = sessionIdToVal s) :
    (allocSendSlotE ss sid).eval env = Prod.map id authSlotStateToVal (ssv.allocSend s) := by
  simp only [allocSendSlotE, eLet2, eLet, eCaseSum, eCaseOpt, assNext, assSendOpk,
    assSendNoOpk, assRecv, assMk, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, hss, hsid, authSlotStateToVal, AuthSlotState.allocSend]
  cases s with
  | sendOPK u i =>
    simp only [sessionIdToVal, sidV]
    cases ssv.sendOpkTbl u.1 i.1 <;> rfl
  | sendNoOPK u i =>
    simp only [sessionIdToVal, sidV]
    cases ssv.sendNoOpkTbl u.1 i.1 <;> rfl
  | recvOPK _ _ _ => rfl
  | recvNoOPK _ _ _ => rfl

private def mkSendCont (secb : Bool) (idx : Nat) (sc : Bool)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) :
    PreparedAuthSend S → OracleComp PrimBaseSpec prfMkStepPreTy.denote
  | .done resp hst' => pure (mkPreToVal secb idx sc (.inl (resp, hst')))
  | .idealMk uEntry peerPrincipal? ekASk ekAPk ss kemCt ephASk ephAPk
      drKey rk1 spqrSalt? pqRatchetMsg msgPlain =>
    mkPreToVal secb idx sc <$> (do
      let (sIdx, slots') := hst.slots.allocSend sid
      let hst' := { hst with slots := slots' }
      if !sc && (sIdx == idx) then
        let ck1_1 ← embedUnif sampleBytes32
        return .inr (spqrSalt?, .send hst' sid uEntry peerPrincipal? bundle m0 m1 ekASk ekAPk ss
          kemCt ephASk ephAPk drKey rk1 ck1_1 spqrSalt? pqRatchetMsg msgPlain)
      else if decide (sIdx < idx) then
        let ck1_1 ← embedUnif sampleBytes32
        let deriveMessageKeys ← embedUnif sampleMessageKeys80
        let res ← finishAuthSendMkPrim S sid uEntry peerPrincipal? bundle m0 m1
          ekASk ekAPk ss kemCt ephASk ephAPk drKey rk1 [] ck1_1
          spqrSalt? pqRatchetMsg msgPlain hst' deriveMessageKeys
        return .inl res
      else
        let mkSeed ← embedUnif sampleBytes32
        let ck1_1 ← embedUnif sampleBytes32
        let deriveMessageKeys ← primQ (.deriveMsgKeys mkSeed spqrSalt?)
        let res ← finishAuthSendMkPrim S sid uEntry peerPrincipal? bundle m0 m1
          ekASk ekAPk ss kemCt ephASk ephAPk drKey rk1 mkSeed ck1_1
          spqrSalt? pqRatchetMsg msgPlain hst' deriveMessageKeys
        return .inl res)

private theorem mkSendPre_map_eq (secb : Bool) (idx : Nat) (sc : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) :
    mkPreToVal secb idx sc <$> mkSendPre S idx sid u bundle m0 m1 hst sc =
      (prepareAuthSendMkPrim S sid u bundle m0 m1 hst >>=
        mkSendCont S secb idx sc sid bundle m0 m1 hst) := by
  unfold mkSendPre
  rw [map_bind]
  exact congrArg _ (funext fun r => by cases r <;> simp [mkSendCont])

private theorem mkS_ite_eq {α : Type _} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {t₁ e₁ t₂ e₂ : α} (hc : c₁ ↔ c₂) (ht : c₁ → t₁ = t₂) (he : ¬ c₁ → e₁ = e₂) :
    (if c₁ then t₁ else e₁) = (if c₂ then t₂ else e₂) := by
  by_cases h : c₁
  · simp only [h, hc.mp h, ↓reduceIte]
    exact ht h
  · have h₂ : ¬ c₂ := fun h' => h (hc.mpr h')
    simp only [h, h₂, ↓reduceIte]
    exact he h

syntax "mks_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| mks_eval [$extra,*]) =>
    `(tactic| simp only [v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk,
      Env.get_succ, Env.get_zero, drKeyToVal, drKeyV, preKeyBundleToVal, bundleV,
      principalEntryToVal, authStateToVal, authHybridStateFixedToVal,
      authHybridStateFixedWithSlotsToVal,
      mkSendCont, mkPreToVal, mkCoreToVal, MkCont.toVal, mkcMk, ahsfMk,
      ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, finishSendArgsToVal, litB_eval,
      List.map_nil, firstMsgADE_eval, peIkAPk, pkbIkB, pkbSpkB,
      natEq_eval, natLt_expr_eval, bytesBeq_eval, boolOr_eval, isSomeE_eval,
      Option.isSome_map, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      mkS_ite_bind, pure_bind, map_pure, bne, $extra,*])

local macro "mk_s32" x:ident : tactic =>
  `(tactic| (rw [bindV_eval, samplePrim_bytes32_eval]; (try simp only [bind_assoc])
             refine bind_congr fun $x => ?_))

local macro "mk_q" arg:term " => " x:ident : tactic =>
  `(tactic| (rw [bindV_eval, mkS_queryPrim_eq _ _ $arg
               (by simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
                 peSecIKA0, pkbIkB, pkbSpkB, pkbSpkSig, pkbPqspkB, pkbPqspkSig, encEC_eval,
                 encKEM_eval, preKeyBundleToVal, bundleV, principalEntryToVal, drKeyToVal, drKeyV])]
             dsimp only [evalPrimOp]; (try simp only [bind_assoc])
             refine bind_congr fun $x => ?_))

set_option maxHeartbeats 1600000 in
private theorem authMkSendPreB_eval_gen (opk : Bool) (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (secb : Bool) (idx : Nat) (sc : Bool) (hst : AuthHybridStateFixed S)
    (u : Fin S.N_id) (i_nat : Nat) (sidv : SessionId S) (b : PreKeyBundleInput) (m0 m1 : Bytes)
    (hcore : Env.get env (h₁.wk core) = mkCoreToVal secb idx sc hst)
    (hx : Env.get env (h₂.wk x) = (u.val, (i_nat, (preKeyBundleToVal b, (m0, m1)))))
    (hSid : (if opk then Sum.inl (u.val, i_nat) else Sum.inr (Sum.inl (u.val, i_nat))) =
      sessionIdToVal sidv)
    (hB : AuthListsBounded K hst) :
    (authMkSendPreB S K opk core x).eval env =
      mkPreToVal secb idx sc <$>
        (if (if opk then b.opkB?.isNone else b.opkB?.isSome) then
          pure (.inl (.noneResp, hst))
        else
          mkSendPre S idx sidv u b m0 m1 hst sc) := by
  have hTakeP := prfMk_take_map_of_le (Prod.map id principalEntryToVal)
    hst.toAuthHybridState.base.principals hB.principals_le
  unfold authMkSendPreB
  rw [letV_eval_eq _ _ _ secb (by simp [v, Expr.eval, hcore, mkCoreToVal])]
  rw [letV_eval_eq _ _ _ idx (by simp [v, Expr.eval, Ext.step_wk, hcore, mkCoreToVal])]
  rw [letV_eval_eq _ _ _ sc (by simp [v, Expr.eval, Ext.step_wk, hcore, mkCoreToVal])]
  rw [letV_eval_eq _ _ _ (authHybridStateFixedToVal hst)
    (by simp [v, Expr.eval, Ext.step_wk, hcore, mkCoreToVal])]
  rw [letV_eval_eq _ _ _ (authSlotStateToVal hst.slots) rfl]
  let noneDoneV : prfMkStepPreTy.denote := mkPreToVal secb idx sc (.inl (.noneResp, hst))
  rw [letV_eval_eq _ _ _ noneDoneV
    (by simp [noneDoneV, v, aNone, Expr.eval, Ext.step_wk, hcore, mkPreToVal, authRespToVal, authRenc])]
  rw [mkS_iteC_eq _ _ _ _ (if opk then b.opkB?.isNone else b.opkB?.isSome)
    (mkS_sendGuardE_eval opk _ _ u.val i_nat b m0 m1 (by simp [v, Expr.eval, Ext.step_wk, hx]))]
  cases hGuard : (if opk then b.opkB?.isNone else b.opkB?.isSome) with
  | true => simp [noneDoneV, v, Comp.eval, Expr.eval]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mkSendPre_map_eq]
    unfold prepareAuthSendMkPrim
    dsimp only
    rw [letV_eval_eq _ _ _ (authHybridStateToVal hst.toAuthHybridState) rfl]
    rw [letV_eval_eq _ _ _ (authStateToVal hst.toAuthHybridState.base) rfl]
    rw [mkS_iteC_eq _ _ _ _ hst.toAuthHybridState.base.hasWonAuth rfl]
    cases hWon : hst.toAuthHybridState.base.hasWonAuth with
    | true => simp [noneDoneV, mkSendCont, v, Comp.eval, Expr.eval, Ext.step_wk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [letV_eval_eq _ _ _ (preKeyBundleToVal b) (by simp [v, Expr.eval, Ext.step_wk, hx])]
      rw [letV_eval_eq _ _ _ m0 (by simp [v, Expr.eval, Ext.step_wk, hx])]
      rw [letV_eval_eq _ _ _ m1 (by simp [v, Expr.eval, Ext.step_wk, hx])]
      rw [letV_eval_eq _ _ _ (sessionIdToVal sidv)
        (by rw [mkS_sendSidE_eval opk _ _ u.val i_nat b m0 m1 (by simp [v, Expr.eval, Ext.step_wk, hx]), hSid])]
      rw [mkS_iteC_eq _ _ _ _ (m0.length != m1.length) (by simp [v, natEq_eval, bytesLen_eval, Expr.eval, bne])]
      cases hLen : (m0.length != m1.length) with
      | true => simp [noneDoneV, mkSendCont, v, Comp.eval, Expr.eval, Ext.step_wk]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [mkS_iteC_eq _ _ _ _ (hst.toAuthHybridState.base.usedSendSessions.contains sidv)
          (mkS_usedSend_eval S K _ _ _ hst.toAuthHybridState.base sidv rfl rfl hB.usedSendSessions_le)]
        cases hUsed : hst.toAuthHybridState.base.usedSendSessions.contains sidv with
        | true => simp [noneDoneV, mkSendCont, v, Comp.eval, Expr.eval, Ext.step_wk]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [mkS_caseOptV_eq _ _ _ _
            ((hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val)).map
              (Prod.map id principalEntryToVal))
            (by simp [eFind, asPrincipals, natEq_eval, v, Expr.eval, Ext.step_wk,
              hx, authStateToVal, hTakeP, List.find?_map, Prod.map])]
          cases hFindU : hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp [noneDoneV, mkSendCont, v, Comp.eval, Expr.eval, Ext.step_wk]
          | some uP =>
            rcases uP with ⟨uIdx, uEntry⟩
            dsimp only [Option.map, Prod.map, id_eq]
            rw [letV_eval_eq _ _ _ (principalEntryToVal uEntry) rfl]
            rw [bindV_eval, findHonestC_eval S _ _ _ hst.toAuthHybridState.base rfl hB.principals_le,
              show (pkbIkB (v _)).eval _ = b.ikB by mks_eval []]
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
            apply bind_congr
            intro peerPrincipal?
            rw [letV_eval_eq _ _ _ (mkFreshPeer peerPrincipal?) (mkS_isFreshE_eval _ _ peerPrincipal? rfl)]
            rw [mkS_iteC_eq _ _ _ _ (!mkFreshPeer peerPrincipal? && (m0 != m1)) (by mks_eval [])]
            rw [mkS_ite_bind]
            refine mkS_ite_eq Iff.rfl (fun _ => by dsimp only [noneDoneV]; mks_eval []) fun _ => ?_
            let msgPlain : Bytes :=
              if mkFreshPeer peerPrincipal? then (if hst.toAuthHybridState.base.secb then m1 else m0) else m0
            rw [letV_eval_eq _ _ _ msgPlain rfl]
            rw [bindV_eval, koskBundleOkC_eval S K _ _ _ hst.toAuthHybridState.base b rfl rfl
              hB.advKeys_le hB.principals_le hB.spkBundles_le hB.opkEntries_le]
            simp only [bind_assoc]
            apply bind_congr
            intro koskOk
            rw [mkS_iteC_eq _ _ _ _ (!koskOk) rfl]
            cases koskOk with
            | false =>
              dsimp only [noneDoneV]
              mks_eval []
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              mk_s32 ekASk
              mk_s32 kemCoins
              mk_s32 ephASk
              mk_s32 spqrCoins
              rw [bindV_eval, resolveSigPkC_eval S _ _ _ hst.toAuthHybridState.base rfl hB.principals_le,
                show (pkbIkB (v _)).eval _ = b.ikB by mks_eval []]
              (try simp only [bind_assoc])
              apply bind_congr
              intro sigPkB
              mk_q (sigPkB, (encodeEC b.spkB, b.spkSig)) => v1
              mk_q (sigPkB, (encodeKEM b.pqspkB, b.pqspkSig)) => v2
              rw [mkS_iteC_eq _ _ _ _ (!(v1 && v2)) (by mks_eval [])]
              cases hv : (v1 && v2) with
              | false => simp [noneDoneV, mkSendCont, v, Comp.eval, Expr.eval, Ext.step_wk]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                mk_q (b.pqspkB, kemCoins) => enc?
                rw [mkS_caseOptV_eq _ _ _ _ enc? rfl]
                cases enc? with
                | none => simp [noneDoneV, mkSendCont, v, Comp.eval, Expr.eval, Ext.step_wk]
                | some scP =>
                  rcases scP with ⟨ss, kemCt⟩
                  dsimp only
                  rw [letV_eval_eq _ _ _ ss rfl, letV_eval_eq _ _ _ kemCt rfl]
                  mk_q ekASk => ekAPk
                  mk_q ephASk => ephAPk
                  rw [bindV_eval, checkBundleSpkHonIdealC_eval S _ _ _ hst.toAuthHybridState.base b
                    rfl rfl hB.principals_le hB.spkBundles_le]
                  (try simp only [bind_assoc])
                  apply bind_congr
                  intro spkHonIdeal
                  let pqspkHon : Bool :=
                    (peerPrincipal?.map (fun p => hst.toAuthHybridState.base.spkBundles.any
                      (fun ((u, _), x) => u == p.1 && x.pqspkPk == b.pqspkB))).getD false
                  rw [letV_eval_eq _ _ _ pqspkHon
                    (mkS_pqspkHonE_eval S K _ _ _ _ peerPrincipal? hst.toAuthHybridState.base b
                      rfl rfl rfl hB.spkBundles_le)]
                  let isFreshPeer := mkFreshPeer peerPrincipal?
                  let isIdealSend : Bool :=
                    isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
                  rw [letV_eval_eq _ _ _ isIdealSend (by mks_eval [isIdealSend, isFreshPeer])]
                  rw [letV_eval_eq _ _ _ (ekASk, (ekAPk, (ss, (kemCt, (ephASk, ephAPk))))) rfl]
                  rw [mkS_iteC_eq _ _ _ _ isIdealSend rfl]
                  change _ = ((if isIdealSend = true then (_ : OracleComp PrimBaseSpec _) else _) >>=
                    mkSendCont S secb idx sc sidv b m0 m1 hst)
                  cases hIdeal : isIdealSend with
                  | true =>
                    simp only [↓reduceIte, bind_assoc]
                    rw [bindV_eval, samplePrim_drKey96_eval]
                    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
                    apply bind_congr
                    intro drKey
                    mk_s32 rk1
                    mk_q (drKey.pqrKey, spqrCoins) => sp?
                    rw [mkS_caseOptV_eq _ _ _ _ sp? rfl]
                    cases sp? with
                    | none =>
                      dsimp only [noneDoneV]
                      mks_eval []
                    | some sp =>
                      rcases sp with ⟨pqrStA, spqrSalt?, pqRatchetMsg⟩
                      simp only [pure_bind, mkSendCont]
                      let sIdx := (hst.slots.allocSend sidv).1
                      let slots' := (hst.slots.allocSend sidv).2
                      let hst' : AuthHybridStateFixed S := { hst with slots := slots' }
                      have hB' : AuthListsBounded K hst' := ⟨hB.toAuthHybridListsBounded, hB.mkSaltCache_le⟩
                      rw [letV_eval_eq _ _ _ spqrSalt? rfl, letV_eval_eq _ _ _ pqRatchetMsg rfl]
                      rw [letV_eval_eq _ _ _ (sIdx, authSlotStateToVal slots')
                        (allocSendSlotE_eval S _ _ _ hst.slots sidv rfl rfl)]
                      rw [letV_eval_eq _ _ _ sIdx rfl]
                      rw [letV_eval_eq _ _ _ (authHybridStateFixedToVal hst') (by mks_eval [hst'])]
                      rw [mkS_iteC_eq _ _ _ _ (!sc && (sIdx == idx)) (by mks_eval [])]
                      refine mkS_ite _ Iff.rfl (fun _ => ?_) (fun _ => ?_)
                      · rw [bindV_eval, samplePrim_bytes32_eval]
                        exact mkS_peelS _ rfl fun ck1_1 => mkS_pure _ (by
                          dsimp only [msgPlain]
                          mks_eval [hst', sIdx, slots', mkFreshPeer]
                          rfl)
                      · rw [mkS_iteC_eq _ _ _ _ (decide (sIdx < idx)) (by mks_eval []; rfl)]
                        refine mkS_ite _ Iff.rfl (fun _ => ?_) (fun _ => ?_)
                        · rw [bindV_eval, samplePrim_bytes32_eval]
                          refine mkS_peelS _ rfl fun ck1_1 => ?_
                          rw [bindV_eval, samplePrim_msgKeys80_eval]
                          refine mkS_peel _ msgKeysToVal rfl fun mk => ?_
                          rw [bindV_eval]
                          refine mkS_peel _ (Prod.map authRespToVal authHybridStateFixedToVal) ?_
                            fun ⟨r, h'⟩ => mkS_pure _ (by mks_eval [Prod.map])
                          apply finishAuthSendMkC_eval S K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst'
                            sidv uEntry peerPrincipal? b m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
                            drKey rk1 [] ck1_1 spqrSalt? pqRatchetMsg msgPlain mk
                          all_goals first | exact hB' | mks_eval []
                        · rw [bindV_eval, samplePrim_bytes32_eval]
                          refine mkS_peelS _ rfl fun mkSeed => ?_
                          rw [bindV_eval, samplePrim_bytes32_eval]
                          refine mkS_peelS _ rfl fun ck1_1 => ?_
                          rw [bindV_eval, mkS_queryPrim_eq _ _ (mkSeed, spqrSalt?) rfl]
                          dsimp only [evalPrimOp]
                          refine mkS_peel _ msgKeysToVal rfl fun mk => ?_
                          rw [bindV_eval]
                          refine mkS_peel _ (Prod.map authRespToVal authHybridStateFixedToVal) ?_
                            fun ⟨r, h'⟩ => mkS_pure _ (by mks_eval [Prod.map])
                          apply finishAuthSendMkC_eval S K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst'
                            sidv uEntry peerPrincipal? b m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
                            drKey rk1 mkSeed ck1_1 spqrSalt? pqRatchetMsg msgPlain mk
                          all_goals first | exact hB' | mks_eval []
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
                    mk_q (uEntry.secIKA0, b.spkB) => dh1
                    mk_q (ekASk, b.ikB) => dh2
                    mk_q (ekASk, b.spkB) => dh3
                    rw [bindV_eval, mkS_dh4OptC_eval _ _ _ b ekASk rfl rfl]
                    apply bind_congr
                    intro dh4?
                    let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
                    rw [letV_eval_eq _ _ _ secrets (by simp [secrets, v, buildSecretsE_eval, Expr.eval,
                      Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero])]
                    rw [bindV_eval, hkdfRoC_eval S K _ _ _ hst.toAuthHybridState.base rfl hB.roCache_le]
                    simp only [v, Expr.eval, map_eq_bind_pure_comp, bind_assoc, pure_bind,
                      Function.comp_def, Prod.map]
                    apply bind_congr
                    intro ⟨drKey, roCache'⟩
                    rw [letV_eval_eq _ _ _ (drKeyToVal drKey) rfl,
                      letV_eval_eq _ _ _ (roCache'.map (Prod.map id drKeyToVal)) rfl]
                    mk_q (ephASk, b.spkB) => dhRatchet
                    rw [bindV_eval, rootRoC_eval S K _ _ _ _ hst.toAuthHybridState.base rfl hB.rootRoCache_le]
                    mks_eval []
                    try simp only [bind_assoc]
                    apply bind_congr
                    intro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
                    rw [letV_eval_eq _ _ _ rk1 rfl, letV_eval_eq _ _ _ ck1_0 rfl,
                      letV_eval_eq _ _ _ rootRoCache' rfl]
                    mk_q ck1_0 => mkSeed
                    mk_q ck1_0 => ck1_1
                    mk_q (drKey.pqrKey, spqrCoins) => sp?
                    rw [mkS_caseOptV_eq _ _ _ _ sp? rfl]
                    cases sp? with
                    | none =>
                      dsimp only [noneDoneV]
                      mks_eval []
                    | some sp =>
                      rcases sp with ⟨pqrStA, spqrSalt?, pqRatchetMsg⟩
                      dsimp only
                      rw [letV_eval_eq _ _ _ spqrSalt? rfl, letV_eval_eq _ _ _ pqRatchetMsg rfl]
                      rw [bindV_eval, mkS_queryPrim_eq _ _ (mkSeed, spqrSalt?) rfl]
                      dsimp only [evalPrimOp]
                      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
                      apply bind_congr
                      intro mks
                      rw [letV_eval_eq _ _ _ (firstMsgAD uEntry.ikAPk b.ikB ekAPk pqRatchetMsg |> fun _ =>
                        firstMsgAD uEntry.ikAPk b.ikB ephAPk pqRatchetMsg) (by mks_eval [])]
                      rw [bindV_eval, mkS_queryPrim_eq _ _
                        (msgKeysToVal mks, (firstMsgAD uEntry.ikAPk b.ikB ephAPk pqRatchetMsg, msgPlain))
                        (by mks_eval [])]
                      dsimp only [evalPrimOp]
                      rw [valToMsgKeys_msgKeysToVal]
                      try simp only [bind_assoc]
                      apply bind_congr
                      intro aeadCt
                      rw [bindV_eval, finishAuthHybridSendC_eval S K _ _ _ sidv uEntry peerPrincipal?
                        isFreshPeer b m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk drKey rk1 ck1_0 mkSeed
                        ck1_1 spqrSalt? pqRatchetMsg mks (firstMsgAD uEntry.ikAPk b.ikB ephAPk pqRatchetMsg)
                        aeadCt msgPlain roCache' rootRoCache' hst.toAuthHybridState rfl
                        (by mks_eval [isFreshPeer]) hB.spkBundles_le hB.principals_le hB.opkEntries_le]
                      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
                      apply bind_congr
                      intro ⟨resp, hst'⟩
                      mks_eval []

theorem authMkSendPreB_eval_opk (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (secb : Bool) (idx : Nat) (sc : Bool) (hst : AuthHybridStateFixed S)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (b : PreKeyBundleInput) (m0 m1 : Bytes)
    (hcore : Env.get env (h₁.wk core) = mkCoreToVal secb idx sc hst)
    (hx : Env.get env (h₂.wk x) = (u.val, (i.val, (preKeyBundleToVal b, (m0, m1)))))
    (hB : AuthListsBounded K hst) :
    (authMkSendPreB S K true core x).eval env =
      mkPreToVal secb idx sc <$> mkPre S idx (.sendOPK u i b m0 m1) hst sc := by
  simpa [mkPre] using
    authMkSendPreB_eval_gen S K true core x env secb idx sc hst u i.val (.sendOPK u i) b m0 m1
      hcore hx rfl hB

theorem authMkSendPreB_eval_noopk (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (env : Env Δ)
    (secb : Bool) (idx : Nat) (sc : Bool) (hst : AuthHybridStateFixed S)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (b : PreKeyBundleInput) (m0 m1 : Bytes)
    (hcore : Env.get env (h₁.wk core) = mkCoreToVal secb idx sc hst)
    (hx : Env.get env (h₂.wk x) = (u.val, (i.val, (preKeyBundleToVal b, (m0, m1)))))
    (hB : AuthListsBounded K hst) :
    (authMkSendPreB S K false core x).eval env =
      mkPreToVal secb idx sc <$> mkPre S idx (.sendNoOPK u i b m0 m1) hst sc := by
  simpa [mkPre] using
    authMkSendPreB_eval_gen S K false core x env secb idx sc hst u i.val (.sendNoOPK u i) b m0 m1
      hcore hx rfl hB

end Iface

end SignalPqxdh.Security.ReductionDsl.AuthPrf
