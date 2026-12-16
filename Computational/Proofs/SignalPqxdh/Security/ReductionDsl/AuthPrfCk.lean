/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# Evaluation Equivalence and Wiring for `prfCkRedProg`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 100000
namespace SignalPqxdh.Security.ReductionDsl.AuthPrf

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.AuthSubHops1to3
open RoKem FgGapDh OracleSpec OracleComp

@[simp] theorem authCodec_rdec_authRespToVal {S : Setup} (q : AuthQuery S) (r : AuthResponse) :
    (authCodec S).rdec q (authRespToVal r) = r := authRdec_authRenc r

/-- Bounded state-representation simulation between `simulateQ (handlerImpl h)` over `pqPrimIface` and
    `runWithPrimStep`. -/
theorem simulateQ_prim_map_state_bounded {S : Setup} {σ : PT} {St α : Type} (f : St → σ.denote)
    (Inv : Nat → St → Prop)
    (hMono : ∀ {n m st}, n ≤ m → Inv n st → Inv m st)
    (step : (q : AuthQuery S) → St → OracleComp PrimBaseSpec ((authSpec S).Range q × St))
    (h : Comp pqxdhOps pqPrimIface [σ, authQueryTy] (.prod authRespTy σ)) (K : Nat)
    (hStepEq : ∀ q st, Inv K st → h.eval (.cons (f st) (.cons (authQueryToVal q) .nil)) = Prod.map authRespToVal f <$>
      step q st)
    (hStepInv : ∀ n q st, Inv n st → HoldsOnLeaves (fun x => Inv (n + 1) x.2) (step q st))
    (mx : OracleComp (unifSpec + authSpec S) α) (rem : Nat)
    (hMx : IsQueryBoundP mx (fun q : ℕ ⊕ AuthQuery S => q.isRight =
      true) rem) (n : Nat) (st : St) (hInv : Inv n st) (hBound : n + rem ≤ K) :
    HoldsOnLeaves (fun x => Inv (n + rem) x.2) (runWithPrimStep step mx st) ∧
      (simulateQ (handlerImpl (C := authCodec S) h) mx).run
    (f st) = Prod.map id f <$> runWithPrimStep step mx st := by
  induction mx using OracleComp.inductionOn generalizing rem n st with
  | pure a => exact ⟨HoldsOnLeaves.pure (hMono (by omega) hInv), rfl⟩
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hMx
    rcases q with uq | gq
    · have hCont : ∀ u, IsQueryBoundP (k u) (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) rem := fun u => by
        simpa using hMx.2 u
      change HoldsOnLeaves (fun x =>
        Inv (n + rem) x.2) (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
        runWithPrimStep step (k u) st) ∧
        ((do let a ← pqPrimIface.fwdU uq; pure (a, f st)) >>= fun x =>
          (simulateQ (handlerImpl (C := authCodec S) h) (k x.1)).run x.2) =
        Prod.map id f <$> (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
          runWithPrimStep step (k u) st)
      refine ⟨HoldsOnLeaves.bind_const _ (fun u => (ih u rem (hCont u) n st hInv hBound).1), ?_⟩
      simp only [pqPrimIface, embedUnif, bind_assoc, pure_bind, map_bind]
      exact bind_congr fun u => (ih u rem (hCont u) n st hInv hBound).2
    · have hPos : 0 < rem := hMx.1.resolve_left (by simp)
      have hCont : ∀ r, IsQueryBoundP (k r) (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) (rem - 1) := fun r => by
        simpa using hMx.2 r
      have hLeaves := hStepInv n gq st hInv
      change HoldsOnLeaves (fun x => Inv (n + rem) x.2) (step gq st >>= fun x => runWithPrimStep step (k x.1) x.2) ∧
        ((do let p ← h.eval (.cons (f st) (.cons (authQueryToVal gq) .nil)); pure ((authCodec S).rdec gq p.1,
          p.2)) >>= fun x' =>
          (simulateQ (handlerImpl (C := authCodec S) h) (k x'.1)).run x'.2) =
        Prod.map id f <$> (step gq st >>= fun x => runWithPrimStep step (k x.1) x.2)
      refine ⟨HoldsOnLeaves.bind hLeaves (fun x hx => by
        rw [← (by omega : (n + 1) + (rem - 1) = n + rem)]
        exact (ih x.1 (rem - 1) (hCont x.1) (n + 1) x.2 hx (by omega)).1), ?_⟩
      rw [hStepEq gq st (hMono (by omega) hInv)]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map,
        authCodec_rdec_authRespToVal]
      exact hLeaves.bind_congr _ _ (fun x hx => by
        simpa [map_eq_bind_pure_comp] using (ih x.1 (rem - 1) (hCont x.1) (n + 1) x.2 hx (by omega)).2)

section PrfCkEval
variable (S : Setup) (K : Nat) {Γ Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

theorem sampCkPairC_eval (ideal : Expr pqxdhOps Δ .bool) (env : Env Δ) :
    (sampCkPairC ideal).eval env = AuthSubHops1to3.sampCkPairPrim (ideal.eval env) := by
  cases h : ideal.eval env <;> simp [sampCkPairC, AuthSubHops1to3.sampCkPairPrim, letV, bindV, v, h, Comp.eval,
    Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, queryPrim_eval, evalPrimQ]
theorem caseOptV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ υ : PT}
    (e : Expr pqxdhOps Γ (.opt τ)) (kNone : Comp pqxdhOps I Γ υ)
    (kSome : Var (τ :: Γ) τ → Comp pqxdhOps I (τ :: Γ) υ) (env : Env Γ) (val : Option τ.denote) :
    e.eval env = val → (caseOptV e kNone kSome).eval env =
      match val with
      | none => kNone.eval env
      | some a => (kSome .zero).eval (.cons a env) := by
  rintro rfl
  exact caseOptV_eval e kNone kSome env
theorem iteC_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {υ : PT}
    (c : Expr pqxdhOps Γ .bool) (t e : Comp pqxdhOps I Γ υ) (env : Env Γ) (b : Bool) (h : c.eval env = b) :
    (Comp.ite c t e).eval env = (if b then t.eval env else e.eval env) := by simp only [Comp.eval, h]
theorem queryPrim_eval_eq {Γ : List PT} {t : PTag} (arg : Expr pqxdhOps Γ t.dom) (env : Env Γ) (val : t.dom.denote)
    (h : arg.eval env = val) :
    (queryPrim t arg).eval env = evalPrimOp t val := by simp only [queryPrim_eval, h, evalPrimQ]
theorem sampAtCkC_eval (idx : Expr pqxdhOps Δ .nat) (chalP : Expr pqxdhOps Δ (.prod (B 32) (B 32)))
    (s : Expr pqxdhOps Δ .nat) (env : Env Δ) :
    (sampAtCkC idx chalP s).eval env = AuthSubHops1to3.sampAtCkPrim (idx.eval env) (chalP.eval env) (s.eval env) := by
  simp only [sampAtCkC, AuthSubHops1to3.sampAtCkPrim, letV_eval, Comp.eval, v, Expr.eval, Ext.refl_wk, Env.get_zero,
    natEq_eval, sampCkPairC_eval, natLt_expr_eval]
  congr 1
theorem sampAtCkC_eval_eq (idx : Expr pqxdhOps Δ .nat) (chalP : Expr pqxdhOps Δ (.prod (B 32) (B 32)))
    (s : Expr pqxdhOps Δ .nat) (env : Env Δ)
    (idxv : Nat) (pv : Bytes × Bytes) (sv : Nat) (hidx : idx.eval env = idxv) (hchal : chalP.eval env =
      pv) (hs : s.eval env = sv) :
    (sampAtCkC idx chalP s).eval env = AuthSubHops1to3.sampAtCkPrim idxv pv sv := by
  rw [← hidx, ← hchal, ← hs]
  exact sampAtCkC_eval idx chalP s env
theorem findHonestC_eval_eq (st : Var Γ authStateTy) [h : Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ)
    (s : AuthState S) (ikv : Bytes)
    (hst : Env.get env (h.wk st) = authStateToVal s) (hik : ik.eval env = ikv) (hPrin : s.principals.length ≤ K) :
    (findHonestC S K st ik).eval env = Option.map
    (Prod.map id principalEntryToVal) <$> findHonestPrincipalPrim S s.principals ikv := by
  rw [← hik]
  exact findHonestC_eval S st ik env s hst hPrin
theorem resolveSigPkC_eval_eq (st : Var Γ authStateTy) [h : Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ)
    (s : AuthState S) (ikv : Bytes)
    (hst : Env.get env (h.wk st) = authStateToVal s) (hik : ik.eval env = ikv) (hPrin : s.principals.length ≤ K) :
    (resolveSigPkC S K st ik).eval env = resolveSigPkPrim S s.principals ikv := by
  rw [← hik]
  exact resolveSigPkC_eval S st ik env s hst hPrin
theorem hkdfRoC_eval_eq (st : Var Γ authStateTy) [h : Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) (env : Env Δ)
    (s : AuthState S) (secv : Bytes)
    (hst : Env.get env (h.wk st) = authStateToVal s) (hsec : sec.eval env = secv) (hRo : s.roCache.length ≤ K) :
    (hkdfRoC K st sec).eval env = Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal)) <$> embedUnif
    (AuthSubHops1to3.evalHkdfRoPure s.roCache secv) := by
  rw [← hsec]
  exact hkdfRoC_eval S K st sec env s hst hRo
theorem rootRoC_eval_eq (st : Var Γ authStateTy) [h : Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) (env : Env Δ)
    (s : AuthState S) (rkv dhv : Bytes)
    (hst : Env.get env (h.wk st) = authStateToVal s) (hrk : rk.eval env = rkv) (hdh : dh.eval env =
      dhv) (hRoot : s.rootRoCache.length ≤ K) :
    (rootRoC K st rk dh).eval env = embedUnif (AuthSubHops1to3.evalRootKdfRoPure s.rootRoCache rkv dhv) := by
  rw [← hrk, ← hdh]
  exact rootRoC_eval S K st rk dh env s hst hRoot

theorem finishAuthRecvCkC_eval (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rc' : Expr pqxdhOps Δ .nat) (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
      (env : Env Δ)
    (msgv : PreKeyMsg) (prepv : PreparedAuthRecvPrim S) (drKeyv : DRKey) (rk1v : Bytes) (spqrSaltv? : Option Bytes)
      (rcv' : Nat) (pv : Bytes × Bytes)
    (hmsg : Env.get env (h₁.wk msg) = preKeyMsgToVal msgv) (hprep : Env.get env (h₂.wk prep) =
      preparedAuthRecvToVal prepv)
    (hdrKey : drKey.eval env = drKeyToVal drKeyv) (hrk1 : rk1.eval env = rk1v) (hspqr : spqrSalt?.eval env =
      spqrSaltv?) (hrc : rc'.eval env = rcv') (hp : p.eval env = pv)
    (hOpk : prepv.finishTag.hstDec.base.opkEntries.length ≤
      K) (hPrin : prepv.finishTag.hstDec.base.principals.length ≤ K)
    (hSentO : prepv.finishTag.hstDec.base.sentOPKEvents.length ≤ K := by
      first
        | exact (‹PreparedRecvBounded _ _›).tag_bounded.sentOPKEvents_le
        | exact (‹RecvTagBounded _ _›).sentOPKEvents_le
        | assumption)
    (hSentN : prepv.finishTag.hstDec.base.sentNoOPKEvents.length ≤ K := by
      first
        | exact (‹PreparedRecvBounded _ _›).tag_bounded.sentNoOPKEvents_le
        | exact (‹RecvTagBounded _ _›).sentNoOPKEvents_le
        | assumption) :
    (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p).eval env =
      Prod.map authRespToVal authHybridStateFixedToVal <$>
    AuthSubHops1to3.finishAuthRecvCkPrim S msgv prepv drKeyv rk1v spqrSaltv? rcv' pv := by
  unfold finishAuthRecvCkC AuthSubHops1to3.finishAuthRecvCkPrim AuthSubHops1to3.finishAuthRecvCkSlotsPrim
  repeat' (rw [letV_eval]; simp only [v, ahsBase, parHstDec, parFinishTag, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, hprep, hdrKey, hrk1, hspqr, hrc, hp, preparedAuthRecvToVal, authHybridStateToVal])
  rw [bindV_eval]
  simp only [Expr.eval, queryPrim_eval, evalPrimQ, Env.get_succ, Env.get_zero, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]
  apply bind_congr
  intro _
  rw [letV_eval]
  simp only [firstMsgADE_eval, pkmHdr, hdrIkAPk, parKEntry, peIkAPk, pkmEphAPk, pkmPqRatchetMsg, Expr.eval,
    Env.get_succ, hmsg, hprep, preKeyMsgToVal, preKeyMsgV, hdrV, preparedAuthRecvToVal, principalEntryToVal]
  rw [bindV_eval]
  simp only [Expr.eval, queryPrim_eval, evalPrimQ, pkmAeadCt, Env.get_succ, Env.get_zero, hmsg, preKeyMsgToVal,
    preKeyMsgV]
  apply bind_congr
  intro pt?
  rw [letV_eval, bindV_eval,
    recvFinishTagRunC_eval S K _ _ _ prepv.finishTag (pt?.map fun pt =>
    (drKeyv, rk1v, pv.2, pt, prepv.hstDec.base.roCache, prepv.hstDec.base.rootRoCache))
    rfl (by cases pt? <;> simp [eCaseOpt, asRoCache, asRootRoCache, Expr.eval, authStateToVal,
      recvFinishResToVal]) hOpk hPrin (fun _ => hSentO) (fun _ => hSentN)]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
  exact bind_congr fun ⟨_, _⟩ => by
    simp only [Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, authHybridStateFixedToVal,
      authHybridStateFixedWithSlotsToVal, authSlotStateToVal]
    rfl

theorem sendGuardE_eval {Γ : List PT} (opk : Bool) (x : Expr pqxdhOps Γ sendQTy) (env : Env Γ) (u i : Nat)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hx : x.eval env = (u, (i, (preKeyBundleToVal bundle, (m0, m1))))) :
    (sendGuardE opk x).eval env = (if opk then bundle.opkB?.isNone else bundle.opkB?.isSome) := by
  cases opk <;> cases h : bundle.opkB? <;> simp [sendGuardE, pkbOpkB?, Expr.eval, hx, preKeyBundleToVal, bundleV, h]

theorem eAny_usedSendSessions_eval (st : Var Γ₁ authStateTy) (sid : Var Γ₂ sessionIdTy) [h₁ : Ext Γ₁ Δ]
    [h₂ : Ext Γ₂ Δ] (env : Env Δ) (baseSt : AuthState S) (sidv : SessionId S)
    (hst : Env.get env (h₁.wk st) = authStateToVal baseSt) (hsid : Env.get env (h₂.wk sid) =
      sessionIdToVal sidv) (hLen : baseSt.usedSendSessions.length ≤ K) :
    (eAny K (asUsedSendSessions (v st)) fun e =>
    sidEq (v e) (v sid)).eval env = baseSt.usedSendSessions.contains sidv := by
  have hTake : (baseSt.usedSendSessions.map sessionIdToVal).take K = baseSt.usedSendSessions.map sessionIdToVal :=
    List.take_of_length_le (by simpa using hLen)
  simp only [eAny, asUsedSendSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, hst, authStateToVal, hTake,
    List.any_map]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_exists_mem_beq]
  refine exists_congr fun s => and_congr_right' ?_
  have hEq := sidEq_eval (.var .zero) (.var (.succ (h₂.wk sid))) (.cons (sessionIdToVal s) env) s sidv rfl (by
    simp [Expr.eval, Env.get_succ, hsid, sessionIdToVal])
  change (sidEq (.var .zero) (.var (.succ (h₂.wk sid)))).eval (.cons (sessionIdToVal s) env) = true ↔ (sidv == s) =
    true
  rw [hEq, BEq.comm]

theorem isFreshE_eval (pp : Var Γ₁ (.opt (.prod .nat principalEntryTy))) [h₁ : Ext Γ₁ Δ] (env : Env Δ)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) :
    Env.get env (h₁.wk pp) = peerPrincipal?.map (Prod.map id principalEntryToVal) →
    (eCaseOpt (v pp) (.bool false) fun p => .not (peCorrupted (.snd (v p)))).eval env =
      match peerPrincipal? with
      | some (_, pEntry) => !pEntry.corrupted
      | none => false := by
  intro hpp
  rcases peerPrincipal? with _ | ⟨_, _⟩
  · simp [eCaseOpt, v, Expr.eval, hpp]
  · simp [eCaseOpt, peCorrupted, v, Expr.eval, Ext.refl_wk, hpp, Prod.map, principalEntryToVal]

theorem pqspkHonE_eval (pp : Var Γ₁ (.opt (.prod .nat principalEntryTy))) (st : Var Γ₂ authStateTy)
    (bu : Var Γ₃ preKeyBundleTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] (env : Env Δ) (peerPrincipal? : Option (Nat × PrincipalEntry))
      (baseSt : AuthState S) (bundle : PreKeyBundleInput)
    (hpp : Env.get env (h₁.wk pp) =
      peerPrincipal?.map (Prod.map id principalEntryToVal)) (hst : Env.get env (h₂.wk st) = authStateToVal baseSt)
    (hbu : Env.get env (h₃.wk bu) = preKeyBundleToVal bundle) (hSpk : baseSt.spkBundles.length ≤ K) :
    (eCaseOpt (v pp) (.bool false) fun p => eAny K (asSpkBundles (v st)) fun b =>
      .and (natEq (.fst (.fst (v b))) (.fst (v p)))
      (bytesBeq 1568 (sbPqspkPk (.snd (v b))) (pkbPqspkB (v bu)))).eval env =
      (peerPrincipal?.map (fun p => baseSt.spkBundles.any (fun ((u, _),
    b) => u == p.1 && b.pqspkPk == bundle.pqspkB))).getD false := by
  have hTakeS : (baseSt.spkBundles.map (Prod.map id spkBundleEntryToVal)).take K =
    baseSt.spkBundles.map (Prod.map id spkBundleEntryToVal) := List.take_of_length_le (by simpa using hSpk)
  rcases peerPrincipal? with _ | ⟨_, _⟩
  · simp [eCaseOpt, v, Expr.eval, hpp]
  · simp [eCaseOpt, eAny, asSpkBundles, sbPqspkPk, pkbPqspkB, natEq_eval, bytesBeq_eval, v, Expr.eval, Ext.step_wk,
      Ext.refl_wk, hpp, hst, hbu, authStateToVal, hTakeS, List.any_map, Function.comp_def, Prod.map,
      spkBundleEntryToVal, preKeyBundleToVal, bundleV]

theorem sendSidE_eval {Γ : List PT} (opk : Bool) (x : Expr pqxdhOps Γ sendQTy) (env : Env Γ) (u i : Nat)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hx : x.eval env = (u, (i, (preKeyBundleToVal bundle, (m0, m1))))) :
    (if opk then Expr.inl (.pair (.fst x) (.fst (.snd x))) else .inr
      (.inl (.pair (.fst x) (.fst (.snd x)))) : Expr pqxdhOps Γ sessionIdTy).eval env =
    (if opk then Sum.inl (u, i) else Sum.inr (Sum.inl (u, i))) := by cases opk <;> simp [Expr.eval, hx]

theorem dh4OptC_eval (bu : Var Γ₁ preKeyBundleTy) (ekASk : Var Γ₂ (B 32)) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (bundle : PreKeyBundleInput) (ekv : Bytes)
    (hbu : Env.get env (h₁.wk bu) = preKeyBundleToVal bundle) (hek : Env.get env (h₂.wk ekASk) = ekv) :
    (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun oP =>
      bindV (queryPrim .x25519 (.pair (v ekASk) (.snd (v oP)))) fun d4 =>
      .ret (.some (v d4)) : Comp pqxdhOps pqPrimIface Δ (.opt (B 32))).eval env =
    Option.casesOn bundle.opkB? (pure none)
    (fun (_, opkPk) => do let d4 ← primQ (.x25519 ekv opkPk); pure (some d4)) := by
  rcases hOpkB : bundle.opkB? with _ | ⟨_, _⟩
  · simp [caseOptV, pkbOpkB?, v, Comp.eval, Expr.eval, hbu, preKeyBundleToVal, bundleV, hOpkB]
  · simp only [caseOptV, bindV, pkbOpkB?, v, Comp.eval, Expr.eval, queryPrim_eval, evalPrimQ, Ext.step_wk,
      Ext.refl_wk, Env.get_succ, Env.get_zero, hbu, hek, preKeyBundleToVal, bundleV, hOpkB]

private theorem allocSendSlotE_eval {Γ : List PT} (ss : Expr pqxdhOps Γ authSlotStateTy)
    (sid : Expr pqxdhOps Γ sessionIdTy) (env : Env Γ) (ssv : AuthSlotState) (sidv : SessionId S)
    (hss : ss.eval env = authSlotStateToVal ssv) (hsid : sid.eval env = sessionIdToVal sidv) :
    (allocSendSlotE ss sid).eval env = Prod.map id authSlotStateToVal (ssv.allocSend sidv) := by
  cases sidv <;> simp only [allocSendSlotE, AuthSlotState.allocSend, eLet2, eLet, eCaseSum, eCaseOpt, assNext,
    assSendOpk, assSendNoOpk, assRecv, assMk, v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hss,
    hsid, authSlotStateToVal, sessionIdToVal, sidV, Prod.map, id_eq]
  · cases ssv.sendOpkTbl _ _ <;> rfl
  · cases ssv.sendNoOpkTbl _ _ <;> rfl

private theorem allocRecvSlotE_eval {Γ : List PT} (ss : Expr pqxdhOps Γ authSlotStateTy) (rc : Expr pqxdhOps Γ .nat)
    (env : Env Γ) (ssv : AuthSlotState) (rcv : Nat)
    (hss : ss.eval env = authSlotStateToVal ssv) (hrc : rc.eval env = rcv) :
    (allocRecvSlotE ss rc).eval env = Prod.map id authSlotStateToVal (ssv.allocRecv rcv) := by
  simp only [allocRecvSlotE, AuthSlotState.allocRecv, eLet2, eLet, eCaseOpt, assNext, assSendOpk, assSendNoOpk,
    assRecv, assMk, v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hss, hrc, authSlotStateToVal]
  cases ssv.recvTbl rcv <;> rfl

private theorem ck_ite_bind {m : Type → Type} [Monad m] {α β : Type} {c : Prop} [Decidable c] (x y : m α)
    (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by split <;> rfl
private theorem ck_ite_eq {α : Type _} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] {t₁ e₁ t₂ e₂ : α} (hc : c₁ ↔ c₂)
    (ht : c₁ → t₁ = t₂) (he : ¬ c₁ → e₁ = e₂) :
    (if c₁ then t₁ else e₁) = (if c₂ then t₂ else e₂) := by
  by_cases h : c₁
  · simp only [h, hc.mp h, ↓reduceIte]
    exact ht h
  · have h₂ : ¬ c₂ := fun h' => h (hc.mpr h')
    simp only [h, h₂, ↓reduceIte]
    exact he h

syntax "ck_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ck_eval [$extra,*]) =>
    `(tactic| simp only [v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
      drKeyToVal, drKeyV, preKeyBundleToVal, bundleV, principalEntryToVal, authStateToVal, authHybridStateFixedToVal,
      authHybridStateFixedWithSlotsToVal, authSlotStateToVal, authRespToVal, authRenc, aNone, ahsfMk, ahsfMkSlots,
      ahsfUpd, ahsfUpdSlots, ahsfRecvCount, ahsfSlots, asRoCache, asRootRoCache, finishSendArgsToVal, litB_eval,
        List.map_nil,
      firstMsgADE_eval, peIkAPk, pkbIkB, pkbSpkB, natEq_eval, bytesBeq_eval, boolOr_eval, isSomeE_eval,
        Option.isSome_map,
      Prod.map, id_eq, pure_bind, map_pure, bne, $extra,*])

local macro "ck_qstep" val:term:max " by " tac:tacticSeq " => " x:ident : tactic =>
  `(tactic| (
    rw [bindV_eval, queryPrim_eval_eq _ _ $val (by $tac)]
    dsimp only [evalPrimOp]
    try simp only [bind_assoc]
    refine bind_congr fun $x => ?_))
local macro "ck_qstep_rfl" val:term:max " => " x:ident : tactic =>
  `(tactic| (
    rw [bindV_eval, queryPrim_eval_eq _ _ $val rfl]
    dsimp only [evalPrimOp]
    try simp only [bind_assoc]
    refine bind_congr fun $x => ?_))
local macro "ck_sbytes" x:ident : tactic =>
  `(tactic| (rw [bindV_eval, samplePrim_bytes32_eval]; (try simp only [bind_assoc]); refine bind_congr fun $x => ?_))
local macro "ck_guard_true" c:term:max "," prf:term : tactic =>
  `(tactic| (rw [iteC_eval_eq _ _ _ _ $c $prf]; rcases _hg : ($c) with _ | _; swap; simp [v, Comp.eval, Expr.eval,
    Ext.step_wk, Prod.map]; simp only [Bool.false_eq_true, ↓reduceIte]))
local macro "ck_guard_false" c:term:max : tactic =>
  `(tactic| (rw [iteC_eval_eq _ _ _ _ (!$c) rfl]; rcases _hg : ($c) with _ | _; simp [v, Comp.eval, Expr.eval,
    Ext.step_wk, Prod.map]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]))

set_option hygiene false in
local macro "ck_send_finish" ck10:term "," roC:term "," rootC:term "," extra:Lean.Parser.Tactic.simpLemma,* :
  tactic =>
  `(tactic| (
  rw [letV_eval_eq _ _ _ spqrSalt? rfl, letV_eval_eq _ _ _ pqRatchetMsg rfl, bindV_eval,
    queryPrim_eval_eq _ _ (mkSeed, spqrSalt?) rfl]
  dsimp only [evalPrimOp]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  apply bind_congr; intro mks
  rw [letV_eval_eq _ _ _ (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg) (by ck_eval []),
    bindV_eval, queryPrim_eval_eq _ _ (msgKeysToVal mks,
      (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg, msgPlain)) (by ck_eval [])]
  dsimp only [evalPrimOp]; rw [valToMsgKeys_msgKeysToVal];
    (try simp only [bind_assoc]); apply bind_congr; intro aeadCt
  rw [bindV_eval,
    finishAuthHybridSendC_eval S K _ _ _ sidv uEntry peerPrincipal? isFreshPeer bundle m0v m1v ekASk ekAPk ssKem kemCt
    ephASk ephAPk
    drKey rk1 $ck10 mkSeed ck1_1 spqrSalt? pqRatchetMsg mks
      (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg) aeadCt msgPlain $roC $rootC s.toAuthHybridState
    rfl (by ck_eval []) hB.spkBundles_le hB.principals_le hB.opkEntries_le]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
  exact bind_congr fun ⟨_, _⟩ => by ck_eval [hfhst, $extra,*]))

set_option maxHeartbeats 1600000 in
theorem authCkSendB_eval (opk : Bool) (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
      [h₄ : Ext Γ₄ Δ] (env : Env Δ)
    (idxv : Nat) (pv : Bytes × Bytes) (s : AuthHybridStateFixed S) (uv : Fin S.N_id) (iv_nat : Nat)
      (sidv : SessionId S)
    (bundle : PreKeyBundleInput) (m0v m1v : Bytes) (hidx : Env.get env (h₁.wk idx) =
      idxv) (hchal : Env.get env (h₂.wk chalP) = pv)
    (hfhst : Env.get env (h₃.wk fhst) = authHybridStateFixedToVal s) (hx : Env.get env (h₄.wk x) = (uv.val,
      (iv_nat, (preKeyBundleToVal bundle, (m0v, m1v)))))
    (hSid : (if opk then Sum.inl (uv.val, iv_nat) else Sum.inr (Sum.inl (uv.val, iv_nat))) =
      sessionIdToVal sidv) (hB : AuthListsBounded K s) :
    (authCkSendB S K opk idx chalP fhst x).eval env =
      Prod.map authRespToVal authHybridStateFixedToVal <$>
        (if (if opk then bundle.opkB?.isNone else bundle.opkB?.isSome) then pure (.noneResp, s)
        else AuthSubHops1to3.authCkSendWithPrim S
    (AuthSubHops1to3.sampAtCkPrim idxv pv) sidv uv bundle m0v m1v s) := by
  have hTakeP : (s.toAuthHybridState.base.principals.map (Prod.map id principalEntryToVal)).take K =
    s.toAuthHybridState.base.principals.map (Prod.map id principalEntryToVal) :=
    List.take_of_length_le (by simpa using hB.principals_le)
  unfold authCkSendB
  rw [letV_eval_eq _ _ _ (authRespToVal .noneResp, authHybridStateFixedToVal s) (by ck_eval [hfhst])]
  ck_guard_true (if opk then bundle.opkB?.isNone else bundle.opkB?.isSome),
    (sendGuardE_eval opk (v x) _ uv.val iv_nat bundle m0v m1v (by simp [v, Expr.eval, Ext.step_wk, hx]))
  unfold AuthSubHops1to3.authCkSendWithPrim
  dsimp only
  rw [letV_eval_eq _ _ _ (authHybridStateToVal s.toAuthHybridState) (by
    simp [v, ahsfHybrid, Expr.eval, Ext.step_wk, hfhst, authHybridStateFixedToVal]),
    letV_eval_eq _ _ _ (authSlotStateToVal s.slots) (by
      simp [v, Expr.eval, Ext.step_wk, hfhst, authHybridStateFixedToVal]),
    letV_eval_eq _ _ _ (authStateToVal s.toAuthHybridState.base) rfl]
  ck_guard_true s.toAuthHybridState.base.hasWonAuth, rfl
  rw [letV_eval_eq _ _ _ (preKeyBundleToVal bundle) (by simp [v, Expr.eval, Ext.step_wk, hx]),
    letV_eval_eq _ _ _ m0v (by simp [v, Expr.eval, Ext.step_wk, hx]), letV_eval_eq _ _ _ m1v (by
      simp [v, Expr.eval, Ext.step_wk, hx]),
    letV_eval_eq _ _ _ (sessionIdToVal sidv) (by
      rw [sendSidE_eval opk _ _ uv.val iv_nat bundle m0v m1v (by simp [v, Expr.eval, Ext.step_wk, hx]), hSid])]
  ck_guard_true (m0v.length != m1v.length), (by simp [v, natEq_eval, bytesLen_eval, Expr.eval, bne])
  ck_guard_true (s.toAuthHybridState.base.usedSendSessions.contains sidv),
    (eAny_usedSendSessions_eval S K _ _ _ s.toAuthHybridState.base sidv rfl rfl hB.usedSendSessions_le)
  rw [caseOptV_eval_eq _ _ _ _ ((s.toAuthHybridState.base.principals.find? (fun (idx,
    _) => idx == uv.val)).map (Prod.map id principalEntryToVal))
    (by
      simp [eFind, asPrincipals, natEq_eval, v, Expr.eval, Ext.step_wk, hx, authStateToVal, hTakeP, List.find?_map,
        Prod.map])]
  cases s.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == uv.val) with
  | none => simp [v, Comp.eval, Expr.eval, Ext.step_wk, Prod.map]
  | some p =>
    rcases p with ⟨_, uEntry⟩
    dsimp only [Option.map, Prod.map, id_eq]
    rw [letV_eval_eq _ _ _ (principalEntryToVal uEntry) rfl, bindV_eval,
      findHonestC_eval_eq S _ _ _ _ s.toAuthHybridState.base bundle.ikB rfl rfl hB.principals_le]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    apply bind_congr
    intro peerPrincipal?
    let isFreshPeer : Bool := match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
    rw [letV_eval_eq _ _ _ isFreshPeer (isFreshE_eval _ _ peerPrincipal? rfl),
      iteC_eval_eq _ _ _ _ (!isFreshPeer && (m0v != m1v)) (by ck_eval []), ck_ite_bind]
    refine ck_ite_eq Iff.rfl (fun _ => by ck_eval []) fun _ => ?_
    let msgPlain : Bytes := if isFreshPeer then (if s.toAuthHybridState.base.secb then m1v else m0v) else m0v
    rw [letV_eval_eq _ _ _ msgPlain rfl, bindV_eval,
      koskBundleOkC_eval S K _ _ _ s.toAuthHybridState.base bundle rfl rfl hB.advKeys_le hB.principals_le
      hB.spkBundles_le hB.opkEntries_le]
    simp only [bind_assoc]
    apply bind_congr
    intro koskOk
    ck_guard_false koskOk
    ck_sbytes ekASk
    ck_sbytes kemCoins
    ck_sbytes ephASk
    ck_sbytes spqrCoins
    rw [bindV_eval, resolveSigPkC_eval_eq S _ _ _ _ s.toAuthHybridState.base bundle.ikB rfl rfl hB.principals_le]
    (try simp only [bind_assoc])
    apply bind_congr
    intro sigPkB
    ck_qstep (sigPkB, (encodeEC bundle.spkB, bundle.spkSig)) by
      simp [encEC_eval, v, pkbSpkB, pkbSpkSig, Expr.eval, preKeyBundleToVal, bundleV] => v1
    ck_qstep (sigPkB, (encodeKEM bundle.pqspkB, bundle.pqspkSig)) by
      simp [encKEM_eval, v, pkbPqspkB, pkbPqspkSig, Expr.eval, preKeyBundleToVal, bundleV] => v2
    ck_guard_false (v1 && v2)
    ck_qstep_rfl (bundle.pqspkB, kemCoins) => enc?
    rw [caseOptV_eval_eq _ _ _ _ enc? rfl]
    rcases enc? with _ | ⟨ssKem, kemCt⟩
    · simp [v, Comp.eval, Expr.eval, Ext.step_wk, Prod.map]
    · dsimp only
      rw [letV_eval_eq _ _ _ ssKem rfl, letV_eval_eq _ _ _ kemCt rfl]
      ck_qstep_rfl ekASk => ekAPk
      ck_qstep_rfl ephASk => ephAPk
      rw [bindV_eval,
        checkBundleSpkHonIdealC_eval S _ _ _ s.toAuthHybridState.base bundle rfl rfl hB.principals_le
        hB.spkBundles_le]
      (try simp only [bind_assoc])
      apply bind_congr
      intro spkHonIdeal
      let pqspkHon : Bool :=
        (peerPrincipal?.map (fun p => s.toAuthHybridState.base.spkBundles.any (fun ((u, _),
        b) => u == p.1 && b.pqspkPk == bundle.pqspkB))).getD false
      rw [letV_eval_eq _ _ _ pqspkHon
        (pqspkHonE_eval S K _ _ _ _ peerPrincipal? s.toAuthHybridState.base bundle rfl rfl rfl hB.spkBundles_le)]
      let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
      rw [letV_eval_eq _ _ _ isIdealSend (by dsimp only [isIdealSend, isFreshPeer]; ck_eval []),
        letV_eval_eq _ _ _ (ekASk,
          (ekAPk, (ssKem, (kemCt, (ephASk, ephAPk))))) rfl, iteC_eval_eq _ _ _ _ isIdealSend rfl]
      change _ = ((if isIdealSend = true then (_ : OracleComp PrimBaseSpec _) else _) >>= fun x =>
        pure (Prod.map authRespToVal authHybridStateFixedToVal x))
      cases isIdealSend with
      | true =>
        simp only [↓reduceIte, bind_assoc]
        rw [bindV_eval, samplePrim_drKey96_eval]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        apply bind_congr
        intro drKey
        ck_sbytes rk1
        ck_qstep (drKey.pqrKey, spqrCoins) by
          ck_eval [] => sp?
        rw [caseOptV_eval_eq _ _ _ _ sp? rfl]
        rcases sp? with _ | ⟨_, spqrSalt?, pqRatchetMsg⟩
        · ck_eval []
        · dsimp only
          let saVal := s.slots.allocSend sidv
          rw [letV_eval_eq _ _ _ spqrSalt? rfl, letV_eval_eq _ _ _ pqRatchetMsg rfl,
            letV_eval_eq _ _ _ (Prod.map id authSlotStateToVal saVal)
            (allocSendSlotE_eval S _ _ _ s.slots sidv rfl rfl),
            bindV_eval, sampAtCkC_eval_eq _ _ _ _ idxv pv saVal.1 (by ck_eval [hidx]) (by ck_eval [hchal]) (by
              ck_eval [])]
          (try simp only [bind_assoc])
          apply bind_congr
          intro ⟨mkSeed, ck1_1⟩
          unfold AuthSubHops1to3.finishAuthSendCkPrim
          dsimp only
          rw [letV_eval_eq _ _ _ mkSeed rfl, letV_eval_eq _ _ _ ck1_1 rfl]
          rw [bindV_eval, queryPrim_eval_eq _ _ (mkSeed, spqrSalt?) rfl]
          dsimp only [evalPrimOp]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
          apply bind_congr
          intro mks
          rw [letV_eval_eq _ _ _ (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg) (by ck_eval []),
            bindV_eval, queryPrim_eval_eq _ _ (msgKeysToVal mks,
              (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg, msgPlain)) (by ck_eval [])]
          dsimp only [evalPrimOp]
          rw [valToMsgKeys_msgKeysToVal]
          (try simp only [bind_assoc])
          apply bind_congr
          intro aeadCt
          rw [bindV_eval,
            finishAuthHybridSendC_eval S K _ _ _ sidv uEntry peerPrincipal? isFreshPeer bundle m0v m1v ekASk ekAPk
            ssKem kemCt ephASk ephAPk
            drKey rk1 [] mkSeed ck1_1 spqrSalt? pqRatchetMsg mks
              (firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg) aeadCt msgPlain
            s.toAuthHybridState.base.roCache s.toAuthHybridState.base.rootRoCache s.toAuthHybridState rfl (by
              ck_eval []) hB.spkBundles_le hB.principals_le hB.opkEntries_le]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
          exact bind_congr fun ⟨_, _⟩ => by ck_eval [hfhst, saVal]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
        ck_qstep (uEntry.secIKA0, bundle.spkB) by ck_eval [peSecIKA0] => dh1
        ck_qstep (ekASk, bundle.ikB) by ck_eval [] => dh2
        ck_qstep (ekASk, bundle.spkB) by ck_eval [] => dh3
        rw [bindV_eval, dh4OptC_eval _ _ _ bundle ekASk rfl rfl]
        apply bind_congr
        intro dh4?
        let secrets := buildSecrets dh1 dh2 dh3 dh4? ssKem
        rw [letV_eval_eq _ _ _ secrets (by simp [secrets, v, buildSecretsE_eval, Expr.eval, Ext.step_wk,
          Ext.refl_wk]), bindV_eval, hkdfRoC_eval_eq S K _ _ _ s.toAuthHybridState.base secrets rfl rfl hB.roCache_le]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
        apply bind_congr
        intro ⟨drKey, roCache'⟩
        rw [letV_eval_eq _ _ _ (drKeyToVal drKey) rfl, letV_eval_eq _ _ _ (roCache'.map (Prod.map id drKeyToVal)) rfl]
        ck_qstep (ephASk, bundle.spkB) by ck_eval [] => dhRatchet
        rw [bindV_eval, rootRoC_eval_eq S K _ _ _ _ s.toAuthHybridState.base drKey.rootKey dhRatchet rfl (by
          ck_eval []) rfl hB.rootRoCache_le]
        (try simp only [bind_assoc])
        apply bind_congr
        intro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
        rw [letV_eval_eq _ _ _ rk1 rfl, letV_eval_eq _ _ _ ck1_0 rfl, letV_eval_eq _ _ _ rootRoCache' rfl]
        ck_qstep_rfl ck1_0 => mkSeed
        ck_qstep_rfl ck1_0 => ck1_1
        ck_qstep (drKey.pqrKey, spqrCoins) by
          ck_eval [] => sp?
        rw [caseOptV_eval_eq _ _ _ _ sp? rfl]
        rcases sp? with _ | ⟨_, spqrSalt?, pqRatchetMsg⟩
        · ck_eval []
        · dsimp only
          ck_send_finish ck1_0, roCache', rootRoCache',

private theorem finishAuthRecvCkSlotsPrim_eq_map (msg : PreKeyMsg) (prep : PreparedAuthRecvPrim S)
    (drKey : DRKey) (rk1 : Bytes) (spqrSalt? : Option Bytes) (rcv' : Nat) (p : Bytes × Bytes)
      (slots' : AuthSlotState) :
    AuthSubHops1to3.finishAuthRecvCkSlotsPrim S msg prep drKey rk1 spqrSalt? rcv' p slots' =
      Prod.map id
    (fun x => { x with slots := slots' }) <$>
    AuthSubHops1to3.finishAuthRecvCkPrim S msg prep drKey rk1 spqrSalt? rcv' p := by
  unfold AuthSubHops1to3.finishAuthRecvCkPrim AuthSubHops1to3.finishAuthRecvCkSlotsPrim
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]

local macro "ck_recv_none" hP:ident : tactic => `(tactic| (
  dsimp only; rw [bindV_eval,
    recvFinishTagRunC_eval S K _ _ _ _ none rfl rfl ($hP:ident).tag_bounded.opkEntries_le
    ($hP:ident).tag_bounded.principals_le]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
  exact bind_congr fun ⟨_, _⟩ => by
    simp [v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, authHybridStateFixedToVal,
      authHybridStateFixedWithSlotsToVal]))

local macro "ck_recv_alloc_fin" S:ident "," K:ident "," s:ident "," msgv:ident "," prep:ident "," spqrSalt:ident ","
  hP:ident "," hidx:ident "," hchal:ident "," drk:term "," rk:term : tactic =>
  `(tactic| (
  dsimp only; let raVal := ($s).slots.allocRecv ($s).recvCount
  rw [letV_eval_eq _ _ _ (Prod.map id authSlotStateToVal raVal)
    (allocRecvSlotE_eval _ _ _ ($s).slots ($s).recvCount rfl rfl), bindV_eval, sampAtCkC_eval]
  simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, Prod.map, id_eq]; rw [$hidx:ident,
    $hchal:ident]; (try simp only [bind_assoc])
  apply bind_congr; intro p
  rw [bindV_eval,
    finishAuthRecvCkC_eval $S $K _ _ _ _ _ _ _ _ $msgv $prep $drk $rk $spqrSalt (($s).recvCount +
    1) p rfl rfl rfl rfl rfl rfl rfl ($hP:ident).tag_bounded.opkEntries_le ($hP:ident).tag_bounded.principals_le,
    finishAuthRecvCkSlotsPrim_eq_map]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
  exact bind_congr fun ⟨_, _⟩ => by
    simp [Comp.eval, Expr.eval, raVal, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, authHybridStateFixedToVal,
      authHybridStateFixedWithSlotsToVal]))

theorem authCkRecvB_of_prepare (opk : Bool) (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
      [h₄ : Ext Γ₄ Δ] (env : Env Δ)
    (idxv : Nat) (pv : Bytes × Bytes) (s : AuthHybridStateFixed S) (msgv : PreKeyMsg)
      (mPrep : OracleComp PrimBaseSpec (Option (PreparedAuthRecvPrim S)))
    (hidx : Env.get env (h₁.wk idx) = idxv) (hchal : Env.get env (h₂.wk chalP) =
      pv) (hfhst : Env.get env (h₃.wk fhst) = authHybridStateFixedToVal s)
    (hmsg : (Env.get env (h₄.wk x)).2.2.2 = preKeyMsgToVal msgv)
    (hPrepEval : (prepareAuthHybridRecvC S K opk
      (.zero : Var (authHybridStateTy :: Δ) authHybridStateTy) x : Comp pqxdhOps pqPrimIface
      (.nat :: preKeyMsgTy :: authSlotStateTy :: .nat :: authHybridStateTy :: Δ) (.opt preparedAuthRecvTy)).eval
        (.cons (s.recvCount +
          1) (.cons (preKeyMsgToVal msgv)
          (.cons (authSlotStateToVal s.slots)
          (.cons s.recvCount (.cons (authHybridStateToVal s.toAuthHybridState) env))))) =
          Option.map preparedAuthRecvToVal <$> mPrep)
    (hPrepBounded : AllLeaves (fun prep? => ∀ prep, prep? = some prep → PreparedRecvBounded K prep) mPrep) :
    (authCkRecvB S K opk idx chalP fhst x).eval env =
      Prod.map authRespToVal authHybridStateFixedToVal <$>
    (mPrep >>= fun prep? =>
    AuthSubHops1to3.authCkRecvWithPrim S (AuthSubHops1to3.sampAtCkPrim idxv pv) msgv prep? s) := by
  unfold authCkRecvB
  rw [letV_eval_eq _ _ _ (authHybridStateToVal s.toAuthHybridState) (by
    simp [v, ahsfHybrid, Expr.eval, hfhst, authHybridStateFixedToVal]),
    letV_eval_eq _ _ _ s.recvCount (by
      simp [v, ahsfRecvCount, Expr.eval, Ext.step_wk, hfhst, authHybridStateFixedToVal]),
    letV_eval_eq _ _ _ (authSlotStateToVal s.slots) (by
      simp [v, Expr.eval, Ext.step_wk, hfhst, authHybridStateFixedToVal]),
    letV_eval_eq _ _ _ (preKeyMsgToVal msgv) (by simp [v, Expr.eval, Ext.step_wk, hmsg]),
    letV_eval_eq _ _ _ (s.recvCount + 1) (by simp [v, Expr.eval, Ext.step_wk]), bindV_eval, hPrepEval]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  refine hPrepBounded.toHoldsOnLeaves.bind_congr _ _ fun prep? hPrep => ?_
  rw [caseOptV_eval_eq _ _ _ _ (prep?.map preparedAuthRecvToVal) rfl]
  cases prep? with
  | none => simp [AuthSubHops1to3.authCkRecvWithPrim, aNone, ahsfHybrid, ahsfMkSaltCache, v, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, hfhst, authHybridStateFixedToVal, authHybridStateFixedWithSlotsToVal, authRespToVal,
      authRenc, Prod.map]
  | some prep =>
    have hP : PreparedRecvBounded K prep := hPrep prep rfl
    unfold AuthSubHops1to3.authCkRecvWithPrim
    dsimp only [Option.map]
    rw [letV_eval_eq _ _ _ (authStateToVal prep.hstDec.base) rfl,
      letV_eval_eq _ _ _ (recvFinishTagToVal prep.finishTag) rfl,
      letV_eval_eq _ _ _ (prep.matchedSess?.isSome || prep.isUncorruptedHonestSender) (by
        simp [v, boolOr_eval, isSomeE_eval, parMatchedSess?, Expr.eval, preparedAuthRecvToVal, Option.isSome_map]),
      iteC_eval_eq _ _ _ _ (prep.matchedSess?.isSome || prep.isUncorruptedHonestSender) rfl]
    cases (prep.matchedSess?.isSome || prep.isUncorruptedHonestSender) with
    | true =>
      simp only [↓reduceIte]
      rw [caseOptV_eval_eq _ _ _ _ (prep.matchedSess?.map idealAuthSessionToVal) rfl]
      cases prep.matchedSess? with
      | none =>
        dsimp only [Option.map]
        rw [bindV_eval, samplePrim_drKey96_eval]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        apply bind_congr
        intro drKey
        ck_sbytes rk1
        ck_qstep_rfl (drKey.pqrKey, msgv.pqRatchetMsg) => sp?
        rw [caseOptV_eval_eq _ _ _ _ sp? rfl]
        rcases sp? with _ | ⟨_, spqrSalt?⟩
        · ck_recv_none hP
        · ck_recv_alloc_fin S, K, s, msgv, prep, spqrSalt?, hP, hidx, hchal, drKey, rk1
      | some sess =>
        dsimp only [Option.map]
        rw [iteC_eval_eq _ _ _ _ prep.sameEph rfl]
        cases prep.sameEph with
        | true =>
          simp only [↓reduceIte]
          ck_qstep_rfl (sess.drKey.pqrKey, msgv.pqRatchetMsg) => sp?
          rw [caseOptV_eval_eq _ _ _ _ sp? rfl]
          rcases sp? with _ | ⟨_, spqrSalt?⟩
          · ck_recv_none hP
          · dsimp only
            rw [bindV_eval,
              finishAuthRecvCkC_eval S K _ _ _ _ _ _ _ _ msgv prep sess.drKey sess.rk1 spqrSalt? (s.recvCount +
              1) (sess.mkSeed,
              sess.ck1_1) rfl rfl rfl rfl rfl rfl rfl hP.tag_bounded.opkEntries_le hP.tag_bounded.principals_le,
              finishAuthRecvCkSlotsPrim_eq_map]
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
            exact bind_congr fun ⟨_, _⟩ => by
              simp [v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache,
                authHybridStateFixedToVal, authHybridStateFixedWithSlotsToVal]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ck_sbytes rk1
          ck_qstep_rfl (sess.drKey.pqrKey, msgv.pqRatchetMsg) => sp?
          rw [caseOptV_eval_eq _ _ _ _ sp? rfl]
          rcases sp? with _ | ⟨_, spqrSalt?⟩
          · ck_recv_none hP
          · ck_recv_alloc_fin S, K, s, msgv, prep, spqrSalt?, hP, hidx, hchal, sess.drKey, rk1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bindV_eval, hkdfRoC_eval S K _ _ _ prep.hstDec.base rfl hP.roCache_le]
      dsimp only [parSecrets, v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
        preparedAuthRecvToVal]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
      apply bind_congr
      intro ⟨drKey, roCache'⟩
      rw [letV_eval_eq _ _ _ (drKeyToVal drKey) rfl, letV_eval_eq _ _ _ (roCache'.map (Prod.map id drKeyToVal)) rfl,
        bindV_eval, rootRoC_eval S K _ _ _ _ prep.hstDec.base rfl hP.rootRoCache_le]
      dsimp only [parDhRatchet, v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
        preparedAuthRecvToVal, drKeyToVal, drKeyV]
      (try simp only [bind_assoc])
      apply bind_congr
      intro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
      rw [letV_eval_eq _ _ _ rk1 rfl, letV_eval_eq _ _ _ ck1_0 rfl, letV_eval_eq _ _ _ rootRoCache' rfl]
      ck_qstep_rfl ck1_0 => mkSeed
      ck_qstep_rfl ck1_0 => ck1_1
      ck_qstep_rfl (drKey.pqrKey, msgv.pqRatchetMsg) => sp?
      rw [caseOptV_eval_eq _ _ _ _ sp? rfl]
      rcases sp? with _ | ⟨_, spqrSalt?⟩
      · ck_recv_none hP
      · dsimp only
        rw [bindV_eval, queryPrim_eval_eq _ _ (mkSeed, spqrSalt?) rfl]
        dsimp only [evalPrimOp]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        apply bind_congr
        intro mks
        rw [letV_eval_eq _ _ _ (firstMsgAD msgv.hdr.ikAPk prep.kEntry.ikAPk msgv.ephAPk msgv.pqRatchetMsg) (by
          simp [firstMsgADE_eval, pkmHdr, hdrIkAPk, parKEntry, peIkAPk, pkmEphAPk, pkmPqRatchetMsg, Expr.eval,
            preKeyMsgToVal, preKeyMsgV, hdrV, principalEntryToVal]),
          bindV_eval, queryPrim_eval_eq _ _ (msgKeysToVal mks,
            (firstMsgAD msgv.hdr.ikAPk prep.kEntry.ikAPk msgv.ephAPk msgv.pqRatchetMsg, msgv.aeadCt)) rfl]
        dsimp only [evalPrimOp]
        rw [valToMsgKeys_msgKeysToVal]
        (try simp only [bind_assoc])
        apply bind_congr
        intro pt?
        rw [letV_eval, bindV_eval,
          recvFinishTagRunC_eval S K _ _ _ prep.finishTag (pt?.map fun pt =>
          (drKey, rk1, ck1_1, pt, roCache', rootRoCache')) rfl
          (by cases pt? <;> simp [eCaseOpt, Expr.eval, recvFinishResToVal, drKeyToVal,
            drKeyV]) hP.tag_bounded.opkEntries_le hP.tag_bounded.principals_le (fun _ =>
            hP.tag_bounded.sentOPKEvents_le) (fun _ => hP.tag_bounded.sentNoOPKEvents_le)]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
        exact bind_congr fun ⟨_, _⟩ => by
          simp [Comp.eval, Expr.eval, authHybridStateFixedToVal, authHybridStateFixedWithSlotsToVal]

theorem authCkRecvOPKB_eval (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] (env : Env Δ) (idxv : Nat) (pv : Bytes × Bytes)
      (s : AuthHybridStateFixed S)
    (kv : Fin S.N_id) (jv : Fin S.N_recv) (ov : Fin S.N_opk) (msgv : PreKeyMsg) (hidx : Env.get env (h₁.wk idx) =
      idxv) (hchal : Env.get env (h₂.wk chalP) = pv)
    (hfhst : Env.get env (h₃.wk fhst) = authHybridStateFixedToVal s) (hx : Env.get env (h₄.wk x) = (kv.val,
      (jv.val, (ov.val, preKeyMsgToVal msgv)))) (hB : AuthListsBounded K s) :
    (authCkRecvB S K true idx chalP fhst x).eval env =
      Prod.map authRespToVal authHybridStateFixedToVal <$>
        (prepareAuthHybridRecvOPKPrim S kv jv ov msgv s.toAuthHybridState >>= fun prep? =>
        AuthSubHops1to3.authCkRecvWithPrim S (AuthSubHops1to3.sampAtCkPrim idxv pv) msgv prep? s) :=
  authCkRecvB_of_prepare S K true idx chalP fhst x env idxv pv s msgv _ hidx hchal hfhst (by simp [hx])
    (prepareAuthHybridRecvOPKC_eval S K
      (.zero : Var (authHybridStateTy :: Δ) authHybridStateTy) x _ s.toAuthHybridState kv jv ov msgv rfl (by
      simp [Ext.step_wk, hx]) hB.toAuthHybridListsBounded)
    (prepareAuthHybridRecvOPKPrim_bounded kv jv ov msgv s.toAuthHybridState hB.toAuthHybridListsBounded)

theorem authCkRecvNoOPKB_eval (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] (env : Env Δ) (idxv : Nat) (pv : Bytes × Bytes)
      (s : AuthHybridStateFixed S)
    (kv : Fin S.N_id) (jv : Fin S.N_recv) (lv : Fin S.N_no_opk) (msgv : PreKeyMsg) (hidx : Env.get env (h₁.wk idx) =
      idxv) (hchal : Env.get env (h₂.wk chalP) = pv)
    (hfhst : Env.get env (h₃.wk fhst) = authHybridStateFixedToVal s) (hx : Env.get env (h₄.wk x) = (kv.val,
      (jv.val, (lv.val, preKeyMsgToVal msgv)))) (hB : AuthListsBounded K s) :
    (authCkRecvB S K false idx chalP fhst x).eval env =
      Prod.map authRespToVal authHybridStateFixedToVal <$>
        (prepareAuthHybridRecvNoOPKPrim S kv jv lv msgv s.toAuthHybridState >>= fun prep? =>
        AuthSubHops1to3.authCkRecvWithPrim S (AuthSubHops1to3.sampAtCkPrim idxv pv) msgv prep? s) :=
  authCkRecvB_of_prepare S K false idx chalP fhst x env idxv pv s msgv _ hidx hchal hfhst (by simp [hx])
    (prepareAuthHybridRecvNoOPKC_eval S K
      (.zero : Var (authHybridStateTy :: Δ) authHybridStateTy) x _ s.toAuthHybridState kv jv lv msgv rfl (by
      simp [Ext.step_wk, hx]) hB.toAuthHybridListsBounded)
    (prepareAuthHybridRecvNoOPKPrim_bounded kv jv lv msgv s.toAuthHybridState hB.toAuthHybridListsBounded)

theorem authCkStepC_eval (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (q : Var Γ₄ authQueryTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] (env : Env Δ) (idxv : Nat) (pv : Bytes × Bytes)
      (s : AuthHybridStateFixed S) (qv : AuthQuery S)
    (hidx : Env.get env (h₁.wk idx) = idxv) (hchal : Env.get env (h₂.wk chalP) =
      pv) (hfhst : Env.get env (h₃.wk fhst) = authHybridStateFixedToVal s)
    (hq : Env.get env (h₄.wk q) = authQueryToVal qv) (hB : AuthListsBounded K s) :
    (authCkStepC S K idx chalP fhst q).eval env = Prod.map authRespToVal authHybridStateFixedToVal <$>
    AuthSubHops1to3.authCkStepWithPrim S
    (AuthSubHops1to3.sampAtCkPrim idxv pv) qv s := by
  cases qv <;> (unfold authCkStepC AuthSubHops1to3.authCkStepWithPrim; simp only [caseSumV, v, Comp.eval, Expr.eval,
    Ext.refl_wk, Env.get_zero, hq, authQueryToVal, authQenc])
  · exact initPrinFixedB_eval S K fhst .zero _ s _ (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact corruptFixedB_eval S K fhst .zero _ s _ (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact genSpkFixedB_eval S K fhst .zero _ s _ _ (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact genOpkFixedB_eval S K fhst .zero _ s _ _ _ (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact authCkSendB_eval S K true idx chalP fhst .zero _ idxv pv s _ _ (.sendOPK _ _) _ _ _ (by
      simp [Ext.step_wk, hidx]) (by simp [Ext.step_wk, hchal]) (by simp [Ext.step_wk, hfhst]) rfl rfl hB
  · exact authCkSendB_eval S K false idx chalP fhst .zero _ idxv pv s _ _ (.sendNoOPK _ _) _ _ _ (by
      simp [Ext.step_wk, hidx]) (by simp [Ext.step_wk, hchal]) (by simp [Ext.step_wk, hfhst]) rfl rfl hB
  · exact authCkRecvOPKB_eval S K idx chalP fhst .zero _ idxv pv s _ _ _ _ (by simp [Ext.step_wk, hidx]) (by
      simp [Ext.step_wk, hchal]) (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact authCkRecvNoOPKB_eval S K idx chalP fhst .zero _ idxv pv s _ _ _ _ (by simp [Ext.step_wk, hidx]) (by
      simp [Ext.step_wk, hchal]) (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact roFixedB_eval S K fhst .zero _ s _ (by simp [Ext.step_wk, hfhst]) rfl hB
  · exact roRootFixedB_eval S K fhst .zero _ s _ _ (by simp [Ext.step_wk, hfhst]) rfl hB
  · unfold AuthSubHops1to3.stepAuthOtherPrim
    simp only [aNone, Ext.step_wk, Env.get_succ, hfhst]
    cases s.toAuthHybridState.base.hasWonAuth <;> rfl
  · exact registerFixedB_eval S fhst .zero _ s _ (by simp [Ext.step_wk, hfhst]) rfl

@[expose, simp] def prfCkStateToVal {S : Setup} (secb : Bool) (idx : Nat) (p : Bytes × Bytes)
    (hst : AuthHybridStateFixed S) : prfCkStTy.denote :=
  (secb, (idx, (p, authHybridStateFixedToVal hst)))

theorem prfCkHandleDsl_eval (secb : Bool) (idx : Nat) (p : Bytes × Bytes) (s : AuthHybridStateFixed S)
    (q : AuthQuery S) (hB : AuthListsBounded K s) :
    (prfCkHandleDsl S K).eval (.cons (prfCkStateToVal secb idx p s) (.cons (authQueryToVal q) .nil)) =
      Prod.map authRespToVal (prfCkStateToVal secb idx p) <$> AuthSubHops1to3.authCkStepWithPrim S
    (AuthSubHops1to3.sampAtCkPrim idx p) q s := by
  unfold prfCkHandleDsl
  repeat' (rw [letV_eval]; simp only [ckSecb, ckIdx, ckChal, ckFhst, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
    Env.get_succ, Env.get_zero, prfCkStateToVal])
  rw [bindV_eval, authCkStepC_eval S K _ _ _ _ _ idx p s q rfl rfl rfl rfl hB]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]
  exact bind_congr fun ⟨_, _⟩ => rfl

theorem finishAuthSendCkPrim_bounded {S : Setup} {n : Nat} (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry))
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk drKey rk1 : _) (spqrSalt? : Option Bytes)
      (pqRatchetMsg msgPlain : Bytes)
    (hst : AuthHybridStateFixed S) (p : Bytes × Bytes) (hB : AuthListsBounded n hst) :
    AllLeaves (fun x => AuthListsBounded (n + 1) x.2)
      (AuthSubHops1to3.finishAuthSendCkPrim S sid uEntry peerPrincipal? bundle m0 m1 ekASk ekAPk ss kemCt ephASk
    ephAPk drKey rk1 spqrSalt? pqRatchetMsg msgPlain hst p) := by
  unfold AuthSubHops1to3.finishAuthSendCkPrim
  refine AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
    AllLeaves.bind
      (finishAuthHybridSendPrim_bounded sid uEntry peerPrincipal? _ bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
      drKey rk1 [] p.1 p.2 spqrSalt? pqRatchetMsg _ _ _ msgPlain
      hst.toAuthHybridState.base.roCache hst.toAuthHybridState.base.rootRoCache hst.toAuthHybridState
        hB.toAuthHybridListsBounded (Nat.le_trans hB.roCache_le (Nat.le_succ n))
        (Nat.le_trans hB.rootRoCache_le (Nat.le_succ n)))
      fun ⟨_, _⟩ hB' => AllLeaves.pure ⟨hB', Nat.zero_le _⟩

theorem authCkSendWithPrim_bounded {S : Setup} {n : Nat} (sampAt : Nat → OracleComp PrimBaseSpec (Bytes × Bytes))
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (hst : AuthHybridStateFixed S)
      (hB : AuthListsBounded n hst) :
    AllLeaves (fun x => AuthListsBounded (n + 1) x.2)
    (AuthSubHops1to3.authCkSendWithPrim S sampAt sid u bundle m0 m1 hst) := by
  have hB' : AuthListsBounded (n + 1) hst := hB.mono (Nat.le_succ n)
  unfold AuthSubHops1to3.authCkSendWithPrim
  repeat refine AllLeaves.ite _ (fun _ => AllLeaves.pure hB') fun _ => ?_
  cases hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact AllLeaves.pure hB'
  | some p =>
    rcases p with ⟨_, uEntry⟩
    repeat first
      | refine AllLeaves.ite _ (fun _ => AllLeaves.pure hB') fun _ => ?_
      | refine AllLeaves.bind_const _ fun _ => ?_
    rename_i enc?
    rcases enc? with _ | ⟨ss, kemCt⟩
    · exact AllLeaves.pure hB'
    · repeat refine AllLeaves.bind_const _ fun _ => ?_
      refine AllLeaves.ite _ (fun _ => ?_) (fun _ => ?_)
      · (repeat refine AllLeaves.bind_const _ fun _ => ?_)
        rename_i sp?
        rcases sp? with _ | ⟨_, spqrSalt?, pqRatchetMsg⟩
        · exact AllLeaves.pure hB'
        · exact AllLeaves.bind_const _ fun p =>
            finishAuthSendCkPrim_bounded sid uEntry _ bundle m0 m1 _ _ ss kemCt _ _ _ _ spqrSalt? pqRatchetMsg _
            { hst with slots := (hst.slots.allocSend sid).2 } p ⟨hB.toAuthHybridListsBounded, hB.mkSaltCache_le⟩
      · iterate 4 refine AllLeaves.bind_const _ fun _ => ?_
        refine AllLeaves.bind (AllLeaves.embedUnif (evalHkdfRoPure_length_le _ _ hB.roCache_le)) fun ⟨drKey,
          roC'⟩ hRo =>
          AllLeaves.bind_const _ fun _ =>
            AllLeaves.bind (AllLeaves.embedUnif (evalRootKdfRoPure_length_le _ _ _ hB.rootRoCache_le)) fun ⟨⟨rk1,
            ck1_0⟩, rootC'⟩ hRoot =>
          AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun sp? => ?_
        rcases sp? with _ | ⟨_, spqrSalt?, pqRatchetMsg⟩
        · exact AllLeaves.pure hB'
        · exact AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
            AllLeaves.bind
              (finishAuthHybridSendPrim_bounded sid uEntry _ _ bundle m0 m1 _ _ ss kemCt _ _ drKey rk1 ck1_0 _ _
              spqrSalt? pqRatchetMsg _ _ _ _ roC' rootC' hst.toAuthHybridState hB.toAuthHybridListsBounded hRo hRoot)
              fun ⟨_, _⟩ hOut => AllLeaves.pure ⟨hOut, Nat.zero_le _⟩

private theorem finishAuthRecvCkSlotsPrim_bounded {S : Setup} {n : Nat} (msg : PreKeyMsg)
    (prep : PreparedAuthRecvPrim S)
    (drKey : DRKey) (rk1 : Bytes) (spqrSalt? : Option Bytes) (recvCount' : Nat) (p : Bytes × Bytes)
      (slots' : AuthSlotState) (hP : PreparedRecvBounded n prep) :
    AllLeaves (fun x => AuthListsBounded (n + 1) x.2)
    (AuthSubHops1to3.finishAuthRecvCkSlotsPrim S msg prep drKey rk1 spqrSalt? recvCount' p slots') := by
  unfold AuthSubHops1to3.finishAuthRecvCkSlotsPrim
  refine AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun pt? =>
    AllLeaves.bind (recvFinishTagRunPrim_bounded true prep.finishTag _ hP.tag_bounded ?_) fun ⟨_, _⟩ hOut =>
      AllLeaves.pure ⟨hOut, Nat.zero_le _⟩
  intro _ _ _ _ _ _ hEq
  cases pt? with
  | none => cases hEq
  | some _ =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨_, _, _, _, rfl, rfl⟩
    exact ⟨Nat.le_trans hP.roCache_le (Nat.le_succ n), Nat.le_trans hP.rootRoCache_le (Nat.le_succ n)⟩

theorem finishAuthRecvCkPrim_bounded {S : Setup} {n : Nat} (msg : PreKeyMsg) (prep : PreparedAuthRecvPrim S)
    (drKey : DRKey) (rk1 : Bytes)
    (spqrSalt? : Option Bytes) (recvCount' : Nat) (p : Bytes × Bytes) (hP : PreparedRecvBounded n prep) :
    AllLeaves (fun x =>
      AuthListsBounded (n +
      1) x.2) (AuthSubHops1to3.finishAuthRecvCkPrim S msg prep drKey rk1 spqrSalt? recvCount' p) :=
  finishAuthRecvCkSlotsPrim_bounded msg prep drKey rk1 spqrSalt? recvCount' p {} hP

theorem authCkRecvWithPrim_bounded {S : Setup} {n : Nat} (sampAt : Nat → OracleComp PrimBaseSpec (Bytes × Bytes))
    (msg : PreKeyMsg) (prep? : Option (PreparedAuthRecvPrim S)) (hst : AuthHybridStateFixed S)
      (hB : AuthListsBounded n hst)
    (hPrep : ∀ prep, prep? = some prep → PreparedRecvBounded n prep) :
    AllLeaves (fun x => AuthListsBounded (n + 1) x.2)
    (AuthSubHops1to3.authCkRecvWithPrim S sampAt msg prep? hst) := by
  unfold AuthSubHops1to3.authCkRecvWithPrim
  cases prep? with
  | none =>
    exact AllLeaves.pure ⟨hB.toAuthHybridListsBounded.mono (Nat.le_succ n),
      Nat.le_trans hB.mkSaltCache_le (Nat.le_succ n)⟩
  | some prep =>
    have hP : PreparedRecvBounded n prep := hPrep prep rfl
    have hRunNone : AllLeaves (fun x : AuthResponse × AuthHybridStateFixed S => AuthListsBounded (n + 1) x.2)
        (do
          let (resp, hst') ← prep.finishTag.runPrim S true none
          return (resp, { toAuthHybridState := hst', recvCount := hst.recvCount + 1, slots := hst.slots })) :=
      AllLeaves.bind (recvFinishTagRunPrim_bounded true prep.finishTag none hP.tag_bounded fun _ _ _ _ _ _ h => by
        cases h) fun ⟨_, _⟩ hOut => AllLeaves.pure ⟨hOut, Nat.zero_le _⟩
    refine AllLeaves.ite _ (fun _ => ?_) (fun _ => ?_)
    · cases prep.matchedSess? with
      | none =>
        refine AllLeaves.bind_const _ fun drKey => AllLeaves.bind_const _ fun rk1 =>
          AllLeaves.bind_const _ fun sp? => ?_
        rcases sp? with _ | ⟨_, spqrSalt?⟩
        exact hRunNone
        exact AllLeaves.bind_const _ fun p => finishAuthRecvCkSlotsPrim_bounded msg prep drKey rk1 spqrSalt? _ p _ hP
      | some s =>
        refine AllLeaves.ite _ (fun _ => AllLeaves.bind_const _ fun sp? => ?_) (fun _ =>
          AllLeaves.bind_const _ fun rk1 => AllLeaves.bind_const _ fun sp? => ?_)
        · rcases sp? with _ | ⟨_, spqrSalt?⟩
          exact hRunNone
          exact finishAuthRecvCkSlotsPrim_bounded msg prep s.drKey s.rk1 spqrSalt? _ _ _ hP
        · rcases sp? with _ | ⟨_, spqrSalt?⟩
          exact hRunNone
          exact AllLeaves.bind_const _ fun p =>
            finishAuthRecvCkSlotsPrim_bounded msg prep s.drKey rk1 spqrSalt? _ p _ hP
    · refine AllLeaves.bind (AllLeaves.embedUnif (evalHkdfRoPure_length_le _ _ hP.roCache_le)) fun ⟨_, _⟩ hRo =>
        AllLeaves.bind (AllLeaves.embedUnif (evalRootKdfRoPure_length_le _ _ _ hP.rootRoCache_le)) fun ⟨⟨_, _⟩,
          _⟩ hRoot =>
        AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun sp? => ?_
      rcases sp? with _ | ⟨_, _⟩
      · exact hRunNone
      · refine AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun pt? =>
          AllLeaves.bind (recvFinishTagRunPrim_bounded true prep.finishTag _ hP.tag_bounded ?_) fun ⟨_, _⟩ hOut =>
            AllLeaves.pure ⟨hOut, Nat.zero_le _⟩
        intro _ _ _ _ _ _ hEq
        cases pt? with
        | none => cases hEq
        | some _ =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨_, _, _, _, rfl, rfl⟩
          exact ⟨hRo, hRoot⟩

theorem authCkStepWithPrim_bounded {S : Setup} {n : Nat} (sampAt : Nat → OracleComp PrimBaseSpec (Bytes × Bytes))
    (q : AuthQuery S) (hst : AuthHybridStateFixed S) (hB : AuthListsBounded n hst) :
    HoldsOnLeaves (fun x => AuthListsBounded (n + 1) x.2) (AuthSubHops1to3.authCkStepWithPrim S sampAt q hst) := by
  apply AllLeaves.toHoldsOnLeaves
  have hB' : AuthListsBounded (n + 1) hst := hB.mono (Nat.le_succ n)
  cases q with
  | sendOPK u i bundle m0 m1 =>
    exact AllLeaves.ite bundle.opkB?.isNone (fun _ => AllLeaves.pure hB') fun _ =>
      authCkSendWithPrim_bounded sampAt (.sendOPK u i) u bundle m0 m1 hst hB
  | sendNoOPK u i bundle m0 m1 =>
    exact AllLeaves.ite bundle.opkB?.isSome (fun _ => AllLeaves.pure hB') fun _ =>
      authCkSendWithPrim_bounded sampAt (.sendNoOPK u i) u bundle m0 m1 hst hB
  | recvOPK k j o msg =>
    exact AllLeaves.bind
      (prepareAuthHybridRecvOPKPrim_bounded k j o msg hst.toAuthHybridState hB.toAuthHybridListsBounded)
      fun prep? hPrep => authCkRecvWithPrim_bounded sampAt msg prep? hst hB hPrep
  | recvNoOPK k j l msg =>
    exact AllLeaves.bind
      (prepareAuthHybridRecvNoOPKPrim_bounded k j l msg hst.toAuthHybridState hB.toAuthHybridListsBounded)
      fun prep? hPrep => authCkRecvWithPrim_bounded sampAt msg prep? hst hB hPrep
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets
    | registerKey _ =>
    unfold AuthSubHops1to3.authCkStepWithPrim
    exact stepAuthOtherPrim_bounded _ hst hB

/-- Evaluation equivalence for `prfCkRedProg S K` on any adversary making at most `rem ≤ K` game queries. -/
theorem prfCkRedProg_eval_eq_of_bound (S : Setup) (K : Nat) (A : AuthAdversary S) (mkSeedChal ck1_1Chal : Bytes)
    (rem : Nat) (hA : IsQueryBoundP A.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) rem) (hK : rem ≤ K) :
    (prfCkRedProg S K).eval (fun _ => A.run) (mkSeedChal, ck1_1Chal) =
      (do
        let idx ← embedUnif (RoKem.sampleIndexRange (min K S.N_sess_tot))
        AuthSubHops1to3.authCkPreSampleRunPrim S idx (mkSeedChal, ck1_1Chal) A) := by
  have hInit : (prfCkInitDslK S K).eval (.cons (mkSeedChal, ck1_1Chal) .nil) =
      (do
        let idx ← embedUnif (RoKem.sampleIndexRange (min K S.N_sess_tot))
        let secb ← embedUnif ($ᵗ Bool)
        pure ((), prfCkStateToVal secb idx (mkSeedChal, ck1_1Chal) (AuthHybridStateFixed.empty S secb))) := by
    simp only [prfCkInitDslK, bindV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
      samplePrim_index_eval, samplePrim_bool_eval]
    rfl
  unfold CostedReduction.eval CostedReduction.impl prfCkRedProg AuthSubHops1to3.authCkPreSampleRunPrim
  dsimp only [id_eq]
  rw [hInit]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun idx => bind_congr fun secb => ?_
  have hSim := simulateQ_prim_map_state_bounded (prfCkStateToVal secb idx (mkSeedChal,
    ck1_1Chal)) AuthListsBounded (fun h hB => hB.mono h)
    (AuthSubHops1to3.authCkStepWithPrim S (AuthSubHops1to3.sampAtCkPrim idx (mkSeedChal,
      ck1_1Chal))) (prfCkHandleDsl S K) K
    (fun q s hB => prfCkHandleDsl_eval S K secb idx (mkSeedChal, ck1_1Chal) s q hB) (fun _ q s hB =>
      authCkStepWithPrim_bounded (AuthSubHops1to3.sampAtCkPrim idx (mkSeedChal, ck1_1Chal)) q s hB)
    A.run rem hA 0 (AuthHybridStateFixed.empty S secb) (authListsBounded_empty S secb) (by omega)
  rw [hSim.2, bind_map_left]
  refine hSim.1.bind_congr _ _ fun ⟨b', finalSt⟩ hFinB => ?_
  simp only [prfCkFinishDsl, letV_eval, ckSecb, ckFhst, ahsfHybrid, Expr.eval, Env.get_succ, Env.get_zero,
    prfCkStateToVal, authHybridStateFixedToVal, Prod.map, id_eq]
  exact finalizeAuthFixedDsl_eval S K secb b' finalSt.toAuthHybridState _
    (hFinB.mono (by omega)).toAuthHybridListsBounded

/-- Evaluating `prfCkRedProg S b.q_total` agrees with `(prfCkReductionAuthFixed S b A).dist`. -/
theorem prfCkRedProg_eval_eq (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)
    (mkSeedChal ck1_1Chal : Bytes) :
    (prfCkRedProg S b.q_total).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal) =
    (prfCkReductionAuthFixed S b A).dist mkSeedChal ck1_1Chal := by
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total := by
    convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
    funext q
    cases q <;> rfl
  exact prfCkRedProg_eval_eq_of_bound S b.q_total A.1 mkSeedChal ck1_1Chal b.q_total hA le_rfl

/-- The `PrfChainKey` adversary obtained by running the `ReductionDsl` program `prfCkRedProg S b.q_total`. -/
@[expose] def prfCkReductionAuthFixedDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfCkAdv where
  dist mkSeedChal ck1_1Chal := (prfCkRedProg S b.q_total).eval (fun _ => A.1.run) (mkSeedChal, ck1_1Chal)
  q_prf  := (prfCkReductionAuthFixed S b A).q_prf
  q_prim := (prfCkReductionAuthFixed S b A).q_prim

theorem prfCkReductionAuthFixedDslAdv_eq (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    prfCkReductionAuthFixedDslAdv S b A = prfCkReductionAuthFixed S b A := by
  unfold prfCkReductionAuthFixedDslAdv
  congr 1
  funext _ _
  exact prfCkRedProg_eval_eq S b A _ _

/-- For every `S`, `prfCkReductionAuthFixedDslAdv` and `prfCkReductionAuthFixed` have the same `PrfChainKey`
    advantage. -/
theorem prfCkRedProg_prfCk_eq (P : Primitives) (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    PrfChainKey P (prfCkReductionAuthFixedDslAdv S b A) = PrfChainKey P (prfCkReductionAuthFixed S b A) := by
  rw [prfCkReductionAuthFixedDslAdv_eq]

end PrfCkEval

end SignalPqxdh.Security.ReductionDsl.AuthPrf
