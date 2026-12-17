/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdSkip
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State

/-!
# Receive Pipeline Equivalence for `SimDeliverForge`

Proves semantic `.eval` equivalence for the atomic `SimDeliverForge` receive pipeline `dfRecvHookC`
against `semRecvHookS` with `deliverForgeSemHook`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Expr Comp Env SMTagDF bits atomicSig atomicSessionOps fig8SmIfaceDF
  B PK PlainT PtT lpubT lpubV lctT fig8CtT fig8CtV fig8CtOfV smRrT smRrEnc smRrDec boolToParty)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8C SimFig8C SimCStateBounded
  inReceiveOnlyEpoch simParseRecvC onAcceptPure onAnswerPure deliverForgeSemHook)
open CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open CryptoGames.SM (RecvResult partyEnc pGet)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (evalCKS semFwdAnswerHookS semResyncHookS semFwdEvictHookS semFwdHookS semRecvHookS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (SanSnapExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT ghostChainEnc)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (scBase ssMir ssPq ssChains mEpoch mSafeInjE mSafeInjE_eval
   getChainDE eval_getChainDE ghostRejectsE eval_ghostRejectsE eval_findChainIdxE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
  (kDecOutT kDecOutV parseOutT parseOutV isZeroPtOptAtomicE isZeroPtOptAtomicE_eval
   parseRecvAtomicC_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (eqFig8CAtomicE eqFig8CAtomicE_eval defaultMcAtomicE defaultMcAtomicE_eval)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
  (dfFwdEvictInT dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutDec dfRecvOutT dfRecvSameInT
   dfStepDec dfStepEnc dfStepT fwdAnswerC fwdEvictC fwdEvictedE fwdHookC fwdInTE fwdNoneOutE
   fwdRecvDispatchC fwdRecvDispatchC_cost fwdRecvDispatchC_descBits_le fwdRecvDispatchC_queries
   fwdRecvNewC fwdRecvNewC_cost fwdRecvNewC_descBits_le fwdRecvNewC_queries
   fwdRecvSameC fwdRecvSameC_cost fwdRecvSameC_descBits_le fwdRecvSameC_queries
   fwdRefuseE fwdRejOutE fwdSaltEqE fwdScAmbE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdSkip
  (dfStepDec_dfStepEnc dfStepEnc_dfStepDec smRrDec_id_smRrEnc_id fwdEvalCKSC_eval fwdEvictedE_eval
   fwdHonestCE_eval fwdInTE_eval fwdMkCE_eval fwdNewGuardRejectE_eval fwdNoneOutE_eval
   fwdOnAcceptC_eval_enc fwdProbeC_eval fwdRefuseE_eval fwdRejOutE_eval fwdResyncC_eval
   fwdSaltEqE_eval fwdScAcceptUpdateE_eval fwdScAmbE_eval)

section RecvFwdProofs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "IDF" => fig8SmIfaceDF ℓ Pt

@[expose] def semRecvNewBranchDF (qep B T Kc : ℕ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool)
    (pq' : Bytes) (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32)
    (honestC : Option (SimFig8C Pt)) :
    OracleComp
      (unifSpec + CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.SimFig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
      (Option (RecvResult (Plain ℓ)) ×
        (LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt))) :=
  let P := paramsV1 C K idA idB
  let mkC (t : ℕ) (T : Option Pt) : SimFig8C Pt :=
    match honestC with
    | some c => if c.2.2.2 = lct.2.2 then c else ((t, T), lct)
    | none => ((t, T), lct)
  let evicted := (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true
  let saltEq := (honestC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true
  let amb := inReceiveOnlyEpoch sC.base.mir Q ||
    (Q == CryptoGames.Party.A && (sC.base.chains Q).any (·.key.isNone))
  let sCAmb : LibsignalToModularSchemeSimState Bytes Pt ℓ :=
    { sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }
  if evicted && saltEq then
    pure (some .rejected, (sC, ex))
  else if T? == some 0 then
    pure (some .rejected, (sC, ex))
  else if inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i) then
    pure (some .rejected, (sCAmb, ex))
  else
    match T? with
    | none => pure (some .rejected, (sCAmb, ex))
    | some T₀ =>
      if evicted then
        semFwdEvictHookS P Dh encPt encT lam T
          (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
          qep sCAmb ex Q w isDel pk pq' ((sC.base.mir.epoch Q + 1, some T₀), lct)
      else
        semFwdHookS P Dh encPt encT lam T Kc
          (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
          qep B sCAmb ex Q w isDel none pk pq' honestC (mkC (sC.base.mir.epoch Q + 1) (some T₀))

@[expose] def semRecvSameBranchDF (qep B T Kc : ℕ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool)
    (pq' : Bytes) (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32)
    (honestC : Option (SimFig8C Pt)) (ci : ℕ) :
    OracleComp
      (unifSpec + CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.SimFig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
      (Option (RecvResult (Plain ℓ)) ×
        (LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt))) :=
  let P := paramsV1 C K idA idB
  let mkC (t : ℕ) (T : Option Pt) : SimFig8C Pt :=
    match honestC with
    | some c => if c.2.2.2 = lct.2.2 then c else ((t, T), lct)
    | none => ((t, T), lct)
  let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
  if g.rejects i then
    pure (some .rejected, (sC, ex))
  else
    semFwdHookS P Dh encPt encT lam T Kc
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep B sC ex Q w isDel (some ci) pk pq' honestC (mkC g.epoch T?)

/-- Full atomic `semRecvHookS` `Comp` over `fig8SmIfaceDF ℓ Pt`. -/
@[expose] def dfRecvHookC (qep q : ℕ) :
    Comp AOps IDF [dfRecvInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  fwdRecvDispatchC C K idA idB Dh encPt encT decT lam q
    (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)
    (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)

theorem dfRecvHookC_queries (qep q : ℕ) :
    (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 :=
  fwdRecvDispatchC_queries C K idA idB Dh encPt encT decT lam q _ _
    (fwdRecvNewC_queries C K idA idB Dh encPt encT decT lam qep q)
    (fwdRecvSameC_queries C K idA idB Dh encPt encT decT lam qep q)

theorem dfRecvHookC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).cost ≤
      185000000 + 40000000 * q + 512 * bits (qep + 1) :=
  Nat.le_trans (fwdRecvDispatchC_cost C K idA idB Dh encPt encT decT lam q hℓ _ _) (by
    have := fwdRecvNewC_cost (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
    have := fwdRecvSameC_cost (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
    omega)

theorem dfRecvHookC_descBits_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      (2 ^ 20 + 2 ^ 18) + (2 ^ 12 + 2 ^ 10) * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
  Nat.le_trans (fwdRecvDispatchC_descBits_le C K idA idB Dh encPt encT decT lam qep q hℓ _ _) (by
    have := fwdRecvNewC_descBits_le C K idA idB Dh encPt encT decT lam qep q hℓ
    have := fwdRecvSameC_descBits_le C K idA idB Dh encPt encT decT lam qep q hℓ
    omega)

private theorem eval_ret_rej {m : Type → Type} [Monad m] [LawfulMonad m]
    {Γ : List (Ty ASig)} {stE : Expr AOps Γ (dfStepT ℓ Pt)} {ρ : Env Γ}
    (st : LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt))
    (hst : dfStepDec (stE.eval ρ) = st) :
    dfRecvOutDec <$> (pure ((fwdRejOutE C K Dh encPt encT decT lam stE).eval ρ) : m _) =
      pure (some .rejected, st) := by
  rw [map_pure, fwdRejOutE_eval, hst]

private theorem eval_ret_none {m : Type → Type} [Monad m] [LawfulMonad m]
    {Γ : List (Ty ASig)} {stE : Expr AOps Γ (dfStepT ℓ Pt)} {ρ : Env Γ}
    (st : LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt))
    (hst : dfStepDec (stE.eval ρ) = st) :
    dfRecvOutDec <$> (pure ((fwdNoneOutE C K Dh encPt encT decT lam stE).eval ρ) : m _) =
      pure (none, st) := by
  rw [map_pure, fwdNoneOutE_eval, hst]

theorem fwdAnswerC_eval (qep Lq T : ℕ) (_hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (pk : PublicKey) (pq' : Bytes)
    (c' : Fig8C Pt) (hst : stE.eval ρ = dfStepEnc (sC, ex)) (hq : qBE.eval ρ = partyEnc Q)
    (hw : wE.eval ρ = w) (hd : isDelE.eval ρ = isDel) (hci : ci?E.eval ρ = ci?)
    (hpk : pkE.eval ρ = pk) (hpq : pq'E.eval ρ = pq') (hc' : c'E.eval ρ = fig8CtV c')
    (hbnd : SimCStateBounded Lq sC) (hextra : SanSnapExtra C K sC) :
    (dfRecvOutDec <$> (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
        stE qBE wE isDelE ci?E pkE pq'E c'E).eval ρ) =
    semFwdAnswerHookS (paramsV1 C K idA idB) Dh encPt encT lam T
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep sC ex Q w isDel ci? pk pq' c' := by
  dsimp only [fwdAnswerC, semFwdAnswerHookS]
  let tupV : (Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32)
      (.prod .bool (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))).denote :=
    (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel, (ci?, (pk, (pq', fig8CtV c')))))))
  let ρ1 := Env.cons tupV ρ
  rw [Comp.eval, Comp.eval, show (Expr.pair stE (.pair qBE (.pair wE (.pair isDelE
      (.pair ci?E (.pair pkE (.pair pq'E c'E))))))).eval ρ = tupV by
    simp [Expr.eval, tupV, hst, hq, hw, hd, hci, hpk, hpq, hc'], pure_bind, Comp.eval]
  let inTB := sC.base.honest.any fun wc => decide (wc.2 = c') && (sC.base.mir.inTransit Q.other wc.1).isSome
  rw [Comp.eval, fwdInTE_eval C K Dh encPt encT decT lam Lq _ _ _ ρ1 sC.base Q c'
    rfl rfl rfl hbnd.base.honest_le hbnd.base.trans_le hextra.2.2.2]
  have hbp : boolToParty (partyEnc Q) = Q := by cases Q <;> rfl
  have hct : fig8CtOfV (ℓ := ℓ) (Pt := Pt) (fig8CtV c') = c' := SimFig8LoopAndCost.fig8CtOfV_fig8CtV c'
  have hqEq : (if inTB then (Comp.query (O := AOps) (I := IDF) SMTagDF.dl
        (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))).eval ρ1
      else (Comp.query (O := AOps) (I := IDF) SMTagDF.ij
        (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))).eval ρ1) =
      Option.map (smRrEnc fun (pub, m) => (lpubV pub, m)) <$>
        (if inTB then CryptoGames.SM.Construction.DeliverForge.deliverQueryDF Q c'
         else CryptoGames.SM.Construction.DeliverForge.injectQueryDF Q c') := by
    cases inTB <;> (simp only [Comp.eval, Expr.eval, Expr.v0,
      _root_.ReductionDsl.Env.get_cons_zero, ρ1, tupV, fig8SmIfaceDF]; rw [hbp, hct]; rfl)
  have hshEq : (if inTB then (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onDl Q c' ex
      else (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onIj Q c' ex) =
      (fun r => (r, ex)) <$>
        (if inTB then CryptoGames.SM.Construction.DeliverForge.deliverQueryDF Q c'
         else CryptoGames.SM.Construction.DeliverForge.injectQueryDF Q c') := by
    cases inTB <;> simp [deliverForgeSemHook, map_eq_bind_pure_comp]
  change dfRecvOutDec <$> ((if inTB then _ else _) >>= _) = (if inTB then _ else _) >>= _
  rw [hqEq, hshEq, map_bind, bind_map_left, bind_map_left]
  congr 1; funext res
  let msgPairT := Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))
  rcases res with _ | (_ | ⟨t, i, pm?⟩)
  · simp only [Option.map, onAnswerPure, Comp.eval, Expr.eval, Expr.v0, Env.get]
    refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)
  · simp only [Option.map, smRrEnc, onAnswerPure, Comp.eval, Expr.eval, Expr.v0, Env.get]
    refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)
  · have hv0 : ∀ {t : Ty ASig} {Δ : List (Ty ASig)} (x : t.denote) (ρ' : Env Δ),
        (Expr.v0 (O := AOps)).eval (.cons x ρ') = x := fun _ _ => rfl
    simp only [Option.map, smRrEnc, onAnswerPure]
    rw [Comp.eval, hv0]; dsimp only; rw [Comp.eval, hv0]; dsimp only; rw [Comp.eval]
    have hmE : ∀ (p0 : (Ty.prod .nat (.prod .nat (.opt msgPairT))).denote)
        {Δ : List (Ty ASig)} (ρ' : Env Δ),
        p0.2.2 = (pm?.map fun (pub, m) => (lpubV pub, m)) →
        (Expr.caseOpt (O := AOps) (.snd (.snd .v0)) (.snd (.fst (defaultMcAtomicE (C := C)
          (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))))
          (.snd .v0)).eval (.cons p0 ρ') = (pm?.map (·.2)).getD default := by
      intro p0 _ ρ' hp0
      simp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get_cons_zero]
      rw [hp0]; rcases pm? with _ | ⟨pub, m⟩ <;> simp [defaultMcAtomicE_eval]
    rw [fwdOnAcceptC_eval_enc C K Dh encPt encT decT lam qep Lq _ _ _ _ _ _ _ _ _ _
      _ sC.base ci? pk Q w isDel t i ((pm?.map (·.2)).getD default) pq'
      rfl rfl rfl rfl rfl rfl rfl rfl (hmE _ _ (by cases pm? <;> rfl)) rfl
      hbnd.base (hextra.2.1 Q).1 (hextra.2.1 Q).2]
    simp only [pure_bind, Comp.eval, map_pure]; clear hmE
    rcases pm? with _ | ⟨_, m⟩ <;> dsimp only [Option.map, Option.getD]
    on_goal 1 => rcases onAcceptPure qep Q w isDel t i default ci? pk pq' sC.base with ⟨rr, base'⟩
    on_goal 2 => rcases onAcceptPure qep Q w isDel t i m ci? pk pq' sC.base with ⟨rr, base'⟩
    all_goals
      dsimp only [dfRecvOutDec, dfStepDec, Expr.eval]
      rw [fwdScAcceptUpdateE_eval C K idA idB Dh encPt encT decT lam T _ (.snd .v0) _ _
          _ sC base' Q c' rfl rfl rfl rfl]
      refine congrArg pure (Prod.ext ?_ (Prod.ext rfl ?_))
      · rcases rr with _ | r0
        · simp [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get_cons_zero]
        · simp [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get_cons_zero]
          exact smRrDec_id_smRrEnc_id r0
      · simp [Expr.eval, Expr.v4, _root_.ReductionDsl.Env.get_cons_succ,
          _root_.ReductionDsl.Env.get_cons_zero, tupV, dfStepEnc, List.map_map,
          Function.comp_def, SimFig8LoopAndCost.fig8CtOfV_fig8CtV]

theorem fwdEvictC_eval (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool) (pk : PublicKey) (pq' : Bytes) (c' : Fig8C Pt)
    (hst : stE.eval ρ = dfStepEnc (sC, ex)) (hq : qBE.eval ρ = partyEnc Q)
    (hw : wE.eval ρ = w) (hd : isDelE.eval ρ = isDel)
    (hpk : pkE.eval ρ = pk) (hpq : pq'E.eval ρ = pq') (hc' : c'E.eval ρ = fig8CtV c')
    (hbnd : SimCStateBounded q sC) (hex : ex.length ≤ q) (hextra : SanSnapExtra C K sC) :
    (dfRecvOutDec <$> (fwdEvictC C K idA idB Dh encPt encT decT lam qep q
        stE qBE wE isDelE pkE pq'E c'E).eval ρ) =
    semFwdEvictHookS (paramsV1 C K idA idB) Dh encPt encT lam (50000 * q)
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep sC ex Q w isDel pk pq' c' := by
  dsimp only [fwdEvictC, semFwdEvictHookS]
  let tupV : (dfFwdEvictInT ℓ Pt).denote := (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel, (pk, (pq', fig8CtV c'))))))
  let ρ1 := Env.cons tupV ρ
  rw [Comp.eval, Comp.eval, show (Expr.pair stE (.pair qBE (.pair wE (.pair isDelE
      (.pair pkE (.pair pq'E c'E)))))).eval ρ = tupV by simp [Expr.eval, tupV, hst, hq, hw, hd, hpk, hpq, hc'],
    pure_bind, Comp.eval, show (Expr.and (O := AOps) (.fst (.snd (.snd (.snd .v0))))
      (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v0))))))).eval ρ1 = (isDel && !(sC.base.mir.safeInj 3)) by
    dsimp only [Expr.eval]; rw [mSafeInjE_eval _ ρ1 sC.base.mir rfl]; rfl]
  cases hc : (isDel && !(sC.base.mir.safeInj 3))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fwdAnswerC_eval C K idA idB Dh encPt encT decT lam qep q (50000 * q) hℓ
      _ _ _ _ .none _ _ _ ρ1 sC ex Q w isDel none pk pq' c' rfl rfl rfl rfl rfl rfl rfl rfl hbnd hextra
  · simp only [↓reduceIte, Comp.eval]
    rw [← fwdProbeC_eval C K Dh encPt encT decT lam q (.fst (.snd .v0))
        (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) (.snd (.fst .v0)) ρ1 Q c' ex rfl rfl rfl hex,
      map_bind, bind_map_left]
    congr 1; funext ex_raw
    refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex_raw.map fig8CtOfV) ?_
    exact Prod.ext (SimFig8LoopAndCost.simFullDec_simFullEnc sC) rfl

theorem fwdHookC_eval (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (pk : PublicKey) (pq' : Bytes)
    (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt)
    (hst : stE.eval ρ = dfStepEnc (sC, ex)) (hq : qBE.eval ρ = partyEnc Q)
    (hw : wE.eval ρ = w) (hd : isDelE.eval ρ = isDel) (hci : ci?E.eval ρ = ci?)
    (hpk : pkE.eval ρ = pk) (hpq : pq'E.eval ρ = pq')
    (hhc : honestCE.eval ρ = honestC.map fig8CtV) (hc' : c'E.eval ρ = fig8CtV c')
    (hbnd : SimCStateBounded q sC) (hex : ex.length ≤ q) (hextra : SanSnapExtra C K sC) :
    (dfRecvOutDec <$> (fwdHookC C K idA idB Dh encPt encT decT lam qep q
        stE qBE wE isDelE ci?E pkE pq'E honestCE c'E).eval ρ) =
    semFwdHookS (paramsV1 C K idA idB) Dh encPt encT lam (50000 * q) (25001 * q + 25000)
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep (2 ^ 32) sC ex Q w isDel ci? pk pq' honestC c' := by
  dsimp only [fwdHookC, semFwdHookS]
  let tupV : (dfFwdInT ℓ Pt).denote :=
    (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel, (ci?, (pk, (pq', (honestC.map fig8CtV, fig8CtV c'))))))))
  let ρ1 := Env.cons tupV ρ
  rw [Comp.eval, Comp.eval, show (Expr.pair stE (.pair qBE (.pair wE (.pair isDelE
      (.pair ci?E (.pair pkE (.pair pq'E (.pair honestCE c'E)))))))).eval ρ = tupV by
    simp [Expr.eval, tupV, hst, hq, hw, hd, hci, hpk, hpq, hhc, hc'], pure_bind]
  rcases honestC with _ | c
  · rw [Comp.eval, show (Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) : Expr AOps _ _).eval ρ1 =
      none from rfl]
    exact fwdAnswerC_eval C K idA idB Dh encPt encT decT lam qep q (50000 * q) hℓ
      _ _ _ _ _ _ _ _ ρ1 sC ex Q w isDel ci? pk pq' c' rfl rfl rfl rfl rfl rfl rfl rfl hbnd hextra
  · rw [Comp.eval, show (Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) : Expr AOps _ _).eval ρ1 =
      some (fig8CtV (ℓ := ℓ) (Pt := Pt) c) from rfl]; dsimp only
    let ρ2 := Env.cons (t := fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV (ℓ := ℓ) (Pt := Pt) c) ρ1
    rw [Comp.eval, show (Expr.and (O := AOps) (.not (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .v0
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))))
        (.and (.fst (.snd (.snd (.snd .v1)))) (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v1)))))))).eval ρ2 =
        (!(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3))) by
      dsimp only [Expr.eval]
      rw [eqFig8CAtomicE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) .v0 _ ρ2 c c' rfl rfl, mSafeInjE_eval _ ρ2 sC.base.mir rfl]; rfl]
    cases hg : (!(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fwdAnswerC_eval C K idA idB Dh encPt encT decT lam qep q (50000 * q) hℓ
        _ _ _ _ _ _ _ _ ρ2 sC ex Q w isDel ci? pk pq' c' rfl rfl rfl rfl rfl rfl rfl rfl hbnd hextra
    · simp only [↓reduceIte, Comp.eval]
      rw [fwdEvalCKSC_eval C K idA idB Dh encPt encT decT lam q (50000 * q) (25001 * q + 25000) (2 ^ 32) hℓ
        _ _ _ .v0 _ ρ2 sC Q w c c' rfl rfl rfl rfl rfl hbnd hextra, pure_bind]
      rcases evalCKS (paramsV1 C K idA idB) Dh encPt encT lam (50000 * q) (25001 * q + 25000) (2 ^ 32)
          sC Q w c c' with _ | r
      · simp only [Option.map]; rw [show (Expr.v0 (O := AOps)).eval
          (Env.cons (t := .opt (.opt (kDecOutT ℓ Pt))) none ρ2) = none from rfl]; dsimp only
        let ρ3 := Env.cons (t := .opt (.opt (kDecOutT ℓ Pt))) none ρ2
        rw [← fwdProbeC_eval C K Dh encPt encT decT lam q (.fst (.snd .v2))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2))
            ρ3 Q c' ex rfl rfl rfl hex,
          map_bind, bind_map_left]
        congr 1; funext ex_raw
        refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex_raw.map fig8CtOfV) ?_
        exact Prod.ext (SimFig8LoopAndCost.simFullDec_simFullEnc sC) rfl
      · simp only [Option.map]
        rw [show ∀ {t : Ty ASig} {Δ : List (Ty ASig)} (x : t.denote) (ρ' : Env Δ),
            (Expr.v0 (O := AOps)).eval (.cons x ρ') = x from fun _ _ => rfl]; dsimp only
        refine fwdResyncC_eval C K idA idB Dh encPt encT decT lam qep q (50000 * q) hℓ
          _ _ _ _ _ _ .v2 .v0 _ sC ex Q w ci? pk pq' c r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hbnd hextra
        all_goals try rfl

theorem fwdRecvNewC_eval (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool) (pq' : Bytes) (i : ℕ) (pk : PublicKey)
    (T? : Option Pt) (lct : ℕ × LibsignalCiphertextWithSalt32) (honestC : Option (Fig8C Pt))
    (hbnd : SimCStateBounded q sC) (hex : ex.length ≤ q) (hextra : SanSnapExtra C K sC) :
    (dfRecvOutDec <$> (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q).eval
        (.cons (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel,
          (parseOutV (pq', (i, (pk, (T?, lct)))), honestC.map fig8CtV))))) .nil)) =
    semRecvNewBranchDF C K idA idB Dh encPt encT lam qep (2 ^ 32) (50000 * q) (25001 * q + 25000)
      sC ex Q w isDel pq' i pk T? lct honestC := by
  let ρ0 : Env [dfRecvNewInT ℓ Pt] := .cons (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel,
    (parseOutV (pq', (i, (pk, (T?, lct)))), honestC.map fig8CtV))))) .nil
  let evicted := (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true
  let saltEq := (honestC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true
  let amb := inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
  let sCAmb : LibsignalToModularSchemeSimState Bytes Pt ℓ :=
    { sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }
  dsimp only [fwdRecvNewC, semRecvNewBranchDF]
  rw [Comp.eval, show (Expr.and (O := AOps) (fwdEvictedE C K Dh encPt encT decT lam _ _ _)
      (fwdSaltEqE C K Dh encPt encT decT lam _ _)).eval ρ0 = (evicted && saltEq) by
    dsimp only [Expr.eval]
    rw [fwdEvictedE_eval C K Dh encPt encT decT lam _ _ _ ρ0 honestC sC.base Q rfl rfl rfl,
      fwdSaltEqE_eval C K Dh encPt encT decT lam _ _ ρ0 honestC lct rfl rfl]]
  cases h1 : (evicted && saltEq)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Comp.eval, isZeroPtOptAtomicE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) _ ρ0,
      show (Expr.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))) :
        Expr AOps _ _).eval ρ0 = T? from rfl]
    cases h2 : (T? == some 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hstAmb0 : (Expr.pair (O := AOps) (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v0))
          (.fst (.snd .v0))) (.snd (.fst .v0))).eval ρ0 = dfStepEnc (sCAmb, ex) := by
        dsimp only [Expr.eval, dfStepEnc]
        rw [fwdScAmbE_eval C K Dh encPt encT decT lam _ _ ρ0 sC Q rfl rfl (hextra.2.1 Q).1]; rfl
      rw [Comp.eval, fwdNewGuardRejectE_eval C K Dh encPt encT decT lam _ _ _ ρ0 sC.base Q i rfl rfl rfl]
      cases h3 : (inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases T? with _ | T₀
        · rw [Comp.eval, show (Expr.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))) :
            Expr AOps _ _).eval ρ0 = (none : Option Pt) from rfl]; dsimp only [Comp.eval]
          refine eval_ret_rej C K Dh encPt encT decT lam (sCAmb, ex) ?_
          rw [hstAmb0, dfStepDec_dfStepEnc]
        · let T₀V : (PtT (ℓ := ℓ) (Pt := Pt)).denote := T₀
          rw [Comp.eval, show (Expr.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))) :
            Expr AOps _ _).eval ρ0 = some T₀V from rfl]; dsimp only
          let ρ1 := Env.cons (t := PtT (ℓ := ℓ) (Pt := Pt)) T₀V ρ0
          have hbndAmb : SimCStateBounded q sCAmb := by
            dsimp only [sCAmb]; cases amb <;> exact ⟨⟨hbnd.base.trans_le, hbnd.base.chall_le,
              hbnd.base.honest_le, hbnd.base.comp_u, hbnd.base.chainsA_le, hbnd.base.chainsB_le⟩,
              hbnd.sent_le, hbnd.snaps_le⟩
          have hextraAmb : SanSnapExtra C K sCAmb := by dsimp only [sCAmb]; cases amb <;> exact hextra
          have hstAmb1 : (Expr.pair (O := AOps) (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v1))
              (.fst (.snd .v1))) (.snd (.fst .v1))).eval ρ1 = dfStepEnc (sCAmb, ex) := by
            dsimp only [Expr.eval, dfStepEnc]
            rw [fwdScAmbE_eval C K Dh encPt encT decT lam _ _ ρ1 sC Q rfl rfl (hextra.2.1 Q).1]; rfl
          rw [Comp.eval, fwdEvictedE_eval C K Dh encPt encT decT lam _ _ _ ρ1 honestC sC.base Q rfl rfl rfl]
          cases hevB : ((honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine fwdHookC_eval C K idA idB Dh encPt encT decT lam qep q hℓ
              _ _ _ _ _ _ _ _ _ ρ1 sCAmb ex Q w isDel none pk pq' honestC _
              hstAmb1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hbndAmb hex hextraAmb
            all_goals try rfl
            exact fwdMkCE_eval C K Dh encPt encT decT lam _ _ _ _ ρ1 honestC
              (sC.base.mir.epoch Q + 1) (some T₀) lct rfl (by cases Q <;> rfl) rfl rfl
          · simp only [↓reduceIte]
            refine fwdEvictC_eval C K idA idB Dh encPt encT decT lam qep q hℓ
              _ _ _ _ _ _ _ ρ1 sCAmb ex Q w isDel pk pq' ((sC.base.mir.epoch Q + 1, some T₀), lct)
              hstAmb1 ?_ ?_ ?_ ?_ ?_ ?_ hbndAmb hex hextraAmb
            all_goals try rfl
            cases Q <;> rfl
      · simp only [↓reduceIte, Comp.eval]
        refine eval_ret_rej C K Dh encPt encT decT lam (sCAmb, ex) ?_
        rw [hstAmb0, dfStepDec_dfStepEnc]
    · simp only [↓reduceIte, Comp.eval]
      refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)
  · simp only [↓reduceIte, Comp.eval]
    refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)

theorem fwdRecvSameC_eval (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool) (pq' : Bytes) (i : ℕ) (pk : PublicKey)
    (T? : Option Pt) (lct : ℕ × LibsignalCiphertextWithSalt32) (honestC : Option (Fig8C Pt)) (ci : ℕ)
    (hbnd : SimCStateBounded q sC) (hex : ex.length ≤ q) (hextra : SanSnapExtra C K sC) :
    (dfRecvOutDec <$> (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q).eval
        (.cons (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel,
          (parseOutV (pq', (i, (pk, (T?, lct)))), (honestC.map fig8CtV, ci)))))) .nil)) =
    semRecvSameBranchDF C K idA idB Dh encPt encT lam qep (2 ^ 32) (50000 * q) (25001 * q + 25000)
      sC ex Q w isDel pq' i pk T? lct honestC ci := by
  let ρ0 : Env [dfRecvSameInT ℓ Pt] := .cons (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel,
    (parseOutV (pq', (i, (pk, (T?, lct)))), (honestC.map fig8CtV, ci)))))) .nil
  let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
  dsimp only [fwdRecvSameC, semRecvSameBranchDF]
  have hg0 : (getChainDE (O' := AOps) (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
      (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))).eval ρ0 = ghostChainEnc g :=
    eval_getChainDE _ _ ρ0 (sC.base.chains Q) (by cases Q <;> rfl) (hextra.2.1 Q).1
  have hsk : g.skipped.length ≤ 2000 := by
    change (((sC.base.chains Q)[ci]?).getD ⟨none, 0, 0, []⟩).skipped.length ≤ 2000
    rcases hget : (sC.base.chains Q)[ci]? with _ | gc
    · decide
    · exact (hextra.2.1 Q).2 gc (List.mem_of_getElem? hget)
  rw [Comp.eval, eval_ghostRejectsE _ _ ρ0 g hg0 hsk,
    show (Expr.fst (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))) : Expr AOps _ _).eval ρ0 = i from rfl]
  cases hr : g.rejects i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine fwdHookC_eval C K idA idB Dh encPt encT decT lam qep q hℓ
      _ _ _ _ _ _ _ _ _ ρ0 sC ex Q w isDel (some ci) pk pq' honestC _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hbnd hex hextra
    all_goals try rfl
    exact fwdMkCE_eval C K Dh encPt encT decT lam _ _ _ _ ρ0 honestC g.epoch T? lct rfl
      (by dsimp only [Expr.eval]; rw [hg0]; rfl) rfl rfl
  · simp only [↓reduceIte, Comp.eval]
    refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)

theorem dfRecvHookC_eval (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (s_raw : (dfStepT ℓ Pt).denote) (Q : Party) (w : Bytes) (isDel : Bool)
    (hbnd : SimCStateBounded q (dfStepDec s_raw).1)
    (hex : (dfStepDec s_raw).2.length ≤ q) (hextra : SanSnapExtra C K (dfStepDec s_raw).1) :
    (dfRecvOutDec <$> (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q).eval
        (.cons (s_raw, (partyEnc Q, (w, isDel))) .nil)) =
    semRecvHookS (paramsV1 C K idA idB) Dh encPt encT decT lam (50000 * q) (25001 * q + 25000)
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep (2 ^ 32) (dfStepDec s_raw).1 (dfStepDec s_raw).2 Q w isDel := by
  let sC := (dfStepDec s_raw).1; let ex := (dfStepDec s_raw).2
  rw [(dfStepEnc_dfStepDec s_raw).symm, dfStepDec_dfStepEnc (sC, ex)]
  let ρ0 : Env [dfRecvInT ℓ Pt] := .cons (dfStepEnc (sC, ex), (partyEnc Q, (w, isDel))) .nil
  dsimp only [dfRecvHookC, fwdRecvDispatchC, semRecvHookS]
  rw [Comp.eval, fwdRefuseE_eval C K Dh encPt encT decT lam q _ _ _ _ ρ0 sC.base Q w isDel
    rfl rfl rfl rfl hbnd.base.trans_le]
  have hcodec : (paramsV1 C K idA idB).codec = CryptoVerification.LibsignalProtoCodec.protoSignalCodec := rfl
  rw [hcodec]
  cases href : (sC.base.stopped || sC.base.mir.win || (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
      (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
        !(CryptoGames.Ratchet.LibsignalInst.ratchetKeyAdmissible
          CryptoVerification.LibsignalProtoCodec.protoSignalCodec decT encT w))))
  · simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval]
    rw [parseRecvAtomicC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) IDF idA idB (2 ^ 32) _ _ _ ρ0 (partyEnc Q) (sC.base.pq Q) w
      rfl (by cases Q <;> rfl) rfl (hextra.1 Q), pure_bind]
    rcases simParseRecvC (paramsV1 C K idA idB) decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩
    · simp only [Option.map, Expr.eval, Expr.v0, Env.get]
      refine eval_ret_rej C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)
    · simp only [Option.map]
      let pv : (parseOutT ℓ Pt).denote := parseOutV (ℓ := ℓ) (Pt := Pt) (pq', (i, (pk, (T?, lct))))
      rw [show (Expr.v0 (O := AOps)).eval (Env.cons (t := .opt (parseOutT ℓ Pt)) (some pv) ρ0) =
        some pv from rfl]; dsimp only
      let ρ2 := Env.cons (t := parseOutT ℓ Pt) pv (Env.cons (t := .opt (parseOutT ℓ Pt)) (some pv) ρ0)
      have hf := eval_findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
        (.fst (.snd (.snd .v0))) ρ2 (sC.base.chains Q) (by cases Q <;> rfl) (hextra.2.1 Q).1
      change _ = (sC.base.chains Q).findIdx? (fun g => g.key == some pk) at hf
      let honestC := (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      rcases hci : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci
      · rw [hci] at hf ⊢; rw [hf]; dsimp only
        rw [show (Expr.pair _ _).eval ρ2 =
          (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel, (pv, honestC.map fig8CtV))))) by
          dsimp only [Expr.eval]
          rw [fwdHonestCE_eval C K Dh encPt encT decT lam q _ _ _ ρ2 sC.base Q w rfl rfl rfl hbnd.base.honest_le]; rfl,
          pure_bind, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_eval]
        exact fwdRecvNewC_eval C K idA idB Dh encPt encT decT lam qep q hℓ
          sC ex Q w isDel pq' i pk T? lct honestC hbnd hex hextra
      · rw [hci] at hf ⊢; rw [hf]; dsimp only
        let ρ3 := Env.cons (t := .nat) ci ρ2
        rw [show (Expr.pair _ _).eval ρ3 =
          (dfStepEnc (sC, ex), (partyEnc Q, (w, (isDel, (pv, (honestC.map fig8CtV, ci)))))) by
          dsimp only [Expr.eval]
          rw [fwdHonestCE_eval C K Dh encPt encT decT lam q _ _ _ ρ3 sC.base Q w rfl rfl rfl hbnd.base.honest_le]; rfl,
          pure_bind, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_eval]
        exact fwdRecvSameC_eval C K idA idB Dh encPt encT decT lam qep q hℓ
          sC ex Q w isDel pq' i pk T? lct honestC ci hbnd hex hextra
  · simp only [↓reduceIte, Comp.eval]
    refine eval_ret_none C K Dh encPt encT decT lam (sC, ex) ?_; exact dfStepDec_dfStepEnc (sC, ex)

end RecvFwdProofs

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
