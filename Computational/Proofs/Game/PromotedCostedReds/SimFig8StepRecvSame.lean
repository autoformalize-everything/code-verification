/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameKept
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import

/-!
# Existing-Epoch Receive Branch for the Atomic `simFig8` Step

Proves `.eval` correctness for the resync and forward-hook subprograms (`SimFig8FwdHookSpec`)
and the existing-chain receive branch (`SimFig8RecvSameSpec`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp bits
  atomicSig atomicSessionOps fig8SmIface B PlainT PK PtT
  lpubT lpubV lctT lctV fig8CtT fig8CtV fig8CtOfV smRrEnc
  recvResultT recvResultEnc recvResultDec partyToBool boolToParty SMTag)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8C Fig8Comp GhostChain SimState
  SimCStateBounded onAcceptPure onAnswerPure)
open CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState)
open CryptoGames.SM (RecvResult partyEnc pGet pSet pGet_eval pSet_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (evalCKS figS fsS semFwdAnswerHookS semFwdHookS semResyncHookS)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simFullT simFullEnc simFullDec simFullDec_simFullEnc simBaseT simBaseEnc
   keptEnc ghostChainEnc fig8CtOfV_fig8CtV fig8IdSemHook)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (scBase scKept scSent scSnaps scMk ssMir ssChains getChainDE eval_getChainDE
   eval_ghostRejectsE mSafeInjE mSafeInjE_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
  (kDecOutT kDecOutV parseOutV partyToBool_eq_partyEnc)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (eqFig8CAtomicE eqFig8CAtomicE_eval keptRecvAtomicE keptRecvAtomicE_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (SanSnapExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
  (recvOutT smRrFullT resyncInpT fwdAnsInpT fwdHookInpT recvSameInpT
   inTransitHonestE mkCE scUpdateKeptRecv
   rsySC rsyQ rsyW rsyCi? rsyPk rsyPq' rsyC rsyR semResyncAtomicC
   fwaSC fwaQ fwaW fwaIsDel fwaCi? fwaPk fwaPq' fwaC' semFwdAnswerAtomicC
   fwhSC fwhQ fwhW fwhIsDel fwhHonest fwhC' fwhToAnsInp
   semFwdHookAtomicC semFwdHookAtomicC_queries semFwdHookAtomicC_cost semFwdHookAtomicC_descBits_le
   poI poPk poPq' poT? poLct rsmSC rsmQ rsmW rsmIsDel rsmParsed rsmHonest rsmCi
   recvSameBranchAtomicC recvSameBranchAtomicC_queries recvSameBranchAtomicC_cost
   recvSameBranchAtomicC_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameKept
  (evalCKSAtomicC_eval inTransitHonestE_eval mkCE_eval onAcceptPureAtomicC_eval onAnswerPureAtomicC_eval)

/-- Semantic existing-epoch (`findIdx? = some ci`) sub-branch of `semRecvHookS` with
`fig8IdSemHook none` (projecting away the `Unit` extra state). -/
@[expose] def semRecvSameBranch {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qep B T Kc : ℕ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (pq' : Bytes) (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32)
    (honestC : Option (SimFig8C Pt)) (ci : ℕ) :
    Fig8Comp Pt ℓ (Option (RecvResult (Plain ℓ)) × LibsignalToModularSchemeSimState Bytes Pt ℓ) :=
  let P := paramsV1 C K idA idB
  let mkC (t : ℕ) (T : Option Pt) : SimFig8C Pt :=
    match honestC with
    | some c => if c.2.2.2 = lct.2.2 then c else ((t, T), lct)
    | none => ((t, T), lct)
  let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
  if g.rejects i then
    pure (some .rejected, sC)
  else
    Prod.map id Prod.fst <$>
      semFwdHookS P Dh encPt encT lam T Kc (fig8IdSemHook (PQC := BitVec 512) none)
        qep B sC () Q w isDel (some ci) pk pq' honestC (mkC g.epoch T?)

section EvalTheorems

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem option_map_recvResultDec_enc (rr : Option (RecvResult (Plain ℓ))) :
    (rr.map (recvResultEnc (ℓ := ℓ) (Pt := Pt))).map (recvResultDec (Pt := Pt)) = rr := by
  rcases rr with _ | (_ | _) <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem getD_skipped_le (cs : List GhostChain) (ci : ℕ)
    (hsk : ∀ g ∈ cs, g.skipped.length ≤ 2000) :
    (cs.getD ci ⟨none, 0, 0, []⟩).skipped.length ≤ 2000 := by
  induction cs generalizing ci with
  | nil => simp
  | cons hd tl ih => cases ci with | zero => exact hsk hd (.head _) | succ k => exact ih k fun g hg => hsk g (.tail _ hg)

private theorem query_dl_eval {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (ρ : Env Γ) (Q : Party) (c : SimFig8C Pt) (harg : argE.eval ρ = (partyToBool Q, fig8CtV c)) :
    (Comp.query (O := AOps) (I := fig8SmIface ℓ Pt) SMTag.dl argE).eval ρ =
    (Option.map (smRrEnc (ℓ := ℓ) (Pt := Pt) fun (pub, m) => (lpubV pub, m)) <$>
      CryptoGames.SM.deliverQuery (St := Fig8St Pt)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt) Q c) := by
  have hp : (boolToParty (argE.eval ρ).1, fig8CtOfV (argE.eval ρ).2) = (Q, c) := by
    rw [harg, show boolToParty (partyToBool Q) = Q by cases Q <;> rfl, fig8CtOfV_fig8CtV]
  simp only [Comp.eval, fig8SmIface]; rw [hp]; rfl

private theorem query_ij_eval {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr AOps Γ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (ρ : Env Γ) (Q : Party) (c : SimFig8C Pt) (harg : argE.eval ρ = (partyToBool Q, fig8CtV c)) :
    (Comp.query (O := AOps) (I := fig8SmIface ℓ Pt) SMTag.ij argE).eval ρ =
    (Option.map (smRrEnc (ℓ := ℓ) (Pt := Pt) fun (pub, m) => (lpubV pub, m)) <$>
      CryptoGames.SM.injectQuery (St := Fig8St Pt)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt) Q c) := by
  have hp : (boolToParty (argE.eval ρ).1, fig8CtOfV (argE.eval ρ).2) = (Q, c) := by
    rw [harg, show boolToParty (partyToBool Q) = Q by cases Q <;> rfl, fig8CtOfV_fig8CtV]
  simp only [Comp.eval, fig8SmIface]; rw [hp]; rfl

omit [SampleableType Pt] in
private theorem scMk_updateKeptRecv_eval (idA idB : IdentityKey) (T : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (baseE : Expr AOps Γ (simBaseT ℓ Pt))
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (base' : SimState Bytes Pt ℓ) (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (c : SimFig8C Pt)
    (hb : baseE.eval ρ = simBaseEnc base') (hsC : sCE.eval ρ = simFullEnc sC)
    (hqB : qBE.eval ρ = partyToBool Q) (hc : cE.eval ρ = fig8CtV c) :
    (scMk baseE (scUpdateKeptRecv idA idB T sCE qBE cE) (scSent sCE) (scSnaps sCE)).eval ρ =
      simFullEnc
        { sC with
          base := base',
          kept := Function.update sC.kept Q
            (Kept.recv (ℓ := ℓ) (fig := figS (ℓ := ℓ) (paramsV1 C K idA idB) Dh encPt encT lam T)
              (fs := fsS (ℓ := ℓ) (paramsV1 C K idA idB) encT T) c (sC.kept Q)) } := by
  have hkab : (scKept sCE).eval ρ = (keptEnc (sC.kept .A), keptEnc (sC.kept .B)) := by
    simp [scKept, Expr.eval, hsC, simFullEnc]
  have hqE : qBE.eval ρ = partyEnc Q := by rw [hqB, partyToBool_eq_partyEnc]
  have hkR := keptRecvAtomicE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB T (pGet (scKept sCE) qBE) cE ρ (sC.kept Q) c
    (pGet_eval (scKept sCE) qBE ρ (fun R => keptEnc (sC.kept R)) Q hkab hqE) hc
  have hpS := pSet_eval (scKept sCE) qBE (keptRecvAtomicE idA idB T (pGet (scKept sCE) qBE) cE) ρ
    (fun R => keptEnc (sC.kept R)) Q hkab hqE
  rw [scMk, scUpdateKeptRecv]; simp only [Expr.eval, hb, hsC, hpS, hkR, scSent, scSnaps, simFullEnc]
  cases Q <;> rfl

private theorem eval_ret_rejected {Γ : List (Ty (atomicSig ℓ Pt))}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (hsC : sCE.eval ρ = simFullEnc sC) :
    (Prod.map (Option.map recvResultDec) simFullDec <$>
      (Comp.ret (I := fig8SmIface ℓ Pt) (.pair (.some (.inl .unit)) sCE)).eval ρ) =
    pure (some .rejected, sC) := by
  dsimp only [Comp.eval]; rw [map_pure]
  change pure (some (recvResultDec (.inl ())), simFullDec (sCE.eval ρ)) = _
  rw [hsC, simFullDec_simFullEnc]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem finish_out_pure {rr : Option (RecvResult (Plain ℓ))}
    {sC' : LibsignalToModularSchemeSimState Bytes Pt ℓ} {v : (simFullT ℓ Pt).denote}
    (hv : v = simFullEnc sC') :
    (pure (Prod.map (Option.map (recvResultDec (Pt := Pt))) simFullDec
      (rr.map recvResultEnc, v)) : Fig8Comp Pt ℓ _) = pure (rr, sC') := by
  rw [hv]; change pure ((rr.map recvResultEnc).map recvResultDec, simFullDec (simFullEnc sC')) = _
  rw [option_map_recvResultDec_enc, simFullDec_simFullEnc]

private theorem semResyncAtomicC_eval (idA idB : IdentityKey) (L qep T : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (resyncInpT ℓ Pt)) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (w : Bytes) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : Bytes)
    (c : SimFig8C Pt) (r : Option (ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))
    (hinp : inpE.eval ρ =
      (simFullEnc sC, (partyToBool Q, (w, (ci?, (Tpk, (pq', (fig8CtV c, r.map kDecOutV))))))))
    (hbnd : SimCStateBounded L sC) (hextra : SanSnapExtra C K sC) :
    (Prod.map (Option.map recvResultDec) simFullDec <$>
      (semResyncAtomicC idA idB L qep T inpE).eval ρ) =
    (Prod.map id Prod.fst <$>
      semResyncHookS (paramsV1 C K idA idB) Dh encPt encT lam T
        (fig8IdSemHook (PQC := BitVec 512) none) qep sC () Q w ci? Tpk pq' c r) := by
  unfold semResyncAtomicC semResyncHookS
  dsimp only [Comp.eval]; rw [hinp, pure_bind]
  rcases r with _ | ⟨t, i, pub, m'⟩
  · simp only [Option.map, rsyR, rsySC, map_pure, Expr.eval, Expr.v0,
      Env.get_cons_zero, Prod.map, recvResultDec, simFullDec_simFullEnc]; rfl
  · dsimp only [Option.map, rsyR, Expr.eval, Expr.v0, Env.get_cons_zero]
    let ρ1 := Env.cons (t := kDecOutT ℓ Pt) (kDecOutV (t, (i, (pub, m'))))
      (Env.cons (t := resyncInpT ℓ Pt)
        (simFullEnc sC, (partyToBool Q, (w, (ci?, (Tpk, (pq',
          (fig8CtV c, some (kDecOutV (t, (i, (pub, m'))))))))))) ρ)
    change (Prod.map (Option.map recvResultDec) simFullDec <$>
      ((Comp.query (O := AOps) (I := fig8SmIface ℓ Pt) SMTag.dl (.pair (rsyQ .v1) (rsyC .v1))).eval ρ1 >>= _)) = _
    rw [query_dl_eval (.pair (rsyQ .v1) (rsyC .v1)) ρ1 Q c rfl]
    dsimp only [fig8IdSemHook]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun res => ?_
    rcases res with _ | ⟨⟩ | ⟨t', i', pm'⟩
    · dsimp only [Option.map, Comp.eval, Expr.eval, Expr.v0, Env.get_cons_zero]; rw [pure_bind]
      change pure (some (CryptoGames.SM.RecvResult.rejected), simFullDec (simFullEnc sC)) = _
      rw [simFullDec_simFullEnc]; rfl
    · dsimp only [Option.map, smRrEnc, Comp.eval, Expr.eval, Expr.v0, Env.get_cons_zero]; rw [pure_bind]
      change pure (some (CryptoGames.SM.RecvResult.rejected), simFullDec (simFullEnc sC)) = _
      rw [simFullDec_simFullEnc]; rfl
    · rw [Option.map_some]; dsimp only [smRrEnc, Comp.eval, Expr.eval, Expr.v0, Env.get_cons_zero]
      let pmV := pm'.map fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m)
      let ρ4 := Env.cons (t := .prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))))))
        (t', (i', pmV)) (Env.cons (t := smRrFullT ℓ Pt) (.inr (t', (i', pmV)))
          (Env.cons (t := .opt (smRrFullT ℓ Pt)) (some (.inr (t', (i', pmV)))) ρ1))
      have hacc := onAcceptPureAtomicC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) L qep
        (.pair (scBase (rsySC .v4)) (.pair (rsyQ .v4) (.pair (rsyW .v4) (.pair (.bool true)
          (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.snd (.snd (.snd .v3)))
            (.pair (rsyCi? .v4) (.pair (rsyPk .v4) (rsyPq' .v4))))))))))
        ρ4 sC.base Q w true t i m' ci? Tpk pq' rfl hbnd.base.trans_le hbnd.base.chall_le
        hbnd.base.comp_le (hextra.2.1 Q)
      change (((SimFig8StepRecvSameCost.onAcceptPureAtomicC _ _ _).eval ρ4 >>= _) >>= _) = _
      rw [hacc, pure_bind]; dsimp only [Comp.eval]; rw [pure_bind]
      let accOut := onAcceptPure qep Q w true t i m' ci? Tpk pq' sC.base
      let ρ5 := Env.cons (t := .prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt))
        (accOut.1.map recvResultEnc, simBaseEnc accOut.2) ρ4
      exact finish_out_pure (scMk_updateKeptRecv_eval idA idB T (.snd .v0) (rsySC .v5) (rsyQ .v5)
        (rsyC .v5) ρ5 accOut.2 sC Q c rfl rfl rfl rfl)

private theorem semFwdAnswerAtomicC_eval (idA idB : IdentityKey) (L qep T : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : Bytes)
    (c' : SimFig8C Pt)
    (hinp : inpE.eval ρ =
      (simFullEnc sC, (partyToBool Q, (w, (isDel, (ci?, (Tpk, (pq', fig8CtV c'))))))))
    (hbnd : SimCStateBounded L sC) (hextra : SanSnapExtra C K sC) :
    (Prod.map (Option.map recvResultDec) simFullDec <$>
      (semFwdAnswerAtomicC idA idB L qep T inpE).eval ρ) =
    (Prod.map id Prod.fst <$>
      semFwdAnswerHookS (paramsV1 C K idA idB) Dh encPt encT lam T
        (fig8IdSemHook (PQC := BitVec 512) none) qep sC () Q w isDel ci? Tpk pq' c') := by
  unfold semFwdAnswerAtomicC semFwdAnswerHookS
  rw [Comp.eval, Comp.eval, hinp, pure_bind, Comp.eval]
  let ρ0 := Env.cons (t := fwdAnsInpT ℓ Pt)
    (simFullEnc sC, (partyToBool Q, (w, (isDel, (ci?, (Tpk, (pq', fig8CtV c'))))))) ρ
  have hinT := inTransitHonestE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) L (fwaSC .v0) (fwaQ .v0) (fwaC' .v0)
    ρ0 sC Q c' rfl rfl rfl hbnd.base.honest_le hbnd.base.trans_le hextra.2.2.2
  set inT := sC.base.honest.any fun wc => decide (wc.2 = c') && (sC.base.mir.inTransit Q.other wc.1).isSome
  set qComp : Fig8Comp Pt ℓ (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))) :=
    if inT then CryptoGames.SM.deliverQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q c'
    else CryptoGames.SM.injectQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q c'
  have hq : (Comp.ite (O := AOps) (t := .opt (smRrFullT ℓ Pt))
        (inTransitHonestE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) L (fwaSC .v0) (fwaQ .v0) (fwaC' .v0))
        (Comp.query (I := fig8SmIface ℓ Pt) SMTag.dl (.pair (fwaQ .v0) (fwaC' .v0)))
        (Comp.query (I := fig8SmIface ℓ Pt) SMTag.ij (.pair (fwaQ .v0) (fwaC' .v0)))).eval ρ0 =
      (Option.map (smRrEnc (ℓ := ℓ) (Pt := Pt) fun (pub, m) => (lpubV pub, m)) <$> qComp) := by
    rw [Comp.eval, hinT]; by_cases h : inT = true
    · simp only [h, ↓reduceIte, qComp]; exact query_dl_eval (.pair (fwaQ .v0) (fwaC' .v0)) ρ0 Q c' rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, qComp]; exact query_ij_eval (.pair (fwaQ .v0) (fwaC' .v0)) ρ0 Q c' rfl
  have hsh : (if inT then (fig8IdSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ) none).onDl Q c' ()
      else (fig8IdSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ) none).onIj Q c' ()) =
      (qComp >>= fun res => pure (res, ())) := by by_cases h : inT = true <;> simp [h, qComp, fig8IdSemHook]
  rw [hq]; dsimp only; rw [hsh]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun res => ?_
  let resV : (Ty.opt (smRrFullT ℓ Pt)).denote :=
    res.map (smRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      fun (pub, m) => (lpubV pub, m))
  have hans := onAnswerPureAtomicC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) L qep
    (.pair (scBase (fwaSC .v1)) (.pair (fwaQ .v1) (.pair (fwaW .v1) (.pair (fwaIsDel .v1)
      (.pair (fwaCi? .v1) (.pair (fwaPk .v1) (.pair (fwaPq' .v1) .v0)))))))
    (Env.cons (t := .opt (smRrFullT ℓ Pt)) resV ρ0)
    sC.base Q w isDel ci? Tpk pq' res rfl hbnd.base.trans_le hbnd.base.chall_le
    hbnd.base.comp_le (hextra.2.1 Q)
  change (((SimFig8StepRecvSameCost.onAnswerPureAtomicC _ _ _).eval _ >>= _) >>= _) = _
  rw [hans, pure_bind]; dsimp only [Comp.eval]; rw [pure_bind]
  let ansOut := onAnswerPure qep Q w isDel ci? Tpk pq' res sC.base
  let ρ2 := Env.cons (t := .prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt))
    (ansOut.1.map recvResultEnc, simBaseEnc ansOut.2) (Env.cons (t := .opt (smRrFullT ℓ Pt)) resV ρ0)
  rcases res with _ | ⟨⟩ | ⟨t', i', pm'⟩
  · exact finish_out_pure (rr := ansOut.1) (sC' := { sC with base := ansOut.2 }) rfl
  · exact finish_out_pure (rr := ansOut.1) (sC' := { sC with base := ansOut.2 }) rfl
  · exact finish_out_pure (scMk_updateKeptRecv_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB T (.snd .v0) (fwaSC .v2) (fwaQ .v2)
      (fwaC' .v2) ρ2 ansOut.2 sC Q c' rfl rfl rfl rfl)

theorem semFwdHookAtomicC_eval (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (fwdHookInpT ℓ Pt)) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : Bytes)
    (honestC : Option (SimFig8C Pt)) (c' : SimFig8C Pt)
    (hinp : inpE.eval ρ =
      (simFullEnc sC, (partyToBool Q, (w, (isDel, (ci?, (Tpk, (pq', (honestC.map fig8CtV, fig8CtV c')))))))))
    (hbnd : SimCStateBounded L sC) (hextra : SanSnapExtra C K sC) :
    (Prod.map (Option.map recvResultDec) simFullDec <$>
      (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE).eval ρ) =
    (Prod.map id Prod.fst <$>
      semFwdHookS (paramsV1 C K idA idB) Dh encPt encT lam T Kc
        (fig8IdSemHook (PQC := BitVec 512) none) qep B_cap sC () Q w isDel ci? Tpk pq' honestC c') := by
  unfold semFwdHookAtomicC semFwdHookS
  rw [Comp.eval, Comp.eval, hinp, pure_bind, Comp.eval]
  rcases honestC with _ | c
  · exact semFwdAnswerAtomicC_eval idA idB L qep T (fwhToAnsInp .v0) _ sC Q w isDel ci? Tpk pq' c' rfl hbnd hextra
  · dsimp only [Option.map, fwhHonest, Env.get_cons_zero]
    let ρ1 := Env.cons (t := fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV c)
      (Env.cons (t := fwdHookInpT ℓ Pt) (simFullEnc sC, (partyToBool Q, (w, (isDel,
        (ci?, (Tpk, (pq', (some (fig8CtV c), fig8CtV c')))))))) ρ)
    have hcond_eq : (Expr.and (O := AOps) (.not (eqFig8CAtomicE .v0 (fwhC' .v1)))
        (.and (fwhIsDel .v1) (.not (mSafeInjE (ssMir (scBase (fwhSC .v1))))))).eval ρ1 =
        (!(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3))) := by
      change (!(eqFig8CAtomicE _ _).eval ρ1 && (isDel && !(mSafeInjE _).eval ρ1)) = _
      rw [eqFig8CAtomicE_eval .v0 (fwhC' .v1) ρ1 c c' rfl rfl,
        mSafeInjE_eval (ssMir (scBase (fwhSC .v1))) ρ1 sC.base.mir rfl]
    change (Prod.map (Option.map recvResultDec) simFullDec <$>
      ((Comp.ite (O := AOps) (I := fig8SmIface ℓ Pt) (t := recvOutT ℓ Pt) _ _ _).eval ρ1)) = _
    rw [Comp.eval, hcond_eq]
    by_cases hcond : (!(decide (c = c')) && (isDel && !(sC.base.mir.safeInj 3))) = true
    · simp only [hcond, ↓reduceIte]
      have hevCK := evalCKSAtomicC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L B_cap T Kc
        (.pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1)))))
        ρ1 sC Q w c c' rfl hbnd.sent_le hbnd.snaps_le hextra.2.2.1
      change (Prod.map (Option.map recvResultDec) simFullDec <$>
        ((SimFig8StepRecvSameCost.evalCKSAtomicC _ _ _ _ _ _ _).eval ρ1 >>= _)) = _
      rw [hevCK]
      rcases evalCKS (paramsV1 C K idA idB) Dh encPt encT lam T Kc B_cap sC Q w c c' with _ | r
      · dsimp only [Option.map, fig8IdSemHook]; rw [pure_bind, pure_bind]
        exact eval_ret_rejected (fwhSC .v2) _ sC rfl
      · dsimp only [Option.map]; rw [pure_bind]
        exact semResyncAtomicC_eval idA idB L qep T _
          (Env.cons (t := .opt (kDecOutT ℓ Pt)) (r.map kDecOutV)
            (Env.cons (t := .opt (.opt (kDecOutT ℓ Pt))) (some (r.map kDecOutV)) ρ1))
          sC Q w ci? Tpk pq' c r rfl hbnd hextra
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact semFwdAnswerAtomicC_eval idA idB L qep T (fwhToAnsInp .v1) ρ1 sC Q w isDel ci? Tpk pq' c' rfl hbnd hextra

theorem recvSameBranchAtomicC_eval (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (recvSameInpT ℓ Pt)) (ρ : Env Γ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (pq' : Bytes) (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32) (honestC : Option (SimFig8C Pt)) (ci : ℕ)
    (hinp : inpE.eval ρ =
      (simFullEnc sC, (partyToBool Q, (w, (isDel,
        (parseOutV (pq', (i, (pk, (T?, lct)))), (honestC.map fig8CtV, ci)))))))
    (hbnd : SimCStateBounded L sC) (hextra : SanSnapExtra C K sC) :
    (Prod.map (Option.map recvResultDec) simFullDec <$>
      (recvSameBranchAtomicC idA idB L qep B_cap T Kc inpE).eval ρ) =
    semRecvSameBranch C K idA idB Dh encPt encT lam qep B_cap T Kc
      sC Q w isDel pq' i pk T? lct honestC ci := by
  unfold recvSameBranchAtomicC semRecvSameBranch
  dsimp only [Comp.eval]; rw [hinp, pure_bind]
  set ρ0 := Env.cons (t := recvSameInpT ℓ Pt)
    (simFullEnc sC, (partyToBool Q, (w, (isDel,
      (parseOutV (pq', (i, (pk, (T?, lct)))), (honestC.map fig8CtV, ci)))))) ρ
  set g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
  have hpGet : (pGet (ssChains (scBase (rsmSC (O' := AOps) .v0))) (rsmQ .v0)).eval ρ0 =
      (sC.base.chains Q).map ghostChainEnc :=
    pGet_eval (ssChains (scBase (rsmSC .v0))) (rsmQ .v0) ρ0
      (fun R => (sC.base.chains R).map ghostChainEnc) Q rfl (partyToBool_eq_partyEnc Q)
  have hg := eval_getChainDE (O' := AOps) (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0))
    (rsmCi .v0) ρ0 (sC.base.chains Q) hpGet (hextra.2.1 Q).1
  have hrejE := eval_ghostRejectsE (O' := AOps) _ (poI (rsmParsed .v0)) ρ0 g hg
    (getD_skipped_le (sC.base.chains Q) ci (hextra.2.1 Q).2)
  change (Prod.map (Option.map recvResultDec) simFullDec <$>
    (if (SimFig8State.ghostRejectsE (O' := AOps) _ _).eval ρ0 = true then _ else _)) = _
  have hi : (poI (rsmParsed (O' := AOps) .v0)).eval ρ0 = i := rfl
  rw [hrejE, hi]
  by_cases hrej : g.rejects i = true
  · simp only [hrej, ↓reduceIte]; exact eval_ret_rejected (rsmSC (O' := AOps) .v0) ρ0 sC rfl
  · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
    have hgep : (Expr.fst (.snd (getChainDE (O' := AOps)
        (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0)))).eval ρ0 = g.epoch := by
      change ((getChainDE _ _).eval ρ0).2.1 = g.epoch; rw [hg]; rfl
    have hmkC := mkCE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (rsmHonest .v0)
      (.fst (.snd (getChainDE (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0))))
      (poT? (rsmParsed .v0)) (poLct (rsmParsed .v0)) ρ0 honestC g.epoch T? lct rfl hgep rfl rfl
    refine semFwdHookAtomicC_eval idA idB L qep B_cap T Kc _ ρ0
      sC Q w isDel (some ci) pk pq' honestC _ ?_ hbnd hextra
    change (simFullEnc sC, (partyToBool Q, (w, (isDel, (some ci, (pk, (pq',
      (honestC.map fig8CtV, (mkCE _ _ _ _).eval ρ0)))))))) = _
    rw [hmkC]; rcases honestC with _ | c
    · rfl
    · by_cases hs : c.2.2.2 = lct.2.2 <;> simp only [hs, ↓reduceIte]

end EvalTheorems

/-- Specification for the concrete atomic `Comp` implementing `semFwdHookS` at
`(L, B, T, Kc) = (q, 2 ^ 32 + q + 2, 50000 * q, 25001 * q + 25000)`. -/
structure SimFig8FwdHookSpec (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) where
  comp : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
    [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)
  hq : comp.queries (fun _ => 1) (fun _ => 0) ≤ 1
  hcost : ℓ < 10 ^ 6 → comp.cost ≤ 24000005 + 20000000 * q + 128 * bits (qep + 1)
  hdesc : ℓ < 10 ^ 6 →
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) comp ≤
      250010 + 256 * bits (ratchetCostBudget q (qep + 1) + (qep + 1))
  heval : ℓ < 10 ^ 6 →
    ∀ sC Q w isDel ci? pk pq' honestC c', SimCStateBounded q sC → SanSnapExtra C K sC →
      (Prod.map (Option.map recvResultDec) simFullDec <$>
        comp.eval (.cons (simFullEnc sC, (partyToBool Q, (w, (isDel,
          (ci?, (pk, (pq', (honestC.map fig8CtV, fig8CtV c')))))))) .nil)) =
      (Prod.map id Prod.fst <$>
        semFwdHookS (paramsV1 C K idA idB) Dh encPt encT lam
          (50000 * q) (25001 * q + 25000) (fig8IdSemHook (PQC := BitVec 512) none)
          qep (2 ^ 32 + q + 2) sC () Q w isDel ci? pk pq' honestC c')

@[expose] def simFig8FwdHookSpec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    SimFig8FwdHookSpec Pt ℓ C K idA idB Dh encPt encT decT lam qep q where
  comp := semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
  hq := semFwdHookAtomicC_queries idA idB q qep .v0
  hcost hℓ := by
    have h := semFwdHookAtomicC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q qep (Γ := [fwdHookInpT ℓ Pt]) .v0 hℓ
    simp only [Expr.cost, Expr.v0] at h; dsimp only [Expr.v0]; omega
  hdesc hℓ := by
    have h := semFwdHookAtomicC_descBits_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q qep (Γ := [fwdHookInpT ℓ Pt]) .v0 hℓ
    simp only [atomicExprDescBits, Expr.v0,
      Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost.varIdx,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.bits_zero] at h
    dsimp only [Expr.v0]; omega
  heval _ sC Q w isDel ci? pk pq' honestC c' hbnd hextra :=
    semFwdHookAtomicC_eval idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0 _
      sC Q w isDel ci? pk pq' honestC c' rfl hbnd hextra

/-- Specification for the concrete atomic `Comp` implementing the existing/same-epoch
(`findIdx? = some ci`) receive sub-branch `semRecvSameBranch` at
`(L, B, T, Kc) = (q, 2 ^ 32 + q + 2, 50000 * q, 25001 * q + 25000)`. -/
structure SimFig8RecvSameSpec (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) where
  comp : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
    [recvSameInpT ℓ Pt] (recvOutT ℓ Pt)
  hq : comp.queries (fun _ => 1) (fun _ => 0) ≤ 1
  hcost : ℓ < 10 ^ 6 → comp.cost ≤ 25000005 + 20000000 * q + 128 * bits (qep + 1)
  hdesc : ℓ < 10 ^ 6 →
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) comp ≤
      260010 + 256 * bits (ratchetCostBudget q (qep + 1) + (qep + 1))
  heval : ℓ < 10 ^ 6 →
    ∀ sC Q w isDel pq' i pk T? lct honestC ci, SimCStateBounded q sC → SanSnapExtra C K sC →
      (Prod.map (Option.map recvResultDec) simFullDec <$>
        comp.eval (.cons (simFullEnc sC, (partyToBool Q, (w, (isDel,
          (parseOutV (pq', (i, (pk, (T?, lct)))), (honestC.map fig8CtV, ci)))))) .nil)) =
      semRecvSameBranch C K idA idB Dh encPt encT lam qep
        (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000)
        sC Q w isDel pq' i pk T? lct honestC ci

@[expose] def simFig8RecvSameSpec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    SimFig8RecvSameSpec Pt ℓ C K idA idB Dh encPt encT decT lam qep q where
  comp := recvSameBranchAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
  hq := recvSameBranchAtomicC_queries idA idB q qep .v0
  hcost hℓ := by
    have h := recvSameBranchAtomicC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q qep (Γ := [recvSameInpT ℓ Pt]) .v0 hℓ
    simp only [Expr.cost, Expr.v0] at h; dsimp only [Expr.v0]; omega
  hdesc hℓ := by
    have h := recvSameBranchAtomicC_descBits_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q qep (Γ := [recvSameInpT ℓ Pt]) .v0 hℓ
    simp only [atomicExprDescBits, Expr.v0,
      Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost.varIdx,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.bits_zero] at h
    dsimp only [Expr.v0]; omega
  heval _ sC Q w isDel pq' i pk T? lct honestC ci hbnd hextra :=
    recvSameBranchAtomicC_eval idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0 _
      sC Q w isDel pq' i pk T? lct honestC ci rfl hbnd hextra

end Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
