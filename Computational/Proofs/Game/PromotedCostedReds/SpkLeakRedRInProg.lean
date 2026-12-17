/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.E2E.Dsl.DrSessionSim
public import Computational.Proofs.E2E.SpkLeakRedModel -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.E2E.ComposedPrefixHelpers
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SpqrSimChain
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SM.GameCosted
import ProofLib.Solvers

/-!
# Promoted `CostedReduction` Evaluation Proofs for `spkLeakRed`

Proves exact `.eval` agreement and reachability-invariant preservation for `receiveSpkAtomicC`,
`spkDlArmC`, `spkIjArmC`, `spkStepC`, `spkInitC`, and `spkLeakRed` against
`CryptoVerification.E2E.spkLeakRed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInProg

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp UniformSamplerTag bind_congr_of_mem_support'
  atomicSig atomicSessionOps atomicSamplers atomicPrfIface extractPtPrfIface e2eSessionCodec
  BV256 BV512 PtT PK GhostStT PlainT B smQT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (expandPRG padOrTruncatePlain)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.SM (Pos RecvResult GameState transmitR challR corrR
  MakesAtMostQueries partyEnc posTy posEnc orE_eval boolEq_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey KeyPair SessionState GhostState
  maxReceiverChains maxMessageKeys rootCreateChain)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.SendTotal (topStateTight_init)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr sessionSchemeFixedSpk
  configRefuseEarlyBobCorr liftSpkGameM initAOracle receiveB0 receiveSpk
  deliverSpk injectSpk spkOracleImpl)
open CryptoVerification.E2E.Costed (e2eSig e2eOps recvResultEnc)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_fixedSpk_initB
  partyReachInv_fixedSpk_receive)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmReachBounded smReachBounded_transmitR
  smReachBounded_challR smReachBounded_corrR)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (smRenc e2eGsTy e2eGsEnc)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drTrArmC drChArmC drCrArmC
  drTrArmC_eval drChArmC_eval drCrArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  atomicDraw256_eval liftTy liftVal liftEnv liftExpr liftExpr_eval
  wk1Expr wk1Expr_eval wk1Comp_eval coinE2EIface coinE2ESamplers liftCompCoins
  liftCompCoins_eval drReceiveAtomicC drReceiveAtomicC_eval_params)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (letE_eval comp_eval_ret
  comp_eval_bind comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum
  eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries
  e2eSessionCodec_rdec_liftVal_smRenc)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
  (atomicPrfIface_liftP liftM_sample_prod_bind_bv256 spkInitArgT spkInitGsE2EE eval_spkInitGsE2EE
   dlPreE2EE dlPostE2EE ijPreE2EE ijPostE2EE
   eval_dlPreE2EE eval_dlPostE2EE eval_ijPreE2EE eval_ijPostE2EE
   sPureOp sGroupOp eval_sPureOp eval_sGroupOp
   eval_senderKeyPtAtomicE eval_prepRecvB0StateAtomicE
   receiveSpkAtomicC r_partyToBool_eq_partyEnc spkInitC smReachBounded_accept
   spkDlArmC spkIjArmC spkStepC spkInitImpl spkLeakRedReal spkLeakRed)

attribute [local supp_simp]
  mem_support_bind_iff support_pure Set.mem_singleton_iff
  StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set StateT.run_lift

private abbrev recvTuple {ℓ : ℕ} (x : GhostState Bytes × ℕ × ℕ × Plain ℓ) :=
  (x.1, (x.2.1, (x.2.2.1, x.2.2.2)))

section ReceiveSpkAtomic

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt

theorem receiveSpkAtomicC_eval_and_inv {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) (ρ : Env Γ)
    (idA idB : IdentityKey)
    (hg : PartyReachInv C K (gE.eval ρ)) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE gE cE rcE).eval ρ =
      (Option.map (fun x : GhostState Bytes × ℕ × ℕ × Plain ℓ =>
          (x.1, (x.2.1, (x.2.2.1, x.2.2.2)))) <$>
        (receiveSpk P ℓ Dh encT decT (sE.eval ρ) (gE.eval ρ) (cE.eval ρ) (rcE.eval ρ))) ∧
    (∀ r ∈ support (receiveSpk P ℓ Dh encT decT (sE.eval ρ) (gE.eval ρ) (cE.eval ρ) (rcE.eval ρ)),
      ∀ st' t' i' m', r = some (st', t', i', m') → PartyReachInv C K st') := by
  dsimp only
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set s := sE.eval ρ; set g := gE.eval ρ; set c := cE.eval ρ; set rc := rcE.eval ρ
  let t0 : Ty ASig := .prod BV256 (.prod GhostStT (.prod (B 32) BV256))
  let ρ₁ : Env (t0 :: Γ) := .cons (s, (g, (c, rc))) ρ
  have hisBob :
      (Expr.and (.fst (sPureOp .ghostStateSplit (.fst (.snd (Expr.v0 (O := AOps))))))
        (.eqN (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd
          (sPureOp .ghostStateSplit (.fst (.snd .v0))))))))))) (.nat 0))).eval ρ₁ =
      (g.party == .B && g.epoch == 0) := by
    simp only [ρ₁, Expr.eval, Expr.v0, Env.get, eval_sPureOp]
    dsimp only [ReductionDsl.AtomicPureOp.eval, ReductionDsl.ghostSplitEval]
    cases g.party <;> rfl
  unfold receiveSpkAtomicC receiveSpk
  rw [comp_eval_bind_ret]
  change (Comp.ite _ _ _).eval ρ₁ = _ ∧ _
  rw [comp_eval_ite, hisBob]
  by_cases hb0 : g.party == .B && g.epoch == 0
  · obtain ⟨hpB_beq, _⟩ := Bool.and_eq_true_iff.mp hb0
    have hpB : g.party = .B := by cases hp : g.party <;> simp_all
    simp only [hb0, ↓reduceIte, receiveB0]
    rw [comp_eval_caseOpt]
    have hsk := eval_senderKeyPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (.fst (.snd (.snd .v0))) ρ₁
    rw [show (Expr.fst (.snd (.snd (Expr.v0 (O := AOps))))).eval ρ₁ = c from rfl] at hsk
    rw [hsk, show P.codec = protoSignalCodec from rfl]
    cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec c with
    | error _ => simp [comp_eval_ret, Expr.eval]
    | ok msg =>
      dsimp only
      cases hdec : decT msg.senderRatchetKey with
      | none => simp [comp_eval_ret, Expr.eval]
      | some T =>
        dsimp only
        by_cases hbad : T = 0 ∨ encT T ≠ msg.senderRatchetKey
        · simp [hbad, comp_eval_ret, Expr.eval]
        · simp only [hbad, ↓reduceIte, map_bind]
          let ρ1T := Env.cons (t := .prod PK PtT) (msg.senderRatchetKey, T) ρ₁
          rw [comp_eval_bind]
          have hqlhs : (Comp.query (O := AOps) (I := PrfI) ()
              (sGroupOp .ptDh (.pair (.fst .v1) (.snd .v0)))).eval ρ1T =
              (CryptoGames.MACScheme.evalQuery (Input := Pt) (Tag := BitVec 256) (Dh.dh s T) :
                OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256)) := by
            dsimp only [Comp.eval, extractPtPrfIface, atomicPrfIface]
            rw [show (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) .ptDh (.pair (.fst .v1) (.snd .v0))).eval ρ1T =
                Dh.dh s T from rfl]
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_pure]; rfl
          rw [hqlhs]
          have hstep : ∀ prk : BitVec 256,
              let ρ₂ := Env.cons (t := BV256) prk ρ1T
              let rhsComp : OracleComp (unifSpec + prfSpec Pt (BitVec 256))
                  (Option (GhostState Bytes × ℕ × ℕ × Plain ℓ)) :=
                let (rk1, ck1) := (expandPRG P.C.F).gen prk
                match rootCreateChain P.C rk1 msg.senderRatchetKey
                    (KeyPair.generate P.C rc).privateKey with
                | .error _ => pure none
                | .ok (rk2, ck2) =>
                  let sess' : SessionState Bytes :=
                    { g.session with
                      previousCounter := 0, rootKey := rk2,
                      receiverChains := [⟨msg.senderRatchetKey, some ⟨ck1, 0⟩, []⟩],
                      senderChain := some ⟨KeyPair.generate P.C rc, ck2⟩ }
                  match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B)
                      msg .whisper rc sess' with
                  | (.error _, _) => pure none
                  | (.ok m, s_out) =>
                    let epochs := ([1] : List ℕ).drop (1 - s_out.receiverChains.length)
                    pure (some ({ g with session := s_out, epoch := 1, chainEpochs := epochs },
                      1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m))
              (Comp.caseOpt (O := AOps) (I := PrfI)
                (SpkLeakRedRInDefs.prepRecvB0StateAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam)
                  (.pair (.fst (.snd .v2))
                    (.pair (.fst .v1) (.pair (.snd (.snd (.snd .v2))) .v0))))
                (.ret .none)
                (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam) PrfI
                  (.pair .v0 (.pair (.fst (.snd (.snd .v3))) (.snd (.snd (.snd .v3))))))).eval ρ₂ =
                Option.map recvTuple <$> rhsComp ∧
              ∀ r ∈ support rhsComp,
                ∀ st' t' i' m', r = some (st', t', i', m') → PartyReachInv C K st' := by
            intro prk
            dsimp only
            let ρ₂ := Env.cons (t := BV256) prk ρ1T
            rw [comp_eval_caseOpt, eval_prepRecvB0StateAtomicE]
            simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, ρ1T, ρ₁]
            have hPC : P.C = C := rfl
            rcases hprg : (expandPRG C.F).gen prk with ⟨rk1, ck1⟩
            rcases hrc : rootCreateChain C rk1 msg.senderRatchetKey
                (KeyPair.generate C rc).privateKey with _ | ⟨rk2, ck2⟩
            · simp only [hPC, hprg, hrc]
              refine ⟨by rw [comp_eval_ret]; rfl, fun _ _ _ _ _ _ _ => by supp_solve⟩
            · set sess' : SessionState Bytes :=
                { g.session with
                  previousCounter := 0, rootKey := rk2,
                  receiverChains := [⟨msg.senderRatchetKey, some ⟨ck1, 0⟩, []⟩],
                  senderChain := some ⟨KeyPair.generate C rc, ck2⟩ }
              set g' : GhostState Bytes := { g with session := sess', epoch := 1, chainEpochs := [1] }
              have hg' : PartyReachInv C K g' :=
                ⟨hg.topTight, by simp [g', sess', maxReceiverChains],
                 fun rch hrch => by
                   simp only [g', sess', List.mem_singleton] at hrch; subst hrch
                   simp [maxMessageKeys],
                 fun rch hrch mk hmk => by
                   simp only [g', sess', List.mem_singleton] at hrch; subst hrch; simp at hmk,
                 rfl⟩
              let ρ₃ := Env.cons (t := GhostStT) g' ρ₂
              have hdr := drReceiveAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) PrfI
                (.pair .v0 (.pair (.fst (.snd (.snd .v3))) (.snd (.snd (.snd .v3))))) ρ₃ idA idB hg'
              rw [show (Expr.pair (Expr.v0 (O := AOps))
                  (.pair (.fst (.snd (.snd .v3))) (.snd (.snd (.snd .v3))))).eval ρ₃ =
                  (g', (c, rc)) from rfl] at hdr
              have hrecv_eq :
                  ((P.receive g' c rc).map fun (g_out, t, idx, ptBytes) =>
                    (g_out, t, idx, padOrTruncatePlain ℓ ptBytes)) =
                  match SessionState.tryDecryptFromRecord C P.spqr (P.expectedAddrs .B)
                      msg .whisper rc sess' with
                  | (.error _, _) => none
                  | (.ok m, s_out) =>
                    let epochs := ([1] : List ℕ).drop (1 - s_out.receiverChains.length)
                    some ({ g with session := s_out, epoch := 1, chainEpochs := epochs },
                      1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m) := by
                dsimp only [CryptoGames.LibsignalSession.Params.receive]
                rw [show P.codec = protoSignalCodec from rfl, htry, hpB, hPC]
                dsimp only [g']
                cases SessionState.tryDecryptFromRecord C P.spqr (P.expectedAddrs .B)
                    msg .whisper rc sess' with
                | mk res s_out =>
                  cases res with
                  | error _ => rfl
                  | ok m =>
                    have hfind : sess'.receiverChains.findIdx?
                        (·.senderRatchetKey == msg.senderRatchetKey) = some 0 := by
                      simp [sess', List.findIdx?, List.findIdx?.go]
                    simp only [hfind, List.length_singleton, Option.map]; rfl
              simp only [hPC, hprg, hrc]
              refine ⟨?_, ?_⟩
              · change (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                    (encT := encT) (decT := decT) (lam := lam) PrfI
                    (.pair (.var .zero) (.pair (.fst (.snd (.snd .v3))) (.snd (.snd (.snd .v3)))))).eval ρ₃ = _
                rw [show (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                    (encT := encT) (decT := decT) (lam := lam) PrfI
                    (.pair (.var .zero) (.pair (.fst (.snd (.snd .v3))) (.snd (.snd (.snd .v3)))))).eval ρ₃ = _
                    from hdr]
                change pure (Option.map _ (P.receive g' c rc)) = _
                rw [hrecv_eq]
                cases SessionState.tryDecryptFromRecord C P.spqr (P.expectedAddrs .B)
                    msg .whisper rc sess' with
                | mk res _ => cases res <;> rfl
              · intro r hr st' t' i' m' hrEq; subst hrEq
                refine partyReachInv_fixedSpk_receive C K idA idB ℓ s hg'
                  (c := c) (rc := rc) (t := t') (idx := i') (m := m') ?_
                dsimp only [sessionSchemeFixedSpk]; rw [hrecv_eq]
                cases hdecRec : SessionState.tryDecryptFromRecord C P.spqr (P.expectedAddrs .B)
                    msg .whisper rc sess' with
                | mk res s_out =>
                  rw [hdecRec] at hr; cases res <;> supp_solve
          refine ⟨bind_congr fun prk => (hstep prk).1, fun r hr st' t' i' m' hrEq => ?_⟩
          rcases (mem_support_bind_iff _ _ _).mp hr with ⟨prk, _, hprk⟩
          exact (hstep prk).2 r hprk st' t' i' m' hrEq
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    have hdr := drReceiveAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) PrfI
      (.pair (.fst (.snd .v0)) (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
      ρ₁ idA idB hg
    rw [show (Expr.pair (.fst (.snd (Expr.v0 (O := AOps))))
        (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))).eval ρ₁ = (g, (c, rc)) from rfl] at hdr
    rw [hdr]
    refine ⟨by
        simp only [map_pure, P, CryptoVerification.E2E.sessionSchemeU]
        cases (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).receive g c rc <;> rfl,
      fun r hr st' t' i' m' hrEq => by
        subst hrEq; supp_norm
        exact partyReachInv_fixedSpk_receive C K idA idB ℓ s hg hr.symm⟩

end ReceiveSpkAtomic

section SpkLeakRed

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt := 0)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "PrfI" => extractPtPrfIface ℓ Pt

private theorem liftSpkGameM_eq {α : Type} (m : StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp α)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) :
    (coinE2EIface (ℓ := ℓ) PrfI).liftP (m.run st) = (liftSpkGameM (Pt := Pt) m).run st := by
  change (PrfI).liftP (m.run st) = _; rw [atomicPrfIface_liftP]; rfl

private theorem support_liftSpkGameM {α : Type}
    (m : StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp α)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    {r : α × GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hr : r ∈ support ((liftSpkGameM (Pt := Pt) m).run st)) :
    r ∈ support (m.run st) := by
  change r ∈ support (liftM (m.run st) : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) _) at hr
  rwa [← liftComp_eq_liftM, support_liftComp] at hr

theorem spkDlArmC_eval_and_inv (q qRem : ℕ) (s : BitVec 256)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party) (c : Bytes)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).eval
      (.cons (s, (liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, c))) .nil) =
      (fun out : Option (RecvResult (Plain ℓ)) × GameState (GhostState Bytes) (Plain ℓ) Bytes =>
        (liftVal (Pt := Pt)
          (t := CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
          (none, (out.1.map recvResultEnc, none)),
          (s, liftVal (Pt := Pt) (e2eGsEnc out.2)))) <$>
        (deliverSpk P ℓ Dh encT decT s (party, c)).run st ∧
    (∀ r ∈ support ((deliverSpk P ℓ Dh encT decT s (party, c)).run st),
      SmReachBounded C K (qRem + 1) r.2) := by
  dsimp only
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let t0 : Ty ASig := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))
  let ρ₀ : Env [t0] := .cons (s, (liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, c))) .nil
  unfold spkDlArmC deliverSpk
  rw [comp_eval_caseSum, letE_eval, wk1Expr_eval]
  let tE2E : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  have hpreL := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
    (.cons (t := tE2E) (e2eGsEnc st, (partyEnc party, c)) .nil)
  rw [show Env.cons ((Expr.snd (Expr.v0 (O := AOps))).eval ρ₀) .nil =
      liftEnv (Pt := Pt) (.cons (t := tE2E) (e2eGsEnc st, (partyEnc party, c)) .nil) from rfl,
    hpreL, eval_dlPreE2EE q st party c hQ.lists.trans_le]
  by_cases hwin : st.win
  · simp only [hwin, ↓reduceIte, liftVal, comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Env.get,
      StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
    exact ⟨rfl, fun _ _ => by have := hRem.mono (Nat.le_succ qRem); supp_solve⟩
  · simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases htr : st.inTransit party.other c with
    | none =>
      simp only [liftVal, comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Env.get, StateT.run_pure, map_pure]
      exact ⟨rfl, fun _ _ => by have := hRem.mono (Nat.le_succ qRem); supp_solve⟩
    | some rec_ =>
      have hl : liftVal (Pt := Pt) (t := .sum (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ))
            (.prod CryptoVerification.E2E.Costed.GhostStT posTy))
          (.inr (st.st party, posEnc rec_.pos)) = .inr (st.st party, posEnc rec_.pos) := rfl
      rw [hl]; dsimp only
      rw [comp_eval_bind, atomicDraw256_eval, atomicPrfIface_liftP]
      simp only [comp_eval_bind, comp_eval_ret, StateT.run_bind, StateT.run_lift, bind_assoc,
        map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      refine ⟨bind_congr fun rc => ?_, fun r hr => ?_⟩
      · let ρ₂ : Env [BV256, .prod GhostStT posTy, t0] :=
          .cons rc (.cons (st.st party, posEnc rec_.pos) ρ₀)
        have hrecv := (receiveSpkAtomicC_eval_and_inv (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0 ρ₂ idA idB
          (show PartyReachInv C K ((Expr.fst (Expr.v1 (O := AOps))).eval ρ₂) from hQ.reach.party party)).1
        change ((receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0).eval ρ₂ >>= _) = _
        rw [hrecv, bind_map_left]
        refine bind_congr fun res => ?_
        let outE2E : (drRecvOutT ℓ).denote := res.map recvTuple
        have hpostL := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
          (.cons ((e2eGsEnc st, (partyEnc party, c)), (posEnc rec_.pos, outE2E)) .nil)
        have hpostE := eval_dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
          q st party c rec_.pos outE2E hQ.lists
        dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Expr.v5, Env.get, ρ₂, ρ₀]
        rw [wk1Expr_eval]
        have houtLift : res.map recvTuple = liftVal (Pt := Pt) (t := drRecvOutT ℓ) outE2E := by
          rcases res with _ | ⟨_, _, _, _⟩ <;> rfl
        have hargPost :
            Env.cons (t := .prod (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))
                (.prod (liftTy (Pt := Pt) posTy) (liftTy (Pt := Pt) (drRecvOutT ℓ))))
              ((liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, c)),
                (posEnc rec_.pos, liftVal (Pt := Pt) (t := drRecvOutT ℓ) outE2E)) .nil =
            liftEnv (Pt := Pt) (.cons (t := .prod tE2E (.prod posTy (drRecvOutT ℓ)))
              ((e2eGsEnc st, (partyEnc party, c)), (posEnc rec_.pos, outE2E)) .nil) := by
          rcases res with _ | ⟨_, _, _, _⟩ <;> rfl
        simp only [houtLift, Env.get]; rw [hargPost, hpostL, hpostE]
        rcases res with _ | ⟨st', t', i', m'⟩ <;>
          simp [outE2E, StateT.run_pure, StateT.run_set, liftVal]
      · supp_norm; rename_i rc _ res hres _
        let ρ₂ : Env [BV256, .prod GhostStT posTy, t0] :=
          .cons rc (.cons (st.st party, posEnc rec_.pos) ρ₀)
        have hrecv2 := (receiveSpkAtomicC_eval_and_inv (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0 ρ₂ idA idB
          (show PartyReachInv C K ((Expr.fst (Expr.v1 (O := AOps))).eval ρ₂) from hQ.reach.party party)).2
        rcases res with _ | ⟨st', t', i', m'⟩
        · have := hRem.mono (Nat.le_succ qRem); supp_solve
        · have := smReachBounded_accept C K hRem party (hrecv2 _ hres st' t' i' m' rfl) rec_.pos
          supp_solve

theorem spkIjArmC_eval_and_inv (q qRem qep : ℕ) (s : BitVec 256)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party) (c : Bytes)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).eval
      (.cons (s, (liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, c))) .nil) =
      (fun out : Option (RecvResult (Plain ℓ)) × GameState (GhostState Bytes) (Plain ℓ) Bytes =>
        (liftVal (Pt := Pt)
          (t := CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
          (none, (out.1.map recvResultEnc, none)),
          (s, liftVal (Pt := Pt) (e2eGsEnc out.2)))) <$>
        (injectSpk P ℓ Dh encT decT qep s (party, c)).run st ∧
    (∀ r ∈ support ((injectSpk P ℓ Dh encT decT qep s (party, c)).run st),
      SmReachBounded C K (qRem + 1) r.2) := by
  dsimp only
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let t0 : Ty ASig := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))
  let ρ₀ : Env [t0] := .cons (s, (liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, c))) .nil
  unfold spkIjArmC injectSpk
  rw [comp_eval_caseSum, letE_eval, wk1Expr_eval]
  let tE2E : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  have hpreL := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))
    (.cons (t := tE2E) (e2eGsEnc st, (partyEnc party, c)) .nil)
  rw [show Env.cons ((Expr.snd (Expr.v0 (O := AOps))).eval ρ₀) .nil =
      liftEnv (Pt := Pt) (.cons (t := tE2E) (e2eGsEnc st, (partyEnc party, c)) .nil) from rfl,
    hpreL, eval_ijPreE2EE q 3 st party c hQ.lists.trans_le]
  by_cases href :
      st.win || (st.inTransit party.other c).isSome || !(st.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)
  · simp only [href, ↓reduceIte, liftVal, comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Env.get,
      StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
    exact ⟨rfl, fun _ _ => by have := hRem.mono (Nat.le_succ qRem); supp_solve⟩
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_lift, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
    have hl : liftVal (Pt := Pt) (t := .sum (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ))
          CryptoVerification.E2E.Costed.GhostStT)
        (.inr (st.st party)) = .inr (st.st party) := rfl
    rw [hl]; dsimp only
    rw [comp_eval_bind, atomicDraw256_eval, atomicPrfIface_liftP]
    simp only [comp_eval_bind, comp_eval_ret]
    refine ⟨bind_congr fun rc => ?_, fun r hr => ?_⟩
    · let ρ₂ : Env [BV256, GhostStT, t0] := .cons rc (.cons (st.st party) ρ₀)
      have hrecv := (receiveSpkAtomicC_eval_and_inv (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0 ρ₂ idA idB
        (show PartyReachInv C K ((Expr.v1 (O := AOps)).eval ρ₂) from hQ.reach.party party)).1
      change ((receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0).eval ρ₂ >>= _) = _
      rw [hrecv, bind_map_left]
      refine bind_congr fun res => ?_
      let outE2E : (drRecvOutT ℓ).denote := res.map recvTuple
      have hpostL := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)
        (.cons ((e2eGsEnc st, (partyEnc party, c)), outE2E) .nil)
      have hpostE := eval_ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        q 3 qep st party c outE2E hQ.lists
      dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v3, Expr.v5, Env.get, ρ₂, ρ₀]
      rw [wk1Expr_eval]
      have houtLift : res.map recvTuple = liftVal (Pt := Pt) (t := drRecvOutT ℓ) outE2E := by
        rcases res with _ | ⟨_, _, _, _⟩ <;> rfl
      have hargPost :
          Env.cons (t := .prod (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))
              (liftTy (Pt := Pt) (drRecvOutT ℓ)))
            ((liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, c)),
              liftVal (Pt := Pt) (t := drRecvOutT ℓ) outE2E) .nil =
          liftEnv (Pt := Pt) (.cons (t := .prod tE2E (drRecvOutT ℓ))
            ((e2eGsEnc st, (partyEnc party, c)), outE2E) .nil) := by
        rcases res with _ | ⟨_, _, _, _⟩ <;> rfl
      simp only [houtLift, Env.get]; rw [hargPost, hpostL, hpostE]
      rcases res with _ | ⟨st', t', i', m'⟩
      · simp only [outE2E, Option.map, StateT.run_pure]; rfl
      · simp only [outE2E, Option.map]
        split_ifs <;> simp only [StateT.run_bind, StateT.run_pure, StateT.run_set, pure_bind] <;> rfl
    · simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨rc, _, res, hres, hr2⟩
      let ρ₂ : Env [BV256, GhostStT, t0] := .cons rc (.cons (st.st party) ρ₀)
      have hrecv2 := (receiveSpkAtomicC_eval_and_inv (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0 ρ₂ idA idB
        (show PartyReachInv C K ((Expr.v1 (O := AOps)).eval ρ₂) from hQ.reach.party party)).2
      rcases res with _ | ⟨st', t', i', m'⟩
      · have := hRem.mono (Nat.le_succ qRem); supp_solve
      · dsimp only at hr2
        split_ifs at hr2
        · have := hRem.mono (Nat.le_succ qRem); supp_solve
        · have := smReachBounded_accept C K hRem party (hrecv2 _ hres st' t' i' m' rfl)
            ⟨party.other, t', i'⟩
          supp_solve
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hr2
          subst hr2
          exact ⟨⟨hRem.reach.alice, hRem.reach.bob⟩, (hRem.lists.setWin true).mono (Nat.le_succ qRem)⟩

theorem spkStepC_eval_and_inv (q qRem qep : ℕ) (s : BitVec 256)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (spkStepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).eval
      (.cons (s, liftVal (Pt := Pt) (e2eGsEnc st))
        (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) =
      (fun out : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
            GameState (GhostState Bytes) (Plain ℓ) Bytes =>
        (liftVal (Pt := Pt)
          (smRenc (ℓ := ℓ) (stT := CryptoVerification.E2E.Costed.GhostStT) id sq out.1),
         (s, liftVal (Pt := Pt) (e2eGsEnc out.2)))) <$>
        (spkOracleImpl P ℓ Dh encT decT qep s (.inr sq)).run st ∧
    (∀ r ∈ support ((spkOracleImpl P ℓ Dh encT decT qep s (.inr sq)).run st),
      SmReachBounded C K (qRem + 1) r.2) := by
  intro P
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI
  change (spkStepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).eval
      (.cons (s, liftVal (Pt := Pt) (e2eGsEnc st))
        (.cons (t := smQT) (ReductionDsl.smQenc sq) .nil)) = _ ∧ _
  rcases sq with (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) | ⟨party, c⟩) | ⟨party, c⟩) | party
  · dsimp only [spkStepC, spkOracleImpl, ReductionDsl.smQenc]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
    rw [comp_eval_bind_ret, comp_eval_bind, wk1Comp_eval]
    simp only [comp_eval_ret, Expr.eval, Expr.v0, Expr.v3, Env.get, r_partyToBool_eq_partyEnc]
    let tTr : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
      (.opt CryptoVerification.E2E.Costed.BV512)))
    let argE2E : tTr.denote := (e2eGsEnc st, (partyEnc party, (m, optR)))
    have htrStep := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
      (drTrArmC hooks coins q (2 + 1) qep (.fst .v0 : Expr EOps [tTr] (e2eGsTy ℓ)) (.snd .v0))
      (.cons argE2E .nil)
    have harg : Env.cons (t := liftTy (Pt := Pt) tTr)
        (liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, (m, optR))) .nil =
        liftEnv (Pt := Pt) (.cons argE2E .nil) := by cases optR <;> rfl
    dsimp only [Expr.v0] at htrStep; rw [harg, htrStep]
    rw [drTrArmC_eval hooks coins q (2 + 1) qep
      (.fst (.var .zero) : Expr EOps [tTr] (e2eGsTy ℓ)) (.snd (.var .zero))
      (.cons argE2E .nil) idA idB s st party m optR hQ rfl rfl]
    change _ = _ ∧ _; rw [liftSpkGameM_eq]
    refine ⟨?_, fun r hr => smReachBounded_transmitR C K idA idB ℓ 3 qep qRem s
      (configRefuseEarlyBobCorr decT encT) (party, m, optR) hRem (support_liftSpkGameM _ st hr)⟩
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map,
      Option.map, smRenc, liftVal]
    exact bind_congr fun ⟨w, _⟩ => by cases w <;> rfl
  · dsimp only [spkStepC, spkOracleImpl, ReductionDsl.smQenc]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Env.get]
    rw [comp_eval_bind_ret, comp_eval_bind, wk1Comp_eval]
    simp only [comp_eval_ret, Expr.eval, Expr.v2, Expr.v4, Env.get, r_partyToBool_eq_partyEnc]
    let tCh : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
      (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))
    let argE2E : tCh.denote := (e2eGsEnc st, (partyEnc party, (m0, (m1, optR))))
    have hchStep := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
      (drChArmC hooks coins q (2 + 1) qep (.fst .v0 : Expr EOps [tCh] (e2eGsTy ℓ)) (.snd .v0))
      (.cons argE2E .nil)
    have harg : Env.cons (t := liftTy (Pt := Pt) tCh)
        (liftVal (Pt := Pt) (e2eGsEnc st), (partyEnc party, (m0, (m1, optR)))) .nil =
        liftEnv (Pt := Pt) (.cons argE2E .nil) := by cases optR <;> rfl
    dsimp only [Expr.v0] at hchStep; rw [harg, hchStep]
    rw [drChArmC_eval hooks coins q (2 + 1) qep
      (.fst (.var .zero) : Expr EOps [tCh] (e2eGsTy ℓ)) (.snd (.var .zero))
      (.cons argE2E .nil) idA idB s st party m0 m1 optR hQ rfl rfl]
    change _ = _ ∧ _; rw [liftSpkGameM_eq]
    refine ⟨?_, fun r hr => smReachBounded_challR C K idA idB ℓ 3 qep qRem s
      (configRefuseEarlyBobCorr decT encT) (party, m0, m1, optR) hRem (support_liftSpkGameM _ st hr)⟩
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map,
      Option.map, smRenc, liftVal]
    exact bind_congr fun ⟨w, _⟩ => by cases w <;> rfl
  · dsimp only [spkStepC, spkOracleImpl, ReductionDsl.smQenc, smRenc]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get]
    rw [comp_eval_bind_ret, wk1Comp_eval]
    simp only [Expr.eval, Expr.v3, Env.get, r_partyToBool_eq_partyEnc]
    exact spkDlArmC_eval_and_inv C K Dh encPt encT decT idA idB lam q qRem s st party c hQ hRem
  · dsimp only [spkStepC, spkOracleImpl, ReductionDsl.smQenc, smRenc]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get]
    rw [comp_eval_bind_ret, wk1Comp_eval]
    simp only [Expr.eval, Expr.v4, Env.get, r_partyToBool_eq_partyEnc]
    exact spkIjArmC_eval_and_inv C K Dh encPt encT decT idA idB lam q qRem qep s st party c hQ hRem
  · dsimp only [spkStepC, spkOracleImpl, ReductionDsl.smQenc]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get]
    rw [comp_eval_bind_ret, comp_eval_bind, wk1Comp_eval]
    simp only [comp_eval_ret, Expr.eval, Expr.v4, Expr.v6, Env.get, r_partyToBool_eq_partyEnc]
    let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool
    let argE2E : tCr.denote := (e2eGsEnc st, partyEnc party)
    have hcrStep := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
      (drCrArmC (I := coinE2EIface PrfI) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0))
      (.cons argE2E .nil)
    dsimp only [Expr.v0] at hcrStep
    rw [show Env.cons (t := liftTy (Pt := Pt) tCr) (liftVal (Pt := Pt) (e2eGsEnc st), partyEnc party) .nil =
        liftEnv (Pt := Pt) (.cons argE2E .nil) from rfl, hcrStep]
    rw [drCrArmC_eval (I := coinE2EIface PrfI) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q (.fst (.var .zero) : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd (.var .zero))
      (.cons argE2E .nil) st party hQ.lists rfl rfl, liftSpkGameM_eq]
    refine ⟨?_, fun r hr => smReachBounded_corrR C K ℓ qRem (configRefuseEarlyBobCorr decT encT)
      party hRem (support_liftSpkGameM _ st hr)⟩
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map, smRenc]
    exact bind_congr fun ⟨st?, _⟩ => congrArg pure (by cases st? <;> rfl)

theorem spkInitC_eval_and_inv (s : BitVec 256) :
    (spkInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).eval (.cons s .nil) =
      Prod.map id (fun gs => (s, liftVal (Pt := Pt) (e2eGsEnc gs))) <$>
        spkInitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB s ∧
    (∀ r ∈ support (spkInitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB s),
      SmReachBounded C K 0 r.2) := by
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  refine ⟨?_, ?_⟩
  · dsimp only [spkInitC, spkInitImpl, initAOracle, Comp.eval, extractPtPrfIface]
    rw [atomicPrfIface_liftP PtT BV256 3 (atomicSamplers ℓ Pt) ($ᵗ Bool : ProbComp Bool)]
    simp only [atomicDraw256_eval, bind_assoc, map_bind]
    refine bind_congr fun b => bind_congr fun ck0 => ?_
    rw [liftM_sample_prod_bind_bv256]
    refine bind_congr fun alice => bind_congr fun pqr => ?_
    simp only [eval_sGroupOp, Expr.eval, Expr.v1, Expr.v4, Env.get,
      ReductionDsl.AtomicGroupOp.eval, pure_bind, map_pure]
    refine bind_congr fun prk => ?_
    have hl := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
      (.cons (t := spkInitArgT ℓ) (b, (s, ((expandPRG C.F).gen prk, (ck0, (alice, pqr))))) .nil)
    have hgs := eval_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
      idA idB b s ((expandPRG C.F).gen prk).1 ((expandPRG C.F).gen prk).2 ck0 alice pqr
    simp only [Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get, wk1Expr_eval, Prod.map, id_eq]
    rw [show Env.cons (t := liftTy (Pt := Pt) (spkInitArgT ℓ))
        (b, (s, ((expandPRG C.F).gen prk, (ck0, (alice, pqr))))) .nil =
        liftEnv (Pt := Pt) (.cons (t := spkInitArgT ℓ)
          (b, (s, ((expandPRG C.F).gen prk, (ck0, (alice, pqr))))) .nil) from rfl, hl, hgs]
    rfl
  · intro r hr
    dsimp only [spkInitImpl, initAOracle] at hr
    simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨b, _, ck0, _, ⟨alice, pqr⟩, _, prk, _, rfl⟩
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, partyReachInv_fixedSpk_initB C K idA idB ℓ s ((0, ck0), (alice, pqr))⟩,
      ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩⟩
    · simpa [P, paramsIdsWithSpqr, spqrV1SessionUniformCoins, SessionState.new,
        SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage] using topStateTight_init C.F K .a2b pqr
    · simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains]
    · intro rch hrch
      simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains] at hrch
      subst hrch; simp [maxMessageKeys]
    · intro rch hrch mk hmk
      simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains] at hrch
      subst hrch; simp at hmk
    · simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains]

private theorem spkOracleImpl_preserves_b {PQC : Type} [SampleableType PQC]
    (P : CryptoGames.LibsignalSession.Params Bytes PQC) (ℓ qep : ℕ) (s : BitVec 256)
    (qy : (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    {out : (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) PQC Bytes).Range qy ×
      GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hout : out ∈ support ((spkOracleImpl P ℓ Dh encT decT qep s qy).run st)) :
    out.2.b = st.b := by
  rcases qy with n | (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) | ⟨party, c⟩) | ⟨party, c⟩) | party
  · supp_solve [spkOracleImpl]
  · exact CryptoVerification.E2E.oracleImplR_preserves_b (CryptoVerification.E2E.sessionSchemeU P ℓ)
      3 qep (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inl (.inl (party, m, optR))))) st
      (support_liftSpkGameM _ st hout)
  · exact CryptoVerification.E2E.oracleImplR_preserves_b (CryptoVerification.E2E.sessionSchemeU P ℓ)
      3 qep (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inl (.inr (party, m0, m1, optR))))) st
      (support_liftSpkGameM _ st hout)
  · simp only [spkOracleImpl, deliverSpk, StateT.run_bind, StateT.run_get, pure_bind] at hout
    by_cases hwin : st.win
    · supp_solve [hwin]
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hout
      cases htr : st.inTransit party.other c with
      | none => supp_solve [htr]
      | some rec_ =>
        simp only [htr] at hout
        supp_norm; rename_i _ _ res _ _
        rcases res with _ | ⟨_, _, _, _⟩ <;> supp_solve
  · simp only [spkOracleImpl, injectSpk, StateT.run_bind, StateT.run_get, pure_bind] at hout
    by_cases href :
        st.win || (st.inTransit party.other c).isSome || !(st.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)
    · supp_solve [href]
    · simp only [href, Bool.false_eq_true, ↓reduceIte] at hout
      supp_norm; rename_i _ _ res _ _
      rcases res with _ | ⟨_, _, _, _⟩
      · supp_solve
      · dsimp only at *; split_ifs at * <;> supp_solve
  · exact CryptoVerification.E2E.oracleImplR_preserves_b (CryptoVerification.E2E.sessionSchemeU P ℓ)
      3 qep (configRefuseEarlyBobCorr decT encT) (.inr party) st (support_liftSpkGameM _ st hout)

/-- Exact `.eval` agreement of `spkLeakRed` with `CryptoVerification.E2E.spkLeakRed`. -/
theorem spkLeakRed_eval (ℓ q qep : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (spkLeakRed (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).eval (fun _ => A) s =
      CryptoVerification.E2E.spkLeakRed
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        Dh encPt encT decT qep s A := by
  unfold spkLeakRed; simp only [hℓ, ↓reduceIte]
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let so := spkOracleImpl P ℓ Dh encT decT qep s
  let enc : GameState (GhostState Bytes) (Plain ℓ) Bytes →
      (Ty.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote :=
    fun gs => (s, liftVal (Pt := Pt) (e2eGsEnc gs))
  let Inv : ℕ → GameState (GhostState Bytes) (Plain ℓ) Bytes → Prop :=
    fun m gs => m ≤ q ∧ SmReachBounded C K (q - m) gs
  have hinitBoth := spkInitC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam s
  have hsim := eval_eq_simulateQ_of_enc
    (spkLeakRedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep)
    enc Inv (spkInitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB) so
    (fun s₁ b' => pure (s₁.b == b' || s₁.win)) q s hinitBoth.1
    (fun r hr => ⟨Nat.le_refl q, by rw [Nat.sub_self]; exact hinitBoth.2 r hr⟩)
    (fun _ _ => rfl)
    (fun m sq gs hs => by
      have hstep := spkStepC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
        q (q - (m + 1)) qep s gs sq (hs.2.mono (by omega)) hs.2
      refine ⟨?_, fun r hr => ⟨by omega, (show q - (m + 1) + 1 = q - m by omega) ▸ hstep.2 r hr⟩⟩
      change ((spkStepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).eval
            (.cons (enc gs) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) >>=
          fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) = Prod.map id enc <$> (so (.inr sq)).run gs
      rw [hstep.1]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      exact bind_congr fun ⟨ans, _⟩ => congrArg pure (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc Pt sq ans) rfl))
    (fun _ _ _ => by
      dsimp only [spkLeakRedReal, Comp.eval]
      simp [orE_eval, boolEq_eval, e2eGsEnc, liftVal, Expr.eval, Expr.v0, Expr.v1, enc])
    (fun {m n} _ hmn hn => ⟨by omega, hn.2.mono (by omega)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]; unfold CryptoVerification.E2E.spkLeakRed spkInitImpl
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest => bind_congr fun stA => ?_
  set initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with | .A => stA | .B => P.initB ⟨0, ck0, s, rest.1, rest.2⟩, b := b }
  refine bind_congr_of_mem_support' ((simulateQ so A).run initSt) fun ⟨b', finalSt⟩ hr => ?_
  have hb_pres : ∀ {α : Type}
      {oa : OracleComp (unifSpec +
        CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α}
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (r : α × GameState (GhostState Bytes) (Plain ℓ) Bytes),
      r ∈ support ((simulateQ so oa).run gs) → r.2.b = gs.b := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro gs r hr0; supp_solve [simulateQ_pure]
    | query_bind qy mx ih =>
      intro gs r hr0
      rw [run_simulateQ_query_bind] at hr0; supp_norm; rename_i u gs' hu _ hinv
      exact hinv.trans (spkOracleImpl_preserves_b Dh encT decT P ℓ qep s qy gs hu)
  rw [hb_pres initSt (b', finalSt) hr]

end SpkLeakRed

end Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInProg
