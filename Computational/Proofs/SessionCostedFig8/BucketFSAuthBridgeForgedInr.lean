/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShort -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# Atomic-to-`lFS` Equivalence & Phase-1 `inr` Step Lemmas

1. `redFSAuthMultiBucket_atomic_eq_lFS`: replaces `(dhSchemeFb, fsClamp B0 fsAtomicB)` by
   `(dhScheme, lFS)` inside `redFSAuthMultiBucket` for short-message `q`-query adversaries.
2. `fsRecv_inr_slot` & `eager_pubFsMultiImpl_le_multiSessRealWinProb`: active-session (`.inr sIdx`)
   `fsRecv` coupling step and eager-to-real multi-session reduction bound.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD (MakesAtMostQueries RatchetSenderState RatchetReceiverState
  ReceiveResult withPub transmitQuery deliverQuery injectQuery fromAEADPRG)
open _root_.CryptoGames.FSAEAD.Thm5 (hp hInit DG SpecialOps transmitHWith deliverH injectH)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult healedBy lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Engine (Ctx Hooks HM EState VP vSend vSendStep1 vSend_eq_bind vRecv
  vRecvStep1 vRecv_eq_bind deliverE injectE commitE abortE liftH run_liftH_bind HooksVRInv
  SMEngineInv SMVRInv Policy transmitE challE corrE coinsE implE implE_inv implE_vrInv)
open _root_.CryptoGames.SM.Construction.AuthL11 (eraseSt)
open _root_.CryptoGames.SM.Construction (Header PartyState SchemeAdversary fsClamp FSMultiSpec
  FSMultiBook)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  LibsignalCiphertextWithSalt32 lChainPRG lAeadR lIdeal lFS lPubOf lAead)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps
  rustLenBound)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.ReductionDsl (isGameQuery)
open Computational.Proofs.E2E.SessionAuthBridge (MultiSessPubFsAdv multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_isQueryBoundP_sessQueryAt)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase (redFSAuthMultiBucketShallow
  redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow (
  redFSAuthMultiBucketShallow_eval_eq)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb atomicShortPubB fsAtomicB
  fsAtomicB_send_eq fsAtomicB_receive_eq RSReachB)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak bucketAuthCfg)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (redFSAuthMultiBucketProg)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  liftFSMultiBucket regSessOptMultiBucket rootFSMultiBucketAuth isHonestHdrMultiBucket
  hooksFSMultiBucketAuth initFSMultiBucketAuth implFSMultiBucketAuth redFSAuthMultiBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (mSessMain sampleVec
  multiFsEager_le_real isQueryBoundP_sessOffRange_of_ge_zero pubFsMultiImpl lFS_receive_eq
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl pubFsMultiImpl_transmit_run
  pubFsMultiImpl_deliver_some_run pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (SessHSt ActiveSessInv
  activeSessInv_transmit activeSessInv_deliver activeSessInv_inject_phase1)
open _root_.CryptoVerification.LibsignalSession.Fig8SchemeBridge (HooksLocalCKAAgree DdhRoleOk
  AllPartiesInv dhSchemeFb_send_of_roleOk dhSchemeFb_receive_of_roleOk ddhRoleOk_initA
  ddhRoleOk_initB implE_localCKA_eq badSendMsg_chall_false badSendMsg_query_bind_step
  badSendMsg_transmit_false)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (query_eq_liftM)

local notation "Fig8Γ" => fun Pt => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "Fig8Sig" => CryptoGames.Ratchet.RootKey
local notation "Fig8K" => BitVec 256
local notation "Fig8SS" => RatchetSenderState (BitVec 256)
local notation "Fig8RS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "Fig8E" => ℕ × LibsignalCiphertextWithSalt32
local notation "Pl" => fun ℓ => LibsignalMsgPublicPart × Plain ℓ
local notation "noSpec" => (none : Option (SpecialOps _ _ _ ProbComp))
local notation "aeH" => fun C ℓ encT idOf => lAeadR C protoSignalCodec ℓ encT idOf
local notation "idH" => fun C ℓ encT => lIdeal C protoSignalCodec ℓ encT
local notation "fsH" => fun C ℓ encT idOf => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pubImplOf" => fun C encT idOf la =>
  pubFsMultiImpl (fsImpl (idH C _ encT) (aeH C _ encT idOf) (lChainPRG (Crypto.F C)) maxForwardJumps (hp 0 0 la))

/-! ### 1. Atomic-to-`lFS` Reduction Equivalence -/

private def noDoomPolicy : Policy := ⟨false, none, 0⟩

@[local simp] private theorem noDoomPolicy_leakDoom {St Msg C : Type} (g g' : GameState St Msg C) :
    noDoomPolicy.leakDoom g g' = false := by simp [noDoomPolicy, Policy.leakDoom]

@[local simp] private theorem noDoomPolicy_corrDoom {St Msg C : Type} (g : GameState St Msg C)
    (P : Party) : noDoomPolicy.corrDoom g P = false := by simp [noDoomPolicy, Policy.corrDoom]

private def fsMultiUpdateWinEp {Γ T RSt SS RS M E K I CCoins : Type} [DecidableEq T]
    (gMain : Bool)
    (es0 es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiBucketAuthState T RSt K I E))
    (qy : (unifSpec + CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (winEp0 : Option ℕ) : Option ℕ :=
  match qy with
  | .inr (.inl (.inr x)) =>
    let isNewForged :=
      decide (x.2.1.1 = (es0.g.st x.1).tcur + 1) && !isHonestHdrMultiBucket es0.h x.2.1
    if !es0.g.win && es'.g.win && (gMain || isNewForged) then some x.2.1.1 else winEp0
  | _ => winEp0

private theorem implFSMultiBucketAuth_run_eq_implE
    {Γ T RSt SS RS M E K I CCoins : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E]
    (hk : Hooks (FSMultiSpec SS RS T M E) (FSMultiBucketAuthState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δcka qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ)
    (qy : (unifSpec + CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es0 : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiBucketAuthState T RSt K I E)) (winEp0 : Option ℕ) :
    (implFSMultiBucketAuth hk Δcka qep maxSkip gMain tL qy).run (es0, winEp0) =
      ((implE hk (2 + Δcka) qep maxSkip (bucketAuthCfg Δcka tL) noDoomPolicy qy).run es0 >>=
        fun res => pure (res.1, (res.2, fsMultiUpdateWinEp gMain es0 res.2 qy winEp0))) := by
  rcases qy with n | ((((⟨P, m, r⟩ | ⟨_, _, _, r⟩) | _) | _) | P)
  · dsimp only [implFSMultiBucketAuth, implE, QueryImpl.add_apply, coinsE, fsMultiUpdateWinEp]
    simp [StateT.run_lift]
  · dsimp only [implFSMultiBucketAuth, implE, QueryImpl.add_apply, transmitE, fsMultiUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : (es0.abort || es0.g.win) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      cases es0.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp
      | some _ =>
        simp only [noDoomPolicy_leakDoom, Bool.false_eq_true, ↓reduceIte]
        rw [StateT.run_bind, StateT.run_lift, run_liftH_bind]; simp only [bind_assoc, pure_bind]
        exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | ⟨_, _⟩ <;> simp [abortE]
  · dsimp only [implFSMultiBucketAuth, implE, QueryImpl.add_apply, challE,
      bucketAuthCfg, fsMultiUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : (es0.abort || es0.g.win) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      cases es0.g.epMgmt (2 + Δcka) qep _ r.isSome <;> simp
  · dsimp only [implFSMultiBucketAuth, implE, QueryImpl.add_apply, fsMultiUpdateWinEp]
    simp [StateT.run_lift]
  · dsimp only [implFSMultiBucketAuth, implE, QueryImpl.add_apply, fsMultiUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]
    exact bind_congr fun _ => rfl
  · dsimp only [implFSMultiBucketAuth, implE, QueryImpl.add_apply, corrE, fsMultiUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : (es0.abort || es0.g.win || !es0.g.corrAllowed P) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte,
        noDoomPolicy_leakDoom, noDoomPolicy_corrDoom, Bool.or_self]
      rw [StateT.run_bind, StateT.run_lift, run_liftH_bind]; simp only [bind_assoc, pure_bind]
      exact bind_congr fun ⟨res, _⟩ => by cases res <;> simp [abortE]

private theorem sim_multiBucket_eq_of_implE
    {Γ T RSt SS RS M E K I CCoins : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E]
    (hk₁ hk₂ : Hooks (FSMultiSpec SS RS T M E) (FSMultiBucketAuthState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δcka qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ)
    (Inv : SchemeAdversary Γ T RSt SS RS M CCoins E →
      EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
        (FSMultiBucketAuthState T RSt K I E) → Prop)
    (hCoins : ∀ n mx es,
      Inv (Bind.bind (m := OracleComp (unifSpec + _root_.CryptoGames.SM.spec
        (PartyState Γ T RSt SS RS) M CCoins (Header T × E)))
        (liftM (OracleSpec.query (spec := unifSpec + _root_.CryptoGames.SM.spec
          (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) (.inl n))) mx) es →
      ∀ u, Inv (mx u) es)
    (hGame : ∀ t_sm mx es,
      Inv (Bind.bind (m := OracleComp (unifSpec + _root_.CryptoGames.SM.spec
        (PartyState Γ T RSt SS RS) M CCoins (Header T × E)))
        (liftM (OracleSpec.query (spec := unifSpec + _root_.CryptoGames.SM.spec
          (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) (.inr t_sm))) mx) es →
      (implE hk₁ (2 + Δcka) qep maxSkip (bucketAuthCfg Δcka tL) noDoomPolicy (.inr t_sm)).run es =
        (implE hk₂ (2 + Δcka) qep maxSkip (bucketAuthCfg Δcka tL) noDoomPolicy (.inr t_sm)).run es ∧
      ∀ p ∈ support ((implE hk₂ (2 + Δcka) qep maxSkip (bucketAuthCfg Δcka tL)
          noDoomPolicy (.inr t_sm)).run es), Inv (mx p.1) p.2)
    (oa : SchemeAdversary Γ T RSt SS RS M CCoins E) (es : _) (we : Option ℕ) (hInv : Inv oa es) :
    (simulateQ (implFSMultiBucketAuth hk₁ Δcka qep maxSkip gMain tL) oa).run (es, we) =
      (simulateQ (implFSMultiBucketAuth hk₂ Δcka qep maxSkip gMain tL) oa).run (es, we) := by
  induction oa using OracleComp.inductionOn generalizing es we with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind qy mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
        (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    rw [hLift, hLift]; simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rw [implFSMultiBucketAuth_run_eq_implE, implFSMultiBucketAuth_run_eq_implE]
    simp only [bind_assoc, pure_bind]
    rcases qy with n | t_sm
    · change (coinsE n).run es >>= _ = (coinsE n).run es >>= _
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem' => ?_
      simp only [coinsE, StateT.run_lift, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
      obtain ⟨_, _, _, rfl⟩ := hmem'; exact ih u _ _ (hCoins n mx es' hInv u)
    · rcases hGame t_sm mx es hInv with ⟨heq, hpres⟩
      rw [heq]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem' =>
        ih u es' _ (hpres (u, es') hmem')

private theorem hooksFSMultiBucketAuth_localCKAAgree
    {Pt KR RSt K SS RS M E : Type} [DecidableEq Pt] [Zero Pt] [DecidableEq E]
    [SampleableType Pt] [SampleableType K]
    (L : ℕ) (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka qep : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    HooksLocalCKAAgree (fun P γ t => DdhRoleOk P t γ)
      (hooksFSMultiBucketAuth L (dhSchemeFb Dh) prng fs Δcka qep gMain tL par la)
      (hooksFSMultiBucketAuth L (dhScheme Dh) prng fs Δcka qep gMain tL par la) where
  startSend_eq ctx P t γ σv r h ht hSend hRole := by
    have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
    have hSend' : P.sendsIn ((t - 1) + 1) = true := ht1.symm ▸ hSend
    dsimp only [hooksFSMultiBucketAuth]
    let sendBody (c : Fig8Γ Pt × Pt × Pt) :
        _root_.CryptoGames.SM.Engine.HM
          (FSMultiSpec SS RS Pt M E) (FSMultiBucketAuthState Pt RSt K Pt E)
          (Option (Fig8Γ Pt × Pt × RSt × (SS ⊕ ℕ))) := do
      let (σ', kVal, sid) ← rootFSMultiBucketAuth (SS := SS) (RS := RS) (M := M)
        prng Δcka qep tL par t (postLeak tL ctx) c.2.2 σv
      let s1 ← get
      let (optIdx, s2) := regSessOptMultiBucket L gMain tL t sid s1
      set { s2 with cache := Function.update s2.cache t (some (c.2.1, σ', kVal, optIdx)) }
      let ssv : SS ⊕ ℕ := match optIdx with | none => .inl (fs.initSender kVal) | some sIdx => .inr sIdx
      return some (c.1, c.2.1, σ', ssv)
    have hCoins : ∀ coins : BitVec 256,
        (sendBody ((dhSchemeFb Dh).send γ coins)).run h =
          (sendBody ((dhScheme Dh).send γ coins)).run h ∧
        ∀ q ∈ support ((sendBody ((dhScheme Dh).send γ coins)).run h),
          ∀ γ' T' σ' ssv, q.1 = some (γ', T', σ', ssv) → DdhRoleOk P t γ' := fun coins => by
      have hsnd := dhSchemeFb_send_of_roleOk Dh hRole hSend' coins
      have hRole' : DdhRoleOk P t ((dhScheme Dh).send γ coins).1 := ht1 ▸ hsnd.2
      simp only [hsnd.1]; refine ⟨trivial, fun q hq γ' T' σ' ssv hEq => ?_⟩
      dsimp only [sendBody] at hq; rw [StateT.run_bind, mem_support_bind_iff] at hq
      obtain ⟨⟨⟨_, _, _⟩, _⟩, _, hq⟩ := hq
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        pure_bind, support_pure, Set.mem_singleton_iff] at hq
      subst hq; cases hEq; exact hRole'
    rcases r with _ | c
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine ⟨bind_congr fun coins => (hCoins coins).1, fun q hq γ' T' σ' ssv hEq => ?_⟩
      rw [mem_support_bind_iff] at hq; obtain ⟨coins, _, hq⟩ := hq
      exact (hCoins coins).2 q hq γ' T' σ' ssv hEq
    · simp only [pure_bind]; exact hCoins c
  startRecv_eq ctx P t γ σv Tn h ht hRecv hRole := by
    have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
    have hrcv := dhSchemeFb_receive_of_roleOk Dh hRole (ht1.symm ▸ hRecv) Tn
    have hRole' : DdhRoleOk P t ((dhScheme Dh).receive γ Tn).1 := ht1 ▸ hrcv.2
    dsimp only [hooksFSMultiBucketAuth]; simp only [hrcv.1]
    refine ⟨trivial, fun q hq γ' σ' rsv hEq => ?_⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq
    split at hq
    · simp at hq; subst hq; cases hEq; exact hRole'
    · cases gMain
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq; split_ifs at hq
        · simp at hq; subst hq; cases hEq
        · simp at hq; subst hq; cases hEq; exact hRole'
        · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
          rcases hq with ⟨_, _, hq⟩; subst hq; cases hEq; exact hRole'
        · simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hq
          rcases hq with ⟨_, _, hq⟩; subst hq; cases hEq; exact hRole'
        · simp at hq; subst hq; cases hEq
        · simp at hq; subst hq; cases hEq
      · simp only [↓reduceIte] at hq; split_ifs at hq <;> (simp at hq; subst hq; cases hEq)
  fsSend_eq := rfl
  fsRecv_eq := rfl
  commit_eq _ _ _ _ := ⟨rfl, rfl⟩
  reveal_eq := rfl

private theorem redFSAuthMultiBucket_dhSchemeFb_eq
    {Pt KR RSt K SS RS M E : Type} [DecidableEq Pt] [Zero Pt] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType Pt] [SampleableType K]
    (L : ℕ) (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (Δcka qep : ℕ)
    (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversary (Fig8Γ Pt) Pt RSt SS RS M (BitVec 256) E) :
    redFSAuthMultiBucket L (dhSchemeFb Dh) prng fs lam Δcka qep gMain la tL par A =
      redFSAuthMultiBucket L (dhScheme Dh) prng fs lam Δcka qep gMain la tL par A := by
  unfold redFSAuthMultiBucket
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vA, vB⟩, h0⟩ hmem => ?_
  have hAll : AllPartiesInv (M := M) (E := E) (HS := FSMultiBucketAuthState Pt RSt K Pt E)
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h0 } := by
    unfold initFSMultiBucketAuth at hmem
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, kc, _, ⟨⟨_, _, _⟩, _⟩, _, hmem⟩ := hmem
    rcases Prod.mk.inj hmem.symm with ⟨hvp, rfl⟩; rcases Prod.mk.inj hvp with ⟨rfl, rfl⟩
    intro P; cases P <;> exact ⟨rfl, by first | exact ddhRoleOk_initA Dh kc | exact ddhRoleOk_initB Dh kc⟩
  have hAg := hooksFSMultiBucketAuth_localCKAAgree L Dh prng fs Δcka qep gMain tL par la
  exact congrArg (· >>= _) (sim_multiBucket_eq_of_implE _ _ Δcka qep fs.maxSkip gMain tL
    (fun _ es => AllPartiesInv es) (fun _ _ _ h _ => h)
    (fun t_sm _ es hEs => implE_localCKA_eq hAg (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL)
      noDoomPolicy es t_sm hEs) A _ none hAll)

private def MultiBucketVROk (k : ℕ) : (Fig8RS ⊕ ℕ) → Prop
  | .inl rs => RSReachB maxForwardJumps k rs
  | .inr _ => True

private theorem fsClamp_fsAtomicB_receive_eq_lFS {Pt : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 k : ℕ) (hB0 : (k + 1) * (maxForwardJumps + 1) ≤ B0)
    {rs : Fig8RS} (hrs : RSReachB maxForwardJumps k rs) (hdr : Header Pt) (e : Fig8E) :
    (fsClamp B0 (fsAtomicB C ℓ encT idOf B0)).receive rs hdr e =
      (fsH C ℓ encT idOf).receive rs hdr e := by
  have hlen : rs.skippedKeys.length ≤ B0 := by
    have h1 := hrs.1.1; have h2 := hrs.2
    have h3 : k * (maxForwardJumps + 1) ≤ (k + 1) * (maxForwardJumps + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ k)
    omega
  change ((fsAtomicB C ℓ encT idOf B0).receive rs hdr e).map
      (fun (rs', i, m) => (rs', min i B0, m)) = _
  rw [fsAtomicB_receive_eq C ℓ encT idOf B0 rs hdr e hlen]
  exact _root_.CryptoGames.SM.Construction.fsClamp_receive_fromAEADPRG
    ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps B0 k hB0 hrs.1 hdr e

section AtomicToLFS

variable {KC Γ CCoins Pt I KR RSt : Type} [DecidableEq Pt] [DecidableEq I]
  [SampleableType CCoins] [SampleableType I]
  (L : ℕ) (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I Fig8K)
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
  (Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)

local notation "fsAt" B0 => fsClamp B0 (fsAtomicB C ℓ encT idOf B0)
local notation "fsReal" => fsH C ℓ encT idOf

private theorem hooksFSMultiBucketAuth_vrInv_lFS :
    HooksVRInv MultiBucketVROk
      (hooksFSMultiBucketAuth L cka prng fsReal Δcka qep gMain tL par la) where
  mono {_ _ v} hle hv := by cases v with | inl _ => exact hv.mono hle | inr _ => trivial
  startRecv_step ctx P t γ σ Tn h res hmem γ' σ' rsv hEq := by
    have hinit : ∀ k, RSReachB maxForwardJumps 0 ((fsReal).initReceiver k) := fun k =>
      RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k
    dsimp only [hooksFSMultiBucketAuth] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp at hmem; subst hmem; cases hEq; split <;> [exact hinit _; trivial]
    · cases gMain
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmem; split_ifs at hmem
        · simp at hmem; subst hmem; cases hEq
        · simp at hmem; subst hmem; cases hEq; exact hinit _
        · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
          rcases hmem with ⟨_, _, hmem⟩; subst hmem; cases hEq; trivial
        · simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hmem
          rcases hmem with ⟨_, _, hmem⟩; subst hmem; cases hEq; exact hinit _
        · simp at hmem; subst hmem; cases hEq
        · simp at hmem; subst hmem; cases hEq
      · simp only [↓reduceIte] at hmem; split_ifs at hmem <;> (simp at hmem; subst hmem; cases hEq)
  fsRecv_step {k} _ _ _ rsv hdr e rec h res hVR hmem v' i' m' hEq := by
    cases rsv with
    | inl rs =>
      dsimp only [hooksFSMultiBucketAuth] at hmem; simp at hmem; subst hmem
      cases hrec : (fsReal).receive rs hdr e with
      | none => rw [hrec] at hEq; cases hEq
      | some o =>
        rcases o with ⟨rs', i0, m0⟩
        rw [hrec] at hEq; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        exact (RSReachB.receive_fromAEADPRG
          ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
          (lChainPRG C.F) maxForwardJumps k hVR hrec).2
    | inr _ =>
      dsimp only [hooksFSMultiBucketAuth] at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨ok, _⟩, _, hmem⟩
      by_cases hok : (!ok) = true
      · simp [hok] at hmem; subst hmem; cases hEq
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
        rcases hmem with ⟨⟨rOut, _⟩, _, hmem⟩
        rcases rOut with _ | (_ | ⟨_, mo'⟩)
        · simp at hmem; subst hmem; cases hEq
        · simp at hmem; subst hmem; cases hEq
        · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem; split_ifs at hmem
          · simp [StateT.run_modify] at hmem; subst hmem; cases hEq
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
            rcases mo' with _ | _
            · rcases rec with _ | _ <;> (simp at hmem; subst hmem; cases hEq; try trivial)
            · simp at hmem; subst hmem; cases hEq; trivial
  commit_vR _ _ _ _ _ _ hmem _ hEq := by
    dsimp only [hooksFSMultiBucketAuth] at hmem; simp at hmem; subst hmem; cases hEq; rfl

private theorem vSend_multiBucket_fs_eq (B0 : ℕ)
    (ctx : Ctx Γ Pt RSt (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (Pl ℓ) Fig8E)
    (P : Party) (s : VP Γ Pt RSt (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ))
    (m : Pl ℓ) (pair : Option (Pl ℓ × Pl ℓ)) (r : Option CCoins)
    (hm : atomicShortPubB m.1 = true) (h : FSMultiBucketAuthState Pt RSt Fig8K I Fig8E) :
    (vSend (hooksFSMultiBucketAuth L cka prng (fsAt B0) Δcka qep gMain tL par la) ctx P s m pair r).run h =
      (vSend (hooksFSMultiBucketAuth L cka prng fsReal Δcka qep gMain tL par la) ctx P s m pair r).run h := by
  rw [vSend_eq_bind, vSend_eq_bind, StateT.run_bind, StateT.run_bind]
  have hStep1 : vSendStep1 (hooksFSMultiBucketAuth L cka prng (fsAt B0) Δcka qep gMain tL par la) ctx P s r =
      vSendStep1 (hooksFSMultiBucketAuth L cka prng fsReal Δcka qep gMain tL par la) ctx P s r := by
    unfold vSendStep1 hooksFSMultiBucketAuth fsClamp fsAtomicB lFS fromAEADPRG; rfl
  rw [hStep1]; refine bind_congr fun ⟨s₁?, _⟩ => ?_
  rcases s₁? with _ | s₁
  · rfl
  · rcases hvS : s₁.vS with _ | (ss | _)
    · simp only [hvS]
    · simp only [hvS, StateT.run_bind]; dsimp only [hooksFSMultiBucketAuth, fsClamp]
      rw [fsAtomicB_send_eq C ℓ encT idOf B0 ss (s₁.tcur, s₁.curCkaMsg) m hm]
    · simp only [hvS, StateT.run_bind]; rfl

private theorem vRecv_multiBucket_fs_eq (B0 k : ℕ) (hB0 : (k + 1) * (maxForwardJumps + 1) ≤ B0)
    (ctx : Ctx Γ Pt RSt (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (Pl ℓ) Fig8E)
    (P : Party) (s : VP Γ Pt RSt (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ))
    (c : Header Pt × Fig8E) (rec_ : Option (Record (Pl ℓ) (Header Pt × Fig8E)))
    (h : FSMultiBucketAuthState Pt RSt Fig8K I Fig8E)
    (hVR : ∀ t v, s.vR t = some v → MultiBucketVROk k v) :
    (vRecv (hooksFSMultiBucketAuth L cka prng (fsAt B0) Δcka qep gMain tL par la) ctx P s c rec_).run h =
      (vRecv (hooksFSMultiBucketAuth L cka prng fsReal Δcka qep gMain tL par la) ctx P s c rec_).run h := by
  have hVRHk := hooksFSMultiBucketAuth_vrInv_lFS L cka prng C ℓ encT idOf Δcka qep gMain tL par la
  rw [vRecv_eq_bind, vRecv_eq_bind]
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · simp [href]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    have hStep1 : vRecvStep1 (hooksFSMultiBucketAuth L cka prng (fsAt B0) Δcka qep gMain tL par la) ctx P s c =
        vRecvStep1 (hooksFSMultiBucketAuth L cka prng fsReal Δcka qep gMain tL par la) ctx P s c := by
      unfold vRecvStep1 hooksFSMultiBucketAuth fsClamp fsAtomicB lFS fromAEADPRG; rfl
    rw [hStep1]; refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨s₁?, _⟩ hmem => ?_
    rcases s₁? with _ | (_ | s₁)
    · rfl
    · rfl
    · have hs₁VR : ∀ t v, s₁.vR t = some v → MultiBucketVROk k v := by
        unfold vRecvStep1 at hmem; by_cases ht : c.1.1 = s.tcur + 1
        · simp only [ht, ↓reduceIte] at hmem; rcases hTn : c.1.2 with _ | Tn
          · simp [hTn] at hmem
          · simp only [hTn, StateT.run_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨srRes, _⟩, hsr, hmem⟩ := hmem
            rcases srRes with _ | _ | ⟨γ', σ', rsv⟩
            · simp at hmem
            · simp at hmem
            · simp at hmem; rcases hmem with ⟨rfl, rfl⟩; intro t₀ v₀ hv₀
              by_cases ht₀ : t₀ = s.tcur + 1
              · subst ht₀; simp at hv₀; subst hv₀
                exact hVRHk.mono (Nat.zero_le k)
                  (hVRHk.startRecv_step ctx P (s.tcur + 1) s.γ s.root Tn h _ hsr γ' σ' rsv rfl)
              · simp [Function.update_of_ne ht₀] at hv₀; exact hVR t₀ v₀ hv₀
        · simp [ht] at hmem; rcases hmem with ⟨rfl, _⟩; exact hVR
      rcases hvRc : s₁.vR c.1.1 with _ | (rs | _)
      · simp [hvRc]
      · simp only [hvRc, StateT.run_bind]; dsimp only [hooksFSMultiBucketAuth]
        rw [fsClamp_fsAtomicB_receive_eq_lFS C ℓ encT idOf B0 k hB0 (hs₁VR c.1.1 (.inl rs) hvRc)]
      · simp only [hvRc, StateT.run_bind]; rfl

private theorem implE_multiBucket_fs_eq (B0 B_q q' : ℕ)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (es : EState (VP Γ Pt RSt (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ)) (Pl ℓ) (Header Pt × Fig8E)
      (FSMultiBucketAuthState Pt RSt Fig8K I Fig8E))
    (t : (CryptoGames.SM.spec (PartyState Γ Pt RSt Fig8SS Fig8RS) (Pl ℓ) CCoins (Header Pt × Fig8E)).Domain)
    (hBad : CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
      (St := PartyState Γ Pt RSt Fig8SS Fig8RS) (Coins := CCoins) (C := Header Pt × Fig8E)
      (fun m => atomicShortPubB m.1) (.inr t) = false)
    (hVR : SMVRInv MultiBucketVROk B_q (q' + 1) es.g) :
    (implE (hooksFSMultiBucketAuth L cka prng (fsAt B0) Δcka qep gMain tL par la)
      (2 + Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL) noDoomPolicy (.inr t)).run es =
    (implE (hooksFSMultiBucketAuth L cka prng fsReal Δcka qep gMain tL par la)
      (2 + Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL) noDoomPolicy (.inr t)).run es := by
  have hkB : (B_q - (q' + 1) + 1) * (maxForwardJumps + 1) ≤ B0 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB0
  rcases t with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change (transmitE _ (2 + Δcka) qep noDoomPolicy (P, m, r)).run es =
      (transmitE _ (2 + Δcka) qep noDoomPolicy (P, m, r)).run es
    unfold transmitE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp [hab]
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      rcases es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
      · rfl
      · have hm : atomicShortPubB m.1 = true :=
          badSendMsg_transmit_false (ok := fun x : Pl ℓ => atomicShortPubB x.1) hBad
        simp only [noDoomPolicy_leakDoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind]
        exact congrArg (· >>= _)
          (vSend_multiBucket_fs_eq L cka prng C ℓ encT idOf Δcka qep gMain tL par la B0
            s₁ P (s₁.st P) m none r hm es.h)
  · change (challE _ (2 + Δcka) qep (bucketAuthCfg Δcka tL) noDoomPolicy (P, m₀, m₁, r)).run es =
      (challE _ (2 + Δcka) qep (bucketAuthCfg Δcka tL) noDoomPolicy (P, m₀, m₁, r)).run es
    unfold challE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp [hab]
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      rcases es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | _ <;> simp [bucketAuthCfg]
  · change (deliverE _ maxForwardJumps (bucketAuthCfg Δcka tL) (P, c)).run es =
      (deliverE _ maxForwardJumps (bucketAuthCfg Δcka tL) (P, c)).run es
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hab : (es.abort || es.g.win) = true
    · simp [hab]
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      rcases es.g.inTransit P.other c with _ | r
      · rfl
      · simp only [run_liftH_bind,
          vRecv_multiBucket_fs_eq L cka prng C ℓ encT idOf Δcka qep gMain tL par la B0
            (B_q - (q' + 1)) hkB es.g P (es.g.st P) c (some r) es.h (hVR P)]
        exact bind_congr fun ⟨rv, _⟩ => by
          rcases rv with _ | (_ | ⟨_, _, _, _⟩) <;>
            dsimp only [commitE, liftH, hooksFSMultiBucketAuth]
  · change (injectE _ (2 + Δcka) qep (bucketAuthCfg Δcka tL) (P, c)).run es =
      (injectE _ (2 + Δcka) qep (bucketAuthCfg Δcka tL) (P, c)).run es
    unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome ||
        !(es.g.safeInj (2 + Δcka))) = true
    · simp [href]
    · simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind,
        vRecv_multiBucket_fs_eq L cka prng C ℓ encT idOf Δcka qep gMain tL par la B0
          (B_q - (q' + 1)) hkB es.g P (es.g.st P) c none es.h (hVR P)]
      exact bind_congr fun ⟨rv, _⟩ => by
        rcases rv with _ | (_ | ⟨_, t', i', _⟩)
        · rfl
        · rfl
        · by_cases hq : qep + 1 < t'
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩
            · simp only [htriv, ↓reduceIte]; dsimp only [commitE, liftH, hooksFSMultiBucketAuth]
            · simp [htriv]
  · change (corrE _ noDoomPolicy P).run es = (corrE _ noDoomPolicy P).run es
    unfold corrE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · rfl
    · simp only [noDoomPolicy_leakDoom, noDoomPolicy_corrDoom, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      dsimp only [liftH, hooksFSMultiBucketAuth]

end AtomicToLFS

private theorem redFSAuthMultiBucket_atomic_eq_lFS
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q B0 qep : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : Pl ℓ => atomicShortPubB m.1) A) :
    redFSAuthMultiBucket (q + 1) (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsClamp B0 (fsAtomicB C ℓ encT idOf B0)) lam 1 qep gMain la tL par A =
    redFSAuthMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
      (fsH C ℓ encT idOf) lam 1 qep gMain la tL par A := by
  let _ : Inhabited Pt := ⟨0⟩
  rw [redFSAuthMultiBucket_dhSchemeFb_eq]
  have hB0Le : (q + 1) * (maxForwardJumps + 1) ≤ B0 := by omega
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt))) q :=
    hq.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hSendOk : A.IsQueryBoundP
      (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
        (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
        (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 :=
    hsh.of_imp fun t ht => by rcases t with _ | ((((_ | _) | _) | _) | _) <;> exact ht
  let cka := dhScheme Dh; let prng := rootPRNG C.F encPt
  let fs₁ := fsClamp B0 (fsAtomicB C ℓ encT idOf B0); let fs₂ := fsH C ℓ encT idOf
  unfold redFSAuthMultiBucket
  have hInitEq : initFSMultiBucketAuth (q + 1) cka prng fs₁ lam 1 qep gMain tL par =
      initFSMultiBucketAuth (q + 1) cka prng fs₂ lam 1 qep gMain tL par := by
    unfold initFSMultiBucketAuth fs₁ fs₂ fsClamp fsAtomicB lFS fromAEADPRG; rfl
  rw [hInitEq]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vA, vB⟩, h0⟩ hmem => ?_
  let es₀ : EState _ (Pl ℓ) (Header Pt × Fig8E) _ :=
    { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h0 }
  have hInv₀ : SMEngineInv (q + 1) q q es₀.g ∧ SMVRInv MultiBucketVROk q q es₀.g := by
    unfold initFSMultiBucketAuth at hmem
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, _, _, ⟨⟨_, kVal, sid⟩, h1⟩, _, hmem⟩ := hmem
    rcases Prod.mk.inj hmem.symm with ⟨hvp, rfl⟩; rcases Prod.mk.inj hvp with ⟨rfl, rfl⟩
    refine ⟨SMEngineInv.init _ false le_rfl
      (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)), fun P t v hv => ?_⟩
    cases P
    · change (if t = 0 then _ else none) = some v at hv
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte, Option.some.injEq] at hv; subst hv; simp only [Nat.sub_self]
        cases (if gMain then regSessOptMultiBucket (q + 1) true tL 0 sid h1 else (none, h1)).1 with
        | none =>
          exact RSReachB.init
            ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
            (lChainPRG C.F) maxForwardJumps kVal
        | some _ => trivial
      · simp [ht0] at hv
    · cases hv
  have hVRHk := hooksFSMultiBucketAuth_vrInv_lFS (q + 1) cka prng C ℓ encT idOf 1 qep gMain tL par la
  change (simulateQ (implFSMultiBucketAuth _ 1 qep maxForwardJumps gMain tL) A).run (es₀, none) >>= _ =
    (simulateQ (implFSMultiBucketAuth _ 1 qep maxForwardJumps gMain tL) A).run (es₀, none) >>= _
  refine congrArg (· >>= _) (sim_multiBucket_eq_of_implE _ _ 1 qep maxForwardJumps gMain tL
    (fun oa es => ∃ rem,
      oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt))) rem ∧
      oa.IsQueryBoundP (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
        (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt) (fun m : Pl ℓ => atomicShortPubB m.1) t = true) 0 ∧
      SMEngineInv (q + 1) q rem es.g ∧ SMVRInv MultiBucketVROk q rem es.g)
    (fun n mx es ⟨rem, hoa, hSend, esInv, esVR⟩ u => by
      rw [isQueryBoundP_query_bind_iff] at hoa
      obtain ⟨_, hSendMx⟩ := badSendMsg_query_bind_step (fun m : Pl ℓ => atomicShortPubB m.1) (.inl n) mx hSend
      exact ⟨rem, by simpa [isGameQuery] using hoa.2 u, hSendMx u, esInv, esVR⟩)
    (fun t_sm mx es ⟨rem, hoa, hSend, esInv, esVR⟩ => by
      rw [isQueryBoundP_query_bind_iff] at hoa; rcases hoa with ⟨hq0, hmx⟩
      obtain ⟨hBad, hSendMx⟩ := badSendMsg_query_bind_step (fun m : Pl ℓ => atomicShortPubB m.1) (.inr t_sm) mx hSend
      simp only [isGameQuery, ↓reduceIte] at hq0 hmx
      have hqp : 0 < rem := hq0.resolve_left (by decide)
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      exact ⟨implE_multiBucket_fs_eq (q + 1) cka prng C ℓ encT idOf 1 qep gMain tL par la B0 q rem'
          hB0Le es t_sm hBad esVR,
        fun p hp => ⟨rem', by simpa using hmx p.1, hSendMx p.1,
          implE_inv _ (bucketAuthCfg 1 tL) noDoomPolicy es t_sm esInv p hp,
          implE_vrInv _ hVRHk (bucketAuthCfg 1 tL) noDoomPolicy es t_sm esInv esVR p hp⟩⟩)
    A es₀ none ⟨q, hA', hSendOk, hInv₀.1, hInv₀.2⟩)

/-! ### 2. Phase-1 Active-Session (`.inr sIdx`) `fsRecv` Step & Eager-to-Real Bound -/

section InrSteps

variable {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

private theorem run_lift_query (la : Bool) (sIdx : ℕ)
    {q : (CryptoGames.FSAEAD.spec Fig8SS Fig8RS (Header Pt) (Pl ℓ) Fig8E).Domain}
    (hM : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tbl tbl' : ℕ → SessHSt Pt ℓ)
    {ans : (CryptoGames.FSAEAD.spec Fig8SS Fig8RS (Header Pt) (Pl ℓ) Fig8E).Range q}
    (hq : (pubImplOf C encT idOf la (.inr ⟨sIdx, q⟩)).run (fun _ => false, tbl) =
      pure (ans, (fun _ => false, tbl'))) :
    (simulateQ (pubImplOf C encT idOf la) ((liftFSMultiBucket (SS := Fig8SS) (RS := Fig8RS) (M := Pl ℓ)
      sIdx (liftM (OracleSpec.query (spec := unifSpec +
        CryptoGames.FSAEAD.spec Fig8SS Fig8RS (Header Pt) (Pl ℓ) Fig8E) (.inr q)))).run hM)).run
      (fun _ => false, tbl) =
    pure ((ans, hM), (fun _ => false, tbl')) := by
  unfold liftFSMultiBucket
  simp only [StateT.run_lift, query_eq_liftM, simulateQ_bind, simulateQ_query, simulateQ_pure,
    OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, StateT.run_pure]
  erw [id_map, simulateQ_query, id_map, hq, pure_bind]

theorem run_lift_transmit (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (pm : Pl ℓ)
    (hM : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option Fig8E} {s' : SessHSt Pt ℓ}
    (hstep : (transmitHWith (idH C ℓ encT) (aeH C ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la)
      (DG (lChainPRG C.F)) noSpec ((hdr, pm.1), pm.2)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubImplOf C encT idOf la) ((liftFSMultiBucket (SS := Fig8SS) (RS := Fig8RS) sIdx
      (transmitQuery (SenderState := Fig8SS) (ReceiverState := Fig8RS) hdr pm)).run hM)).run
      (fun _ => false, tbl) =
    pure ((u, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  unfold transmitQuery
  exact run_lift_query C encT idOf la sIdx hM tbl _
    (pubFsMultiImpl_transmit_run C ℓ encT idOf la sIdx hdr pm tbl hstep)

private theorem run_lift_deliver_some (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (e : Fig8E)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p)
    (hM : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
      (DG (lChainPRG C.F)) noSpec ((hdr, p), e)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubImplOf C encT idOf la) ((liftFSMultiBucket (SS := Fig8SS) (RS := Fig8RS)
      (M := Pl ℓ) sIdx (deliverQuery (SenderState := Fig8SS) (ReceiverState := Fig8RS) hdr e)).run hM)).run
      (fun _ => false, tbl) =
    pure ((u.map (withPub p), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  rcases e with ⟨i, ct⟩; unfold deliverQuery
  exact run_lift_query C encT idOf la sIdx hM tbl _
    (pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx hdr i ct p hpub tbl hstep)

theorem run_lift_inject_none (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (e : Fig8E)
    (hpub : lPubOf protoSignalCodec e.2 = none)
    (hM : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubImplOf C encT idOf la) ((liftFSMultiBucket (SS := Fig8SS) (RS := Fig8RS)
      (M := Pl ℓ) sIdx (injectQuery (SenderState := Fig8SS) (ReceiverState := Fig8RS) hdr e)).run hM)).run
      (fun _ => false, tbl) = pure ((some .rejected, hM), (fun _ => false, tbl)) := by
  rcases e with ⟨i, ct⟩; unfold injectQuery
  exact run_lift_query C encT idOf la sIdx hM tbl _
    (pubFsMultiImpl_inject_none_run C ℓ encT idOf la sIdx hdr i ct hpub tbl)

theorem run_lift_inject_some (la : Bool) (sIdx : ℕ) (hdr : Header Pt) (e : Fig8E)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p)
    (hM : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
      (DG (lChainPRG C.F)) noSpec ((hdr, p), e)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubImplOf C encT idOf la) ((liftFSMultiBucket (SS := Fig8SS) (RS := Fig8RS)
      (M := Pl ℓ) sIdx (injectQuery (SenderState := Fig8SS) (ReceiverState := Fig8RS) hdr e)).run hM)).run
      (fun _ => false, tbl) =
    pure ((u.map (withPub p), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  rcases e with ⟨i, ct⟩; unfold injectQuery
  exact run_lift_query C encT idOf la sIdx hM tbl _
    (pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx hdr i ct p hpub tbl hstep)

theorem beq_hdr_fig8e (a b : Header Pt × Fig8E) :
    @BEq.beq (Header Pt × Fig8E)
      (@instBEqProd _ _ inferInstance (@instBEqOfDecidableEq _ inferInstance)) a b = (a == b) := by
  rcases a with ⟨⟨_, o1⟩, _, ⟨⟨v1, _⟩, _⟩⟩; rcases b with ⟨⟨_, o2⟩, _, ⟨⟨v2, _⟩, _⟩⟩
  have hv : v1.beq v2 = decide (v1 = v2) :=
    Bool.eq_iff_iff.mpr (by change (v1 == v2) = true ↔ _; simp)
  cases o1 <;> cases o2 <;> simp [BEq.beq, hv, Prod.ext_iff, Bool.and_assoc]

theorem fsRecv_inr_slot [Zero Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (hℓ : ℓ < 10 ^ 6) (q qep : ℕ) (gMain phase1 : Bool)
    (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) (ssLoc : Fig8SS) (rsLoc : Fig8RS)
    (ctxM : Ctx (Fig8Γ Pt) Pt Fig8Sig (Fig8SS ⊕ ℕ) (Fig8RS ⊕ ℕ) (Pl ℓ) Fig8E)
    (P : Party) (t0 sIdx : ℕ) (hdr : Header Pt) (e : Fig8E)
    (rec : Option (Record (Pl ℓ) (Header Pt × Fig8E)))
    (hM : FSMultiBucketAuthState Pt Fig8Sig Fig8K Pt Fig8E) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hsess : ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc
      ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx))
    (hmatch_ok : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none →
      phase1 = true ∧ healedBy ctxM.tL 3 t0 = true) :
    let locFs := fsH C ℓ encT idOf
    let runR := fun (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) =>
      (simulateQ (pubImplOf C encT idOf la)
        (((hooksFSMultiBucketAuth (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) locFs 1 qep gMain
          tL par la).fsRecv ctxM P t0 (.inr sIdx) hdr e rec).run hM)).run (fun _ => false, tbl)
    (((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none ∧ phase1 = true ∧
      ∃ sL', runR true tblL =
        pure ((none, { hM with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL'))) ∨
    match locFs.receive rsLoc hdr e with
    | none =>
      ∃ tblM' tblL',
        (∀ s, s ≠ sIdx → tblM' s = tblM s ∧ (phase1 = true → tblL' s = tblL s)) ∧
        runR false tblM = pure ((some none, hM), (fun _ => false, tblM')) ∧
        (phase1 = true → runR true tblL = pure ((some none, hM), (fun _ => false, tblL'))) ∧
        ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc
          ((hM.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx)
    | some (rsLoc', idxOut, pmOut) =>
      let bk := (hM.book sIdx).getD {}
      let bk' : FSMultiBook Pt Fig8E := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
      let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
      ∃ sM' sL',
        (∀ mEntry, ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = some mEntry →
          mEntry.1 = idxOut) ∧
        runR false tblM = pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'),
          (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true → runR true tblL = pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'),
          (fun _ => false, Function.update tblL sIdx sL'))) ∧
        ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) ssLoc rsLoc' bk' sM' sL' := by
  intro locFs runR
  have hℓR : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  let bk := (hM.book sIdx).getD {}
  cases hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) with
  | some mEntry =>
    have hmatch' : List.find? (fun x => x.2 == (hdr, e))
        ((hM.book sIdx).getD ({} : FSMultiBook Pt Fig8E)).fsTrans = some mEntry := hmatch
    right
    rcases activeSessInv_deliver C hD signalRoundTripShort_proto ℓ hℓR encT idOf
      hsess hdr e hmatch with ⟨p, hpub, hdel⟩
    cases hrec : locFs.receive rsLoc hdr e with
    | none =>
      rw [hrec] at hdel; rcases hdel with ⟨sM', sL', hM_step, hL_step, hinv'⟩
      have hR : ∀ la tbl s',
          (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
            (DG (lChainPRG C.F)) noSpec ((hdr, p), e)).run (tbl sIdx) = pure (some .rejected, s') →
          runR la tbl = pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hst => by
        dsimp only [runR, hooksFSMultiBucketAuth]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_hdr_fig8e, hmatch',
          Option.isNone_some, Option.isSome_some, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, StateT.run_pure, simulateQ_bind,
          run_lift_deliver_some C encT idOf la sIdx hdr e p hpub hM tbl hst]; rfl
      exact ⟨Function.update tblM sIdx sM', Function.update tblL sIdx sL',
        fun s hs => ⟨Function.update_of_ne hs _ _, fun _ => Function.update_of_ne hs _ _⟩,
        hR false tblM sM' hM_step, fun hp1 => hR true tblL sL' (hL_step hp1), by simpa using hinv'⟩
    | some trio =>
      rcases trio with ⟨rsLoc', idxOut, pmOut⟩; rw [hrec] at hdel
      rcases hdel with ⟨hidx_eq, sM', sL', hM_step, hL_step, hp_eq, hinv'⟩
      have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
      let bk' : FSMultiBook Pt Fig8E := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
      let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
      have hR : ∀ la tbl s',
          (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
            (DG (lChainPRG C.F)) noSpec ((hdr, p), e)).run (tbl sIdx) =
            pure (some (.accepted idxOut (some pmOut.2)), s') →
          runR la tbl = pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'),
            (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hst => by
        dsimp only [runR, hooksFSMultiBucketAuth]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, beq_hdr_fig8e, hmatch',
          Option.isNone_some, Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          run_lift_deliver_some C encT idOf la sIdx hdr e p hpub hM tbl hst,
          Option.map_some, withPub, hpm, StateT.run_modify, hidx_eq]; rfl
      exact ⟨sM', sL', fun _ hmE => by cases hmE; exact hidx_eq,
        hR false tblM sM' hM_step, fun hp1 => hR true tblL sL' (hL_step hp1),
        by simpa [bk', bk, hidx_eq] using hinv'⟩
  | none =>
    rcases hmatch_ok hmatch with ⟨rfl, hhealed⟩
    have hmatch' : List.find? (fun x => x.2 == (hdr, e))
        ((hM.book sIdx).getD ({} : FSMultiBook Pt Fig8E)).fsTrans = none := hmatch
    cases hpub : lPubOf protoSignalCodec e.2 with
    | none =>
      right; have hrec_none : locFs.receive rsLoc hdr e = none := by rw [lFS_receive_eq, hpub]
      rw [hrec_none]
      have hR : ∀ la tbl, runR la tbl = pure ((some none, hM), (fun _ => false, tbl)) := fun la tbl => by
        dsimp only [runR, hooksFSMultiBucketAuth]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hhealed, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_hdr_fig8e,
          hmatch', Option.isSome_none, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          run_lift_inject_none C encT idOf la sIdx hdr e hpub hM tbl]
      exact ⟨tblM, tblL, fun _ _ => ⟨rfl, fun _ => rfl⟩, hR false tblM, fun _ => hR true tblL, hsess⟩
    | some p =>
      rcases activeSessInv_inject_phase1 C ℓ encT idOf hsess hdr e hmatch p hpub with
        ⟨_, sL', hscorr, hlt_cnt, hL_lf⟩ | hinj
      · left; refine ⟨rfl, rfl, sL', ?_⟩
        dsimp only [runR, hooksFSMultiBucketAuth]
        have hcond : (true && (none : Option (ℕ × Header Pt × Fig8E)).isNone &&
            !((hM.book sIdx).getD ({} : FSMultiBook Pt Fig8E)).sCorr &&
            decide (((hM.book sIdx).getD ({} : FSMultiBook Pt Fig8E)).fsCount < e.1)) = true := by
          simpa [bk, hscorr] using hlt_cnt
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hhealed, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_hdr_fig8e,
          hmatch', Option.isSome_none, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          run_lift_inject_some C encT idOf true sIdx hdr e p hpub hM tblL hL_lf,
          Option.map_some, withPub, StateT.run_modify, hcond]
      · right
        cases hrec : locFs.receive rsLoc hdr e with
        | none =>
          rw [hrec] at hinj; rcases hinj with ⟨sM', sL', hM_step, hL_step, hinv'⟩
          have hR : ∀ la tbl s',
              (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
                (DG (lChainPRG C.F)) noSpec ((hdr, p), e)).run (tbl sIdx) = pure (some .rejected, s') →
              runR la tbl = pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hst => by
            dsimp only [runR, hooksFSMultiBucketAuth]
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hhealed, Bool.not_true,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_hdr_fig8e,
              hmatch', Option.isSome_none, simulateQ_bind,
              run_lift_inject_some C encT idOf la sIdx hdr e p hpub hM tbl hst]; rfl
          exact ⟨Function.update tblM sIdx sM', Function.update tblL sIdx sL',
            fun s hs => ⟨Function.update_of_ne hs _ _, fun _ => Function.update_of_ne hs _ _⟩,
            hR false tblM sM' hM_step, fun _ => hR true tblL sL' hL_step, by simpa using hinv'⟩
        | some trio =>
          rcases trio with ⟨rsLoc', idxOut, pmOut⟩; rw [hrec] at hinj
          rcases hinj with ⟨sM', sL', hM_step, hL_step, hle_cnt, hp_eq, hinv'⟩
          have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
          let bk' : FSMultiBook Pt Fig8E := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
          let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
          have hR : ∀ la tbl s',
              (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
                (DG (lChainPRG C.F)) noSpec ((hdr, p), e)).run (tbl sIdx) =
                pure (some (.accepted idxOut (some pmOut.2)), s') →
              runR la tbl = pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'),
                (fun _ => false, Function.update tbl sIdx s')) := fun la tbl s' hst => by
            dsimp only [runR, hooksFSMultiBucketAuth]
            have hcondF : (la && (none : Option (ℕ × Header Pt × Fig8E)).isNone &&
                !((hM.book sIdx).getD ({} : FSMultiBook Pt Fig8E)).sCorr &&
                decide (((hM.book sIdx).getD ({} : FSMultiBook Pt Fig8E)).fsCount < idxOut)) = false := by
              cases hsc : bk.sCorr
              · have := hle_cnt hsc; simp; omega
              · simp
            simp only [StateT.run_bind, StateT.run_get, pure_bind, hhealed, Bool.not_true,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_hdr_fig8e,
              hmatch', Option.isSome_none, StateT.run_pure, simulateQ_bind, simulateQ_pure,
              run_lift_inject_some C encT idOf la sIdx hdr e p hpub hM tbl hst,
              Option.map_some, withPub, hpm, StateT.run_modify, hcondF]; rfl
          exact ⟨sM', sL', (fun _ hmE => nomatch hmE),
            hR false tblM sM' hM_step, fun _ => hR true tblL sL' hL_step, hinv'⟩

end InrSteps

attribute [local irreducible] redFSAuthMultiBucketProg in
theorem eager_pubFsMultiImpl_le_multiSessRealWinProb
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (q B0 qep : ℕ)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (Pl ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : Pl ℓ => atomicShortPubB m.1) A) :
    𝒟[sampleVec ($ᵗ Fig8K : ProbComp Fig8K) 0 (mSessMain q qep tL) >>= fun ks =>
        sampleVec ($ᵗ Bool : ProbComp Bool) false (mSessMain q qep tL) >>= fun bs =>
          Prod.fst <$> (simulateQ (pubImplOf C encT idOf la)
            (redFSAuthMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
              (fsH C ℓ encT idOf) lam 1 qep gMain la tL par A)).run
            (fun _ => false, fun i => hInit (bs i) (.seed (ks i)))] {true} ≤
      multiSessRealWinProb C ℓ encT idOf (fun la' => multiSessPubToAD protoSignalCodec
        ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
          gMain la' tL par).eval (fun _ => A) ())) la := by
  let AdvPub : MultiSessPubFsAdv Pt ℓ :=
    (redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
      gMain la tL par).eval (fun _ => A) ()
  have hoff : (multiSessPubToAD protoSignalCodec AdvPub).IsQueryBoundP
      (fun t => sessOffRange (mSessMain q qep tL) t = true) 0 := by
    apply isQueryBoundP_sessOffRange_of_ge_zero; intro idx hge
    refine (multiSessPubToAD_isQueryBoundP_sessQueryAt protoSignalCodec AdvPub idx 0 ?_).of_imp
      fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx
    exact (redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero ℓ Pt C Dh encPt encT idOf lam
      q B0 qep gMain la tL par A hq idx
      (Or.inl (by simpa [mSessMain, Nat.mul_comm] using hge))).of_imp fun x hx => by
        rcases x with _ | ⟨_, _⟩ <;> exact hx
  have hEager := multiFsEager_le_real (idH C ℓ encT) (aeH C ℓ encT idOf) (lChainPRG C.F)
    maxForwardJumps (mSessMain q qep tL) (0 : Fig8K) la (multiSessPubToAD protoSignalCodec AdvPub) hoff
  have hEval := (redFSAuthMultiBucketShallow_eval_eq ℓ Pt C Dh encPt encT idOf lam q B0 qep
      gMain la tL par A hq).trans
    (redFSAuthMultiBucket_atomic_eq_lFS ℓ Pt C Dh encPt encT idOf lam q B0 qep hB0
      gMain la tL par A hq hsh)
  refine le_trans (le_of_eq (congrArg (fun m => 𝒟[m] {true}) ?_)) hEager
  congr 1; funext ks; congr 1; funext bs
  rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]; dsimp only [AdvPub]; rw [hEval]

/-! ### 3. Shared Engine-Step Lemmas (`vSendTail`, `deliverE`, `injectE`) -/

section SharedEngineSteps

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {Γ T Sig SS RS M E CCoins γV σV ssV rsV HS : Type}

@[expose] def vSendTail [Inhabited E] (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (m : M) (s₁ : VP γV T σV ssV rsV) :
    HM TSpec HS (Option (VP γV T σV ssV rsV × (Header T × E))) :=
  match s₁.vS with
  | none => pure (some (s₁, ((s₁.tcur, s₁.curCkaMsg), default)))
  | some v => do
    match ← hk.fsSend ctx P s₁.tcur v (s₁.tcur, s₁.curCkaMsg) m none with
    | none => pure none
    | some (v', e) => pure (some ({ s₁ with vS := some v' }, ((s₁.tcur, s₁.curCkaMsg), e)))

theorem vSend_eq_bind_tail [Inhabited E] (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (ctx : Ctx γV T σV ssV rsV M E) (P : Party) (s : VP γV T σV ssV rsV) (m : M) (r : Option CCoins) :
    vSend hk ctx P s m none r =
      (vSendStep1 hk ctx P s r >>= fun p => match p with | none => pure none | some vp1 => vSendTail hk ctx P m vp1) := by
  rw [vSend_eq_bind]; exact bind_congr fun s₁? => by cases s₁? <;> rfl

theorem run_liftH_eq {α : Type} (x : HM TSpec HS α)
    (es : EState (VP γV T σV ssV rsV) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

theorem accept_st_update_self {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    { (s.accept P st' pos) with st := Function.update (s.accept P st' pos).st P st' } =
      s.accept P st' pos := by
  cases s; simp [GameState.accept, GameState.delete]

theorem eraseSt_win_true {St₁ St₂ Msg C : Type} {g₁ : GameState St₁ Msg C}
    {g₂ : GameState St₂ Msg C} (h : eraseSt g₁ = eraseSt g₂) :
    eraseSt { g₁ with win := true } = eraseSt { g₂ with win := true } := by
  cases g₁; cases g₂; dsimp only [eraseSt] at h ⊢; injection h; subst_vars; rfl

theorem deliverE_run_vRecv [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (hcommit : ∀ g P old new, hk.commit g P old new = pure (some new))
    (maxSkip : ℕ) (tL : Option ℕ) (P : Party) (c : Header T × E)
    (es : EState (VP γV T σV ssV rsV) M (Header T × E) HS) (r : Record M (Header T × E))
    (hab : es.abort = false) (hwin : es.g.win = false) (hin : es.g.inTransit P.other c = some r) :
    (deliverE hk maxSkip (bucketAuthCfg 1 tL) (P, c)).run es =
      (vRecv hk es.g P (es.g.st P) c (some r)).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some none => pure (some .rejected, { es with h := p.2 })
        | some (some (st', t', i', m')) =>
          pure (some (.accepted t' i' (if es.g.chall.contains r.pos then none else some m')),
            { es with g := es.g.accept P st' r.pos, h := p.2 }) := by
  dsimp only [deliverE, abortE, commitE, bucketAuthCfg]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc,
    hab, hwin, hin, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
  refine bind_congr fun ⟨res, _⟩ => ?_; rcases res with _ | (_ | ⟨_, _, _, _⟩)
  · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
  · simp only [StateT.run_pure]
  · simp only [hcommit, StateT.run_bind, StateT.run_modify, StateT.run_pure, run_liftH_eq, pure_bind, accept_st_update_self]

theorem deliverE_run_step1 [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (hcommit : ∀ g P old new, hk.commit g P old new = pure (some new))
    (maxSkip : ℕ) (tL : Option ℕ) {P : Party} {c : Header T × E} {r : Record M (Header T × E)}
    {es : EState (VP γV T σV ssV rsV) M (Header T × E) HS} {s1 : VP γV T σV ssV rsV} {vR : rsV}
    (hab : es.abort = false) (hwin : es.g.win = false) (hin : es.g.inTransit P.other c = some r)
    (hbad : ((es.g.st P).id.sendsIn c.1.1 || decide ((es.g.st P).tcur + 1 < c.1.1)) = false)
    (hs1 : (vRecvStep1 hk es.g P (es.g.st P) c).run es.h = pure (some (some s1), es.h))
    (hvR : s1.vR c.1.1 = some vR) :
    (deliverE hk maxSkip (bucketAuthCfg 1 tL) (P, c)).run es =
      (hk.fsRecv es.g P c.1.1 vR c.1 c.2 (some r)).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some none => pure (some .rejected, { es with h := p.2 })
        | some (some (rsv', idxOut, pmOut)) =>
          pure (some (.accepted c.1.1 idxOut (if es.g.chall.contains r.pos then none else some pmOut)),
            { es with g := es.g.accept P { s1 with vR := Function.update s1.vR c.1.1 (some rsv') } r.pos, h := p.2 }) := by
  rw [deliverE_run_vRecv hk hcommit maxSkip tL P c es r hab hwin hin, vRecv_eq_bind]
  simp only [hbad, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hs1, pure_bind, hvR, bind_assoc]
  exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | (_ | ⟨_, _, _⟩) <;> simp only [StateT.run_pure, pure_bind]

theorem injectE_run_vRecv [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (hcommit : ∀ g P old new, hk.commit g P old new = pure (some new))
    (qep : ℕ) (tL : Option ℕ) (P : Party) (c : Header T × E)
    (es : EState (VP γV T σV ssV rsV) M (Header T × E) HS)
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hguard : ((es.g.inTransit P.other c).isSome || !(es.g.safeInj 3)) = false) :
    (injectE hk 3 qep (bucketAuthCfg 1 tL) (P, c)).run es =
      (vRecv hk es.g P (es.g.st P) c none).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some none => pure (some .rejected, { es with h := p.2 })
        | some (some (st', t', i', m')) =>
          if qep + 1 < t' then pure (some .rejected, { es with h := p.2 })
          else if es.g.trivial 3 ⟨P.other, t', i'⟩ then
            pure (some (.accepted t' i' (some m')), { es with g := es.g.accept P st' ⟨P.other, t', i'⟩, h := p.2 })
          else if lastLeakGuessAdmissible 3 tL t' then
            pure (some .rejected, { es with g := { es.g with win := true }, h := p.2 })
          else pure (some .rejected, { es with h := p.2 }) := by
  dsimp only [injectE, abortE, commitE, bucketAuthCfg]
  simp only [(show 2 + 1 = 3 from rfl), StateT.run_bind, StateT.run_get, pure_bind,
    bind_assoc, hab, hwin, Bool.false_or, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
  refine bind_congr fun ⟨res, _⟩ => ?_; rcases res with _ | (_ | ⟨st', t', i', m'⟩)
  · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
  · simp only [StateT.run_pure]
  · by_cases hq : qep + 1 < t'
    · simp only [hq, ↓reduceIte, StateT.run_pure]
    · simp only [hq, ↓reduceIte]; by_cases htriv : es.g.trivial 3 ⟨P.other, t', i'⟩ = true
      · simp only [htriv, hcommit, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          run_liftH_eq, pure_bind, ↓reduceIte, accept_st_update_self]
      · simp only [Bool.eq_false_iff.mpr htriv, Bool.false_eq_true, ↓reduceIte]
        by_cases hadm : lastLeakGuessAdmissible 3 tL t' = true
        · simp only [hadm, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        · simp only [Bool.eq_false_iff.mpr hadm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]

theorem injectE_run_step1 [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hk : Hooks TSpec HS Γ T Sig SS RS M E CCoins γV σV ssV rsV)
    (hcommit : ∀ g P old new, hk.commit g P old new = pure (some new))
    (qep : ℕ) (tL : Option ℕ) {P : Party} {c : Header T × E}
    {es : EState (VP γV T σV ssV rsV) M (Header T × E) HS} {s1 : VP γV T σV ssV rsV} {vR : rsV}
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hguard : ((es.g.inTransit P.other c).isSome || !(es.g.safeInj 3)) = false)
    (hbad : ((es.g.st P).id.sendsIn c.1.1 || decide ((es.g.st P).tcur + 1 < c.1.1)) = false)
    (hs1 : (vRecvStep1 hk es.g P (es.g.st P) c).run es.h = pure (some (some s1), es.h))
    (hvR : s1.vR c.1.1 = some vR) :
    (injectE hk 3 qep (bucketAuthCfg 1 tL) (P, c)).run es =
      (hk.fsRecv es.g P c.1.1 vR c.1 c.2 none).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some none => pure (some .rejected, { es with h := p.2 })
        | some (some (rsv', idxOut, pmOut)) =>
          if qep + 1 < c.1.1 then pure (some .rejected, { es with h := p.2 })
          else if es.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ then
            pure (some (.accepted c.1.1 idxOut (some pmOut)),
              { es with g := es.g.accept P { s1 with vR := Function.update s1.vR c.1.1 (some rsv') } ⟨P.other, c.1.1, idxOut⟩, h := p.2 })
          else if lastLeakGuessAdmissible 3 tL c.1.1 then
            pure (some .rejected, { es with g := { es.g with win := true }, h := p.2 })
          else pure (some .rejected, { es with h := p.2 }) := by
  rw [injectE_run_vRecv hk hcommit qep tL P c es hab hwin hguard, vRecv_eq_bind]
  simp only [hbad, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hs1, pure_bind, hvR, bind_assoc]
  exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | (_ | ⟨_, _, _⟩) <;> simp only [StateT.run_pure, pure_bind]

end SharedEngineSteps

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedInr
