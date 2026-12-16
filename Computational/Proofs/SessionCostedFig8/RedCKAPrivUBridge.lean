/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Notation
public import Computational.Proofs.SessionCostedFig8.FsAtomicBSwap -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesEval -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
public import Computational.Proofs.CryptoGames.SM.Theorem12 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SignedCoin -- proof-setup: allow-public-import

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open scoped Computational.Proofs.ReductionDsl.Notation
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb aeadAtomic atomicShortPubB
  fsAtomicB fsAtomicB_send_eq fsAtomicB_receive_eq RSReachB)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fsAtomicB_receive_rsReach)
open Computational.Proofs.SessionCostedFig8.FsAtomicBSwap (HooksLocalFsAgree simulateQ_implE_localFs_eq)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort CKATag DHFun ckaIface ckaOps ckaPsEnc ckaSamplers ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart lAead lChainPRG lFS lPubOf)
open CryptoGames.SM (isSomeE ite_eval leN leN_eval letE_eval pair_eval partyEnc some_eval)
open CryptoGames.SM.Construction (CKAState CKAUState Header Mode PartyState SchemeAdversary cacheCU ckaHsEnc ckaHsTy ckaStartRecvUAnsE ckaStartSendUC ckaUHsTy ckaVpEnc ckaVpTy hooksCKAU hooksCKAUC initCKA initCKAEStateC_eval initCKARaw initCKARaw_inv initCKARaw_vrInv initCKAU query_chall_eval query_corr_eval query_receive_eval query_sendBad_eval query_send_eval redCKAPrivU redCKAPrivUProg runCKAU sampleT)
open CryptoGames.SM.Engine (Ctx EState HM HooksCAgrees HooksVRInv RSReach TComp VP cGsB cGsTy engRun esAbort esEnc esG esH eval_bind eval_bind_ret eval_caseOpt eval_ite eval_ret implE liftP_eq_liftM modeCfgEC modeCfgEC_agrees privOutC_eval realPartyE_eval simulateQ_implEC_vr_eq tset_eval_eq_update vpEnc vpRoot vpSetΓ_eval vpTblEnc vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open ReductionDsl (CostedReduction Env Expr Ops Sig Ty isGameQuery)

namespace Computational.Proofs.SessionCostedFig8.RedCKAPrivUBridge

section DslEval

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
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

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local syntax:max "s5!" ident : term
local macro_rules
  | `(s5! $fn) =>
    `($fn (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $fn) =>
    `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

private def ckaUHsEnc (s : CKAUState T I K) :
    (@ckaUHsTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  (ckaHsEnc s.1, s.2)

@[simp] private theorem run_liftU_bind {α β : Type}
    (x : CryptoGames.CKA.AdversaryComp Γ CCoins T I α)
    (k : α → HM (CryptoGames.CKA.spec Γ CCoins T I) (CKAUState T I K) β) (h : CKAUState T I K) :
    (StateT.lift x >>= k).run h = x >>= fun a => (k a).run h := by
  simp [StateT.run_bind, StateT.run_lift, bind_map_left]

private theorem caseOpt_eval {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' (.opt a)) (n : Expr O' Γ' b) (s : Expr O' (a :: Γ') b) (ρ : Env Γ') :
    (Expr.caseOpt e n s).eval ρ = match e.eval ρ with | none => n.eval ρ | some x => s.eval (.cons x ρ) := rfl

@[simp] private theorem v0_eval_cons {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a : Ty S'}
    (x : a.denote) (ρ : Env Γ') :
    (Expr.v0 (O := O')).eval (Env.cons x ρ) = x := rfl

private theorem ckaVpEnc_eq_vpTblEnc :
    @ckaVpEnc KC Γ CCoins T I KR RSt K SS RS M E =
      vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (RSt := RSt)
        (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
        (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs) := rfl

private structure CkaUOpsAgree
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) : Prop where
  hInitA : ckaInitA = cka.initA
  hInitB : ckaInitB = cka.initB
  hSend : ckaSend = cka.send
  hRecv : ckaReceive = cka.receive
  hPrngInit : prngInit = prng.init
  hPrngUp : prngUp = prng.up
  hFsInitS : fsInitSender = fs.initSender
  hFsInitR : fsInitReceiver = fs.initReceiver
  hFsSend : fsSend = fs.send
  hFsRecv : fsReceive = fs.receive
  heqT : eqT = (· == ·)
  heqM : eqM = (· == ·)
  heqE : eqE = (· == ·)
  hDefaultE : defaultE = default
  hSampKR : sampKR = ($ᵗ KR : ProbComp KR)
  hSampKC : sampKC = ($ᵗ KC : ProbComp KC)
  hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins)
  hSampK : sampK = ($ᵗ K : ProbComp K)

local syntax:max "cuops!" : term
local macro_rules
  | `(cuops!) =>
    `(CkaUOpsAgree (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqM := eqM) (eqE := eqE)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampK := sampK))

private theorem sample_kStar_eval [SampleableType K]
    (hSampK : sampK = ($ᵗ K : ProbComp K)) {Γ'}
    (tE : Expr OO Γ' .nat) (kE : Expr OO Γ' (.base .k)) (kOptE : Expr OO Γ' (.opt (.base .k)))
    (ρ : Env Γ') (tStar : ℕ) :
    (ReductionDsl.Comp.ite (O := OO) (I := II) (.eqN tE (.nat tStar))
      (.bind (ReductionDsl.Comp.sample (O := OO) (I := II) CryptoGames.CKA.CKASamp.k .unit)
        (.ret (.pair .v0 (.some .v0))))
      (.ret (.pair kE kOptE))).eval ρ =
    if tE.eval ρ = tStar then (fun kU => (kU, some kU)) <$> sampleT K
    else pure (kE.eval ρ, kOptE.eval ρ) := by
  have hSampKEq : ∀ {Γ''} (ρ' : Env Γ''),
      (ReductionDsl.Comp.sample (O := OO) (I := II) CryptoGames.CKA.CKASamp.k .unit).eval ρ' = sampleT K :=
    fun _ => by
      simp only [ReductionDsl.Comp.eval, ckaIface, ckaSamplers, hSampK, sampleT]
      exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ K)
  rw [eval_ite]; change (if decide (tE.eval ρ = tStar) = true then _ else _) = _
  by_cases ht : tE.eval ρ = tStar
  · simp only [ht, decide_true, ↓reduceIte, eval_bind, hSampKEq, map_eq_bind_pure_comp]
    refine bind_congr fun kU => by simp [eval_ret, pair_eval, some_eval]
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ret, pair_eval]

private theorem run_lift_bind {ι : Type} {sp : OracleSpec ι} {σ α β : Type}
    (q : OracleComp sp α) (k : α → StateT σ (OracleComp sp) β) (s : σ) :
    (StateT.lift q >>= k).run s = q >>= fun a => (k a).run s := by
  simp [StateT.run_bind, StateT.run_lift]

private theorem eval_branch_kStar [SampleableType K] {α β : Type}
    (t tStar : ℕ) (kDef : K) (kOpt : Option K) (s : CKAUState T I K)
    (g : α × CKAUState T I K → β)
    (lhs : K × Option K → TComp (CryptoGames.CKA.spec Γ CCoins T I) β)
    (rhs : K × Option K → HM (CryptoGames.CKA.spec Γ CCoins T I) (CKAUState T I K) α)
    (hBody : ∀ kk, lhs kk = g <$> (rhs kk).run s) :
    ((if t = tStar then (fun kU => (kU, some kU)) <$> sampleT K else pure (kDef, kOpt)) >>= lhs) =
    g <$> (if t = tStar then do let kU ← StateT.lift (sampleT K); pure (kU, some kU) >>= rhs
           else pure (kDef, kOpt) >>= rhs).run s := by
  split_ifs
  · rw [bind_map_left, run_lift_bind, map_bind]
    exact bind_congr fun kU => by rw [pure_bind]; exact hBody (kU, some kU)
  · rw [pure_bind, pure_bind]; exact hBody (kDef, kOpt)

private theorem ckaStartSendUC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (hOps : cuops! cka prng fs)
    (Δcka : ℕ) (mo : Mode) {Γ'} (hE : Expr OO Γ' ckaUHsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γvE : Expr OO Γ' (.opt (.base .γ)))
    (σE : Expr OO Γ' (.base .sig)) (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ')
    (h : CKAUState T I K) (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (hh : hE.eval ρ = ckaUHsEnc h) (hp : pE.eval ρ = partyEnc P) :
    (s5! ckaStartSendUC Δcka mo hE ctxE pE tE γvE σE rE).eval ρ =
      Prod.map id ckaUHsEnc <$>
        ((hooksCKAU cka prng fs Δcka mo).startSend ctx P
          (tE.eval ρ) (γvE.eval ρ) (σE.eval ρ) (rE.eval ρ)).run h := by
  dsimp only [ckaStartSendUC, hooksCKAU]; rw [eval_bind_ret]
  set t := tE.eval ρ; set γv := γvE.eval ρ; set σ := σE.eval ρ; set r := rE.eval ρ
  rw [show (Expr.pair hE (.pair pE (.pair tE (.pair γvE (.pair σE rE))))).eval ρ =
      (ckaUHsEnc h, partyEnc P, t, γv, σ, r) by simp [Expr.eval, hh, hp, t, γv, σ, r]]
  set ρ₁ := Env.cons (t := .prod ckaUHsTy (.prod .bool (.prod .nat
    (.prod (.opt (.base CKASort.γ)) (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))))
    (ckaUHsEnc h, partyEnc P, t, γv, σ, r) ρ
  rw [StateT.run_bind, StateT.run_get, pure_bind, eval_caseOpt]
  rw [show (Expr.fst (.snd (.snd (.snd (Expr.v0 (O := OO)))))).eval ρ₁ = γv from rfl]
  rcases γv with _ | γ
  · dsimp only
    have hQ : (ReductionDsl.Comp.caseOpt (O := OO) (I := II) (.snd (.snd (.snd (.snd (.snd .v0)))))
        (.ite (.eqN (.fst (.snd (.snd .v0))) (.nat mo.tH))
          (ReductionDsl.Comp.query (O := OO) (I := II) CKATag.chall (.fst (.snd .v0)))
          (ReductionDsl.Comp.query (O := OO) (I := II) CKATag.send (.fst (.snd .v0))))
        (ReductionDsl.Comp.query (O := OO) (I := II) CKATag.sendBad (.pair (.fst (.snd .v1)) .v0))).eval ρ₁ =
        match r with
        | none => if t = mo.tH then CryptoGames.CKA.challQuery P else CryptoGames.CKA.sendQuery P
        | some c => CryptoGames.CKA.sendWithAdversaryCoinsQuery P c := by
      rw [eval_caseOpt, show (Expr.snd (.snd (.snd (.snd (.snd (Expr.v0 (O := OO))))))).eval ρ₁ = r from rfl]
      rcases r with _ | c
      · rw [eval_ite, show (Expr.eqN (.fst (.snd (.snd (Expr.v0 (O := OO))))) (.nat mo.tH)).eval ρ₁ =
            decide (t = mo.tH) from rfl]
        by_cases hteq : t = mo.tH
        · simp only [hteq, decide_true, ↓reduceIte]; exact query_chall_eval _ ρ₁ P rfl
        · simp only [hteq, decide_false, Bool.false_eq_true, ↓reduceIte]; exact query_send_eval _ ρ₁ P rfl
      · exact query_sendBad_eval _ _ P c rfl
    rw [eval_bind, hQ]
    suffices hMain : ∀ ans : Option (T × I), _ by
      cases r with
      | some c => dsimp only; rw [run_lift_bind, map_bind]; exact bind_congr hMain
      | none =>
        dsimp only
        by_cases hteq : t = mo.tH
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hteq), ite_eq_left_of_eq_true _ _ (eq_true hteq),
            run_lift_bind, map_bind]; exact bind_congr hMain
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hteq), ite_eq_right_of_eq_false _ _ (eq_false hteq),
            run_lift_bind, map_bind]; exact bind_congr hMain
    intro ans
    rcases ans with _ | ⟨T', Ik⟩
    · simp [ρ₁, ReductionDsl.Comp.eval, StateT.run_pure, Prod.map, ckaUHsEnc, Expr.eval, Expr.v0, Expr.v1]
    · rw [eval_caseOpt]; dsimp only [cacheCU]; rw [StateT.run_bind, StateT.run_modify, pure_bind]
      set ρ₂ := Env.cons (t := .prod (.base CKASort.t) (.base CKASort.i)) (T', Ik)
        (Env.cons (t := .opt (.prod (.base CKASort.t) (.base CKASort.i))) (some (T', Ik)) ρ₁)
      change (ReductionDsl.Comp.bind _ _).eval ρ₂ = _
      rw [eval_bind, sample_kStar_eval hOps.hSampK]
      have hPrng : (Expr.op (O := OO) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd .v0))).eval ρ₂ =
          prng.up σ Ik := by simp [ρ₂, ρ₁, ckaOps, hOps.hPrngUp, Expr.eval, Expr.v0, Expr.v2]
      simp only [show (Expr.fst (.snd (.snd (Expr.v2 (O := OO))))).eval ρ₂ = t from rfl,
        show (Expr.snd (.op (O := OO) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd .v0)))).eval ρ₂ =
          (prng.up σ Ik).2 by rw [Expr.eval, hPrng],
        show (Expr.snd (.fst (Expr.v2 (O := OO)))).eval ρ₂ = h.2 from rfl]
      refine eval_branch_kStar t mo.tStar _ _ _ _ _ _ fun kk => ?_
      set ρK := Env.cons (t := .prod (.base CKASort.k) (.opt (.base CKASort.k))) kk ρ₂
      simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      change (ReductionDsl.Comp.ite _ _ _).eval ρK = _
      rw [eval_ite, show (leN (.nat (mo.tH + Δcka)) (.fst (.snd (.snd (Expr.v3 (O := OO)))))).eval ρK =
          decide (mo.tH + Δcka ≤ t) by rw [leN_eval]; rfl]
      by_cases hfin : mo.tH + Δcka ≤ t
      · simp only [hfin, decide_true, ↓reduceIte, eval_bind, run_liftU_bind, map_bind]
        rw [query_corr_eval _ ρK P rfl]
        refine bind_congr fun γ? => ?_
        rcases γ? with _ | γ'
        · simp only [eval_caseOpt, v0_eval_cons, eval_ret, pair_eval,
            StateT.run_pure, map_pure, Prod.map, id_eq, ckaUHsEnc]
          congr 3
          exact tset_eval_eq_update (.fst (.fst .v4)) (.fst (.snd (.snd .v4)))
            (.some (.pair (.fst .v2) (.snd .v2))) (Env.cons (t := .opt (.base CKASort.γ)) none ρK)
        · simp only [eval_caseOpt, v0_eval_cons, eval_ret, StateT.run_pure, map_pure, Prod.map, id_eq, ckaUHsEnc]
          set ρ₃ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρK)
          have hTset := tset_eval_eq_update (O' := OO) (.fst (.fst .v5)) (.fst (.snd (.snd .v5)))
            (.some (.pair (.fst .v3) (.snd .v3))) ρ₃
          simp only [pair_eval, some_eval, hTset]
          simp [ρ₃, ρK, ρ₂, ρ₁, ckaOps, hOps.hPrngUp, hOps.hFsInitS, ckaUHsEnc, ckaHsEnc,
            Expr.eval, Expr.v0, Expr.v2, Expr.v3, Expr.v5]
      · simp only [hfin, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ret,
          StateT.run_pure, map_pure, Prod.map, id_eq, ckaUHsEnc]
        have hTset := tset_eval_eq_update (O' := OO) (.fst (.fst .v3)) (.fst (.snd (.snd .v3)))
          (.some (.pair (.fst .v1) (.snd .v1))) ρK
        simp only [pair_eval, some_eval, hTset]
        simp [ρK, ρ₂, ρ₁, ckaOps, hOps.hPrngUp, hOps.hFsInitS, ckaUHsEnc, ckaHsEnc,
          Expr.eval, Expr.v0, Expr.v1, Expr.v3]
  · dsimp only
    set ρ₂ := Env.cons (t := .base CKASort.γ) γ ρ₁
    have hCoins : (ReductionDsl.Comp.caseOpt (O := OO) (I := II) (.snd (.snd (.snd (.snd (.snd .v1)))))
        (ReductionDsl.Comp.sample (O := OO) (I := II) CKASamp.ccoins .unit) (.ret .v0)).eval ρ₂ =
        match r with | none => sampleT CCoins | some c => pure c := by
      rw [eval_caseOpt, show (Expr.snd (.snd (.snd (.snd (.snd (Expr.v1 (O := OO))))))).eval ρ₂ = r from rfl]
      rcases r with _ | c
      · simp only [ReductionDsl.Comp.eval, ckaIface, ckaSamplers, hOps.hSampCCoins, sampleT]
        exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ CCoins)
      · rfl
    rw [eval_bind, hCoins]
    suffices hMain : ∀ coins : CCoins, _ by
      cases r with
      | some c => dsimp only; rw [pure_bind, pure_bind]; exact hMain c
      | none => dsimp only; rw [run_lift_bind, map_bind]; exact bind_congr hMain
    intro coins
    set ρ₃ := Env.cons (t := .base CKASort.ccoins) coins ρ₂
    dsimp only [cacheCU]; rw [StateT.run_bind, StateT.run_modify, pure_bind]
    change (ReductionDsl.Comp.bind _ _).eval ρ₃ = _
    rw [eval_bind, sample_kStar_eval hOps.hSampK]
    have hPrng2 : (Expr.snd (.op (O := OO) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.snd (.snd (.op (O := OO) CKAOp.ckaSend (.pair .v1 .v0))))))).eval ρ₃ =
        (prng.up σ (cka.send γ coins).2.2).2 := by
      simp [ρ₃, ρ₂, ρ₁, ckaOps, hOps.hSend, hOps.hPrngUp, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    simp only [show (Expr.fst (.snd (.snd (Expr.v2 (O := OO))))).eval ρ₃ = t from rfl, hPrng2,
      show (Expr.snd (.fst (Expr.v2 (O := OO)))).eval ρ₃ = h.2 from rfl]
    refine eval_branch_kStar t mo.tStar _ _ _ _ _ _ fun kk => ?_
    set ρ₄ := Env.cons (t := .prod (.base CKASort.k) (.opt (.base CKASort.k))) kk ρ₃
    have hTset := tset_eval_eq_update (O' := OO) (.fst (.fst .v3)) (.fst (.snd (.snd .v3)))
      (.some (.pair (.fst (.snd (.op (O := OO) CKAOp.ckaSend (.pair .v2 .v1))))
        (.snd (.snd (.op (O := OO) CKAOp.ckaSend (.pair .v2 .v1)))))) ρ₄
    simp only [eval_ret, pair_eval, some_eval, hTset, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, pure_bind, map_pure]
    simp [ρ₄, ρ₃, ρ₂, ρ₁, ckaOps, hOps.hSend, hOps.hPrngUp, hOps.hFsInitS, ckaUHsEnc, ckaHsEnc,
      Prod.map, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3]

private theorem ckaStartRecvUC_eval [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (hOps : cuops! cka prng fs)
    (B Δcka : ℕ) (mo : Mode) {Γ'} (hE : Expr OO Γ' ckaUHsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γvE : Expr OO Γ' (.opt (.base .γ)))
    (σE : Expr OO Γ' (.base .sig)) (tnE : Expr OO Γ' (.base .t)) (ρ : Env Γ')
    (h : CKAUState T I K) (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (hh : hE.eval ρ = ckaUHsEnc h) :
    ((s5! hooksCKAUC B Δcka mo).startRecv hE ctxE pE tE γvE σE tnE).eval ρ =
      Prod.map id ckaUHsEnc <$>
        ((hooksCKAU cka prng fs Δcka mo).startRecv ctx P
          (tE.eval ρ) (γvE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  dsimp only [hooksCKAUC, ckaStartRecvUAnsE, hooksCKAU]
  simp only [eval_ret, pair_eval, letE_eval, hh, StateT.run_bind, StateT.run_get, pure_bind]
  set t := tE.eval ρ; set γv := γvE.eval ρ; set σ := σE.eval ρ; set Tn := tnE.eval ρ
  set ρ₁ := Env.cons (t := .prod ckaUHsTy (.prod .nat (.prod (.opt (.base CKASort.γ))
    (.prod (.base CKASort.sig) (.base CKASort.t))))) (ckaUHsEnc h, t, γv, σ, Tn) ρ
  change (pure ((Expr.caseOpt _ _ _).eval ρ₁, ckaUHsEnc h) : TComp (CryptoGames.CKA.spec Γ CCoins T I) _) = _
  have hHonest :
      (Expr.caseOpt (.tget (.fst (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0))) .none
        (.ite (Expr.op (O := OO) CryptoGames.CKA.CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
          (.some (.snd .v0)) .none)).eval ρ₁ =
      match h.1.cache t with | some (Tc, Ik) => if Tc = Tn then some Ik else none | none => none := by
    rw [caseOpt_eval, show (Expr.tget (.fst (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0))).eval ρ₁ =
        h.1.cache t from rfl]
    rcases h.1.cache t with _ | ⟨Tc, Ik⟩
    · rfl
    · simp only [ρ₁, ckaOps, hOps.heqT, Expr.eval, Expr.v0, Expr.v1, BEq.beq]
      by_cases hEq : Tc = Tn <;> simp [hEq]
  rw [caseOpt_eval, hHonest]
  suffices hNone : _ by
    rcases h.1.cache t with _ | ⟨Tc, Ik⟩
    · exact hNone
    · by_cases hEq : Tc = Tn
      · simp only [hEq, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, id_eq]; congr 1; congr 1
        rcases h with ⟨h1, _ | kU⟩ <;> by_cases htStar : t = mo.tStar <;> rcases γv with _ | γ <;>
          simp [ρ₁, htStar, ckaOps, hOps.hRecv, hOps.hPrngUp, hOps.hFsInitR, ckaUHsEnc,
            Expr.eval, Expr.v0, Expr.v1, Expr.v2]
      · simp only [hEq, ↓reduceIte]; exact hNone
  rw [ite_eval, show (Expr.and (.bool mo.auth) (.eqN (.fst (.snd (Expr.v0 (O := OO)))) (.nat mo.tStar))).eval ρ₁ =
      (mo.auth && decide (t = mo.tStar)) from rfl]
  by_cases hAuthB : (mo.auth && decide (t = mo.tStar)) = true
  · simp only [hAuthB, ↓reduceIte]; rcases γv with _ | γ
    · simp only [StateT.run_pure, map_pure, Prod.map, id_eq]; rfl
    · simp only [StateT.run_pure, map_pure, Prod.map, id_eq]; congr 1; congr 1
      simp [ρ₁, ckaOps, hOps.hRecv, hOps.hPrngUp, hOps.hFsInitR, Expr.eval, Expr.v0, Expr.v1]
  · simp only [hAuthB, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, id_eq]; rfl

private theorem ckaCommitUC_eval [DecidableEq T] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (B Δcka : ℕ) (mo : Mode)
    {Γ'} (hE : Expr OO Γ' ckaUHsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' ckaVpTy) (ρ : Env Γ')
    (h : CKAUState T I K) (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (old new : VP (Option Γ) T RSt SS RS)
    (hh : hE.eval ρ = ckaUHsEnc h) (hp : pE.eval ρ = partyEnc P)
    (hold : oldE.eval ρ = ckaVpEnc old) (hnew : newE.eval ρ = ckaVpEnc new) :
    ((s5! hooksCKAUC B Δcka mo).commit hE ctxE pE oldE newE).eval ρ =
      Prod.map (Option.map ckaVpEnc) ckaUHsEnc <$>
        ((hooksCKAU cka prng fs Δcka mo).commit ctx P old new).run h := by
  dsimp only [hooksCKAUC, hooksCKAU]; rw [eval_bind_ret]
  rw [show (Expr.pair hE (.pair pE (.pair oldE newE))).eval ρ =
      (ckaUHsEnc h, partyEnc P, ckaVpEnc old, ckaVpEnc new) by simp [Expr.eval, hh, hp, hold, hnew]]
  set ρ₁ := Env.cons (t := .prod ckaUHsTy (.prod .bool (.prod ckaVpTy ckaVpTy)))
    (ckaUHsEnc h, partyEnc P, ckaVpEnc old, ckaVpEnc new) ρ
  rw [eval_ite]
  have hCond : (Expr.and (.lt (vpTcurNat (.fst (.snd (.snd (Expr.v0 (O := OO))))))
      (vpTcurNat (.snd (.snd (.snd .v0))))) (.not (isSomeE (vpΓ (.fst (.snd (.snd .v0))))))).eval ρ₁ =
      (decide (old.tcur < new.tcur) && old.γ.isNone) := by
    rcases new with ⟨_, _, _, _, _, _, _⟩; rcases old with ⟨_, _, _, _, _ | _, _, _⟩
    · simp [ρ₁, isSomeE, vpTcurNat, vpΓ, ckaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]; rfl
    · simp [ρ₁, isSomeE, vpTcurNat, vpΓ, ckaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]
  rw [hCond]
  by_cases hc : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
  · simp only [hc, ↓reduceIte, eval_bind, run_liftU_bind, map_bind]
    rw [query_receive_eval _ ρ₁ P rfl]
    refine bind_congr fun rcvRes => ?_
    rcases rcvRes with _ | ⟨⟩
    · simp [ρ₁, ReductionDsl.Comp.eval, StateT.run_pure, Prod.map, ckaUHsEnc, Expr.eval, Expr.v0, Expr.v1]
    · simp only [eval_caseOpt]
      set ρ₂ := Env.cons (t := .unit) () (Env.cons (t := .opt .unit) (some ()) ρ₁)
      change (ReductionDsl.Comp.ite _ _ _).eval ρ₂ = _
      rw [eval_ite, show (leN (.nat (mo.tH + Δcka))
          (vpTcurNat (.snd (.snd (.snd (Expr.v2 (O := OO))))))).eval ρ₂ =
          decide (mo.tH + Δcka ≤ new.tcur) by rw [leN_eval]; rfl]
      by_cases hfin : mo.tH + Δcka ≤ new.tcur
      · simp only [hfin, decide_true, ↓reduceIte, eval_bind, run_liftU_bind, map_bind]
        rw [query_corr_eval _ ρ₂ P rfl]
        refine bind_congr fun γ? => ?_
        rcases γ? with _ | γ'
        · simp [ρ₂, ρ₁, ReductionDsl.Comp.eval, StateT.run_pure, Prod.map, ckaUHsEnc, Expr.eval, Expr.v0, Expr.v3]
        · simp only [eval_caseOpt, v0_eval_cons, eval_ret, StateT.run_pure, map_pure, Prod.map, Option.map_some, ckaUHsEnc]
          set ρ₃ := Env.cons (t := .base CryptoGames.CKA.CKASort.γ) γ'
            (Env.cons (t := .opt (.base CryptoGames.CKA.CKASort.γ)) (some γ') ρ₂)
          have hSetΓ := vpSetΓ_eval (O' := OO) (.snd (.snd (.snd (Expr.v4 (O := OO))))) (.some .v0) ρ₃ new rfl
          simp only [pair_eval, some_eval, hSetΓ]; rfl
      · simp [ρ₂, ρ₁, hfin, eval_ret, StateT.run_pure, Prod.map, ckaUHsEnc, Expr.eval, Expr.v2]
  · simp [ρ₁, hc, eval_ret, StateT.run_pure, Prod.map, ckaUHsEnc, Expr.eval, Expr.v0]

private theorem ckaRevealUC_eval [DecidableEq T] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (B Δcka : ℕ) (mo : Mode)
    {Γ'} (hE : Expr OO Γ' ckaUHsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' ckaVpTy) (ρ : Env Γ')
    (h : CKAUState T I K) (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (vp : VP (Option Γ) T RSt SS RS)
    (hh : hE.eval ρ = ckaUHsEnc h) (hp : pE.eval ρ = partyEnc P) (hvp : vpE.eval ρ = ckaVpEnc vp) :
    ((s5! hooksCKAUC B Δcka mo).reveal hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) ckaUHsEnc <$>
        ((hooksCKAU cka prng fs Δcka mo).reveal ctx P vp).run h := by
  dsimp only [hooksCKAUC, hooksCKAU]; rw [eval_bind_ret]
  rw [show (Expr.pair hE (.pair pE vpE)).eval ρ = (ckaUHsEnc h, partyEnc P, ckaVpEnc vp) by
    simp [Expr.eval, hh, hp, hvp]]
  set ρ₁ := Env.cons (t := .prod ckaUHsTy (.prod .bool ckaVpTy)) (ckaUHsEnc h, partyEnc P, ckaVpEnc vp) ρ
  rw [eval_caseOpt]
  rw [show (vpΓ (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.γ from rfl]
  rcases vp.γ with _ | γ
  · simp only [eval_bind, run_liftU_bind, map_bind]; rw [query_corr_eval _ ρ₁ P rfl]
    refine bind_congr fun γ? => ?_
    rcases γ? with _ | γ'
    · simp [ρ₁, ReductionDsl.Comp.eval, StateT.run_pure, Prod.map, ckaUHsEnc, Expr.eval, Expr.v0, Expr.v1]
    · simp only [eval_caseOpt, v0_eval_cons, eval_ret, StateT.run_pure, map_pure, Prod.map, Option.map_some, ckaUHsEnc]
      set ρ₂ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρ₁)
      have hReal := realPartyE_eval (O' := OO) (.snd (.snd .v2)) .v0 (vpRoot (.snd (.snd .v2)))
        (vpVS (.snd (.snd .v2))) (vpVR (.snd (.snd .v2))) ρ₂ vp rfl
      simp only [pair_eval, some_eval, hReal]; rfl
  · simp only [pure_bind, StateT.run_pure, map_pure, Prod.map, Option.map_some, ckaUHsEnc]
    set ρ₂ := Env.cons (t := .base CKASort.γ) γ ρ₁; change (ReductionDsl.Comp.ret _).eval ρ₂ = _
    have hReal := realPartyE_eval (O' := OO) (.snd (.snd .v1)) .v0 (vpRoot (.snd (.snd .v1)))
      (vpVS (.snd (.snd .v1))) (vpVR (.snd (.snd .v1))) ρ₂ vp rfl
    simp only [eval_ret, pair_eval, some_eval, hReal]; rfl

private theorem hooksCKAU_startRecv_rs [DecidableEq T] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode)
    {VROk : RS → Prop} (hInitR : ∀ k, VROk (fs.initReceiver k))
    (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party) (t : ℕ)
    (γv : Option Γ) (σ : RSt) (Tn : T) (h : CKAUState T I K) :
    ∀ res ∈ support (((hooksCKAU cka prng fs Δcka mo).startRecv ctx P t γv σ Tn).run h),
      ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → VROk rs := by
  intro ⟨ans, h'⟩ hmem γ' σ' rs hEq; subst hEq
  unfold hooksCKAU at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  rcases hCache : h.1.cache t with _ | ⟨Tc, Ik⟩ <;> simp only [hCache] at hmem
  · split_ifs at hmem <;> try (rcases γv with _ | γ)
    all_goals simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
      Option.some.injEq] at hmem
    all_goals first | (cases hmem.1; done) | (rcases hmem with ⟨⟨_, _, rfl⟩, _⟩; exact hInitR _)
  · by_cases hEq : Tc = Tn
    · simp only [hEq, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, Option.some.injEq] at hmem
      rcases hmem with ⟨⟨_, _, rfl⟩, _⟩; exact hInitR _
    · simp only [hEq, ↓reduceIte] at hmem
      split_ifs at hmem <;> try (rcases γv with _ | γ)
      all_goals simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
        Option.some.injEq] at hmem
      all_goals first | (cases hmem.1; done) | (rcases hmem with ⟨⟨_, _, rfl⟩, _⟩; exact hInitR _)

private theorem hooksCKAU_commit_vR [DecidableEq T] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode)
    (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (old new : VP (Option Γ) T RSt SS RS) (h : CKAUState T I K) :
    ∀ res ∈ support (((hooksCKAU cka prng fs Δcka mo).commit ctx P old new).run h),
      ∀ new', res.1 = some new' → new'.vR = new.vR := by
  intro ⟨ans, h'⟩ hmem new' hEq; subst hEq
  dsimp only [hooksCKAU] at hmem
  by_cases h1 : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
  · simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at hmem
    obtain ⟨_ | ⟨⟩, _, hmem⟩ := hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      cases hmem.1
    · dsimp only at hmem; by_cases h2 : mo.tH + Δcka ≤ new.tcur
      · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at hmem
        obtain ⟨_ | γ', _, hmem⟩ := hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          cases hmem.1
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩; rfl
      · simp only [h2, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq, Option.some.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; rfl

private theorem hooksCKAU_vrInv_of [DecidableEq T] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode)
    {VROk : ℕ → RS → Prop} (hMono : ∀ {m n rs}, m ≤ n → VROk m rs → VROk n rs)
    (hInit : ∀ k, VROk 0 (fs.initReceiver k))
    (hRecv : ∀ {k rs hdr e rs' i m}, VROk k rs → fs.receive rs hdr e = some (rs', i, m) → VROk (k + 1) rs') :
    HooksVRInv VROk (hooksCKAU cka prng fs Δcka mo) where
  mono hle hv := hMono hle hv
  startRecv_step ctx P t γ σ Tn h := hooksCKAU_startRecv_rs cka prng fs Δcka mo hInit ctx P t γ σ Tn h
  fsRecv_step _ _ _ rs hdr e _ _ res hVR hmem v' i' m' hEq := by
    rcases res with ⟨ans, h'⟩; dsimp only at hEq; subst hEq; dsimp only [hooksCKAU] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
    exact hRecv hVR hmem.1.symm
  commit_vR := hooksCKAU_commit_vR cka prng fs Δcka mo

private def initCKAURaw [SampleableType KR] [SampleableType KC]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (mo : Mode) (b : Bool) :
    CryptoGames.CKA.AdversaryComp Γ CCoins T I
      (EState (VP (Option Γ) T RSt SS RS) M (Header T × E) (CKAUState T I K)) :=
  (fun es => { g := es.g, h := (es.h, none), abort := es.abort }) <$> initCKARaw cka prng fs lam mo b

private theorem runCKAU_eq_bind_initCKAURaw
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep : ℕ) (mo : Mode) (b : Bool)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) :
    runCKAU cka prng fs lam Δcka qep mo b A =
      (do
        let es₀ ← initCKAURaw cka prng fs lam mo b
        let res ← (simulateQ (implE (hooksCKAU cka prng fs Δcka mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
            A).run es₀
        return some res) := by
  unfold runCKAU engRun initCKAURaw initCKARaw
  rw [show (initCKAU cka prng fs lam mo).run ({}, none) =
      ((initCKA cka prng fs lam mo).run {} >>= fun x => pure (x.1, (x.2, none))) from rfl]
  unfold initCKA
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, bind_map_left]
  refine bind_congr fun _ => ?_
  rcases mo.tL with _ | l
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, bind_map_left]; rfl
  · simp only [StateT.run_pure, pure_bind]; rfl

private theorem redCKAPrivUProg_eval_vr
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {VROkStep : ℕ → RS → Prop}
    (hOps : cuops! cka prng fs)
    (hVRHk : HooksVRInv VROkStep (hooksCKAU cka prng fs Δcka ⟨false, tL, t⟩))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : CryptoGames.SM.MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q) :
    (ckas! redCKAPrivUProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) () =
      redCKAPrivU cka prng fs lam Δcka qep tL t A := by
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hHk : HooksCAgrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      ckaUHsEnc (fun _ => True) (HBoundedPost := fun _ => True) (VROk := VROkStep B_q)
      (s5! hooksCKAUC B Δcka ⟨false, tL, t⟩) (hooksCKAU cka prng fs Δcka ⟨false, tL, t⟩) :=
    { hBounded_post := fun _ _ => trivial
      startSend_eval := fun hE ctxE pE tE γE σE rE ρ h ctx P _ hh _ hp =>
        ckaStartSendUC_eval cka prng fs hOps Δcka ⟨false, tL, t⟩ hE ctxE pE tE γE σE rE ρ h ctx P hh hp
      startSend_bounded := fun _ _ _ _ _ _ _ _ _ _ => trivial
      startRecv_eval := fun hE ctxE pE tE γE σE tnE ρ h ctx P _ hh _ _ =>
        ckaStartRecvUC_eval cka prng fs hOps B Δcka ⟨false, tL, t⟩ hE ctxE pE tE γE σE tnE ρ h ctx P hh
      startRecv_bounded := fun _ _ _ _ _ _ _ _ _ _ => trivial
      startRecv_vrOk := fun ctx P t' γ σ Tn h _ =>
        hooksCKAU_startRecv_rs cka prng fs Δcka ⟨false, tL, t⟩
          (fun k => hVRHk.mono (Nat.zero_le B_q) (hInitR k)) ctx P t' γ σ Tn h
      fsSend_eval := fun hE _ _ _ ssE hdrE mE _ ρ h _ _ _ hh _ _ => by
        simp [hooksCKAUC, hooksCKAU, ckaOps, hOps.hFsSend, hh, StateT.run_pure, Prod.map, Expr.eval]
      fsRecv_eval := fun hE _ _ _ rsE hdrE eE _ ρ h _ _ _ _ hVR hh _ _ _ => by
        simp only [hooksCKAUC, hooksCKAU, eval_ret, ckaOps, hOps.hFsRecv, hh, StateT.run_pure,
          map_pure, Prod.map, id_eq, Expr.eval]
        congr 2
        rcases hrc : fs.receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) with _ | ⟨rs', i, m⟩
        · rfl
        · simp [Nat.min_eq_left (hFsB _ _ _ _ _ _ hVR hrc)]
      fsRecv_bounded := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      commit_eval := fun hE ctxE pE oldE newE ρ h ctx P old new _ hh _ hp hold hnew =>
        ckaCommitUC_eval cka prng fs B Δcka ⟨false, tL, t⟩ hE ctxE pE oldE newE ρ h ctx P old new hh hp hold hnew
      reveal_eval := fun hE ctxE pE vpE ρ h ctx P vp _ hh _ hp hvp =>
        ckaRevealUC_eval cka prng fs B Δcka ⟨false, tL, t⟩ hE ctxE pE vpE ρ h ctx P vp hh hp hvp }
  have hBit : ∀ {Γ'} (ρ' : Env Γ'),
      (ReductionDsl.Comp.sample (O := OO) (I := II) CryptoGames.CKA.CKASamp.bit .unit).eval ρ' = sampleT Bool :=
    fun _ => by
      simp only [ReductionDsl.Comp.eval, ckaIface, ckaSamplers, sampleT]
      exact liftP_eq_liftM II (fun _ => rfl) ($ᵗ Bool)
  unfold redCKAPrivUProg CostedReduction.eval CostedReduction.impl redCKAPrivU
  dsimp only; rw [eval_bind, hBit, bind_assoc]
  refine bind_congr fun b => ?_
  have hInit := initCKAEStateC_eval
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (fsSend := fsSend) (fsReceive := fsReceive)
    (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
    cka prng fs hOps.hInitA hOps.hInitB hOps.hPrngInit hOps.hPrngUp hOps.hFsInitS hOps.hFsInitR
    hOps.hSampKR hOps.hSampKC ⟨false, tL, t⟩ (Expr.v0 (O := OO))
    (Env.cons (t := .bool) b (Env.cons (t := .unit) () .nil))
  have hEvalRetInitU : ∀ {Γ' : List (Ty S)}
      (es₀ : EState (VP (Option Γ) T RSt SS RS) M (Header T × E) (CKAState T I)) (ρ' : Env Γ'),
      (ReductionDsl.Comp.ret (O := OO) (I := II)
        (.pair .unit (.pair (esG .v0) (.pair (.pair (esH .v0) .none) (esAbort .v0))))).eval
          (Env.cons (esEnc ckaVpEnc ckaHsEnc es₀) ρ') =
        pure ((), esEnc ckaVpEnc ckaUHsEnc { g := es₀.g, h := (es₀.h, none), abort := es₀.abort }) :=
    fun _ _ => rfl
  rw [eval_bind, hInit, runCKAU_eq_bind_initCKAURaw]; unfold initCKAURaw
  simp only [bind_map_left, v0_eval_cons, hEvalRetInitU, ckaVpEnc_eq_vpTblEnc, bind_assoc, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support
    (initCKARaw cka prng fs lam ⟨false, tL, t⟩ b) fun es₀ hes₀ => ?_
  have ⟨hInv₀, hb₀⟩ := initCKARaw_inv cka prng fs lam ⟨false, tL, t⟩ b hqB hB1 hBB es₀ hes₀
  have hVR₀ := initCKARaw_vrInv (B := B_q) (qAdv := qAdv) cka prng fs lam ⟨false, tL, t⟩ b
    (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  let esU₀ : EState (VP (Option Γ) T RSt SS RS) M (Header T × E) (CKAUState T I K) :=
    { g := es₀.g, h := (es₀.h, none), abort := es₀.abort }
  have ⟨hSim, hSimInv⟩ := simulateQ_implEC_vr_eq hOps.hDefaultE (fun _ => rfl) ckaUHsEnc (fun _ => True)
    (hooksCKAUC B Δcka ⟨false, tL, t⟩) (hooksCKAU cka prng fs Δcka ⟨false, tL, t⟩)
    L B_q (2 + Δcka) qep fs.maxSkip hHk hVRHk
    (modeCfgEC OO ⟨false, tL, t⟩) (⟨false, tL, t⟩ : Mode).cfg
    (modeCfgEC_agrees ⟨false, tL, t⟩) hOps.heqT hOps.heqM hOps.heqE (⟨false, tL, t⟩ : Mode).policy
    (fun _ _ _ _ _ _ => trivial) hA' esU₀ trivial hInv₀ hVR₀
  rw [hSim, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es'⟩ hes' => ?_
  obtain ⟨_, hInv', hb'⟩ := hSimInv (b', es') hes'
  exact privOutC_eval ckaUHsEnc L (2 + Δcka) (⟨false, tL, t⟩ : Mode).policy
    (ReductionDsl.Comp.sample (I := II) CryptoGames.CKA.CKASamp.bit .unit) hBit
    (cGsB (esG .v0)) .v1 .v0
    (Env.cons (esEnc vpTblEnc ckaUHsEnc es') (Env.cons (t := .bool) b' .nil))
    b b' es' hInv'.toBoundedEngine.leaks_le (hb'.trans hb₀) rfl rfl

end DslEval

section AtomicSwap

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [Zero Pt] in
theorem redCKAPrivUProg_eval_atomic (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (i : ℕ)
    (A : SchemeAdversary (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (ℕ × LibsignalCiphertextWithSalt32))
    (hqA : CryptoGames.SM.MakesAtMostQueries A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    ((redCKAPrivUProg (q + 1) B0 1 qep maxForwardJumps tL i :
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        _ _ .unit .unit .bool .bool).eval (fun _ => A) ()) =
      redCKAPrivU (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
        lam 1 qep tL i A := by
  intro B0
  have hInit := RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps
  exact redCKAPrivUProg_eval_vr
    (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) (q + 1) B0 q 1 qep tL i
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (hooksCKAU_vrInv_of _ _ _ 1 ⟨false, tL, i⟩ (fun h hv => hv.mono h) hInit
      (fun hVR hrec => (fsAtomicB_receive_rsReach C ℓ encT idOf B0 _ hVR hrec).2))
    hInit (fun _ _ _ _ _ _ hVR hrec => (fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrec).1)
    le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) A q hqA le_rfl

omit [Zero Pt] [SampleableType Pt] in
theorem runCKAU_fsAtomicB_eq_lFS
    {KC Γ CCoins I KR RSt : Type} [DecidableEq I]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : I) (B0 B_q Δcka qep : ℕ) (mo : Mode) (b : Bool)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : SchemeAdversary Γ Pt RSt
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) CCoins (ℕ × LibsignalCiphertextWithSalt32))
    (qAdv : ℕ) (hA : CryptoGames.SM.MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk (fun m => atomicShortPubB m.1) A) :
    runCKAU cka prng (fsAtomicB C ℓ encT idOf B0) lam Δcka qep mo b A =
      runCKAU cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep mo b A := by
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec
        (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256)))
        (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  rw [runCKAU_eq_bind_initCKAURaw, runCKAU_eq_bind_initCKAURaw]; unfold initCKAURaw
  rw [show initCKARaw cka prng (fsAtomicB C ℓ encT idOf B0) lam mo b =
      initCKARaw cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo b by
        unfold initCKARaw fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl,
    bind_map_left, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun es₀ hes₀ => ?_
  have ⟨hInv₀, _⟩ := initCKARaw_inv cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo b hqB le_rfl
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) es₀ hes₀
  have hInit := RSReachB.init
    ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps
  have hVRHk : HooksVRInv (RSReachB maxForwardJumps)
      (hooksCKAU cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka mo) :=
    hooksCKAU_vrInv_of _ _ _ Δcka mo (fun h hv => hv.mono h) hInit
      (fun hVR hrec => (RSReachB.receive_fromAEADPRG
        ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps _ hVR hrec).2)
  have hVR₀ := initCKARaw_vrInv (B := B_q) (qAdv := qAdv) cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam mo b
    (fun k => hVRHk.mono (Nat.zero_le _) (hInit k)) es₀ hes₀
  have hAgree : HooksLocalFsAgree ℓ B0
      (hooksCKAU cka prng (fsAtomicB C ℓ encT idOf B0) Δcka mo)
      (hooksCKAU cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka mo) :=
    { startSend_eq := by unfold hooksCKAU fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
      startRecv_eq := by unfold hooksCKAU fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
      fsSend_eq := fun _ _ _ ss hdr m _ hm => by dsimp only [hooksCKAU]; rw [fsAtomicB_send_eq C ℓ encT idOf B0 ss hdr m hm]
      fsRecv_eq := fun _ _ _ rs hdr e _ hlen => by dsimp only [hooksCKAU]; rw [fsAtomicB_receive_eq C ℓ encT idOf B0 rs hdr e hlen]
      commit_eq := by unfold hooksCKAU; rfl
      reveal_eq := by unfold hooksCKAU; rfl }
  let esU₀ : EState (VP (Option Γ) Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
      (CKAUState Pt I (BitVec 256)) :=
    { g := es₀.g, h := (es₀.h, none), abort := es₀.abort }
  change (simulateQ (implE _ (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy) A).run esU₀ >>= _ =
    (simulateQ (implE _ (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy) A).run esU₀ >>= _
  rw [simulateQ_implE_localFs_eq hAgree hVRHk hB0 hA' hSendOk esU₀ hInv₀ hVR₀]

end AtomicSwap

end Computational.Proofs.SessionCostedFig8.RedCKAPrivUBridge
