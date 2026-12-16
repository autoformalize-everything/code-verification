/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.EnginePotOK
import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
import Computational.Proofs.ReductionDsl.Notation

set_option autoImplicit false

public section

open OracleSpec OracleComp

namespace CryptoGames.SM.Construction

open ReductionDsl
open scoped Computational.Proofs.ReductionDsl.Notation
open CryptoGames.CKA
open CryptoGames.PRFPRNG
open CryptoGames.SM.Engine
open Computational.Proofs.CryptoGames.SM.Theorem8.EnginePotOK

section HooksPRNGBucketCDF

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "Spb" => prngSig KC Γ CCoins T I KR RSt K SS RS M E

variable
  {ckaInitA : KC → Γ}
  {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt}
  {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS}
  {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool}
  {eqI : I → I → Bool}
  {eqM : M → M → Bool}
  {eqE : E → E → Bool}
  {lam : I}
  {defaultE : E}
  {sampKR : ProbComp KR}
  {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I}
  {sampK : ProbComp K}

local notation "OOpb" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "IIpb" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "hdrTyPb" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTyPb" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTyPb" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbHsTyPb" => @prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbVpTyPb" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbEsTyPb" => @prngBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbRedEsTyPb" => @prngBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E

section PbPotOK

open Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
open CryptoGames.SM
  (partyDec_partyEnc pGet orE isSomeE orE_eval)

local notation "P_prng" => isGameQuery (G := CryptoGames.PRFPRNG.spec RSt I K)

private abbrev pbPot (mo : Mode) (es : (Ty.denote pbEsTyPb)) : ℕ :=
  esPot (hsTy := pbHsTyPb) mo es

private theorem rootPRNGBucketHybridC_potOKS (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ' : List (Ty Spb)}
    (hE : Expr OOpb Γ' pbHsTyPb) (tE : Expr OOpb Γ' .nat) (plE : Expr OOpb Γ' .bool)
    (ikE : Expr OOpb Γ' (.base .i)) (σvE : Expr OOpb Γ' (.opt (.base .sig)))
    (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r)
      ((rootPRNGBucketHybridC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket tL par t hE tE plE ikE σvE).eval ρ)
      ((if decide (tE.eval ρ ≤ t) then 2 else 0) + r) := by
  unfold rootPRNGBucketHybridC; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => ?_) (fun hle => ?_)
  · exact potSPrng_comp_const _ _ r _ (fun _ => Nat.le_refl r) (by simp [Comp.queries])
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hle
    have hleTrue : decide (tE.eval ρ ≤ t) = true :=
      decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false hle))
    exact potSPrng_comp_const _ _ r _ (fun _ => Nat.le_refl r)
      (by simp [prngProcessCorrC, Comp.queries, hleTrue])

private theorem prngBucketStartSendC_potOKS (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ' : List (Ty Spb)}
    (hE : Expr OOpb Γ' pbHsTyPb) (ctxE : Expr OOpb Γ' (cGsTy pbVpTyPb))
    (pE : Expr OOpb Γ' .bool) (tE : Expr OOpb Γ' .nat) (γE : Expr OOpb Γ' (.base .γ))
    (σvE : Expr OOpb Γ' (.opt (.base .sig))) (rE : Expr OOpb Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r)
      ((prngBucketStartSendC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket tL par t hE ctxE pE tE γE σvE rE).eval ρ)
      ((if decide (tE.eval ρ ≤ t) then 2 else 0) + r) := by
  unfold prngBucketStartSendC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ ((if decide (tE.eval ρ ≤ t) then 2 else 0) + r)
      ((if decide (tE.eval ρ ≤ t) then 2 else 0) + r)
      (fun _ => Nat.le_refl _) (by simp [Comp.queries])) (fun coins => ?_)
  rw [eval_bind]
  refine PotOKSPrng.bindPot ?_ (fun _ =>
    potSPrng_caseOpt (fun _ => potSPrng_ret (Nat.le_refl r))
      (fun _ _ => potSPrng_ret (Nat.le_refl r)))
  simpa only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] using
    rootPRNGBucketHybridC_potOKS (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L Δbucket tL par t
      _ (.fst (.snd (.snd .v1)))
      (postLeakBucketE tL (.fst (.snd .v1)))
      (.snd (.snd (Expr.op (O := OOpb) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
      (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.cons coins (.cons (hE.eval ρ, ctxE.eval ρ, tE.eval ρ, γE.eval ρ, σvE.eval ρ, rE.eval ρ) ρ)) r

private theorem prngBucketStartRecvC_potOKS (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ' : List (Ty Spb)}
    (hE : Expr OOpb Γ' pbHsTyPb) (ctxE : Expr OOpb Γ' (cGsTy pbVpTyPb))
    (pE : Expr OOpb Γ' .bool) (tE : Expr OOpb Γ' .nat) (γE : Expr OOpb Γ' (.base .γ))
    (σvE : Expr OOpb Γ' (.opt (.base .sig))) (tnE : Expr OOpb Γ' (.base .t))
    (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r)
      ((prngBucketStartRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket qep tL par t hE ctxE pE tE γE σvE tnE).eval ρ)
      ((if decide (tE.eval ρ = t) then 1 else 0) + r) := by
  unfold prngBucketStartRecvC; rw [eval_bind_ret]
  refine potSPrng_caseOpt (fun _ => ?_) (fun _ _ => potSPrng_ret (by omega))
  refine potSPrng_ite (fun _ => ?_) (fun _ => potSPrng_ret (by omega))
  refine potSPrng_ite (fun _ => potSPrng_ret (by omega)) (fun _ => ?_)
  refine potSPrng_ite
    (fun _ => potSPrng_comp_const _ _ r _ (fun _ => Nat.le_refl r) (by simp [Comp.queries]))
    (fun _ => ?_)
  refine potSPrng_ite (fun hEq => ?_)
    (fun _ => potSPrng_comp_const _ _ r _ (fun _ => Nat.le_refl r) (by simp [Comp.queries]))
  have hEq' : decide (tE.eval ρ = t) = true := by
    simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hEq
  exact potSPrng_comp_const _ _ r _ (fun _ => Nat.le_refl r) (by simp [Comp.queries, hEq'])

private theorem prngBucketStartRecvSplitC_potOKS (L Δbucket qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t : ℕ) {Γ' : List (Ty Spb)}
    (hE : Expr OOpb Γ' pbHsTyPb) (ctxE : Expr OOpb Γ' (cGsTy pbVpTyPb))
    (pE : Expr OOpb Γ' .bool) (tE : Expr OOpb Γ' .nat) (γE : Expr OOpb Γ' (.base .γ))
    (σvE : Expr OOpb Γ' (.opt (.base .sig))) (tnE : Expr OOpb Γ' (.base .t))
    (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r)
      ((prngBucketStartRecvSplitC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket qep tL par gMain t hE ctxE pE tE γE σvE tnE).eval ρ)
      ((if decide (tE.eval ρ = t) then 1 else 0) + r) := by
  cases gMain
  · exact prngBucketStartRecvC_potOKS L Δbucket qep tL par t hE ctxE pE tE γE σvE tnE ρ r
  · exact potSPrng_comp_const _ _ r _ (fun _ => Nat.le_refl r)
      (by simp [prngBucketStartRecvSplitC, prngBucketStartRecvMainC_queries])

private theorem hooksPRNGBucketSplitPaperC_potOK (L B Δbucket qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t : ℕ) :
    HooksPotOK (Mode.mk true tL t)
      (hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t) where
  startSend_pot hE ctxE pE tE γE σvE rE ρ r :=
    prngBucketStartSendC_potOKS L Δbucket tL par t hE ctxE pE tE γE σvE rE ρ r
  startRecv_pot hE ctxE pE tE γE σvE tnE ρ r :=
    prngBucketStartRecvSplitC_potOKS L Δbucket qep tL par gMain t hE ctxE pE tE γE σvE tnE ρ r
  fsSend_pot _ _ _ _ _ _ _ _ _ r := potSPrng_ret (Nat.le_refl r)
  fsRecv_pot _ _ _ _ _ _ _ _ _ r := potSPrng_ret (Nat.le_refl r)
  commit_pot _ _ _ _ _ _ _ := potSPrng_ret (by simp [Expr.eval])

private theorem initPRNGBucketHybridEStateC_potOKS (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ' : List (Ty Spb)} (bE : Expr OOpb Γ' .bool) (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun es => m + pbPot (Mode.mk true tL t) es)
      ((initPRNGBucketHybridEStateC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket tL par t bE).eval ρ) (m + 3) := by
  unfold initPRNGBucketHybridEStateC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ (m + 3) (m + 3) (fun _ => Nat.le_refl _) (by simp [Comp.queries]))
    (fun _ => ?_)
  rw [eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ (m + 1) (m + 3) (fun _ => Nat.le_refl _)
      (by simp [rootPRNGBucketHybridC_queries]; omega)) (fun _ => ?_)
  refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [pbPot, esPot, esMk, Expr.eval]))
    (fun _ _ => potSPrng_ret ?_)
  simp only [pbPot, esPot, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk, Expr.eval,
    Bool.false_eq_true, ↓reduceIte]
  have hB : prngReady (Mode.mk true tL t) Party.B 0 = 0 := by simp [prngReady, Party.sendsIn]
  simp only [prngVpReady, partyDec_partyEnc, hB, Nat.add_zero]
  exact Nat.add_le_add_left (prngReady_le_one (Mode.mk true tL t) _ _) m

private theorem pb_handle_potOKS_gen (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t : ℕ)
    (corrGuard : ∀ {Γ'}, Expr OOpb Γ' (cGsTy pbVpTyPb) → Expr OOpb Γ' .bool → Expr OOpb Γ' .bool)
    (revealC : ∀ {Γ'}, Expr OOpb Γ' pbHsTyPb → Expr OOpb Γ' (cGsTy pbVpTyPb) →
      Expr OOpb Γ' .bool → Expr OOpb Γ' pbVpTyPb → Comp OOpb IIpb Γ' (.prod (.opt psTyPb) pbHsTyPb))
    (hRevQ : ∀ {Γ'} hE ctxE pE vpE,
      (revealC (Γ' := Γ') hE ctxE pE vpE).queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (winInj : ∀ {Γ'}, Expr OOpb Γ' pbEsTyPb → Expr OOpb Γ' (.opt .nat) →
      Expr OOpb Γ' (.prod .bool hdrCtTyPb) → Expr OOpb Γ' pbEsTyPb → Expr OOpb Γ' (.opt .nat))
    (winDF : ∀ {Γ'}, Expr OOpb Γ' pbEsTyPb → Expr OOpb Γ' (.opt .nat) →
      Expr OOpb Γ' (.prod .bool (.prod hdrCtTyPb hdrCtTyPb)) → Expr OOpb Γ' pbEsTyPb →
      Expr OOpb Γ' (.opt .nat))
    (m : ℕ)
    (qv : (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q.denote)
    (sv : (Ty.denote pbRedEsTyPb)) :
    let hk := hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t
    let hComp : Comp OOpb IIpb [pbRedEsTyPb, (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q]
        (.prod (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).R pbRedEsTyPb) :=
      rdsl [st, q] do
        (es0, winEp0, q0) ← return (st.1, st.2, q)
        match q0 with
        | .inl qBase =>
          match qBase with
          | .inl (.inl (.inl (.inl x))) =>
            (p0, m0, r0) ← return x
            if orE (esAbort es0) (cGsWin (esG es0)) then
              return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
            else
              match cEpMgmtE (raw (2 + Δcka)) (raw qep) (esG es0) p0 (isSomeE r0) with
              | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
              | some s1 =>
                (res, h') ← vSendC (raw hk) (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
                match res with
                | none =>
                  return (.inl (inl (inl (inl (inl none)))), (esMk (esG es0) h' true, winEp0))
                | some (st', ct) =>
                  let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
                  let g' := cRecordE (raw L) (raw (2 + Δcka)) s1 p0 st' recE false
                  return (.inl (inl (inl (inl (inl (some ct))))),
                    (esMk g' h' (esAbort es0), winEp0))
          | .inl (.inl (.inl (.inr _))) =>
            return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
          | .inl (.inl (.inr x)) =>
            (out, es') ← deliverEC (raw hk) L maxSkip (raw (bucketParPaperAuthCfgEC Δbucket tL par)) es0 x
            return (.inl (inl (inl (inr out))), (es', winEp0))
          | .inl (.inr x) =>
            (out, es') ← injectEC (raw hk) L (raw (2 + Δcka)) qep
              (raw (bucketParPaperAuthCfgEC Δbucket tL par)) es0 x
            return (.inl (inl (inr out)), (es', winInj es0 winEp0 x es'))
          | .inr p0 =>
            let s0 := esG es0
            if orE (esAbort es0) (orE (cGsWin s0) (!(corrGuard s0 p0))) then
              return (.inl (inr none), (es0, winEp0))
            else
              let s1 := cAfterCorrE (raw L) s0 p0
              (res, h') ← revealC (esH es0) s0 p0 (pGet (cGsSt s0) p0)
              match res with
              | none => return (.inl (inr none), (esMk s0 h' true, winEp0))
              | some stOut => return (.inl (inr (some stOut)), (esMk s1 h' (esAbort es0), winEp0))
        | .inr x =>
          (out, es') ← deliverForgeEC (raw hk) L (raw (2 + Δcka)) qep
            (raw (bucketParPaperAuthCfgEC Δbucket tL par)) es0 x
          return (.inr out, (es', winDF es0 winEp0 x es'))
    PotOKSPrng P_prng (fun x => m + pbPot (Mode.mk true tL t) x.2.1)
      (hComp.eval (.cons sv (.cons qv .nil))) (1 + m + pbPot (Mode.mk true tL t) sv.1) := by
  intro hk hComp
  have hHk := hooksPRNGBucketSplitPaperC_potOK (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t
  dsimp only [hComp]; rw [eval_bind_ret]
  refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
  · refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
      · refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
        · refine potSPrng_caseSum (fun x _ => ?_) (fun _ _ => ?_)
          · rw [eval_bind_ret]
            refine potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v6]))
              (fun hNotAbWin => ?_)
            have hab : sv.1.2.2 = false := by
              simp [orE_eval, esAbort, Expr.eval, Expr.v0, Expr.v6] at hNotAbWin; exact hNotAbWin.1
            refine potSPrng_caseOpt
              (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v6]))
              (fun s1 hs1 => ?_)
            rw [eval_bind]
            have hs1_st : s1.1 = sv.1.1.1 := by
              have hs1' := cEpMgmtE_some_st_prng (2 + Δcka) qep (esG (.fst .v6))
                (.fst .v0) (isSomeE (.snd (.snd .v0))) _ hs1
              simpa [esG, Expr.eval, Expr.v0, Expr.v6, Env.get_cons_zero, Env.get_cons_succ] using hs1'
            set p0 := x.1
            set m_other := prngOtherPot (Mode.mk true tL t) s1.1 p0
            have hSum : m_other + prngVpReady (Mode.mk true tL t) (if p0 then s1.1.2 else s1.1.1) =
                pbPot (Mode.mk true tL t) sv.1 := by
              rw [prngOtherPot_add_pGet, hs1_st]; simp [pbPot, esPot, hab]
            refine ⟨fun {_} k hk' => (PotOKSPrng.bindPot
              (vSendC_potOKS hHk _ _ _ _ _ _ _ _ m m_other) (fun _ => ?_)).run k hk' |>.mono ?_⟩
            swap
            · dsimp only [p0] at hSum
              simp only [pGet_eval_st_prng, cGsSt, Expr.eval, Expr.v0, Expr.v1,
                Env.get_cons_zero, Env.get_cons_succ]
              exact Nat.le_of_eq (by rw [← hSum]; ac_rfl)
            refine potSPrng_caseOpt (fun hNone => ?_) (fun stCt hSome => ?_)
            · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
              exact potSPrng_ret (by simp [vSendPost, hNone, pbPot, esPot, esMk, Expr.eval])
            · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
              refine potSPrng_ret ?_
              simp only [vSendPost, hSome, pbPot, esPot, esMk, esAbort, cRecordE_st_prng,
                Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ,
                hab, Bool.false_eq_true, ↓reduceIte]
              have hEq := prngPot_pSet_eq (Mode.mk true tL t) s1.1 p0 stCt.1; dsimp only at hEq
              change m + (let st' := if p0 then (s1.1.1, stCt.1) else (stCt.1, s1.1.2);
                  prngVpReady (Mode.mk true tL t) st'.1 + prngVpReady (Mode.mk true tL t) st'.2) ≤
                m + m_other + prngVpReady (Mode.mk true tL t) stCt.1
              rw [hEq]; omega
          · exact potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v5])
        · rw [eval_bind]
          exact PotOKSPrng.bindPot (deliverEC_potOKS hHk L maxSkip _ (.fst (Expr.v4 (O := OOpb))) .v0 _ m)
            (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))
      · rw [eval_bind]
        exact PotOKSPrng.bindPot (injectEC_potOKS hHk L (2 + Δcka) qep _ (.fst (Expr.v3 (O := OOpb))) .v0 _ m)
          (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))
    · refine potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v2])) (fun _ => ?_)
      rw [eval_bind]
      refine PotOKSPrng.bindPot
        (potSPrng_comp_const _ _ (m + pbPot (Mode.mk true tL t) sv.1) (1 + m + pbPot (Mode.mk true tL t) sv.1)
          (fun _ => Nat.le_refl _)
          (Nat.le_trans (Nat.add_le_add_right (hRevQ _ _ _ _) _) (by omega))) (fun _ => ?_)
      exact potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [pbPot, esPot, esMk, Expr.eval]))
        (fun _ _ => potSPrng_ret (by
          simp [pbPot, esPot, esMk, esAbort, esG, cAfterCorrE_st_prng, Expr.eval, Expr.v0, Expr.v4]))
  · rw [eval_bind]
    exact PotOKSPrng.bindPot (deliverForgeEC_potOKS hHk L (2 + Δcka) qep _ (.fst (Expr.v1 (O := OOpb))) .v0 _ m)
      (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))

private theorem pb_makesAtMostQueries_gen (L Δbucket q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (P : CostedReduction OOpb IIpb
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hA : DeliverForge.MakesAtMostQueriesDF A q)
    (hσ : P.σ = pbRedEsTyPb)
    (hTot : P.totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2)
    (hInit : hσ ▸ P.init = (rdsl [_] do
      es ← initPRNGBucketHybridEStateC L Δbucket tL par t false
      return ((), (es, none))))
    (hHandle : ∀ m qv sv,
      PotOKSPrng P_prng (fun x => m + pbPot (Mode.mk true tL t) x.2.1)
        ((hσ ▸ P.handle).eval (.cons sv (.cons qv .nil))) (1 + m + pbPot (Mode.mk true tL t) sv.1))
    (hFin : P.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (P.eval (fun _ => A) ()).IsQueryBoundP (· matches .inr _) (min (2 + 2 * q) (q + 3)) := by
  rcases P with ⟨σ, init, handle, finish⟩; dsimp only at hσ; subst hσ
  dsimp only at hInit hHandle hFin
  refine costedReduction_makesAtMostQueries_prng _ (fun st : Ty.denote pbRedEsTyPb => pbPot (Mode.mk true tL t) st.1)
    q A (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl])) hTot ?_ hHandle hFin
  rw [hInit]; dsimp only; rw [eval_bind]
  exact PotOKSPrng.bindPot (initPRNGBucketHybridEStateC_potOKS L Δbucket tL par t (.bool false) _ q)
    (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))

end PbPotOK

/-- Combined syntactic + potential PRF-PRNG query bound `min (2 + 2 * q) (q + 3)` for
`redPRNGAuthDFPaperBucketSplitProg` (`gMain : Bool`). -/
theorem redPRNGAuthDFPaperBucketSplitProg_makesAtMostQueries_impl
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 q : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hA : DeliverForge.MakesAtMostQueriesDF A q) :
    (((redPRNGAuthDFPaperBucketSplitProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L B Δcka qep maxSkip tL par gMain t0).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (q + 3)) :=
  pb_makesAtMostQueries_gen L (3 + Δcka) q tL par t0 _ A hA rfl
    (redPRNGAuthDFPaperBucketSplitProgGen_totalQueries L B Δcka (3 + Δcka) qep maxSkip tL par gMain t0 q)
    rfl
    (fun m qv sv => pb_handle_potOKS_gen L B Δcka (3 + Δcka) qep maxSkip tL par gMain t0
      (fun s0 p0 => cCorrAllowedPaperE L s0 p0) (prngBucketRevealSplitC tL par gMain)
      (fun _ _ _ _ => by
        cases gMain
        · simp [prngBucketRevealSplitC, prngBucketRevealForgedHdrC_queries]
        · simp [prngBucketRevealSplitC, prngBucketRevealC_queries])
      (fun es0 winEp0 x es' =>
        .ite (.and (.and (.not (cGsWin (esG es0))) (cGsWin (esG es')))
          (CryptoGames.SM.orE (.bool gMain) (.and (.eqN (.fst (.fst (.snd x)))
            (.add (vpTcurNat (CryptoGames.SM.pGet (cGsSt (esG es0)) (.fst x))) (.nat 1)))
            (.not (isHonestHdrPRNGBucketE (esH es0) (.fst (.snd x)))))))
          (.some (.fst (.fst (.snd x)))) winEp0)
      (fun es0 winEp0 x es' =>
        .ite (.and (.and (.not (cGsWin (esG es0))) (cGsWin (esG es'))) (.bool gMain))
          (.some (.fst (.fst (.snd (.snd x))))) winEp0)
      m qv sv)
    (by simp [redPRNGAuthDFPaperBucketSplitProg, redPRNGAuthDFPaperBucketSplitProgGen, Comp.queries])

/-- Combined syntactic + potential PRF-PRNG query bound `min (2 + 2 * q) (q + 3)` for
`redPRNGAuthDFBucketHybridProg`. -/
theorem redPRNGAuthDFBucketHybridProg_makesAtMostQueries_impl
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) (t q : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hA : DeliverForge.MakesAtMostQueriesDF A q) :
    (((redPRNGAuthDFBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L B Δcka qep maxSkip tL par t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (q + 3)) :=
  pb_makesAtMostQueries_gen L (3 + Δcka) q tL par t _ A hA rfl
    (redPRNGAuthDFBucketHybridProg_totalQueries L B Δcka qep maxSkip tL par t q)
    rfl
    (fun m qv sv => pb_handle_potOKS_gen L B Δcka (3 + Δcka) qep maxSkip tL par false t
      (fun s0 p0 => cCorrAllowedE L s0 p0) (prngBucketRevealC tL)
      (fun _ _ _ _ => by simp [prngBucketRevealC_queries])
      (fun es0 winEp0 x es' =>
        .ite (.and (.not (cGsWin (esG es0))) (cGsWin (esG es'))) (.some (.fst (.fst (.snd x)))) winEp0)
      (fun es0 winEp0 x es' =>
        .ite (.and (.not (cGsWin (esG es0))) (cGsWin (esG es'))) (.some (.fst (.fst (.snd (.snd x))))) winEp0)
      m qv sv)
    (by simp [redPRNGAuthDFBucketHybridProg, redPRNGAuthDFBucketHybridProgGen, Comp.queries])

/-- Combined syntactic + potential PRF-PRNG query bound `min (2 + 2 * q) (q + 3)` for
`redPRNGAuthDFPaperBucketHybridProg`. -/
theorem redPRNGAuthDFPaperBucketHybridProg_makesAtMostQueries_impl
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) (t q : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hA : DeliverForge.MakesAtMostQueriesDF A q) :
    (((redPRNGAuthDFPaperBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L B Δcka qep maxSkip tL par t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (q + 3)) :=
  pb_makesAtMostQueries_gen L (3 + Δcka) q tL par t _ A hA rfl
    (redPRNGAuthDFPaperBucketHybridProg_totalQueries L B Δcka qep maxSkip tL par t q)
    rfl
    (fun m qv sv => pb_handle_potOKS_gen L B Δcka (3 + Δcka) qep maxSkip tL par false t
      (fun s0 p0 => cCorrAllowedPaperE L s0 p0) (prngBucketRevealC tL)
      (fun _ _ _ _ => by simp [prngBucketRevealC_queries])
      (fun es0 winEp0 x es' =>
        .ite (.and (.not (cGsWin (esG es0))) (cGsWin (esG es'))) (.some (.fst (.fst (.snd x)))) winEp0)
      (fun es0 winEp0 x es' =>
        .ite (.and (.not (cGsWin (esG es0))) (cGsWin (esG es'))) (.some (.fst (.fst (.snd (.snd x))))) winEp0)
      m qv sv)
    (by simp [redPRNGAuthDFPaperBucketHybridProg, redPRNGAuthDFPaperBucketHybridProgGen, Comp.queries])

end HooksPRNGBucketCDF

end CryptoGames.SM.Construction
