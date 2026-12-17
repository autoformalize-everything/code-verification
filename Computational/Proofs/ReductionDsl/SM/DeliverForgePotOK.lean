/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.SM.RedFSPotOK
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks -- proof-setup: allow-public-import

/-!
# Potential-Based Query Bounds for `DeliverForge` (`deliverForgeEC`, `implECDF`)

Provides unified `EngineCombSpec` step bounds for `deliverForgeEC` and `implECDF`, plus the
`hooksFSC` instantiation.
-/

namespace Computational.Proofs.ReductionDsl.SM.DeliverForgePotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Iface Env Expr Comp isGameQuery)
open _root_.CryptoGames.CKA (ckaSig ckaOps ckaSMQDF ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps)
open _root_.CryptoGames.SM (orE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC Policy vpTblTy esTy esAbort deliverForgeEC implECDF eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction (Header Mode fsEsTy hooksFSC)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum
   esPairInv combPot EngineCombSpec hPot_of_comb
   vRecvInjectTail_comb_potOKInv implEC_comb_potOKInv)
open Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks (fsEsInv fsPot PotOKInvFS)
open Computational.Proofs.ReductionDsl.SM.RedFSPotOK (hooksFSC_combSpec)

section GenericDFPotOK

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

variable
  {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {H : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}

local notation "vpTbl" => @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT

theorem deliverForgeEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L Δ qep : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod hdrCtTy hdrCtTy)))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((deliverForgeEC H L Δ qep cfg esE argE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold deliverForgeEC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv)
      (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := by
    simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  refine potInv_caseOpt
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv)
      (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun r1 _ => potInv_ite
      (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v1] using hInv)
        (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
      (fun _ => vRecvInjectTail_comb_potOKInv hH L (.fst (Expr.v1 (O := OO_cka))) (.fst (.snd .v1))
        (.snd (.snd (.snd .v1))) (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m
        (by simpa [Expr.eval, Expr.v1] using hInv) (by simpa [Expr.eval, Expr.v1] using hab)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)))

theorem implECDF_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L Δ qep maxSkip : ℕ)
    (cfg : ConfigEC OO_cka) (π : Policy) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (qE : Expr OO_cka Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((implECDF H L Δ qep maxSkip cfg π esE qE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold implECDF; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      (implEC_comb_potOKInv hH L Δ qep maxSkip cfg π (.fst (Expr.v1 (O := OO_cka))) .v0 _ m
        (by simpa [Expr.eval, Expr.v1] using hInv))
      (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      (deliverForgeEC_comb_potOKInv hH L Δ qep cfg (.fst (Expr.v1 (O := OO_cka))) .v0 _ m
        (by simpa [Expr.eval, Expr.v1] using hInv))
      (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))

end GenericDFPotOK

section DeliverForgeFsPotOK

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

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "esTyFS" => fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "P_fs" => isGameQuery (G := CryptoGames.FSAEAD.spec SS RS (Header T) M E)

theorem deliverForgeEC_hooksFSC_potOKInv (L B Δcka qep : ℕ) (mo : Mode) (j : ℕ) (cfg : ConfigEC OO)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (argE : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy)))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((deliverForgeEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L (2 + Δcka) qep cfg esE argE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  hPot_of_comb (deliverForgeEC_comb_potOKInv (hooksFSC_combSpec L B Δcka mo j) L (2 + Δcka) qep cfg esE argE ρ m hInv)

end DeliverForgeFsPotOK

end

end Computational.Proofs.ReductionDsl.SM.DeliverForgePotOK
