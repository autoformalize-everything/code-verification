/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.DeliverForgePotOK
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA -- proof-setup: allow-public-import

/-!
# Potential-Based PRF-PRNG Query Bound for `redPRNGAuthDFProg`

Proves the `min (2 + 2 * q) (q + 3)` PRF-PRNG query bound for `redPRNGAuthDFProg` via
`DeliverForgePotOK.implECDF_comb_potOKInv`.
-/

namespace Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNGPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp)
open _root_.CryptoGames.PRFPRNG (prngOps)
open _root_.CryptoGames.SM.Engine (modeCfgEC eval_bind)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode redPRNGAuthDFProg redPRNGAuthDFProg_totalQueries)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine (vpPot_of_comb)
open Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
  (prngPot PotOKSPrng potSPrng_ret hooksPRNGC_spec initPRNGEStateC_potOKS
   costedReduction_makesAtMostQueries_prng)
open Computational.Proofs.ReductionDsl.SM.DeliverForgePotOK (implECDF_comb_potOKInv)

section DFPrngPotOK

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

theorem redPRNGAuthDFProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : A.IsQueryBoundP (· matches .inr _) q) :
    (((redPRNGAuthDFProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (q + 3)) := by
  let OO := prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
  refine costedReduction_makesAtMostQueries_prng _ (prngPot ⟨true, tL, t⟩) q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redPRNGAuthDFProg_totalQueries L B Δcka qep maxSkip tL t q) ?_
    (fun m qv sv => ⟨(vpPot_of_comb (implECDF_comb_potOKInv (hooksPRNGC_spec B ⟨true, tL, t⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, tL, t⟩) (⟨true, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m ⟨trivial, trivial⟩)).toPotOK⟩)
    (by simp [redPRNGAuthDFProg, Comp.queries])
  dsimp only [redPRNGAuthDFProg]; rw [eval_bind]
  exact PotOKSPrng.bindPot (initPRNGEStateC_potOKS ⟨true, tL, t⟩ (.bool false) _ q)
    (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))

end DFPrngPotOK

end

end Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNGPotOK
