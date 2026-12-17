/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.PqxdhSimBranches -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M2Interfaces -- proof-setup: allow-public-import

/-!
# 14-Branch ReductionDsl Simulator for One-Key Real PQXDH

Assembles the 14 per-branch `ReductionDsl` handlers from `PqxdhSimBranches.lean` into a unified
query dispatcher (`pqxdh1KeyRealStepC`) with its fuel-clamped and standalone sub-step variants.
Proves zero target queries, linear step-cost bounds, and `Comp.eval` equivalence with
`SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P` to instantiate `PqxdhSimIface`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.PqxdhSim

open Classical
open OracleSpec OracleComp

open ReductionDsl (Ty Ops Samplers Var Expr Comp Iface Env UniformSamplerTag bits)
open CryptoVerification.E2E.Costed (E2EUnifBase E2EPureOp E2ECryptoOp e2eSig e2eSamplers
  e2ePureOps e2eCryptoOps e2eOps PB PU32 FinT drKeyT bundleT bundleOfV hdrT hdrOfV
  sidT sidOfV keyIndQT keyIndQenc keyIndRT keyIndRenc)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCryptoOp
  bundleOfV_bundleV hdrOfV_hdrV sidOfV_sidV)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (exprCostUB compCostUB compQueriesUB
  exprCost_le_costUB compCost_le_costUB compQueries_le_queriesUB)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext v env_get_zero env_get_succ
  eLet eCaseOpt eCaseSum eFind eAny eMap bindV letV caseOptV findMV anyMV
  e2eProbIface e2eProbIface_liftP stepAIface E2EPqxdhHooks HooksNoTargetQueries
  mkStepAPqxdhHooks mkStepAPqxdhHooks_noQueries
  e2ePrincipalEntryTy e2eSpkBundleEntryTy e2eOpkEntryTy e2eInitiatorEntryTy e2eRespEntryTy
  e2eKeyIndStateTy e2eKeyIndStateToVal KeyIndSetupBounded stListBounded
  pqxdhKeyIndImpl1KeyReal_testSession_preserves_stListBounded
  pqxdhKeyIndImpl1KeyReal_revealSpkSk_preserves_stListBounded
  orE isSomeE isNoneE optMapE nat2EqE nat3EqE nat4EqE
  finValE sidKeyE sidEqE optEqByE optPu32EqE optPb32EqE
  peSec0 peIkPk peSecSign peSignPk peCorr peSetCorrE
  beSpkSk beSpkPk beSpkSig bePqSk bePqPk bePqSig beRev beSetRevE
  oeSk oePk oeCons oeSetConsE
  bndIkB bndSpkId bndSpkB bndSpkSig bndOpkB bndPqId bndPqB bndPqSig
  hdrIkA hdrEkA hdrSpkId hdrOpkId hdrPqId hdrKemCt
  ieSid ieHonPeer iePeerIk iePeerSpk iePeerOpk iePeerPq ieSpkHon ieOpkHon iePqHon
  ieEkSk ieFresh ieReal ieRand ieHdr ieTested ieRev ieSetTestedE ieSetRevE ieSetRandE
  reSid reIk reSpk reOpk rePq reHdr reSendHon reReal reRand reTested reRev
  reSetTestedE reSetRevE reSetRandE
  stSecb stPrin stSpk stOpk stSess stResp stUsedOpk stUsedNoOpk stSeen stRo stAdv
  setPrinE setSpkE setOpkE setSessE setRespE setAdvE setAcceptOpkE setAcceptNoOpkE
  rNoneE rInitPrinE rPkE rCorrE rBundleE rHdrE rInitUnfreshE rAcceptFreshE rDrKeyE rSpkSkE rsE
  encECWideE encKEME zero32E dhNonZeroE dhOptNonZeroE buildSecretsE
  checkSeenE checkSeenEFuel isTestableE isTestableEFuel
  sBytes32C sRandom64C sDrKey96C sKemKeyGenC
  findHonestC findHonestCFuel isAdvRegC isGameSpkC isGameSpkCFuel isGameOpkC isGameOpkCFuel
  koskBundleOkC koskBundleOkCFuel koskSenderOkC koskSenderOkCFuel
  resolveSigPkC resolveSigPkCFuel honestPeerC honestPeerCFuel checkProvC checkProvCFuel optPow8C
  partnerC partnerRandKeyC partnerRandKeyCFuel recordRespC recordRespCFuel
  accIkSk accSpkSk accOpkSk accPqSk accTp accRp accHdr acceptKeysC)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (natEqE
  initPrin1KeyB initPrin1KeyBFuel corruptB corruptBFuel
  genSpkB genSpkBFuel genOpkB genOpkBFuel
  initiateC initiateCFuel initiateOpkB initiateOpkBFuel initiateNoOpkB initiateNoOpkBFuel
  acceptOpkB acceptOpkBFuel acceptNoOpkB acceptNoOpkBFuel
  testB testBFuel ro1KeyRealB revealDh1KeyRealB revealB revealBFuel registerB
  revealSpkB revealSpkBFuel
  eval_initPrin1KeyB eval_initPrin1KeyBFuel eval_corruptB eval_corruptBFuel
  eval_genSpkB eval_genSpkBFuel eval_genOpkB eval_genOpkBFuel
  eval_initiateOpkB eval_initiateOpkBFuel eval_initiateNoOpkB eval_initiateNoOpkBFuel
  eval_acceptOpkB eval_acceptOpkBFuel eval_acceptNoOpkB eval_acceptNoOpkBFuel
  eval_testB eval_testBFuel eval_ro1KeyRealB eval_revealDh1KeyRealB
  eval_revealB eval_revealBFuel eval_registerB eval_revealSpkB eval_revealSpkBFuel
  queriesUB_initPrin1KeyB queriesUB_initPrin1KeyBFuel
  queriesUB_corruptB queriesUB_corruptBFuel
  queriesUB_genSpkB queriesUB_genSpkBFuel
  queriesUB_genOpkB queriesUB_genOpkBFuel
  queriesUB_initiateOpkB queriesUB_initiateOpkBFuel
  queriesUB_initiateNoOpkB queriesUB_initiateNoOpkBFuel
  queriesUB_acceptOpkB queriesUB_acceptOpkBFuel
  queriesUB_acceptNoOpkB queriesUB_acceptNoOpkBFuel
  queriesUB_testB queriesUB_testBFuel
  queriesUB_ro1KeyRealB queriesUB_revealDh1KeyRealB
  queriesUB_revealB queriesUB_revealBFuel
  queriesUB_registerB queriesUB_revealSpkB queriesUB_revealSpkBFuel)
open Computational.Proofs.E2E.Dsl.M2Interfaces (PqxdhSimIface)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SignalPqxdh (Bytes Setup SessionId Primitives WellFormedPrimitivesδ
  KeyIndQuery KeyIndResponse KeyIndState F_X25519 pqxdhKeyIndImpl1KeyReal)

/-! ## 14-Way Dispatcher and Step Program -/

section Dispatcher

variable {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
  {I : Iface (e2eSig ℓ) T}

@[expose] def pqxdh1KeyRealBodyG (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (st0 : Var Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr O Γ (keyIndQT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .caseSum qE
    (initPrin1KeyB H st0.succ (.var .zero))
    (let st1 := st0.succ
     .caseSum (.var .zero)
       (corruptB H st1.succ (.var .zero))
       (let st2 := st1.succ
        .caseSum (.var .zero)
          (genSpkB H st2.succ (.fst (.var .zero)) (.snd (.var .zero)))
          (let st3 := st2.succ
           .caseSum (.var .zero)
             (genOpkB H st3.succ (.fst (.var .zero)) (.fst (.snd (.var .zero)))
               (.snd (.snd (.var .zero))))
             (let st4 := st3.succ
              .caseSum (.var .zero)
                (initiateOpkB H nAdv st4.succ (.fst (.var .zero))
                  (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
                (let st5 := st4.succ
                 .caseSum (.var .zero)
                   (initiateNoOpkB H nAdv st5.succ (.fst (.var .zero))
                     (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
                   (let st6 := st5.succ
                    .caseSum (.var .zero)
                      (acceptOpkB H nAdv st6.succ (.fst (.var .zero))
                        (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
                        (.snd (.snd (.snd (.var .zero)))))
                      (let st7 := st6.succ
                       .caseSum (.var .zero)
                         (acceptNoOpkB H nAdv st7.succ (.fst (.var .zero))
                           (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
                           (.snd (.snd (.snd (.var .zero)))))
                         (let st8 := st7.succ
                          .caseSum (.var .zero)
                            (testB H st8.succ (.var .zero))
                            (let st9 := st8.succ
                             .caseSum (.var .zero)
                               (ro1KeyRealB H st9.succ (.var .zero))
                               (let st10 := st9.succ
                                .caseSum (.var .zero)
                                  (revealDh1KeyRealB st10.succ)
                                  (let st11 := st10.succ
                                   .caseSum (.var .zero)
                                     (revealB H st11.succ (.var .zero))
                                     (let st12 := st11.succ
                                      .caseSum (.var .zero)
                                        (registerB H st12.succ (.var .zero))
                                        (revealSpkB H st12.succ (.fst (.var .zero))
                                          (.snd (.var .zero)))))))))))))))

@[expose] def pqxdh1KeyRealStepG (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stE : Expr O Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr O Γ (keyIndQT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .bind (.ret (.pair stE qE))
    (.bind (.ret (.fst (.var .zero)))
      (pqxdh1KeyRealBodyG H nAdv .zero (.snd (.var (.succ .zero)))))

@[expose] def pqxdh1KeyRealBodyClampedG (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (st0 : Var Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr O Γ (keyIndQT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .caseSum qE
    (initPrin1KeyBFuel H nAdv st0.succ (.var .zero))
    (let st1 := st0.succ
     .caseSum (.var .zero)
       (corruptBFuel H nAdv st1.succ (.var .zero))
       (let st2 := st1.succ
        .caseSum (.var .zero)
          (genSpkBFuel H nAdv st2.succ (.fst (.var .zero)) (.snd (.var .zero)))
          (let st3 := st2.succ
           .caseSum (.var .zero)
             (genOpkBFuel H nAdv st3.succ (.fst (.var .zero)) (.fst (.snd (.var .zero)))
               (.snd (.snd (.var .zero))))
             (let st4 := st3.succ
              .caseSum (.var .zero)
                (initiateOpkBFuel H nAdv st4.succ (.fst (.var .zero))
                  (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
                (let st5 := st4.succ
                 .caseSum (.var .zero)
                   (initiateNoOpkBFuel H nAdv st5.succ (.fst (.var .zero))
                     (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
                   (let st6 := st5.succ
                    .caseSum (.var .zero)
                      (acceptOpkBFuel H nAdv st6.succ (.fst (.var .zero))
                        (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
                        (.snd (.snd (.snd (.var .zero)))))
                      (let st7 := st6.succ
                       .caseSum (.var .zero)
                         (acceptNoOpkBFuel H nAdv st7.succ (.fst (.var .zero))
                           (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
                           (.snd (.snd (.snd (.var .zero)))))
                         (let st8 := st7.succ
                          .caseSum (.var .zero)
                            (testBFuel H nAdv st8.succ (.var .zero))
                            (let st9 := st8.succ
                             .caseSum (.var .zero)
                               (ro1KeyRealB H st9.succ (.var .zero))
                               (let st10 := st9.succ
                                .caseSum (.var .zero)
                                  (revealDh1KeyRealB st10.succ)
                                  (let st11 := st10.succ
                                   .caseSum (.var .zero)
                                     (revealBFuel H nAdv st11.succ (.var .zero))
                                     (let st12 := st11.succ
                                      .caseSum (.var .zero)
                                        (registerB H st12.succ (.var .zero))
                                        (revealSpkBFuel H nAdv st12.succ (.fst (.var .zero))
                                          (.snd (.var .zero)))))))))))))))

@[expose] def pqxdh1KeyRealStepClampedG (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stE : Expr O Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr O Γ (keyIndQT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .bind (.ret (.pair stE qE))
    (.bind (.ret (.fst (.var .zero)))
      (pqxdh1KeyRealBodyClampedG H nAdv .zero (.snd (.var (.succ .zero)))))

@[expose] def pqxdhTestStepG (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stE : Expr O Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr O Γ (sidT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .bind (.ret (.pair stE sidE))
    (.bind (.ret (.fst (.var .zero)))
      (testBFuel H nFuel .zero (.snd (.var (.succ .zero)))))

@[expose] def pqxdhRevealSpkStepG (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stE : Expr O Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr O Γ (FinT S.N_id)) (jE : Expr O Γ (FinT S.N_recv)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .bind (.ret (.pair stE (.pair uE jE)))
    (.bind (.ret (.fst (.var .zero)))
      (revealSpkBFuel H nFuel .zero
        (.fst (.snd (.var (.succ .zero))))
        (.snd (.snd (.var (.succ .zero))))))

end Dispatcher

/-- Concrete `ReductionDsl` handler simulating one `pqxdhKeyIndImpl1KeyReal S P` query over
`e2eOps` and `stepAIface`. -/
@[expose, local irreducible] def pqxdh1KeyRealStepC (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ
      (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  pqxdh1KeyRealStepG (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nAdv stE qE

/-- Closed-form linear `Comp.cost` budget for one `pqxdh1KeyRealStepC` query. -/
@[expose] def pqxdh1KeyRealStepCost (S : Setup) (nAdv : ℕ) : ℕ :=
  600 * S.N_id + 3500 * S.N_spk_tot + 300 * S.N_opk_tot +
    7100 * S.N_send_tot + 7200 * S.N_recv_tot + 300 * nAdv + 12200

/-! ## Zero-Target-Query Proofs -/

private theorem queriesUB_caseSum_zero {Sig : ReductionDsl.Sig} {O : Ops Sig}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty Sig)} {α β υ : Ty Sig}
    (e : Expr O Γ (.sum α β)) (l : Comp O I (α :: Γ) υ) (r : Comp O I (β :: Γ) υ)
    (hl : compQueriesUB w ws l = 0) (hr : compQueriesUB w ws r = 0) :
    compQueriesUB w ws (.caseSum e l r) = 0 := by
  simp only [compQueriesUB, hl, hr]

private theorem queries_eq_zero_of_ub {Sig : ReductionDsl.Sig} {O : Ops Sig}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sig T} {Γ : List (Ty Sig)} {υ : Ty Sig}
    (w : I.Tag → ℕ) {c : Comp O I Γ υ} (h : compQueriesUB w (fun _ => 0) c = 0) :
    c.queries w (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero ((compQueries_le_queriesUB w (fun _ => 0) c).trans_eq h)

theorem queriesUB_pqxdh1KeyRealBodyG {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}
    (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st0 : Var Γ (e2eKeyIndStateTy ℓ S)) (qE : Expr O Γ (keyIndQT S)) :
    compQueriesUB w (fun _ => 0) (pqxdh1KeyRealBodyG H nAdv st0 qE) = 0 := by
  unfold pqxdh1KeyRealBodyG
  exact
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_initPrin1KeyB hQ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_corruptB hQ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_genSpkB hQ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_genOpkB hQ _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_initiateOpkB hQ nAdv _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_initiateNoOpkB hQ nAdv _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_acceptOpkB hQ nAdv _ _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_acceptNoOpkB hQ nAdv _ _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_testB hQ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_ro1KeyRealB hQ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_revealDh1KeyRealB w _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_revealB hQ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_registerB hQ _ _)
      (queriesUB_revealSpkB hQ _ _ _)

theorem queriesUB_pqxdh1KeyRealStepG {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}
    (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr O Γ (e2eKeyIndStateTy ℓ S)) (qE : Expr O Γ (keyIndQT S)) :
    compQueriesUB w (fun _ => 0) (pqxdh1KeyRealStepG H nAdv stE qE) = 0 := by
  simp only [pqxdh1KeyRealStepG, compQueriesUB, queriesUB_pqxdh1KeyRealBodyG hQ]

@[simp] theorem pqxdh1KeyRealStepC_queries (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S))
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (pqxdh1KeyRealStepC ℓ S P C K decT encT I₀ nAdv stE qE).queries w (fun _ => 0) = 0 := by
  unfold pqxdh1KeyRealStepC
  exact queries_eq_zero_of_ub w
    (queriesUB_pqxdh1KeyRealStepG (mkStepAPqxdhHooks_noQueries ℓ P C K decT encT I₀ w) nAdv stE qE)

/-! ## Modular Static Cost Upper Bounds -/

section CostBounds

variable {ℓ : ℕ} {S : Setup} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T} {nAdv : ℕ}

local notation "OO" => e2eOps ℓ P C K decT encT
local notation "II" => stepAIface ℓ I₀
local notation "HH" => mkStepAPqxdhHooks ℓ P C K decT encT I₀

@[local dsl_cost] private theorem bits_1568 : bits 1568 = 11 := by
  have h : Nat.log 2 1568 = 10 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  simp [bits, h]

@[local dsl_cost] private theorem length_F_X25519 : F_X25519.length = 32 := by simp [F_X25519]

attribute [local dsl_cost] PNat.val_ofNat List.length_replicate
  peSec0 peIkPk peSecSign peSignPk peCorr
  beSpkSk beSpkPk beSpkSig bePqSk bePqPk bePqSig beRev
  oeSk oePk oeCons
  bndIkB bndSpkId bndSpkB bndSpkSig bndOpkB bndPqId bndPqB bndPqSig
  hdrIkA hdrEkA hdrSpkId hdrOpkId hdrPqId hdrKemCt
  ieSid ieHonPeer iePeerIk iePeerSpk iePeerOpk iePeerPq ieSpkHon ieOpkHon iePqHon
  ieEkSk ieFresh ieReal ieRand ieHdr ieTested ieRev
  reSid reIk reSpk reOpk rePq reHdr reSendHon reReal reRand reTested reRev
  stSecb stPrin stSpk stOpk stSess stResp stUsedOpk stUsedNoOpk stSeen stRo stAdv
  accIkSk accSpkSk accOpkSk accPqSk accTp accRp accHdr
  rNoneE rInitPrinE rPkE rCorrE rBundleE rHdrE rInitUnfreshE rAcceptFreshE rDrKeyE rSpkSkE rsE
  orE isSomeE isNoneE optMapE natEqE nat2EqE nat3EqE nat4EqE
  peSetCorrE beSetRevE oeSetConsE
  ieSetTestedE ieSetRevE ieSetRandE reSetTestedE reSetRevE reSetRandE
  setPrinE setSpkE setOpkE setSessE setRespE setAdvE setAcceptOpkE setAcceptNoOpkE
  finValE optPu32EqE optPb32EqE optEqByE dhNonZeroE dhOptNonZeroE zero32E optPow8C

@[local dsl_cost] private theorem pnat_val_one : (1 : PNat).val = 1 := rfl
@[local dsl_cost] private theorem pnat_add_val (a b : PNat) : (a + b).val = a.val + b.val := rfl
@[local dsl_cost] private theorem cost_sampBv256 :
    (e2eSamplers ℓ).sCost (UniformSamplerTag.base E2EUnifBase.bv256) = 1 := rfl

@[local dsl_cost] private theorem cost_x25519 : E2ECryptoOp.cost ℓ .x25519 = 8 := rfl
@[local dsl_cost] private theorem cost_x25519Base : E2ECryptoOp.cost ℓ .x25519Base = 8 := rfl
@[local dsl_cost] private theorem cost_pow8 : E2ECryptoOp.cost ℓ .pow8 = 8 := rfl
@[local dsl_cost] private theorem cost_isCanonical : E2ECryptoOp.cost ℓ .isCanonical = 2 := rfl
@[local dsl_cost] private theorem cost_sigSign : E2ECryptoOp.cost ℓ .sigSign = 60 := rfl
@[local dsl_cost] private theorem cost_sigVerify : E2ECryptoOp.cost ℓ .sigVerify = 60 := rfl
@[local dsl_cost] private theorem cost_kemKeyGen : E2ECryptoOp.cost ℓ .kemKeyGen = 160 := rfl
@[local dsl_cost] private theorem cost_kemEncaps : E2ECryptoOp.cost ℓ .kemEncaps = 160 := rfl
@[local dsl_cost] private theorem cost_kemDecaps : E2ECryptoOp.cost ℓ .kemDecaps = 160 := rfl
@[local dsl_cost] private theorem cost_hkdfDerive96 : E2ECryptoOp.cost ℓ .hkdfDerive96 = 16 := rfl

@[local dsl_cost] private theorem cost_pu32OfNat : E2EPureOp.cost ℓ .pu32OfNat = 1 := rfl
@[local dsl_cost] private theorem cost_pu32Eq : E2EPureOp.cost ℓ .pu32Eq = 1 := rfl
@[local dsl_cost] private theorem cost_finVal (n : ℕ) : E2EPureOp.cost ℓ (.finVal n) = 1 := rfl
@[local dsl_cost] private theorem cost_bv256ToPbytes32 : E2EPureOp.cost ℓ .bv256ToPbytes32 = 32 := rfl
@[local dsl_cost] private theorem cost_pbytesCat (m n : PNat) :
    E2EPureOp.cost ℓ (.pbytesCat m n) = m.val + n.val := rfl
@[local dsl_cost] private theorem cost_pbytesEq (m n : PNat) :
    E2EPureOp.cost ℓ (.pbytesEq m n) = m.val + n.val := rfl
@[local dsl_cost] private theorem cost_pbytesWiden (w d : PNat) :
    E2EPureOp.cost ℓ (.pbytesWiden w d) = w.val + d.val := rfl
@[local dsl_cost] private theorem cost_pbytesCons (b : UInt8) (w : PNat) :
    E2EPureOp.cost ℓ (.pbytesCons b w) = w.val + 1 := rfl
@[local dsl_cost] private theorem cost_pbytesLit (w : PNat) (bs : Bytes) :
    E2EPureOp.cost ℓ (.pbytesLit w bs) = w.val + bs.length := rfl
@[local dsl_cost] private theorem cost_pbytesLen (w : PNat) :
    E2EPureOp.cost ℓ (.pbytesLen w) = (w.val + 31) / 32 + bits w.val + 1 := rfl

@[local dsl_cost] private theorem exprCostUB_sidKeyE {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr OO Γ (sidT S)) :
    exprCostUB (sidKeyE (I := II) HH s) = exprCostUB s + 59 := by
  simp only [sidKeyE, dsl_cost]

@[local dsl_cost] private theorem exprCostUB_sidEqE {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr OO Γ (sidT S)) :
    exprCostUB (sidEqE (I := II) HH a b) = 4 * exprCostUB a + 4 * exprCostUB b + 497 := by
  simp only [sidEqE, dsl_cost]; omega

@[local dsl_cost] private theorem exprCostUB_encECWideE {Γ : List (Ty (e2eSig ℓ))}
    (pk : Expr OO Γ (PB 32)) :
    exprCostUB (encECWideE (I := II) HH pk) = exprCostUB pk + 1602 := by
  unfold encECWideE mkStepAPqxdhHooks e2ePureOp
  dsimp only [exprCostUB, e2eOps, e2ePureOps, Ops.sum, E2EPureOp.cost]
  change exprCostUB pk + 33 + 1569 = exprCostUB pk + 1602; omega

@[local dsl_cost] private theorem exprCostUB_encKEME {Γ : List (Ty (e2eSig ℓ))}
    (pk : Expr OO Γ (PB 1568)) :
    exprCostUB (encKEME (I := II) HH pk) = exprCostUB pk + 1569 := rfl

@[local dsl_cost] private theorem exprCostUB_buildSecretsE {Γ : List (Ty (e2eSig ℓ))}
    (dh1 dh2 dh3 : Expr OO Γ (PB 32)) (dh4? : Expr OO Γ (.opt (PB 32)))
    (ss : Expr OO Γ (PB 32)) :
    exprCostUB (buildSecretsE (I := II) HH dh1 dh2 dh3 dh4? ss) =
      exprCostUB dh1 + exprCostUB dh2 + exprCostUB dh3 + exprCostUB dh4? + exprCostUB ss + 1081 := by
  unfold buildSecretsE eLet eCaseOpt
  dsimp only [exprCostUB, mkStepAPqxdhHooks, e2ePureOp, e2eOps, e2ePureOps, Ops.sum,
    Sum.elim_inl, E2EPureOp.cost, PNat.val_ofNat, pnat_add_val, v]
  simp only [length_F_X25519]; omega

@[local dsl_cost] private theorem compCostUB_sBytes32C {Γ : List (Ty (e2eSig ℓ))} :
    compCostUB (sBytes32C (I := II) HH (Γ := Γ)) = 37 := rfl

@[local dsl_cost] private theorem compCostUB_sRandom64C {Γ : List (Ty (e2eSig ℓ))} :
    compCostUB (sRandom64C (I := II) HH (Γ := Γ)) = 144 := by
  unfold sRandom64C; simp only [dsl_cost]
  change 37 + (37 + (exprCostUB (t := (E2EPureOp.pbytesCat 32 32).cod ℓ)
    (e2ePureOp (.pbytesCat 32 32) ((v .zero).pair (v .zero))) + 1) + 1) + 1 = 144
  simp only [dsl_cost]

@[local dsl_cost] private theorem compCostUB_sDrKey96C {Γ : List (Ty (e2eSig ℓ))} :
    compCostUB (sDrKey96C (I := II) HH (Γ := Γ)) = 120 := by unfold sDrKey96C; simp only [dsl_cost]

@[local dsl_cost] private theorem compCostUB_sKemKeyGenC {Γ : List (Ty (e2eSig ℓ))} :
    compCostUB (sKemKeyGenC (I := II) HH (Γ := Γ)) = 307 := by unfold sKemKeyGenC; simp only [dsl_cost]

@[local dsl_cost] private theorem compCostUB_isAdvRegC (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (ak : Expr OO Γ (.list (.prod (PB 32) (PB 32)))) (pk : Expr OO Γ (PB 32)) :
    compCostUB (isAdvRegC (I := II) HH nAdv ak pk) =
      exprCostUB ak + exprCostUB pk + 81 * nAdv + 18 := by
  unfold isAdvRegC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_partnerC {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr OO Γ (e2eInitiatorEntryTy ℓ S)) (r : Expr OO Γ (e2eRespEntryTy ℓ S)) :
    compCostUB (partnerC (S := S) (I := II) HH s r) = exprCostUB s + exprCostUB r + 6865 := by
  unfold partnerC; simp only [dsl_cost]

@[local dsl_cost] private theorem compCostUB_acceptKeysC {Γ : List (Ty (e2eSig ℓ))}
    (ikBSk spkBSk : Expr OO Γ (PB 32)) (opkBSk? : Expr OO Γ (.opt (PB 32)))
    (pqspkBSk : Expr OO Γ (PB 3168)) (tp rp : Expr OO Γ .bool) (hdr : Expr OO Γ hdrT) :
    compCostUB (acceptKeysC (I := II) HH ikBSk spkBSk opkBSk? pqspkBSk tp rp hdr) =
      exprCostUB ikBSk + exprCostUB spkBSk + exprCostUB opkBSk? +
        exprCostUB pqspkBSk + exprCostUB tp + exprCostUB rp + exprCostUB hdr + 2146 := by
  unfold acceptKeysC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem exprCostUB_checkSeenEFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (used : Expr OO Γ (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32))))))
    (k : Expr OO Γ .nat) (pqspkId spkId : Expr OO Γ PU32) (ekAPk : Expr OO Γ (PB 32)) :
    exprCostUB (checkSeenEFuel (S := S) (I := II) HH nFuel used k pqspkId spkId ekAPk) =
      exprCostUB used + exprCostUB k + exprCostUB pqspkId +
        exprCostUB spkId + exprCostUB ekAPk + 104 * min nFuel S.N_recv_tot + 20 := by
  simp only [checkSeenEFuel, dsl_cost]; omega

@[local dsl_cost] private theorem exprCostUB_checkSeenE {Γ : List (Ty (e2eSig ℓ))}
    (used : Expr OO Γ (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32))))))
    (k : Expr OO Γ .nat) (pqspkId spkId : Expr OO Γ PU32) (ekAPk : Expr OO Γ (PB 32)) :
    exprCostUB (checkSeenE (S := S) (I := II) HH used k pqspkId spkId ekAPk) =
      exprCostUB used + exprCostUB k + exprCostUB pqspkId +
        exprCostUB spkId + exprCostUB ekAPk + 104 * S.N_recv_tot + 20 := by
  simp only [checkSeenE, dsl_cost]; omega

@[local dsl_cost] private theorem exprCostUB_isTestableEFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr OO Γ (sidT S)) :
    exprCostUB (isTestableEFuel (S := S) (I := II) HH nFuel st sid) =
      exprCostUB st + exprCostUB sid +
        514 * min nFuel S.N_send_tot + 514 * min nFuel S.N_recv_tot + 104 := by
  simp only [isTestableEFuel, dsl_cost]; omega

@[local dsl_cost] private theorem exprCostUB_isTestableE {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr OO Γ (sidT S)) :
    exprCostUB (isTestableE (S := S) (I := II) HH st sid) =
      exprCostUB st + exprCostUB sid + 514 * S.N_send_tot + 514 * S.N_recv_tot + 104 := by
  simp only [isTestableE, dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_findHonestCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (ps : Expr OO Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : Expr OO Γ (PB 32)) :
    compCostUB (findHonestCFuel (S := S) (I := II) HH nFuel ps ik) =
      exprCostUB ps + exprCostUB ik + 83 * min nFuel S.N_id + 18 := by
  unfold findHonestCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_findHonestC {Γ : List (Ty (e2eSig ℓ))}
    (ps : Expr OO Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : Expr OO Γ (PB 32)) :
    compCostUB (findHonestC (S := S) (I := II) HH ps ik) =
      exprCostUB ps + exprCostUB ik + 83 * S.N_id + 18 := by
  unfold findHonestC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_isGameSpkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr OO Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (pk : Expr OO Γ (PB 32)) :
    compCostUB (isGameSpkCFuel (S := S) (I := II) HH nFuel bs pk) =
      exprCostUB bs + exprCostUB pk + 83 * min nFuel S.N_spk_tot + 18 := by
  unfold isGameSpkCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_isGameSpkC {Γ : List (Ty (e2eSig ℓ))}
    (bs : Expr OO Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (pk : Expr OO Γ (PB 32)) :
    compCostUB (isGameSpkC (S := S) (I := II) HH bs pk) =
      exprCostUB bs + exprCostUB pk + 83 * S.N_spk_tot + 18 := by
  unfold isGameSpkC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_isGameOpkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (os : Expr OO Γ (.list (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy)))
    (pk : Expr OO Γ (PB 32)) :
    compCostUB (isGameOpkCFuel (S := S) (I := II) HH nFuel os pk) =
      exprCostUB os + exprCostUB pk + 83 * min nFuel S.N_opk_tot + 18 := by
  unfold isGameOpkCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_isGameOpkC {Γ : List (Ty (e2eSig ℓ))}
    (os : Expr OO Γ (.list (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy)))
    (pk : Expr OO Γ (PB 32)) :
    compCostUB (isGameOpkC (S := S) (I := II) HH os pk) =
      exprCostUB os + exprCostUB pk + 83 * S.N_opk_tot + 18 := by
  unfold isGameOpkC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_koskBundleOkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (bundle : Expr OO Γ bundleT) :
    compCostUB (koskBundleOkCFuel (S := S) (I := II) HH nFuel st bundle) =
      exprCostUB st + exprCostUB bundle +
        83 * min nFuel S.N_id + 83 * min nFuel S.N_spk_tot + 83 * min nFuel S.N_opk_tot +
        243 * nFuel + 225 := by
  unfold koskBundleOkCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_koskBundleOkC (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (bundle : Expr OO Γ bundleT) :
    compCostUB (koskBundleOkC (S := S) (I := II) HH nAdv st bundle) =
      exprCostUB st + exprCostUB bundle +
        83 * S.N_id + 83 * S.N_spk_tot + 83 * S.N_opk_tot + 243 * nAdv + 225 := by
  unfold koskBundleOkC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_koskSenderOkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (ik : Expr OO Γ (PB 32)) :
    compCostUB (koskSenderOkCFuel (S := S) (I := II) HH nFuel st ik) =
      exprCostUB st + exprCostUB ik + 83 * min nFuel S.N_id + 81 * nFuel + 71 := by
  unfold koskSenderOkCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_koskSenderOkC (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (ik : Expr OO Γ (PB 32)) :
    compCostUB (koskSenderOkC (S := S) (I := II) HH nAdv st ik) =
      exprCostUB st + exprCostUB ik + 83 * S.N_id + 81 * nAdv + 71 := by
  unfold koskSenderOkC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_resolveSigPkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (ps : Expr OO Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : Expr OO Γ (PB 32)) :
    compCostUB (resolveSigPkCFuel (S := S) (I := II) HH nFuel ps ik) =
      exprCostUB ps + exprCostUB ik + 83 * min nFuel S.N_id + 37 := by
  unfold resolveSigPkCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_resolveSigPkC {Γ : List (Ty (e2eSig ℓ))}
    (ps : Expr OO Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : Expr OO Γ (PB 32)) :
    compCostUB (resolveSigPkC (S := S) (I := II) HH ps ik) =
      exprCostUB ps + exprCostUB ik + 83 * S.N_id + 37 := by
  unfold resolveSigPkC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_honestPeerCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (ps : Expr OO Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : Expr OO Γ (PB 32)) :
    compCostUB (honestPeerCFuel (S := S) (I := II) HH nFuel ps ik) =
      exprCostUB ps + exprCostUB ik + 83 * min nFuel S.N_id + 35 := by
  unfold honestPeerCFuel; simp only [dsl_cost]

@[local dsl_cost] private theorem compCostUB_honestPeerC {Γ : List (Ty (e2eSig ℓ))}
    (ps : Expr OO Γ (.list (.prod .nat e2ePrincipalEntryTy))) (ik : Expr OO Γ (PB 32)) :
    compCostUB (honestPeerC (S := S) (I := II) HH ps ik) =
      exprCostUB ps + exprCostUB ik + 83 * S.N_id + 35 := by
  unfold honestPeerC; simp only [dsl_cost]

@[local dsl_cost] private theorem compCostUB_checkProvCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (bundle : Expr OO Γ bundleT) :
    compCostUB (checkProvCFuel (S := S) (I := II) HH nFuel st bundle) =
      exprCostUB st + exprCostUB bundle +
        83 * min nFuel S.N_id + 3251 * min nFuel S.N_spk_tot +
        90 * min nFuel S.N_opk_tot + 103 := by
  unfold checkProvCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_checkProvC {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (bundle : Expr OO Γ bundleT) :
    compCostUB (checkProvC (S := S) (I := II) HH st bundle) =
      exprCostUB st + exprCostUB bundle +
        83 * S.N_id + 3251 * S.N_spk_tot + 90 * S.N_opk_tot + 103 := by
  unfold checkProvC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_partnerRandKeyCFuel (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (rs : Expr OO Γ (.list (e2eRespEntryTy ℓ S)))
    (s : Expr OO Γ (e2eInitiatorEntryTy ℓ S)) :
    compCostUB (partnerRandKeyCFuel (S := S) (I := II) HH nFuel rs s) =
      exprCostUB rs + exprCostUB s + 6869 * min nFuel S.N_recv_tot + 22 := by
  unfold partnerRandKeyCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_partnerRandKeyC {Γ : List (Ty (e2eSig ℓ))}
    (rs : Expr OO Γ (.list (e2eRespEntryTy ℓ S))) (s : Expr OO Γ (e2eInitiatorEntryTy ℓ S)) :
    compCostUB (partnerRandKeyC (S := S) (I := II) HH rs s) =
      exprCostUB rs + exprCostUB s + 6869 * S.N_recv_tot + 22 := by
  unfold partnerRandKeyC; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_recordRespCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (r : Expr OO Γ (e2eRespEntryTy ℓ S)) :
    compCostUB (recordRespCFuel (S := S) (I := II) HH nFuel st r) =
      exprCostUB st + exprCostUB r + 6869 * min nFuel S.N_send_tot + 298 := by
  unfold recordRespCFuel; simp only [dsl_cost]; omega

@[local dsl_cost] private theorem compCostUB_recordRespC {Γ : List (Ty (e2eSig ℓ))}
    (st : Expr OO Γ (e2eKeyIndStateTy ℓ S)) (r : Expr OO Γ (e2eRespEntryTy ℓ S)) :
    compCostUB (recordRespC (S := S) (I := II) HH st r) =
      exprCostUB st + exprCostUB r + 6869 * S.N_send_tot + 298 := by
  unfold recordRespC; simp only [dsl_cost]; omega

private abbrev armBudget (S : Setup) (nAdv : ℕ) : ℕ :=
  600 * S.N_id + 3500 * S.N_spk_tot + 300 * S.N_opk_tot +
    7100 * S.N_send_tot + 7200 * S.N_recv_tot + 300 * nAdv + 12000

private abbrev armBudgetClamped (S : Setup) (nAdv : ℕ) : ℕ :=
  600 * min nAdv S.N_id + 3500 * min nAdv S.N_spk_tot + 300 * min nAdv S.N_opk_tot +
    7100 * min nAdv S.N_send_tot + 7200 * min nAdv S.N_recv_tot + 300 * nAdv + 12000

private theorem compCostUB_initiateC {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr OO Γ (sidT S))
    (u : Expr OO Γ (FinT S.N_id)) (bundle : Expr OO Γ bundleT)
    (hsid : exprCostUB sid ≤ 12) (hu : exprCostUB u ≤ 4) (hbnd : exprCostUB bundle ≤ 4) :
    compCostUB (initiateC (S := S) (I := II) HH nAdv st sid u bundle) ≤
      600 * S.N_id + 3500 * S.N_spk_tot + 300 * S.N_opk_tot +
        600 * S.N_send_tot + 7000 * S.N_recv_tot + 300 * nAdv + 11500 := by
  unfold initiateC; simp only [dsl_cost]; omega

private theorem compCostUB_initiateCFuel {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr OO Γ (sidT S))
    (u : Expr OO Γ (FinT S.N_id)) (bundle : Expr OO Γ bundleT)
    (hsid : exprCostUB sid ≤ 12) (hu : exprCostUB u ≤ 4) (hbnd : exprCostUB bundle ≤ 4) :
    compCostUB (initiateCFuel (S := S) (I := II) HH nAdv st sid u bundle) ≤
      600 * min nAdv S.N_id + 3500 * min nAdv S.N_spk_tot + 300 * min nAdv S.N_opk_tot +
        600 * min nAdv S.N_send_tot + 7000 * min nAdv S.N_recv_tot + 300 * nAdv + 11500 := by
  unfold initiateCFuel; simp only [dsl_cost]; omega

private theorem cost_testBFuel_tight (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr OO Γ (sidT S)) (hsid : exprCostUB sid ≤ 4) :
    (testBFuel (S := S) (I := II) HH nFuel st sid).cost ≤
      1750 * min nFuel S.N_send_tot + 1750 * min nFuel S.N_recv_tot + 580 := by
  refine (compCost_le_costUB _).trans ?_; unfold testBFuel; simp only [dsl_cost]; omega

private theorem cost_revealSpkBFuel_tight (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr OO Γ (FinT S.N_id))
    (j : Expr OO Γ (FinT S.N_recv)) (hu : exprCostUB u ≤ 4) (hj : exprCostUB j ≤ 4) :
    (revealSpkBFuel (S := S) (I := II) HH nFuel st u j).cost ≤
      200 * min nFuel S.N_spk_tot + 280 := by
  refine (compCost_le_costUB _).trans ?_; unfold revealSpkBFuel; simp only [dsl_cost]; omega

private theorem cost_caseSum_le {Sig : ReductionDsl.Sig} {O : Ops Sig}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sig T} {Γ : List (Ty Sig)} {α β υ : Ty Sig}
    (e : Expr O Γ (.sum α β)) (l : Comp O I (α :: Γ) υ) (r : Comp O I (β :: Γ) υ)
    {B k : ℕ} (hl : l.cost ≤ B) (hr : r.cost ≤ B + k) :
    (Comp.caseSum e l r).cost ≤ e.cost + B + (k + 1) := by
  simp only [Comp.cost]; omega

private theorem cost_caseSum_var_le {Sig : ReductionDsl.Sig} {O : Ops Sig}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sig T} {Γ : List (Ty Sig)} {α β υ : Ty Sig}
    (v0 : Var Γ (.sum α β)) (l : Comp O I (α :: Γ) υ) (r : Comp O I (β :: Γ) υ)
    {B k : ℕ} (hl : l.cost ≤ B) (hr : r.cost ≤ B + k) :
    (Comp.caseSum (.var v0) l r).cost ≤ B + (k + 2) := by
  simp only [Comp.cost, Expr.cost]; omega

private theorem arm_le_armBudget {Γ : List (Ty (e2eSig ℓ))} {υ : Ty (e2eSig ℓ)}
    (c : Comp OO II Γ υ) (h : compCostUB c ≤ armBudget S nAdv) :
    c.cost ≤ armBudget S nAdv := (compCost_le_costUB c).trans h

private theorem arm_le_armBudgetClamped {Γ : List (Ty (e2eSig ℓ))} {υ : Ty (e2eSig ℓ)}
    (c : Comp OO II Γ υ) (h : compCostUB c ≤ armBudgetClamped S nAdv) :
    c.cost ≤ armBudgetClamped S nAdv := (compCost_le_costUB c).trans h

private theorem cost_initiateOpkB {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr OO Γ (FinT S.N_id))
    (i : Expr OO Γ (FinT S.N_send_opk)) (bundle : Expr OO Γ bundleT)
    (hu : exprCostUB u ≤ 4) (hi : exprCostUB i ≤ 4) (hbnd : exprCostUB bundle ≤ 4) :
    (initiateOpkB (S := S) (I := II) HH nAdv st u i bundle).cost ≤ armBudget S nAdv := by
  refine (compCost_le_costUB _).trans ?_; unfold initiateOpkB
  have hinit := compCostUB_initiateC (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (nAdv := nAdv) st (.inl (.pair u i)) u bundle
    (by simp only [dsl_cost]; omega) hu hbnd
  simp only [armBudget, dsl_cost]; omega

private theorem cost_initiateNoOpkB {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr OO Γ (FinT S.N_id))
    (i : Expr OO Γ (FinT S.N_send_no_opk)) (bundle : Expr OO Γ bundleT)
    (hu : exprCostUB u ≤ 4) (hi : exprCostUB i ≤ 4) (hbnd : exprCostUB bundle ≤ 4) :
    (initiateNoOpkB (S := S) (I := II) HH nAdv st u i bundle).cost ≤ armBudget S nAdv := by
  refine (compCost_le_costUB _).trans ?_; unfold initiateNoOpkB
  have hinit := compCostUB_initiateC (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (nAdv := nAdv) st (.inr (.inl (.pair u i))) u bundle
    (by simp only [dsl_cost]; omega) hu hbnd
  simp only [armBudget, dsl_cost]; omega

private theorem cost_initiateOpkBFuel {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr OO Γ (FinT S.N_id))
    (i : Expr OO Γ (FinT S.N_send_opk)) (bundle : Expr OO Γ bundleT)
    (hu : exprCostUB u ≤ 4) (hi : exprCostUB i ≤ 4) (hbnd : exprCostUB bundle ≤ 4) :
    (initiateOpkBFuel (S := S) (I := II) HH nAdv st u i bundle).cost ≤ armBudgetClamped S nAdv := by
  refine (compCost_le_costUB _).trans ?_; unfold initiateOpkBFuel
  have hinit := compCostUB_initiateCFuel (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (nAdv := nAdv) st (.inl (.pair u i)) u bundle
    (by simp only [dsl_cost]; omega) hu hbnd
  simp only [armBudgetClamped, dsl_cost]; omega

private theorem cost_initiateNoOpkBFuel {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr OO Γ (FinT S.N_id))
    (i : Expr OO Γ (FinT S.N_send_no_opk)) (bundle : Expr OO Γ bundleT)
    (hu : exprCostUB u ≤ 4) (hi : exprCostUB i ≤ 4) (hbnd : exprCostUB bundle ≤ 4) :
    (initiateNoOpkBFuel (S := S) (I := II) HH nAdv st u i bundle).cost ≤ armBudgetClamped S nAdv := by
  refine (compCost_le_costUB _).trans ?_; unfold initiateNoOpkBFuel
  have hinit := compCostUB_initiateCFuel (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (nAdv := nAdv) st (.inr (.inl (.pair u i))) u bundle
    (by simp only [dsl_cost]; omega) hu hbnd
  simp only [armBudgetClamped, dsl_cost]; omega

private theorem pqxdh1KeyRealBodyG_cost {Γ : List (Ty (e2eSig ℓ))}
    (st0 : Var Γ (e2eKeyIndStateTy ℓ S)) (qE : Expr OO Γ (keyIndQT S)) :
    (pqxdh1KeyRealBodyG (I := II) HH nAdv st0 qE).cost ≤ qE.cost + armBudget S nAdv + 25 := by
  have hno : S.N_no_opk_tot ≤ S.N_recv_tot := by unfold Setup.N_recv_tot; omega
  unfold pqxdh1KeyRealBodyG
  refine cost_caseSum_le _ _ _
    (arm_le_armBudget _ (by unfold initPrin1KeyB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold corruptB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold genSpkB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold genOpkB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (cost_initiateOpkB _ _ _ _ (by simp only [dsl_cost]; omega)
      (by simp only [dsl_cost]; omega) (by simp only [dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (cost_initiateNoOpkB _ _ _ _ (by simp only [dsl_cost]; omega)
      (by simp only [dsl_cost]; omega) (by simp only [dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold acceptOpkB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold acceptNoOpkB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold testB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold ro1KeyRealB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold revealDh1KeyRealB; simp only [armBudget, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudget _ (by unfold revealB; simp only [armBudget, dsl_cost]; omega)) ?_
  exact cost_caseSum_var_le _ _ _ (k := 0)
    (arm_le_armBudget _ (by unfold registerB; simp only [armBudget, dsl_cost]; omega))
    (arm_le_armBudget _ (by unfold revealSpkB; simp only [armBudget, dsl_cost]; omega))

private theorem pqxdh1KeyRealBodyClampedG_cost {Γ : List (Ty (e2eSig ℓ))}
    (st0 : Var Γ (e2eKeyIndStateTy ℓ S)) (qE : Expr OO Γ (keyIndQT S)) :
    (pqxdh1KeyRealBodyClampedG (I := II) HH nAdv st0 qE).cost ≤
      qE.cost + armBudgetClamped S nAdv + 25 := by
  have hno : min nAdv S.N_no_opk_tot ≤ min nAdv S.N_recv_tot := by unfold Setup.N_recv_tot; omega
  unfold pqxdh1KeyRealBodyClampedG
  refine cost_caseSum_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold initPrin1KeyBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold corruptBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold genSpkBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold genOpkBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (cost_initiateOpkBFuel _ _ _ _ (by simp only [dsl_cost]; omega)
      (by simp only [dsl_cost]; omega) (by simp only [dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (cost_initiateNoOpkBFuel _ _ _ _ (by simp only [dsl_cost]; omega)
      (by simp only [dsl_cost]; omega) (by simp only [dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold acceptOpkBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold acceptNoOpkBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold testBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold ro1KeyRealB; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold revealDh1KeyRealB; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  refine cost_caseSum_var_le _ _ _
    (arm_le_armBudgetClamped _ (by unfold revealBFuel; simp only [armBudgetClamped, dsl_cost]; omega)) ?_
  exact cost_caseSum_var_le _ _ _ (k := 0)
    (arm_le_armBudgetClamped _ (by unfold registerB; simp only [armBudgetClamped, dsl_cost]; omega))
    (arm_le_armBudgetClamped _ (by unfold revealSpkBFuel; simp only [armBudgetClamped, dsl_cost]; omega))

end CostBounds

theorem pqxdh1KeyRealStepC_cost (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    (pqxdh1KeyRealStepC ℓ S P C K decT encT I₀ nAdv stE qE).cost ≤
      stE.cost + qE.cost + pqxdh1KeyRealStepCost S nAdv := by
  unfold pqxdh1KeyRealStepC pqxdh1KeyRealStepG
  have hbody := pqxdh1KeyRealBodyG_cost (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (nAdv := nAdv)
    (Γ := e2eKeyIndStateTy ℓ S :: .prod (e2eKeyIndStateTy ℓ S) (keyIndQT S) :: Γ)
    .zero (.snd (.var (.succ .zero)))
  simp only [Comp.cost, Expr.cost, pqxdh1KeyRealStepCost, armBudget] at hbody ⊢; omega

/-! ## Exact `Comp.eval` Equivalence and `PqxdhSimIface` Instance -/

theorem pqxdh1KeyRealStepC_eval (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S))
    (ρ : Env Γ) (st : KeyIndState S) (kq : KeyIndQuery S)
    (hP : WellFormedPrimitivesδ P)
    (hstE : stE.eval ρ = e2eKeyIndStateToVal st) (hqE : qE.eval ρ = keyIndQenc kq)
    (hBnd : KeyIndSetupBounded S st) (hAdv : st.advKeys.length ≤ nAdv) :
    (pqxdh1KeyRealStepC ℓ S P C K decT encT I₀ nAdv stE qE).eval ρ =
      (stepAIface ℓ I₀).liftP
        ((fun out => (keyIndRenc out.1, e2eKeyIndStateToVal out.2)) <$>
          ((pqxdhKeyIndImpl1KeyReal S P kq).run st)) := by
  unfold pqxdh1KeyRealStepC pqxdh1KeyRealStepG
  simp only [Comp.eval, Expr.eval, env_get_zero, pure_bind, hstE, hqE]
  cases kq <;>
    dsimp only [pqxdh1KeyRealBodyG, Comp.eval, Expr.eval, env_get_zero, env_get_succ, keyIndQenc]
  · exact eval_initPrin1KeyB hP _ _ _ rfl hBnd
  · exact eval_corruptB _ _ _ rfl hBnd
  · exact eval_genSpkB hP _ _ _ _ rfl hBnd
  · exact eval_genOpkB hP _ _ _ _ _ rfl hBnd
  · rename_i bundle; conv_rhs => rw [← bundleOfV_bundleV (ℓ := ℓ) bundle]
    exact eval_initiateOpkB hP nAdv _ _ _ _ _ rfl hBnd hAdv
  · rename_i bundle; conv_rhs => rw [← bundleOfV_bundleV (ℓ := ℓ) bundle]
    exact eval_initiateNoOpkB hP nAdv _ _ _ _ _ rfl hBnd hAdv
  · rename_i hdr; conv_rhs => rw [← hdrOfV_hdrV (ℓ := ℓ) hdr]
    exact eval_acceptOpkB hP nAdv _ _ _ _ _ _ rfl hBnd hAdv
  · rename_i hdr; conv_rhs => rw [← hdrOfV_hdrV (ℓ := ℓ) hdr]
    exact eval_acceptNoOpkB hP nAdv _ _ _ _ _ _ rfl hBnd hAdv
  · rename_i sid; conv_rhs => rw [← sidOfV_sidV (ℓ := ℓ) sid]
    exact eval_testB _ _ _ rfl hBnd
  · exact eval_ro1KeyRealB hP _ _ _ rfl
  · exact eval_revealDh1KeyRealB _ _ rfl
  · rename_i sid; conv_rhs => rw [← sidOfV_sidV (ℓ := ℓ) sid]
    exact eval_revealB _ _ _ rfl hBnd
  · exact eval_registerB hP _ _ _ rfl
  · exact eval_revealSpkB _ _ _ _ rfl hBnd

/-- Canonical `PqxdhSimIface` instance packaging `pqxdh1KeyRealStepC` and its cost, query, and
evaluation theorems. -/
@[expose] def pqxdhSimIface (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    PqxdhSimIface ℓ S P C K decT encT where
  stepC := pqxdh1KeyRealStepC ℓ S P C K decT encT
  stepCost := pqxdh1KeyRealStepCost S
  stepC_cost := pqxdh1KeyRealStepC_cost ℓ S P C K decT encT
  stepC_queries := pqxdh1KeyRealStepC_queries ℓ S P C K decT encT
  stepC_eval := pqxdh1KeyRealStepC_eval ℓ S P C K decT encT

/-! ## `nAdv`-Clamped Step Program and Standalone Sub-Steps -/

/-- Concrete fuel-clamped (`min nAdv S.N_*`) `ReductionDsl` handler simulating one
`pqxdhKeyIndImpl1KeyReal S P` query. -/
@[expose, local irreducible] def pqxdh1KeyRealStepClampedC (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ
      (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  pqxdh1KeyRealStepClampedG (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nAdv stE qE

/-- Closed-form linear `Comp.cost` budget for one `pqxdh1KeyRealStepClampedC` query. -/
@[expose] def pqxdh1KeyRealStepClampedCost (S : Setup) (nAdv : ℕ) : ℕ :=
  600 * min nAdv S.N_id + 3500 * min nAdv S.N_spk_tot + 300 * min nAdv S.N_opk_tot +
    7100 * min nAdv S.N_send_tot + 7200 * min nAdv S.N_recv_tot + 300 * nAdv + 12200

/-- Standalone fuel-clamped `testSession` step program for `HaltedPrefixSubprogs`. -/
@[expose, local irreducible] def pqxdhTestStepC (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (sidT S)) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ
      (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  pqxdhTestStepG (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stE sidE

@[expose] def pqxdhTestStepCost (S : Setup) (nFuel : ℕ) : ℕ :=
  1750 * min nFuel S.N_send_tot + 1750 * min nFuel S.N_recv_tot + 600

/-- Standalone fuel-clamped `revealSpkSk` step program for `HaltedPrefixSubprogs`. -/
@[expose, local irreducible] def pqxdhRevealSpkStepC (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_recv)) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ
      (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  pqxdhRevealSpkStepG (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stE uE jE

@[expose] def pqxdhRevealSpkStepCost (S : Setup) (nFuel : ℕ) : ℕ :=
  200 * min nFuel S.N_spk_tot + 300

theorem queriesUB_pqxdh1KeyRealBodyClampedG {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}
    (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st0 : Var Γ (e2eKeyIndStateTy ℓ S)) (qE : Expr O Γ (keyIndQT S)) :
    compQueriesUB w (fun _ => 0) (pqxdh1KeyRealBodyClampedG H nAdv st0 qE) = 0 := by
  unfold pqxdh1KeyRealBodyClampedG
  exact
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_initPrin1KeyBFuel hQ nAdv _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_corruptBFuel hQ nAdv _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_genSpkBFuel hQ nAdv _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_genOpkBFuel hQ nAdv _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_initiateOpkBFuel hQ nAdv _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_initiateNoOpkBFuel hQ nAdv _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_acceptOpkBFuel hQ nAdv _ _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_acceptNoOpkBFuel hQ nAdv _ _ _ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_testBFuel hQ nAdv _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_ro1KeyRealB hQ _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_revealDh1KeyRealB w _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_revealBFuel hQ nAdv _ _) <|
    queriesUB_caseSum_zero w _ _ _ _ (queriesUB_registerB hQ _ _)
      (queriesUB_revealSpkBFuel hQ nAdv _ _ _)

theorem queriesUB_pqxdh1KeyRealStepClampedG {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}
    (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr O Γ (e2eKeyIndStateTy ℓ S)) (qE : Expr O Γ (keyIndQT S)) :
    compQueriesUB w (fun _ => 0) (pqxdh1KeyRealStepClampedG H nAdv stE qE) = 0 := by
  simp only [pqxdh1KeyRealStepClampedG, compQueriesUB, queriesUB_pqxdh1KeyRealBodyClampedG hQ]

@[simp] theorem pqxdh1KeyRealStepClampedC_queries (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S))
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (pqxdh1KeyRealStepClampedC ℓ S P C K decT encT I₀ nAdv stE qE).queries w (fun _ => 0) = 0 := by
  unfold pqxdh1KeyRealStepClampedC
  exact queries_eq_zero_of_ub w
    (queriesUB_pqxdh1KeyRealStepClampedG (mkStepAPqxdhHooks_noQueries ℓ P C K decT encT I₀ w)
      nAdv stE qE)

theorem queriesUB_pqxdhTestStepG {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}
    (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr O Γ (e2eKeyIndStateTy ℓ S)) (sidE : Expr O Γ (sidT S)) :
    compQueriesUB w (fun _ => 0) (pqxdhTestStepG H nFuel stE sidE) = 0 := by
  simp only [pqxdhTestStepG, compQueriesUB, queriesUB_testBFuel hQ]

@[simp] theorem pqxdhTestStepC_queries (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (sidT S))
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (pqxdhTestStepC ℓ S P C K decT encT I₀ nFuel stE sidE).queries w (fun _ => 0) = 0 := by
  unfold pqxdhTestStepC
  exact queries_eq_zero_of_ub w
    (queriesUB_pqxdhTestStepG (mkStepAPqxdhHooks_noQueries ℓ P C K decT encT I₀ w) nFuel stE sidE)

theorem queriesUB_pqxdhRevealSpkStepG {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}
    (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr O Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr O Γ (FinT S.N_id)) (jE : Expr O Γ (FinT S.N_recv)) :
    compQueriesUB w (fun _ => 0) (pqxdhRevealSpkStepG H nFuel stE uE jE) = 0 := by
  simp only [pqxdhRevealSpkStepG, compQueriesUB, queriesUB_revealSpkBFuel hQ]

@[simp] theorem pqxdhRevealSpkStepC_queries (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_recv))
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (pqxdhRevealSpkStepC ℓ S P C K decT encT I₀ nFuel stE uE jE).queries w (fun _ => 0) = 0 := by
  unfold pqxdhRevealSpkStepC
  exact queries_eq_zero_of_ub w
    (queriesUB_pqxdhRevealSpkStepG (mkStepAPqxdhHooks_noQueries ℓ P C K decT encT I₀ w)
      nFuel stE uE jE)

theorem pqxdh1KeyRealStepClampedC_cost (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    (pqxdh1KeyRealStepClampedC ℓ S P C K decT encT I₀ nAdv stE qE).cost ≤
      stE.cost + qE.cost + pqxdh1KeyRealStepClampedCost S nAdv := by
  unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG
  have hbody := pqxdh1KeyRealBodyClampedG_cost (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (nAdv := nAdv)
    (Γ := e2eKeyIndStateTy ℓ S :: .prod (e2eKeyIndStateTy ℓ S) (keyIndQT S) :: Γ)
    .zero (.snd (.var (.succ .zero)))
  simp only [Comp.cost, Expr.cost, pqxdh1KeyRealStepClampedCost, armBudgetClamped] at hbody ⊢; omega

theorem pqxdhTestStepC_cost (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (sidT S)) :
    (pqxdhTestStepC ℓ S P C K decT encT I₀ nFuel stE sidE).cost ≤
      stE.cost + sidE.cost + pqxdhTestStepCost S nFuel := by
  unfold pqxdhTestStepC pqxdhTestStepG
  have hbody := cost_testBFuel_tight (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nFuel
    (Γ := e2eKeyIndStateTy ℓ S :: .prod (e2eKeyIndStateTy ℓ S) (sidT S) :: Γ)
    .zero (.snd (.var (.succ .zero))) (by simp only [dsl_cost]; omega)
  simp only [Comp.cost, Expr.cost, pqxdhTestStepCost] at hbody ⊢; omega

theorem pqxdhRevealSpkStepC_cost (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_recv)) :
    (pqxdhRevealSpkStepC ℓ S P C K decT encT I₀ nFuel stE uE jE).cost ≤
      stE.cost + uE.cost + jE.cost + pqxdhRevealSpkStepCost S nFuel := by
  unfold pqxdhRevealSpkStepC pqxdhRevealSpkStepG
  have hbody := cost_revealSpkBFuel_tight (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nFuel
    (Γ := e2eKeyIndStateTy ℓ S ::
      .prod (e2eKeyIndStateTy ℓ S) (.prod (FinT S.N_id) (FinT S.N_recv)) :: Γ)
    .zero (.fst (.snd (.var (.succ .zero)))) (.snd (.snd (.var (.succ .zero))))
    (by simp only [dsl_cost]; omega) (by simp only [dsl_cost]; omega)
  simp only [Comp.cost, Expr.cost, pqxdhRevealSpkStepCost] at hbody ⊢; omega

theorem pqxdh1KeyRealStepClampedC_eval (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S))
    (ρ : Env Γ) (st : KeyIndState S) (kq : KeyIndQuery S)
    (hP : WellFormedPrimitivesδ P)
    (hstE : stE.eval ρ = e2eKeyIndStateToVal st) (hqE : qE.eval ρ = keyIndQenc kq)
    (hst : stListBounded S nAdv st) :
    (pqxdh1KeyRealStepClampedC ℓ S P C K decT encT I₀ nAdv stE qE).eval ρ =
      (stepAIface ℓ I₀).liftP
        ((fun out => (keyIndRenc out.1, e2eKeyIndStateToVal out.2)) <$>
          ((pqxdhKeyIndImpl1KeyReal S P kq).run st)) := by
  unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG
  simp only [Comp.eval, Expr.eval, env_get_zero, pure_bind, hstE, hqE]
  cases kq <;>
    dsimp only [pqxdh1KeyRealBodyClampedG, Comp.eval, Expr.eval, env_get_zero, env_get_succ, keyIndQenc]
  · exact eval_initPrin1KeyBFuel hP nAdv _ _ _ rfl hst
  · exact eval_corruptBFuel nAdv _ _ _ rfl hst
  · exact eval_genSpkBFuel hP nAdv _ _ _ _ rfl hst
  · exact eval_genOpkBFuel hP nAdv _ _ _ _ _ rfl hst
  · rename_i bundle; conv_rhs => rw [← bundleOfV_bundleV (ℓ := ℓ) bundle]
    exact eval_initiateOpkBFuel hP nAdv _ _ _ _ _ rfl hst
  · rename_i bundle; conv_rhs => rw [← bundleOfV_bundleV (ℓ := ℓ) bundle]
    exact eval_initiateNoOpkBFuel hP nAdv _ _ _ _ _ rfl hst
  · rename_i hdr; conv_rhs => rw [← hdrOfV_hdrV (ℓ := ℓ) hdr]
    exact eval_acceptOpkBFuel hP nAdv _ _ _ _ _ _ rfl hst
  · rename_i hdr; conv_rhs => rw [← hdrOfV_hdrV (ℓ := ℓ) hdr]
    exact eval_acceptNoOpkBFuel hP nAdv _ _ _ _ _ _ rfl hst
  · rename_i sid; conv_rhs => rw [← sidOfV_sidV (ℓ := ℓ) sid]
    exact eval_testBFuel nAdv _ _ _ rfl hst
  · exact eval_ro1KeyRealB hP _ _ _ rfl
  · exact eval_revealDh1KeyRealB _ _ rfl
  · rename_i sid; conv_rhs => rw [← sidOfV_sidV (ℓ := ℓ) sid]
    exact eval_revealBFuel nAdv _ _ _ rfl hst
  · exact eval_registerB hP _ _ _ rfl
  · exact eval_revealSpkBFuel nAdv _ _ _ _ rfl hst

theorem pqxdhTestStepC_eval (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (sidT S))
    (ρ : Env Γ) (st : KeyIndState S)
    (hstE : stE.eval ρ = e2eKeyIndStateToVal st) (hst : stListBounded S nFuel st) :
    (pqxdhTestStepC ℓ S P C K decT encT I₀ nFuel stE sidE).eval ρ =
      (stepAIface ℓ I₀).liftP
        ((fun out => (keyIndRenc out.1, e2eKeyIndStateToVal out.2)) <$>
          ((pqxdhKeyIndImpl1KeyReal S P (.testSession (sidOfV (sidE.eval ρ)))).run st)) := by
  unfold pqxdhTestStepC pqxdhTestStepG
  simp only [Comp.eval, Expr.eval, env_get_zero, pure_bind, hstE]
  exact eval_testBFuel nFuel _ _ _ rfl hst

theorem pqxdhRevealSpkStepC_eval (ℓ : ℕ) (S : Setup) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T) (nFuel : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (FinT S.N_recv))
    (ρ : Env Γ) (st : KeyIndState S)
    (hstE : stE.eval ρ = e2eKeyIndStateToVal st) (hst : stListBounded S nFuel st) :
    (pqxdhRevealSpkStepC ℓ S P C K decT encT I₀ nFuel stE uE jE).eval ρ =
      (stepAIface ℓ I₀).liftP
        ((fun out => (keyIndRenc out.1, e2eKeyIndStateToVal out.2)) <$>
          ((pqxdhKeyIndImpl1KeyReal S P (.revealSpkSk (uE.eval ρ) (jE.eval ρ))).run st)) := by
  unfold pqxdhRevealSpkStepC pqxdhRevealSpkStepG
  simp only [Comp.eval, Expr.eval, env_get_zero, pure_bind, hstE]
  exact eval_revealSpkBFuel nFuel _ _ _ _ rfl hst

theorem stListBounded_of_testSession {S : Setup} {P : Primitives} {nFuel : ℕ}
    (sid : SessionId S) {st : KeyIndState S} (hst : stListBounded S nFuel st)
    {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.testSession sid)).run st)) :
    stListBounded S nFuel out.2 :=
  pqxdhKeyIndImpl1KeyReal_testSession_preserves_stListBounded sid hst hmem

end Computational.Proofs.E2E.Dsl.PqxdhSim
