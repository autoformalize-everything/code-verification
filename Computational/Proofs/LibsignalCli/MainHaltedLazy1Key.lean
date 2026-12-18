/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.LibsignalCli.MainHaltedKeyInd
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import
import Computational.Proofs.E2E.TagSync1KeyReal
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.SignalWireRoundTrip
import VCVio.EvalDist.Monad.Basic

/-!
# Lazy-vs-Exact 1-Key Prefix Equivalence for Tracked and Halted Drivers

**Checked by Lean.** Proves tag-synchronized lazy `DRKey` coupling at creation index `k` for
`SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P` on per-session tracked and halted prefix experiments.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

open scoped ENNReal BigOperators
open OracleComp OracleSpec

namespace Computational.Proofs.LibsignalCli.MainHaltedLazy1Key

open Computational.Proofs.LibsignalCli.MainHaltedKeyInd (BHE2EDrvStateTracked
  bhE2EStepLocalSmTracked bhE2EStepLocalSmTracked_with_st)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (BHDrvPrefixKeyBitGen
  ModelDriverKeyBitGen SessionHaltTracker bhComposedPostObs
  bhComposedPostObsSessionTracked bhE2EDrvImplGenWithSessionTracked
  bhE2EDrvImplPrefixWithSessionTracked bhE2ELocalStartGenWithSessionTracked
  bhE2EStepLocalSmSessionTracked bhFinishStartSpkGen bhMkPrefixExact
  bhMkPrefixLazy bhPrefixExactFullExpWithSessionTracked
  bhPrefixLazyFullExpWithSessionTracked coinLogSessionTracker
  oracleImplRSessionTracked)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoGames.SM (GameState initState)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp BHModelInst Bytes
  DrvInst DrvState DrvTagSyncInv1KeyReal KeyInd1KeyLazyState ModelDriverBase
  ModelDriverInstanceMeta SampledSessionKey allTestedSessionsFresh bhBytesWord
  bhDecodePreKeyMsgE bhDrvKiQueryOk bhE2EDrvInstClean
  bhE2EDrvWon bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhExpectedPreKeyMsg
  bhHdrOfPreKeyMsg bhIdKeyOf bhInitRegId bhIsBobAcceptSMResp bhIsBobRecvSMQuery
  bhKeySOf bhKiRefusedByInstMeta bhNoOpkRespPromoted bhPackSmResp bhTargetGameSpec
  bhUnpackSmResp composedClean configRefuseEarlyBobCorr drvMirror
  evalDist_sampleDRKey96_keySOf_eq_select_keyS
  evalDist_simulateQ_pqxdhKeyIndImpl1KeyReal_false_eq_tagImpl keySOf
  kioFullImpl kioKind lengths_of_mem_support_sampleDRKey96 paramsIdsWithSpqr
  pqxdhKeyIndTagImpl1KeyReal pqxdhKeyIndTagImpl1KeyReal_non_test_sync
  pqxdhKeyIndTagImpl1KeyReal_testSession_of_not_fresh prob_bind_congr_of_support
  sessionSchemeFixedSpk shortCiphertext
  signalPqxdh_pqxdhKeyIndImpl1KeyReal_eq simulateQ_kioFullImpl_kioKind
  simulateQ_kioFullImpl_liftM_run tagImpl1KeyReal_startDR_steps wirePrekey)

section TrackedPrefixLazy1Key
variable {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}

@[simp] private theorem stateT_run_lift_tr {M : Type → Type} [Monad M] {σ α : Type} (mx : M α) (s : σ) :
    (StateT.lift mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

@[simp] private theorem stateT_run_liftM_tr {M : Type → Type} [Monad M] {σ α : Type} (mx : M α) (s : σ) :
    (liftM mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

private abbrev BHKioDrvMTracked (τ : Type) (S : SignalPqxdh.Setup) (ℓ : ℕ) (M : Type → Type) :=
  StateT (BHE2EDrvState S ℓ × List τ) M

@[simp] private theorem bhKioDrvMTracked_run_liftM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M] {α : Type}
    (mx : ProbComp α) (σH : BHE2EDrvState S ℓ × List τ) :
    (liftM mx : BHKioDrvMTracked τ S ℓ M α).run σH = ((liftM mx : M α) >>= fun x => pure (x, σH)) := rfl

private def bhToDrvInstLocal (d : BHModelInst S ℓ) : DrvInst S ℓ :=
  { sid := d.sid, hdr := d.hdr, idA := d.idA, idB := d.idB, spkCoins := d.spkCoins, gs := d.gs }

private def bhToDrvStateLocal (σ : BHE2EDrvState S ℓ) : DrvState S ℓ :=
  { insts := σ.insts.map bhToDrvInstLocal, prins := σ.prins, sends := σ.sends, bundles := σ.bundles.map (fun (idx,
    (spkB, _)) => (idx, spkB)) }

private def bhFinishStartSpkSuccLocal (C : Crypto) (K : MlKem) (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S)
    (hdr : SignalPqxdh.HandshakeHdr)
    (bnd : SignalPqxdh.PreKeyBundleInput) (uj : Fin S.N_id ×
      Fin S.N_recv) (spkSk : SignalPqxdh.Bytes) (kb : SampledSessionKey × Bool) : Option ℕ × BHE2EDrvState S ℓ :=
  let idA := bhIdKeyOf hdr.ikAPk
  let idB := bhIdKeyOf bnd.ikB
  let spkCoins := bhBytesWord spkSk
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
  let inst : BHModelInst S ℓ := { sid, hdr, idA, idB, spkCoins, gs := some (initState sch.sendPart kb.1 kb.2) }
  let im : ModelDriverInstanceMeta S := { respPrin := some uj.1, respSpkIdx := some uj.2, instOpkId? := hdr.opkId? }
  (some σ.insts.length, { σ with insts := σ.insts ++ [inst], instMeta := σ.instMeta ++ [im] })

def bhRefuseCorruptIK (ims : List (ModelDriverInstanceMeta S)) (kq : SignalPqxdh.KeyIndQuery S) : Bool :=
    bhKiRefusedByInstMeta ims kq

/-- Parameterized tracked E2E driver implementation for a fixed `mkKeyBit` and arbitrary `smImpl`. -/
def bhE2EDrvImplGenWithTracked (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (mkKeyBit : ModelDriverKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (StateT (BHE2EDrvState S ℓ × List τ) ProbComp)
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhDrvKiQueryOk P σ.toModelDriverBase kq then return .noneResp
    else if bhRefuseCorruptIK σ.instMeta kq then return .noneResp
    else let (kr, st') ← liftM ((ki kq).run σ.st); set (bhE2EMirror { σ with st := st' } kq kr, σH.2); return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftM (bhE2ELocalStartGenWithSessionTracked initTrack ki C K mkKeyBit σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σH ← get
    let (sr, σH') ← liftM (bhE2EStepLocalSmTracked initTrack smImpl σH i sq)
    set σH'
    return bhUnpackSmResp sq sr

/-- Parameterized tracked E2E driver implementation for a prefix generator `mkP`. -/
def bhE2EDrvImplPrefixWithTracked (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (mkP : BHDrvPrefixKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (StateT (BHE2EDrvState S ℓ × List τ) ProbComp) := fun q =>
  StateT.mk fun σH => (bhE2EDrvImplGenWithTracked initTrack smImpl ki P C K (mkP σH.1.insts.length) q).run σH

/-- Exact per-session tracked prefix experiment for hybrid step `k`. -/
def bhPrefixExactFullExpWithTracked (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (k : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool :=
  (simulateQ (bhE2EDrvImplPrefixWithTracked initTrack smImpl ki P C K (bhMkPrefixExact k b_k)) B).run ({},
    []) >>= bhComposedPostObsSessionTracked P

/-- Lazy per-session tracked prefix experiment for hybrid step `k`. -/
def bhPrefixLazyFullExpWithTracked (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (k : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool :=
  (simulateQ (bhE2EDrvImplPrefixWithTracked initTrack smImpl ki P C K (bhMkPrefixLazy k b_k)) B).run ({},
    []) >>= bhComposedPostObsSessionTracked P

private def bhKioKeyIndTracked {M : Type → Type} [Monad M] (P : SignalPqxdh.Primitives)
    (kio : (q : SignalPqxdh.KeyIndQuery S) →
      M SignalPqxdh.KeyIndResponse)
      (kq : SignalPqxdh.KeyIndQuery S) : BHKioDrvMTracked τ S ℓ M SignalPqxdh.KeyIndResponse := do
  let σH ← get
  let σ := σH.1
  if !bhDrvKiQueryOk P σ.toModelDriverBase kq then return .noneResp
  else if bhRefuseCorruptIK σ.instMeta kq then return .noneResp
  else let kr ← StateT.lift (kio kq); modify fun σH => (bhE2EMirror σH.1 kq kr, σH.2); return kr

private def bhKioStartGenTracked {M : Type → Type} [Monad M] [MonadLiftT ProbComp M] (initTrack : SampledSessionKey →
    τ) (C : Crypto) (K : MlKem)
    (kio : (q : SignalPqxdh.KeyIndQuery S) →
      M SignalPqxdh.KeyIndResponse) (mkKB : ModelDriverKeyBitGen)
      (sid : SignalPqxdh.SessionId S) : BHKioDrvMTracked τ S ℓ M (Option ℕ) := do
  let σH ← get
  match bhE2EGuard σH.1 sid with
  | none => return none
  | some (_, _, (u, j)) =>
    match (← StateT.lift (kio (.testSession sid))) with
    | .drKeyResp dk =>
      let kr2 ← StateT.lift (kio (.revealSpkSk u j))
      let kb ← liftM (mkKB (.drKeyResp dk) kr2)
      let (idx?, σ') := bhFinishStartSpkGen C K σH.1 sid (.drKeyResp dk) kr2 kb
      set (σ', if idx?.isSome then σH.2 ++ [initTrack kb.1] else σH.2)
      return idx?
    | _ => return none

private def bhKioSmTracked {M : Type → Type} [Monad M] [MonadLiftT ProbComp M] (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    BHKioDrvMTracked τ S ℓ M ((CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq) := do
  let σH ← get
  let (sr, σH') ← liftM (bhE2EStepLocalSmTracked initTrack smImpl σH i sq)
  set σH'
  return bhUnpackSmResp sq sr

private def bhKioImplGenTracked {M : Type → Type} [Monad M] [MonadLiftT ProbComp M] (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (kio : (q : SignalPqxdh.KeyIndQuery S) →
      M SignalPqxdh.KeyIndResponse) (mkKB : ModelDriverKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (BHKioDrvMTracked τ S ℓ M)
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => bhKioKeyIndTracked P kio kq
  | .inr (.inl (.inr (.startDR sid))) => bhKioStartGenTracked initTrack C K kio mkKB sid
  | .inr (.inr ⟨i, sq⟩) => bhKioSmTracked initTrack smImpl i sq

private def bhKioImplPrefixTracked {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (kio : (q : SignalPqxdh.KeyIndQuery S) →
      M SignalPqxdh.KeyIndResponse) (mkP : BHDrvPrefixKeyBitGen) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (BHKioDrvMTracked τ S ℓ M) := fun q σH =>
  (bhKioImplGenTracked initTrack smImpl P C K kio (mkP σH.1.insts.length) q).run σH

private theorem simulateQ_bhE2EDrvImplPrefixWithTracked_eq_bhKioImplPrefixTracked {α : Type}
    (initTrack : SampledSessionKey → τ) (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (mkP : BHDrvPrefixKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ ×
      List τ) (st : SignalPqxdh.KeyIndState S) :
    (simulateQ (bhE2EDrvImplPrefixWithTracked initTrack smImpl ki P C K mkP) oa).run ({ σH.1 with st := st }, σH.2) =
      (fun ((r, σH'), st') => (r, ({ σH'.1 with st := st' },
        σH'.2))) <$> (((simulateQ (bhKioImplPrefixTracked initTrack smImpl P C K ki mkP) oa).run σH).run st) := by
  have hMir : ∀ σ st kq kr, bhE2EMirror (S := S) (ℓ := ℓ) { σ with st := st } kq kr =
    { bhE2EMirror σ kq kr with st := st } := fun _ _ kq kr => by
    cases kq <;> cases kr <;> rfl
  have hFin : ∀ σ st sid kr1 kr2 kb, bhFinishStartSpkGen (S := S) (ℓ := ℓ) C K { σ with st := st } sid kr1 kr2 kb =
    let (idx?, σ') := bhFinishStartSpkGen C K σ sid kr1 kr2 kb
  (idx?, { σ' with st := st }) := fun σ st sid kr1 kr2 kb => by
    unfold bhFinishStartSpkGen
    rw [show bhE2EGuard { σ with st := st } sid = bhE2EGuard σ sid from rfl]
    cases σ; cases bhE2EGuard _ sid with
    | none => rfl
    | some val =>
      rcases val with ⟨_, _, ⟨_, _⟩⟩
      cases kr1 <;> cases kr2 <;> (dsimp only; try rfl)
      split_ifs <;> rfl
  induction oa using OracleComp.inductionOn generalizing σH st with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, StateT.run_bind]
    have hstep : (bhE2EDrvImplGenWithTracked initTrack smImpl ki P C K (mkP σH.1.insts.length) q).run
      ({ σH.1 with st := st }, σH.2) =
        (fun ((r, σH'), st') => (r, ({ σH'.1 with st := st' },
          σH'.2))) <$> (((bhKioImplGenTracked initTrack smImpl P C K ki (mkP σH.1.insts.length) q).run σH).run st) := by
      rcases σH with ⟨σ, logs⟩
      rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
      · dsimp only [bhE2EDrvImplGenWithTracked, bhKioImplGenTracked]
        simp only [bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr, StateT.run_bind, StateT.run_pure,
          map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      · dsimp only [bhE2EDrvImplGenWithTracked, bhKioImplGenTracked, bhKioKeyIndTracked]
        cases hOk : bhDrvKiQueryOk P σ.toModelDriverBase kq
        · simp only [show ({ σ with st := st } : BHE2EDrvState S ℓ).toModelDriverBase = σ.toModelDriverBase from rfl,
            hOk, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, map_eq_bind_pure_comp,
            Function.comp_def, pure_bind]
        · cases hRef : bhRefuseCorruptIK σ.instMeta kq
          · simp only [show ({ σ with st := st } : BHE2EDrvState S ℓ).toModelDriverBase = σ.toModelDriverBase from rfl,
              show bhRefuseCorruptIK ({ σ with st := st } : BHE2EDrvState S ℓ).instMeta kq =
              bhRefuseCorruptIK σ.instMeta kq from rfl,
              hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
                stateT_run_lift_tr, stateT_run_liftM_tr, StateT.run_set, StateT.run_modify, StateT.run_pure,
                map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            exact bind_congr fun ⟨r, st'⟩ => by
              dsimp only
              rw [hMir]
          · simp only [show ({ σ with st := st } : BHE2EDrvState S ℓ).toModelDriverBase = σ.toModelDriverBase from rfl,
              show bhRefuseCorruptIK ({ σ with st := st } : BHE2EDrvState S ℓ).instMeta kq =
              bhRefuseCorruptIK σ.instMeta kq from rfl,
              hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
                StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      · dsimp only [bhE2EDrvImplGenWithTracked, bhKioImplGenTracked, bhKioStartGenTracked,
          bhE2ELocalStartGenWithSessionTracked]
        simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM_tr, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, show bhE2EGuard { σ with st := st } sid = bhE2EGuard σ sid from rfl]
        cases bhE2EGuard σ sid with
        | none => simp only [StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
        | some val =>
          rcases val with ⟨_, _, ⟨_, _⟩⟩
          simp only [stateT_run_lift_tr, StateT.run_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
            pure_bind]
          refine bind_congr fun ⟨kr1, st1⟩ => ?_; cases kr1 with
          | drKeyResp dk =>
            simp only [stateT_run_lift_tr, bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr, StateT.run_bind,
              StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
            exact bind_congr fun ⟨kr2, st2⟩ => bind_congr fun kb => by
              dsimp only
              rw [hFin]
          | _ => simp only [StateT.run_pure, pure_bind]
      · dsimp only [bhE2EDrvImplGenWithTracked, bhKioImplGenTracked, bhKioSmTracked]
        simp only [StateT.run_bind, StateT.run_get, bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr,
          StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        rw [bhE2EStepLocalSmTracked_with_st initTrack smImpl (σ, logs) st i sq]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    change ((bhE2EDrvImplGenWithTracked initTrack smImpl ki P C K (mkP σH.1.insts.length) q).run
      ({ σH.1 with st := st }, σH.2) >>= _) = _
    rw [hstep]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨⟨r, σH'⟩, st'⟩ => by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH' st'

private theorem simulateQ_bhKioImplPrefixTracked_kioKind_run {α St : Type}
    (initTrack : SampledSessionKey → τ) (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
      (kioImpl : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT St ProbComp)) (mkP : BHDrvPrefixKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ × List τ) (st : St) :
    (simulateQ (kioFullImpl kioImpl) ((simulateQ (bhKioImplPrefixTracked initTrack smImpl P C K
      (kioKind S) mkP) oa).run σH)).run st =
      (((simulateQ (bhKioImplPrefixTracked initTrack smImpl P C K kioImpl mkP) oa).run σH).run st) := by
  induction oa using OracleComp.inductionOn generalizing σH st with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    simp only [simulateQ_bind, StateT.run_bind]
    have hstep : (simulateQ (kioFullImpl kioImpl) ((bhKioImplGenTracked initTrack smImpl P C K (kioKind S)
      (mkP σH.1.insts.length) q).run σH)).run st =
        ((bhKioImplGenTracked initTrack smImpl P C K kioImpl (mkP σH.1.insts.length) q).run σH).run st := by
      rcases σH with ⟨σ, logs⟩
      rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
      · dsimp only [bhKioImplGenTracked]
        simp only [bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr, simulateQ_bind, StateT.run_bind,
          simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
        rw [simulateQ_kioFullImpl_liftM_run]
        rfl
      · dsimp only [bhKioImplGenTracked, bhKioKeyIndTracked]
        cases hOk : bhDrvKiQueryOk P σ.toModelDriverBase kq
        · simp only [hOk, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
            pure_bind, simulateQ_pure]
        · cases hRef : bhRefuseCorruptIK σ.instMeta kq <;>
            simp only [hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
              stateT_run_lift_tr, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
              simulateQ_kioFullImpl_kioKind, simulateQ_pure]
      · dsimp only [bhKioImplGenTracked, bhKioStartGenTracked]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        cases bhE2EGuard σ sid with | none => simp only [StateT.run_pure, simulateQ_pure] | some val =>
          rcases val with ⟨_, _, ⟨_, _⟩⟩
          simp only [stateT_run_lift_tr, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind,
            simulateQ_kioFullImpl_kioKind]
          refine bind_congr fun ⟨kr1, _⟩ => ?_; cases kr1 with
          | drKeyResp dk =>
            simp only [stateT_run_lift_tr, bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr, StateT.run_bind,
              StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_kioFullImpl_kioKind,
              simulateQ_pure]
            refine bind_congr fun ⟨kr2,
              st2⟩ => ?_; rw [simulateQ_kioFullImpl_liftM_run kioImpl (mkP σ.insts.length
              (.drKeyResp dk) kr2) st2]; simp only [stateT_run_lift_tr, bind_assoc, pure_bind]
          | _ => simp only [StateT.run_pure, simulateQ_pure]
      · dsimp only [bhKioImplGenTracked, bhKioSmTracked]
        simp only [StateT.run_bind, StateT.run_get, bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
        rw [simulateQ_kioFullImpl_liftM_run kioImpl (bhE2EStepLocalSmTracked initTrack smImpl (σ, logs) i sq) st]
        simp only [stateT_run_lift_tr, bind_assoc, pure_bind]
    change (simulateQ (kioFullImpl kioImpl) ((bhKioImplGenTracked initTrack smImpl P C K (kioKind S)
      (mkP σH.1.insts.length) q).run σH)).run st >>= _ = _
    rw [hstep]
    exact bind_congr fun p => ih p.1.1 p.1.2 p.2

private theorem bhE2EGuard_eq_some_props_tr {σ : BHE2EDrvState S ℓ} {sid : SignalPqxdh.SessionId S}
    {hdr : SignalPqxdh.HandshakeHdr} {bnd : SignalPqxdh.PreKeyBundleInput} {u : Fin S.N_id} {j' : Fin S.N_recv}
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j'))) :
    (sid, bnd, hdr) ∈ (bhToDrvStateLocal σ).sends ∧ (∃ pk, ((u, j'),
      pk) ∈ (bhToDrvStateLocal σ).bundles) ∧ (∀ d ∈ (bhToDrvStateLocal σ).insts, d.hdr.ekAPk ≠ hdr.ekAPk) := by
  unfold bhE2EGuard at hG
  by_cases h1 : (σ.insts.any (fun d => d.sid == sid)) = true
  · simp [h1] at hG
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hG
  cases hs : σ.sends.find? (fun (s, _, _) => s == sid) with | none => simp [hs] at hG | some se =>
    rcases se with ⟨sid0, bnd0, hdr0⟩
    rw [hs] at hG
    dsimp only at hG
    by_cases h2 : (σ.insts.any (fun d => d.hdr.ekAPk == hdr0.ekAPk)) = true
    · simp [h2] at hG
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hG
    cases hb : σ.bundles.find? (fun ((_, j), (spkB,
      pqspkB)) => spkB == bnd0.spkB && pqspkB == bnd0.pqspkB && hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId ==
      UInt32.ofNat j.val) with
    | none => simp [hb] at hG
    | some be =>
      rcases be with ⟨⟨u0, j0⟩, ⟨spkB0, pqspkB0⟩⟩
      rw [hb] at hG
      dsimp only at hG
      split_ifs at hG
      simp only [Option.some.injEq, Prod.mk.injEq] at hG
      rcases hG with ⟨rfl, rfl, rfl, rfl⟩
      have hsid0 : sid0 = sid := beq_iff_eq.mp (by simpa using List.find?_some hs)
      subst hsid0
      exact ⟨List.mem_of_find?_eq_some hs, ⟨spkB0, List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hb, rfl⟩⟩,
        fun d hd hEq => by rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩; exact h2 (List.any_eq_true.mpr ⟨d0, hd0, beq_iff_eq.mpr hEq⟩)⟩

private theorem bhE2EStepLocalSmTracked_preserves_tagSync1KeyReal (initTrack : SampledSessionKey → τ)
    (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (i : ℕ)
      (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σH : BHE2EDrvState S ℓ ×
      List τ) (lst : KeyInd1KeyLazyState S) (hSync : DrvTagSyncInv1KeyReal P (bhToDrvStateLocal σH.1) lst)
    {p : BHE2ESmResp ℓ ×
      BHE2EDrvStateTracked τ S ℓ} (hp : p ∈ support (bhE2EStepLocalSmTracked initTrack smImpl σH i sq)) :
    DrvTagSyncInv1KeyReal P (bhToDrvStateLocal p.2.1) lst := by
  rcases σH with ⟨σ, logs⟩
  unfold bhE2EStepLocalSmTracked at hp
  dsimp only at hp
  by_cases hClean : (!bhE2EDrvInstClean σ i) = true
  · simp only [hClean, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hSync
  simp only [hClean, Bool.false_eq_true, ↓reduceIte] at hp
  cases hi : σ.insts[i]? with
  | none =>
    simp only [hi, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hSync
  | some d =>
  cases him : σ.instMeta[i]? with
  | none =>
    simp only [hi, him, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hSync
  | some im =>
  simp only [hi, him] at hp
  by_cases hCorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d) = true
  · simp only [hCorr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hSync
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hp
  cases hd : d.gs with
  | none =>
    simp only [hd, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hSync
  | some gs =>
  simp only [hd] at hp
  have hRun : ∀ q', p ∈ support (do
      let tr₀ := (logs[i]?).getD (initTrack default)
      let ((r, gs'), log') ← ((smImpl d q').run gs).run tr₀
      let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
      return (bhPackSmResp q' r, ({ σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' }, logs.set i log'))) →
      DrvTagSyncInv1KeyReal P (bhToDrvStateLocal p.2.1) lst := fun q' hp' => by
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp'
    rcases hp' with ⟨⟨⟨r, gs'⟩, log'⟩, _, rfl⟩
    refine ⟨hSync.core, hSync.sends_sess, hSync.bundles_spk, fun k hk => ?_⟩
    rcases hSync.cache_insts k hk with ⟨d1, hd1, e, he, hk_eq, hek_eq⟩
    rcases List.mem_map.mp hd1 with ⟨d0, hd0, rfl⟩
    rcases List.mem_iff_getElem.mp hd0 with ⟨idx, hidx, rfl⟩
    have hidx' : idx < (σ.insts.set i { d with gs := some gs' }).length := by simpa using hidx
    by_cases hEq : i = idx
    · subst hEq
      have hd_eq : σ.insts[i] = d := Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hi)
      exact ⟨bhToDrvInstLocal { d with gs := some gs' }, List.mem_map.mpr ⟨_, List.mem_iff_getElem.mpr ⟨i,
        hidx', by simp⟩, rfl⟩, e, he, hk_eq, by simpa [bhToDrvInstLocal, hd_eq] using hek_eq⟩
    · exact ⟨bhToDrvInstLocal σ.insts[idx], List.mem_map.mpr ⟨_, List.mem_iff_getElem.mpr ⟨idx,
        hidx', by simp [List.getElem_set_ne hEq]⟩, rfl⟩, e, he, hk_eq, hek_eq⟩
  rcases sq with (((_ | _) | ⟨pty, c⟩) | ⟨pty, c⟩) | _
  · exact hRun _ hp
  · exact hRun _ hp
  · cases pty <;> (dsimp only at hp; split_ifs at hp <;> first | (simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync) | exact hRun _ hp | (cases hDec : bhDecodePreKeyMsgE c <;> simp only [hDec] at hp <;> first | (simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync) | exact hRun _ hp | (split_ifs at hp <;> first | exact hRun _ hp | (simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync))))
  · cases pty <;> (dsimp only at hp; split_ifs at hp <;> first | (simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync) | exact hRun _ hp | (cases hDec : bhDecodePreKeyMsgE c <;> simp only [hDec] at hp <;> first | exact hRun _ hp | (split_ifs at hp <;> first | exact hRun _ hp | (simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hSync))))
  · exact hRun _ hp

private theorem bhToDrvStateLocal_bhE2EMirror (σ : BHE2EDrvState S ℓ)
    (kq : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) :
    bhToDrvStateLocal (bhE2EMirror σ kq r) = drvMirror (bhToDrvStateLocal σ) kq r := by
  cases kq <;> cases r <;> rfl

private theorem bhKioStartGenTracked_run_succ
    (initTrack : SampledSessionKey → τ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (σ : BHE2EDrvState S ℓ) (logs : List τ) (lst : KeyInd1KeyLazyState S)
    (sid : SignalPqxdh.SessionId S) (hdr : SignalPqxdh.HandshakeHdr)
    (bnd : SignalPqxdh.PreKeyBundleInput) (u : Fin S.N_id) (j' : Fin S.N_recv)
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j')))
    (rootKey spkSk : SignalPqxdh.Bytes) (base_t base_after : SignalPqxdh.KeyIndState S)
    (hSpkLen : spkSk.length = 32)
    (hTestRun : ∀ rc, lst.randCache.map Prod.fst = rc.map Prod.fst →
      (pqxdhKeyIndTagImpl1KeyReal false false S P (.testSession sid)).run { lst with randCache := rc } =
      (do let dk ← SignalPqxdh.sampleDRKey96
          return (.drKeyResp dk, { base := base_t, randCache := (rootKey, dk) :: rc })))
    (hRevRun : ∀ rc,
      (pqxdhKeyIndTagImpl1KeyReal false false S P (.revealSpkSk u j')).run { base := base_t, randCache := rc } =
      pure (.spkSkResp spkSk, { base := base_after, randCache := rc }))
    (mkKB : ModelDriverKeyBitGen) (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (hrc : lst.randCache.map Prod.fst = rc.map Prod.fst) :
    ((bhKioStartGenTracked initTrack C K (pqxdhKeyIndTagImpl1KeyReal false false S P) mkKB sid).run (σ,
      logs)).run { lst with randCache := rc } =
    (do let dk ← SignalPqxdh.sampleDRKey96; let kb ← mkKB (.drKeyResp dk) (.spkSkResp spkSk)
        let p := bhFinishStartSpkSuccLocal C K σ sid hdr bnd (u, j') spkSk kb
        pure ((p.1, (p.2, logs ++ [initTrack kb.1])), { base := base_after, randCache := (rootKey, dk) :: rc })) := by
  unfold bhKioStartGenTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hG, stateT_run_lift_tr, bind_assoc]
  rw [hTestRun rc hrc]
  simp only [bind_assoc, pure_bind, StateT.run_bind, stateT_run_lift_tr]
  refine prob_bind_congr_of_support SignalPqxdh.sampleDRKey96 _ _ fun dk hdk => ?_
  rw [hRevRun ((rootKey, dk) :: rc)]
  rcases lengths_of_mem_support_sampleDRKey96 hdk with ⟨hrk, hck, hpqr⟩
  have hFin : ∀ kb, bhFinishStartSpkGen C K σ sid (.drKeyResp dk) (.spkSkResp spkSk) kb =
    bhFinishStartSpkSuccLocal C K σ sid hdr bnd (u, j') spkSk kb := fun kb => by
    unfold bhFinishStartSpkGen bhFinishStartSpkSuccLocal
    simp only [hG, hrk, hck, hpqr, hSpkLen, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hFst : ∀ kb, (bhFinishStartSpkSuccLocal C K σ sid hdr bnd (u, j') spkSk kb).1 = some σ.insts.length :=
    fun _ => rfl
  simp only [pure_bind, stateT_run_lift_tr, bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr,
    StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc, hFin]
  exact bind_congr fun kb => by
    simp only [hFst, Option.isSome_some, ↓reduceIte]

private theorem bhKioStartGenTracked_run_none
    (initTrack : SampledSessionKey → τ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (σ : BHE2EDrvState S ℓ) (logs : List τ) (lst : KeyInd1KeyLazyState S)
    (sid : SignalPqxdh.SessionId S) (hG : bhE2EGuard σ sid = none)
    (mkKB : ModelDriverKeyBitGen) :
    ((bhKioStartGenTracked initTrack C K (pqxdhKeyIndTagImpl1KeyReal false false S P) mkKB sid).run (σ,
      logs)).run lst = pure ((none, (σ, logs)), lst) := by
  unfold bhKioStartGenTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hG, StateT.run_pure]

private theorem bhKioStartGenTracked_run_not_fresh
    (initTrack : SampledSessionKey → τ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (σ : BHE2EDrvState S ℓ) (logs : List τ) (lst : KeyInd1KeyLazyState S)
    (sid : SignalPqxdh.SessionId S) (hdr : SignalPqxdh.HandshakeHdr)
    (bnd : SignalPqxdh.PreKeyBundleInput) (u : Fin S.N_id) (j' : Fin S.N_recv)
    (hG : bhE2EGuard σ sid = some (hdr, bnd, (u, j')))
    (hNotFresh : (!SignalPqxdh.isKeyIndSessionTestable lst.base sid) = true)
    (mkKB : ModelDriverKeyBitGen) (rc : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)) :
    ((bhKioStartGenTracked initTrack C K (pqxdhKeyIndTagImpl1KeyReal false false S P) mkKB sid).run (σ,
      logs)).run { lst with randCache := rc } = pure ((none, (σ, logs)), { lst with randCache := rc }) := by
  unfold bhKioStartGenTracked
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hG, stateT_run_lift_tr, bind_assoc,
    pqxdhKeyIndTagImpl1KeyReal_testSession_of_not_fresh false P sid lst hNotFresh rc, StateT.run_pure]

private theorem bhMkPrefixLazy_eq_exact_of_ne (k : ℕ) (b_k : Bool) (len : ℕ)
    (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes) (hSlotF : (len == k) = false) :
    bhMkPrefixLazy k b_k len (.drKeyResp dk) (.spkSkResp spkSk) =
      bhMkPrefixExact k b_k len (.drKeyResp dk) (.spkSkResp spkSk) := by
  unfold bhMkPrefixLazy bhMkPrefixExact
  simp only [hSlotF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalDist_bhKioImplPrefixTracked_startDR_slot
    (k : ℕ) (b_k : Bool) (σ : BHE2EDrvState S ℓ) (spkSk : SignalPqxdh.Bytes)
    (hSpkLen : spkSk.length = 32) (hSlot : (σ.insts.length == k) = true)
    (fLazy fExact : SignalPqxdh.DRKey → SampledSessionKey × Bool → ProbComp Bool)
    (cont : SampledSessionKey → ProbComp Bool)
    (hL_ih : ∀ dk ∈ support SignalPqxdh.sampleDRKey96, ∀ k_fresh,
      𝒟[fLazy dk (k_fresh, b_k)] = 𝒟[cont k_fresh])
    (hR_ih : ∀ dk ∈ support SignalPqxdh.sampleDRKey96, ∀ ac,
      𝒟[fExact dk (keySOf dk ac, b_k)] = 𝒟[cont (keySOf dk ac)]) :
    𝒟[SignalPqxdh.sampleDRKey96 >>= fun dk =>
        bhMkPrefixLazy k b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>= fLazy dk] =
    𝒟[SignalPqxdh.sampleDRKey96 >>= fun dk =>
        bhMkPrefixExact k b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>= fExact dk] := by
  have hL_step : ∀ dk ∈ support SignalPqxdh.sampleDRKey96,
      𝒟[bhMkPrefixLazy k b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>= fLazy dk] =
      𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= cont] := fun dk hdk => by
    rcases lengths_of_mem_support_sampleDRKey96 hdk with ⟨hrk, hck, hpqr⟩
    rw [show bhMkPrefixLazy k b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) =
        (do let _ ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
            return (k_fresh, b_k)) by
      unfold bhMkPrefixLazy
      simp only [hrk, hck, hpqr, hSpkLen, hSlot, beq_self_eq_true, Bool.and_self, ↓reduceIte]]
    simp only [bind_assoc, pure_bind, OracleComp.evalDist_bind_const]
    exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun k_fresh _ => hL_ih dk hdk k_fresh
  have hKeyEq : ∀ dk ac, bhKeySOf dk ac = keySOf dk ac := fun _ _ => rfl
  have hR_step : ∀ dk ∈ support SignalPqxdh.sampleDRKey96,
      𝒟[bhMkPrefixExact k b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) >>= fExact dk] =
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ac => cont (keySOf dk ac)] := fun dk hdk => by
    rw [show bhMkPrefixExact k b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) =
        (do let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256)); return (keySOf dk ac, b_k)) by
      unfold bhMkPrefixExact; simp only [hSlot, ↓reduceIte, hKeyEq]]
    simp only [bind_assoc, pure_bind]
    exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun ac _ => hR_ih dk hdk ac
  rw [OracleComp.evalDist_bind_congr_of_support _ _ _ hL_step, OracleComp.evalDist_bind_const,
    OracleComp.evalDist_bind_congr_of_support _ _ _ hR_step]
  rw [show (SignalPqxdh.sampleDRKey96 >>= fun dk => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
      fun ac => cont (keySOf dk ac)) =
      ((do let dk ← SignalPqxdh.sampleDRKey96
           let ac ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
           return keySOf dk ac) >>= cont) by simp only [bind_assoc, pure_bind],
    evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    evalDist_sampleDRKey96_keySOf_eq_select_keyS, bind_pure]

set_option maxHeartbeats 400000 in
private theorem evalDist_bhKioImplPrefixTracked_tagImpl1KeyReal_Lazy_eq_Exact {α : Type}
    (initTrack : SampledSessionKey → τ) (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (k : ℕ) (b_k : Bool) (oa : OracleComp (unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (lst : KeyInd1KeyLazyState S) (rc2 : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (hSync : DrvTagSyncInv1KeyReal P (bhToDrvStateLocal σH.1) lst) (hCache : lst.randCache.map Prod.fst =
      rc2.map Prod.fst)
    (obs : (α × (BHE2EDrvState S ℓ × List τ)) × KeyInd1KeyLazyState S → ProbComp Bool) (hObs : ∀ x l rc, obs (x,
      { l with randCache := rc }) = obs (x, l)) :
    𝒟[(((simulateQ (bhKioImplPrefixTracked initTrack smImpl P C K (pqxdhKeyIndTagImpl1KeyReal false false S P)
      (bhMkPrefixLazy k b_k)) oa).run σH).run lst) >>= obs] =
    𝒟[(((simulateQ (bhKioImplPrefixTracked initTrack smImpl P C K (pqxdhKeyIndTagImpl1KeyReal false false S P)
      (bhMkPrefixExact k b_k)) oa).run σH).run { lst with randCache := rc2 }) >>= obs] := by
  induction oa using OracleComp.inductionOn generalizing σH lst rc2 with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact congrArg (fun z => 𝒟[z]) (hObs (x, σH) lst rc2).symm
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    have hPref : ∀ mkP, (bhKioImplPrefixTracked initTrack smImpl P C K (pqxdhKeyIndTagImpl1KeyReal false false S P)
        mkP q).run σH =
      (bhKioImplGenTracked initTrack smImpl P C K (pqxdhKeyIndTagImpl1KeyReal false false S P)
        (mkP σH.1.insts.length) q).run σH := fun _ => rfl
    rw [hPref, hPref]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · dsimp only [bhKioImplGenTracked]
      simp only [bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr, StateT.run_bind, StateT.run_pure, bind_assoc,
        pure_bind]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ => ih x σH lst rc2 hSync hCache)
    · rcases σH with ⟨σ, logs⟩
      dsimp only [bhKioImplGenTracked, bhKioKeyIndTracked]
      cases hOk : bhDrvKiQueryOk P σ.toModelDriverBase kq
      · simp only [hOk, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
        exact ih .noneResp (σ, logs) lst rc2 hSync hCache
      · cases hRef : bhRefuseCorruptIK σ.instMeta kq
        · have hNe : ∀ sid, kq ≠ .testSession sid := fun sid h => by subst h; simp [bhDrvKiQueryOk] at hOk
          have ⟨hRunEq,
            hInv⟩ := pqxdhKeyIndTagImpl1KeyReal_non_test_sync false P kq hNe (bhToDrvStateLocal σ) lst hSync rc2
          simp only [hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
            stateT_run_lift_tr, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, hRunEq,
            map_eq_bind_pure_comp, Function.comp_def]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨r, l1⟩ hMem => ?_
          have hToM := bhToDrvStateLocal_bhE2EMirror σ kq r
          rcases hInv r l1 hMem with ⟨hSync', hl1_rc⟩
          rw [← hToM] at hSync'
          exact ih r _ l1 rc2 hSync' (by rw [hl1_rc, hCache])
        · simp only [hOk, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
            StateT.run_pure, pure_bind]
          exact ih .noneResp (σ, logs) lst rc2 hSync hCache
    · rcases σH with ⟨σ, logs⟩
      dsimp only [bhKioImplGenTracked]
      cases hG : bhE2EGuard σ sid with
      | none =>
        rw [bhKioStartGenTracked_run_none initTrack P C K σ logs lst sid hG,
          bhKioStartGenTracked_run_none initTrack P C K σ logs { lst with randCache := rc2 } sid hG]
        simp only [pure_bind]
        exact ih none (σ, logs) lst rc2 hSync hCache
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j'⟩⟩
        cases hNotFresh : (!SignalPqxdh.isKeyIndSessionTestable lst.base sid) with
        | true =>
          have hLstEta : ({ lst with randCache := lst.randCache } : KeyInd1KeyLazyState S) = lst := rfl
          have hL := bhKioStartGenTracked_run_not_fresh initTrack P C K σ logs lst sid hdr bnd u j' hG
            hNotFresh (bhMkPrefixLazy k b_k σ.insts.length) lst.randCache
          rw [hLstEta] at hL
          rw [hL, bhKioStartGenTracked_run_not_fresh initTrack P C K σ logs lst sid hdr bnd u j' hG
            hNotFresh (bhMkPrefixExact k b_k σ.insts.length) rc2]
          simp only [pure_bind]
          exact ih none (σ, logs) lst rc2 hSync hCache
        | false =>
          rcases bhE2EGuard_eq_some_props_tr hG with ⟨hsend, hbnd, hinst⟩
          rcases tagImpl1KeyReal_startDR_steps P sid
            (bhToDrvStateLocal σ) lst hSync hsend hbnd hinst hNotFresh with ⟨rootKey, spkSk, base_t, base_after,
            hSpkLen, hTestRun, hRevRun, hSyncAfter⟩
          have hRun := bhKioStartGenTracked_run_succ initTrack P C K σ logs lst sid hdr bnd u j' hG
            rootKey spkSk base_t base_after hSpkLen hTestRun hRevRun
          have hSyncA : ∀ dk ∈ support SignalPqxdh.sampleDRKey96, ∀ kb,
            DrvTagSyncInv1KeyReal P (bhToDrvStateLocal (bhFinishStartSpkSuccLocal C K σ sid hdr bnd (u,
            j') spkSk kb).2) { base := base_after, randCache := (rootKey, dk) :: lst.randCache } := fun dk hdk kb =>
            hSyncAfter dk hdk _
              (bhToDrvInstLocal
              { sid, hdr, idA := bhIdKeyOf hdr.ikAPk, idB := bhIdKeyOf bnd.ikB, spkCoins := bhBytesWord spkSk, gs := some (initState (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (bhIdKeyOf hdr.ikAPk) (bhIdKeyOf bnd.ikB)) ℓ (bhBytesWord spkSk)).sendPart kb.1 kb.2) }) rfl rfl (by dsimp only [bhToDrvStateLocal, bhFinishStartSpkSuccLocal]; rw [List.map_append, List.map_singleton]) rfl
          have hLstEta : ({ lst with randCache := lst.randCache } : KeyInd1KeyLazyState S) = lst := rfl
          have hL := hRun (bhMkPrefixLazy k b_k σ.insts.length) lst.randCache rfl
          rw [hLstEta] at hL
          rw [hL, hRun (bhMkPrefixExact k b_k σ.insts.length) rc2 hCache]
          simp only [bind_assoc, pure_bind]
          by_cases hSlot : (σ.insts.length == k) = true
          · let cont : SampledSessionKey → ProbComp Bool := fun k_fresh =>
              let p := bhFinishStartSpkSuccLocal C K σ sid hdr bnd (u, j') spkSk (k_fresh, b_k)
              (((simulateQ (bhKioImplPrefixTracked initTrack smImpl P C K (pqxdhKeyIndTagImpl1KeyReal false false S P)
                (bhMkPrefixExact k b_k)) (mx p.1)).run (p.2,
                logs ++ [initTrack k_fresh])).run { base := base_after, randCache := (rootKey, default) :: rc2 }) >>=
                obs
            exact evalDist_bhKioImplPrefixTracked_startDR_slot k b_k σ spkSk
              hSpkLen hSlot _ _ cont
              (fun dk hdk k_fresh =>
                ih _ _ { base := base_after, randCache := (rootKey, dk) :: lst.randCache } ((rootKey,
                  default) :: rc2) (hSyncA dk hdk (k_fresh, b_k)) (by simp only [List.map_cons, hCache]))
              (fun dk hdk ac => by
                dsimp only [cont]
                let p := bhFinishStartSpkSuccLocal C K σ sid hdr bnd (u, j') spkSk (keySOf dk ac, b_k)
                have h1 := ih p.1 (p.2, logs ++ [initTrack (keySOf dk ac)])
                  { base := base_after, randCache := (rootKey, dk) :: lst.randCache } ((rootKey,
                    dk) :: rc2) (hSyncA dk hdk (keySOf dk ac, b_k)) (by simp only [List.map_cons, hCache])
                have h2 := ih p.1 (p.2, logs ++ [initTrack (keySOf dk ac)])
                  { base := base_after, randCache := (rootKey, dk) :: lst.randCache } ((rootKey,
                    default) :: rc2) (hSyncA dk hdk (keySOf dk ac, b_k)) (by simp only [List.map_cons, hCache])
                exact h1.symm.trans h2)
          · have hSlotF : (σ.insts.length == k) = false := Bool.eq_false_iff.mpr hSlot
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dk hdk => ?_
            rw [bhMkPrefixLazy_eq_exact_of_ne k b_k σ.insts.length dk spkSk hSlotF]
            exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun kb _ =>
              ih _ _ { base := base_after, randCache := (rootKey, dk) :: lst.randCache } ((rootKey,
              dk) :: rc2) (hSyncA dk hdk kb) (by simp only [List.map_cons, hCache])
    · dsimp only [bhKioImplGenTracked, bhKioSmTracked]
      simp only [StateT.run_bind, StateT.run_get, bhKioDrvMTracked_run_liftM, stateT_run_liftM_tr, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨sr,
        σH'⟩ hSm => ih (bhUnpackSmResp sq sr) σH' lst rc2
        (bhE2EStepLocalSmTracked_preserves_tagSync1KeyReal initTrack smImpl P i sq σH lst hSync hSm) hCache

/-- Unconditional lazy-vs-exact prefix equivalence at `SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P`
for arbitrary per-session tracked `(τ, initTrack, smImpl)`. -/
theorem evalDist_bhPrefixLazyFullExpWithTracked_1KeyReal_eq_bhPrefixExactFullExpWithTracked
    (initTrack : SampledSessionKey → τ) (smImpl : BHModelInst S ℓ →
      QueryImpl (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp)))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (k : ℕ) (b_k : Bool) (B : OracleComp (unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    𝒟[bhPrefixLazyFullExpWithTracked initTrack smImpl (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) P C K k b_k B] =
    𝒟[bhPrefixExactFullExpWithTracked initTrack smImpl (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) P C K k b_k B] := by
  let P' : SignalPqxdh.Primitives := { P with sigPkGen := P.x25519Base }
  have hKi : SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P = CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal S P' :=
    (show SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P = SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P' by funext q; cases q <;> rfl).trans (signalPqxdh_pqxdhKeyIndImpl1KeyReal_eq S P' rfl)
  have hImpl : ∀ ki mkP, bhE2EDrvImplPrefixWithTracked initTrack smImpl ki P C K mkP =
    bhE2EDrvImplPrefixWithTracked initTrack smImpl ki P' C K mkP := fun ki mkP => by
    have hOk : bhDrvKiQueryOk (S := S) P = bhDrvKiQueryOk (S := S) P' := by
      funext base kq
      cases kq <;> rfl
    funext q
    unfold bhE2EDrvImplPrefixWithTracked bhE2EDrvImplGenWithTracked
    simp only [hOk]
  have hObs : bhComposedPostObsSessionTracked (τ := τ) (S := S) (ℓ := ℓ) P = bhComposedPostObsSessionTracked P' := rfl
  let g : (Bool × (BHE2EDrvState S ℓ × List τ)) → Bool → ProbComp Bool := fun ⟨b',
    σH⟩ clean => if !clean then $ᵗ Bool else
    return (if bhE2EDrvWon σH.1 true then true else if bhE2EDrvWon σH.1 false then false else b')
  have hLift : ∀ mkP,
    𝒟[(simulateQ (bhE2EDrvImplPrefixWithTracked initTrack smImpl
    (CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal S P') P' C K mkP) B).run ({},
    []) >>= bhComposedPostObsSessionTracked P'] =
      𝒟[(((simulateQ (bhKioImplPrefixTracked initTrack smImpl P' C K
        (pqxdhKeyIndTagImpl1KeyReal false false S P') mkP) B).run ({},
        [])).run (KeyInd1KeyLazyState.empty S)) >>= fun (a, lst) => g a (composedClean P' lst.base)] := fun mkP => by
    let oa := (simulateQ (bhKioImplPrefixTracked initTrack smImpl P' C K (kioKind S) mkP) B).run ({}, [])
    have h1 : 𝒟[(simulateQ (bhE2EDrvImplPrefixWithTracked initTrack smImpl
      (CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal S P') P' C K mkP) B).run ({},
      []) >>= bhComposedPostObsSessionTracked P'] =
        𝒟[(simulateQ (kioFullImpl (CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal S P')) oa).run
          (SignalPqxdh.KeyIndState.empty S false) >>= fun (a, st) => g a (composedClean P' st)] := by
      unfold bhComposedPostObsSessionTracked bhComposedPostObs
      have hRun := simulateQ_bhE2EDrvImplPrefixWithTracked_eq_bhKioImplPrefixTracked initTrack smImpl
        (CryptoVerification.E2E.pqxdhKeyIndImpl1KeyReal S P') P' C K mkP B ({},
        []) (SignalPqxdh.KeyIndState.empty S false)
      dsimp only at hRun
      rw [hRun, ← simulateQ_bhKioImplPrefixTracked_kioKind_run]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
    exact h1.trans ((evalDist_simulateQ_pqxdhKeyIndImpl1KeyReal_false_eq_tagImpl P' oa g).trans
      (by rw [simulateQ_bhKioImplPrefixTracked_kioKind_run]))
  unfold bhPrefixLazyFullExpWithTracked bhPrefixExactFullExpWithTracked
  rw [hKi, hImpl, hImpl, hObs, hLift, hLift]
  exact evalDist_bhKioImplPrefixTracked_tagImpl1KeyReal_Lazy_eq_Exact initTrack smImpl P' C K k b_k B ({},
    []) (KeyInd1KeyLazyState.empty S) (KeyInd1KeyLazyState.empty S).randCache
    (DrvTagSyncInv1KeyReal.empty P') rfl (fun (a, lst) => g a (composedClean P' lst.base)) (fun _ _ _ => rfl)

end TrackedPrefixLazy1Key

/-- Unconditional lazy-vs-exact prefix equivalence directly on
`MainHaltedPrefixCore.bhPrefixLazyFullExpWithSessionTracked` and
`MainHaltedPrefixCore.bhPrefixExactFullExpWithSessionTracked`. -/
theorem evalDist_bhPrefixLazyFullExpWithSessionTracked_1KeyReal_eq_bhPrefixExactFullExpWithSessionTracked
    {τ : Type} {ℓ : ℕ} (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    𝒟[bhPrefixLazyFullExpWithSessionTracked T S (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) P C K qep decT encT k b_k B] =
    𝒟[bhPrefixExactFullExpWithSessionTracked T S
      (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) P C K qep decT encT k b_k B] := by
  have hImpl : ∀ (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (mkP : BHDrvPrefixKeyBitGen),
      bhE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT mkP =
      bhE2EDrvImplPrefixWithTracked T.init (fun d =>
        oracleImplRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins) (2 +
        1) qep (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT)) ki P C K mkP :=
        fun ki mkP => by
    funext q
    ext σH
    dsimp only [bhE2EDrvImplPrefixWithSessionTracked, bhE2EDrvImplPrefixWithTracked]
    rcases q with _ | ((kq | ⟨⟨_⟩⟩) | ⟨i, sq⟩)
    · rfl
    · cases kq <;> rfl
    · rfl
    · dsimp only [bhE2EDrvImplGenWithSessionTracked, bhE2EDrvImplGenWithTracked]
      have hStep : ∀ s : BHE2EDrvState S ℓ × List τ, bhE2EStepLocalSmSessionTracked T C K qep decT encT s i sq =
        bhE2EStepLocalSmTracked T.init (fun d =>
        oracleImplRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins) (2 +
        1) qep (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT)) s i sq := fun ⟨_,
        _⟩ => rfl
      simp only [hStep]
  simp only [bhPrefixLazyFullExpWithSessionTracked, bhPrefixExactFullExpWithSessionTracked, hImpl]
  exact evalDist_bhPrefixLazyFullExpWithTracked_1KeyReal_eq_bhPrefixExactFullExpWithTracked T.init _ P C K k b_k B

end Computational.Proofs.LibsignalCli.MainHaltedLazy1Key
