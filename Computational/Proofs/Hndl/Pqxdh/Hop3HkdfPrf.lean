/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
public import Computational.Proofs.Hndl.Pqxdh.PrimSimBase
import Computational.Proofs.GameHop.Rnd
import ProofLib.Solvers

/-!
# Hop 2 → Hop 3: Concrete HKDF-SHA256 PRF Hybrid (`HkdfPrf`)

Proves `evalDist_kemHybridFull_eq_prfHybrid0`, defines the straight-line non-rewinding PRF
reduction `hndlHkdfPrfRed S b A : HkdfPrfAdv` (`hndlHkdfPrfRed_bounded`), and establishes
`hop3_hkdfPrf_bound`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh (AcceptKeysInput BoundedAdv Bytes DRKey HandshakeHdr KeyIndAdversary
  KeyIndInitiatorEntry KeyIndQuery KeyIndResponse KeyIndState PreKeyBundleInput PrimBaseSpec
  Primitives PrincipalEntry QueryBudget SessionId Setup SpkBundleEntry buildSecrets
  checkAndMarkKyberBaseKeySeen checkBundleProvenance encodeEC encodeKEM findHonestPrincipal
  isHonestUncorruptedPeer keyIndPartnerRandKey? keyIndSpec koskBundleOk koskSenderOk
  primBaseImpl recordKeyIndResp resolveSigPk sampleBytes32 sampleCoins32 sampleDRKey96
  sampleKemKeyGen sampleScalar32)
open MeasureTheory (Measure lintegral_congr lintegral_mono lintegral_add_right measure_ne_top)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (HkdfPrf HkdfPrfAdv allTestedCleanHndl
  buildDhPrefix buildSecrets_eq_prefix_append hkdfPrfExp hkdfPrfSpec hndlRedPrimBudget
  pairFlatIdx sendNoOpkFlatIdx sendOpkFlatIdx sendSlotIdx spkFlatIdx)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (boolBias_bind_uniformBool_beq_eq_boolDist
  boolDist_uniformAvg_telescope chalQ embedUnifTo evalDist_sampleFinVec_split_at primChalQ
  sampleFin sampleFinVec simulateQ_embedUnifTo_stateT)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlPrfState HndlTables
  acceptKeysPreChecks badHndlTable evalPrfCache findHonestBundleIdx findHonestCtSlot
  findHonestCtSlotBelow_full hndlKemHybridExp hndlKemHybridExpAt hndlKemHybridExpCoreAt
  hndlKemHybridImpl hndlKemHybridInitiate hndlPrfHybridExp hndlPrfHybridExpAt
  hndlPrfHybridImpl hndlPrfHybridInitiate kemCtAt kemEncAt liftKeyIndToPrf
  pairFlatIdx_pairUnflat pairUnflat pairUnflat_pairFlatIdx sampleHndlTables)
open Computational.Proofs.Hndl.Pqxdh.PrimSimBase (EkVecFn IsCommonQuery IsPrimRightBounded
  KemKeysFn PairVecFn PrinsList SimPure SpkTableInv StateLenInv acceptKeysPreChecksPrim
  acceptKeysPreChecksPrim_bounded acceptKeysPreChecksPrim_simPure allTestedCleanHndlPrim
  allTestedCleanHndlPrim_simPure commonStepPrim commonStepPrim_bounded
  commonStepPrim_sim_hndlKemHybrid commonStep_preserves_invs evalDistEq_bind_bind_swap
  evalDistEq_of_eq evalDistEq_simulateQ_runWithFuel_stateT_rel evalPrim
  findHonestPrincipalPrim findHonestPrincipalPrim_bounded findHonestPrincipalPrim_simPure
  finishInitiatePrim finishInitiatePrim_bounded finishInitiatePrim_simProb
  finishInitiateProb finishInitiateProb_eq_stateT_match finishInitiateProb_state_props
  hasBadPrecompTable hasBadPrecompTable_eq_badHndlTable hndlRedShell_bounded
  hndlStepPrimBudget koskBundleOkPrim koskBundleOkPrim_bounded koskBundleOkPrim_simPure
  koskSenderOkPrim koskSenderOkPrim_bounded koskSenderOkPrim_simPure mapFinPrim
  pqspkB_eq_tbl_of_findHonestBundleIdx recordKeyIndRespPrim recordKeyIndRespPrim_bounded
  recordKeyIndRespPrim_simProb recordKeyIndResp_preserves_spkBundles resolveSigPkPrim
  resolveSigPkPrim_bounded resolveSigPkPrim_simPure runWithFuel sampleKemKeyGenPrim
  simulateQ_chalQ_stateT simulateQ_hndlPrecomp_stateT_bind stateLenInv_acceptNoOPK_tail
  stateLenInv_acceptOPK_tail stateLenInv_empty stateLenInv_finishInitiateProb)

/-! ## 1. Bridge `hndlKemHybridExp S P M A =ᵈ hndlPrfHybridExp S P 0 A` -/

private theorem map_run_simulateQ_stateT_of_step {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {σ₁ σ₂ α : Type} (f : σ₁ → σ₂)
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (hstep : ∀ t s, (fun p => (p.1, f p.2)) <$> (impl₁ t).run s = (impl₂ t).run (f s))
    (oa : OracleComp spec α) (s₀ : σ₁) :
    (fun p => (p.1, f p.2)) <$> (simulateQ impl₁ oa).run s₀ = (simulateQ impl₂ oa).run (f s₀) := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure _ => simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, monadLift_self, StateT.run_bind, map_bind]
    change ((impl₁ t).run s₀ >>= fun a => (fun p => (p.1, f p.2)) <$> (simulateQ impl₁ (k a.1)).run a.2) =
      ((impl₂ t).run (f s₀) >>= fun p => (simulateQ impl₂ (k p.1)).run p.2)
    rw [← hstep t s₀, bind_map_left]
    exact bind_congr fun p => ih p.1 p.2

private theorem liftKeyIndToPrf_run_empty {S : Setup} {α : Type}
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) :
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$> c.run st =
      (liftKeyIndToPrf c).run { base := st, prfCache := [] } := by
  unfold liftKeyIndToPrf
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]

private abbrev prfRespStep {S : Setup} (P : Primitives) (sid : SessionId S)
    (kP : PrincipalEntry) (bP : SpkBundleEntry) (opkPk? : Option Bytes)
    (hdr : HandshakeHdr) (stMid : KeyIndState S) (prins : PrinsList)
    (drKey : DRKey) (cache : List ((Nat × Bytes) × DRKey)) :
    StateT (HndlPrfState S) ProbComp KeyIndResponse := do
  let r ← liftM ((recordKeyIndResp S P {
    sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?, pqspkPk := bP.pqspkPk,
    hdr := hdr, senderHonest := (findHonestPrincipal P prins hdr.ikAPk).isSome,
    drKeyReal := drKey, drKeyRand := drKey }).run stMid)
  set ({ base := r.2, prfCache := cache } : HndlPrfState S)
  match findHonestPrincipal P prins hdr.ikAPk with
  | some _ => return KeyIndResponse.acceptFreshResp | none => return KeyIndResponse.drKeyResp drKey

private theorem hndlPrfHybridInitiate_tail_eq_match {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (pst : HndlPrfState S)
    (prfCache' : List ((Nat × Bytes) × DRKey)) :
    (let hdr : HandshakeHdr := {
        ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId,
        opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
      let honestPeer := isHonestUncorruptedPeer P pst.base.principals bundle.ikB
      let (spkHon, opkHon, pqspkHon) :=
        checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle
      let sessEntry : KeyIndInitiatorEntry S := {
        sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
        peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
        peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
        pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
        drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
      ((match keyIndPartnerRandKey? P pst.base.respSessions sessEntry with
        | some drKeyRand => do
          set ({ base := { pst.base with sessions := { sessEntry with drKeyRand := drKeyRand } :: pst.base.sessions }
                 prfCache := prfCache' } : HndlPrfState S)
          match findHonestPrincipal P pst.base.principals bundle.ikB with
          | some _ => return KeyIndResponse.hdrResp hdr
          | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr
        | none => do
          let drKeyRand ← liftM sampleDRKey96
          set ({ base := { pst.base with sessions := { sessEntry with drKeyRand := drKeyRand } :: pst.base.sessions }
                 prfCache := prfCache' } : HndlPrfState S)
          match findHonestPrincipal P pst.base.principals bundle.ikB with
          | some _ => return KeyIndResponse.hdrResp hdr
          | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr) :
        StateT (HndlPrfState S) ProbComp KeyIndResponse).run pst) =
    (fun p => (p.1, ({ base := p.2, prfCache := prfCache' } : HndlPrfState S))) <$>
      finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal pst.base := by
  unfold finishInitiateProb; dsimp only
  cases keyIndPartnerRandKey? P pst.base.respSessions _ with
  | some _ =>
    simp only [StateT.run_bind, StateT.run_set, pure_bind]
    cases findHonestPrincipal P pst.base.principals bundle.ikB <;> simp [StateT.run_pure]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    refine bind_congr fun _ => ?_
    cases findHonestPrincipal P pst.base.principals bundle.ikB <;> simp [StateT.run_pure]

private theorem hndlKemHybridInitiate_full_toPrf (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) :
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
      (hndlKemHybridInitiate S P (S.N_spk_tot * S.N_send_tot) tbl sid u sSlot bundle).run st =
      (hndlPrfHybridInitiate S P 0 tbl sid u sSlot bundle).run { base := st, prfCache := [] } := by
  unfold hndlKemHybridInitiate hndlPrfHybridInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure]
    | some uP =>
      cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle; · simp [StateT.run_pure]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
          P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
      · simp [StateT.run_pure]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hFin : ∀ kemCt drKey, _ := fun kemCt drKey =>
        (congrArg _ (finishInitiateProb_eq_stateT_match P sid uP.2 bundle (tbl.ekSks sSlot) kemCt drKey st).symm).trans
          (hndlPrfHybridInitiate_tail_eq_match P sid uP.2 bundle (tbl.ekSks sSlot) kemCt drKey { base := st, prfCache := [] } []).symm
      cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
      | none =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
        refine bind_congr fun coins => ?_
        cases P.kemEncaps bundle.pqspkB coins with
        | none => simp [StateT.run_pure]
        | some res => simp only [buildSecrets_eq_prefix_append]; exact hFin res.2 _
      | some bIdx =>
        cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
        | none => simp [hEnc, StateT.run_pure]
        | some res =>
          simp only [hEnc, (pairFlatIdx S bIdx sSlot).isLt, Nat.not_lt_zero, ↓reduceIte, buildSecrets_eq_prefix_append]
          exact hFin res.2 _
  · simp [StateT.run_pure]

private theorem hndlKemHybridAccept_full_toPrf {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (kP : PrincipalEntry) (bP : SpkBundleEntry)
    (opkPk? dh4? : Option Bytes) (hdr : HandshakeHdr) (st stMid : KeyIndState S) :
    let dh1 := P.x25519 bP.spkSk hdr.ikAPk
    let dh2 := P.x25519 kP.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bP.spkSk hdr.ekAPk
    let runBase (ss : Bytes) : StateT (KeyIndState S) ProbComp KeyIndResponse := do
      let drKey := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
      set stMid; recordKeyIndResp S P {
        sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?, pqspkPk := bP.pqspkPk,
        hdr := hdr, senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
        drKeyReal := drKey, drKeyRand := drKey }
      match findHonestPrincipal P st.principals hdr.ikAPk with
      | some _ => return KeyIndResponse.acceptFreshResp | none => return KeyIndResponse.drKeyResp drKey
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
      ((match findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
        | some s => runBase (tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))
        | none => match P.kemDecaps bP.pqspkSk hdr.kemCt with
          | some ss => runBase ss | none => return KeyIndResponse.noneResp).run st) =
    ((match findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
      | some s =>
        let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
        let idx := pairFlatIdx S (spkFlatIdx S kB j) s
        if idx.val < 0 then do
          let res ← liftM (evalPrfCache [] (idx.val, dhPfx))
          prfRespStep P sid kP bP opkPk? hdr stMid st.principals res.1 res.2
        else prfRespStep P sid kP bP opkPk? hdr stMid st.principals (P.hkdfDerive96 (dhPfx ++ tbl.randSs idx)) []
      | none => match P.kemDecaps bP.pqspkSk hdr.kemCt with
        | some ss => prfRespStep P sid kP bP opkPk? hdr stMid st.principals (P.hkdfDerive96 (buildDhPrefix dh1 dh2 dh3 dh4? ++ ss)) []
        | none => return KeyIndResponse.noneResp).run { base := st, prfCache := [] }) := by
  intro dh1 dh2 dh3 runBase
  have hTail : ∀ ss,
      (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$> (runBase ss).run st =
      (prfRespStep P sid kP bP opkPk? hdr stMid st.principals
        (P.hkdfDerive96 (buildDhPrefix dh1 dh2 dh3 dh4? ++ ss)) []).run { base := st, prfCache := [] } := fun ss => by
    simp only [runBase, prfRespStep, buildSecrets_eq_prefix_append, StateT.run_bind, StateT.run_set,
      StateT.run_monadLift, monadLift_self, pure_bind, map_bind, bind_assoc]
    refine bind_congr fun _ => ?_; cases findHonestPrincipal P st.principals hdr.ikAPk <;> simp [StateT.run_pure]
  cases findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
  | some _ => simp only [Nat.not_lt_zero, ↓reduceIte]; exact hTail _
  | none => cases P.kemDecaps bP.pqspkSk hdr.kemCt with
    | none => simp [StateT.run_pure] | some ss => exact hTail ss

private theorem hndlKemHybridImpl_full_toPrf (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    (fun p => (p.1, ({ base := p.2, prfCache := [] } : HndlPrfState S))) <$>
      (hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q).run st =
      (hndlPrfHybridImpl S P 0 tbl q).run { base := st, prfCache := [] } := by
  cases q with
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs; · simp [StateT.run_pure]
    exact hndlKemHybridInitiate_full_toPrf S P tbl _ u _ bundle st
  | acceptOPK kB j o hdr =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> try (simp [StateT.run_pure]; done)
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => simp [StateT.run_pure] | some kP =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => simp [StateT.run_pure] | some bP =>
    cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => simp [StateT.run_pure] | some oP =>
    dsimp only; split_ifs <;> try (simp [StateT.run_pure]; done)
    simp only [findHonestCtSlotBelow_full]
    exact hndlKemHybridAccept_full_toPrf P tbl kB j (.recvOPK kB j o) kP.2 bP.2
      (some oP.2.opkPk) (some (P.x25519 oP.2.opkSk hdr.ekAPk)) hdr st _
  | acceptNoOPK kB j l hdr =>
    dsimp only [hndlKemHybridImpl, hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> try (simp [StateT.run_pure]; done)
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => simp [StateT.run_pure] | some kP =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => simp [StateT.run_pure] | some bP =>
    dsimp only; split_ifs; · simp [StateT.run_pure]
    simp only [findHonestCtSlotBelow_full]
    exact hndlKemHybridAccept_full_toPrf P tbl kB j (.recvNoOPK kB j l) kP.2 bP.2 none none hdr st _
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    exact liftKeyIndToPrf_run_empty _ st

/-- The final KEM hybrid `H_M` (`M = S.N_spk_tot * S.N_send_tot`) has the exact same output
distribution as the initial HKDF-PRF hybrid `F_0`. -/
theorem evalDist_kemHybridFull_eq_prfHybrid0 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    𝒟[hndlKemHybridExp S P (S.N_spk_tot * S.N_send_tot) A] =
      𝒟[hndlPrfHybridExp S P 0 A] := by
  apply EvalDistEq.evalDist_eq
  unfold hndlKemHybridExp hndlPrfHybridExp hndlKemHybridExpAt hndlPrfHybridExpAt hndlKemHybridExpCoreAt
  refine evalDistEq_bind_right_of_mem_support _ fun tbl _ => ?_
  cases badHndlTable P tbl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
    have hSim := map_run_simulateQ_stateT_of_step
      (fun st : KeyIndState S => ({ base := st, prfCache := [] } : HndlPrfState S))
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
        hndlPrfHybridImpl S P 0 tbl)
      (fun q st => by
        rcases q with uq | gq
        · simp [StateT.run_monadLift]
        · exact hndlKemHybridImpl_full_toPrf S P tbl gq st)
      A.run (KeyIndState.empty S secb)
    unfold HndlPrfState.empty
    rw [← hSim, bind_map_left]
  · simp

/-! ## 2. Precomputed ciphertext-slot lookup and straight-line PRF reduction `hndlHkdfPrfRed` -/

/-- Precomputed honest ciphertext-slot lookup (zero primitive queries). -/
@[expose] def findHonestCtSlotPrecomp (S : Setup)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (b : Fin S.N_spk_tot) (ct : Bytes) : Option (Fin S.N_send_tot) :=
  (List.finRange S.N_send_tot).find? fun s =>
    match kemEncs (pairFlatIdx S b s) with
    | some (_, ct') => ct' == ct
    | none => false

private theorem findHonestCtSlotPrecomp_eq {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s)
    (b : Fin S.N_spk_tot) (ct : Bytes) :
    findHonestCtSlotPrecomp S kemEncs b ct = findHonestCtSlot S P tbl b ct := by
  unfold findHonestCtSlotPrecomp findHonestCtSlot
  congr 1; funext s
  have h1 := hCt b s
  cases hc : kemEncs (pairFlatIdx S b s) <;> (rw [hc] at h1; simp [← h1])

/-- Initiator step of `hndlHkdfPrfRed` at target hybrid index `kVal`. -/
@[expose] def hkdfPrfInitStepPrim (S : Setup) (b : QueryBudget)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  let st := pst.base
  if st.sessions.any (fun e => e.sid == sid) then
    pure (.noneResp, pst)
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, pst)
    | some (_, uEntry) =>
      koskBundleOkPrim (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
        (st.opkEntries.take S.N_opk_tot) (st.advKeys.take b.q_total) bundle >>= fun okB =>
      if !okB then
        pure (.noneResp, pst)
      else
        resolveSigPkPrim (st.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
        primChalQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig) >>= fun v1 =>
        primChalQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun v2 =>
        if !(v1 && v2) then
          pure (.noneResp, pst)
        else
          let ekASk := ekSks sSlot
          let ekAPk := ekPks sSlot
          primChalQ (.x25519 uEntry.secIKA0 bundle.spkB) >>= fun dh1 =>
          primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
          primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
          (match bundle.opkB? with
           | none => pure none
           | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
          let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
          (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (_, ct) =>
               if idx.val < kVal then
                 embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
                 pure (some (dk, ct, cache'))
               else if idx.val == kVal then
                 chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
               else
                 primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk =>
                 pure (some (dk, ct, pst.prfCache))
           | none =>
             embedUnifTo sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins) >>= fun kemRes =>
             match kemRes with
             | none => pure none
             | some (ss0, ct) =>
               primChalQ (.hkdfDerive96 (dhPfx ++ ss0)) >>= fun dk =>
               pure (some (dk, ct, pst.prfCache))) >>= fun res? =>
          match res? with
          | none => pure (.noneResp, pst)
          | some (drKeyReal, kemCt, prfCache') =>
            finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st >>= fun (resp, st') =>
            pure (resp, { base := st', prfCache := prfCache' })

/-- Shared post-DH tail for `hkdfPrfAcceptOpkStepPrim` and `hkdfPrfAcceptNoOpkStepPrim`. -/
abbrev hkdfPrfAcceptTailPrim (S : Setup) (kemEncs : PairVecFn S (Option (Bytes × Bytes)))
    (randSs : PairVecFn S Bytes) (kVal : ℕ) (bIdx : Fin S.N_spk_tot) (sid : SessionId S)
    (kP : PrincipalEntry) (bP : SpkBundleEntry) (opkPk? : Option Bytes) (hdr : HandshakeHdr)
    (dhPfx : Bytes) (stMid : KeyIndState S) (pst : HndlPrfState S) (prins : PrinsList) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  (match findHonestCtSlotPrecomp S kemEncs bIdx hdr.kemCt with
   | some s =>
     let idx := pairFlatIdx S bIdx s
     if idx.val < kVal then
       embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun (dk, cache') =>
       pure (some (dk, cache'))
     else if idx.val == kVal then
       chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk => pure (some (dk, pst.prfCache))
     else
       primChalQ (.hkdfDerive96 (dhPfx ++ randSs idx)) >>= fun dk => pure (some (dk, pst.prfCache))
   | none =>
     primChalQ (.kemDecaps bP.pqspkSk hdr.kemCt) >>= fun ss? =>
     match ss? with
     | none => pure none
     | some ss =>
       primChalQ (.hkdfDerive96 (dhPfx ++ ss)) >>= fun dk => pure (some (dk, pst.prfCache))) >>=
  fun dk? =>
  match dk? with
  | none => pure (.noneResp, pst)
  | some (drKey, prfCache') =>
    findHonestPrincipalPrim prins hdr.ikAPk >>= fun hp =>
    recordKeyIndRespPrim {
      sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?,
      pqspkPk := bP.pqspkPk, hdr := hdr, senderHonest := hp.isSome,
      drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
    let pstFinal : HndlPrfState S := { base := stFinal, prfCache := prfCache' }
    match hp with
    | some _ => pure (.acceptFreshResp, pstFinal)
    | none   => pure (.drKeyResp drKey, pstFinal)

/-- `acceptOPK` step of `hndlHkdfPrfRed` at target hybrid index `kVal`. -/
@[expose] def hkdfPrfAcceptOpkStepPrim (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  let st := pst.base
  if !(hdr.spkId == UInt32.ofNat j.val &&
       hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == some (UInt32.ofNat o.val) &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    pure (.noneResp, pst)
  else if st.usedRecvOPK.contains (kB.val, j.val, o.val) then
    pure (.noneResp, pst)
  else
    koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
    if !okS then
      pure (.noneResp, pst)
    else
      match st.principals.find? (fun (idx, _) => idx == kB.val),
            st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)),
            st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
      | some (_, kEntry), some (_, bEntry), some (_, oEntry) =>
        if oEntry.consumed then
          pure (.noneResp, pst)
        else
          let (replayOk, usedTriples') :=
            checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
          let accInp : AcceptKeysInput := {
            ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
            spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
            pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
          acceptKeysPreChecksPrim accInp >>= fun okPre =>
          if !okPre then
            pure (.noneResp, pst)
          else
            primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
            primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
            primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
            primChalQ (.x25519 oEntry.opkSk hdr.ekAPk) >>= fun dh4 =>
            let opkEntries' := st.opkEntries.map (fun (idx, e) =>
              if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
            let stMid : KeyIndState S := { st with
              opkEntries := opkEntries',
              usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
              seenKyberBaseKeys := usedTriples' }
            hkdfPrfAcceptTailPrim S kemEncs randSs kVal (spkFlatIdx S kB j) (.recvOPK kB j o)
              kEntry bEntry (some oEntry.opkPk) hdr (buildDhPrefix dh1 dh2 dh3 (some dh4))
              stMid pst (st.principals.take S.N_id)
      | _, _, _ => pure (.noneResp, pst)

/-- `acceptNoOPK` step of `hndlHkdfPrfRed` at target hybrid index `kVal`. -/
@[expose] def hkdfPrfAcceptNoOpkStepPrim (S : Setup) (b : QueryBudget)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : HandshakeHdr) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S) :=
  let st := pst.base
  if !(hdr.spkId == UInt32.ofNat j.val &&
       hdr.pqspkId == UInt32.ofNat j.val &&
       hdr.opkId? == none &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    pure (.noneResp, pst)
  else if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then
    pure (.noneResp, pst)
  else
    koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
    if !okS then
      pure (.noneResp, pst)
    else
      match st.principals.find? (fun (idx, _) => idx == kB.val),
            st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | some (_, kEntry), some (_, bEntry) =>
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
        let accInp : AcceptKeysInput := {
          ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
          spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
          pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
        acceptKeysPreChecksPrim accInp >>= fun okPre =>
        if !okPre then
          pure (.noneResp, pst)
        else
          primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
          primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
          primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
          let stMid : KeyIndState S := { st with
            usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
            seenKyberBaseKeys := usedTriples' }
          hkdfPrfAcceptTailPrim S kemEncs randSs kVal (spkFlatIdx S kB j) (.recvNoOPK kB j l)
            kEntry bEntry none hdr (buildDhPrefix dh1 dh2 dh3 none)
            stMid pst (st.principals.take S.N_id)
      | _, _ => pure (.noneResp, pst)

/-- Per-query step handler for `hndlHkdfPrfRed`. -/
@[expose] def hkdfPrfStepPrim (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) ((keyIndSpec S).Range q × HndlPrfState S) :=
  match q with
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure (.noneResp, pst)
    else hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal
      (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle pst
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure (.noneResp, pst)
    else hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal
      (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle pst
  | .acceptOPK kB j o hdr =>
    hkdfPrfAcceptOpkStepPrim S b kemEncs randSs kVal kB j o hdr pst
  | .acceptNoOPK kB j l hdr =>
    hkdfPrfAcceptNoOpkStepPrim S b kemEncs randSs kVal kB j l hdr pst
  | q =>
    commonStepPrim S kemKeys q pst.base >>= fun (resp, base') =>
    pure (resp, { pst with base := base' })

/-- Body of the HKDF-PRF reduction at fixed target hybrid index `k : Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def hndlHkdfPrfRedBody (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    OracleComp (PrimBaseSpec + hkdfPrfSpec) Bool := do
  let kemKeys ← mapFinPrim (C := hkdfPrfSpec) S.N_spk_tot (fun _ => sampleKemKeyGenPrim)
  let ekSks ← embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32)
  let ekPks ← mapFinPrim (C := hkdfPrfSpec) S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s)))
  let kemCoins ← embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)
  let kemEncs ← mapFinPrim (C := hkdfPrfSpec) (S.N_spk_tot * S.N_send_tot) fun idx =>
    let p := pairUnflat S idx
    primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))
  let randSsBase ← embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)
  if hasBadPrecompTable S kemKeys ekPks kemEncs then
    embedUnifTo ($ᵗ Bool)
  else
    let secb ← embedUnifTo ($ᵗ Bool)
    let (b', finalPst) ←
      runWithFuel (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
        A.run (HndlPrfState.empty S secb) b.q_total
    let clean ← allTestedCleanHndlPrim finalPst.base
    if !clean then
      embedUnifTo ($ᵗ Bool)
    else
      pure (b' == secb)

/-- Straight-line, non-rewinding `HkdfPrf` reduction for Hop 2 → Hop 3. -/
@[expose] def hndlHkdfPrfRed (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : HkdfPrfAdv where
  run :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then
      embedUnifTo ($ᵗ Bool)
    else
      have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
      hndlHkdfPrfRedBody S b A.1 k
  q_prf  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-! ## 3. Query-budget compliance of `hndlHkdfPrfRed` -/

private theorem hkdfPrfInitStepPrim_bounded (S : Setup) (b : QueryBudget)
    (ekSks ekPks : EkVecFn S) (kemEncs : PairVecFn S (Option (Bytes × Bytes)))
    (randSs : PairVecFn S Bytes) (kVal : ℕ) (sid : SessionId S) (u : Fin S.N_id)
    (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfInitStepPrim S b ekSks ekPks kemEncs randSs kVal sid u sSlot bundle pst)
      (hndlStepPrimBudget S b) 1 := by
  unfold hkdfPrfInitStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_
  cases pst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact .pure0 _
  | some uP =>
    have hP : (pst.base.principals.take S.N_id).length ≤ S.N_id := by list_solve
    have hS : (pst.base.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := by list_solve
    have hO : (pst.base.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := by list_solve
    have hA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := by list_solve
    let F := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 5
    refine ((koskBundleOkPrim_bounded (C := hkdfPrfSpec)
      (pst.base.principals.take S.N_id) (pst.base.spkBundles.take S.N_spk_tot)
      (pst.base.opkEntries.take S.N_opk_tot) (pst.base.advKeys.take b.q_total) bundle).bind
      (p₂ := S.N_id + F + 9) (r₂ := 1) fun _ =>
      IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_).mono
      (by dsimp only [F]; bound_solve [hndlStepPrimBudget, Setup.N_dh, Setup.N_sess_tot]) (by omega)
    have hDh4B : IsPrimRightBounded (C := hkdfPrfSpec)
        (match bundle.opkB? with
         | none => pure none
         | some (_, opkPk) => primChalQ (.x25519 (ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) 1 0 := by
      cases bundle.opkB? with
      | none => exact .pure0 _
      | some _ => exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
    refine ((resolveSigPkPrim_bounded (pst.base.principals.take S.N_id) bundle.ikB).bind
      (p₂ := F + 8) (r₂ := 1) fun _ =>
      ((IsPrimRightBounded.primQ _).bind (p₂ := F + 7) (r₂ := 1) fun _ =>
      ((IsPrimRightBounded.primQ _).bind (p₂ := F + 6) (r₂ := 1) fun _ =>
      IsPrimRightBounded.ite (p := F + 6) (r := 1) _ (fun _ => .pure0 _) fun _ =>
      ((IsPrimRightBounded.primQ _).bind (p₂ := F + 5) (r₂ := 1) fun _ =>
      ((IsPrimRightBounded.primQ _).bind (p₂ := F + 4) (r₂ := 1) fun _ =>
      ((IsPrimRightBounded.primQ _).bind (p₂ := F + 3) (r₂ := 1) fun _ =>
      (hDh4B.bind (p₂ := F + 2) (r₂ := 1) fun _ =>
      (IsPrimRightBounded.bind (p₁ := 2) (r₁ := 1) (p₂ := F) (r₂ := 0) ?_ fun res? => ?_).mono
        (by omega) (by omega)).mono (by omega) (by omega)).mono (by omega) (by omega)).mono
        (by omega) (by omega)).mono (by omega) (by omega)).mono (by omega) (by omega)).mono
        (by omega) (by omega)).mono (by omega) (by omega)
    · cases findHonestBundleIdx S pst.base.spkBundles bundle.pqspkB with
      | none =>
        refine ((IsPrimRightBounded.embedUnif sampleCoins32).bind (p₂ := 2) (r₂ := 1) fun coins =>
          ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.kemEncaps bundle.pqspkB coins)).bind
            (p₂ := 1) (r₂ := 1) fun res => by
              cases res with
              | none => exact .pure0 _
              | some _ => exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (Nat.zero_le _)).mono
            (by omega) (by omega)).mono (by omega) (by omega)
      | some bIdx =>
        dsimp only; cases kemEncs (pairFlatIdx S bIdx sSlot) with
        | none => exact .pure0 _
        | some _ =>
          split_ifs
          · exact ((IsPrimRightBounded.embedUnif _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (by omega)
          · exact ((IsPrimRightBounded.chalQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (by omega)
          · exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (by omega)
    · cases res? with
      | none => exact .pure0 _
      | some t =>
        exact ((finishInitiatePrim_bounded S sid uP.2 bundle (ekSks sSlot) (ekPks sSlot) t.2.1 t.1 pst.base).bind
          (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono (by dsimp only [F]; omega) le_rfl

private theorem hkdfPrfAcceptTail_bounded (S : Setup)
    (kemEncs : PairVecFn S (Option (Bytes × Bytes))) (randSs : PairVecFn S Bytes) (kVal : ℕ)
    (bIdx : Fin S.N_spk_tot) (sid : SessionId S) (kP : PrincipalEntry)
    (bP : SpkBundleEntry) (opkPk? : Option Bytes) (hdr : HandshakeHdr)
    (dhPfx : Bytes) (stMid : KeyIndState S) (pst : HndlPrfState S) :
    IsPrimRightBounded
      (hkdfPrfAcceptTailPrim S kemEncs randSs kVal bIdx sid kP bP opkPk? hdr dhPfx stMid pst
        (pst.base.principals.take S.N_id))
      (S.N_id + 8 * S.N_send_tot + 7) 1 := by
  have hP : (pst.base.principals.take S.N_id).length ≤ S.N_id := by list_solve
  refine (IsPrimRightBounded.bind (p₁ := 2) (r₁ := 1) (p₂ := S.N_id + 8 * S.N_send_tot + 5) (r₂ := 0) ?_ fun dk? => ?_).mono
    (by omega) (by omega)
  · cases findHonestCtSlotPrecomp S kemEncs bIdx hdr.kemCt with
    | none =>
      refine ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.kemDecaps bP.pqspkSk hdr.kemCt)).bind
        (p₂ := 1) (r₂ := 1) fun ss? => by
          cases ss? with
          | none => exact .pure0 _
          | some _ => exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (Nat.zero_le _)).mono
        (by omega) (by omega)
    | some _ =>
      dsimp only; split_ifs
      · exact ((IsPrimRightBounded.embedUnif _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (by omega)
      · exact ((IsPrimRightBounded.chalQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (by omega)
      · exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) (by omega)
  · cases dk? with
    | none => exact .pure0 _
    | some _ =>
      exact ((findHonestPrincipalPrim_bounded (pst.base.principals.take S.N_id) hdr.ikAPk).bind
        (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
        ((recordKeyIndRespPrim_bounded (S := S) _ _).bind (p₂ := 0) (r₂ := 0) fun _ => by
          cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono (by omega) le_rfl

theorem hkdfPrfStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemKeys : KemKeysFn S) (ekSks ekPks : EkVecFn S)
    (kemEncs : PairVecFn S (Option (Bytes × Bytes))) (randSs : PairVecFn S Bytes)
    (kVal : ℕ) (q : KeyIndQuery S) (pst : HndlPrfState S) :
    IsPrimRightBounded (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal q pst)
      (hndlStepPrimBudget S b) 1 := by
  have hP : (pst.base.principals.take S.N_id).length ≤ S.N_id := by list_solve
  have hA : (pst.base.advKeys.take b.q_total).length ≤ b.q_total := by list_solve
  have hAccWrap : ∀ (c₁ c₂ : Bool) (ikAPk : Bytes)
      (body : OracleComp (PrimBaseSpec + hkdfPrfSpec) (KeyIndResponse × HndlPrfState S)),
      IsPrimRightBounded body (S.N_id + 8 * S.N_send_tot + 16) 1 →
      IsPrimRightBounded (if c₁ then pure (.noneResp, pst) else if c₂ then pure (.noneResp, pst) else
        koskSenderOkPrim (pst.base.principals.take S.N_id) (pst.base.advKeys.take b.q_total) ikAPk >>= fun okS =>
        if !okS then pure (.noneResp, pst) else body) (hndlStepPrimBudget S b) 1 := fun _ _ _ _ hB =>
    IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
    ((koskSenderOkPrim_bounded (C := hkdfPrfSpec) (pst.base.principals.take S.N_id)
      (pst.base.advKeys.take b.q_total) _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 16) (r₂ := 1) fun _ =>
      IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => hB).mono
      (by bound_solve [hndlStepPrimBudget, Setup.N_dh, Setup.N_sess_tot]) (by omega)
  cases q with
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim]
    exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      hkdfPrfInitStepPrim_bounded S b ekSks ekPks kemEncs randSs kVal _ u _ bundle pst
  | acceptOPK kB j o hdr =>
    dsimp only [hkdfPrfStepPrim, hkdfPrfAcceptOpkStepPrim]
    refine hAccWrap _ _ _ _ ?_
    cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with | none => exact .pure0 _ | some kP =>
    cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => exact .pure0 _ | some bP =>
    cases pst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => exact .pure0 _ | some oP =>
    dsimp only; refine IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_
    cases checkAndMarkKyberBaseKeySeen pst.base.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
    | mk replayOk usedTriples' =>
    refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 11) (r₂ := 1) fun _ =>
      IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 bP.2.spkSk hdr.ikAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 10) (r₂ := 1) fun dh1 =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 kP.2.secIKA0 hdr.ekAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 9) (r₂ := 1) fun dh2 =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 bP.2.spkSk hdr.ekAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 8) (r₂ := 1) fun dh3 =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 oP.2.opkSk hdr.ekAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun dh4 =>
        hkdfPrfAcceptTail_bounded S kemEncs randSs kVal (spkFlatIdx S kB j) (.recvOPK kB j o)
          kP.2 bP.2 (some oP.2.opkPk) hdr (buildDhPrefix dh1 dh2 dh3 (some dh4))
          { pst.base with
            opkEntries := pst.base.opkEntries.map (fun (idx, e) =>
              if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
            usedRecvOPK := (kB.val, j.val, o.val) :: pst.base.usedRecvOPK, seenKyberBaseKeys := usedTriples' } pst).mono
        (by omega) (by omega)).mono (by omega) (by omega)).mono (by omega) (by omega)).mono (by omega) (by omega)).mono ?_ ?_
    · omega
    · omega
  | acceptNoOPK kB j l hdr =>
    dsimp only [hkdfPrfStepPrim, hkdfPrfAcceptNoOpkStepPrim]
    refine hAccWrap _ _ _ _ ?_
    cases pst.base.principals.find? (fun (idx, _) => idx == kB.val) with | none => exact .pure0 _ | some kP =>
    cases pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => exact .pure0 _ | some bP =>
    dsimp only
    cases checkAndMarkKyberBaseKeySeen pst.base.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
    | mk replayOk usedTriples' =>
    refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 10) (r₂ := 1) fun _ =>
      IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 bP.2.spkSk hdr.ikAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 9) (r₂ := 1) fun dh1 =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 kP.2.secIKA0 hdr.ekAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 8) (r₂ := 1) fun dh2 =>
      ((IsPrimRightBounded.primQ (C := hkdfPrfSpec) (.x25519 bP.2.spkSk hdr.ekAPk)).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun dh3 =>
        hkdfPrfAcceptTail_bounded S kemEncs randSs kVal (spkFlatIdx S kB j) (.recvNoOPK kB j l)
          kP.2 bP.2 none hdr (buildDhPrefix dh1 dh2 dh3 none)
          { pst.base with usedRecvNoOPK := (kB.val, j.val, l.val) :: pst.base.usedRecvNoOPK,
                          seenKyberBaseKeys := usedTriples' } pst).mono
        (by omega) (by omega)).mono (by omega) (by omega)).mono (by omega) (by omega)).mono ?_ ?_
    · omega
    · omega
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    exact ((commonStepPrim_bounded (C := hkdfPrfSpec) S kemKeys _ pst.base).bind
      (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _).mono
      (by bound_solve [hndlStepPrimBudget]) (by omega)

/-- Query-budget compliance of `hndlHkdfPrfRed`. -/
theorem hndlHkdfPrfRed_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (hndlHkdfPrfRed S b A).Bounded ∧
    (hndlHkdfPrfRed S b A).q_prf ≤ b.q_total ∧
    (hndlHkdfPrfRed S b A).q_prim ≤ hndlRedPrimBudget S b := by
  have hMain : IsPrimRightBounded (hndlHkdfPrfRed S b A).run (hndlRedPrimBudget S b) b.q_total := by
    dsimp only [hndlHkdfPrfRed]
    split_ifs with hM
    · exact (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _)
    · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      refine ((IsPrimRightBounded.embedUnif (sampleFin (S.N_spk_tot * S.N_send_tot))).bind fun k =>
        hndlRedShell_bounded (C := hkdfPrfSpec) S b A.1 (fun x => x)
          (fun kk kc idx => primChalQ (.kemEncaps (kk (pairUnflat S idx).1).1 (kc idx)))
          (fun _ _ _ => IsPrimRightBounded.primQ _)
          (fun kk ek ep ke rs => hkdfPrfStepPrim S b kk ek ep ke rs k.val)
          (fun kk ek ep ke rs => hkdfPrfStepPrim_bounded S b kk ek ep ke rs k.val)
          (HndlPrfState.empty S) HndlPrfState.base).mono (by omega) (by omega)
  exact ⟨⟨hMain.2, hMain.1⟩, le_rfl, le_rfl⟩

/-! ## 4. Stateful relational simulation soundness and per-step matching -/

private structure PrfRel (S : Setup) (b : QueryBudget) (tbl : HndlTables S)
    (kVal : ℕ) (bChal : Bool) (used : ℕ)
    (pst : HndlPrfState S) (cCache : List (Bytes × DRKey)) (hst : HndlPrfState S) : Prop where
  used_le   : used ≤ b.q_total
  base_eq   : pst.base = hst.base
  len_inv   : StateLenInv S used hst.base
  spk_inv   : SpkTableInv S tbl hst.base
  lt_cache  : ∀ e ∈ pst.prfCache, e.1.1 < kVal
  lt_find   : ∀ idx pfx, idx < kVal →
    pst.prfCache.find? (fun (t, _) => t == (idx, pfx)) =
      hst.prfCache.find? (fun (t, _) => t == (idx, pfx))
  eq_find   : bChal = false → ∀ pfx,
    (cCache.find? (fun (m, _) => m == pfx)).map Prod.snd =
      (hst.prfCache.find? (fun (t, _) => t == (kVal, pfx))).map Prod.snd

private theorem prfRel_update_base {S : Setup} {b : QueryBudget} {tbl : HndlTables S}
    {kVal : ℕ} {bChal : Bool} {used : ℕ}
    {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl kVal bChal used pst cCache hst) (hUsed' : used + 1 ≤ b.q_total)
    {base' : KeyIndState S} (hLen' : StateLenInv S (used + 1) base') (hSpk' : SpkTableInv S tbl base') :
    PrfRel S b tbl kVal bChal (used + 1) { pst with base := base' } cCache { hst with base := base' } :=
  { hRel with used_le := hUsed', base_eq := rfl, len_inv := hLen', spk_inv := hSpk' }

private theorem prfRel_cons_lt {S : Setup} {b : QueryBudget} {tbl : HndlTables S}
    {kVal : ℕ} {bChal : Bool} {used : ℕ}
    {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl kVal bChal used pst cCache hst)
    {idx : ℕ} (hLt : idx < kVal) (pfx : Bytes) (dk : DRKey) :
    PrfRel S b tbl kVal bChal used
      { pst with prfCache := ((idx, pfx), dk) :: pst.prfCache } cCache
      { hst with prfCache := ((idx, pfx), dk) :: hst.prfCache } where
  used_le := hRel.used_le; base_eq := hRel.base_eq; len_inv := hRel.len_inv; spk_inv := hRel.spk_inv
  lt_cache := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hLt) (hRel.lt_cache e)
  lt_find  := fun idx' pfx' hLt' => by
    simp only [List.find?_cons]; cases ((idx, pfx) == (idx', pfx')) <;> [exact hRel.lt_find idx' pfx' hLt'; rfl]
  eq_find  := fun hF pfx' => by
    have hNe : ((idx, pfx) == (kVal, pfx')) = false := beq_false_of_ne fun hEq => by
      have := congrArg Prod.fst hEq; omega
    simp only [List.find?_cons, hNe]; exact hRel.eq_find hF pfx'

private theorem prfRel_cons_eq {S : Setup} {b : QueryBudget} {tbl : HndlTables S}
    {kVal used : ℕ} {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S b tbl kVal false used pst cCache hst) (pfx : Bytes) (dk : DRKey) :
    PrfRel S b tbl kVal false used pst ((pfx, dk) :: cCache)
      { hst with prfCache := ((kVal, pfx), dk) :: hst.prfCache } where
  used_le := hRel.used_le; base_eq := hRel.base_eq; len_inv := hRel.len_inv
  spk_inv := hRel.spk_inv; lt_cache := hRel.lt_cache
  lt_find := fun idx' pfx' hLt' => by
    have hNe : ((kVal, pfx) == (idx', pfx')) = false := beq_false_of_ne fun hEq => by
      have := congrArg Prod.fst hEq; omega
    simp only [List.find?_cons, hNe]; exact hRel.lt_find idx' pfx' hLt'
  eq_find := fun _ pfx' => by
    simp only [List.find?_cons, show ((kVal, pfx) == (kVal, pfx')) = (pfx == pfx') by simp]
    cases pfx == pfx' <;> [exact hRel.eq_find rfl pfx'; rfl]

/-- Challenger `hkdfPrfSpec` oracle implementation for fixed `(bChal, ssStar)`. -/
private def prfChalImpl (P : Primitives) (bChal : Bool) (ssStar : Bytes) :
    QueryImpl hkdfPrfSpec (StateT (List (Bytes × DRKey)) ProbComp) :=
  fun (.eval pfx) => do
    if bChal then return P.hkdfDerive96 (pfx ++ ssStar)
    else
      let cache ← get
      match cache.find? (fun (m, _) => m == pfx) with
      | some (_, dk) => return dk
      | none => let dk ← liftM sampleDRKey96; set ((pfx, dk) :: cache); return dk

private structure PrfCtx (S : Setup) where
  P       : Primitives
  b       : QueryBudget
  tbl     : HndlTables S
  k       : Fin (S.N_spk_tot * S.N_send_tot)
  bChal   : Bool
  ssStar  : Bytes
  hSsStar : tbl.randSs k = ssStar
  ekPks   : EkVecFn S
  hEk     : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s)
  kemEncs : PairVecFn S (Option (Bytes × Bytes))
  hEnc    : ∀ idx, kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2
  randSs  : PairVecFn S Bytes
  hRandNe : ∀ idx, idx ≠ k → randSs idx = tbl.randSs idx

private abbrev PrfCtx.impl {S : Setup} (c : PrfCtx S) :=
  (primBaseImpl c.P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + prfChalImpl c.P c.bChal c.ssStar
private abbrev PrfCtx.kTarget {S : Setup} (c : PrfCtx S) : ℕ := if c.bChal then c.k.val else c.k.val + 1
private theorem PrfCtx.hCt {S : Setup} (c : PrfCtx S) (bIdx : Fin S.N_spk_tot) (sSlot : Fin S.N_send_tot) :
    (c.kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd = kemCtAt c.P c.tbl bIdx sSlot := by
  rw [c.hEnc, pairUnflat_pairFlatIdx]; rfl

private theorem evalPrfStep_rel {S : Setup} (c : PrfCtx S)
    {used : ℕ} {pst hst : HndlPrfState S} {cCache : List (Bytes × DRKey)}
    (hRel : PrfRel S c.b c.tbl c.k.val c.bChal used pst cCache hst)
    (idx : Fin (S.N_spk_tot * S.N_send_tot)) (dhPfx : Bytes) {α β : Type}
    (wrap : DRKey → List ((Nat × Bytes) × DRKey) → α)
    (k₁ : α → List (Bytes × DRKey) → ProbComp β)
    (k₂ : DRKey → List ((Nat × Bytes) × DRKey) → ProbComp β)
    (hCont : ∀ dk cache₁' cCache' cache₂',
      PrfRel S c.b c.tbl c.k.val c.bChal used
        { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
      k₁ (wrap dk cache₁') cCache' =ᵈ k₂ dk cache₂') :
    ((simulateQ c.impl
      (if idx.val < c.k.val then
         embedUnifTo (evalPrfCache pst.prfCache (idx.val, dhPfx)) >>= fun x => pure (wrap x.1 x.2)
       else if idx.val == c.k.val then
         chalQ (C := hkdfPrfSpec) (.eval dhPfx) >>= fun dk => pure (wrap dk pst.prfCache)
       else
         primChalQ (.hkdfDerive96 (dhPfx ++ c.randSs idx)) >>= fun dk => pure (wrap dk pst.prfCache))).run cCache >>=
      fun r => k₁ r.1 r.2) =ᵈ
    ((if idx.val < c.kTarget then evalPrfCache hst.prfCache (idx.val, dhPfx)
      else pure (c.P.hkdfDerive96 (dhPfx ++ c.tbl.randSs idx), hst.prfCache)) >>= fun p => k₂ p.1 p.2) := by
  by_cases hLt : idx.val < c.k.val
  · have hLt2 : idx.val < c.kTarget := by dsimp only [PrfCtx.kTarget]; cases c.bChal <;> simp <;> omega
    simp only [hLt, hLt2, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_embedUnifTo_stateT,
      simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    unfold evalPrfCache; rw [hRel.lt_find idx.val dhPfx hLt]
    cases hst.prfCache.find? (fun (t, _) => t == (idx.val, dhPfx)) with
    | some p => simp only [pure_bind]; exact hCont p.2 pst.prfCache cCache hst.prfCache hRel
    | none =>
      simp only [bind_assoc, pure_bind]
      exact evalDistEq_bind_right_of_mem_support _ fun dk _ => hCont dk _ cCache _ (prfRel_cons_lt hRel hLt dhPfx dk)
  · simp only [hLt, ↓reduceIte]
    by_cases hEq : idx = c.k
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        simulateQ_chalQ_stateT, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      unfold prfChalImpl
      cases hcB : c.bChal
      · simp only [PrfCtx.kTarget, hcB, Bool.false_eq_true, ↓reduceIte, Nat.lt_add_one, StateT.run_bind, StateT.run_get, pure_bind]
        unfold evalPrfCache; have hFind := hRel.eq_find hcB dhPfx
        cases h1 : cCache.find? (fun (m, _) => m == dhPfx) with
        | none =>
          rw [h1, Option.map_none] at hFind
          cases h2 : hst.prfCache.find? (fun (t, _) => t == (c.k.val, dhPfx)) with
          | none =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            exact evalDistEq_bind_right_of_mem_support _ fun dk _ =>
              hCont dk pst.prfCache ((dhPfx, dk) :: cCache) (((c.k.val, dhPfx), dk) :: hst.prfCache)
                (by have hR := hcB ▸ hRel; exact hcB ▸ prfRel_cons_eq hR dhPfx dk)
          | some q => rw [h2, Option.map_some] at hFind; nomatch hFind
        | some p =>
          rw [h1, Option.map_some] at hFind
          cases h2 : hst.prfCache.find? (fun (t, _) => t == (c.k.val, dhPfx)) with
          | none => rw [h2, Option.map_none] at hFind; nomatch hFind
          | some q =>
            rw [h2, Option.map_some] at hFind; injection hFind with hDk
            simp only [StateT.run_pure, pure_bind, hDk]; exact hCont q.2 pst.prfCache cCache hst.prfCache hRel
      · simp only [PrfCtx.kTarget, hcB, ↓reduceIte, hLt, StateT.run_pure, pure_bind, c.hSsStar]
        exact hCont _ pst.prfCache cCache hst.prfCache hRel
    · have hBeqF : (idx.val == c.k.val) = false := beq_false_of_ne fun hv => hEq (Fin.ext hv)
      have hNotLt2 : ¬ idx.val < c.kTarget := by
        have : idx.val ≠ c.k.val := fun hv => hEq (Fin.ext hv); dsimp only [PrfCtx.kTarget]; cases c.bChal <;> simp <;> omega
      simp only [hBeqF, Bool.false_eq_true, hNotLt2, ↓reduceIte, simulateQ_bind, StateT.run_bind]
      rw [(SimPure.primQ c.P _).2 _ _ _, pure_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      dsimp only [evalPrim]; rw [c.hRandNe idx hEq]; exact hCont _ pst.prfCache cCache hst.prfCache hRel

private theorem hkdfPrfInitStepPrim_rel {S : Setup} (c : PrfCtx S)
    (sid : SessionId S) (hSlot : (sendSlotIdx sid).isSome = true)
    (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (used : ℕ) (hUsed' : used + 1 ≤ c.b.q_total)
    (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S c.b c.tbl c.k.val c.bChal used pst cCache hst) {β : Type}
    (k₁ : KeyIndResponse → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : KeyIndResponse → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst' cCache' hst' → k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ c.impl
      (hkdfPrfInitStepPrim S c.b c.tbl.ekSks c.ekPks c.kemEncs c.randSs c.k.val sid u sSlot bundle pst)).run cCache >>=
      fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((hndlPrfHybridInitiate S c.P c.kTarget c.tbl sid u sSlot bundle).run hst >>= fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  have hNone : ((simulateQ c.impl (pure (.noneResp, pst))).run cCache >>= fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
      ((pure KeyIndResponse.noneResp : StateT (HndlPrfState S) ProbComp KeyIndResponse).run hst >>= fun p => k₂ p.1 p.2) := by
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont .noneResp pst cCache hst hRelMono
  unfold hkdfPrfInitStepPrim hndlPrfHybridInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hRel.base_eq]
  cases hAny : hst.base.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact hNone
    | some uP =>
      simp only [simulateQ_bind, StateT.run_bind]
      rw [List.take_of_length_le hRel.len_inv.prins_len, List.take_of_length_le hRel.len_inv.spks_len,
        List.take_of_length_le hRel.len_inv.opks_len, List.take_of_length_le (hRel.len_inv.adv_len.trans hRel.used_le),
        (koskBundleOkPrim_simPure c.P _ _ _ _ bundle).2 _ _ _, pure_bind]
      cases koskBundleOk c.P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle
      · simp only [Bool.not_false, ↓reduceIte]; exact hNone
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
      rw [(resolveSigPkPrim_simPure c.P _ bundle.ikB).2 _ _ _, pure_bind,
        (SimPure.primQ c.P _).2 _ _ _, pure_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind]
      dsimp only [evalPrim]
      by_cases hSig : (c.P.sigVerify (resolveSigPk c.P hst.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
          c.P.sigVerify (resolveSigPk c.P hst.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig) = true
      swap; · simp only [Bool.eq_false_iff.mpr hSig, Bool.not_false, ↓reduceIte]; exact hNone
      simp only [hSig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
      rw [(SimPure.primQ c.P _).2 _ _ _, pure_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
        (SimPure.primQ c.P _).2 _ _ _, pure_bind,
        show (simulateQ c.impl (match bundle.opkB? with
          | none => pure (none : Option Bytes)
          | some (_, opkPk) => primChalQ (.x25519 (c.tbl.ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4))).run cCache =
          pure (bundle.opkB?.map (fun (_, opkPk) => c.P.x25519 (c.tbl.ekSks sSlot) opkPk), cCache) by
          cases bundle.opkB? <;> [simp; (rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind, simulateQ_pure, StateT.run_pure]; rfl)],
        pure_bind]
      dsimp only [evalPrim]
      have hFinish : ∀ drKeyReal kemCt cache₁' cCache' cache₂',
          PrfRel S c.b c.tbl c.k.val c.bChal used { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
          ((simulateQ c.impl
            (finishInitiatePrim S sid uP.2 bundle (c.tbl.ekSks sSlot) (c.ekPks sSlot) kemCt drKeyReal hst.base >>=
              fun (resp, st') => pure (resp, ({ base := st', prfCache := cache₁' } : HndlPrfState S)))).run cCache' >>=
            fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
          ((fun p => (p.1, ({ base := p.2, prfCache := cache₂' } : HndlPrfState S))) <$>
            finishInitiateProb S c.P sid uP.2 bundle (c.tbl.ekSks sSlot) kemCt drKeyReal hst.base >>= fun p => k₂ p.1 p.2) :=
        fun drKeyReal kemCt cache₁' cCache' cache₂' hRel' => by
        rw [simulateQ_bind, StateT.run_bind,
          (finishInitiatePrim_simProb c.P sid uP.2 bundle (c.tbl.ekSks sSlot) (c.ekPks sSlot)
            kemCt (c.hEk sSlot) drKeyReal hst.base hRel.len_inv).2 _ _ _]
        simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, bind_map_left]
        refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
        have hLen' := stateLenInv_finishInitiateProb hRel.len_inv hSlot hAny hp
        have hSpkEq := (finishInitiateProb_state_props hp).1
        exact hCont p.1 _ cCache' _ (prfRel_update_base hRel' hUsed' hLen' fun x hx => hRel.spk_inv x (hSpkEq ▸ hx))
      cases hHon : findHonestBundleIdx S hst.base.spkBundles bundle.pqspkB with
      | none =>
        dsimp only; simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedUnifTo_stateT,
          StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun coins _ => ?_
        rw [(SimPure.primQ c.P (.kemEncaps bundle.pqspkB coins)).2 _ _ _, pure_bind]; dsimp only [evalPrim]
        cases c.P.kemEncaps bundle.pqspkB coins with
        | none => exact hNone
        | some res =>
          rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
            simulateQ_pure, StateT.run_pure, pure_bind]; dsimp only [evalPrim]
          exact (hFinish _ res.2 pst.prfCache cCache hst.prfCache hRel).trans (by rw [← hndlPrfHybridInitiate_tail_eq_match]; rfl)
      | some bIdx =>
        dsimp only; let idx := pairFlatIdx S bIdx sSlot
        rw [show c.kemEncs idx = c.P.kemEncaps bundle.pqspkB (c.tbl.kemCoins idx) by
          rw [c.hEnc idx, pairUnflat_pairFlatIdx]; unfold kemEncAt; rw [pqspkB_eq_tbl_of_findHonestBundleIdx hRel.spk_inv hHon]]
        cases c.P.kemEncaps bundle.pqspkB (c.tbl.kemCoins idx) with
        | none => exact hNone
        | some res =>
          dsimp only; simp only [bind_assoc]
          let dhPfx := buildDhPrefix (c.P.x25519 uP.2.secIKA0 bundle.spkB)
            (c.P.x25519 (c.tbl.ekSks sSlot) bundle.ikB) (c.P.x25519 (c.tbl.ekSks sSlot) bundle.spkB)
            (bundle.opkB?.map fun (_, opkPk) => c.P.x25519 (c.tbl.ekSks sSlot) opkPk)
          let kInit (res? : Option (DRKey × Bytes × List ((Nat × Bytes) × DRKey))) (cc : List (Bytes × DRKey)) : ProbComp β :=
            (simulateQ c.impl (match res? with
               | none => pure (KeyIndResponse.noneResp, pst)
               | some (drKeyReal, kemCt, prfCache') =>
                 finishInitiatePrim S sid uP.2 bundle (c.tbl.ekSks sSlot) (c.ekPks sSlot) kemCt drKeyReal hst.base >>=
                   fun (resp, st') => pure (resp, ({ base := st', prfCache := prfCache' } : HndlPrfState S)))).run cc >>=
              fun r => k₁ r.1.1 r.1.2 r.2
          refine (evalPrfStep_rel c hRel idx dhPfx (fun dk cache' => some (dk, res.2, cache')) kInit
            (fun dk cache₂' => (fun p => (p.1, ({ base := p.2, prfCache := cache₂' } : HndlPrfState S))) <$>
              finishInitiateProb S c.P sid uP.2 bundle (c.tbl.ekSks sSlot) res.2 dk hst.base >>= fun p => k₂ p.1 p.2)
            (fun dk c₁ cc c₂ hR => hFinish dk res.2 c₁ cc c₂ hR)).trans ?_
          by_cases h1 : idx.val < c.kTarget
          · dsimp only [idx, PrfCtx.kTarget] at h1 ⊢
            simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
            exact evalDistEq_bind_right_of_mem_support _ fun _ _ => by rw [← hndlPrfHybridInitiate_tail_eq_match]; rfl
          · dsimp only [idx, PrfCtx.kTarget] at h1 ⊢
            simp only [h1, ↓reduceIte, pure_bind]; rw [← hndlPrfHybridInitiate_tail_eq_match]; rfl
  · simp only [↓reduceIte]; exact hNone

/-- Shared post-DH relational step for `acceptOPK` and `acceptNoOPK`. -/
private theorem hkdfPrfAccept_tail_rel {S : Setup} (c : PrfCtx S)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S)
    (kP : PrincipalEntry) (bP : SpkBundleEntry) (opkPk? : Option Bytes)
    (hdr : HandshakeHdr) (dhPfx : Bytes) (stMid : KeyIndState S)
    (used : ℕ) (hUsed' : used + 1 ≤ c.b.q_total)
    (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S c.b c.tbl c.k.val c.bChal used pst cCache hst)
    (hSessLen : stMid.sessions.length ≤ S.N_send_tot) (hSpkMid : stMid.spkBundles = hst.base.spkBundles)
    (hLenTail : ∀ (drKey : DRKey) (p : Unit × KeyIndState S),
      p ∈ support ((recordKeyIndResp S c.P {
        sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?, pqspkPk := bP.pqspkPk,
        hdr := hdr, senderHonest := (findHonestPrincipal c.P hst.base.principals hdr.ikAPk).isSome,
        drKeyReal := drKey, drKeyRand := drKey }).run stMid) → StateLenInv S (used + 1) p.2)
    {β : Type}
    (k₁ : KeyIndResponse → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : KeyIndResponse → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst' cCache' hst' → k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ c.impl
      (hkdfPrfAcceptTailPrim S c.kemEncs c.randSs c.k.val (spkFlatIdx S kB j) sid kP bP opkPk? hdr
        dhPfx stMid pst hst.base.principals)).run cCache >>= fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    (((match findHonestCtSlot S c.P c.tbl (spkFlatIdx S kB j) hdr.kemCt with
      | some s =>
        if (pairFlatIdx S (spkFlatIdx S kB j) s).val < c.kTarget then do
          let res ← liftM (evalPrfCache hst.prfCache ((pairFlatIdx S (spkFlatIdx S kB j) s).val, dhPfx))
          prfRespStep c.P sid kP bP opkPk? hdr stMid hst.base.principals res.1 res.2
        else prfRespStep c.P sid kP bP opkPk? hdr stMid hst.base.principals
          (c.P.hkdfDerive96 (dhPfx ++ c.tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))) hst.prfCache
      | none =>
        match c.P.kemDecaps bP.pqspkSk hdr.kemCt with
        | some ss => prfRespStep c.P sid kP bP opkPk? hdr stMid hst.base.principals (c.P.hkdfDerive96 (dhPfx ++ ss)) hst.prfCache
        | none => return KeyIndResponse.noneResp).run hst) >>= fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  dsimp only [hkdfPrfAcceptTailPrim]
  rw [findHonestCtSlotPrecomp_eq c.P c.tbl c.kemEncs c.hCt]
  let kPrim (dk? : Option (DRKey × List ((Nat × Bytes) × DRKey))) (cc : List (Bytes × DRKey)) : ProbComp β :=
    (simulateQ c.impl (match dk? with
      | none => pure (KeyIndResponse.noneResp, pst)
      | some (drKey, prfCache') =>
        findHonestPrincipalPrim hst.base.principals hdr.ikAPk >>= fun hp =>
        recordKeyIndRespPrim {
          sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?, pqspkPk := bP.pqspkPk,
          hdr := hdr, senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } stMid >>= fun stFinal =>
        match hp with
        | some _ => pure (KeyIndResponse.acceptFreshResp, { base := stFinal, prfCache := prfCache' })
        | none => pure (KeyIndResponse.drKeyResp drKey, { base := stFinal, prfCache := prfCache' }))).run cc >>=
      fun r => k₁ r.1.1 r.1.2 r.2
  have hTail : ∀ drKey cache₁' cCache' cache₂',
      PrfRel S c.b c.tbl c.k.val c.bChal used { pst with prfCache := cache₁' } cCache' { hst with prfCache := cache₂' } →
      kPrim (some (drKey, cache₁')) cCache' =ᵈ
      ((prfRespStep c.P sid kP bP opkPk? hdr stMid hst.base.principals drKey cache₂').run hst >>= fun p => k₂ p.1 p.2) :=
    fun drKey cache₁' cCache' cache₂' hRel' => by
    dsimp only [kPrim]
    rw [simulateQ_bind, StateT.run_bind, (findHonestPrincipalPrim_simPure c.P _ hdr.ikAPk).2 _ _ _, pure_bind,
      simulateQ_bind, StateT.run_bind, (recordKeyIndRespPrim_simProb c.P _ stMid hSessLen).2 _ _ _]
    simp only [prfRespStep, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_map_left, bind_assoc, pure_bind]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    have hSpkEq := (recordKeyIndResp_preserves_spkBundles c.P _ _ hp).trans hSpkMid
    have hRelNext := prfRel_update_base hRel' hUsed' (hLenTail drKey p hp) fun x hx => hRel.spk_inv x (hSpkEq ▸ hx)
    cases findHonestPrincipal c.P hst.base.principals hdr.ikAPk <;>
      (simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont _ _ cCache' _ hRelNext)
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  cases findHonestCtSlot S c.P c.tbl (spkFlatIdx S kB j) hdr.kemCt with
  | none =>
    dsimp only; simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    rw [(SimPure.primQ c.P _).2 _ _ _, pure_bind]; dsimp only [evalPrim]
    cases c.P.kemDecaps bP.pqspkSk hdr.kemCt with
    | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont .noneResp pst cCache hst hRelMono
    | some ss =>
      rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
        simulateQ_pure, StateT.run_pure, pure_bind]; dsimp only [evalPrim]
      exact hTail (c.P.hkdfDerive96 (dhPfx ++ ss)) pst.prfCache cCache hst.prfCache hRel
  | some s =>
    dsimp only; let idx := pairFlatIdx S (spkFlatIdx S kB j) s
    refine (evalPrfStep_rel c hRel idx dhPfx (fun dk cache' => some (dk, cache')) kPrim
      (fun dk cache₂' => (prfRespStep c.P sid kP bP opkPk? hdr stMid hst.base.principals dk cache₂').run hst >>= fun p => k₂ p.1 p.2)
      hTail).trans ?_
    by_cases h1 : idx.val < c.kTarget
    · dsimp only [idx, PrfCtx.kTarget] at h1 ⊢
      simp only [h1, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]; rfl
    · dsimp only [idx, PrfCtx.kTarget] at h1 ⊢; simp only [h1, ↓reduceIte, pure_bind]; rfl

private theorem hkdfPrfAcceptOpk_rel {S : Setup} (c : PrfCtx S)
    (used : ℕ) (hUsed' : used + 1 ≤ c.b.q_total)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S c.b c.tbl c.k.val c.bChal used pst cCache hst) {β : Type}
    (k₁ : KeyIndResponse → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : KeyIndResponse → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst' cCache' hst' → k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ c.impl
      (hkdfPrfAcceptOpkStepPrim S c.b c.kemEncs c.randSs c.k.val kB j o hdr pst)).run cCache >>= fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((hndlPrfHybridImpl S c.P c.kTarget c.tbl (.acceptOPK kB j o hdr)).run hst >>= fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  have hNone : ((simulateQ c.impl (pure (.noneResp, pst))).run cCache >>= fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
      ((pure KeyIndResponse.noneResp : StateT (HndlPrfState S) ProbComp KeyIndResponse).run hst >>= fun p => k₂ p.1 p.2) := by
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont .noneResp pst cCache hst hRelMono
  dsimp only [hkdfPrfAcceptOpkStepPrim, hndlPrfHybridImpl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hRel.base_eq]
  by_cases h1 : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
    hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte]; exact hNone
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases hUsedO : hst.base.usedRecvOPK.contains (kB.val, j.val, o.val) = true
  · simp only [hUsedO, ↓reduceIte]; exact hNone
  simp only [hUsedO, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
  rw [List.take_of_length_le hRel.len_inv.prins_len, List.take_of_length_le (hRel.len_inv.adv_len.trans hRel.used_le),
    (koskSenderOkPrim_simPure c.P _ _ hdr.ikAPk).2 _ _ _, pure_bind]
  cases koskSenderOk c.P hst.base.principals hst.base.advKeys hdr.ikAPk; · simp only [Bool.not_false, ↓reduceIte]; exact hNone
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hst.base.principals.find? (fun (idx, _) => idx == kB.val) with | none => exact hNone | some kP =>
  cases hst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => exact hNone | some bP =>
  cases hst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => exact hNone | some oP =>
  dsimp only; cases oP.2.consumed; swap; · simp only [↓reduceIte]; exact hNone
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hChk : checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
  | mk replayOk usedTriples' =>
  simp only [simulateQ_bind, StateT.run_bind]
  rw [(acceptKeysPreChecksPrim_simPure c.P _).2 _ _ _, pure_bind]
  cases acceptKeysPreChecks c.P _; · simp only [Bool.not_false, ↓reduceIte]; exact hNone
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
    simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
    simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
    simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind]
  dsimp only [evalPrim]
  let stMid : KeyIndState S := { hst.base with
    opkEntries := hst.base.opkEntries.map (fun (idx, e) =>
      if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
    usedRecvOPK := (kB.val, j.val, o.val) :: hst.base.usedRecvOPK, seenKyberBaseKeys := usedTriples' }
  refine (hkdfPrfAccept_tail_rel c kB j (.recvOPK kB j o) kP.2 bP.2 (some oP.2.opkPk) hdr
    (buildDhPrefix (c.P.x25519 bP.2.spkSk hdr.ikAPk) (c.P.x25519 kP.2.secIKA0 hdr.ekAPk)
      (c.P.x25519 bP.2.spkSk hdr.ekAPk) (some (c.P.x25519 oP.2.opkSk hdr.ekAPk)))
    stMid used hUsed' pst hst cCache hRel hRel.len_inv.sess_len rfl
    (fun _ p hp => stateLenInv_acceptOPK_tail kB j o usedTriples' _ rfl hRel.len_inv (Bool.eq_false_iff.mpr hUsedO) hp)
    k₁ k₂ hCont).trans (evalDistEq_of_eq (congrArg (· >>= fun (p : KeyIndResponse × HndlPrfState S) => k₂ p.1 p.2) ?_))
  cases findHonestCtSlot S c.P c.tbl (spkFlatIdx S kB j) hdr.kemCt with
  | some s =>
    by_cases hLt : (pairFlatIdx S (spkFlatIdx S kB j) s).val < c.kTarget <;>
      (simp only [hLt, ↓reduceIte]; dsimp only [prfRespStep]; cases findHonestPrincipal c.P hst.base.principals hdr.ikAPk <;> rfl)
  | none => cases c.P.kemDecaps bP.2.pqspkSk hdr.kemCt with
    | none => rfl | some _ => dsimp only [prfRespStep]; cases findHonestPrincipal c.P hst.base.principals hdr.ikAPk <;> rfl

private theorem hkdfPrfAcceptNoOpk_rel {S : Setup} (c : PrfCtx S)
    (used : ℕ) (hUsed' : used + 1 ≤ c.b.q_total)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
    (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S c.b c.tbl c.k.val c.bChal used pst cCache hst) {β : Type}
    (k₁ : KeyIndResponse → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : KeyIndResponse → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst' cCache' hst' → k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ c.impl
      (hkdfPrfAcceptNoOpkStepPrim S c.b c.kemEncs c.randSs c.k.val kB j l hdr pst)).run cCache >>= fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((hndlPrfHybridImpl S c.P c.kTarget c.tbl (.acceptNoOPK kB j l hdr)).run hst >>= fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  have hNone : ((simulateQ c.impl (pure (.noneResp, pst))).run cCache >>= fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
      ((pure KeyIndResponse.noneResp : StateT (HndlPrfState S) ProbComp KeyIndResponse).run hst >>= fun p => k₂ p.1 p.2) := by
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont .noneResp pst cCache hst hRelMono
  dsimp only [hkdfPrfAcceptNoOpkStepPrim, hndlPrfHybridImpl]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hRel.base_eq]
  by_cases h1 : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
    hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte]; exact hNone
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases hUsedL : hst.base.usedRecvNoOPK.contains (kB.val, j.val, l.val) = true
  · simp only [hUsedL, ↓reduceIte]; exact hNone
  simp only [hUsedL, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
  rw [List.take_of_length_le hRel.len_inv.prins_len, List.take_of_length_le (hRel.len_inv.adv_len.trans hRel.used_le),
    (koskSenderOkPrim_simPure c.P _ _ hdr.ikAPk).2 _ _ _, pure_bind]
  cases koskSenderOk c.P hst.base.principals hst.base.advKeys hdr.ikAPk; · simp only [Bool.not_false, ↓reduceIte]; exact hNone
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hst.base.principals.find? (fun (idx, _) => idx == kB.val) with | none => exact hNone | some kP =>
  cases hst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => exact hNone | some bP =>
  dsimp only
  cases hChk : checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
  | mk replayOk usedTriples' =>
  simp only [simulateQ_bind, StateT.run_bind]
  rw [(acceptKeysPreChecksPrim_simPure c.P _).2 _ _ _, pure_bind]
  cases acceptKeysPreChecks c.P _; · simp only [Bool.not_false, ↓reduceIte]; exact hNone
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
    simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind,
    simulateQ_bind, StateT.run_bind, (SimPure.primQ c.P _).2 _ _ _, pure_bind]
  dsimp only [evalPrim]
  let stMid : KeyIndState S := { hst.base with
    usedRecvNoOPK := (kB.val, j.val, l.val) :: hst.base.usedRecvNoOPK, seenKyberBaseKeys := usedTriples' }
  refine (hkdfPrfAccept_tail_rel c kB j (.recvNoOPK kB j l) kP.2 bP.2 none hdr
    (buildDhPrefix (c.P.x25519 bP.2.spkSk hdr.ikAPk) (c.P.x25519 kP.2.secIKA0 hdr.ekAPk)
      (c.P.x25519 bP.2.spkSk hdr.ekAPk) none)
    stMid used hUsed' pst hst cCache hRel hRel.len_inv.sess_len rfl
    (fun _ p hp => stateLenInv_acceptNoOPK_tail kB j l usedTriples' _ rfl hRel.len_inv (Bool.eq_false_iff.mpr hUsedL) hp)
    k₁ k₂ hCont).trans (evalDistEq_of_eq (congrArg (· >>= fun (p : KeyIndResponse × HndlPrfState S) => k₂ p.1 p.2) ?_))
  cases findHonestCtSlot S c.P c.tbl (spkFlatIdx S kB j) hdr.kemCt with
  | some s =>
    by_cases hLt : (pairFlatIdx S (spkFlatIdx S kB j) s).val < c.kTarget <;>
      (simp only [hLt, ↓reduceIte]; dsimp only [prfRespStep]; cases findHonestPrincipal c.P hst.base.principals hdr.ikAPk <;> rfl)
  | none => cases c.P.kemDecaps bP.2.pqspkSk hdr.kemCt with
    | none => rfl | some _ => dsimp only [prfRespStep]; cases findHonestPrincipal c.P hst.base.principals hdr.ikAPk <;> rfl

private theorem hkdfPrfStepPrim_rel {S : Setup} (c : PrfCtx S)
    (used : ℕ) (hUsed' : used + 1 ≤ c.b.q_total)
    (q : KeyIndQuery S) (pst hst : HndlPrfState S) (cCache : List (Bytes × DRKey))
    (hRel : PrfRel S c.b c.tbl c.k.val c.bChal used pst cCache hst) {β : Type}
    (k₁ : (keyIndSpec S).Range q → HndlPrfState S → List (Bytes × DRKey) → ProbComp β)
    (k₂ : (keyIndSpec S).Range q → HndlPrfState S → ProbComp β)
    (hCont : ∀ out pst' cCache' hst',
      PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst' cCache' hst' → k₁ out pst' cCache' =ᵈ k₂ out hst') :
    ((simulateQ c.impl
      (hkdfPrfStepPrim S c.b c.tbl.kemKeys c.tbl.ekSks c.ekPks c.kemEncs c.randSs c.k.val q pst)).run cCache >>=
      fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
    ((hndlPrfHybridImpl S c.P c.kTarget c.tbl q).run hst >>= fun p => k₂ p.1 p.2) := by
  have hRelMono : PrfRel S c.b c.tbl c.k.val c.bChal (used + 1) pst cCache hst :=
    { hRel with used_le := hUsed', len_inv := hRel.len_inv.mono (Nat.le_succ used) }
  have hCommon : IsCommonQuery q →
      ((simulateQ c.impl
        (commonStepPrim (C := hkdfPrfSpec) S c.tbl.kemKeys q pst.base >>= fun (r, st') =>
          pure (r, ({ base := st', prfCache := pst.prfCache } : HndlPrfState S)))).run cCache >>=
        fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
      ((liftKeyIndToPrf (hndlKemHybridImpl S c.P (S.N_spk_tot * S.N_send_tot) c.tbl q)).run hst >>=
        fun p => k₂ p.1 p.2) := fun hC => by
    dsimp only [liftKeyIndToPrf]
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hRel.base_eq]
    rw [(commonStepPrim_sim_hndlKemHybrid (C := hkdfPrfSpec) c.P (S.N_spk_tot * S.N_send_tot) c.tbl q hst.base hC).2
      (List (Bytes × DRKey)) (prfChalImpl c.P c.bChal c.ssStar) cCache]
    simp only [bind_assoc, pure_bind]
    refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    obtain ⟨hLen', hSpk'⟩ := commonStep_preserves_invs c.P (S.N_spk_tot * S.N_send_tot) c.tbl q hst.base hRel.len_inv hRel.spk_inv hC hp
    exact hCont p.1 _ cCache _ (prfRel_update_base hRel hUsed' hLen' hSpk')
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hkdfPrfInitStepPrim_rel c (.sendOPK u i) rfl u (sendOpkFlatIdx S u i) bundle used hUsed' pst hst cCache hRel k₁ k₂ hCont
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont .noneResp pst cCache hst hRelMono
  | initiateNoOPK u i bundle =>
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hkdfPrfInitStepPrim_rel c (.sendNoOPK u i) rfl u (sendNoOpkFlatIdx S u i) bundle used hUsed' pst hst cCache hRel k₁ k₂ hCont
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact hCont .noneResp pst cCache hst hRelMono
  | acceptOPK kB j o hdr => exact hkdfPrfAcceptOpk_rel c used hUsed' kB j o hdr pst hst cCache hRel k₁ k₂ hCont
  | acceptNoOPK kB j l hdr => exact hkdfPrfAcceptNoOpk_rel c used hUsed' kB j l hdr pst hst cCache hRel k₁ k₂ hCont
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [hkdfPrfStepPrim, hndlPrfHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    exact hCommon trivial

/-! ## 5. Full Hop 3 theorem (`hop3_hkdfPrf_bound`) -/

private theorem evalDistEq_hndlHkdfPrfRedBody_eq_hybrid {S : Setup} (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (bChal : Bool) :
    (sampleBytes32 >>= fun ssStar =>
      Prod.fst <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar) (hndlHkdfPrfRedBody S b A.1 k)).run []) =ᵈ
    hndlPrfHybridExp S P (if bChal then k.val else k.val + 1) A.1 := by
  unfold hndlHkdfPrfRedBody hndlPrfHybridExp sampleHndlTables
  let impl (ssStar : Bytes) :=
    (primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + prfChalImpl P bChal ssStar
  let runBody := fun kemKeys ekSks ekPks kemEncs randSsBase =>
    if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
    else do
      let secb ← embedUnifTo ($ᵗ Bool)
      let (b', finalPst) ←
        runWithFuel (hkdfPrfStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val)
          A.1.run (HndlPrfState.empty S secb) b.q_total
      let clean ← allTestedCleanHndlPrim finalPst.base
      if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb)
  have hLhsClean :
      (sampleBytes32 >>= fun ssStar => Prod.fst <$> (simulateQ (impl ssStar) (hndlHkdfPrfRedBody S b A.1 k)).run []) = _ :=
    bind_congr fun ssStar => simulateQ_hndlPrecomp_stateT_bind (C := hkdfPrfSpec) S P
      (prfChalImpl P bChal ssStar) [] (fun x => x)
      (fun kk kc idx => primChalQ (.kemEncaps (kk (pairUnflat S idx).1).1 (kc idx)))
      (fun kk kc idx => P.kemEncaps (kk (pairUnflat S idx).1).1 (kc idx))
      (fun _ _ _ => SimPure.primQ P _) runBody
  change (sampleBytes32 >>= fun ssStar => Prod.fst <$> (simulateQ (impl ssStar) (hndlHkdfPrfRedBody S b A.1 k)).run []) =ᵈ _
  rw [hLhsClean]
  have hStepAll :
      (sampleBytes32 >>= fun ssStar =>
       sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
       sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
       sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
       sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
       Prod.fst <$> (simulateQ (impl ssStar)
         (runBody kemKeys ekSks (fun s => P.x25519Base (ekSks s))
           (fun idx => P.kemEncaps (kemKeys (pairUnflat S idx).1).1 (kemCoins idx)) randSsBase)).run []) =ᵈ
      (sampleBytes32 >>= fun ssStar =>
       sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
       sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
       sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
       sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
       hndlPrfHybridExpAt S P (if bChal then k.val else k.val + 1) A.1
         { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins,
           randSs := Function.update randSsBase k ssStar }) := by
    refine evalDistEq_bind_right_of_mem_support _ fun ssStar _ =>
      evalDistEq_bind_right_of_mem_support _ fun kemKeys _ =>
      evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
      evalDistEq_bind_right_of_mem_support _ fun kemCoins _ =>
      evalDistEq_bind_right_of_mem_support _ fun randSsBase _ => ?_
    let tbl : HndlTables S :=
      { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins, randSs := Function.update randSsBase k ssStar }
    let ekPks : EkVecFn S := fun s => P.x25519Base (ekSks s)
    let kemEncs : PairVecFn S (Option (Bytes × Bytes)) := fun idx => P.kemEncaps (kemKeys (pairUnflat S idx).1).1 (kemCoins idx)
    have hEnc : ∀ idx, kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2 :=
      fun idx => by unfold kemEncAt; dsimp only [kemEncs, tbl]; rw [pairFlatIdx_pairUnflat]
    let ctx : PrfCtx S := ⟨P, b, tbl, k, bChal, ssStar, Function.update_self k ssStar randSsBase,
      ekPks, fun _ => rfl, kemEncs, hEnc, randSsBase, fun idx hne => (Function.update_of_ne hne ssStar randSsBase).symm⟩
    unfold hndlPrfHybridExpAt; dsimp only [runBody, impl]
    rw [hasBadPrecompTable_eq_badHndlTable P tbl ekPks kemEncs (fun _ => rfl) (fun b s => by rw [hEnc, pairUnflat_pairFlatIdx])]
    cases badHndlTable P tbl
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        simulateQ_embedUnifTo_stateT, map_bind, bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
      have hRel0 : PrfRel S b tbl k.val bChal 0 (HndlPrfState.empty S secb) [] (HndlPrfState.empty S secb) :=
        ⟨Nat.zero_le _, rfl, stateLenInv_empty S secb 0, SpkTableInv.empty S tbl secb,
          fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ _ => rfl⟩
      have hRun := evalDistEq_simulateQ_runWithFuel_stateT_rel P (prfChalImpl P bChal ssStar)
        (hkdfPrfStepPrim S b tbl.kemKeys tbl.ekSks ekPks kemEncs randSsBase k.val)
        (hndlPrfHybridImpl S P (if bChal then k.val else k.val + 1) tbl)
        (PrfRel S b tbl k.val bChal) b.q_total
        (fun used q s₁ t s₂ hUsed' hRel k₁ k₂ hCont => hkdfPrfStepPrim_rel ctx used hUsed' q s₁ s₂ t hRel k₁ k₂ hCont)
        A.1.run 0 b.q_total (by omega) A.2.2.2.2.1
        (HndlPrfState.empty S secb) [] (HndlPrfState.empty S secb) hRel0
        (fun b' finalPst cCache => Prod.fst <$> (simulateQ (impl ssStar)
          (allTestedCleanHndlPrim finalPst.base >>= fun clean =>
            if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))).run cCache)
        (fun b' finalHst => if !allTestedCleanHndl P finalHst.base then $ᵗ Bool else pure (b' == secb))
        (fun b' s₁' t' s₂' _ _ _ hRel' => by
          dsimp only [impl]
          rw [simulateQ_bind, StateT.run_bind, hRel'.base_eq,
            (allTestedCleanHndlPrim_simPure P s₂'.base hRel'.len_inv.sess_len hRel'.len_inv.resp_len).2 _ _ t', pure_bind]
          cases allTestedCleanHndl P s₂'.base
          · simp [simulateQ_embedUnifTo_stateT, map_eq_bind_pure_comp]
          · simp [simulateQ_pure, StateT.run_pure])
      simpa only [impl, simulateQ_bind, StateT.run_bind, map_bind, bind_assoc] using hRun
    · simp [simulateQ_embedUnifTo_stateT, map_eq_bind_pure_comp]
  simp only [bind_assoc, pure_bind]
  refine hStepAll.trans ((evalDistEq_bind_bind_swap sampleBytes32 _ _).trans <|
    evalDistEq_bind_right_of_mem_support _ fun kemKeys _ =>
    (evalDistEq_bind_bind_swap sampleBytes32 _ _).trans <|
    evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
    (evalDistEq_bind_bind_swap sampleBytes32 _ _).trans <|
    evalDistEq_bind_right_of_mem_support _ fun kemCoins _ => ?_)
  simpa only [bind_assoc, pure_bind] using
    (evalDist_sampleFinVec_split_at (n := S.N_spk_tot * S.N_send_tot) sampleBytes32 k).symm.bind_left
      (fun randSs => hndlPrfHybridExpAt S P (if bChal then k.val else k.val + 1) A.1
        { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins, randSs := randSs })

/-- Hop 2 → Hop 3 concrete bound: replacing `P.hkdfDerive96 (dhPrefix ++ randSs idx)` on every
honest PQSPK pair slot `idx : Fin (S.N_spk_tot * S.N_send_tot)` by an independent lazy random
function `evalPrfCache` incurs at most `(S.N_spk_tot * S.N_send_tot) * HkdfPrf P (hndlHkdfPrfRed S b A)`. -/
theorem hop3_hkdfPrf_bound (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlPrfHybridExp S P 0 A.1].boolDist
      𝒟[hndlPrfHybridExp S P (S.N_spk_tot * S.N_send_tot) A.1] ≤
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := by
  by_cases hM : S.N_spk_tot * S.N_send_tot = 0
  · rw [hM]; simp
  · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
    let M := S.N_spk_tot * S.N_send_tot
    let R : Bool → Fin M → ProbComp Bool := fun bChal k =>
      sampleBytes32 >>= fun ssStar =>
      Prod.fst <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
          prfChalImpl P bChal ssStar) (hndlHkdfPrfRedBody S b A.1 k)).run []
    have hExpEq : hkdfPrfExp P (hndlHkdfPrfRed S b A) =ᵈ
        (do let bChal ← ($ᵗ Bool : ProbComp Bool)
            let z ← if bChal then (sampleFin M >>= R true) else (sampleFin M >>= R false)
            pure (z == bChal)) := by
      unfold hkdfPrfExp hndlHkdfPrfRed; simp only [hM, ↓reduceDIte]
      refine evalDistEq_bind_right_of_mem_support _ fun bChal _ => ?_
      have hBranch :
          (sampleBytes32 >>= fun ssStar =>
           (simulateQ ((primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) +
             prfChalImpl P bChal ssStar)
             (embedUnifTo (sampleFin M) >>= fun k => hndlHkdfPrfRedBody S b A.1 k)).run [] >>= fun p =>
           pure (p.1 == bChal)) =ᵈ
          ((sampleFin M >>= R bChal) >>= fun z => pure (z == bChal)) := by
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedUnifTo_stateT, bind_assoc, pure_bind]
        refine (evalDistEq_bind_bind_swap sampleBytes32 (sampleFin M) _).trans
          (evalDistEq_bind_right_of_mem_support _ fun k _ => ?_)
        dsimp only [R]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; rfl
      cases bChal <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢; exact hBranch)
    have hPrfEq : HkdfPrf P (hndlHkdfPrfRed S b A) =
        𝒟[sampleFin M >>= R true].boolDist 𝒟[sampleFin M >>= R false] := by
      unfold HkdfPrf; rw [hExpEq.evalDist_eq]
      exact boolBias_bind_uniformBool_beq_eq_boolDist (sampleFin M >>= R true) (sampleFin M >>= R false)
    have hTrue : ∀ k : Fin M, 𝒟[R true k] = 𝒟[hndlPrfHybridExp S P k.val A.1] := fun k => by
      simpa only [↓reduceIte] using (evalDistEq_hndlHkdfPrfRedBody_eq_hybrid P b A k true).evalDist_eq
    have hFalse : ∀ k : Fin M, 𝒟[R false k] = 𝒟[hndlPrfHybridExp S P (k.val + 1) A.1] := fun k => by
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        (evalDistEq_hndlHkdfPrfRedBody_eq_hybrid P b A k false).evalDist_eq
    have hTele := boolDist_uniformAvg_telescope M
      (fun j => hndlPrfHybridExp S P j A.1) (R true) (R false) 0
      (fun k => by rw [hTrue k]; simp) (fun k => by rw [hFalse k])
    simpa only [hPrfEq, add_zero] using hTele

end Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf
