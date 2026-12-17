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
# Hop 2: KEM IND-CCA2 + δ-Correctness Hybrid (`H_0` → `H_M`)

Reduces the distinguishing distance between KEM hybrid `H_0` (real encapsulated shared secrets on all
honest PQSPK bundles) and `H_M` (`M = S.N_spk_tot * S.N_send_tot`, independent uniform 32-byte
shared secrets on all honest PQSPK bundles) to `M * (KemIndCca P (hndlKemCcaRed S b A) + δ)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop2KemCca

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh (AcceptKeysInput BoundedAdv Bytes DRKey HandshakeHdr KemDeltaCorrect
  KeyIndAdversary KeyIndQuery KeyIndResponse KeyIndState PreKeyBundleInput PrimBaseSpec
  Primitives PrincipalEntry QueryBudget SessionId Setup SpkBundleEntry WellFormedKemδ
  buildSecrets checkAndMarkKyberBaseKeySeen encodeEC encodeKEM findHonestPrincipal
  kemHonestExchangeFails koskBundleOk koskSenderOk kyberCtLen primBaseImpl recordKeyIndResp
  resolveSigPk sampleBytes32 sampleCoins32 sampleKemKeyGen sampleRandom64 sampleScalar32)
open MeasureTheory (Measure lintegral_congr lintegral_mono lintegral_add_right measure_ne_top)
open OracleComp.ProgramLogic (wp_add wp_mono_of_support)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (KemIndCca KemIndCcaAdv allTestedCleanHndl
  hndlRedPrimBudget kemCcaSpec kemIndCcaExp pairFlatIdx sendNoOpkFlatIdx sendOpkFlatIdx
  sendSlotIdx spkFlatIdx)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (boolBias_bind_uniformBool_beq_eq_boolDist
  boolDist_uniformAvg_telescope chalQ embedUnifTo evalDist_bind_true_eq_wp
  evalDist_pure_true_eq_ite evalDist_sampleFinVec_split_at
  length_of_mem_support_sampleCoins32 primChalQ sampleFin sampleFinVec
  simulateQ_embedUnifTo)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables acceptKeysPreChecks
  badHndlTable badHndlTable_eq_false_iff findHonestBundleIdx findHonestCtSlotBelow
  findHonestCtSlotBelow_eq_some_imp findHonestCtSlotBelow_lt_of_kemCtAt
  findHonestCtSlotBelow_succ_of_kemCtAt findHonestCtSlotBelow_succ_of_ne_bundle
  findHonestCtSlotBelow_succ_of_ne_ct hasCtCollision hndlKemHybridExp hndlKemHybridExpAt
  hndlKemHybridExpCoreAt hndlKemHybridImpl hndlKemHybridInitiate kemCtAt kemEncAt
  pairFlatIdx_pairUnflat pairUnflat pairUnflat_pairFlatIdx sampleHndlTables)
open Computational.Proofs.Hndl.Pqxdh.PrimSimBase (EkVecFn IsPrimRightBounded KemKeysFn
  PairVecFn SimPure SpkTableInv StateLenInv acceptKeysPreChecksPrim
  acceptKeysPreChecksPrim_bounded acceptKeysPreChecksPrim_simPure allTestedCleanHndlPrim
  allTestedCleanHndlPrim_simPure commonStepPrim commonStepPrim_bounded
  commonStepPrim_sim_hndlKemHybrid_mask commonStep_preserves_invs evalDistEq_bind_bind_swap
  evalDistEq_of_eq evalDistEq_simulateQ_runWithFuel_rel evalPrim findHonestPrincipalPrim
  findHonestPrincipalPrim_bounded findHonestPrincipalPrim_simPure finishInitiatePrim
  finishInitiatePrim_bounded finishInitiatePrim_simProb finishInitiateProb
  finishInitiateProb_eq_stateT_match finishInitiateProb_maskPqspkSk
  finishInitiateProb_state_props hasBadPrecompTable hasBadPrecompTable_eq_of_pk_ct
  hndlRedShell_bounded hndlStepPrimBudget koskBundleOkPrim koskBundleOkPrim_bounded
  koskBundleOkPrim_simPure koskSenderOkPrim koskSenderOkPrim_bounded
  koskSenderOkPrim_simPure mapFinPrim maskPqspkSk maskPqspkSk_pred_eq
  maskPqspkSk_stateLenInv maskSpkEntry maskSpkEntry_pqspkSk_of_ne maskSpkEntry_proj
  pqspkB_eq_tbl_of_findHonestBundleIdx recordKeyIndRespPrim recordKeyIndRespPrim_bounded
  recordKeyIndRespPrim_simProb recordKeyIndResp_maskPqspkSk
  recordKeyIndResp_preserves_spkBundles resolveSigPkPrim resolveSigPkPrim_bounded
  resolveSigPkPrim_simPure runWithFuel sampleKemKeyGenPrim simulateQ_chalQ
  simulateQ_hndlPrecomp_bind stateLenInv_acceptNoOPK_tail stateLenInv_acceptOPK_tail
  stateLenInv_empty stateLenInv_finishInitiateProb support_simulateQ_of_inv_mono)

/-! ## 1. Coupling helpers, precomputed lookups, and PQSPK secret masking -/

private theorem boolDist_bind_le_of_eq_outside_bad {α : Type} (mx : ProbComp α)
    (f₁ f₂ : α → ProbComp Bool) (bad : α → Bool)
    (hEq : ∀ a ∈ support mx, bad a = false → f₁ a =ᵈ f₂ a) :
    𝒟[mx >>= f₁].boolDist 𝒟[mx >>= f₂] ≤ 𝒟[mx >>= fun a => pure (bad a)] {true} := by
  have hDir : ∀ g₁ g₂ : α → ProbComp Bool, (∀ a ∈ support mx, bad a = false → g₁ a =ᵈ g₂ a) →
      𝒟[mx >>= g₁] {true} ≤ 𝒟[mx >>= g₂] {true} + 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    intro g₁ g₂ h
    simp only [evalDist_bind_true_eq_wp, ← wp_add]
    refine wp_mono_of_support mx fun a ha => ?_
    cases hb : bad a
    · simp [(h a ha hb).evalDist_eq]
    · simp only [evalDist_pure_true_eq_ite, ↓reduceIte]
      exact (MeasureTheory.measure_le_one 𝒟[g₁ a] {true}).trans le_add_self
  exact ENNReal.absDiff_le_iff.mpr ⟨hDir f₁ f₂ hEq, hDir f₂ f₁ fun a ha hb => (hEq a ha hb).symm⟩

/-- Precomputed version of `findHonestCtSlotBelow` reading ciphertexts directly from `kemEncs`. -/
@[expose] def findHonestCtSlotBelowPrecomp (S : Setup)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (k : Nat) (b : Fin S.N_spk_tot) (ct : Bytes) : Option (Fin S.N_send_tot) :=
  (List.finRange S.N_send_tot).find? fun s =>
    decide ((pairFlatIdx S b s).val < k) &&
      ((kemEncs (pairFlatIdx S b s)).map Prod.snd == some ct)

private theorem findHonestCtSlotBelowPrecomp_eq {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s)
    (k : Nat) (b : Fin S.N_spk_tot) (ct : Bytes) :
    findHonestCtSlotBelowPrecomp S kemEncs k b ct = findHonestCtSlotBelow S P tbl k b ct := by
  unfold findHonestCtSlotBelowPrecomp findHonestCtSlotBelow
  congr 1; funext s; rw [hCt b s]

private abbrev KemHybInv (S : Setup) (tbl : HndlTables S) (used : ℕ) (st : KeyIndState S) : Prop :=
  StateLenInv S used st ∧ SpkTableInv S tbl st

/-! ## 2. Straight-line KEM IND-CCA2 reduction (`hndlKemCcaRed`) -/

/-- Initiator handler (`initiateOPK` / `initiateNoOPK`) for `hndlKemCcaRed`. -/
@[expose] def kemCcaInitStepPrim (S : Setup) (b : QueryBudget)
    (ekSks : Fin S.N_send_tot → Bytes) (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (kVal : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  if st.sessions.any (fun e => e.sid == sid) then pure (.noneResp, st)
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, st)
    | some (_, uEntry) =>
      koskBundleOkPrim (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
        (st.opkEntries.take S.N_opk_tot) (st.advKeys.take b.q_total) bundle >>= fun okKosk =>
      if !okKosk then pure (.noneResp, st)
      else
        resolveSigPkPrim (st.principals.take S.N_id) bundle.ikB >>= fun sigPkB =>
        primChalQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig) >>= fun vSpk =>
        primChalQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) >>= fun vPq =>
        if !(vSpk && vPq) then pure (.noneResp, st)
        else
          let ekASk := ekSks sSlot
          let ekAPk := ekPks sSlot
          (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
           | some bIdx =>
             let idx := pairFlatIdx S bIdx sSlot
             match kemEncs idx with
             | none => pure none
             | some (ss0, ct) => pure (some (if idx.val < kVal then randSs idx else ss0, ct))
           | none =>
             embedUnifTo sampleCoins32 >>= fun kemCoins =>
             primChalQ (.kemEncaps bundle.pqspkB kemCoins)) >>= fun kemRes =>
          match kemRes with
          | none => pure (.noneResp, st)
          | some (ss, kemCt) =>
            primChalQ (.x25519 uEntry.secIKA0 bundle.spkB) >>= fun dh1 =>
            primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
            primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
            (match bundle.opkB? with
             | none => pure none
             | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
            primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKeyReal =>
            finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st

/-- Shared responder core (`acceptOPK` / `acceptNoOPK`) for `hndlKemCcaRed`. -/
@[expose] def kemCcaAcceptCorePrim (S : Setup)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (sid : SessionId S) (kB : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPair? : Option (Bytes × Bytes)) (hdr : HandshakeHdr)
    (st : KeyIndState S) (mkSt1 : List (Nat × UInt32 × UInt32 × Bytes) → KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
  let accInp : AcceptKeysInput := {
    ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
    spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
    opkBSk? := opkPair?.map Prod.fst, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
    trustedPeer := true, replayOk := replayOk, hdr := hdr }
  acceptKeysPreChecksPrim accInp >>= fun okPre =>
  if !okPre then pure (.noneResp, st)
  else
    let bIdx := spkFlatIdx S kB j
    (match findHonestCtSlotBelowPrecomp S kemEncs kVal bIdx hdr.kemCt with
     | some s => pure (some (randSs (pairFlatIdx S bIdx s)))
     | none =>
       if bIdx == bStar && hdr.kemCt == ctStar then pure (some ssStar)
       else if bIdx == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
       else primChalQ (.kemDecaps bEntry.pqspkSk hdr.kemCt)) >>= fun ss? =>
    match ss? with
    | none => pure (.noneResp, st)
    | some ss =>
      primChalQ (.x25519 bEntry.spkSk hdr.ikAPk) >>= fun dh1 =>
      primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
      primChalQ (.x25519 bEntry.spkSk hdr.ekAPk) >>= fun dh3 =>
      (match opkPair? with
       | none => pure none
       | some (opkSk, _) => primChalQ (.x25519 opkSk hdr.ekAPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
      primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKey =>
      let st1 := mkSt1 usedTriples'
      findHonestPrincipalPrim (st.principals.take S.N_id) hdr.ikAPk >>= fun hp =>
      recordKeyIndRespPrim {
        sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
        opkPk? := opkPair?.map Prod.snd, pqspkPk := bEntry.pqspkPk, hdr := hdr,
        senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey } st1 >>= fun st2 =>
      match hp with
      | some _ => pure (.acceptFreshResp, st2)
      | none   => pure (.drKeyResp drKey, st2)

/-- Per-query dispatch step for `hndlKemCcaRed`. -/
@[expose] def kemCcaStepPrim (S : Setup) (b : QueryBudget)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes) (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (randSs : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S) :=
  match q with
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then pure (.noneResp, st)
    else kemCcaInitStepPrim S b ekSks ekPks kemEncs randSs kVal (.sendOPK u i) u
      (sendOpkFlatIdx S u i) bundle st
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then pure (.noneResp, st)
    else kemCcaInitStepPrim S b ekSks ekPks kemEncs randSs kVal (.sendNoOPK u i) u
      (sendNoOpkFlatIdx S u i) bundle st
  | .acceptOPK kB j o hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) &&
         hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then pure (.noneResp, st)
    else if st.usedRecvOPK.contains (kB.val, j.val, o.val) then pure (.noneResp, st)
    else
      koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
      if !okS then pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == kB.val),
              st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)),
              st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
        | some (_, kEntry), some (_, bEntry), some (_, oEntry) =>
          if oEntry.consumed then pure (.noneResp, st)
          else
            kemCcaAcceptCorePrim S kemEncs randSs kVal bStar ctStar ssStar (.recvOPK kB j o)
              kB j kEntry bEntry (some (oEntry.opkSk, oEntry.opkPk)) hdr st fun ut =>
                { st with
                  opkEntries := st.opkEntries.map (fun (idx, e) =>
                    if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                  usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK,
                  seenKyberBaseKeys := ut }
        | _, _, _ => pure (.noneResp, st)
  | .acceptNoOPK kB j l hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none &&
         hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then pure (.noneResp, st)
    else if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then pure (.noneResp, st)
    else
      koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) hdr.ikAPk >>= fun okS =>
      if !okS then pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == kB.val),
              st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
        | some (_, kEntry), some (_, bEntry) =>
          kemCcaAcceptCorePrim S kemEncs randSs kVal bStar ctStar ssStar (.recvNoOPK kB j l)
            kB j kEntry bEntry none hdr st fun ut =>
              { st with
                usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
                seenKyberBaseKeys := ut }
        | _, _ => pure (.noneResp, st)
  | q => commonStepPrim S kemKeys q st

/-- Body of `hndlKemCcaRed` for a fixed pair index `k : Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def hndlKemCcaRedBody (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (pkStar ctStar ssStar : Bytes) :
    OracleComp (PrimBaseSpec + kemCcaSpec) Bool :=
  let (bStar, _) := pairUnflat S k
  mapFinPrim S.N_spk_tot (fun _ => sampleKemKeyGenPrim (C := kemCcaSpec)) >>= fun kemKeysBase =>
  let kemKeys := Function.update kemKeysBase bStar (pkStar, ([] : Bytes))
  embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32) >>= fun ekSks =>
  mapFinPrim S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))) >>= fun ekPks =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32) >>= fun kemCoins =>
  mapFinPrim (S.N_spk_tot * S.N_send_tot) (fun idx =>
    if idx == k then pure (some (ssStar, ctStar))
    else
      let p := pairUnflat S idx
      primChalQ (.kemEncaps (kemKeys p.1).1 (kemCoins idx))) >>= fun kemEncs =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) >>= fun randSs =>
  if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
  else
    embedUnifTo ($ᵗ Bool) >>= fun secb =>
    runWithFuel (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs k.val bStar ctStar ssStar)
      A.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
    allTestedCleanHndlPrim finalSt >>= fun clean =>
    if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb)

/-- Straight-line, non-rewinding KEM IND-CCA2 reduction for Hop 2. -/
@[expose] def hndlKemCcaRed (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : KemIndCcaAdv where
  run pkStar ctStar ssStar :=
    if hM : S.N_spk_tot * S.N_send_tot = 0 then embedUnifTo ($ᵗ Bool)
    else
      haveI : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      embedUnifTo (sampleFin (S.N_spk_tot * S.N_send_tot)) >>= fun k =>
        hndlKemCcaRedBody S b A.1 k pkStar ctStar ssStar
  q_dec  := b.q_total
  q_prim := hndlRedPrimBudget S b

/-! ## 3. Query-budget compliance of `hndlKemCcaRed` -/

private theorem kemCcaInitStepPrim_bounded (S : Setup) (b : QueryBudget)
    (ekSks ekPks : EkVecFn S) (kemEncs : PairVecFn S (Option (Bytes × Bytes)))
    (randSs : PairVecFn S Bytes) (kVal : Nat) (sid : SessionId S) (u : Fin S.N_id)
    (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaInitStepPrim S b ekSks ekPks kemEncs randSs kVal sid u sSlot bundle st)
      (hndlStepPrimBudget S b) 0 := by
  unfold kemCcaInitStepPrim
  refine IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_
  cases st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact .pure0 _
  | some p =>
    have hP : (st.principals.take S.N_id).length ≤ S.N_id := by list_solve
    have hS : (st.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := by list_solve
    have hO : (st.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := by list_solve
    have hA : (st.advKeys.take b.q_total).length ≤ b.q_total := by list_solve
    refine ((koskBundleOkPrim_bounded (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
        (st.opkEntries.take S.N_opk_tot) (st.advKeys.take b.q_total) bundle).bind
      (p₂ := 4 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 14) (r₂ := 0) fun _ =>
      IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_).mono
      (by bound_solve [hndlStepPrimBudget, Setup.N_dh, Setup.N_sess_tot]) le_rfl
    refine ((resolveSigPkPrim_bounded (st.principals.take S.N_id) bundle.ikB).bind
      (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 13) (r₂ := 0) fun _ =>
      ((IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
      IsPrimRightBounded.ite (p := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 11) _
        (fun _ => .pure0 _) fun _ =>
      (IsPrimRightBounded.bind (p₁ := 1) (r₁ := 0)
        (p₂ := 3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 10) (r₂ := 0) ?_ fun kemRes => ?_).mono
        (by omega) le_rfl).mono (by omega) le_rfl).mono (by omega) le_rfl
    · cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
      | some bIdx => dsimp only; cases kemEncs (pairFlatIdx S bIdx sSlot) <;> exact .pure0 _
      | none =>
        exact ((IsPrimRightBounded.embedUnif sampleCoins32).bind (p₂ := 1) (r₂ := 0)
          fun kemCoins => IsPrimRightBounded.primQ (.kemEncaps bundle.pqspkB kemCoins)).mono (by omega) le_rfl
    · cases kemRes with
      | none => exact .pure0 _
      | some res =>
        have hDh4 : IsPrimRightBounded (match bundle.opkB? with
            | none => pure none
            | some (_, opkPk) => primChalQ (C := kemCcaSpec) (.x25519 (ekSks sSlot) opkPk) >>= fun dh4 => pure (some dh4)) 1 0 := by
          cases bundle.opkB? with
          | none => exact .pure0 _
          | some _ => exact (IsPrimRightBounded.primQ _).bind (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _
        refine ((IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
          (IsPrimRightBounded.primQ _).bind fun _ => hDh4.bind fun _ =>
          (IsPrimRightBounded.primQ _).bind fun _ =>
          finishInitiatePrim_bounded S sid p.2 bundle (ekSks sSlot) (ekPks sSlot) res.2 _ st).mono ?_ le_rfl
        omega

private theorem kemCcaAcceptCorePrim_bounded (S : Setup)
    (kemEncs : PairVecFn S (Option (Bytes × Bytes))) (randSs : PairVecFn S Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (sid : SessionId S) (kB : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPair? : Option (Bytes × Bytes))
    (hdr : HandshakeHdr) (st : KeyIndState S) (mkSt1 : List (Nat × UInt32 × UInt32 × Bytes) → KeyIndState S) :
    IsPrimRightBounded
      (kemCcaAcceptCorePrim S kemEncs randSs kVal bStar ctStar ssStar sid kB j
        kEntry bEntry opkPair? hdr st mkSt1)
      (S.N_id + 8 * S.N_send_tot + 12) 1 := by
  unfold kemCcaAcceptCorePrim
  have hP : (st.principals.take S.N_id).length ≤ S.N_id := by list_solve
  have hSs : IsPrimRightBounded
      (match findHonestCtSlotBelowPrecomp S kemEncs kVal (spkFlatIdx S kB j) hdr.kemCt with
       | some s => pure (some (randSs (pairFlatIdx S (spkFlatIdx S kB j) s)))
       | none =>
         if spkFlatIdx S kB j == bStar && hdr.kemCt == ctStar then pure (some ssStar)
         else if spkFlatIdx S kB j == bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
         else primChalQ (.kemDecaps bEntry.pqspkSk hdr.kemCt)) 1 1 := by
    cases findHonestCtSlotBelowPrecomp S kemEncs kVal (spkFlatIdx S kB j) hdr.kemCt with
    | some _ => exact .pure0 _
    | none => exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
        (IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.chalQ _).mono (Nat.zero_le _) le_rfl)
          (fun _ => (IsPrimRightBounded.primQ _).mono le_rfl (Nat.zero_le _)))
  refine ((acceptKeysPreChecksPrim_bounded _).bind (p₂ := S.N_id + 8 * S.N_send_tot + 7) (r₂ := 1) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
    (hSs.bind (p₂ := S.N_id + 8 * S.N_send_tot + 6) (r₂ := 0) fun ss? => by
      cases ss? with
      | none => exact .pure0 _
      | some ss =>
        dsimp only
        have hDh4 : IsPrimRightBounded (match opkPair? with
            | none => pure none
            | some (opkSk, _) => primChalQ (C := kemCcaSpec) (.x25519 opkSk hdr.ekAPk) >>= fun dh4 => pure (some dh4)) 1 0 := by
          cases opkPair? with
          | none => exact .pure0 _
          | some _ => exact (IsPrimRightBounded.primQ _).bind (p₂ := 0) (r₂ := 0) fun _ => IsPrimRightBounded.pure _
        refine ((IsPrimRightBounded.primQ (C := kemCcaSpec) (.x25519 bEntry.spkSk hdr.ikAPk)).bind fun dh1 =>
          (IsPrimRightBounded.primQ (.x25519 kEntry.secIKA0 hdr.ekAPk)).bind fun dh2 =>
          (IsPrimRightBounded.primQ (.x25519 bEntry.spkSk hdr.ekAPk)).bind fun dh3 =>
          hDh4.bind fun dh4? =>
          (IsPrimRightBounded.primQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss))).bind fun drKey =>
          (findHonestPrincipalPrim_bounded (st.principals.take S.N_id) hdr.ikAPk).bind
            (p₂ := 8 * S.N_send_tot) (r₂ := 0) fun hp =>
            ((recordKeyIndRespPrim_bounded (C := kemCcaSpec) (S := S) _ _).bind (p₂ := 0) (r₂ := 0) fun st2 =>
              by cases hp <;> exact IsPrimRightBounded.pure (C := kemCcaSpec) _).mono (by omega) le_rfl).mono ?_ le_rfl
        omega
    ).mono (by omega) (by omega)).mono ?_ ?_
  · omega
  · omega

theorem kemCcaStepPrim_bounded (S : Setup) (b : QueryBudget)
    (kemKeys : KemKeysFn S) (ekSks ekPks : EkVecFn S)
    (kemEncs : PairVecFn S (Option (Bytes × Bytes))) (randSs : PairVecFn S Bytes)
    (kVal : Nat) (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    IsPrimRightBounded
      (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs kVal bStar ctStar ssStar q st)
      (hndlStepPrimBudget S b) 1 := by
  have hP : (st.principals.take S.N_id).length ≤ S.N_id := by list_solve
  have hA : (st.advKeys.take b.q_total).length ≤ b.q_total := by list_solve
  have hAccWrap : ∀ (c₁ c₂ : Bool) (ikAPk : Bytes)
      (body : OracleComp (PrimBaseSpec + kemCcaSpec) (KeyIndResponse × KeyIndState S)),
      IsPrimRightBounded body (S.N_id + 8 * S.N_send_tot + 12) 1 →
      IsPrimRightBounded (if c₁ then pure (.noneResp, st) else if c₂ then pure (.noneResp, st) else
        koskSenderOkPrim (st.principals.take S.N_id) (st.advKeys.take b.q_total) ikAPk >>= fun okS =>
        if !okS then pure (.noneResp, st) else body) (hndlStepPrimBudget S b) 1 := fun _ _ _ _ hB =>
    IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
    IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
    ((koskSenderOkPrim_bounded (st.principals.take S.N_id) (st.advKeys.take b.q_total) _).bind
      (p₂ := S.N_id + 8 * S.N_send_tot + 12) (r₂ := 1) fun _ =>
      IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => hB).mono
      (by bound_solve [hndlStepPrimBudget, Setup.N_dh, Setup.N_sess_tot]) (by omega)
  cases q with
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    dsimp only [kemCcaStepPrim]
    exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      (kemCcaInitStepPrim_bounded S b ekSks ekPks kemEncs randSs kVal _ u _ bundle st).mono le_rfl (Nat.zero_le _)
  | acceptOPK kB j o hdr =>
    refine hAccWrap _ _ _ _ ?_
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => exact .pure0 _ | some kP =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => exact .pure0 _ | some bP =>
    cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => exact .pure0 _ | some oP =>
    exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      kemCcaAcceptCorePrim_bounded S kemEncs randSs kVal bStar ctStar ssStar (.recvOPK kB j o)
        kB j kP.2 bP.2 (some (oP.2.opkSk, oP.2.opkPk)) hdr st _
  | acceptNoOPK kB j l hdr =>
    refine hAccWrap _ _ _ _ ?_
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => exact .pure0 _ | some kP =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => exact .pure0 _ | some bP =>
    exact kemCcaAcceptCorePrim_bounded S kemEncs randSs kVal bStar ctStar ssStar (.recvNoOPK kB j l)
      kB j kP.2 bP.2 none hdr st _
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [kemCcaStepPrim]
    exact (commonStepPrim_bounded S kemKeys _ st).mono (by bound_solve [hndlStepPrimBudget]) (Nat.zero_le _)

theorem hndlKemCcaRed_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (hndlKemCcaRed S b A).Bounded ∧
    (hndlKemCcaRed S b A).q_dec ≤ b.q_total ∧
    (hndlKemCcaRed S b A).q_prim ≤ hndlRedPrimBudget S b := by
  have hRun : ∀ pkStar ctStar ssStar,
      IsPrimRightBounded ((hndlKemCcaRed S b A).run pkStar ctStar ssStar)
        (hndlRedPrimBudget S b) b.q_total := by
    intro pkStar ctStar ssStar
    dsimp only [hndlKemCcaRed]
    split_ifs with hM
    · exact (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _)
    · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
      refine ((IsPrimRightBounded.embedUnif (sampleFin (S.N_spk_tot * S.N_send_tot))).bind fun k =>
        hndlRedShell_bounded (C := kemCcaSpec) S b A.1
          (fun kk => Function.update kk (pairUnflat S k).1 (pkStar, ([] : Bytes)))
          (fun kk kc idx => if idx == k then pure (some (ssStar, ctStar))
            else primChalQ (.kemEncaps (kk (pairUnflat S idx).1).1 (kc idx)))
          (fun _ _ _ => IsPrimRightBounded.ite _ (fun _ => .pure0 _) (fun _ => IsPrimRightBounded.primQ _))
          (fun kk ek ep ke rs => kemCcaStepPrim S b kk ek ep ke rs k.val (pairUnflat S k).1 ctStar ssStar)
          (fun kk ek ep ke rs => kemCcaStepPrim_bounded S b kk ek ep ke rs k.val (pairUnflat S k).1 ctStar ssStar)
          (KeyIndState.empty S) id).mono (by omega) (by omega)
  exact ⟨⟨fun pk ct ss => (hRun pk ct ss).2, fun pk ct ss => (hRun pk ct ss).1⟩, le_rfl, le_rfl⟩

/-! ## 4. Relational simulation soundness and exact step-by-step matching -/

private theorem kemHybAcceptRec_preserves_inv {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (used : ℕ) (sid : SessionId S) (kP : PrincipalEntry)
    (bP : SpkBundleEntry) (opkPk? : Option Bytes) (hdr : HandshakeHdr)
    (st st1 : KeyIndState S) (hSpk : SpkTableInv S tbl st) (hSpk1 : st1.spkBundles = st.spkBundles)
    (hLenRec : ∀ (drKey : DRKey) (st2 : KeyIndState S),
      ((), st2) ∈ support ((recordKeyIndResp S P {
        sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?,
        pqspkPk := bP.pqspkPk, hdr := hdr,
        senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
        drKeyReal := drKey, drKeyRand := drKey }).run st1) →
      StateLenInv S (used + 1) st2)
    (drKey : DRKey) {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support ((do
      set st1
      recordKeyIndResp S P {
        sid := sid, respIkPk := kP.ikAPk, spkPk := bP.spkPk, opkPk? := opkPk?,
        pqspkPk := bP.pqspkPk, hdr := hdr,
        senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
        drKeyReal := drKey, drKeyRand := drKey }
      match findHonestPrincipal P st.principals hdr.ikAPk with
      | some _ => return KeyIndResponse.acceptFreshResp
      | none => return KeyIndResponse.drKeyResp drKey :
      StateT (KeyIndState S) ProbComp KeyIndResponse).run st)) :
    KemHybInv S tbl (used + 1) p.2 := by
  simp only [StateT.run_bind, StateT.run_set, pure_bind, mem_support_bind_iff] at hp
  rcases hp with ⟨⟨_, st2⟩, hR, hp⟩
  have hSpk2 := (recordKeyIndResp_preserves_spkBundles P _ _ hR).trans hSpk1
  cases hFp : findHonestPrincipal P st.principals hdr.ikAPk <;>
    (simp only [hFp, StateT.run_pure, mem_support_pure_iff] at hp; subst hp;
     exact ⟨hLenRec _ st2 hR, fun x hx => hSpk x (hSpk2 ▸ hx)⟩)

/-- Step invariant preservation for `hndlKemHybridImpl`. -/
private theorem hndlKemHybridImpl_preserves_inv {S : Setup} (P : Primitives) (kVal : Nat)
    (tbl : HndlTables S) (used : ℕ) (q : KeyIndQuery S) (st : KeyIndState S)
    (hInv : KemHybInv S tbl used st) :
    ∀ p ∈ support ((hndlKemHybridImpl S P kVal tbl q).run st), KemHybInv S tbl (used + 1) p.2 := by
  rcases hInv with ⟨hLen, hSpk⟩
  have hMono : KemHybInv S tbl (used + 1) st := ⟨hLen.mono (Nat.le_succ used), hSpk⟩
  have hInit : ∀ (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
      (bundle : PreKeyBundleInput), (sendSlotIdx sid).isSome = true →
      ∀ p ∈ support ((hndlKemHybridInitiate S P kVal tbl sid u sSlot bundle).run st),
        KemHybInv S tbl (used + 1) p.2 := by
    intro sid u sSlot bundle hSlot p hp
    unfold hndlKemHybridInitiate at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hAny : st.sessions.any (fun e => e.sid == sid)
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
      cases hPrin : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => supp_solve [hPrin, mem_support_pure_iff]
      | some uP =>
        simp only [hPrin] at hp
        cases hK : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
        · supp_solve [hK, mem_support_pure_iff]
        · simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          split_ifs at hp with hSig
          · supp_solve [mem_support_pure_iff]
          · have hFin : ∀ ss kemCt,
                p ∈ support (finishInitiateProb S P sid uP.2 bundle (tbl.ekSks sSlot) kemCt
                  (P.hkdfDerive96 (buildSecrets (P.x25519 uP.2.secIKA0 bundle.spkB)
                    (P.x25519 (tbl.ekSks sSlot) bundle.ikB) (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                    (bundle.opkB?.map fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk) ss)) st) →
                KemHybInv S tbl (used + 1) p.2 := fun _ _ hp' =>
              ⟨stateLenInv_finishInitiateProb hLen hSlot hAny hp',
                fun x hx => hSpk x ((finishInitiateProb_state_props hp').1 ▸ hx)⟩
            cases hHon : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
            | some bIdx =>
              simp only [hHon] at hp
              cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
              | none => supp_solve [hEnc, mem_support_pure_iff]
              | some _ => simp only [hEnc] at hp; exact hFin _ _ (by rwa [finishInitiateProb_eq_stateT_match])
            | none =>
              simp only [hHon, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                bind_assoc, pure_bind, mem_support_bind_iff] at hp
              rcases hp with ⟨coins, _, hp⟩
              cases hEnc : P.kemEncaps bundle.pqspkB coins with
              | none => supp_solve [hEnc, mem_support_pure_iff]
              | some _ => simp only [hEnc] at hp; exact hFin _ _ (by rwa [finishInitiateProb_eq_stateT_match])
    · supp_solve [hAny, mem_support_pure_iff]
  cases q with
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    intro p hp; dsimp only [hndlKemHybridImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp
    · supp_solve [mem_support_pure_iff]
    · exact hInit _ u _ bundle (by simp [sendSlotIdx]) p hp
  | acceptOPK kB j o hdr =>
    intro p hp; dsimp only [hndlKemHybridImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp with hHdr hUsed hKosk <;> try supp_solve [mem_support_pure_iff]
    cases hP : st.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => supp_solve [hP, mem_support_pure_iff] | some kP =>
    simp only [hP] at hp
    cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
    | none => supp_solve [hB, mem_support_pure_iff] | some bP =>
    simp only [hB] at hp
    cases hO : st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
    | none => supp_solve [hO, mem_support_pure_iff] | some oP =>
    simp only [hO] at hp
    split_ifs at hp with hCons hPre <;> try supp_solve [mem_support_pure_iff]
    let usedTriples' := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2
    let st1 : KeyIndState S := { st with
      opkEntries := st.opkEntries.map (fun (idx, e) =>
        if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
      usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK, seenKyberBaseKeys := usedTriples' }
    have hLenR : ∀ (drKey : DRKey) (st2 : KeyIndState S),
        ((), st2) ∈ support ((recordKeyIndResp S P {
          sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
          opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
          senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
          drKeyReal := drKey, drKeyRand := drKey }).run st1) → StateLenInv S (used + 1) st2 := fun _ _ hR =>
      stateLenInv_acceptOPK_tail kB j o usedTriples' _ rfl hLen (Bool.eq_false_iff.mpr hUsed) hR
    cases hSlot : findHonestCtSlotBelow S P tbl kVal (spkFlatIdx S kB j) hdr.kemCt with
    | some _ => simp only [hSlot] at hp; exact kemHybAcceptRec_preserves_inv P tbl used (.recvOPK kB j o) kP.2 bP.2 (some oP.2.opkPk) hdr st st1 hSpk rfl hLenR _ hp
    | none =>
      simp only [hSlot] at hp
      cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
      | none => supp_solve [hDec, mem_support_pure_iff]
      | some _ => simp only [hDec] at hp; exact kemHybAcceptRec_preserves_inv P tbl used (.recvOPK kB j o) kP.2 bP.2 (some oP.2.opkPk) hdr st st1 hSpk rfl hLenR _ hp
  | acceptNoOPK kB j l hdr =>
    intro p hp; dsimp only [hndlKemHybridImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp with hHdr hUsed hKosk <;> try supp_solve [mem_support_pure_iff]
    cases hP : st.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => supp_solve [hP, mem_support_pure_iff] | some kP =>
    simp only [hP] at hp
    cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
    | none => supp_solve [hB, mem_support_pure_iff] | some bP =>
    simp only [hB] at hp
    cases hChk : checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
    | mk replayOk usedTriples' =>
    simp only [hChk] at hp; split_ifs at hp with hPre; · supp_solve [mem_support_pure_iff]
    let st1 : KeyIndState S := { st with
      usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK, seenKyberBaseKeys := usedTriples' }
    have hLenR : ∀ (drKey : DRKey) (st2 : KeyIndState S),
        ((), st2) ∈ support ((recordKeyIndResp S P {
          sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
          opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
          senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
          drKeyReal := drKey, drKeyRand := drKey }).run st1) → StateLenInv S (used + 1) st2 := fun _ _ hR =>
      stateLenInv_acceptNoOPK_tail kB j l usedTriples' _ rfl hLen (Bool.eq_false_iff.mpr hUsed) hR
    cases hSlot : findHonestCtSlotBelow S P tbl kVal (spkFlatIdx S kB j) hdr.kemCt with
    | some _ => simp only [hSlot] at hp; exact kemHybAcceptRec_preserves_inv P tbl used (.recvNoOPK kB j l) kP.2 bP.2 none hdr st st1 hSpk rfl hLenR _ hp
    | none =>
      simp only [hSlot] at hp
      cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
      | none => supp_solve [hDec, mem_support_pure_iff]
      | some _ => simp only [hDec] at hp; exact kemHybAcceptRec_preserves_inv P tbl used (.recvNoOPK kB j l) kP.2 bP.2 none hdr st st1 hSpk rfl hLenR _ hp
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    exact fun _ hp => commonStep_preserves_invs P kVal tbl _ st hLen hSpk trivial hp

private structure CcaCtx (S : Setup) where
  P        : Primitives
  b        : QueryBudget
  tbl      : HndlTables S
  k        : Fin (S.N_spk_tot * S.N_send_tot)
  bChal    : Bool
  ss0      : Bytes
  ctStar   : Bytes
  kemKeys  : KemKeysFn S
  ekPks    : EkVecFn S
  kemEncs  : PairVecFn S (Option (Bytes × Bytes))
  hNoBad   : badHndlTable P tbl = false
  hEncStar : kemEncAt P tbl (pairUnflat S k).1 (pairUnflat S k).2 = some (ss0, ctStar)
  hDecStar : bChal = true → P.kemDecaps (tbl.kemKeys (pairUnflat S k).1).2 ctStar = some ss0
  hPk      : ∀ bIdx, (kemKeys bIdx).1 = (tbl.kemKeys bIdx).1
  hSkNe    : ∀ bIdx, bIdx ≠ (pairUnflat S k).1 → (kemKeys bIdx).2 = (tbl.kemKeys bIdx).2
  hSkStar  : (kemKeys (pairUnflat S k).1).2 = []
  hEk      : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s)
  hEncNe   : ∀ idx, idx ≠ k → kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2
  hEncEq   : kemEncs k = some (if bChal then ss0 else tbl.randSs k, ctStar)
  hCt      : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd = kemCtAt P tbl bIdx sSlot

private abbrev CcaCtx.bStar {S : Setup} (c : CcaCtx S) : Fin S.N_spk_tot := (pairUnflat S c.k).1
private abbrev CcaCtx.ssStar {S : Setup} (c : CcaCtx S) : Bytes := if c.bChal then c.ss0 else c.tbl.randSs c.k
private abbrev CcaCtx.kTarget {S : Setup} (c : CcaCtx S) : ℕ := if c.bChal then c.k.val else c.k.val + 1
private abbrev CcaCtx.decImpl {S : Setup} (c : CcaCtx S) : QueryImpl kemCcaSpec ProbComp :=
  fun (.decaps ct) => if ct == c.ctStar || ct.length != kyberCtLen then pure none
    else pure (c.P.kemDecaps (c.tbl.kemKeys c.bStar).2 ct)
private theorem CcaCtx.hNoCt {S : Setup} (c : CcaCtx S) : hasCtCollision c.P c.tbl = false :=
  ((badHndlTable_eq_false_iff c.P c.tbl).mp c.hNoBad).2.2

private theorem kemCcaInit_dhTail_sim_mask {S : Setup} (P : Primitives)
    (bStar : Fin S.N_spk_tot) (decImpl : QueryImpl kemCcaSpec ProbComp)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk : Bytes) (hEk : ekAPk = P.x25519Base ekASk) (ss kemCt : Bytes)
    (st : KeyIndState S) {used : ℕ} (hLenM : StateLenInv S used (maskPqspkSk S bStar st)) :
    simulateQ (primBaseImpl P + decImpl)
      (primChalQ (C := kemCcaSpec) (.x25519 uEntry.secIKA0 bundle.spkB) >>= fun dh1 =>
       primChalQ (.x25519 ekASk bundle.ikB) >>= fun dh2 =>
       primChalQ (.x25519 ekASk bundle.spkB) >>= fun dh3 =>
       (match bundle.opkB? with
        | none => pure none
        | some (_, opkPk) => primChalQ (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
       primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKeyReal =>
       finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal (maskPqspkSk S bStar st)) =
    (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
      finishInitiateProb S P sid uEntry bundle ekASk kemCt
        (P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
          (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
          (bundle.opkB?.map fun (_, opkPk) => P.x25519 ekASk opkPk) ss)) st := by
  rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind, simulateQ_bind,
    show simulateQ (primBaseImpl P + decImpl) (match bundle.opkB? with
      | none => pure (none : Option Bytes)
      | some (_, opkPk) => primChalQ (C := kemCcaSpec) (.x25519 ekASk opkPk) >>= fun dh4 => pure (some dh4)) =
      pure (bundle.opkB?.map fun (_, opkPk) => P.x25519 ekASk opkPk) by
      cases bundle.opkB? <;> [simp; (rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind, simulateQ_pure]; rfl)],
    pure_bind, simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
    (finishInitiatePrim_simProb P sid uEntry bundle ekASk ekAPk kemCt hEk _ (maskPqspkSk S bStar st) hLenM).1 decImpl]
  exact finishInitiateProb_maskPqspkSk P bStar sid uEntry bundle ekASk kemCt _ st

/-- Step simulation of `kemCcaInitStepPrim` against `hndlKemHybridInitiate`. -/
private theorem kemCcaInitStepPrim_sim_mask {S : Setup} (c : CcaCtx S)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (used : ℕ) (hUsed : used ≤ c.b.q_total) (st : KeyIndState S) (hInv : KemHybInv S c.tbl used st) :
    simulateQ (primBaseImpl c.P + c.decImpl)
      (kemCcaInitStepPrim S c.b c.tbl.ekSks c.ekPks c.kemEncs c.tbl.randSs c.k.val sid u sSlot bundle
        (maskPqspkSk S c.bStar st)) =
      (fun p => (p.1, maskPqspkSk S c.bStar p.2)) <$>
        (hndlKemHybridInitiate S c.P c.kTarget c.tbl sid u sSlot bundle).run st := by
  have hLenM : StateLenInv S used (maskPqspkSk S c.bStar st) := maskPqspkSk_stateLenInv c.bStar hInv.1
  unfold kemCcaInitStepPrim hndlKemHybridInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only [maskPqspkSk]
  by_cases hAny : st.sessions.any (fun e => e.sid == sid) = true
  · simp only [hAny, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
  · simp only [Bool.eq_false_iff.mpr hAny, Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some uP =>
      simp only [simulateQ_bind]
      have hSpkTake : (st.spkBundles.map (maskSpkEntry S c.bStar)).length ≤ S.N_spk_tot := by
        simpa [maskPqspkSk] using hLenM.spks_len
      rw [List.take_of_length_le hInv.1.prins_len, List.take_of_length_le hSpkTake,
        List.take_of_length_le hInv.1.opks_len, List.take_of_length_le (hInv.1.adv_len.trans hUsed),
        (koskBundleOkPrim_simPure c.P _ _ _ _ bundle).1 c.decImpl, pure_bind]
      have hPred := maskPqspkSk_pred_eq c.P c.bStar st bundle bundle.pqspkB (0, 0)
      rw [show koskBundleOk c.P st.principals (st.spkBundles.map (maskSpkEntry S c.bStar))
            st.opkEntries st.advKeys bundle = _ from hPred.1]
      cases koskBundleOk c.P st.principals st.spkBundles st.opkEntries st.advKeys bundle; · simp
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
      rw [(resolveSigPkPrim_simPure c.P _ bundle.ikB).1 c.decImpl, pure_bind,
        (SimPure.primQ c.P _).1 c.decImpl, pure_bind, (SimPure.primQ c.P _).1 c.decImpl, pure_bind]
      dsimp only [evalPrim]
      by_cases hSig : (c.P.sigVerify (resolveSigPk c.P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
          c.P.sigVerify (resolveSigPk c.P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig) = true
      swap
      · simp only [Bool.eq_false_iff.mpr hSig, Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
      · simp only [hSig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]; rw [hPred.2.2.1]
        have hDone : ∀ ss kemCt, _ := fun ss kemCt =>
          (kemCcaInit_dhTail_sim_mask c.P c.bStar c.decImpl sid uP.2 bundle (c.tbl.ekSks sSlot) (c.ekPks sSlot)
            (c.hEk sSlot) ss kemCt st hLenM).trans
            (congrArg _ (finishInitiateProb_eq_stateT_match c.P sid uP.2 bundle (c.tbl.ekSks sSlot) kemCt _ st))
        cases hHon : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
        | none =>
          dsimp only; simp only [simulateQ_bind, simulateQ_embedUnifTo, StateT.run_bind,
            StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
          refine bind_congr fun coins => ?_
          rw [(SimPure.primQ (C := kemCcaSpec) c.P (.kemEncaps bundle.pqspkB coins)).1 c.decImpl, pure_bind]
          dsimp only [evalPrim]
          cases c.P.kemEncaps bundle.pqspkB coins with | none => simp | some res => exact hDone res.1 res.2
        | some bIdx =>
          dsimp only; let idx := pairFlatIdx S bIdx sSlot
          rw [show c.P.kemEncaps bundle.pqspkB (c.tbl.kemCoins idx) = kemEncAt c.P c.tbl bIdx sSlot by
            unfold kemEncAt; rw [pqspkB_eq_tbl_of_findHonestBundleIdx hInv.2 hHon]]
          by_cases hIdx : idx = c.k
          · have hPair : bIdx = c.bStar ∧ sSlot = (pairUnflat S c.k).2 := by
              have h1 := congrArg (pairUnflat S) hIdx; rw [pairUnflat_pairFlatIdx] at h1; exact Prod.ext_iff.mp h1
            have hAt : kemEncAt c.P c.tbl bIdx sSlot = some (c.ss0, c.ctStar) := by
              rw [hPair.1, hPair.2]; exact c.hEncStar
            rw [show c.kemEncs idx = some (c.ssStar, c.ctStar) from hIdx ▸ c.hEncEq, hAt]
            have hNotLt : ¬ (pairFlatIdx S bIdx sSlot).val < c.k.val := by rw [← hIdx]; omega
            cases hcB : c.bChal
            · have hLt1 : (pairFlatIdx S bIdx sSlot).val < c.k.val + 1 := by rw [← hIdx]; omega
              simp only [CcaCtx.ssStar, CcaCtx.kTarget, hcB, Bool.false_eq_true, ↓reduceIte, simulateQ_pure,
                pure_bind, hNotLt, hLt1, show c.tbl.randSs (pairFlatIdx S bIdx sSlot) = c.tbl.randSs c.k from congrArg c.tbl.randSs hIdx]
              exact hDone (c.tbl.randSs c.k) c.ctStar
            · simp only [CcaCtx.ssStar, CcaCtx.kTarget, hcB, ↓reduceIte, simulateQ_pure, pure_bind, hNotLt]
              exact hDone c.ss0 c.ctStar
          · have hRedEnc : c.kemEncs idx = kemEncAt c.P c.tbl bIdx sSlot := by
              have h1 := c.hEncNe idx hIdx; dsimp only [idx] at h1 ⊢; rwa [pairUnflat_pairFlatIdx] at h1
            rw [hRedEnc]
            cases kemEncAt c.P c.tbl bIdx sSlot with
            | none => simp
            | some res =>
              simp only [simulateQ_pure, pure_bind]
              have hNeVal : idx.val ≠ c.k.val := fun hv => hIdx (Fin.ext hv)
              rw [show (if idx.val < c.k.val then c.tbl.randSs idx else res.1) =
                  (if idx.val < c.kTarget then c.tbl.randSs idx else res.1) by
                cases hcB : c.bChal
                · simp only [CcaCtx.kTarget, hcB, Bool.false_eq_true, ↓reduceIte,
                    show (idx.val < c.k.val + 1) ↔ idx.val < c.k.val by omega]
                · simp only [CcaCtx.kTarget, hcB, ↓reduceIte]]
              exact hDone _ res.2

/-- Shared decapsulation-branch match for `acceptOPK` / `acceptNoOPK` in `hndlKemCcaRed`. -/
private theorem kemCcaAccept_ss_match {S : Setup} (c : CcaCtx S)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (bEntry : SpkBundleEntry)
    (hBEntrySk : bEntry.pqspkSk = (c.tbl.kemKeys (spkFlatIdx S kB j)).2)
    (hdr : HandshakeHdr) (hCtLen : hdr.kemCt.length = kyberCtLen) :
    simulateQ (primBaseImpl c.P + c.decImpl)
      (match findHonestCtSlotBelowPrecomp S c.kemEncs c.k.val (spkFlatIdx S kB j) hdr.kemCt with
       | some s => pure (some (c.tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s)))
       | none =>
         if spkFlatIdx S kB j == c.bStar && hdr.kemCt == c.ctStar then pure (some c.ssStar)
         else if spkFlatIdx S kB j == c.bStar then chalQ (C := kemCcaSpec) (.decaps hdr.kemCt)
         else primChalQ (.kemDecaps (maskSpkEntry S c.bStar ((kB.val, j.val), bEntry)).2.pqspkSk hdr.kemCt)) =
    pure (match findHonestCtSlotBelow S c.P c.tbl c.kTarget (spkFlatIdx S kB j) hdr.kemCt with
          | some s => some (c.tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))
          | none   => c.P.kemDecaps bEntry.pqspkSk hdr.kemCt) := by
  rw [findHonestCtSlotBelowPrecomp_eq c.P c.tbl c.kemEncs c.hCt]
  have hCtStarAt : kemCtAt c.P c.tbl c.bStar (pairUnflat S c.k).2 = some c.ctStar := by
    unfold kemCtAt; rw [c.hEncStar]; rfl
  have hkVal : (pairFlatIdx S c.bStar (pairUnflat S c.k).2).val = c.k.val :=
    congrArg Fin.val (pairFlatIdx_pairUnflat S c.k)
  by_cases hb : spkFlatIdx S kB j = c.bStar
  · by_cases hct : hdr.kemCt = c.ctStar
    · have hLtNone : findHonestCtSlotBelow S c.P c.tbl c.k.val (spkFlatIdx S kB j) hdr.kemCt = none := by
        rw [hb, hct, ← hkVal]; exact findHonestCtSlotBelow_lt_of_kemCtAt c.hNoCt hCtStarAt
      rw [hLtNone]; simp only [hb, hct, beq_self_eq_true, Bool.and_self, ↓reduceIte, simulateQ_pure]
      cases hcB : c.bChal
      · have hSuccSome : findHonestCtSlotBelow S c.P c.tbl (c.k.val + 1) c.bStar c.ctStar = some (pairUnflat S c.k).2 := by
          rw [← hkVal]; exact findHonestCtSlotBelow_succ_of_kemCtAt c.hNoCt hCtStarAt
        simp only [CcaCtx.kTarget, CcaCtx.ssStar, hcB, Bool.false_eq_true, ↓reduceIte]
        rw [hSuccSome]; dsimp only; rw [pairFlatIdx_pairUnflat]
      · rw [hb, hct] at hLtNone
        simp only [CcaCtx.kTarget, CcaCtx.ssStar, hcB, ↓reduceIte]
        rw [hLtNone, hBEntrySk, hb, c.hDecStar hcB]
    · have hSlotEq : findHonestCtSlotBelow S c.P c.tbl c.kTarget (spkFlatIdx S kB j) hdr.kemCt =
          findHonestCtSlotBelow S c.P c.tbl c.k.val (spkFlatIdx S kB j) hdr.kemCt := by
        dsimp only [CcaCtx.kTarget]; cases c.bChal
        · simp only [Bool.false_eq_true, ↓reduceIte, hb, ← hkVal]; exact findHonestCtSlotBelow_succ_of_ne_ct hCtStarAt hct
        · rfl
      rw [hSlotEq]
      cases findHonestCtSlotBelow S c.P c.tbl c.k.val (spkFlatIdx S kB j) hdr.kemCt with
      | some _ => simp
      | none =>
        simp only [hb, beq_self_eq_true, beq_false_of_ne hct, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_chalQ c.P c.decImpl (.decaps hdr.kemCt)]
        simp [CcaCtx.decImpl, beq_false_of_ne hct, hCtLen, hBEntrySk, hb]
  · have hSlotEq : findHonestCtSlotBelow S c.P c.tbl c.kTarget (spkFlatIdx S kB j) hdr.kemCt =
        findHonestCtSlotBelow S c.P c.tbl c.k.val (spkFlatIdx S kB j) hdr.kemCt := by
      dsimp only [CcaCtx.kTarget]; cases c.bChal
      · simp only [Bool.false_eq_true, ↓reduceIte, ← hkVal]; exact findHonestCtSlotBelow_succ_of_ne_bundle hb
      · rfl
    rw [hSlotEq]
    cases findHonestCtSlotBelow S c.P c.tbl c.k.val (spkFlatIdx S kB j) hdr.kemCt with
    | some _ => simp
    | none =>
      simp only [beq_false_of_ne hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [(SimPure.primQ c.P _).1 c.decImpl, maskSpkEntry_pqspkSk_of_ne S c.bStar kB j bEntry hb]; rfl

private theorem kemCcaAcceptTail_sim_mask {S : Setup} (P : Primitives)
    (bStar : Fin S.N_spk_tot) (decImpl : QueryImpl kemCcaSpec ProbComp)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (spkSkM : Bytes) (hSpkSk : spkSkM = bEntry.spkSk)
    (opkPair? : Option (Bytes × Bytes)) (hdr : HandshakeHdr)
    (st st1 : KeyIndState S) (hPrin : st.principals.length ≤ S.N_id)
    (hSess1 : st1.sessions.length ≤ S.N_send_tot) (ss : Bytes) :
    simulateQ (primBaseImpl P + decImpl)
      (primChalQ (C := kemCcaSpec) (.x25519 spkSkM hdr.ikAPk) >>= fun dh1 =>
       primChalQ (.x25519 kEntry.secIKA0 hdr.ekAPk) >>= fun dh2 =>
       primChalQ (.x25519 spkSkM hdr.ekAPk) >>= fun dh3 =>
       (match opkPair? with
        | none => pure none
        | some (opkSk, _) => primChalQ (.x25519 opkSk hdr.ekAPk) >>= fun dh4 => pure (some dh4)) >>= fun dh4? =>
       primChalQ (.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)) >>= fun drKey =>
       findHonestPrincipalPrim (st.principals.take S.N_id) hdr.ikAPk >>= fun hp =>
       recordKeyIndRespPrim {
         sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
         opkPk? := opkPair?.map Prod.snd, pqspkPk := bEntry.pqspkPk, hdr := hdr,
         senderHonest := hp.isSome, drKeyReal := drKey, drKeyRand := drKey }
         (maskPqspkSk S bStar st1) >>= fun st2 =>
       match hp with
       | some _ => pure (KeyIndResponse.acceptFreshResp, st2)
       | none => pure (KeyIndResponse.drKeyResp drKey, st2)) =
    (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
      (let drKey := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk)
         (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk)
         (opkPair?.map fun (opkSk, _) => P.x25519 opkSk hdr.ekAPk) ss)
       (recordKeyIndResp S P {
         sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
         opkPk? := opkPair?.map Prod.snd, pqspkPk := bEntry.pqspkPk, hdr := hdr,
         senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
         drKeyReal := drKey, drKeyRand := drKey }).run st1 >>= fun (_, st2) =>
       match findHonestPrincipal P st.principals hdr.ikAPk with
       | some _ => pure (KeyIndResponse.acceptFreshResp, st2)
       | none => pure (KeyIndResponse.drKeyResp drKey, st2)) := by
  subst hSpkSk
  rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind,
    simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind, simulateQ_bind,
    show simulateQ (primBaseImpl P + decImpl) (match opkPair? with
      | none => pure (none : Option Bytes)
      | some (opkSk, _) => primChalQ (C := kemCcaSpec) (.x25519 opkSk hdr.ekAPk) >>= fun dh4 => pure (some dh4)) =
      pure (opkPair?.map fun (opkSk, _) => P.x25519 opkSk hdr.ekAPk) by
      cases opkPair? <;> [simp; (rw [simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind, simulateQ_pure]; rfl)],
    pure_bind, simulateQ_bind, (SimPure.primQ P _).1 decImpl, pure_bind, List.take_of_length_le hPrin,
    simulateQ_bind, (findHonestPrincipalPrim_simPure P _ hdr.ikAPk).1 decImpl, pure_bind, simulateQ_bind,
    (recordKeyIndRespPrim_simProb P _ (maskPqspkSk S bStar st1) (by simpa [maskPqspkSk] using hSess1)).1 decImpl,
    recordKeyIndResp_maskPqspkSk P bStar]
  dsimp only [evalPrim]; simp only [map_bind, bind_map_left]
  cases findHonestPrincipal P st.principals hdr.ikAPk <;>
    simp only [simulateQ_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_def]

private theorem kemCcaAcceptCorePrim_sim_mask {S : Setup} (c : CcaCtx S)
    (sid : SessionId S) (kB : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bP : (Nat × Nat) × SpkBundleEntry)
    (opkPair? : Option (Bytes × Bytes)) (hdr : HandshakeHdr)
    (used : ℕ) (st : KeyIndState S) (hInv : KemHybInv S c.tbl used st)
    (hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) = some bP)
    (mkSt1 : List (Nat × UInt32 × UInt32 × Bytes) → KeyIndState S)
    (hSess1 : ∀ ut, (mkSt1 ut).sessions.length ≤ S.N_send_tot) :
    simulateQ (primBaseImpl c.P + c.decImpl)
      (kemCcaAcceptCorePrim S c.kemEncs c.tbl.randSs c.k.val c.bStar c.ctStar c.ssStar sid kB j
        kEntry (maskSpkEntry S c.bStar bP).2 opkPair? hdr
        (maskPqspkSk S c.bStar st) (fun ut => maskPqspkSk S c.bStar (mkSt1 ut))) =
    (fun p => (p.1, maskPqspkSk S c.bStar p.2)) <$>
      ((do
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
        let accInp : AcceptKeysInput := {
          ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
          opkBSk? := opkPair?.map Prod.fst, pqspkBSk := bP.2.pqspkSk, pqspkBPk := bP.2.pqspkPk,
          trustedPeer := true, replayOk := replayOk, hdr := hdr }
        if !acceptKeysPreChecks c.P accInp then return KeyIndResponse.noneResp
        let ss ← match findHonestCtSlotBelow S c.P c.tbl c.kTarget (spkFlatIdx S kB j) hdr.kemCt with
          | some s => pure (c.tbl.randSs (pairFlatIdx S (spkFlatIdx S kB j) s))
          | none => match c.P.kemDecaps bP.2.pqspkSk hdr.kemCt with
            | some ss => pure ss | none => return KeyIndResponse.noneResp
        let drKey := c.P.hkdfDerive96 (buildSecrets (c.P.x25519 bP.2.spkSk hdr.ikAPk)
          (c.P.x25519 kEntry.secIKA0 hdr.ekAPk) (c.P.x25519 bP.2.spkSk hdr.ekAPk)
          (opkPair?.map fun (opkSk, _) => c.P.x25519 opkSk hdr.ekAPk) ss)
        set (mkSt1 usedTriples')
        recordKeyIndResp S c.P {
          sid := sid, respIkPk := kEntry.ikAPk, spkPk := bP.2.spkPk, opkPk? := opkPair?.map Prod.snd,
          pqspkPk := bP.2.pqspkPk, hdr := hdr,
          senderHonest := (findHonestPrincipal c.P st.principals hdr.ikAPk).isSome,
          drKeyReal := drKey, drKeyRand := drKey }
        match findHonestPrincipal c.P st.principals hdr.ikAPk with
        | some _ => return KeyIndResponse.acceptFreshResp | none => return KeyIndResponse.drKeyResp drKey :
        StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  have hKeyEq : bP.1 = (kB.val, j.val) := by simpa using List.find?_some hB
  obtain ⟨hu, hj, _, hsk⟩ := hInv.2 bP (List.mem_of_find?_eq_some hB)
  have hBEntrySk : bP.2.pqspkSk = (c.tbl.kemKeys (spkFlatIdx S kB j)).2 := by
    rw [hsk, show (⟨bP.1.1, hu⟩ : Fin S.N_id) = kB from Fin.ext (congrArg Prod.fst hKeyEq),
      show (⟨bP.1.2, hj⟩ : Fin S.N_recv) = j from Fin.ext (congrArg Prod.snd hKeyEq)]
  have hMaskEq : (maskSpkEntry S c.bStar bP).2.pqspkSk =
      (maskSpkEntry S c.bStar ((kB.val, j.val), bP.2)).2.pqspkSk := by
    cases bP; dsimp only at hKeyEq; rw [hKeyEq]
  have hProj := maskSpkEntry_proj S c.bStar bP
  unfold kemCcaAcceptCorePrim
  rw [show (maskPqspkSk S c.bStar st).seenKyberBaseKeys = st.seenKyberBaseKeys from rfl,
      show (maskPqspkSk S c.bStar st).principals = st.principals from rfl]
  cases hChk : checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
  | mk replayOk usedTriples' =>
  simp only [simulateQ_bind, hProj.2.1, hProj.2.2.1, hProj.2.2.2]
  rw [(acceptKeysPreChecksPrim_simPure c.P _).1 c.decImpl, pure_bind]
  rw [show acceptKeysPreChecks c.P
      { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
        opkBSk? := opkPair?.map Prod.fst, pqspkBSk := (maskSpkEntry S c.bStar bP).2.pqspkSk,
        pqspkBPk := bP.2.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr } =
      acceptKeysPreChecks c.P
      { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
        opkBSk? := opkPair?.map Prod.fst, pqspkBSk := bP.2.pqspkSk,
        pqspkBPk := bP.2.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr } from rfl]
  cases hPre : acceptKeysPreChecks c.P _; · simp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
  have hCtLen : hdr.kemCt.length = kyberCtLen := by
    unfold acceptKeysPreChecks at hPre; simp only [Bool.and_eq_true, beq_iff_eq] at hPre; exact hPre.2
  rw [hMaskEq, kemCcaAccept_ss_match c kB j bP.2 hBEntrySk hdr hCtLen, pure_bind]
  cases findHonestCtSlotBelow S c.P c.tbl c.kTarget (spkFlatIdx S kB j) hdr.kemCt with
  | some s =>
    refine (kemCcaAcceptTail_sim_mask c.P c.bStar c.decImpl sid kEntry bP.2 _ hProj.2.1 opkPair? hdr st
      (mkSt1 usedTriples') hInv.1.prins_len (hSess1 usedTriples') _).trans (congrArg _ ?_)
    simp only [StateT.run_bind, StateT.run_set, pure_bind]
    refine bind_congr fun _ => ?_; cases findHonestPrincipal c.P st.principals hdr.ikAPk <;> simp only [StateT.run_pure]
  | none =>
    cases c.P.kemDecaps bP.2.pqspkSk hdr.kemCt with
    | none => simp
    | some ss =>
      refine (kemCcaAcceptTail_sim_mask c.P c.bStar c.decImpl sid kEntry bP.2 _ hProj.2.1 opkPair? hdr st
        (mkSt1 usedTriples') hInv.1.prins_len (hSess1 usedTriples') ss).trans (congrArg _ ?_)
      simp only [StateT.run_bind, StateT.run_set, pure_bind]
      refine bind_congr fun _ => ?_; cases findHonestPrincipal c.P st.principals hdr.ikAPk <;> simp only [StateT.run_pure]

/-- Full per-query step simulation for `kemCcaStepPrim` against `hndlKemHybridImpl`. -/
private theorem kemCcaStepPrim_sim_mask {S : Setup} (c : CcaCtx S)
    (used : ℕ) (hUsed : used ≤ c.b.q_total) (q : KeyIndQuery S) (st : KeyIndState S)
    (hInv : KemHybInv S c.tbl used st) :
    simulateQ (primBaseImpl c.P + c.decImpl)
      (kemCcaStepPrim S c.b c.kemKeys c.tbl.ekSks c.ekPks c.kemEncs c.tbl.randSs c.k.val c.bStar
        c.ctStar c.ssStar q (maskPqspkSk S c.bStar st)) =
      (fun p => (p.1, maskPqspkSk S c.bStar p.2)) <$>
        (hndlKemHybridImpl S c.P c.kTarget c.tbl q).run st := by
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [kemCcaStepPrim, hndlKemHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact kemCcaInitStepPrim_sim_mask c _ u _ bundle used hUsed st hInv
    · simp
  | initiateNoOPK u i bundle =>
    dsimp only [kemCcaStepPrim, hndlKemHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact kemCcaInitStepPrim_sim_mask c _ u _ bundle used hUsed st hInv
    · simp
  | acceptOPK kB j o hdr =>
    dsimp only [kemCcaStepPrim, hndlKemHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hHdr : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)) = true
    · simp only [hHdr, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
    simp only [hHdr, Bool.false_eq_true, ↓reduceIte]
    by_cases hUsedO : st.usedRecvOPK.contains (kB.val, j.val, o.val) = true
    · simp only [maskPqspkSk, hUsedO, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
    simp only [maskPqspkSk, hUsedO, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
    rw [List.take_of_length_le hInv.1.prins_len, List.take_of_length_le (hInv.1.adv_len.trans hUsed),
      (koskSenderOkPrim_simPure c.P _ _ hdr.ikAPk).1 c.decImpl, pure_bind]
    cases koskSenderOk c.P st.principals st.advKeys hdr.ikAPk; · simp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [(maskPqspkSk_pred_eq c.P c.bStar st default [] (kB.val, j.val)).2.2.2.1]
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => simp | some kP =>
    cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => simp | some bP =>
    cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => simp | some oP =>
    simp only [Option.map_some]
    cases oP.2.consumed; swap; · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact kemCcaAcceptCorePrim_sim_mask c (.recvOPK kB j o) kB j kP.2 bP (some (oP.2.opkSk, oP.2.opkPk)) hdr
      used st hInv hB (fun ut => { st with
        opkEntries := st.opkEntries.map (fun (idx, e) =>
          if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
        usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK, seenKyberBaseKeys := ut }) (fun _ => hInv.1.sess_len)
  | acceptNoOPK kB j l hdr =>
    dsimp only [kemCcaStepPrim, hndlKemHybridImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hHdr : (!(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)) = true
    · simp only [hHdr, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
    simp only [hHdr, Bool.false_eq_true, ↓reduceIte]
    by_cases hUsedL : st.usedRecvNoOPK.contains (kB.val, j.val, l.val) = true
    · simp only [maskPqspkSk, hUsedL, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]
    simp only [maskPqspkSk, hUsedL, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
    rw [List.take_of_length_le hInv.1.prins_len, List.take_of_length_le (hInv.1.adv_len.trans hUsed),
      (koskSenderOkPrim_simPure c.P _ _ hdr.ikAPk).1 c.decImpl, pure_bind]
    cases koskSenderOk c.P st.principals st.advKeys hdr.ikAPk; · simp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [(maskPqspkSk_pred_eq c.P c.bStar st default [] (kB.val, j.val)).2.2.2.1]
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => simp | some kP =>
    cases hB : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => simp | some bP =>
    simp only [Option.map_some]
    exact kemCcaAcceptCorePrim_sim_mask c (.recvNoOPK kB j l) kB j kP.2 bP none hdr used st hInv hB
      (fun ut => { st with usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK, seenKyberBaseKeys := ut })
      (fun _ => hInv.1.sess_len)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
    dsimp only [kemCcaStepPrim]
    exact (commonStepPrim_sim_hndlKemHybrid_mask (C := kemCcaSpec) c.P c.kTarget c.tbl (some c.bStar) c.kemKeys c.hPk
      (fun bIdx => by
        by_cases h : bIdx = c.bStar
        · simp [h, c.hSkStar]
        · simp [c.hSkNe _ h, Ne.symm h])
      _ st trivial).1 c.decImpl

/-! ## 5. Full Hop 2 theorem (`hop2_kemCca_bound`) -/

private theorem kemCcaStepPrim_congr_randSs {S : Setup} (b : QueryBudget) (P : Primitives)
    (tbl : HndlTables S) (kemKeys : KemKeysFn S) (ekSks ekPks : EkVecFn S)
    (kemEncs : PairVecFn S (Option (Bytes × Bytes)))
    (hCt : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd = kemCtAt P tbl bIdx sSlot)
    (randSs₁ randSs₂ : PairVecFn S Bytes) (k : Fin (S.N_spk_tot * S.N_send_tot))
    (hSub : ∀ idx, idx.val < k.val → randSs₁ idx = randSs₂ idx)
    (bStar : Fin S.N_spk_tot) (ctStar ssStar : Bytes) (q : KeyIndQuery S) (st : KeyIndState S) :
    kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs₁ k.val bStar ctStar ssStar q st =
    kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs₂ k.val bStar ctStar ssStar q st := by
  have hCore : ∀ sid kB j kE bE opkPair? hdr mkSt1,
      kemCcaAcceptCorePrim S kemEncs randSs₁ k.val bStar ctStar ssStar sid kB j kE bE opkPair? hdr st mkSt1 =
      kemCcaAcceptCorePrim S kemEncs randSs₂ k.val bStar ctStar ssStar sid kB j kE bE opkPair? hdr st mkSt1 := by
    intro sid kB j kE bE opkPair? hdr mkSt1; unfold kemCcaAcceptCorePrim
    refine bind_congr fun okPre => ?_; cases okPre; · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hf : findHonestCtSlotBelowPrecomp S kemEncs k.val (spkFlatIdx S kB j) hdr.kemCt with
    | none => rfl
    | some s => dsimp only; rw [findHonestCtSlotBelowPrecomp_eq P tbl kemEncs hCt] at hf
                rw [hSub _ (findHonestCtSlotBelow_eq_some_imp hf).1]
  cases q with
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    dsimp only [kemCcaStepPrim]; split_ifs; · rfl
    unfold kemCcaInitStepPrim; split_ifs; · rfl
    cases st.principals.find? (fun (idx, _) => idx == u.val) with | none => rfl | some _ =>
    refine bind_congr fun _ => ?_; split_ifs; · rfl
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_; split_ifs; · rfl
    refine congrArg (fun x => x >>= _) ?_
    cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with | none => rfl | some bIdx =>
    dsimp only; cases kemEncs (pairFlatIdx S bIdx _) with | none => rfl | some _ =>
    split_ifs with hlt <;> [rw [hSub _ hlt]; rfl]
  | acceptOPK kB j o hdr =>
    dsimp only [kemCcaStepPrim]; split_ifs <;> try rfl
    refine bind_congr fun _ => ?_; split_ifs; · rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => rfl | some _ =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => rfl | some _ =>
    cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => rfl | some oP =>
    dsimp only; cases oP.2.consumed; swap; · rfl
    simp only [Bool.false_eq_true, ↓reduceIte]; exact hCore _ kB j _ _ _ hdr _
  | acceptNoOPK kB j l hdr =>
    dsimp only [kemCcaStepPrim]; split_ifs <;> try rfl
    refine bind_congr fun _ => ?_; split_ifs; · rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => rfl | some _ =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => rfl | some _ =>
    exact hCore _ kB j _ _ _ hdr _
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | roQuery _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ => rfl

/-- Fixed-table simulation of `hndlKemCcaRedBody` against `hndlKemHybridExpAt`. -/
private theorem evalDistEq_hndlKemCcaRedBody_at_tbl {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (k : Fin (S.N_spk_tot * S.N_send_tot))
    (bChal : Bool) (ss0 ctStar : Bytes)
    (kemKeysBase : KemKeysFn S) (ekSks : EkVecFn S)
    (kemCoinsBase randSsBase : PairVecFn S Bytes)
    (pkStar skStar rStar ss1 : Bytes)
    (hEncStar0 : P.kemEncaps pkStar rStar = some (ss0, ctStar))
    (hDecStar : bChal = true → P.kemDecaps skStar ctStar = some ss0) :
    let bStar := (pairUnflat S k).1
    let tbl : HndlTables S := {
      kemKeys  := Function.update kemKeysBase bStar (pkStar, skStar), ekSks := ekSks,
      kemCoins := Function.update kemCoinsBase k rStar, randSs := Function.update randSsBase k ss1 }
    let kemKeys := Function.update kemKeysBase bStar (pkStar, ([] : Bytes))
    let ekPks := fun s => P.x25519Base (ekSks s)
    let ssStar := if bChal then ss0 else ss1
    let kemEncs : PairVecFn S (Option (Bytes × Bytes)) := fun idx =>
      if idx == k then some (ssStar, ctStar)
      else let p := pairUnflat S idx; P.kemEncaps (kemKeys p.1).1 (kemCoinsBase idx)
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
    simulateQ (primBaseImpl P + decImpl)
      (if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
       else
         embedUnifTo ($ᵗ Bool) >>= fun secb =>
         runWithFuel (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val bStar ctStar ssStar)
           A.1.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
         allTestedCleanHndlPrim finalSt >>= fun clean =>
         if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb)) =ᵈ
    hndlKemHybridExpAt S P (if bChal then k.val else k.val + 1) A.1 tbl := by
  intro bStar tbl kemKeys ekPks ssStar kemEncs decImpl
  have hPk : ∀ bIdx, (kemKeys bIdx).1 = (tbl.kemKeys bIdx).1 := fun bIdx => by
    by_cases h : bIdx = bStar <;> simp [kemKeys, tbl, Function.update, h]
  have hSkNe : ∀ bIdx, bIdx ≠ bStar → (kemKeys bIdx).2 = (tbl.kemKeys bIdx).2 := fun bIdx hne => by
    simp [kemKeys, tbl, Function.update, hne]
  have hSkStar : (kemKeys bStar).2 = [] := by simp [kemKeys]
  have hSkTblStar : (tbl.kemKeys bStar).2 = skStar := by simp [tbl]
  have hEncStar : kemEncAt P tbl bStar (pairUnflat S k).2 = some (ss0, ctStar) := by
    unfold kemEncAt; dsimp only [tbl]; rw [Function.update_self, pairFlatIdx_pairUnflat, Function.update_self]; exact hEncStar0
  have hEncNe : ∀ idx, idx ≠ k → kemEncs idx = kemEncAt P tbl (pairUnflat S idx).1 (pairUnflat S idx).2 := fun idx hne => by
    dsimp only [kemEncs, kemEncAt, tbl]
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, pairFlatIdx_pairUnflat]
    rw [hPk (pairUnflat S idx).1, Function.update_of_ne hne]
  have hEncEq : kemEncs k = some (if bChal then ss0 else tbl.randSs k, ctStar) := by simp [kemEncs, ssStar, tbl]
  have hCt : ∀ bIdx sSlot, (kemEncs (pairFlatIdx S bIdx sSlot)).map Prod.snd = kemCtAt P tbl bIdx sSlot := by
    intro bIdx sSlot; by_cases hIdx : pairFlatIdx S bIdx sSlot = k
    · rw [hIdx, hEncEq]
      have hPair : bIdx = bStar ∧ sSlot = (pairUnflat S k).2 := by
        have h1 := congrArg (pairUnflat S) hIdx; rw [pairUnflat_pairFlatIdx] at h1; exact Prod.ext_iff.mp h1
      unfold kemCtAt; rw [hPair.1, hPair.2, hEncStar]; rfl
    · have h1 := hEncNe (pairFlatIdx S bIdx sSlot) hIdx; rw [pairUnflat_pairFlatIdx] at h1; unfold kemCtAt; rw [h1]
  unfold hndlKemHybridExpAt hndlKemHybridExpCoreAt
  rw [hasBadPrecompTable_eq_of_pk_ct P tbl kemKeys ekPks kemEncs hPk (fun _ => rfl) hCt]
  cases hBad : badHndlTable P tbl
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnifTo]
    refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
    let ctx : CcaCtx S := ⟨P, b, tbl, k, bChal, ss0, ctStar, kemKeys, ekPks, kemEncs,
      hBad, hEncStar, hSkTblStar.symm ▸ hDecStar, hPk, hSkNe, hSkStar, fun _ => rfl, hEncNe, hEncEq, hCt⟩
    have hStepFun : kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSsBase k.val bStar ctStar ssStar =
        kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar :=
      funext fun q => funext fun st => kemCcaStepPrim_congr_randSs b P tbl kemKeys ekSks ekPks kemEncs hCt
        randSsBase tbl.randSs k (fun idx hlt => by dsimp only [tbl]; rw [Function.update_of_ne (fun h => by rw [h] at hlt; omega)])
        bStar ctStar ssStar q st
    rw [hStepFun]
    have hDecEq : ctx.decImpl = decImpl := by
      funext ⟨ct⟩
      simp only [ctx, CcaCtx.decImpl, CcaCtx.bStar, decImpl, show (tbl.kemKeys (pairUnflat S k).1).2 = skStar from hSkTblStar]
    have hFuel := evalDistEq_simulateQ_runWithFuel_rel P decImpl (maskPqspkSk S bStar)
      (kemCcaStepPrim S b kemKeys tbl.ekSks ekPks kemEncs tbl.randSs k.val bStar ctStar ssStar)
      (hndlKemHybridImpl S P (if bChal then k.val else k.val + 1) tbl) (KemHybInv S tbl) b.q_total
      (fun used q st hLt hI => by
        have hS := kemCcaStepPrim_sim_mask ctx used (Nat.le_of_lt hLt) q st hI
        rw [hDecEq] at hS
        exact evalDistEq_of_eq (by simpa only [ctx, CcaCtx.bStar, CcaCtx.ssStar, CcaCtx.kTarget, ssStar, tbl, bStar, Function.update_self] using hS))
      (fun used q st hI p hp => hndlKemHybridImpl_preserves_inv P _ tbl used q st hI p hp)
      A.1.run 0 b.q_total (by omega) A.2.2.2.2.1 (KeyIndState.empty S secb)
      ⟨stateLenInv_empty S secb 0, SpkTableInv.empty S tbl secb⟩
    refine (hFuel.bind_left _).trans ?_; rw [bind_map_left]
    refine evalDistEq_bind_right_of_mem_support _ fun res hRes => ?_
    have hFinalInv : KemHybInv S tbl b.q_total res.2 := by
      simpa only [Nat.zero_add] using support_simulateQ_of_inv_mono
        (hndlKemHybridImpl S P _ tbl) (KemHybInv S tbl) (fun hle ⟨hL, hS⟩ => ⟨hL.mono hle, hS⟩)
        (fun used q st hI p hp => hndlKemHybridImpl_preserves_inv P _ tbl used q st hI p hp)
        A.1.run 0 b.q_total A.2.2.2.2.1 (KeyIndState.empty S secb)
        ⟨stateLenInv_empty S secb 0, SpkTableInv.empty S tbl secb⟩ res hRes
    have hLenM := maskPqspkSk_stateLenInv bStar hFinalInv.1
    dsimp only
    rw [(allTestedCleanHndlPrim_simPure P (maskPqspkSk S bStar res.2) hLenM.sess_len hLenM.resp_len).1 decImpl, pure_bind]
    have hCleanEq : allTestedCleanHndl P (maskPqspkSk S bStar res.2) = allTestedCleanHndl P res.2 := rfl
    rw [hCleanEq]; cases allTestedCleanHndl P res.2 <;> simp [simulateQ_embedUnifTo]
  · simp [simulateQ_embedUnifTo]

private theorem evalDistEq_split_sampleHndlTables {S : Setup} (P : Primitives)
    (k : Fin (S.N_spk_tot * S.N_send_tot)) (f : HndlTables S → ProbComp Bool) :
    (sampleKemKeyGen P >>= fun (pkStar, skStar) =>
     sampleCoins32 >>= fun rStar => sampleBytes32 >>= fun ss1 =>
     sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
     sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
     f { kemKeys := Function.update kemKeysBase (pairUnflat S k).1 (pkStar, skStar), ekSks := ekSks,
         kemCoins := Function.update kemCoinsBase k rStar, randSs := Function.update randSsBase k ss1 }) =ᵈ
    (sampleHndlTables S P >>= f) := by
  have hS1 := (evalDist_sampleFinVec_split_at (n := S.N_spk_tot) (sampleKemKeyGen P) (pairUnflat S k).1).symm.bind_left
    (fun kemKeys => sampleCoins32 >>= fun rStar => sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys := kemKeys, ekSks := ekSks,
          kemCoins := Function.update kemCoinsBase k rStar, randSs := Function.update randSsBase k ss1 })
  simp only [bind_assoc, pure_bind] at hS1
  refine (evalDistEq_bind_right_of_mem_support _ fun _ _ =>
    (evalDistEq_bind_right_of_mem_support _ fun _ _ => evalDistEq_bind_bind_swap sampleBytes32 _ _).trans
      (evalDistEq_bind_bind_swap sampleCoins32 _ _)).trans <| hS1.trans ?_
  unfold sampleHndlTables; simp only [bind_assoc, pure_bind]
  refine evalDistEq_bind_right_of_mem_support _ fun kemKeys _ =>
    ((evalDistEq_bind_right_of_mem_support _ fun _ _ => evalDistEq_bind_bind_swap sampleBytes32 _ _).trans
      (evalDistEq_bind_bind_swap sampleCoins32 _ _)).trans
      (evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
        (evalDistEq_bind_right_of_mem_support _ fun _ _ => evalDistEq_bind_bind_swap sampleBytes32 _ _).trans ?_)
  have hS2 := (evalDist_sampleFinVec_split_at (n := S.N_spk_tot * S.N_send_tot) sampleCoins32 k).symm.bind_left
    (fun kemCoins => sampleBytes32 >>= fun ss1 =>
      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSsBase =>
      f { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins, randSs := Function.update randSsBase k ss1 })
  simp only [bind_assoc, pure_bind] at hS2
  refine hS2.trans (evalDistEq_bind_right_of_mem_support _ fun kemCoins _ => ?_)
  simpa only [bind_assoc, pure_bind] using
    (evalDist_sampleFinVec_split_at (n := S.N_spk_tot * S.N_send_tot) sampleBytes32 k).symm.bind_left
      (fun randSs => f { kemKeys := kemKeys, ekSks := ekSks, kemCoins := kemCoins, randSs := randSs })

/-- **Hop 2 (`KemIndCca` + `KemDeltaCorrect`):** Replaces every real KEM shared secret on honest
PQSPK bundles (`H_0`) with independent uniform 32-byte shared secrets (`H_M`,
`M = S.N_spk_tot * S.N_send_tot`) via the single straight-line non-rewinding reduction
`hndlKemCcaRed S b A`. -/
theorem hop2_kemCca_bound (S : Setup) (P : Primitives) (δ : ℝ≥0∞)
    (hWf : WellFormedKemδ P) (hCorr : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlKemHybridExp S P 0 A.1].boolDist
      𝒟[hndlKemHybridExp S P (S.N_spk_tot * S.N_send_tot) A.1] ≤
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) *
        (KemIndCca P (hndlKemCcaRed S b A) + δ) := by
  by_cases hM : S.N_spk_tot * S.N_send_tot = 0
  · rw [hM]; simp
  · have : NeZero (S.N_spk_tot * S.N_send_tot) := ⟨hM⟩
    let M := S.N_spk_tot * S.N_send_tot
    let decOf (skStar ctStar : Bytes) : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps skStar ct)
    let redAt (bChal : Bool) (k : Fin M) (seedStar rStar : Bytes) : ProbComp Bool :=
      let (pkStar, skStar) := P.kemKeyGen seedStar
      match P.kemEncaps pkStar rStar with
      | none => $ᵗ Bool
      | some (ss0, ctStar) =>
        sampleBytes32 >>= fun ss1 =>
        simulateQ (primBaseImpl P + decOf skStar ctStar)
          (hndlKemCcaRedBody S b A.1 k pkStar ctStar (if bChal then ss0 else ss1))
    let hybAt (j : ℕ) (k : Fin M) (seedStar rStar : Bytes) : ProbComp Bool :=
      sampleBytes32 >>= fun ss1 =>
      sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
      sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
      sampleFinVec M sampleCoins32 >>= fun kemCoinsBase =>
      sampleFinVec M sampleBytes32 >>= fun randSsBase =>
      hndlKemHybridExpAt S P j A.1
        { kemKeys := Function.update kemKeysBase (pairUnflat S k).1 (P.kemKeyGen seedStar),
          ekSks := ekSks, kemCoins := Function.update kemCoinsBase k rStar,
          randSs := Function.update randSsBase k ss1 }
    let R : Bool → Fin M → ProbComp Bool := fun bChal k =>
      sampleRandom64 >>= fun seedStar => sampleCoins32 >>= fun rStar => redAt bChal k seedStar rStar
    have hExpEq : kemIndCcaExp P (hndlKemCcaRed S b A) =ᵈ
        (do let bChal ← ($ᵗ Bool : ProbComp Bool)
            let z ← if bChal then (sampleFin M >>= R true) else (sampleFin M >>= R false)
            pure (z == bChal)) := by
      unfold kemIndCcaExp hndlKemCcaRed; simp only [hM, ↓reduceDIte]
      refine evalDistEq_bind_right_of_mem_support _ fun bChal _ => ?_
      have hBranch :
          (sampleKemKeyGen P >>= fun (pk, sk) => sampleCoins32 >>= fun r =>
           match P.kemEncaps pk r with
           | some (ss0, ctStar) =>
             sampleBytes32 >>= fun ss1 =>
             simulateQ (primBaseImpl P + decOf sk ctStar)
               (embedUnifTo (sampleFin M) >>= fun k =>
                hndlKemCcaRedBody S b A.1 k pk ctStar (if bChal then ss0 else ss1)) >>= fun b' =>
             pure (b' == bChal)
           | _ => ($ᵗ Bool : ProbComp Bool)) =ᵈ
          ((sampleFin M >>= R bChal) >>= fun z => pure (z == bChal)) := by
        unfold sampleKemKeyGen; simp only [bind_assoc, pure_bind]
        have hStep1 :
            (sampleRandom64 >>= fun seedStar => sampleCoins32 >>= fun r =>
             match P.kemEncaps (P.kemKeyGen seedStar).1 r with
             | some (ss0, ctStar) =>
               sampleBytes32 >>= fun ss1 =>
               simulateQ (primBaseImpl P + decOf (P.kemKeyGen seedStar).2 ctStar)
                 (embedUnifTo (sampleFin M) >>= fun k =>
                  hndlKemCcaRedBody S b A.1 k (P.kemKeyGen seedStar).1 ctStar (if bChal then ss0 else ss1)) >>= fun b' =>
               pure (b' == bChal)
             | _ => ($ᵗ Bool : ProbComp Bool)) =ᵈ
            (sampleRandom64 >>= fun seedStar => sampleCoins32 >>= fun r => sampleFin M >>= fun k =>
             redAt bChal k seedStar r >>= fun b' => pure (b' == bChal)) := by
          refine evalDistEq_bind_right_of_mem_support _ fun seedStar _ =>
            evalDistEq_bind_right_of_mem_support _ fun rStar hrStar => ?_
          have hSome := hWf.kemEncaps_isSome _ _ (hWf.kemKeyGen_valid seedStar).1 (length_of_mem_support_sampleCoins32 hrStar)
          cases hEnc : P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
          | none => simp [hEnc] at hSome
          | some _ =>
            simp only [simulateQ_bind, simulateQ_embedUnifTo, bind_assoc]
            exact (evalDistEq_bind_bind_swap sampleBytes32 (sampleFin M) _).trans
              (evalDistEq_bind_right_of_mem_support _ fun k _ => by simp only [redAt, hEnc, bind_assoc]; rfl)
        exact hStep1.trans <|
          (evalDistEq_bind_right_of_mem_support _ fun _ _ => evalDistEq_bind_bind_swap sampleCoins32 (sampleFin M) _).trans <|
          (evalDistEq_bind_bind_swap sampleRandom64 (sampleFin M) _).trans
            (by simp only [R, bind_assoc]; rfl)
      cases bChal <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢; exact hBranch)
    have hCcaEq : KemIndCca P (hndlKemCcaRed S b A) =
        𝒟[sampleFin M >>= R true].boolDist 𝒟[sampleFin M >>= R false] := by
      unfold KemIndCca; rw [hExpEq.evalDist_eq]
      exact boolBias_bind_uniformBool_beq_eq_boolDist (sampleFin M >>= R true) (sampleFin M >>= R false)
    have hAtSeed : ∀ (k : Fin M) (bChal : Bool) (seedStar rStar ss0 ctStar : Bytes),
        P.kemEncaps (P.kemKeyGen seedStar).1 rStar = some (ss0, ctStar) →
        (bChal = true → P.kemDecaps (P.kemKeyGen seedStar).2 ctStar = some ss0) →
        redAt bChal k seedStar rStar =ᵈ hybAt (if bChal then k.val else k.val + 1) k seedStar rStar := by
      intro k bChal seedStar rStar ss0 ctStar hEnc hDec
      dsimp only [redAt, hybAt]; rw [hEnc]
      refine evalDistEq_bind_right_of_mem_support _ fun ss1 _ => ?_
      have hPre := simulateQ_hndlPrecomp_bind (C := kemCcaSpec) S P (decOf (P.kemKeyGen seedStar).2 ctStar)
        (fun kk => Function.update kk (pairUnflat S k).1 ((P.kemKeyGen seedStar).1, ([] : Bytes)))
        (fun kk kc idx => if idx == k then pure (some (if bChal then ss0 else ss1, ctStar))
          else primChalQ (.kemEncaps (kk (pairUnflat S idx).1).1 (kc idx)))
        (fun kk kc idx => if idx == k then some (if bChal then ss0 else ss1, ctStar)
          else P.kemEncaps (kk (pairUnflat S idx).1).1 (kc idx))
        (fun _ _ idx => by by_cases h : idx == k <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;>
          [exact SimPure.pure P _; exact SimPure.primQ P _])
        (fun kemKeys ekSks ekPks kemEncs randSs =>
          if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
          else embedUnifTo ($ᵗ Bool) >>= fun secb =>
            runWithFuel (kemCcaStepPrim S b kemKeys ekSks ekPks kemEncs randSs k.val (pairUnflat S k).1 ctStar
              (if bChal then ss0 else ss1)) A.1.run (KeyIndState.empty S secb) b.q_total >>= fun (b', finalSt) =>
            allTestedCleanHndlPrim finalSt >>= fun clean => if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))
      rw [show simulateQ (primBaseImpl P + decOf (P.kemKeyGen seedStar).2 ctStar)
          (hndlKemCcaRedBody S b A.1 k (P.kemKeyGen seedStar).1 ctStar (if bChal then ss0 else ss1)) = _ from hPre]
      exact evalDistEq_bind_right_of_mem_support _ fun kemKeysBase _ =>
        evalDistEq_bind_right_of_mem_support _ fun ekSks _ =>
        evalDistEq_bind_right_of_mem_support _ fun kemCoinsBase _ =>
        evalDistEq_bind_right_of_mem_support _ fun randSsBase _ =>
        evalDistEq_hndlKemCcaRedBody_at_tbl P b A k bChal ss0 ctStar kemKeysBase ekSks kemCoinsBase randSsBase
          (P.kemKeyGen seedStar).1 (P.kemKeyGen seedStar).2 rStar ss1 hEnc hDec
    have hFalse : ∀ k : Fin M, 𝒟[R false k] = 𝒟[hndlKemHybridExp S P (k.val + 1) A.1] := fun k => by
      apply EvalDistEq.evalDist_eq; dsimp only [R]
      refine EvalDistEq.trans ?_ (evalDistEq_split_sampleHndlTables P k (hndlKemHybridExpAt S P (k.val + 1) A.1))
      unfold sampleKemKeyGen; simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun seedStar _ =>
        evalDistEq_bind_right_of_mem_support _ fun rStar hrStar => ?_
      have hSome := hWf.kemEncaps_isSome _ _ (hWf.kemKeyGen_valid seedStar).1 (length_of_mem_support_sampleCoins32 hrStar)
      cases hEnc : P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
      | none => simp [hEnc] at hSome
      | some res => exact hAtSeed k false seedStar rStar res.1 res.2 hEnc (fun h => by cases h)
    have hTrue : ∀ k : Fin M, 𝒟[hndlKemHybridExp S P k.val A.1].boolDist 𝒟[R true k] ≤ δ := fun k => by
      let sampPair : ProbComp (Bytes × Bytes) :=
        sampleRandom64 >>= fun seedStar => sampleCoins32 >>= fun rStar => pure (seedStar, rStar)
      have hEqHyb : hndlKemHybridExp S P k.val A.1 =ᵈ (sampPair >>= fun p => hybAt k.val k p.1 p.2) := by
        refine (evalDistEq_split_sampleHndlTables P k (hndlKemHybridExpAt S P k.val A.1)).symm.trans ?_
        unfold sampleKemKeyGen; simp only [sampPair, hybAt, bind_assoc, pure_bind]; rfl
      have hEqRed : R true k =ᵈ (sampPair >>= fun p => redAt true k p.1 p.2) := by
        simp only [R, sampPair, bind_assoc, pure_bind]; rfl
      rw [hEqHyb.evalDist_eq, hEqRed.evalDist_eq]
      refine (boolDist_bind_le_of_eq_outside_bad sampPair (fun p => hybAt k.val k p.1 p.2)
        (fun p => redAt true k p.1 p.2) (fun p => kemHonestExchangeFails P p.1 p.2) fun p hp hOk => by
        simp only [sampPair, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨seedStar, _, rStar, hrStar, rfl⟩
        have hSome := hWf.kemEncaps_isSome _ _ (hWf.kemKeyGen_valid seedStar).1 (length_of_mem_support_sampleCoins32 hrStar)
        cases hEnc : P.kemEncaps (P.kemKeyGen seedStar).1 rStar with
        | none => simp [hEnc] at hSome
        | some res =>
          have hDec : P.kemDecaps (P.kemKeyGen seedStar).2 res.2 = some res.1 := by
            unfold kemHonestExchangeFails at hOk; rw [hEnc] at hOk; simpa [decide_eq_false_iff_not] using hOk
          exact (hAtSeed k true seedStar rStar res.1 res.2 hEnc fun _ => hDec).symm).trans ?_
      unfold KemDeltaCorrect at hCorr; simpa only [sampPair, bind_assoc, pure_bind] using hCorr
    have hTele := boolDist_uniformAvg_telescope M (fun i => hndlKemHybridExp S P i A.1) (R true) (R false) δ hTrue hFalse
    rwa [← hCcaEq] at hTele

end Computational.Proofs.Hndl.Pqxdh.Hop2KemCca
