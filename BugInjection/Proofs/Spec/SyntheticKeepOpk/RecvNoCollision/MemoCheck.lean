/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Network
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanGhost
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDataReal
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDefsReal

/-!
# Real-Primitive Certified DAG Walk, Representation Membership, and Collision-Freedom

Proves for `m = 2` (`ev 2`) and `m = 5` (`ev 5`) under any `keepOpkCompFitsRealPinned iw r`
(`RealPrimsMatch iw.1`) and `RealSpqrMatch S`:
1. Certified DAG walk (`SetupDag`, `SessionDag`, `StB1Dag`, `safeMemoR_of_trialRowOk`) shared
   by both the Spec and Binary Keygen proofs.
2. `cleanPreKeyRep_2_mem` and `cleanPreKeyRep_5_mem`.
3. `not_bobStartCollides_2` / `not_bobStartCollidesC2_2` and
   `not_bobStartCollides_5` / `not_bobStartCollidesC2_5`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Trace ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH
  (PQXDHState serializedIk agree pqxdhIkm pqxdhKdf pqxdhLabel discontinuity)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain lit litByte createChain kdfRk kdfCk
   trMsgKeys computeMac trHonestWireMsg messageVersion spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   PreKeyFields PreKeyRep TrialCtx randTerm litOf gamma gamma'
   secretBytes runTrace stepView gRandom node concretizeRandom
   nextBundleIds RunRejected RunMatches MatchesEventsAt Explains
   preKeyRepresentationsOn honestSaltsOf storedStates storedSecrets
   principalTerms plaintextTerms prefixTerms bobTrials trialTerms
   MacTagForgeryOrCollision BobSessionStartCollidesOrImplicitRejectsOn)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_random)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encMsg encSig encSt parse_encMsg createChain_comm NetE)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB oOpk keysOpk dhsAOpk stA0Opk key0Opk
   dhsB1Opk cB'Opk t4Opk t5Opk t4Opk_length t5Opk_length t7Opk_length)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (serialize_local_pqxdh_eq_bridge slowString_serialize_eq slowNat_serialize_succ
   slowNat_serialize_zero concatPrefixes_cons concatPrefixes_nil
   alice_utf8_sizes bob_utf8_sizes spqrHeaded_computeMac_bridge)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup
  (keepOpkCompFitsRealPinned pubBytes_real_aliceId)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (RealSpqrMatch gamma_spqrChainKey_real_ko)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 trace_eq_evs ev ev_not_rejected ev1_to_ev2 ev4_to_ev5
   ev0Coins_eq ev1In_eq ev1Coins_eq ev2Coins_eq ev3Coins_eq ev4In_eq ev4Coins_eq
   ev0KyberEnt_eq ev3KyberEnt_eq p2 p5 parse_ev2 parse_ev5
   aliceBobAddrBytes serializeAddresses_alice_bob_eq)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens append_len le_append_of_le at?_mono at?_append_at
   setupTrace_eq_t4Opk setupPublic_eqs
   s0Clean s1Clean s2Clean s3Clean s4Clean ssClean
   pt0Clean coins0Clean key0Clean pqm0Clean stA1Clean m0Clean trClean2
   stB1Clean trClean3 o2Clean keys2Clean dhsA2Clean stA2_0Clean trClean4
   pt1Clean coins1Clean key1Opk key1Clean pqm1Clean stA2_1Clean m1Clean trClean5
   key0Clean_eq key1Clean_eq trClean3_length trClean4_length
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok
   runTrace_ssClean_eqs honestSaltsOf_2 honestSaltsOf_5
   storedStatesClean2 storedStatesClean5 storedStates_2 storedStates_5
   storedSecretsOpk storedSecrets_2 storedSecrets_5
   cleanPreKeyRep bobCtx2 bobCtx5 bobTrials_2 bobTrials_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean stepView_s1 stepView_s4 sendTerms_visClean_2 sendTerms_visClean_5
   plaintextTerms_visClean_2 plaintextTerms_visClean_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit setupRandomsAt_of_fit gClean
   gClean_sigma_lt26 gClean_sigma_26 gClean_sigma_27 gClean_sigma_28
   gClean_sigma_35 gClean_sigma_36 gClean_sigma_42
   gClean_sigma_52 gClean_sigma_53 gClean_sigma_54
   gClean_sigma_61 gClean_sigma_62 gClean_addr
   not_kyberMismatchOn_2 not_kyberMismatchOn_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
  (DagOp randTerm_eq_dagShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
  (SafeMemoR TermAtR SafeMemo2R spqrSend_shapesR encMsg_pins_pqMsg_of_ct
   safeMemoR_lit_short safeMemoR_plaintext safeMemoR_toSafeMemo2R
   termAtR_lit termAtR_rand termAtR_concat termAtR_dhPk termAtR_dh termAtR_kdf
   termAtR_symEncPt termAtR_trWire termAtR_kemEncap termAtR_of_opaque
   safeMemoR_kemPk safeMemoR_spqrInit safeMemoR_recvSt safeMemoR_spqrSend
   termAtR_computeMac termAtR_trMsgKeys safeMemoR_trialTerms
   safeMemo2R_trState_of_dr not_memoCollisionOn_of_safeMemo2R)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDataReal
  (dagBytesReal dag_real_nodes_ok dag_real_no_collision dag_real_no_ai_0100)

attribute [local irreducible] WitnessParse.ev

public abbrev BobSessionStartCollidesOrImplicitRejectsOnC2 :=
  BobSessionStartCollidesOrImplicitRejectsOn

public abbrev KoTermAtR (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) :=
  TermAtR interp dagSize dagOp dagBytesReal S g pts

public abbrev KoSafeMemoR (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) :=
  SafeMemoR interp dagSize dagOp dagBytesReal S g pts

public abbrev KoSafeMemo2R (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) :=
  SafeMemo2R interp dagSize dagOp dagBytesReal S g pts

/-! ## 1. Extracting `gamma` of `m0Clean` / `m1Clean` -/

private theorem matchesEventsAt_cons_party {interp : ExternInterpretation}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {u : Step} {us : List Step}
    {e : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hcls : u.cls = .party) (hnrej : ¬ RunRejected e)
    (hm : MatchesEventsAt interp r S g initIds tr (u :: us) (.run e :: evs) vis) :
    ∃ v vs, vis = v ++ vs ∧
      RunMatches interp r S g tr u e v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds e) (u.next tr) us evs vs := by
  generalize hss : (u :: us) = ss_all at hm
  generalize hevs : (CliEvent.run e :: evs) = evs_all at hm
  cases hm with
  | nil _ | env _ _ _ => cases hevs
  | run0 _ hrej _ =>
    injection hevs with he1 _; injection he1 with he_eq; subst he_eq; exact absurd hrej hnrej
  | @run1 _ _ pre s ss ev' evs' v vs hinv hrm hrest =>
    injection hevs with he1 he2; injection he1 with he_eq; subst he_eq he2
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hss
      obtain ⟨rfl, rfl⟩ := hss; exact ⟨v, vs, rfl, hrm, hrest⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hss
      obtain ⟨rfl, _⟩ := hss
      exact absurd (hcls.symm.trans (hinv u List.mem_cons_self)) (by decide)

private theorem getLast?_append_singleton {α : Type} :
    ∀ (l : List α) (x : α), (l ++ [x]).getLast? = some x
  | [], _ | [_], _ => rfl
  | _ :: b :: rest, x => getLast?_append_singleton (b :: rest) x

private theorem gamma_send_of_runMatches {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {evS evR : RunEvent} {v : List VisEntry}
    {initIds : Option BundlePreKeyIds} {ek ct msg : Bytes} {p : PreKeyFields}
    {pre : List VisEntry}
    (hrm : RunMatches interp r S g tr s evS v initIds)
    (hsv : stepView s tr true = pre ++ [⟨.send, [ek, ct, msg], .preKeySend, none⟩])
    (hwrap : DY.Libsignal.Composed.Refinement.runWrapped evS = true)
    (heq : evS.exit = some (0, evR.input)) (hcmd : ∃ peer, evS.cmd = .send peer)
    (hlen : evR.input.length < 2 ^ 63)
    (hp : DY.Libsignal.Composed.Refinement.parsePreKeyWire evR.input = some p) :
    gamma interp S g msg = p.message := by
  obtain ⟨_, _, _, _, _, _, hv_eq, _, _, _, hv_split, _, _, houts, _, _⟩ := hrm
  obtain ⟨peer, hcmd⟩ := hcmd; rw [hwrap, hsv] at hv_eq
  unfold DY.Libsignal.Composed.Refinement.OutputsMatch at houts; rw [heq, hcmd] at houts
  obtain ⟨w_out, hw_outs, hmatch⟩ := houts
  have hlast : v.getLast? = some w_out := by
    rw [hv_split, hw_outs, ← List.cons_append]; exact getLast?_append_singleton _ _
  rw [hv_eq, getLast?_append_singleton] at hlast
  rw [← Option.some.inj hlast] at hmatch
  obtain ⟨_, _, _, _, _, hm_eq⟩ := hmatch
  exact (parsePreKeyWire_preKeyWire_inv hm_eq hlen hp).2.2.2.symm

private theorem peel_m0_of_matches {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {us : List Step} {evs : List CliEvent}
    {vis : List VisEntry}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hm : MatchesEventsAt iw.1 r S (gClean r cls) none (DY.Libsignal.Composed.Refinement.setupTrace r)
      (s0Clean :: s1Clean cls :: us) (.run (ev 0) :: .run (ev 1) :: evs) vis) :
    gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message ∧
    ∃ initIds vs, MatchesEventsAt iw.1 r S (gClean r cls) initIds (trClean2 cls) us evs vs := by
  have hf := r_facts_of_fit hfit
  rw [setupTrace_eq_t4Opk hf.alice_eq hf.bob_eq hf.withOpk_eq] at hm
  obtain ⟨_, _, _, _, hm1⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 0 (by decide)) hm
  rw [s0_next_ok.1] at hm1
  obtain ⟨_, _, _, hrm1, hm2⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 1 (by decide)) hm1
  rw [(s1_next_ok cls).1] at hm2
  refine ⟨gamma_send_of_runMatches hrm1 (by rw [stepView_s1, ← List.cons_append])
      (by unfold DY.Libsignal.Composed.Refinement.runWrapped
          rw [WitnessParse.ev1_facts.2.1, ev1_to_ev2, WitnessParse.ev2In_eq]; decide +kernel)
      ev1_to_ev2 ⟨_, WitnessParse.ev1_facts.2.1⟩ (by rw [WitnessParse.ev2In_eq]; decide) parse_ev2,
    _, _, hm2⟩

private theorem m0Clean_eq_of_explains_2 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2)
      (visClean r cls 2) (trace0.take 2)) :
    gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message := by
  have hm := hex.2.2.2; rw [trace_eq_evs] at hm
  exact (peel_m0_of_matches hfit hm).1

private theorem m0_and_m1_eq_of_explains_5 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5)
      (visClean r cls 5) (trace0.take 5)) :
    gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message ∧
    gamma iw.1 S (gClean r cls) (m1Clean cls) = p5.message := by
  have hm := hex.2.2.2; rw [trace_eq_evs] at hm
  obtain ⟨hm0, _, _, hm2⟩ := peel_m0_of_matches hfit hm
  obtain ⟨_, _, _, _, hm3⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 2 (by decide)) hm2
  rw [(s2_next_ok cls).1] at hm3
  obtain ⟨_, _, _, _, hm4⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 3 (by decide)) hm3
  rw [(s3_next_ok cls).1] at hm4
  obtain ⟨_, _, _, hrm4, _⟩ := matchesEventsAt_cons_party rfl (ev_not_rejected 4 (by decide)) hm4
  exact ⟨hm0, gamma_send_of_runMatches hrm4 (by rw [stepView_s4, ← List.cons_append])
    (by unfold DY.Libsignal.Composed.Refinement.runWrapped
        rw [WitnessParse.ev4_facts.2.1, ev4_to_ev5, WitnessParse.ev5In_eq]; decide +kernel)
    ev4_to_ev5 ⟨_, WitnessParse.ev4_facts.2.1⟩ (by rw [WitnessParse.ev5In_eq]; decide) parse_ev5⟩

/-! ## 2. Concise `TermAtR` & `concatPrefixes` Helpers -/

private theorem TermAtR.gamma_eq {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : KoTermAtR interp S g pts b id) : gamma interp S g b = dagBytesReal id := h.2.1

private theorem termAtR_strLit {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {s : String} {id : Nat}
    (hid : id < dagSize)
    (hop : dagOp id = .lit (DY.Libsignal.Composed.Refinement.ofByteArray s.toList.utf8Encode)) :
    KoTermAtR interp S g pts (lit s) id := by
  have hs : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact termAtR_lit dag_real_nodes_ok hid (by rw [hs]; exact hop)

private theorem termAtR_dh_r {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hid : id < dagSize) (hs1_lt : s1 < dagSize) (hs2_lt : s2 < dagSize)
    (hd : dagOp id = .dh pk1 s2) (hpk1 : dagOp pk1 = .dhPk s1) (hpk2 : dagOp pk2 = .dhPk s2)
    (hr1 : dagOp s1 = .rand ts1 32) (hr2 : dagOp s2 = .rand ts2 32)
    (hs1 : KoTermAtR interp S g pts (rnd ts1 32) s1)
    (hp1 : KoTermAtR interp S g pts (dhPk (rnd ts1 32)) pk1)
    (hs2 : KoTermAtR interp S g pts (rnd ts2 32) s2)
    (hp2 : KoTermAtR interp S g pts (dhPk (rnd ts2 32)) pk2) :
    KoTermAtR interp S g pts (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32)) id :=
  termAtR_dh hReal dag_real_nodes_ok hid hd hpk1 hpk2
    (randTerm_eq_dagShape dag_nodes_ok hs1_lt hr1)
    (randTerm_eq_dagShape dag_nodes_ok hs2_lt hr2) hs1 hp1 hs2 hp2

private theorem safeMemoR_rand_zero {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} (ts : Nat) :
    KoSafeMemoR interp S g pts (rnd ts 0) := by
  have hg := ms_pack_random interp S g ⟨ts, 0⟩
  change gamma' interp S g (rnd ts 0) = _ at hg
  intro x hx; rw [hg] at hx; dsimp only [gRandom, concretizeRandom, node] at hx
  simp only [↓reduceIte] at hx; cases hx

private theorem safeMemoR_spqrDir {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} (d : DY.Spqr.Direction) :
    KoSafeMemoR interp S g pts (DY.Spqr.encodeSpqrDirectionParams d) :=
  safeMemoR_lit_short (ba := ⟨#[d.toByte]⟩) (by cases d <;> decide)

private theorem norm_dhPk (a : Bytes) : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
  dsimp only [DY.X25519.normalizeX25519Key, DY.DiffieHellman.dhPk, DY.DiffieHellman.instCanDHBytes]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

private theorem agree_dhPk (pkSk sk : Bytes) :
    agree (dhPk pkSk) sk = DY.DiffieHellman.dh (dhPk pkSk) sk := by
  unfold agree; rw [norm_dhPk]

private theorem createChain_dhPk (rk pkSk sk : Bytes) :
    createChain rk (dhPk pkSk) sk = kdfRk rk (DY.DiffieHellman.dh (dhPk pkSk) sk) := by
  unfold createChain; rw [agree_dhPk]

private theorem bool_ser_eq (b : Bool) :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b =
      [litByte (if b then 1 else 0)] := by
  obtain ⟨ba, _, hba, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head b
  cases b <;> (subst hba; exact hser)

private def isConcatOp : DagOp → Nat → Nat → Bool
  | .concat l r, l', r' => decide (l = l') && decide (r = r')
  | _, _, _ => false

private def concatChainOk : List Nat → Nat → List Nat → Nat → Bool
  | [], tid, [], outId => decide (tid = outId)
  | pid :: pids, tid, sid :: sids, outId =>
    decide (outId < dagSize) && isConcatOp (dagOp outId) pid sid &&
    concatChainOk pids tid sids sid
  | _, _, _, _ => false

private theorem termAtR_concatPrefixes {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    ∀ {ps : List Bytes} {pids sids : List Nat} {tail : Bytes} {tid outId : Nat},
      List.Forall₂ (KoTermAtR interp S g pts) ps pids →
      KoTermAtR interp S g pts tail tid →
      concatChainOk pids tid sids outId = true →
      KoTermAtR interp S g pts (_root_.Comparse.concatPrefixes ps tail) outId
  | [], [], [], _, _, _, .nil, ht, hok => by
    rw [concatPrefixes_nil]; exact (of_decide_eq_true hok) ▸ ht
  | _ :: _, pid :: _, sid :: _, _, _, outId, .cons hp hps, ht, hok => by
    simp only [concatChainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hop : dagOp outId = .concat pid sid := by
      cases h : dagOp outId <;> simp [isConcatOp, h] at hok
      obtain ⟨rfl, rfl⟩ := hok.1.2; rfl
    rw [concatPrefixes_cons]
    exact termAtR_concat dag_real_nodes_ok hok.1.1 hop hp
      (termAtR_concatPrefixes hps ht hok.2)
  | [], _ :: _, _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, h, _, _ => by cases h
  | [], [], _ :: _, _, _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, _, _, h => by cases h

/-! ## 3. Setup Nodes and `storedSecretsOpk` -/

public structure SetupDag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) : Prop where
  b0 : KoTermAtR interp S g pts (litByte 0) id_b0
  b1 : KoTermAtR interp S g pts (litByte 1) id_b1
  b2 : KoTermAtR interp S g pts (litByte 2) id_b2
  b3 : KoTermAtR interp S g pts (litByte 3) id_b3
  b5 : KoTermAtR interp S g pts (litByte 5) id_b5
  discont : KoTermAtR interp S g pts discontinuity id_discont
  zeroK : KoTermAtR interp S g pts zeroKey id_zeroKey
  pqInfo1 : KoTermAtR interp S g pts (DY.Concat.concat pqxdhLabel (litByte 1)) id_pqInfo1
  pqInfo2 : KoTermAtR interp S g pts (DY.Concat.concat pqxdhLabel (litByte 2)) id_pqInfo2
  pqInfo3 : KoTermAtR interp S g pts (DY.Concat.concat pqxdhLabel (litByte 3)) id_pqInfo3
  wrInfo1 : KoTermAtR interp S g pts (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)) id_wrInfo1
  wrInfo2 : KoTermAtR interp S g pts (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)) id_wrInfo2
  wmkInfo1 : KoTermAtR interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) id_wmkInfo1
  wmkInfo2 : KoTermAtR interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) id_wmkInfo2
  wmkInfo3 : KoTermAtR interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) id_wmkInfo3
  ikA : KoTermAtR interp S g pts Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA id_ikA
  ikB : KoTermAtR interp S g pts Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB id_ikB
  spkB : KoTermAtR interp S g pts Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB id_spkB
  pqskB : KoTermAtR interp S g pts Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB id_pqskB
  opkB : KoTermAtR interp S g pts Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB id_opkB
  ikAPk : KoTermAtR interp S g pts (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA) id_ikAPk
  ikBPk : KoTermAtR interp S g pts (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB) id_ikBPk
  spkBPk : KoTermAtR interp S g pts (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB) id_spkBPk
  opkBPk : KoTermAtR interp S g pts (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB) id_opkBPk
  ikASer : KoTermAtR interp S g pts (serializedIk (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA)) id_ikASer
  ikBSer : KoTermAtR interp S g pts (serializedIk (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB)) id_ikBSer
  pqpkB : KoTermAtR interp S g pts (kemPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB) id_pqpkB
  dh_spk_ikA : KoTermAtR interp S g pts
    (DY.DiffieHellman.dh (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB)
      Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikA) id_dh_spkB_ikA
  secrets_sm : ∀ t ∈ storedSecretsOpk, KoSafeMemoR interp S g pts t

private theorem termAtR_concat_chain {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {id : Nat} {a b : Bytes} {la rb : Nat}
    (ha : KoTermAtR interp S g pts a la) (hb : KoTermAtR interp S g pts b rb)
    (hid : id < dagSize := by decide) (hop : dagOp id = .concat la rb := by rfl) :
    KoTermAtR interp S g pts (DY.Concat.concat a b) id :=
  termAtR_concat dag_real_nodes_ok hid hop ha hb

public theorem setupDag_of_fit {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hgsm : DY.Libsignal.Composed.Refinement.GhostAndSemMatchSetup iw.1 r S (gClean r cls)) :
    SetupDag iw.1 S (gClean r cls) pts := by
  have hReal := hfit.1.2.2; have hf := r_facts_of_fit hfit; have hrandAt := setupRandomsAt_of_fit hfit
  have mkStr := fun {s id} (hid : id < dagSize) (h : dagOp id = .lit _) =>
    termAtR_strLit (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) (s := s) (id := id) hid h
  have mkRand := fun {k ts sz id} (hlt : ts < 26) (h1 : secretBytes r k = r.fresh ts sz)
      (h2 : secretBytes r k = dagBytesReal id) (hid : id < dagSize) (hop : dagOp id = .rand ts sz) =>
    termAtR_rand (interp := iw.1) (S := S) (g := gClean r cls) (pts := pts) dag_real_nodes_ok
      hid hop (by rw [gClean_sigma_lt26 r cls hlt, ← h1, h2])
  have tb0 : KoTermAtR iw.1 S (gClean r cls) pts (litByte 0) id_b0 :=
    termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb1 : KoTermAtR iw.1 S (gClean r cls) pts (litByte 1) id_b1 :=
    termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb2 : KoTermAtR iw.1 S (gClean r cls) pts (litByte 2) id_b2 :=
    termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb3 : KoTermAtR iw.1 S (gClean r cls) pts (litByte 3) id_b3 :=
    termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tb5 : KoTermAtR iw.1 S (gClean r cls) pts (litByte 5) id_b5 :=
    termAtR_lit dag_real_nodes_ok (by decide) rfl
  have tpql := mkStr (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024") (id := id_pqLabel)
    (by decide) (congrArg DagOp.lit (by decide +kernel))
  have twrl := mkStr (s := "WhisperRatchet") (id := id_wrLabel)
    (by decide) (congrArg DagOp.lit (by decide +kernel))
  have twmkl := mkStr (s := "WhisperMessageKeys") (id := id_wmkLabel)
    (by decide) (congrArg DagOp.lit (by decide +kernel))
  have talice := mkStr (s := "alice") (id := id_alice) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have tbob := mkStr (s := "bob") (id := id_bob) (by decide) (congrArg DagOp.lit (by decide +kernel))
  have tikA : KoTermAtR iw.1 S (gClean r cls) pts ikA id_ikA := mkRand (k := 0) (by decide)
    (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec0_eq]; decide +kernel) (by decide) rfl
  have tikB : KoTermAtR iw.1 S (gClean r cls) pts ikB id_ikB := mkRand (k := 1) (by decide)
    (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec1_eq]; decide +kernel) (by decide) rfl
  have tspkB : KoTermAtR iw.1 S (gClean r cls) pts spkB id_spkB := mkRand (k := 2) (by decide)
    (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec2_eq]; decide +kernel) (by decide) rfl
  have tpqskB : KoTermAtR iw.1 S (gClean r cls) pts pqskB id_pqskB := mkRand (k := 4) (by decide)
    (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec4_eq]; decide +kernel) (by decide) rfl
  have topkB : KoTermAtR iw.1 S (gClean r cls) pts opkB id_opkB := mkRand (k := 6) (by decide)
    (by unfold secretBytes; rw [hrandAt]; rfl) (by rw [hf.sec6_eq]; decide +kernel) (by decide) rfl
  have tikAPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_ikAPk) (by decide) rfl tikA
  have tikBPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_ikBPk) (by decide) rfl tikB
  have tspkBPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_spkBPk) (by decide) rfl tspkB
  have topkBPk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_opkBPk) (by decide) rfl topkB
  have hpqpk_bs : gamma iw.1 S (gClean r cls) (kemPk pqskB) = dagBytes id_pqpkB :=
    (congrArg (gamma iw.1 S (gClean r cls))
      (setupPublic_eqs hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.1.symm).trans
      ((hgsm.2.1 r.pqpkPubTerm (by simp)).trans (hf.pub6_eq.trans (by decide +kernel)))
  have hpqpk_sh :
      (gamma' iw.1 S (gClean r cls) (kemPk pqskB)).shape = litOf (dagBytes id_pqpkB) := by
    have hg := hpqpk_bs; unfold gamma at hg; unfold gamma' at hg ⊢
    dsimp only [DY.PQKem.kemPk, DY.PQKem.instCanPQKemBytes] at hg ⊢
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S)
      (DY.Libsignal.Composed.Refinement.concretizeAll iw.1 S (gClean r cls))] at hg ⊢
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk,
      DY.Libsignal.Composed.Refinement.opaqueNode, DY.Libsignal.Composed.Refinement.node] at hg ⊢
    rw [hg]
  have hbit := fun (b : Bool) => show KoTermAtR iw.1 S (gClean r cls) pts
      (litByte (if b then 1 else 0)) (if b then id_b1 else id_b0) by cases b <;> assumption
  have hsec_bob : ∀ {k : DY.Libsignal.PQXDH.KeyKind} {sk : Bytes} {skid : Nat} {sids : List Nat} {outId : Nat},
      KoTermAtR iw.1 S (gClean r cls) pts sk skid →
      concatChainOk [id_b1, id_b1, id_b1, id_b0, id_bob,
        if k.toBits.1 then id_b1 else id_b0, if k.toBits.2 then id_b1 else id_b0]
        skid sids outId = true →
      KoSafeMemoR iw.1 S (gClean r cls) pts
        (DY.Comparse.serialize ({ participant := "bob", state := { kind := k, sk := sk } } :
          DY.PersistentLocalState.LocalState PQXDHState)) := fun {k sk skid sids outId} tsk hok => by
    rw [serialize_local_pqxdh_eq_bridge, slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_eq, List.cons_append, List.nil_append]
    exact (termAtR_concatPrefixes
      (.cons tb1 (.cons tb1 (.cons tb1 (.cons tb0 (.cons tbob
        (.cons (hbit k.toBits.1) (.cons (hbit k.toBits.2) .nil))))))) tsk hok).2.2.2
  have hsecs : ∀ t ∈ storedSecretsOpk, KoSafeMemoR iw.1 S (gClean r cls) pts t := fun t ht => by
    simp only [storedSecretsOpk, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rw [serialize_local_pqxdh_eq_bridge, slowString_serialize_eq, alice_utf8_sizes.1]
      simp only [DY.Libsignal.PQXDH.KeyKind.toBits, slowNat_serialize_succ, slowNat_serialize_zero,
        bool_ser_eq, List.cons_append, List.nil_append]
      exact (termAtR_concatPrefixes
        (.cons tb1 (.cons tb1 (.cons tb1 (.cons tb1 (.cons tb1
          (.cons tb0 (.cons talice (.cons tb0 (.cons tb0 .nil))))))))) tikA
        (sids := [id_sec_ikA_7, id_sec_ikA_6, id_sec_ikA_5, id_sec_ikA_4, id_sec_ikA_3,
          id_sec_ikA_2, id_sec_ikA_1, id_sec_ikA_0, id_ikA]) (outId := id_sec_ikA) (by decide)).2.2.2
    · exact hsec_bob (k := .identity) tikB (outId := id_sec_ikB)
        (sids := [id_sec_ikB_5, id_sec_ikB_4, id_sec_ikB_3, id_sec_ikB_2, id_sec_ikB_1, id_sec_ikB_0, id_ikB]) (by decide)
    · exact hsec_bob (k := .signedPrekey) tspkB (outId := id_sec_spkB)
        (sids := [id_sec_spkB_5, id_sec_spkB_4, id_sec_spkB_3, id_sec_spkB_2, id_sec_spkB_1, id_sec_spkB_0, id_spkB]) (by decide)
    · exact hsec_bob (k := .pqPrekey) tpqskB (outId := id_sec_pqskB)
        (sids := [id_sec_pqskB_5, id_sec_pqskB_4, id_sec_pqskB_3, id_sec_pqskB_2, id_sec_pqskB_1, id_sec_pqskB_0, id_pqskB]) (by decide)
    · exact hsec_bob (k := .oneTimePrekey) topkB (outId := id_sec_opkB)
        (sids := [id_sec_opkB_5, id_sec_opkB_4, id_sec_opkB_3, id_sec_opkB_2, id_sec_opkB_1, id_sec_opkB_0, id_opkB]) (by decide)
  exact ⟨tb0, tb1, tb2, tb3, tb5,
    termAtR_lit dag_real_nodes_ok (by decide) (congrArg DagOp.lit (by decide +kernel)),
    termAtR_lit dag_real_nodes_ok (by decide) (congrArg DagOp.lit (by decide +kernel)),
    termAtR_concat_chain (id := id_pqInfo1) tpql tb1,
    termAtR_concat_chain (id := id_pqInfo2) tpql tb2,
    termAtR_concat_chain (id := id_pqInfo3) tpql tb3,
    termAtR_concat_chain (id := id_wrInfo1) twrl tb1,
    termAtR_concat_chain (id := id_wrInfo2) twrl tb2,
    termAtR_concat_chain (id := id_wmkInfo1) twmkl tb1,
    termAtR_concat_chain (id := id_wmkInfo2) twmkl tb2,
    termAtR_concat_chain (id := id_wmkInfo3) twmkl tb3,
    tikA, tikB, tspkB, tpqskB, topkB, tikAPk, tikBPk, tspkBPk, topkBPk,
    termAtR_concat_chain (id := id_ikASer) tb5 tikAPk,
    termAtR_concat_chain (id := id_ikBSer) tb5 tikBPk,
    termAtR_of_opaque dag_real_nodes_ok (id := id_pqpkB) (by decide) rfl
      hpqpk_bs hpqpk_sh (safeMemoR_kemPk tpqskB.2.2.2),
    termAtR_dh_r hReal (id := id_dh_spkB_ikA) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl tspkB tspkBPk tikA tikAPk,
    hsecs⟩

/-! ## 4. Unified Session DAG Walk (Session 1 & Session 2) + Bob State -/

public structure SessIds : Type where
  (tsEk tsE tsDhs tsPt tsCoins idEk idE idDhs idEkPk idDhsPk idCt idSs
   idDh2 idDh3 idDh4 idIkm4 idIkm3 idIkm2 idIkm1 idIkm idPrk idRk0 idCRk0 idCk0 idCCk0 idPqr
   idDhRat idRatPrk idStRk idCStRk idStCks idStSid idNck idSeed idCoins32 idCoins64 idSalt idPqm
   idCt0 idWire idMac idWmac : Nat)
  trow : TrialRow

public abbrev sess1Ids : SessIds :=
  { tsEk := 26, tsE := 27, tsDhs := 28, tsPt := 35, tsCoins := 36,
    idEk := id_s1_ek, idE := id_s1_e, idDhs := id_s1_dhsA, idEkPk := id_s1_ekPk,
    idDhsPk := id_s1_dhsAPk, idCt := id_s1_ct, idSs := id_s1_ss,
    idDh2 := id_s1_dh2, idDh3 := id_s1_dh3, idDh4 := id_s1_dh4,
    idIkm4 := id_s1_ikm4, idIkm3 := id_s1_ikm3, idIkm2 := id_s1_ikm2,
    idIkm1 := id_s1_ikm1, idIkm := id_s1_ikm, idPrk := id_s1_prk,
    idRk0 := id_s1_rk0, idCRk0 := id_s1_c_rk0, idCk0 := id_s1_ck0,
    idCCk0 := id_s1_c_ck0, idPqr := id_s1_pqr, idDhRat := id_s1_dh_rat,
    idRatPrk := id_s1_rat_prk, idStRk := id_s1_st_rk, idCStRk := id_s1_c_st_rk,
    idStCks := id_s1_st_cks, idStSid := id_s1_st_sid, idNck := id_nck0,
    idSeed := id_seed0, idCoins32 := id_coins0_32, idCoins64 := id_coins0_64,
    idSalt := id_salt0, idPqm := id_pqm0, idCt0 := id_ct0, idWire := id_wire0,
    idMac := id_m0m_mac, idWmac := id_wmac0, trow := trow2_s0 }

public abbrev sess2Ids : SessIds :=
  { tsEk := 52, tsE := 53, tsDhs := 54, tsPt := 61, tsCoins := 62,
    idEk := id_s2_ek, idE := id_s2_e, idDhs := id_s2_dhsA, idEkPk := id_s2_ekPk,
    idDhsPk := id_s2_dhsAPk, idCt := id_s2_ct, idSs := id_s2_ss,
    idDh2 := id_s2_dh2, idDh3 := id_s2_dh3, idDh4 := id_s2_dh4,
    idIkm4 := id_s2_ikm4, idIkm3 := id_s2_ikm3, idIkm2 := id_s2_ikm2,
    idIkm1 := id_s2_ikm1, idIkm := id_s2_ikm, idPrk := id_s2_prk,
    idRk0 := id_s2_rk0, idCRk0 := id_s2_c_rk0, idCk0 := id_s2_ck0,
    idCCk0 := id_s2_c_ck0, idPqr := id_s2_pqr, idDhRat := id_s2_dh_rat,
    idRatPrk := id_s2_rat_prk, idStRk := id_s2_st_rk, idCStRk := id_s2_c_st_rk,
    idStCks := id_s2_st_cks, idStSid := id_s2_st_sid, idNck := id_nck1,
    idSeed := id_seed1, idCoins32 := id_coins1_32, idCoins64 := id_coins1_64,
    idSalt := id_salt1, idPqm := id_pqm1, idCt0 := id_ct1, idWire := id_wire1,
    idMac := id_m1m_mac, idWmac := id_wmac1, trow := trow5_s1 }

private abbrev NodeOk (id : Nat) (op : DagOp) : Prop := id < dagSize ∧ dagOp id = op

private def sessIdsOk (I : SessIds) (ptBs : HwBytes) : Prop :=
  (NodeOk I.idEk (.rand I.tsEk 32) ∧ NodeOk I.idE (.rand I.tsE 32) ∧
   NodeOk I.idDhs (.rand I.tsDhs 32) ∧ NodeOk I.idEkPk (.dhPk I.idEk) ∧
   NodeOk I.idDhsPk (.dhPk I.idDhs) ∧ NodeOk I.idCt (.kemEncap id_pqpkB I.idE) ∧
   NodeOk I.idSs (.kemSS id_pqpkB I.idE) ∧ NodeOk I.idDh2 (.dh id_ikBPk I.idEk) ∧
   NodeOk I.idDh3 (.dh id_spkBPk I.idEk) ∧ NodeOk I.idDh4 (.dh id_opkBPk I.idEk) ∧
   NodeOk I.idIkm4 (.concat I.idDh4 I.idSs) ∧ NodeOk I.idIkm3 (.concat I.idDh3 I.idIkm4) ∧
   NodeOk I.idIkm2 (.concat I.idDh2 I.idIkm3) ∧ NodeOk I.idIkm1 (.concat id_dh_spkB_ikA I.idIkm2) ∧
   NodeOk I.idIkm (.concat id_discont I.idIkm1) ∧ NodeOk I.idPrk (.kdf id_zeroKey I.idIkm) ∧
   NodeOk I.idRk0 (.kdf I.idPrk id_pqInfo1) ∧ NodeOk I.idCRk0 (.concat I.idRk0 id_pqInfo2) ∧
   NodeOk I.idCk0 (.kdf I.idPrk I.idCRk0) ∧ NodeOk I.idCCk0 (.concat I.idCk0 id_pqInfo3) ∧
   NodeOk I.idPqr (.kdf I.idPrk I.idCCk0) ∧ NodeOk I.idDhRat (.dh id_spkBPk I.idDhs) ∧
   NodeOk I.idRatPrk (.kdf I.idRk0 I.idDhRat) ∧ NodeOk I.idStRk (.kdf I.idRatPrk id_wrInfo1) ∧
   NodeOk I.idCStRk (.concat I.idStRk id_wrInfo2) ∧ NodeOk I.idStCks (.kdf I.idRatPrk I.idCStRk) ∧
   NodeOk I.idStSid (.concat I.idDhsPk I.idRk0) ∧ NodeOk I.idNck (.kdf I.idStCks id_b2) ∧
   NodeOk I.idSeed (.kdf I.idStCks id_b1) ∧ NodeOk I.idCoins32 (.rand I.tsCoins 32) ∧
   NodeOk I.idCoins64 (.rand I.tsCoins 64) ∧ NodeOk I.idSalt (.lit (dagBytesReal I.idSalt)) ∧
   NodeOk I.idPqm (.lit (dagBytesReal I.idPqm)) ∧
   (NodeOk I.idCt0 (.symEncPt I.trow.ck I.trow.iv I.tsPt ptBs) ∧ ptBs.length < 8) ∧
   NodeOk I.idWire (.trWire messageVersion I.idDhsPk 0 0 I.idCt0 I.idPqm aliceBobAddrBytes) ∧
   NodeOk I.idWmac (.concat I.idWire I.idMac)) ∧
  TrialRowOk id_ikASer id_ikBSer I.idWire I.trow ∧
  (I.trow.salt = I.idSalt ∧ I.trow.seed = I.idSeed ∧ I.trow.mac = I.idMac) ∧
  (dagBytesReal I.idSalt = dagBytes I.idSalt ∧ dagBytesReal I.idPqm = dagBytes I.idPqm ∧
   dagBytesReal I.idDhsPk = dagBytes I.idDhsPk ∧ dagBytesReal I.idCt0 = dagBytes I.idCt0) ∧
  (dagBytes I.idWire = DY.Libsignal.Composed.Refinement.trWireBytes aliceBobAddrBytes
      DY.TrWire.canonicalVariation ⟨messageVersion.toNat, dagBytes I.idDhsPk, 0, 0, dagBytes I.idCt0⟩
      (dagBytes I.idPqm) ∧
   (dagBytes I.idMac).length = 8 ∧ (dagBytes I.idWire).length < 2048)

public structure SessionDag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes)
    (I : SessIds) (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (dhsA : Bytes)
    (stA0 stA1 : TRState) (coins key keyOpk pqm pt m : Bytes) : Prop where
  tdhsA : KoTermAtR interp S g pts dhsA I.idDhs
  ekPk : KoTermAtR interp S g pts o.ek I.idEkPk
  ekPk_raw : KoTermAtR interp S g pts (dhPk (rnd I.tsEk 32)) I.idEkPk
  dhsAPk : KoTermAtR interp S g pts (dhPk dhsA) I.idDhsPk
  ct : KoTermAtR interp S g pts o.ct I.idCt
  rk0 : KoTermAtR interp S g pts o.keys.rk I.idRk0
  ck0 : KoTermAtR interp S g pts o.keys.ck I.idCk0
  pqr : KoTermAtR interp S g pts o.keys.pqr I.idPqr
  st_rk : KoTermAtR interp S g pts stA0.rk I.idStRk
  st_cks : KoTermAtR interp S g pts stA0.cks I.idStCks
  st_sid : KoTermAtR interp S g pts stA0.sid I.idStSid
  nck : KoTermAtR interp S g pts (kdfCk stA0.cks).1 I.idNck
  seed : KoTermAtR interp S g pts (kdfCk stA0.cks).2 I.idSeed
  salt_opk : KoTermAtR interp S g pts keyOpk I.idSalt
  pqm : KoTermAtR interp S g pts pqm I.idPqm
  ct0 : KoTermAtR interp S g pts (encSig stA0 coins key pt).ciphertext I.idCt0
  wire : KoTermAtR interp S g pts (encSig stA0 coins key pt).wire I.idWire
  mac : KoTermAtR interp S g pts (encSig stA0 coins key pt).mac I.idMac
  wmac : KoTermAtR interp S g pts m I.idWmac
  stA0_sm2 : KoSafeMemo2R interp S g pts
    (DY.Comparse.serialize ({ participant := "alice", state := stA0 } :
      DY.PersistentLocalState.LocalState TRState))
  stA1_sm2 : KoSafeMemo2R interp S g pts
    (DY.Comparse.serialize ({ participant := "alice", state := stA1 } :
      DY.PersistentLocalState.LocalState TRState))

private theorem aliceState_sm2 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    (sd : SetupDag interp S g pts) {st : TRState} {ck0 : Bytes}
    (hpart : st.peer = "bob" ∧ st.myIk = serializedIk (dhPk ikA) ∧
      st.peerIk = serializedIk (dhPk ikB) ∧
      st.recv = [{ ratchetKey := dhPk spkB, chainKey := ck0, index := 0, rIdx := 1 }])
    (hspqr : KoSafeMemoR interp S g pts st.spqr) (hrk : KoSafeMemoR interp S g pts st.rk)
    (hdhs : KoSafeMemoR interp S g pts st.dhs) (hcks : KoSafeMemoR interp S g pts st.cks)
    (hsid : KoSafeMemoR interp S g pts st.sid) (hck0 : KoSafeMemoR interp S g pts ck0) :
    KoSafeMemo2R interp S g pts
      (DY.Comparse.serialize ({ participant := "alice", state := st } :
        DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨hpeer, hmy, hpeerIk, hrecv⟩ := hpart
  refine safeMemo2R_trState_of_dr (ls₀ := { participant := "alice", state := st })
    (cLast := { ratchetKey := dhPk spkB, chainKey := ck0, index := 0, rIdx := 1 })
    rfl rfl (Or.inl rfl) (Or.inr hpeer) hspqr (fun u hu => ?_)
    (fun c hc => by rw [hrecv, List.mem_singleton] at hc; subst hc; exact ⟨sd.spkBPk.2.2.2, hck0⟩)
    (by simp [hrecv]) (Nat.le_refl 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hmy]; exact sd.ikASer.2.2.2
  · rw [hpeerIk]; exact sd.ikBSer.2.2.2
  · exact hrk
  · exact hdhs
  · exact hcks
  · exact hsid

private theorem sessionDag_of_m {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S (gClean r cls) pts)
    {I : SessIds} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {dhsA : Bytes}
    {stA0 stA1 : TRState} {cl : Nat} {key keyOpk pqm m : Bytes} {ptBs : HwBytes}
    (hok : sessIdsOk I ptBs) (hcl : cl = 0 ∨ cl = 32 ∨ cl = 64) (hpt_mem : rnd I.tsPt 32 ∈ pts)
    (hsEk : (gClean r cls).σ I.tsEk 32 = dagBytesReal I.idEk)
    (hsE : (gClean r cls).σ I.tsE 32 = dagBytesReal I.idE)
    (hsDhs : (gClean r cls).σ I.tsDhs 32 = dagBytesReal I.idDhs)
    (hsPt : (gClean r cls).σ I.tsPt 32 = ptBs)
    (hsC32 : (gClean r cls).σ I.tsCoins 32 = dagBytesReal I.idCoins32)
    (hsC64 : (gClean r cls).σ I.tsCoins 64 = dagBytesReal I.idCoins64)
    (hdhs_eq : dhsA = rnd I.tsDhs 32)
    (ho_eq : o.ek = dhPk (rnd I.tsEk 32) ∧
      o.ct = (kemEncap (kemPk pqskB) (rnd I.tsE 32)).1 ∧
      o.keys = pqxdhKdf (pqxdhIkm
        (DY.DiffieHellman.dh (dhPk spkB) ikA)
        (DY.DiffieHellman.dh (dhPk ikB) (rnd I.tsEk 32))
        (DY.DiffieHellman.dh (dhPk spkB) (rnd I.tsEk 32))
        (some (DY.DiffieHellman.dh (dhPk opkB) (rnd I.tsEk 32)))
        (kemEncap (kemPk pqskB) (rnd I.tsE 32)).2) ∧
      o.spk = dhPk spkB ∧ o.ikA = dhPk ikA ∧ o.ikB = dhPk ikB)
    (hstA0_eq : stA0 = Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt "bob" o dhsA)
    (hstA1_eq : stA1 = encSt stA0 (rnd I.tsCoins cl))
    (hkey_def : key = (spqrSend stA0.spqr (rnd I.tsCoins cl)).2.1)
    (hpqm_def : pqm = (spqrSend stA0.spqr (rnd I.tsCoins cl)).2.2)
    (hkey_opk : key = keyOpk)
    (hkey_bs : gamma interp S (gClean r cls) o.keys.pqr = dagBytesReal I.idPqr →
      gamma interp S (gClean r cls) key = dagBytes I.idSalt)
    (hm_def : m = encMsg stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32))
    (hm_eq : gamma interp S (gClean r cls) m = dagBytes I.idWire ++ dagBytes I.idMac) :
    SessionDag interp S (gClean r cls) pts I o dhsA stA0 stA1
      (rnd I.tsCoins cl) key keyOpk pqm (rnd I.tsPt 32) m := by
  obtain ⟨⟨hEk, hE, hDhs, hEkPk, hDhsPk, hCt, hSs, hDh2, hDh3, hDh4,
    hIkm4, hIkm3, hIkm2, hIkm1, hIkm, hPrk, hRk0, hCRk0, hCk0, hCCk0, hPqr,
    hDhRat, hRatPrk, hStRk, hCStRk, hStCks, hStSid, hNck, hSeed, hC32, hC64,
    hSalt, hPqm, ⟨⟨hCt0_lt, hCt0_op⟩, hPt_lt8⟩, hWire, hWmac⟩, hTrow,
    ⟨htSalt, htSeed, htMac⟩, ⟨hbSalt, hbPqm, hbDhsPk, hbCt0⟩,
    ⟨hWireBytes, hMac8, hWireLt⟩⟩ := hok
  obtain ⟨hek_eq, hct_eq, hkeys_eq, hspk_eq, hikA_eq, hikB_eq⟩ := ho_eq
  have mkCat := fun {id la rb a b} (h : NodeOk id (.concat la rb))
      (ha : KoTermAtR interp S (gClean r cls) pts a la) (hb : KoTermAtR interp S (gClean r cls) pts b rb) =>
    termAtR_concat dag_real_nodes_ok h.1 h.2 ha hb
  have mkKdf := fun {id la rb a b} (h : NodeOk id (.kdf la rb))
      (ha : KoTermAtR interp S (gClean r cls) pts a la) (hb : KoTermAtR interp S (gClean r cls) pts b rb) =>
    termAtR_kdf hReal dag_real_nodes_ok h.1 h.2 ha hb
  have mkRnd := fun {id ts sz} (h : NodeOk id (.rand ts sz)) (hσ : (gClean r cls).σ ts sz = dagBytesReal id) =>
    termAtR_rand (interp := interp) (S := S) (g := gClean r cls) (pts := pts) dag_real_nodes_ok h.1 h.2 hσ
  have tek := mkRnd hEk hsEk; have te := mkRnd hE hsE; have tdhsA0 := mkRnd hDhs hsDhs
  have tdhsA : KoTermAtR interp S (gClean r cls) pts dhsA I.idDhs := hdhs_eq ▸ tdhsA0
  have tekPk0 := termAtR_dhPk hReal dag_real_nodes_ok hEkPk.1 hEkPk.2 tek
  have tdhsAPk0 := termAtR_dhPk hReal dag_real_nodes_ok hDhsPk.1 hDhsPk.2 tdhsA0
  have tdhsAPk : KoTermAtR interp S (gClean r cls) pts (dhPk dhsA) I.idDhsPk := hdhs_eq ▸ tdhsAPk0
  have hkem := termAtR_kemEncap hReal dag_real_nodes_ok hCt.1 hCt.2 hSs.1 hSs.2 sd.pqpkB te
  have tdh2 := termAtR_dh_r hReal hDh2.1 (by decide) hEk.1 hDh2.2 rfl hEkPk.2 rfl hEk.2 sd.ikB sd.ikBPk tek tekPk0
  have tdh3 := termAtR_dh_r hReal hDh3.1 (by decide) hEk.1 hDh3.2 rfl hEkPk.2 rfl hEk.2 sd.spkB sd.spkBPk tek tekPk0
  have tdh4 := termAtR_dh_r hReal hDh4.1 (by decide) hEk.1 hDh4.2 rfl hEkPk.2 rfl hEk.2 sd.opkB sd.opkBPk tek tekPk0
  have tprk := mkKdf hPrk sd.zeroK
    (mkCat hIkm sd.discont (mkCat hIkm1 sd.dh_spk_ikA (mkCat hIkm2 tdh2 (mkCat hIkm3 tdh3 (mkCat hIkm4 tdh4 hkem.2)))))
  have trk0_raw := mkKdf hRk0 tprk sd.pqInfo1
  have tck0_raw := mkKdf hCk0 tprk (mkCat hCRk0 trk0_raw sd.pqInfo2)
  have tpqr_raw := mkKdf hPqr tprk (mkCat hCCk0 tck0_raw sd.pqInfo3)
  have trk0 : KoTermAtR interp S (gClean r cls) pts o.keys.rk I.idRk0 := hkeys_eq ▸ trk0_raw
  have tck0 : KoTermAtR interp S (gClean r cls) pts o.keys.ck I.idCk0 := hkeys_eq ▸ tck0_raw
  have tpqr : KoTermAtR interp S (gClean r cls) pts o.keys.pqr I.idPqr := hkeys_eq ▸ tpqr_raw
  have tdh_rat := termAtR_dh_r hReal hDhRat.1 (by decide) hDhs.1 hDhRat.2 rfl hDhsPk.2 rfl hDhs.2
    sd.spkB sd.spkBPk tdhsA0 tdhsAPk0
  have trat_prk := mkKdf hRatPrk trk0 tdh_rat
  have tst_rk_raw := mkKdf hStRk trat_prk sd.wrInfo1
  have tst_cks_raw := mkKdf hStCks trat_prk (mkCat hCStRk tst_rk_raw sd.wrInfo2)
  have hcc : createChain o.keys.rk o.spk dhsA =
      kdfRk o.keys.rk (DY.DiffieHellman.dh (dhPk spkB) (rnd I.tsDhs 32)) := by
    rw [hspk_eq, hdhs_eq]; exact createChain_dhPk o.keys.rk spkB (rnd I.tsDhs 32)
  have tst_rk : KoTermAtR interp S (gClean r cls) pts stA0.rk I.idStRk := by
    rw [hstA0_eq]; change KoTermAtR _ _ _ _ (createChain o.keys.rk o.spk dhsA).1 _; rw [hcc]; exact tst_rk_raw
  have tst_cks : KoTermAtR interp S (gClean r cls) pts stA0.cks I.idStCks := by
    rw [hstA0_eq]; change KoTermAtR _ _ _ _ (createChain o.keys.rk o.spk dhsA).2 _; rw [hcc]; exact tst_cks_raw
  have tst_sid : KoTermAtR interp S (gClean r cls) pts stA0.sid I.idStSid := by
    rw [hstA0_eq]; exact mkCat hStSid tdhsAPk trk0
  have tnck := mkKdf hNck tst_cks sd.b2; have tseed := mkKdf hSeed tst_cks sd.b1
  have hcoins_sm : KoSafeMemoR interp S (gClean r cls) pts (rnd I.tsCoins cl) := by
    rcases hcl with rfl | rfl | rfl
    · exact safeMemoR_rand_zero I.tsCoins
    · exact (mkRnd hC32 hsC32).2.2.2
    · exact (mkRnd hC64 hsC64).2.2.2
  have hspqrA0_sm : KoSafeMemoR interp S (gClean r cls) pts stA0.spqr := by
    rw [hstA0_eq]; exact safeMemoR_spqrInit tpqr.2.2.2 (safeMemoR_spqrDir .a2b)
  obtain ⟨hspqrA1_sm_raw, hkey_sm, hpqm_sm⟩ := safeMemoR_spqrSend hspqrA0_sm hcoins_sm
  obtain ⟨hsh_k, hsh_pqm⟩ := spqrSend_shapesR interp S (gClean r cls) stA0.spqr (rnd I.tsCoins cl)
  have hkey_bs' := hkey_bs tpqr.gamma_eq
  have tsalt : KoTermAtR interp S (gClean r cls) pts key I.idSalt :=
    termAtR_of_opaque dag_real_nodes_ok hSalt.1 hSalt.2 (hkey_bs'.trans hbSalt.symm)
      (by rw [hkey_def, hsh_k, ← hkey_def, hkey_bs', hbSalt]) (hkey_def ▸ hkey_sm)
  obtain ⟨hprk, hck, hc2, hmk, hc3, hiv, hcm1, hcm2, hhm, hmac⟩ := hTrow
  obtain ⟨tm_ck, tm_mk, tm_iv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok
    sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3 hprk hck hc2 hmk hc3 hiv (htSalt ▸ tsalt) (htSeed ▸ tseed)
  have tct0 : KoTermAtR interp S (gClean r cls) pts
      (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).ciphertext I.idCt0 :=
    termAtR_symEncPt hReal dag_real_nodes_ok hCt0_lt hCt0_op tm_ck tm_iv hpt_mem hsPt hPt_lt8
  have hpqm_bs : gamma interp S (gClean r cls) pqm = dagBytes I.idPqm :=
    hpqm_def ▸ encMsg_pins_pqMsg_of_ct (st := stA0) (coins := rnd I.tsCoins cl) (pq := key)
      (pt := rnd I.tsPt 32) (rk₀ := dagBytes I.idDhsPk) (addr₀ := aliceBobAddrBytes)
      (pqm₀ := dagBytes I.idPqm) (ct₀ := dagBytes I.idCt0) (wire₀ := dagBytes I.idWire)
      (mac₀ := dagBytes I.idMac) (hm_def ▸ hm_eq) hMac8
      (by rw [hstA0_eq]; exact tdhsAPk.2.1.trans hbDhsPk) (tct0.2.1.trans hbCt0)
      ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
      (by rw [hstA0_eq]; exact hWireBytes.symm) hWireLt
  have tpqm : KoTermAtR interp S (gClean r cls) pts pqm I.idPqm :=
    termAtR_of_opaque dag_real_nodes_ok hPqm.1 hPqm.2 (hpqm_bs.trans hbPqm.symm)
      (by rw [hpqm_def, hsh_pqm, ← hpqm_def, hpqm_bs, hbPqm]) (hpqm_def ▸ hpqm_sm)
  have twire : KoTermAtR interp S (gClean r cls) pts
      (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).wire I.idWire := by
    have heq_w : (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).wire =
        trHonestWireMsg (dhPk dhsA) 0 0
          (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).ciphertext pqm := by
      rw [hpqm_def, hstA0_eq]; rfl
    exact heq_w ▸ termAtR_trWire dag_real_nodes_ok hWire.1 hWire.2 (cnt := 0) (prev := 0)
      tdhsAPk tct0 tpqm ((gClean_addr r cls _).trans serializeAddresses_alice_bob_eq)
  have tmac : KoTermAtR interp S (gClean r cls) pts
      (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).mac I.idMac := by
    have heq_m : (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).mac =
        computeMac (trMsgKeys key (kdfCk stA0.cks).2).macKey
          (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB))
          (encSig stA0 (rnd I.tsCoins cl) key (rnd I.tsPt 32)).wire := by
      rw [hstA0_eq]; unfold encSig Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
      dsimp only; rw [hikA_eq, hikB_eq]
    exact heq_m ▸ htMac ▸ termAtR_computeMac hReal dag_real_nodes_ok hcm1 hcm2 hhm hmac
      tm_mk sd.ikASer sd.ikBSer twire
  have hstA0_sm2 := aliceState_sm2 (st := stA0) sd
    (by rw [hstA0_eq]; unfold Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
        dsimp only; rw [hikA_eq, hikB_eq, hspk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩)
    hspqrA0_sm tst_rk.2.2.2 (by rw [hstA0_eq]; exact tdhsA.2.2.2)
    tst_cks.2.2.2 tst_sid.2.2.2 tck0.2.2.2
  have hstA1_sm2 := aliceState_sm2 (st := stA1) sd
    (by rw [hstA1_eq, hstA0_eq]; unfold encSt Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
        dsimp only; rw [hikA_eq, hikB_eq, hspk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (hstA1_eq ▸ hspqrA1_sm_raw) (by rw [hstA1_eq]; exact tst_rk.2.2.2)
    (by rw [hstA1_eq, hstA0_eq]; exact tdhsA.2.2.2) (by rw [hstA1_eq]; exact tnck.2.2.2)
    (by rw [hstA1_eq]; exact tst_sid.2.2.2) tck0.2.2.2
  exact ⟨tdhsA, hek_eq ▸ tekPk0, tekPk0, tdhsAPk, hct_eq ▸ hkem.1, trk0, tck0, tpqr,
    tst_rk, tst_cks, tst_sid, tnck, tseed, hkey_opk ▸ tsalt, tpqm, tct0, twire, tmac,
    hm_def ▸ mkCat hWmac twire tmac, hstA0_sm2, hstA1_sm2⟩

private theorem sess1Ids_ok : sessIdsOk sess1Ids WitnessParse.ev1InF := by
  unfold sessIdsOk NodeOk
  refine ⟨?_, trow2_s0_ok, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨by decide +kernel, by decide, by decide⟩⟩
  repeat' first | exact ⟨by decide, rfl⟩ | exact ⟨⟨by decide, rfl⟩, by decide⟩ | constructor

private theorem sess2Ids_ok : sessIdsOk sess2Ids WitnessParse.ev4InF := by
  unfold sessIdsOk NodeOk
  refine ⟨?_, trow5_s1_ok, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨by decide +kernel, by decide, by decide⟩⟩
  repeat' first | exact ⟨by decide, rfl⟩ | exact ⟨⟨by decide, rfl⟩, by decide⟩ | constructor

private theorem aliceOutOpk_fields {tr : ExecTrace} {n : Nat} (hlen : tr.length = n) :
    let o := Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk tr ikA
      (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB)
    o.ek = dhPk (rnd n 32) ∧
    o.ct = (kemEncap (kemPk pqskB) (rnd (n + 1) 32)).1 ∧
    o.keys = pqxdhKdf (pqxdhIkm
      (DY.DiffieHellman.dh (dhPk spkB) ikA)
      (DY.DiffieHellman.dh (dhPk ikB) (rnd n 32))
      (DY.DiffieHellman.dh (dhPk spkB) (rnd n 32))
      (some (DY.DiffieHellman.dh (dhPk opkB) (rnd n 32)))
      (kemEncap (kemPk pqskB) (rnd (n + 1) 32)).2) ∧
    o.spk = dhPk spkB ∧ o.ikA = dhPk ikA ∧ o.ikB = dhPk ikB := by
  dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpk,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
    DY.Libsignal.PQXDH.aliceAgreement, Option.map]
  rw [hlen, agree_dhPk, agree_dhPk, agree_dhPk, agree_dhPk]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem session1Dag_of_m0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hSpqr : RealSpqrMatch S) (sd : SetupDag interp S (gClean r cls) pts)
    (hcl0 : cls 0 = 0 ∨ cls 0 = 32 ∨ cls 0 = 64) (hpt0_mem : pt0Clean ∈ pts)
    (hm0 : gamma interp S (gClean r cls) (m0Clean cls) = p2.message) :
    SessionDag interp S (gClean r cls) pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls)
      (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls) :=
  sessionDag_of_m hReal sd sess1Ids_ok hcl0 hpt0_mem
    (by rw [gClean_sigma_26, ev0Coins_eq]; decide +kernel)
    (by rw [gClean_sigma_27, ev0KyberEnt_eq]; decide +kernel)
    (by rw [gClean_sigma_28, ev0Coins_eq]; decide +kernel)
    ((gClean_sigma_35 r cls 32).trans ev1In_eq)
    (by rw [gClean_sigma_36, ev1Coins_eq]; decide +kernel)
    (by rw [gClean_sigma_36, ev1Coins_eq]; decide +kernel)
    rfl (aliceOutOpk_fields t4Opk_length) rfl rfl rfl rfl (key0Clean_eq cls)
    (fun hpqr_bs => by
      rw [key0Clean_eq cls, ← CleanTrace.spqrChainKey_keysOpk_eq,
        gamma_spqrChainKey_real_ko interp (gClean r cls) hSpqr, hpqr_bs]
      unfold spqrA2B
      rw [Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b, Symbolic.Swarm.CREF.TR.gamma_spqrIdx]
      decide +kernel)
    rfl (hm0.trans wire0_append_mac0_eq_p2.symm)

public theorem session2Dag_of_m1 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (hSpqr : RealSpqrMatch S) (sd : SetupDag interp S (gClean r cls) pts)
    (hcl1 : cls 1 = 0 ∨ cls 1 = 32 ∨ cls 1 = 64) (hpt1_mem : pt1Clean ∈ pts)
    (hm1 : gamma interp S (gClean r cls) (m1Clean cls) = p5.message) :
    SessionDag interp S (gClean r cls) pts sess2Ids o2Clean dhsA2Clean stA2_0Clean (stA2_1Clean cls)
      (coins1Clean cls) (key1Clean cls) key1Opk (pqm1Clean cls) pt1Clean (m1Clean cls) :=
  sessionDag_of_m hReal sd sess2Ids_ok hcl1 hpt1_mem
    (by rw [gClean_sigma_52, ev3Coins_eq]; decide +kernel)
    (by rw [gClean_sigma_53, ev3KyberEnt_eq]; decide +kernel)
    (by rw [gClean_sigma_54, ev3Coins_eq]; decide +kernel)
    ((gClean_sigma_61 r cls 32).trans ev4In_eq)
    (by rw [gClean_sigma_62, ev4Coins_eq]; decide +kernel)
    (by rw [gClean_sigma_62, ev4Coins_eq]; decide +kernel)
    rfl (aliceOutOpk_fields t7Opk_length) rfl rfl rfl rfl (key1Clean_eq cls)
    (fun hpqr_bs => by
      rw [key1Clean_eq cls]; unfold key1Opk keys2Clean spqrA2B
      rw [gamma_spqrChainKey_real_ko interp (gClean r cls) hSpqr, hpqr_bs,
        Symbolic.Swarm.CREF.TR.gamma_spqrParams_a2b, Symbolic.Swarm.CREF.TR.gamma_spqrIdx]
      decide +kernel)
    rfl (hm1.trans wire1_append_mac1_eq_p5.symm)

public structure StB1Dag (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (cls : Nat → Nat) (pts : List Bytes) : Prop where
  dhsB1 : KoTermAtR interp S g pts dhsB1Opk id_dhsB1
  dhsB1Pk : KoTermAtR interp S g pts (dhPk dhsB1Opk) id_dhsB1Pk
  b1_rk : KoTermAtR interp S g pts (stB1Clean cls).rk id_b1_rk
  b1_cks : KoTermAtR interp S g pts (stB1Clean cls).cks id_b1_cks
  b1_sid_eq : (stB1Clean cls).sid = stA0Opk.sid
  cB'_ck_eq : cB'Opk.chainKey = (kdfCk stA0Opk.cks).1
  spqr_b1_sm : KoSafeMemoR interp S g pts (stB1Clean cls).spqr

public theorem stB1Dag_of_s1 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S (gClean r cls) pts)
    (s1 : SessionDag interp S (gClean r cls) pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls)
      (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls)) :
    StB1Dag interp S (gClean r cls) cls pts := by
  have tdhsB1 : KoTermAtR interp S (gClean r cls) pts dhsB1Opk id_dhsB1 :=
    termAtR_rand dag_real_nodes_ok (by decide) rfl (by rw [gClean_sigma_42, ev2Coins_eq]; decide +kernel)
  have tdhsB1Pk := termAtR_dhPk hReal dag_real_nodes_ok (id := id_dhsB1Pk) (by decide) rfl tdhsB1
  have tdh_b1 := termAtR_dh_r hReal (id := id_dh_b1) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl s1.tdhsA s1.dhsAPk tdhsB1 tdhsB1Pk
  have tb1_prk := termAtR_kdf hReal dag_real_nodes_ok (id := id_b1_prk) (by decide) rfl s1.st_rk tdh_b1
  have tb1_rk_raw := termAtR_kdf hReal dag_real_nodes_ok (id := id_b1_rk) (by decide) rfl tb1_prk sd.wrInfo1
  have tb1_cks_raw := termAtR_kdf hReal dag_real_nodes_ok (id := id_b1_cks) (by decide) rfl
    tb1_prk (termAtR_concat_chain (id := id_c_b1_rk) tb1_rk_raw sd.wrInfo2)
  have hcomm := createChain_comm keysOpk.rk dhsAOpk spkB
  have hcc_b1 := createChain_dhPk stA0Opk.rk dhsAOpk dhsB1Opk
  have tb1_rk : KoTermAtR interp S (gClean r cls) pts (stB1Clean cls).rk id_b1_rk := by
    change KoTermAtR _ _ _ _
      (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).1 _
    rw [congrArg Prod.fst hcomm,
      show (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1 = stA0Opk.rk from rfl, hcc_b1]
    exact tb1_rk_raw
  have tb1_cks : KoTermAtR interp S (gClean r cls) pts (stB1Clean cls).cks id_b1_cks := by
    change KoTermAtR _ _ _ _
      (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).2 _
    rw [congrArg Prod.fst hcomm,
      show (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1 = stA0Opk.rk from rfl, hcc_b1]
    exact tb1_cks_raw
  have hb1_sid : (stB1Clean cls).sid = stA0Opk.sid := by
    change DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsAOpk)) keysOpk.rk = _
    rw [norm_dhPk]; rfl
  have hcB'_ck : cB'Opk.chainKey = (kdfCk stA0Opk.cks).1 := by
    change (kdfCk (createChain keysOpk.rk (dhPk dhsAOpk) spkB).2).1 = _
    rw [congrArg Prod.snd hcomm]; rfl
  exact ⟨tdhsB1, tdhsB1Pk, tb1_rk, tb1_cks, hb1_sid, hcB'_ck,
    safeMemoR_recvSt (safeMemoR_spqrInit s1.pqr.2.2.2 (safeMemoR_spqrDir .b2a)) s1.pqm.2.2.2⟩

public theorem stB1Clean_sm2 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S (gClean r cls) pts)
    (s1 : SessionDag interp S (gClean r cls) pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls)
      (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls)) :
    KoSafeMemo2R interp S (gClean r cls) pts
      (DY.Comparse.serialize ({ participant := "bob", state := stB1Clean cls } :
        DY.PersistentLocalState.LocalState TRState)) := by
  have sb1 := stB1Dag_of_s1 hReal sd s1
  refine safeMemo2R_trState_of_dr (ls₀ := { participant := "bob", state := stB1Clean cls })
    (cLast := cB'Opk) rfl rfl (Or.inr rfl) (Or.inl rfl) sb1.spqr_b1_sm (fun u hu => ?_)
    (fun c hc => by change c ∈ [cB'Opk] at hc; rw [List.mem_singleton] at hc; subst hc
                    exact ⟨s1.dhsAPk.2.2.2, sb1.cB'_ck_eq ▸ s1.nck.2.2.2⟩) rfl (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sd.ikBSer.2.2.2
  · exact sd.ikASer.2.2.2
  · exact sb1.b1_rk.2.2.2
  · exact sb1.dhsB1.2.2.2
  · exact sb1.b1_cks.2.2.2
  · rw [sb1.b1_sid_eq]; exact s1.st_sid.2.2.2

/-! ## 5. Trial Row Expansion, Membership & Collision-Freedom at `m = 2` and `m = 5` -/

public theorem safeMemoR_of_trialRowOk {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {salt seed pIk mIk wire : Bytes} {pIk_id mIk_id wire_id : Nat} {row : TrialRow}
    (sd : SetupDag interp S g pts) (hok : TrialRowOk pIk_id mIk_id wire_id row)
    (hsalt : KoTermAtR interp S g pts salt row.salt)
    (hseed : KoTermAtR interp S g pts seed row.seed)
    (hpIk : KoTermAtR interp S g pts pIk pIk_id)
    (hmIk : KoTermAtR interp S g pts mIk mIk_id)
    (hwire : KoTermAtR interp S g pts wire wire_id) :
    KoSafeMemoR interp S g pts (trMsgKeys salt seed).cipherKey ∧
    KoSafeMemoR interp S g pts (trMsgKeys salt seed).macKey ∧
    KoSafeMemoR interp S g pts (trMsgKeys salt seed).iv ∧
    KoSafeMemoR interp S g pts (computeMac (trMsgKeys salt seed).macKey pIk mIk wire) := by
  obtain ⟨hprk, hck, hc2, hmk, hc3, hiv, hcm1, hcm2, hhm, hmac⟩ := hok
  obtain ⟨tck, tmk, tiv⟩ := termAtR_trMsgKeys hReal dag_real_nodes_ok
    sd.wmkInfo1 sd.wmkInfo2 sd.wmkInfo3 hprk hck hc2 hmk hc3 hiv hsalt hseed
  exact ⟨tck.2.2.2, tmk.2.2.2, tiv.2.2.2,
    (termAtR_computeMac hReal dag_real_nodes_ok hcm1 hcm2 hhm hmac tmk hpIk hmIk hwire).2.2.2⟩

private theorem not_macTagForgeryOrCollision_singleton {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : Bytes → Prop} {honest : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    {ownSalt : Bytes} (hown : ctx.ownSalts = [ownSalt]) (hmem : ownSalt ∈ honest) :
    ¬ MacTagForgeryOrCollision interp S g known honest msg [ctx] := by
  rintro (⟨c, hc, _, _, k, hk, _, _, hneq⟩ |
          ⟨c, hc, _, hseed, _, _, _, c₀, hc₀, _, hseed₀, hne, _⟩)
  · rw [List.mem_singleton] at hc; subst hc; rw [hown, List.mem_singleton] at hk; subst hk
    exact hneq k hmem rfl
  · rw [List.mem_singleton] at hc hc₀; subst hc hc₀
    rw [hseed] at hseed₀; injection hseed₀ with h_eq; subst h_eq; exact hne rfl

private theorem attackerKnows_of_at_net {tr : ExecTrace} {idx : Nat} {t : Bytes}
    (hat : tr.at? idx = some (NetE t)) : t.AttackerKnows tr :=
  Trace.MessageSentAt_implies_AttackerKnows tr t idx ((DY.Trace.MessageSentAt_eq_1 tr t idx).mpr hat)

private theorem aliceTrOpk_ek_ct_at {base tr : ExecTrace} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {n : Nat} (hblen : base.length = n)
    (hle : Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk base "alice" "bob" ikA
      (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB) ≤ tr)
    (hao : Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt base ikA
      (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) = o) :
    o.ek.AttackerKnows tr ∧ o.ct.AttackerKnows tr :=
  ⟨attackerKnows_of_at_net (idx := n + 3) (at?_mono hle (by
      dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
      rw [hao]
      exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
        (le_append_of_le (Trace.append_le _ _) _) _) _) _)
        (at?_append_at _ _ (by simp only [append_len, hblen])))),
    attackerKnows_of_at_net (idx := n + 4) (at?_mono hle (by
      dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpk,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt]
      rw [hao]
      exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
        (Trace.append_le _ _) _) _) _)
        (at?_append_at _ _ (by simp only [append_len, hblen]))))⟩

private theorem cleanPreKeyRep_mem_core {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {pts : List Bytes}
    {I : SessIds} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {dhsA : Bytes}
    {stA0 stA1 : TRState} {coins key keyOpk pqm pt m : Bytes}
    {tr : ExecTrace} {evIn : HwBytes} {p : PreKeyFields} {rep : PreKeyRep}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (s : SessionDag iw.1 S (gClean r cls) pts I o dhsA stA0 stA1 coins key keyOpk pqm pt m)
    (hrep : rep = { ek := o.ek, ct := o.ct, msg := m })
    (hm_def : m = encMsg stA0 coins key pt) (hdhs_eq : stA0.dhs = dhsA)
    (hpqm_eq : (spqrSend stA0.spqr coins).2.2 = pqm) (hns : stA0.ns = 0)
    (hak_ek : o.ek.AttackerKnows tr) (hak_ct : o.ct.AttackerKnows tr) (hak_msg : m.AttackerKnows tr)
    (hp : DY.Libsignal.Composed.Refinement.parsePreKeyWire evIn = some p)
    (hfields :
      p.baseKey.take 33 = DY.Libsignal.Composed.Refinement.ecKey (dagBytesReal I.idEkPk) ∧
      p.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey (dagBytesReal I.idCt)) ∧
      p.message = dagBytesReal I.idWmac ∧ p.version = 4 ∧
      p.signedPreKeyId = 7#32 ∧ p.kyberPreKeyId = some 9#32 ∧
      p.identityKey.take 33 = DY.Libsignal.Composed.Refinement.ecKey
        (Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0.keepOpkLookupPub
          (DY.Libsignal.Composed.Refinement.clamp w0.aliceId)) ∧
      p.preKeyId = some 3#32 ∧
      dagBytesReal I.idWire = p.message.take (p.message.length - 8) ∧
      dagBytesReal I.idMac = p.message.drop (p.message.length - 8) ∧
      dagBytesReal I.idCt0 = p.inner.ciphertext ∧
      dagBytesReal I.idDhsPk = p.inner.senderRatchetKey.bytes.toList ∧
      dagBytesReal I.idPqm = p.inner.pqRatchet ∧
      (0 : UInt32).toNat = p.inner.counter.toNat ∧
      messageVersion.toNat = p.inner.messageVersion.toNat) :
    rep ∈ preKeyRepresentationsOn iw.1 r S (gClean r cls) tr evIn := by
  have hf := r_facts_of_fit hfit
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hfields
  rw [hrep]
  refine ⟨hak_ek, hak_ct, hak_msg,
    ⟨p, hp, by rw [s.ekPk.gamma_eq]; exact h1, by rw [s.ct.gamma_eq]; exact h2,
     by rw [s.wmac.gamma_eq]; exact h3, h4, hf.spkId_eq.symm ▸ h5,
     hf.kpkId_eq.symm ▸ h6, ?_,
     ⟨true, p, hp, by rw [hf.opkId_eq, hf.withOpk_eq]; exact ⟨h8, rfl⟩⟩⟩,
    p, hp,
    ⟨encSig stA0 coins key pt, hm_def ▸ parse_encMsg _ _ _ _,
     s.wire.gamma_eq.trans h9, s.mac.gamma_eq.trans h10, spqrHeaded_computeMac_bridge _ _ _ _,
     s.ct0.gamma_eq.trans h11, ?_, ?_, ?_, h15⟩⟩
  · unfold ProtocolSetup.ikASecBytes; rw [hf.sec0_eq, pubBytes_real_aliceId hfit.1.2.2]; exact h7
  · change gamma _ _ _ (dhPk stA0.dhs) = _; rw [hdhs_eq, s.dhsAPk.gamma_eq]; exact h12
  · change gamma _ _ _ (spqrSend stA0.spqr coins).2.2 = _; rw [hpqm_eq, s.pqm.gamma_eq]; exact h13
  · change stA0.ns.toNat = _; rw [hns]; exact h14

public theorem cleanPreKeyRep_2_mem {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2)
      (visClean r cls 2) (trace0.take 2)) :
    cleanPreKeyRep cls 2 ∈
      preKeyRepresentationsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 2)) (ev 2).input := by
  have hf := r_facts_of_fit hfit
  have s1 := session1Dag_of_m0 hfit.1.2.2 hSpqr (setupDag_of_fit (pts := [pt0Clean]) hfit hex.1)
    hv.1 List.mem_cons_self (m0Clean_eq_of_explains_2 hfit hex)
  rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1]
  obtain ⟨hak_ek, hak_ct⟩ := aliceTrOpk_ek_ct_at t4Opk_length (CleanTrace.encTrGen_le ..) rfl
  have hak_msg : (m0Clean cls).AttackerKnows (trClean2 cls) := attackerKnows_of_at_net (idx := 41) (by
    dsimp only [trClean2, CleanTrace.encTrGen, m0Clean]
    rw [show rnd t5Opk.length 32 = pt0Clean by rw [t5Opk_length]; rfl,
      show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, t5Opk_length]))
  exact cleanPreKeyRep_mem_core hfit s1 rfl rfl rfl rfl rfl hak_ek hak_ct hak_msg parse_ev2
    (by decide +kernel)

public theorem cleanPreKeyRep_5_mem {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5)
      (visClean r cls 5) (trace0.take 5)) :
    cleanPreKeyRep cls 5 ∈
      preKeyRepresentationsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 5)) (ev 5).input := by
  have hf := r_facts_of_fit hfit
  have s2 := session2Dag_of_m1 hfit.1.2.2 hSpqr (setupDag_of_fit (pts := [pt1Clean]) hfit hex.1)
    hv.2 List.mem_cons_self (m0_and_m1_eq_of_explains_5 hfit hex).2
  rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.2.2]
  obtain ⟨hak_ek, hak_ct⟩ :=
    aliceTrOpk_ek_ct_at (trClean3_length cls) (CleanTrace.encTrGen_le ..)
      (CleanTrace.aliceOutOpk_trClean3_eq cls)
  have hak_msg : (m1Clean cls).AttackerKnows (trClean5 cls) := attackerKnows_of_at_net (idx := 67) (by
    dsimp only [trClean5, CleanTrace.encTrGen, m1Clean]
    rw [show rnd (trClean4 cls).length 32 = pt1Clean by rw [trClean4_length]; rfl,
      show rnd ((trClean4 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean4_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, trClean4_length]))
  exact cleanPreKeyRep_mem_core hfit s2 rfl rfl rfl rfl rfl hak_ek hak_ct hak_msg parse_ev5
    (by decide +kernel)

private theorem not_bobStartCollides_core {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {m : Nat} {p : PreKeyFields}
    {I : SessIds} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {dhsA : Bytes}
    {st0 st1 : TRState} {coins key keyOpk pqm pt : Bytes} {bCtx : TrialCtx}
    (s : SessionDag iw.1 S (gClean r cls) (plaintextTerms (visClean r cls m) ++ [])
      I o dhsA st0 st1 coins key keyOpk pqm pt (encMsg st0 coins key pt))
    (hNoKm : ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn iw.1 r S (gClean r cls) p
      (cleanPreKeyRep cls m))
    (hrep : cleanPreKeyRep cls m = { ek := o.ek, ct := o.ct, msg := encMsg st0 coins key pt })
    (hbt : bobTrials r (runTrace r (ssClean cls m)) p (cleanPreKeyRep cls m)
        (encSig st0 coins key pt) = [] ∨
      bobTrials r (runTrace r (ssClean cls m)) p (cleanPreKeyRep cls m)
        (encSig st0 coins key pt) = [bCtx])
    (hCtxExtra : bCtx.extra = [o.keys.rk, o.keys.ck, o.keys.pqr, st0.cks, (kdfCk st0.cks).1])
    (hCtxSeed : bCtx.seed? = some (kdfCk st0.cks).2)
    (hown : bCtx.ownSalts = [keyOpk]) (hown_mem : keyOpk ∈ honestSaltsOf r (ssClean cls m))
    (hPref : ∀ t ∈ prefixTerms r (runTrace r (ssClean cls m)) (visClean r cls m),
      KoSafeMemo2R iw.1 S (gClean r cls) (plaintextTerms (visClean r cls m) ++ []) t)
    (hTrial : ∀ salt ∈ honestSaltsOf r (ssClean cls m),
      KoSafeMemoR iw.1 S (gClean r cls) (plaintextTerms (visClean r cls m) ++ [])
        (trMsgKeys salt (kdfCk st0.cks).2).cipherKey ∧
      KoSafeMemoR iw.1 S (gClean r cls) (plaintextTerms (visClean r cls m) ++ [])
        (trMsgKeys salt (kdfCk st0.cks).2).macKey ∧
      KoSafeMemoR iw.1 S (gClean r cls) (plaintextTerms (visClean r cls m) ++ [])
        (trMsgKeys salt (kdfCk st0.cks).2).iv ∧
      KoSafeMemoR iw.1 S (gClean r cls) (plaintextTerms (visClean r cls m) ++ [])
        (computeMac (trMsgKeys salt (kdfCk st0.cks).2).macKey bCtx.peerIk bCtx.myIk
          (encSig st0 coins key pt).wire)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S (gClean r cls)
        (runTrace r (ssClean cls m)) (visClean r cls m)
        (honestSaltsOf r (ssClean cls m)) p (cleanPreKeyRep cls m) := by
  rintro (hkm | hbc)
  · exact hNoKm hkm
  revert hbc; rw [hrep] at hbt ⊢; dsimp only; rw [parse_encMsg]; dsimp only
  rintro (hmemo | hmac_coll)
  · refine not_memoCollisionOn_of_safeMemo2R dag_real_nodes_ok dag_real_no_collision
      dag_real_no_ai_0100 hPref (fun t ht => ?_) hmemo
    have ht_full : t ∈ [o.ek, o.ct, encMsg st0 coins key pt] ++
        ([bCtx]).flatMap (trialTerms (honestSaltsOf r (ssClean cls m)) (encSig st0 coins key pt)) := by
      rcases hbt with hbt' | hbt' <;> rw [hbt'] at ht
      · simp only [List.flatMap_nil, List.append_nil] at ht; exact List.mem_append_left _ ht
      · exact ht
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons] at ht_full
    rcases ht_full with rfl | rfl | rfl | ht_trial
    · exact safeMemoR_toSafeMemo2R s.ekPk.2.2.2
    · exact safeMemoR_toSafeMemo2R s.ct.2.2.2
    · exact safeMemoR_toSafeMemo2R s.wmac.2.2.2
    · refine safeMemoR_toSafeMemo2R (safeMemoR_trialTerms (fun u hu => ?_) s.ct0.2.2.2
        (fun seed hseed salt hsalt => by
          rw [hCtxSeed] at hseed; injection hseed with h; subst h; exact hTrial salt hsalt) t ht_trial)
      rw [hCtxExtra] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact s.rk0.2.2.2
      · exact s.ck0.2.2.2
      · exact s.pqr.2.2.2
      · exact s.st_cks.2.2.2
      · exact s.nck.2.2.2
  · rcases hbt with hbt' | hbt' <;> rw [hbt'] at hmac_coll
    · rcases hmac_coll with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
    · exact not_macTagForgeryOrCollision_singleton hown hown_mem hmac_coll

public theorem not_bobStartCollides_2 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2)
      (visClean r cls 2) (trace0.take 2)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S (gClean r cls)
        (runTrace r (ssClean cls 2)) (visClean r cls 2)
        (honestSaltsOf r (ssClean cls 2)) p2 (cleanPreKeyRep cls 2) := by
  have hReal := hfit.1.2.2; have hf := r_facts_of_fit hfit
  have hpts_eq : plaintextTerms (visClean r cls 2) ++ [] = [pt0Clean] := by
    rw [List.append_nil, plaintextTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq]
  have hpt0_mem : pt0Clean ∈ plaintextTerms (visClean r cls 2) ++ [] := hpts_eq ▸ List.mem_cons_self
  have sd := setupDag_of_fit (pts := plaintextTerms (visClean r cls 2) ++ []) hfit hex.1
  have s1 := session1Dag_of_m0 hReal hSpqr sd hv.1 hpt0_mem (m0Clean_eq_of_explains_2 hfit hex)
  have hsalts := honestSaltsOf_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq
  refine not_bobStartCollides_core s1 (not_kyberMismatchOn_2 p2 hfit) rfl
    (bobTrials_2 cls _ hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq)
    rfl rfl rfl (by rw [hsalts]; simp) (fun t ht => ?_) (fun salt hsalt => ?_)
  · unfold prefixTerms principalTerms at ht
    rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1,
        sendTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq,
        storedStates_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq, storedSecrets_2 cls,
        plaintextTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at ht
    simp only [storedStatesClean2, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with (((rfl | rfl | rfl) | (rfl | rfl)) | hsec) | rfl
    · exact safeMemoR_toSafeMemo2R s1.ekPk.2.2.2
    · exact safeMemoR_toSafeMemo2R s1.ct.2.2.2
    · exact safeMemoR_toSafeMemo2R s1.wmac.2.2.2
    · exact s1.stA0_sm2
    · exact s1.stA1_sm2
    · exact safeMemoR_toSafeMemo2R (sd.secrets_sm t hsec)
    · exact safeMemoR_toSafeMemo2R
        (safeMemoR_plaintext hpt0_mem (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel))
  · rw [hsalts] at hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
    rcases hsalt with rfl | rfl
    · exact safeMemoR_of_trialRowOk hReal sd trow2_zero_ok sd.zeroK s1.seed sd.ikASer sd.ikBSer s1.wire
    · exact safeMemoR_of_trialRowOk hReal sd trow2_s0_ok s1.salt_opk s1.seed sd.ikASer sd.ikBSer s1.wire

public theorem not_bobStartCollidesC2_2 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 2)
      (visClean r cls 2) (trace0.take 2)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnC2 iw.1 r S (gClean r cls)
        (runTrace r (ssClean cls 2)) (visClean r cls 2)
        (honestSaltsOf r (ssClean cls 2)) p2 (cleanPreKeyRep cls 2) :=
  not_bobStartCollides_2 hfit hSpqr hv hex

public theorem not_bobStartCollides_5 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5)
      (visClean r cls 5) (trace0.take 5)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S (gClean r cls)
        (runTrace r (ssClean cls 5)) (visClean r cls 5)
        (honestSaltsOf r (ssClean cls 5)) p5 (cleanPreKeyRep cls 5) := by
  have hReal := hfit.1.2.2; have hf := r_facts_of_fit hfit
  obtain ⟨hm0, hm1⟩ := m0_and_m1_eq_of_explains_5 hfit hex
  have hpts_eq : plaintextTerms (visClean r cls 5) ++ [] = [pt0Clean, pt1Clean] := by
    rw [List.append_nil, plaintextTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq]
  have hpt0_mem : pt0Clean ∈ plaintextTerms (visClean r cls 5) ++ [] := hpts_eq ▸ List.mem_cons_self
  have hpt1_mem : pt1Clean ∈ plaintextTerms (visClean r cls 5) ++ [] :=
    hpts_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have sd := setupDag_of_fit (pts := plaintextTerms (visClean r cls 5) ++ []) hfit hex.1
  have s1 := session1Dag_of_m0 hReal hSpqr sd hv.1 hpt0_mem hm0
  have sb1 := stB1Clean_sm2 hReal sd s1
  have s2 := session2Dag_of_m1 hReal hSpqr sd hv.2 hpt1_mem hm1
  have hsalts := honestSaltsOf_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq
  refine not_bobStartCollides_core s2 (not_kyberMismatchOn_5 p5 hfit) rfl
    (bobTrials_5 cls _ hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq)
    rfl rfl rfl (by rw [hsalts]; simp) (fun t ht => ?_) (fun salt hsalt => ?_)
  · unfold prefixTerms principalTerms at ht
    rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.2.2,
        sendTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq,
        storedStates_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq, storedSecrets_5 cls,
        plaintextTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at ht
    simp only [storedStatesClean5, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hsec) |
      (rfl | rfl)
    · exact safeMemoR_toSafeMemo2R s1.ekPk.2.2.2
    · exact safeMemoR_toSafeMemo2R s1.ct.2.2.2
    · exact safeMemoR_toSafeMemo2R s1.wmac.2.2.2
    · exact safeMemoR_toSafeMemo2R s2.ekPk.2.2.2
    · exact safeMemoR_toSafeMemo2R s2.ct.2.2.2
    · exact safeMemoR_toSafeMemo2R s2.wmac.2.2.2
    · exact s1.stA0_sm2
    · exact s1.stA1_sm2
    · exact sb1
    · exact s2.stA0_sm2
    · exact s2.stA1_sm2
    · exact safeMemoR_toSafeMemo2R (sd.secrets_sm t hsec)
    · exact safeMemoR_toSafeMemo2R
        (safeMemoR_plaintext hpt0_mem (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel))
    · exact safeMemoR_toSafeMemo2R
        (safeMemoR_plaintext hpt1_mem (by rw [gClean_sigma_61, ev4In_eq]; decide +kernel))
  · rw [hsalts] at hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
    rcases hsalt with rfl | rfl | rfl
    · exact safeMemoR_of_trialRowOk hReal sd trow5_zero_ok sd.zeroK s2.seed sd.ikASer sd.ikBSer s2.wire
    · exact safeMemoR_of_trialRowOk hReal sd trow5_s0_ok s1.salt_opk s2.seed sd.ikASer sd.ikBSer s2.wire
    · exact safeMemoR_of_trialRowOk hReal sd trow5_s1_ok s2.salt_opk s2.seed sd.ikASer sd.ikBSer s2.wire

public theorem not_bobStartCollidesC2_5 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S) (hv : ValidCoinLens cls)
    (hex : Explains iw.1 r S (gClean r cls) (ssClean cls 5)
      (visClean r cls 5) (trace0.take 5)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnC2 iw.1 r S (gClean r cls)
        (runTrace r (ssClean cls 5)) (visClean r cls 5)
        (honestSaltsOf r (ssClean cls 5)) p5 (cleanPreKeyRep cls 5) :=
  not_bobStartCollides_5 hfit hSpqr hv hex

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck
