/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag -- proof-setup: allow-public-import
import all DY.Bytes.Basic
import all DY.ALaCarte.Basic
import all DY.ALaCarte.Ordering
import all DY.Misc.Instances
import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
import all Init.Data.Array.Attach
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli

/-!
# `Explains` and Representation Witnesses Across Session Prefixes

Provides symbolic message/pre-key representation witnesses and step-by-step `RunMatches`,
`EnvMatches`, `MatchesEvents`, and `Explains` proofs for every prefix of
`(msExposed, visAt 11, evsExposed)`, using the shared `BytesMatchEntry` checker in `Table.Checkers`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps

open DY.Libsignal.Composed (instHasExecBytes)
open DY.Libsignal.Composed.HasExecBytes (toTRExecBytes)
open DY.Libsignal.Composed.Refinement (newIndices newRandoms receivedPlaintext runWrapped
  sessionHandshakeEvents)
open DY.Libsignal.TripleRatchet (SessionInfo)

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.Composed.Refinement
  (Step VisEventKind VisEntry nextBundleIds sessionHasDecrypted setupTrace secretBytes pubBytes randTerm
   runTrace stepView encSendEntry pendingPreKey decVis exposures lastSent bobDoneBaseKeys sessionBaseKeys
   PreKeyFields PreKeyRep parsePreKeyWire BytesMatchEntry ReadsFaithfully OutputsMatch inputKind
   RunMatches EnvMatches MatchesEventsAt MatchesEvents Explains recvRepresentationsOn
   preKeyRepresentationsOn)
open DY.Libsignal.Composed.Refinement.Cli (bundleBlob)
open CryptoVerification.SignalSession (publicBundleOf)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1 matchesEvents_env)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp pt0 pt1 ptReply0 pt2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (beqBareOptFast beqBareOptFast_true decEqBytesFast
   instDecidableEqBytes_eq_fast instDecidableEqBytes_pq instDecidableEqBytes_composed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (r0Comp r0_eq_comp S0Comp S0_eq_comp myGhostComp myGhost_eq_comp attackerKnows_of_getMessageSentAt)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli
  (cliGamma gamma_comp_eq_cliGamma gamma_eq_cliGamma)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
  (recvRepTableBool recvRep_of_tableBool preKeyRepTableBool preKeyRep_of_tableBool
   initIdsOf forall₂_bytesMatchEntry_of_bool forall₂_split_append)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers
  (decide_nvVec3168_self decide_nvEk1152_self decide_nvDk2400_self
   decide_nvEk1152_nvDk2400 decide_nvDk2400_nvEk1152)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig parse_encMsg)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
   stA0 coins0 key0 m0 stA1 coins1 key1 m1 stB2 coins2 key2 m2 stA4 coins3 key3 m3)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (r0 S0 myGhost myGhost_compat setupTrace_r0_eq cSend0 cSend1 cSendReply0 cSend2 rc3Bytes rc6Bytes
   rc8Bytes move0_init move1_enc0 move2_enc1 move3_bobStart move4_dec1 move5_encReply0 move6_decReply0
   move7_leakCkr move8_leakCks move9_enc2 move10_dec2 msHonest msExposed move0_next move1_next move2_next
   move3_next move4_next move5_next move6_next move7_next move8_next move9_next move10_next move0_ok
   move1_ok move2_ok move3_ok move4_ok move5_ok move6_ok move7_ok move8_ok move9_ok move10_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04
  (bE_cli pkMsg0 pkMsg1 wire0 wire1 bodyReply0 body2 wireReply0 wire2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces
  (ckrBytes cksBytes runEv0 runEv1 runEv2 runEv3 runEv4 runEv5 runEv6 runEv7 runEv8
   runEv0_input leakEvCkr leakEvCks evsHonest evsExposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux
  (initPieces msPre3 msPre4 msPre5 msPre6 msPre8 evsPre3 evsPre4 evsPre5 evsPre6 evsPre8
   trAt visBetween encSendBetween visSteps visAt
   runTrace_take_eq modelRunWF_take ghostWF_visAt)

/-! ## Symbolic Terms, Fast Evaluators, and Representation Witnesses -/

@[expose] def ekTerm : DY.Bytes := (t5.getMessageSentAt 25).getD (randTerm 0 0)
@[expose] def ctTerm : DY.Bytes := (t5.getMessageSentAt 26).getD (randTerm 0 0)
@[expose] def msg0Term : DY.Bytes := (t6.getMessageSentAt 37).getD (randTerm 0 0)
@[expose] def msg1Term : DY.Bytes := (t7.getMessageSentAt 44).getD (randTerm 0 0)
@[expose] def msgReply0Term : DY.Bytes := (t10.getMessageSentAt 64).getD (randTerm 0 0)
@[expose] def msg2Term : DY.Bytes := (t14.getMessageSentAt 82).getD (randTerm 0 0)
@[expose] def x3Rep : PreKeyRep := ⟨ekTerm, ctTerm, msg0Term⟩
@[expose] def x4Rep : PreKeyRep := ⟨ekTerm, ctTerm, msg1Term⟩

@[expose] def msg0Sig : TRSignalMsg := encSig stA0 coins0 key0 m0
@[expose] def msg1Sig : TRSignalMsg := encSig stA1 coins1 key1 m1
@[expose] def msgReply0Sig : TRSignalMsg := encSig stB2 coins2 key2 m2
@[expose] def msg2Sig : TRSignalMsg := encSig stA4 coins3 key3 m3

theorem parse_msg0Term : parseTrSignalMsg msg0Term = some msg0Sig := parse_encMsg stA0 coins0 key0 m0
theorem parse_msg1Term : parseTrSignalMsg msg1Term = some msg1Sig := parse_encMsg stA1 coins1 key1 m1
theorem parse_msgReply0Term : parseTrSignalMsg msgReply0Term = some msgReply0Sig := parse_encMsg stB2 coins2 key2 m2
theorem parse_msg2Term : parseTrSignalMsg msg2Term = some msg2Sig := parse_encMsg stA4 coins3 key3 m3

unseal DY.Bytes in
@[expose] def kemDecapFast (sk cipher : DY.Bytes) : Option DY.Bytes :=
  match cipher.view? DY.PQKem.Encap.SubF with
  | some { pk, entropy } =>
    match pk.view? DY.PQKem.Pk.SubF with
    | some { sk := sk' } =>
      if @decide (sk = sk') (decEqBytesFast sk sk') then
        some ({ pk, entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
      else none
    | none => none
  | none => none

unseal DY.Bytes in
theorem kemDecap_eq_fast : (@DY.PQKem.kemDecap DY.Bytes _) = kemDecapFast := by
  funext sk cipher
  dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes, kemDecapFast]
  cases cipher.view? DY.PQKem.Encap.SubF with
  | none => rfl
  | some x =>
    rcases x with ⟨pk, entropy⟩; dsimp only
    cases pk.view? DY.PQKem.Pk.SubF with
    | none => rfl
    | some y => rcases y with ⟨sk'⟩; dsimp only; cases decEqBytesFast sk sk' <;> simp [*]

unseal DY.Bytes in
@[expose] def symDecFast (key iv ct : DY.Bytes) : Option DY.Bytes :=
  match ct.view? DY.SymEnc.Enc.SubF with
  | some { key := key', iv := iv', msg } =>
    if @decide (key = key') (decEqBytesFast key key') &&
       @decide (iv = iv') (decEqBytesFast iv iv') then some msg else none
  | none => none

unseal DY.Bytes in
theorem symDec_eq_fast : (@DY.SymEnc.symDec DY.Bytes _) = symDecFast := by
  funext key iv ct
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes, symDecFast]
  cases ct.view? DY.SymEnc.Enc.SubF with
  | none => rfl
  | some x =>
    rcases x with ⟨key', iv', msg⟩; dsimp only
    cases decEqBytesFast key key' <;> [simp [*]; (cases decEqBytesFast iv iv' <;> simp [*])]

def decEqSessionInfoFast : DecidableEq (@SessionInfo (@toTRExecBytes instHasExecBytes)) :=
  fun a b =>
    match decEqBytesFast a.sid b.sid,
        (inferInstance : Decidable (a.initiator = b.initiator ∧ a.me = b.me ∧ a.peer = b.peer)) with
    | isTrue h1, isTrue ⟨h2, h3, h4⟩ =>
      isTrue (by cases a; cases b; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl)
    | isFalse h1, _ => isFalse (fun h => h1 (congrArg (·.sid) h))
    | _, isFalse h2 =>
      isFalse (fun h => h2 ⟨congrArg (·.initiator) h, congrArg (·.me) h, congrArg (·.peer) h⟩)

theorem ite_sessionInfo_eq_fast {α : Sort _} (a b : @SessionInfo (@toTRExecBytes instHasExecBytes)) (t e : α) :
    @ite α (a = b) (@DY.Libsignal.TripleRatchet.instDecidableEqSessionInfo (@toTRExecBytes instHasExecBytes) a b) t e =
    if (@decide (a = b) (decEqSessionInfoFast a b)) = true then t else e := by
  cases decEqSessionInfoFast a b <;> simp [*]

theorem decide_sessionInfo_eq_fast (a b : @SessionInfo (@toTRExecBytes instHasExecBytes)) :
    @decide (a = b) (@DY.Libsignal.TripleRatchet.instDecidableEqSessionInfo (@toTRExecBytes instHasExecBytes) a b) =
    @decide (a = b) (decEqSessionInfoFast a b) := by
  cases decEqSessionInfoFast a b <;> simp [*]

theorem ite_bytes_composed_eq_fast {α : Sort _} (a b : DY.Bytes) (t e : α) :
    @ite α (a = b) (@DY.instDecidableEqBytes DY.Libsignal.Composed.instBytesFunctor_symbolic a b) t e =
    if (@decide (a = b) (decEqBytesFast a b)) = true then t else e := by
  cases decEqBytesFast a b <;> simp [*]

theorem ite_bytes_tr_eq_fast {α : Sort _} (a b : DY.Bytes) (t e : α) :
    @ite α (a = b)
      (@DY.instDecidableEqBytes (@DY.Libsignal.TripleRatchet.HasExecBytes.bytesFunc (@toTRExecBytes instHasExecBytes)) a b) t e =
    if (@decide (a = b) (decEqBytesFast a b)) = true then t else e := by
  cases decEqBytesFast a b <;> simp [*]

theorem setupTrace_r0Comp : setupTrace r0Comp = t4 := by
  rw [← r0_eq_comp]; exact setupTrace_r0_eq

local macro "close_eval" : tactic =>
  `(tactic| (
    try simp (config := { zeta := false }) only [S0_eq_comp, r0_eq_comp, myGhost_eq_comp,
      gamma_comp_eq_cliGamma, gamma_eq_cliGamma, setupTrace_r0Comp]
    try dsimp (config := { zeta := false }) only [r0Comp, S0Comp, myGhostComp, DY.PQKem.instCanPQKemBytes,
      DY.Spqr.spqrRecv, DY.Spqr.spqrEmptyMsg, DY.Spqr.spqrParamsDir?, DY.SymEnc.instCanSymEncBytes,
      List.contains, List.elem, instBEqOfDecidableEq, Option.instBEq]
    try simp (config := { zeta := false }) only [kemDecap_eq_fast, symDec_eq_fast,
      instDecidableEqBytes_composed, instDecidableEqBytes_eq_fast, instDecidableEqBytes_pq,
      decide_nvVec3168_self, decide_nvEk1152_self, decide_nvDk2400_self,
      decide_nvEk1152_nvDk2400, decide_nvDk2400_nvEk1152]))

private theorem x3Rep_ok : preKeyRepTableBool cliGamma (wirePrekeyTag :: pkMsg0.bytes) x3Rep msg0Sig = true := by
  decide +kernel
private theorem x4Rep_ok : preKeyRepTableBool cliGamma (wirePrekeyTag :: pkMsg1.bytes) x4Rep msg1Sig = true := by
  decide +kernel
private theorem msg1_ok : recvRepTableBool cliGamma pkMsg1.inner msg1Term msg1Sig = true := by decide +kernel
private theorem msgReply0_ok : recvRepTableBool cliGamma bodyReply0 msgReply0Term msgReply0Sig = true := by
  decide +kernel
private theorem msg2_ok : recvRepTableBool cliGamma body2 msg2Term msg2Sig = true := by decide +kernel

theorem x3Rep_mem_pre3 : x3Rep ∈ preKeyRepresentationsOn myInterp r0 S0 myGhost (runTrace r0 msPre3)
      (wirePrekeyTag :: pkMsg0.bytes) :=
  preKeyRep_of_tableBool gamma_eq_cliGamma (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) r0_eq_comp)
    (runTrace_take_eq 3 ▸ attackerKnows_of_getMessageSentAt (idx := 25) rfl)
    (runTrace_take_eq 3 ▸ attackerKnows_of_getMessageSentAt (idx := 26) rfl)
    (runTrace_take_eq 3 ▸ attackerKnows_of_getMessageSentAt (idx := 37) rfl)
    parse_msg0Term (by rw [r0_eq_comp]; decide +kernel) x3Rep_ok

theorem x4Rep_mem_pre4 : x4Rep ∈ preKeyRepresentationsOn myInterp r0 S0 myGhost (runTrace r0 msPre4)
      (wirePrekeyTag :: pkMsg1.bytes) :=
  preKeyRep_of_tableBool gamma_eq_cliGamma (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) r0_eq_comp)
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 25) rfl)
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 26) rfl)
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 44) rfl)
    parse_msg1Term (by rw [r0_eq_comp]; decide +kernel) x4Rep_ok

private theorem parse_pkMsg1_message :
    (parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes)).map (·.message) = some pkMsg1.inner := by
  decide +kernel

theorem msg1Term_mem_pre4 {p : PreKeyFields} (hp : parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes) = some p) :
    msg1Term ∈ recvRepresentationsOn myInterp S0 myGhost (runTrace r0 msPre4) p.message := by
  have hmsg := parse_pkMsg1_message
  rw [hp] at hmsg; have hmsg' : p.message = pkMsg1.inner := Option.some.inj hmsg; rw [hmsg']
  exact recvRep_of_tableBool gamma_eq_cliGamma
    (runTrace_take_eq 4 ▸ attackerKnows_of_getMessageSentAt (idx := 44) rfl) parse_msg1Term msg1_ok

theorem msgReply0Term_mem_pre6 :
    msgReply0Term ∈ recvRepresentationsOn myInterp S0 myGhost (runTrace r0 msPre6) bodyReply0 :=
  recvRep_of_tableBool gamma_eq_cliGamma
    (runTrace_take_eq 6 ▸ attackerKnows_of_getMessageSentAt (idx := 64) rfl) parse_msgReply0Term msgReply0_ok

theorem msg2Term_mem_pre8 : msg2Term ∈ recvRepresentationsOn myInterp S0 myGhost (runTrace r0 msPre8) body2 :=
  recvRep_of_tableBool gamma_eq_cliGamma
    (runTrace_take_eq 10 ▸ attackerKnows_of_getMessageSentAt (idx := 82) rfl) parse_msg2Term msg2_ok

/-! ## `RunMatches`, `EnvMatches`, `MatchesEvents`, and `Explains` Across Prefixes -/

private abbrev BMatch (kb : VisEventKind × HwBytes) (v : VisEntry) : Prop :=
  BytesMatchEntry myInterp r0 S0 myGhost kb.1 kb.2 v (if kb.1 == .send then some (initIdsOf r0) else none)

private def kbSteps : List (List (VisEventKind × HwBytes)) :=
  [(.recv, bundleBlob (publicBundleOf bE_cli)) :: initPieces.map (.rng, ·),
   [(.pt, pt0), (.rng, cSend0.take 32), (.send, wire0)],
   [(.pt, pt1), (.rng, cSend1.take 32), (.send, wire1)],
   [(.recv, wire0), (.rng, rc3Bytes), (.accept, pt0)],
   [(.recv, wire1), (.accept, pt1)],
   [(.pt, ptReply0), (.rng, cSendReply0.take 32), (.send, wireReply0)],
   [(.recv, wireReply0), (.rng, rc6Bytes), (.accept, ptReply0)],
   [(.leak, ckrBytes)],
   [(.leak, cksBytes)],
   [(.pt, pt2), (.rng, cSend2.take 32), (.send, wire2)],
   [(.recv, wire2), (.rng, rc8Bytes), (.accept, pt2)]]

private theorem forall₂_split_list {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List (List α)} {ys : List (List β)},
      xs.map List.length = ys.map List.length →
      List.Forall₂ R xs.flatten ys.flatten → List.Forall₂ (List.Forall₂ R) xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, hf => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    obtain ⟨h1, h2⟩ := forall₂_split_append hlen.1 hf
    exact .cons h1 (forall₂_split_list hlen.2 h2)

private theorem bytesMatch_steps : List.Forall₂ (List.Forall₂ BMatch) kbSteps visSteps := by
  refine forall₂_split_list rfl ?_
  unfold BMatch; rw [r0_eq_comp]
  refine forall₂_bytesMatchEntry_of_bool gamma_eq_cliGamma ?_
  generalize h1 : kbSteps.flatten = kbs
  generalize h2 : visSteps.flatten = vs
  dsimp (config := { zeta := false }) only [visSteps, visBetween, move4_dec1,
    decVis, sessionBaseKeys, DY.ExecTrace.getLocalStateAt, sessionHandshakeEvents] at h2
  simp (config := { zeta := false }) only [ite_sessionInfo_eq_fast] at h2
  close_eval; subst h1 h2; decide +kernel

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (k : Nat) (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k]
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ hr, k + 1, hx, hy => forall₂_getElem hr k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem peel_k (k : Nat) (hk : k < 11 := by decide) :
    List.Forall₂ BMatch kbSteps[k] visSteps[k] :=
  forall₂_getElem bytesMatch_steps k hk hk

unseal DY.Bytes in
private theorem encSendEntry_eq_between {tr tr' : ExecTrace} {stateIdx : Nat}
    (h : (match pendingPreKey tr stateIdx, tr.getMessageSentAt 25, tr.getMessageSentAt 26 with
          | some (ek, ct), some ek', some ct' =>
            (beqBareOptFast 256 ek.val ek'.val == some true) &&
            (beqBareOptFast 256 ct.val ct'.val == some true)
          | _, _, _ => false) = true) :
    encSendBetween tr tr' (some (25, 26)) = encSendEntry tr tr' stateIdx true := by
  unfold encSendEntry encSendBetween; cases lastSent tr tr' with | none => rfl | some _ =>
  dsimp only [↓reduceIte]
  rcases hp : pendingPreKey tr stateIdx with _ | ⟨⟨ek, ct⟩⟩ <;> rw [hp] at h; · cases h
  rcases hek : tr.getMessageSentAt 25 with _ | ek' <;> rw [hek] at h; · cases h
  rcases hct : tr.getMessageSentAt 26 with _ | ct' <;> rw [hct] at h; · cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [Subtype.ext (beqBareOptFast_true 256 _ _ h.1), Subtype.ext (beqBareOptFast_true 256 _ _ h.2)]

private theorem encSendEntry_eq_between_none {tr tr' : ExecTrace} {stateIdx : Nat}
    (h : pendingPreKey tr stateIdx = none) :
    encSendBetween tr tr' none = encSendEntry tr tr' stateIdx false := by
  unfold encSendEntry encSendBetween; rw [h]; cases lastSent tr tr' <;> rfl

local macro "close_pending" : tactic =>
  `(tactic| (
    dsimp (config := { zeta := false }) only [pendingPreKey, DY.ExecTrace.getLocalStateAt,
      sessionHandshakeEvents, sessionHasDecrypted] at *
    simp (config := { zeta := false }) only [ite_sessionInfo_eq_fast, decide_sessionInfo_eq_fast] at *))

private theorem stepView_direct {s : Step} {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)} {w : Bool}
    (hnext : s.next tr = tr') (hok : s.ok tr = true)
    (hnotenc : ∀ a b c d, s ≠ .messageEncrypt a b c d := by intro _ _ _ _ h; cases h)
    (hnotabort : ∀ a b, s ≠ .messageEncryptAbort a b := by intro _ _ h; cases h) :
    visBetween s tr tr' wrap w = stepView s tr w := by
  cases s with
  | messageEncrypt a b c d => exact (hnotenc a b c d rfl).elim
  | messageEncryptAbort a b => exact (hnotabort a b rfl).elim
  | _ => unfold stepView visBetween; rw [hnext, hok]; rfl

unseal DY.Bytes in
private theorem stepView_enc_wrap {me : Participant} {stH len pqIdx : Nat} {tr tr' : ExecTrace} {ev : RunEvent}
    (hnext : (Step.messageEncrypt me stH len pqIdx).next tr = tr')
    (hok : (Step.messageEncrypt me stH len pqIdx).ok tr = true) (hwr : runWrapped ev = true := by decide +kernel)
    (hp : (match pendingPreKey tr stH, tr.getMessageSentAt 25, tr.getMessageSentAt 26 with
      | some (ek, ct), some ek', some ct' =>
        (beqBareOptFast 256 ek.val ek'.val == some true) && (beqBareOptFast 256 ct.val ct'.val == some true)
      | _, _, _ => false) = true) :
    visBetween (.messageEncrypt me stH len pqIdx) tr tr' (some (25, 26)) false =
      stepView (.messageEncrypt me stH len pqIdx) tr (runWrapped ev) := by
  unfold stepView visBetween; rw [hnext, hok, hwr]; simp only [↓reduceIte, encSendEntry_eq_between hp]

private theorem stepView_enc_none {me : Participant} {stH len pqIdx : Nat} {tr tr' : ExecTrace} {ev : RunEvent}
    (hnext : (Step.messageEncrypt me stH len pqIdx).next tr = tr')
    (hok : (Step.messageEncrypt me stH len pqIdx).ok tr = true) (hwr : runWrapped ev = false := by decide +kernel)
    (hp : pendingPreKey tr stH = none) :
    visBetween (.messageEncrypt me stH len pqIdx) tr tr' none false =
      stepView (.messageEncrypt me stH len pqIdx) tr (runWrapped ev) := by
  unfold stepView visBetween; rw [hnext, hok, hwr]; simp only [↓reduceIte, encSendEntry_eq_between_none hp]

private theorem runMatches_0 : RunMatches myInterp r0 S0 myGhost t4 move0_init runEv0
      (visBetween move0_init t4 t5 none false) := by
  refine ⟨rfl, rfl, trivial, rfl, move0_ok, ⟨_, rfl⟩, stepView_direct move0_next move0_ok, ?_⟩
  have hb0 : List.Forall₂ BMatch ((.recv, bundleBlob (publicBundleOf bE_cli)) :: initPieces.map (.rng, ·))
      (visBetween move0_init t4 t5 none false) := peel_k 0
  dsimp only [visBetween, move0_init, DY.Libsignal.Composed.Refinement.aliceVis, List.cons_append] at hb0 ⊢
  obtain ⟨h_inp, h_drs⟩ := List.forall₂_cons.mp hb0
  refine ⟨_, _, [], congrArg (_ :: ·) (List.append_nil _).symm, runEv0_input ▸ h_inp,
    ⟨initPieces, by decide, by rw [show initPieces.flatten = runEv0.coins by decide +kernel],
      (List.forall₂_map_left_iff (R := BMatch) (f := (VisEventKind.rng, ·))).mp h_drs⟩,
    rfl, trivial, fun _ _ => trivial⟩

private theorem runMatches_enc {tr : ExecTrace} {me : Participant} {stH len pqIdx : Nat} {ev : RunEvent}
    {vis : List VisEntry} {peer : CryptoVerification.SignalSession.Address} {out : HwBytes}
    (hok : (Step.messageEncrypt me stH len pqIdx).ok tr = true)
    (hsv : vis = stepView (.messageEncrypt me stH len pqIdx) tr (runWrapped ev))
    (hpeel : List.Forall₂ BMatch [(.pt, ev.input), (.rng, ev.coins.take 32), (.send, out)] vis)
    (hp : ev.party = me := by rfl) (hcmd : ev.cmd = .send peer := by rfl)
    (hexit : ev.exit = some (0, out) := by rfl) (hco : ev.coins.take 32 ≠ [] := by decide)
    (hlay : vis.head?.map (·.layout) = some .single := by decide +kernel) :
    RunMatches myInterp r0 S0 myGhost tr (.messageEncrypt me stH len pqIdx) ev vis (some (initIdsOf r0)) := by
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial, hok, ⟨out, hexit⟩, hsv, ?_⟩
  rcases hpeel with _ | ⟨h_inp, _ | ⟨h_rng, _ | ⟨h_out, ⟨⟩⟩⟩⟩
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hlay
  refine ⟨_, [_], [_], rfl, by unfold inputKind; rw [hcmd]; exact h_inp,
    ⟨[ev.coins.take 32], by simp [hco], by simpa using List.take_prefix 32 ev.coins, .cons h_rng .nil⟩,
    by unfold OutputsMatch; rw [hexit, hcmd]; exact ⟨_, rfl, h_out⟩,
    by unfold ReadsFaithfully; rw [hlay]; trivial, fun _ _ => trivial⟩

unseal DY.Bytes in
private theorem runMatches_1 : RunMatches myInterp r0 S0 myGhost t5 move1_enc0 runEv1
      (visBetween move1_enc0 t5 t6 (some (25, 26)) false) (some (initIdsOf r0)) :=
  runMatches_enc move1_ok (stepView_enc_wrap move1_next move1_ok (hp := by
    generalize h1 : pendingPreKey t5 30 = ppk; close_pending; subst h1; decide +kernel)) (peel_k 1)

unseal DY.Bytes in
private theorem runMatches_2 : RunMatches myInterp r0 S0 myGhost t6 move2_enc1 runEv2
      (visBetween move2_enc1 t6 t7 (some (25, 26)) false) (some (initIdsOf r0)) :=
  runMatches_enc move2_ok (stepView_enc_wrap move2_next move2_ok (hp := by
    generalize h1 : pendingPreKey t6 36 = ppk; close_pending; subst h1; decide +kernel)) (peel_k 2)

private theorem runMatches_3 : RunMatches myInterp r0 S0 myGhost t7 move3_bobStart runEv3
      (visBetween move3_bobStart t7 t8 none false) (some (initIdsOf r0)) := by
  refine ⟨rfl, rfl, trivial, rfl, move3_ok, ⟨_, rfl⟩, stepView_direct move3_next move3_ok, ?_⟩
  have hb3 : List.Forall₂ BMatch [(.recv, wire0), (.rng, rc3Bytes), (.accept, pt0)]
      (visBetween move3_bobStart t7 t8 none false) := peel_k 3
  dsimp only [visBetween, move3_bobStart, DY.Libsignal.Composed.Refinement.bobVis,
    DY.Libsignal.Composed.Refinement.bobOpkPk, DY.Libsignal.Composed.Refinement.received,
    newRandoms, newIndices, receivedPlaintext, exposures, List.map, List.append] at hb3 ⊢
  rcases hb3 with _ | ⟨h_inp, _ | ⟨h_rng, _ | ⟨h_out, ⟨⟩⟩⟩⟩
  refine ⟨_, [_], [_], rfl, h_inp,
    ⟨[rc3Bytes], by decide, by rw [show [rc3Bytes].flatten = runEv3.coins by decide +kernel], .cons h_rng .nil⟩,
    ⟨_, rfl, h_out⟩, ?_, fun _ _ ⟨_, hmem, _⟩ => by rw [show bobDoneBaseKeys t7 = [] from rfl] at hmem; cases hmem⟩
  change x3Rep ∈ preKeyRepresentationsOn myInterp r0 S0 myGhost t7 (wirePrekeyTag :: pkMsg0.bytes)
  rw [← show runTrace r0 msPre3 = t7 from runTrace_take_eq 3]; exact x3Rep_mem_pre3

private theorem mem_bobDoneBaseKeys_of_sessionBaseKeys {ek : DY.Bytes}
    (hek : ek ∈ sessionBaseKeys t8 53) : ek ∈ bobDoneBaseKeys t8 := by
  have hall : (List.range t8.length).all (fun i =>
    match t8.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | some (.HandshakeSession _ d) => decide (d < t8.length)
    | none => true) = true := by decide +kernel
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt sessionHandshakeEvents at hek
  cases ht : (t8.at? 53 : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState))) with
  | none => rw [ht] at hek; cases hek
  | some e =>
    rw [ht, Option.map_some] at hek; dsimp only at hek
    obtain ⟨pqev, hpq_mem, hbd⟩ := List.mem_filterMap.mp hek
    obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp hpq_mem
    have hd := List.all_eq_true.mp hall i hi
    cases hce : t8.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | none => rw [hce] at hfi; cases hfi
    | some ev =>
      rcases ev with ⟨s, d⟩; rw [hce] at hfi hd; dsimp only at hfi hd
      by_cases hs : s = e.st.state.sessionInfo e.st.participant
      · simp only [hs, ↓reduceIte] at hfi
        exact List.mem_filterMap.mpr ⟨d, List.mem_range.mpr (of_decide_eq_true hd),
          by rw [hfi]; cases pqev <;> exact hbd⟩
      · simp only [hs, ↓reduceIte] at hfi; cases hfi

private theorem runMatches_4 : RunMatches myInterp r0 S0 myGhost t8 move4_dec1 runEv4
      (visBetween move4_dec1 t8 t9 none true) (some (initIdsOf r0)) := by
  refine ⟨rfl, rfl, trivial, trivial, move4_ok, ⟨_, rfl⟩, stepView_direct move4_next move4_ok, ?_⟩
  have hb4 : List.Forall₂ BMatch [(.recv, wire1), (.accept, pt1)]
      (visBetween move4_dec1 t8 t9 none true) := peel_k 4
  dsimp only [visBetween, move4_dec1, decVis, newRandoms, newIndices, receivedPlaintext, exposures,
    List.map, List.append] at hb4 ⊢
  rcases hb4 with _ | ⟨h_inp, _ | ⟨h_out, ⟨⟩⟩⟩
  refine ⟨_, [], [_], rfl, h_inp, ⟨[], by simp, List.nil_prefix, List.Forall₂.nil⟩, ⟨_, rfl, h_out⟩, ?_, ?_⟩
  · intro p hp
    change msg1Term ∈ recvRepresentationsOn myInterp S0 myGhost t8 p.message
    rw [← show runTrace r0 msPre4 = t8 from runTrace_take_eq 4]; exact msg1Term_mem_pre4 hp
  · intro p hp
    obtain ⟨_, ⟨_, p', _, hp', _, _, ⟨ek, hek, hkey⟩, _⟩⟩ := h_inp
    change parsePreKeyWire wire1 = some p at hp; rw [hp] at hp'; cases hp'
    exact ⟨ek, mem_bobDoneBaseKeys_of_sessionBaseKeys hek, hkey.symm⟩

unseal DY.Bytes in
private theorem runMatches_5 : RunMatches myInterp r0 S0 myGhost t9 move5_encReply0 runEv5
      (visBetween move5_encReply0 t9 t10 none false) (some (initIdsOf r0)) :=
  runMatches_enc move5_ok (stepView_enc_none move5_next move5_ok (hp := by
    generalize h1 : pendingPreKey t9 _ = ppk; close_pending; subst h1; decide +kernel)) (peel_k 5)

private theorem runMatches_dec_whisper {tr tr' : ExecTrace} {me : Participant} {stH mH pqI : Nat}
    {spqrI : UInt32} {ev : RunEvent} {peer : CryptoVerification.SignalSession.Address}
    {rc body pt : HwBytes} {t : DY.Bytes}
    (hnext : (Step.messageDecrypt me stH mH pqI spqrI).next tr = tr')
    (hok : (Step.messageDecrypt me stH mH pqI spqrI).ok tr = true)
    (hin : ev.input = CryptoVerification.E2E.wireWhisper :: body)
    (hpeel : List.Forall₂ BMatch [(.recv, ev.input), (.rng, rc), (.accept, pt)]
      (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false))
    (hrep : t ∈ recvRepresentationsOn myInterp S0 myGhost tr body)
    (hp : ev.party = me := by rfl) (hcmd : ev.cmd = .recv peer := by rfl)
    (hexit : ev.exit = some (0, pt) := by rfl) (hwr : runWrapped ev = false := by decide +kernel)
    (hco_ne : rc ≠ [] := by decide)
    (hco : [rc].flatten = ev.coins := by decide +kernel)
    (hlay : (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false).head?.map (·.layout) =
      some .whisper := by decide +kernel)
    (hterms : (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false).head?.map (·.terms) =
      some [t] := by rfl) :
    RunMatches myInterp r0 S0 myGhost tr (.messageDecrypt me stH mH pqI spqrI) ev
      (visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false) (some (initIdsOf r0)) := by
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial, hok, ⟨pt, hexit⟩,
    by rw [hwr]; exact stepView_direct hnext hok, ?_⟩
  generalize hv : visBetween (.messageDecrypt me stH mH pqI spqrI) tr tr' none false = vs at hpeel hlay hterms ⊢
  rcases hpeel with _ | ⟨h_inp, _ | ⟨h_rng, _ | ⟨h_out, ⟨⟩⟩⟩⟩
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hlay hterms
  refine ⟨_, [_], [_], rfl, by unfold inputKind; rw [hcmd]; exact h_inp,
    ⟨[rc], by simp [hco_ne], by rw [hco], .cons h_rng .nil⟩,
    by unfold OutputsMatch; rw [hexit, hcmd]; exact ⟨_, rfl, h_out⟩,
    by unfold ReadsFaithfully; rw [hlay, hterms, hin]; exact hrep,
    by intro p hp'; rw [hin] at hp'; cases hp'⟩

private theorem runMatches_6 : RunMatches myInterp r0 S0 myGhost t10 move6_decReply0 runEv6
      (visBetween move6_decReply0 t10 t11 none false) (some (initIdsOf r0)) :=
  runMatches_dec_whisper move6_next move6_ok SessionCliModel04.wireReply0_eq (peel_k 6)
    ((show runTrace r0 msPre6 = t10 from runTrace_take_eq 6) ▸ msgReply0Term_mem_pre6)

private theorem envMatches_leak {tr tr' : ExecTrace} {s : Step} {ev : EnvEvent} {b : HwBytes}
    (hnext : s.next tr = tr') (hok : s.ok tr = true)
    (hpeel : List.Forall₂ BMatch [(.leak, b)] (visBetween s tr tr' none false))
    (hp : ev = .leak "alice" b := by rfl) (hlk : s.IsLeak := by trivial)
    (hcls : s.cls = .env := by rfl)
    (hpty : ∀ p, s.party? = some p → p = "alice" := by intro _ h; exact (Option.some.inj h).symm)
    (hnotenc : ∀ a b c d, s ≠ .messageEncrypt a b c d := by intro _ _ _ _ h; cases h)
    (hnotabort : ∀ a b, s ≠ .messageEncryptAbort a b := by intro _ _ h; cases h) :
    EnvMatches myInterp r0 S0 myGhost tr s ev (visBetween s tr tr' none false) := by
  have hsv := stepView_direct (wrap := none) (w := false) hnext hok hnotenc hnotabort
  generalize visBetween s tr tr' none false = vs at hpeel hsv ⊢
  rcases hpeel with _ | ⟨h_leak, ⟨⟩⟩; subst hp
  exact ⟨hcls, hlk, hpty, hsv, ⟨_, rfl, h_leak⟩⟩

theorem envMatches_7 : EnvMatches myInterp r0 S0 myGhost t11 move7_leakCkr leakEvCkr
      (visBetween move7_leakCkr t11 t12 none false) :=
  envMatches_leak move7_next move7_ok (peel_k 7)

private theorem envMatches_8 : EnvMatches myInterp r0 S0 myGhost t12 move8_leakCks leakEvCks
      (visBetween move8_leakCks t12 t13 none false) :=
  envMatches_leak move8_next move8_ok (peel_k 8)

unseal DY.Bytes in
private theorem runMatches_9 : RunMatches myInterp r0 S0 myGhost t13 move9_enc2 runEv7
      (visBetween move9_enc2 t13 t14 none false) (some (initIdsOf r0)) :=
  runMatches_enc move9_ok (stepView_enc_none move9_next move9_ok (hp := by
    generalize h1 : pendingPreKey t13 _ = ppk; close_pending; subst h1; decide +kernel)) (peel_k 9)

private theorem runMatches_10 : RunMatches myInterp r0 S0 myGhost t14 move10_dec2 runEv8
      (visBetween move10_dec2 t14 t15 none false) (some (initIdsOf r0)) :=
  runMatches_dec_whisper move10_next move10_ok SessionCliModel04.wire2_eq (peel_k 10)
    ((show runTrace r0 msPre8 = t14 from runTrace_take_eq 10) ▸ msg2Term_mem_pre8)

private theorem nextBundleIds_runEv0 : nextBundleIds none runEv0 = some (initIdsOf r0) := by
  have ⟨peer, spk, hcmd⟩ : ∃ peer spk, runEv0.cmd = .init peer spk := ⟨_, _, rfl⟩
  simp only [nextBundleIds, hcmd, runEv0_input, r0_eq_comp, initIdsOf]; decide +kernel

private theorem me_take_aux (j : Nat) (hj : j ≤ 11) : ∀ (m : Nat), m ≤ j →
    MatchesEventsAt myInterp r0 S0 myGhost (if j - m = 0 then none else some (initIdsOf r0))
      (trAt (j - m)) ((msExposed.take j).drop (j - m)) ((evsExposed.take j).drop (j - m))
      ((visSteps.take j).drop (j - m)).flatten
  | 0, _ => by
    simp only [Nat.sub_zero, List.drop_take, Nat.sub_self, List.take_zero, List.flatten_nil]
    exact MatchesEventsAt.nil (fun _ h => nomatch h)
  | m + 1, hm => by
    have ih := me_take_aux j hj m (Nat.le_of_succ_le hm)
    generalize hk : j - (m + 1) = k
    have hlt : k < j := by omega
    rw [show j - m = k + 1 by omega] at ih
    have hd : ∀ {α : Type} (xs : List α) (hlen : j ≤ xs.length),
        (xs.take j).drop k = xs[k]'(by omega) :: (xs.take j).drop (k + 1) := fun xs hlen => by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_take]; omega), List.getElem_take]
    rw [hd msExposed (by change j ≤ 11; omega), hd evsExposed (by change j ≤ 11; omega),
      hd visSteps (by change j ≤ 11; omega), List.flatten_cons]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact matchesEvents_run1 runMatches_0 (nextBundleIds_runEv0.symm ▸ move0_next ▸ ih)
    · exact matchesEvents_run1 runMatches_1 (move1_next ▸ ih)
    · exact matchesEvents_run1 runMatches_2 (move2_next ▸ ih)
    · exact matchesEvents_run1 runMatches_3 (move3_next ▸ ih)
    · exact matchesEvents_run1 runMatches_4 (move4_next ▸ ih)
    · exact matchesEvents_run1 runMatches_5 (move5_next ▸ ih)
    · exact matchesEvents_run1 runMatches_6 (move6_next ▸ ih)
    · exact matchesEvents_env envMatches_7 (move7_next ▸ ih)
    · exact matchesEvents_env envMatches_8 (move8_next ▸ ih)
    · exact matchesEvents_run1 runMatches_9 (move9_next ▸ ih)
    · exact matchesEvents_run1 runMatches_10 (move10_next ▸ ih)
    · omega

theorem matchesEvents_take : ∀ (k : Nat), k ≤ 11 → MatchesEvents myInterp r0 S0 myGhost (setupTrace r0)
      (msExposed.take k) (evsExposed.take k) (visAt k) := by
  intro k hk; rw [setupTrace_r0_eq]
  have h := me_take_aux k hk k (Nat.le_refl k)
  rw [Nat.sub_self] at h
  unfold MatchesEvents visAt; exact h

theorem explains_take (k : Nat) (hk : k ≤ 11) :
    Explains myInterp r0 S0 myGhost (msExposed.take k) (visAt k) (evsExposed.take k) :=
  ⟨myGhost_compat, ghostWF_visAt k, modelRunWF_take k, matchesEvents_take k hk⟩

theorem explains_pre3 : Explains myInterp r0 S0 myGhost msPre3 (visAt 3) evsPre3 := explains_take 3 (by decide)
theorem explains_pre4 : Explains myInterp r0 S0 myGhost msPre4 (visAt 4) evsPre4 := explains_take 4 (by decide)
theorem explains_pre5 : Explains myInterp r0 S0 myGhost msPre5 (visAt 5) evsPre5 := explains_take 5 (by decide)
theorem explains_pre6 : Explains myInterp r0 S0 myGhost msPre6 (visAt 6) evsPre6 := explains_take 6 (by decide)
theorem explains_honest : Explains myInterp r0 S0 myGhost msHonest (visAt 7) evsHonest := explains_take 7 (by decide)
theorem explains_pre8 : Explains myInterp r0 S0 myGhost msPre8 (visAt 10) evsPre8 := explains_take 10 (by decide)
theorem explains_exposed : Explains myInterp r0 S0 myGhost msExposed (visAt 11) evsExposed :=
  explains_take 11 (by decide)

end Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps
