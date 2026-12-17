/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp

/-!
# Shared Composed-Model `Preserves` Kits

Bundles trace-append preservation hooks (`NonSetupAppendPres`, `QuietAppendPres`,
`SessionAppendPres`, `Recv32Pres`, `NonSetupTRPres`, `NonDonePres`) on top of
`CompStepWP` and `CompStep` so that `composed_reachable_induction` and per-step
preservation proofs across `UA`, `COMPOSED`, and `CREF` share protocol unfoldings.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.Compress.CompPres

open scoped _root_.DY.Libsignal.Composed
open _root_.DY (Participant Bytes ExecTrace Traceful)
open _root_.DY.Libsignal.PQXDH (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles
  PreKeyMsgHandles getKey registerIdentity registerCorruptIdentity genSignedPrekey genPQPrekey
  genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK breakDH breakKEM
  invertDH invertKEM)
open _root_.DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo KeyDir KeyComponent
  ensureReceiverChain logSkippedKeys logMessageKeyAndStore messageEncrypt messageEncryptAbort
  messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped)
open _root_.DY.Libsignal.Composed (ComposedEvent reachability aliceStart bobStart)
open _root_.DY.Libsignal.Composed.Refinement (Move setupAct)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE Preserves
  composed_reachable_induction)
open Symbolic.Proofs.DyWP.CompStepWP (preserves_messageEncryptAbort preserves_compromiseIK
  preserves_compromiseSPK preserves_compromisePQSPK preserves_compromiseOPK preserves_breakDH
  preserves_breakKEM preserves_invertDH preserves_invertKEM preserves_registerIdentity
  preserves_registerCorruptIdentity preserves_genSignedPrekey preserves_genPQPrekey
  preserves_genOneTimePrekey preserves_messageEncrypt preserves_messageDecrypt
  preserves_messageDecryptSkipped preserves_exposeKey preserves_exposeSpqr
  preserves_exposeSkipped)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (step_aliceStart step_bobStart step_genSignedPrekey
  step_genPQPrekey step_genOneTimePrekey step_messageEncrypt step_messageDecrypt
  step_messageDecryptSkipped step_decryptTail step_exposeKey step_exposeSpqr step_exposeSkipped)

/-! ## Generic `Preserves` Combinators -/

theorem preserves_getKey {P : ExecTrace → Prop} (p : Participant) (idx : Nat) (k : KeyKind) :
    Preserves P (getKey p idx k) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_getKey p idx k

theorem preserves_sendMessage {P : ExecTrace → Prop} {m : Bytes}
    (h : ∀ {tr}, P tr → P (tr.append (NetE m))) :
    Preserves P (_root_.DY.Network.sendMessage m) := fun _ hP => by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.CompRun.run_sendMessage_snd]; exact h hP

theorem preserves_genRand {P : ExecTrace → Prop} {n : Nat}
    (h : ∀ {tr}, P tr → P (tr.append (RndE n))) :
    Preserves P (_root_.DY.Random.genRand n) := fun _ hP => by
  simp only [_root_.DY.Random.genRand_eq_1, _root_.DY.appendEntry_eq_1,
    _root_.DY.Traceful.run_bind, _root_.DY.Traceful.run_mk, _root_.DY.Traceful.run_pure]
  exact h hP

theorem preserves_logEvent_pq {P : ExecTrace → Prop} {ev : PQXDHEvent}
    (h : ∀ {tr}, P tr → P (tr.append (PQEvE ev))) :
    Preserves P (_root_.DY.ProtocolEvent.logEvent ev) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_pq (fun _ => h)

theorem preserves_storeLocalState_pq {P : ExecTrace → Prop} {p : Participant} {st : PQXDHState}
    (h : ∀ {tr}, P tr → P (tr.append (PQStE p st))) :
    Preserves P (_root_.DY.PersistentLocalState.storeLocalState p st) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_storeLocalState_pq (fun _ => h)

/-! ## Shared Session Action Cores -/

private theorem preserves_aliceStart_core {P : ExecTrace → Prop}
    (net : ∀ {tr} m, P tr → P (tr.append (NetE m)))
    (rnd : ∀ {tr} n, P tr → P (tr.append (RndE n)))
    (pqEv : ∀ {tr} ev, (match ev with | .SignedPrekeyPublished .. => False | _ => True) →
      P tr → P (tr.append (PQEvE ev)))
    (trEv : ∀ {tr} ev,
      (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
      P tr → P (tr.append (TREvE ev)))
    (a b : Participant) (idIdx regB : Nat) (bh : BundleHandles)
    (cEv : ∀ {tr} s d, s.me = a → P tr → P (tr.append (CEvE (.HandshakeSession s d))))
    (trSt : ∀ {tr} (st : TRState), st.initiator = true → P tr → P (tr.append (TRStE a st))) :
    Preserves P (aliceStart a b idIdx regB bh) := fun _ hP =>
  step_aliceStart a b idIdx regB bh hP (rnd 32 hP)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      trSt _ rfl (cEv _ _ rfl (trEv _ (by intros; rintro ⟨⟩)
        (pqEv _ trivial (net _ (net _ (rnd 32 (rnd 32 (rnd 32 hP))))))))

private theorem preserves_bobStart_core {P : ExecTrace → Prop}
    (net : ∀ {tr} m, P tr → P (tr.append (NetE m)))
    (rnd32 : ∀ {tr}, P tr → P (tr.append (RndE 32)))
    (pqEv : ∀ {tr} ev, (match ev with | .SignedPrekeyPublished .. => False | _ => True) →
      P tr → P (tr.append (PQEvE ev)))
    (trNonRecv : ∀ {tr} ev,
      (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
      P tr → P (tr.append (TREvE ev)))
    (b a : Participant) (kh : BobKeyHandles) (regA : Nat) (mh : PreKeyMsgHandles)
    (pqIdx : Nat) (spqrIdx : UInt32)
    (cEv : ∀ {tr} s d, s.me = b → P tr → P (tr.append (CEvE (.HandshakeSession s d))))
    (trRecv : ∀ {tr} s seed salt n rIdx par, s.me = b → s.initiator = false →
      P tr → P (tr.append (TREvE (.MessageKey s .receiver seed salt n rIdx par))))
    (trSt : ∀ {tr} (st : TRState), st.initiator = false → P tr → P (tr.append (TRStE b st))) :
    Preserves P (bobStart b a kh regA mh pqIdx spqrIdx) := fun _ hP =>
  step_bobStart b a kh regA mh pqIdx spqrIdx hP (rnd32 hP)
    (fun _ _ _ _ _ => net _ (rnd32 hP))
    (fun _ _ _ _ _ _ _ => pqEv _ trivial (net _ (rnd32 hP)))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ _ hP4 _ =>
      step_decryptTail (P := P) b _ _ _ _ _ _ _ _ _ hcons
        (cEv _ _ rfl (trNonRecv _ (by intros; rintro ⟨⟩)
          (trNonRecv _ (by intros; rintro ⟨⟩) (pqEv _ trivial hP4))))
        (fun _ _ _ _ _ _ hPt => trNonRecv _ (by intros; rintro ⟨⟩) hPt)
        (fun _ _ _ hPs => trSt _ rfl (trRecv _ _ _ _ _ _ rfl rfl
          (trNonRecv _ (by intros; rintro ⟨⟩) hPs)))

private theorem preserves_messageEncrypt_core {P : ExecTrace → Prop}
    (net : ∀ {tr} m, P tr → P (tr.append (NetE m)))
    (rnd : ∀ {tr} n, P tr → P (tr.append (RndE n)))
    (trNonRecv : ∀ {tr} ev,
      (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
      P tr → P (tr.append (TREvE ev)))
    (me : Participant) (stH coinsLen pqIdx : Nat)
    (trSt : ∀ {tr tr1} (st st' : TRState),
      P tr → (tr.at? stH : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE me st) →
      st'.sessionInfo me = st.sessionInfo me → P tr1 → P (tr1.append (TRStE me st'))) :
    Preserves P (messageEncrypt me stH coinsLen pqIdx) := fun _ hP =>
  step_messageEncrypt me stH coinsLen pqIdx hP
    (fun _ _ _ => net _ (rnd coinsLen (rnd 32 hP)))
    fun st _ hst _ _ _ =>
      net _ (trSt st _ hP hst rfl (trNonRecv _ (by intros; rintro ⟨⟩)
        (trNonRecv _ (by intros; rintro ⟨⟩) (net _ (rnd coinsLen (rnd 32 hP))))))

private theorem preserves_messageDecrypt_core {P : ExecTrace → Prop}
    (net : ∀ {tr} m, P tr → P (tr.append (NetE m)))
    (rnd32 : ∀ {tr}, P tr → P (tr.append (RndE 32)))
    (trNonRecv : ∀ {tr} ev,
      (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
      P tr → P (tr.append (TREvE ev)))
    (me : Participant) (stH msgH pqIdx : Nat) (spqrIdx : UInt32)
    (trRecv : ∀ {tr} s seed salt n rIdx par, s.me = me →
      P tr → P (tr.append (TREvE (.MessageKey s .receiver seed salt n rIdx par))))
    (trSt : ∀ {tr tr1} (st st' : TRState),
      P tr → (tr.at? stH : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE me st) →
      st'.sessionInfo me = st.sessionInfo me → P tr1 → P (tr1.append (TRStE me st'))) :
    Preserves P (messageDecrypt me stH msgH pqIdx spqrIdx) := fun _ hP =>
  step_messageDecrypt me stH msgH pqIdx spqrIdx hP (rnd32 hP)
    (fun _ _ _ _ _ ht _ => ht.elim (fun h => h ▸ net _ hP) (fun h => h ▸ net _ (rnd32 hP)))
    (fun st _ _ _ _ _ _ _ _ _ hst _ _ _ _ hcons _ _ _ _ =>
      step_decryptTail (P := P) me stH st _ _ _ _ _ _ _ hcons (net _ hP)
        (fun _ _ _ _ _ _ hPt => trNonRecv _ (by intros; rintro ⟨⟩) hPt)
        (fun _ _ _ hPs => trSt st _ hP hst rfl (trRecv _ _ _ _ _ _ rfl
          (trNonRecv _ (by intros; rintro ⟨⟩) hPs))))
    (fun st0 _ _ _ _ _ _ _ _ hst0 _ _ _ _ _ hcons _ _ _ _ =>
      step_decryptTail (P := P) me stH _ _ _ _ _ _ _ _ hcons
        (trNonRecv _ (by intros; rintro ⟨⟩) (trNonRecv _ (by intros; rintro ⟨⟩)
          (net _ (rnd32 hP))))
        (fun _ _ _ _ _ _ hPt => trNonRecv _ (by intros; rintro ⟨⟩) hPt)
        (fun _ _ _ hPs => trSt st0 _ hP hst0 rfl (trRecv _ _ _ _ _ _ rfl
          (trNonRecv _ (by intros; rintro ⟨⟩) hPs))))

private theorem preserves_messageDecryptSkipped_core {P : ExecTrace → Prop}
    (net : ∀ {tr} m, P tr → P (tr.append (NetE m)))
    (trNonRecv : ∀ {tr} ev,
      (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
      P tr → P (tr.append (TREvE ev)))
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrIdx : UInt32)
    (trRecv : ∀ {tr} s seed salt n rIdx par, s.me = me →
      P tr → P (tr.append (TREvE (.MessageKey s .receiver seed salt n rIdx par))))
    (trSt : ∀ {tr tr1} (st st' : TRState),
      P tr → (tr.at? stH : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE me st) →
      st'.sessionInfo me = st.sessionInfo me → P tr1 → P (tr1.append (TRStE me st'))) :
    Preserves P (messageDecryptSkipped me stH msgH evH pqIdx spqrIdx) := fun _ hP =>
  step_messageDecryptSkipped me stH msgH evH pqIdx spqrIdx hP
    (fun _ _ _ _ _ => net _ hP)
    fun st _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ hs _ _ _ _ _ _ _ =>
      trSt st _ hP hst rfl (trRecv _ _ _ _ _ _ (by rw [hs]; rfl)
        (trNonRecv _ (by intros; rintro ⟨⟩) (trNonRecv _ (by intros; rintro ⟨⟩) (net _ hP))))

/-! ## Non-Setup & Quiet Action Preservation (`NonSetupAppendPres`, `QuietAppendPres`) -/

/-- Preservation hooks for the 13 non-setup, non-session actions of `DY.Libsignal.Composed`. -/
structure NonSetupAppendPres (P : ExecTrace → Prop) : Prop where
  net : ∀ {tr} (m : Bytes), P tr → P (tr.append (NetE m))
  rnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n))
  pqEv : ∀ {tr} (ev : PQXDHEvent),
    (match ev with | .SignedPrekeyPublished .. => False | _ => True) →
    P tr → P (tr.append (PQEvE ev))
  trExpose : ∀ {tr} (ev : TREvent),
    (match ev with
     | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs ..
     | .ExposedCKr .. | .ExposedMK .. | .ExposedSpqr .. => True
     | _ => False) → P tr → P (tr.append (TREvE ev))

namespace NonSetupAppendPres

variable {P : ExecTrace → Prop}

theorem sendMessage (hq : NonSetupAppendPres P) (m : Bytes) :
    Preserves P (_root_.DY.Network.sendMessage m) := preserves_sendMessage (hq.net m)
theorem genRand (hq : NonSetupAppendPres P) (n : Nat) :
    Preserves P (_root_.DY.Random.genRand n) := preserves_genRand (hq.rnd n)
theorem messageEncryptAbort (hq : NonSetupAppendPres P) (me : Participant) (stH : Nat) :
    Preserves P (messageEncryptAbort me stH) :=
  preserves_messageEncryptAbort (fun _ => hq.rnd) me stH
theorem exposeKey (hq : NonSetupAppendPres P) (me : Participant) (stH : Nat) (k : KeyComponent) :
    Preserves P (exposeKey me stH k) := fun _ hP =>
  step_exposeKey me stH k hP
    (fun _ _ => hq.net _ (hq.trExpose _ trivial hP))
    (fun _ _ => hq.net _ (hq.trExpose _ trivial hP))
    (fun _ _ => hq.net _ (hq.trExpose _ trivial hP))
    (fun _ _ _ _ _ => hq.net _ (hq.trExpose _ trivial hP))
theorem exposeSpqr (hq : NonSetupAppendPres P) (me : Participant) (stH : Nat) :
    Preserves P (exposeSpqr me stH) := fun _ hP =>
  step_exposeSpqr me stH hP fun _ _ => hq.net _ (hq.trExpose _ trivial hP)
theorem exposeSkipped (hq : NonSetupAppendPres P) (evH : Nat) :
    Preserves P (exposeSkipped evH) := fun _ hP =>
  step_exposeSkipped evH hP fun _ _ _ _ _ _ _ => hq.net _ (hq.trExpose _ trivial hP)
theorem compromiseIK (hq : NonSetupAppendPres P) (p : Participant) (idx : Nat) :
    Preserves P (compromiseIK p idx) :=
  preserves_compromiseIK (fun _ => hq.net) (fun _ _ _ => hq.pqEv _ trivial) p idx
theorem compromiseSPK (hq : NonSetupAppendPres P) (p : Participant) (idx : Nat) :
    Preserves P (compromiseSPK p idx) :=
  preserves_compromiseSPK (fun _ => hq.net) (fun _ _ _ => hq.pqEv _ trivial) p idx
theorem compromisePQSPK (hq : NonSetupAppendPres P) (p : Participant) (idx : Nat) :
    Preserves P (compromisePQSPK p idx) :=
  preserves_compromisePQSPK (fun _ => hq.net) (fun _ _ _ => hq.pqEv _ trivial) p idx
theorem compromiseOPK (hq : NonSetupAppendPres P) (b : Participant) (idx : Nat) :
    Preserves P (compromiseOPK b idx) :=
  preserves_compromiseOPK (fun _ => hq.net) (fun _ _ _ => hq.pqEv _ trivial) b idx
theorem breakDH (hq : NonSetupAppendPres P) : Preserves P _root_.DY.Libsignal.PQXDH.breakDH :=
  preserves_breakDH (fun _ => hq.pqEv _ trivial)
theorem breakKEM (hq : NonSetupAppendPres P) : Preserves P _root_.DY.Libsignal.PQXDH.breakKEM :=
  preserves_breakKEM (fun _ => hq.pqEv _ trivial)
theorem invertDH (hq : NonSetupAppendPres P) (pkIdx : Nat) : Preserves P (invertDH pkIdx) :=
  preserves_invertDH (fun _ => hq.net) pkIdx
theorem invertKEM (hq : NonSetupAppendPres P) (pkIdx : Nat) : Preserves P (invertKEM pkIdx) :=
  preserves_invertKEM (fun _ => hq.net) pkIdx

end NonSetupAppendPres

/-- Preservation hooks for the 18 non-session actions of `DY.Libsignal.Composed`. -/
structure QuietAppendPres (P : ExecTrace → Prop) : Prop extends NonSetupAppendPres P where
  pqSpk : ∀ {tr} (b : Participant) (pk : Bytes),
    P tr → P (tr.append (PQEvE (.SignedPrekeyPublished b pk)))
  pqSt : ∀ {tr} (p : Participant) (st : PQXDHState), P tr → P (tr.append (PQStE p st))

namespace QuietAppendPres

variable {P : ExecTrace → Prop}

theorem registerIdentity (hq : QuietAppendPres P) (p : Participant) :
    Preserves P (registerIdentity p) :=
  preserves_registerIdentity (fun _ => hq.net) (fun _ => hq.rnd)
    (fun _ _ _ _ => hq.pqEv _ trivial) (fun _ p _ => hq.pqSt p _) p
theorem registerCorruptIdentity (hq : QuietAppendPres P) (p : Participant) (skIdx : Nat) :
    Preserves P (registerCorruptIdentity p skIdx) :=
  preserves_registerCorruptIdentity
    (fun _ _ _ _ => hq.pqEv _ trivial) (fun _ _ _ => hq.pqEv _ trivial) p skIdx
theorem genSignedPrekey (hq : QuietAppendPres P) (b : Participant) (idx : Nat) :
    Preserves P (genSignedPrekey b idx) :=
  preserves_genSignedPrekey (fun _ => hq.net) (fun _ => hq.rnd)
    (fun _ => hq.pqSpk) (fun _ b _ => hq.pqSt b _) b idx
theorem genPQPrekey (hq : QuietAppendPres P) (b : Participant) (idx : Nat) :
    Preserves P (genPQPrekey b idx) :=
  preserves_genPQPrekey (fun _ => hq.net) (fun _ => hq.rnd)
    (fun _ _ _ => hq.pqEv _ trivial) (fun _ b _ => hq.pqSt b _) b idx
theorem genOneTimePrekey (hq : QuietAppendPres P) (b : Participant) :
    Preserves P (genOneTimePrekey b) :=
  preserves_genOneTimePrekey (fun _ => hq.net) (fun _ => hq.rnd)
    (fun _ _ _ => hq.pqEv _ trivial) (fun _ b _ => hq.pqSt b _) b

/-- Reachability induction requiring only the 5 session transitions plus `QuietAppendPres`. -/
theorem reachable_induction (hNil : P _root_.DY.Trace.nil) (hq : QuietAppendPres P)
    (hAlice : ∀ a b idIdx regB bh, Preserves P (aliceStart a b idIdx regB bh))
    (hBob : ∀ b a kh regA mh pqIdx spqrIdx, Preserves P (bobStart b a kh regA mh pqIdx spqrIdx))
    (hEnc : ∀ me stH cLen pqIdx, Preserves P (messageEncrypt me stH cLen pqIdx))
    (hDec : ∀ me stH msgH pqIdx spqrIdx, Preserves P (messageDecrypt me stH msgH pqIdx spqrIdx))
    (hDecSkip : ∀ me stH msgH evH pqIdx spqrIdx,
      Preserves P (messageDecryptSkipped me stH msgH evH pqIdx spqrIdx))
    {tr : ExecTrace} (hReach : tr.Reachable reachability) : P tr :=
  composed_reachable_induction hNil (fun msg _ _ h => hq.net msg h)
    hq.registerIdentity hq.registerCorruptIdentity
    hq.genSignedPrekey hq.genPQPrekey hq.genOneTimePrekey
    hAlice hBob hEnc hq.messageEncryptAbort hDec hDecSkip
    hq.exposeKey hq.exposeSpqr hq.exposeSkipped
    hq.compromiseIK hq.compromiseSPK hq.compromisePQSPK hq.compromiseOPK
    hq.breakDH hq.breakKEM hq.invertDH hq.invertKEM hReach

end QuietAppendPres

/-! ## Full Session Action Preservation (`SessionAppendPres`) -/

/-- Preservation hooks covering all 23 protocol actions, gated by participant predicates
on `HandshakeSession`, receiver `MessageKey`, and `TRState` stores. -/
structure SessionAppendPres (P : ExecTrace → Prop)
    (allowHs allowRecv allowSt : Participant → Prop) : Prop extends QuietAppendPres P where
  trNonRecv : ∀ {tr} (ev : TREvent),
    (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
    P tr → P (tr.append (TREvE ev))
  trRecv : ∀ {tr} s seed salt n rIdx par,
    allowRecv s.me → P tr → P (tr.append (TREvE (.MessageKey s .receiver seed salt n rIdx par)))
  trSt : ∀ {tr} p st, allowSt p → P tr → P (tr.append (TRStE p st))
  cEv : ∀ {tr} s d, allowHs s.me → P tr → P (tr.append (CEvE (.HandshakeSession s d)))

namespace SessionAppendPres

variable {P : ExecTrace → Prop} {allowHs allowRecv allowSt : Participant → Prop}

theorem mk'
    (net : ∀ {tr} (m : Bytes), P tr → P (tr.append (NetE m)))
    (rnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n)))
    (pqEv : ∀ {tr} (ev : PQXDHEvent), P tr → P (tr.append (PQEvE ev)))
    (pqSt : ∀ {tr} (p : Participant) (st : PQXDHState), P tr → P (tr.append (PQStE p st)))
    (trNonRecv : ∀ {tr} (ev : TREvent),
      (∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par) →
      P tr → P (tr.append (TREvE ev)))
    (trRecv : ∀ {tr} s seed salt n rIdx par,
      allowRecv s.me → P tr → P (tr.append (TREvE (.MessageKey s .receiver seed salt n rIdx par))))
    (trSt : ∀ {tr} p st, allowSt p → P tr → P (tr.append (TRStE p st)))
    (cEv : ∀ {tr} s d, allowHs s.me → P tr → P (tr.append (CEvE (.HandshakeSession s d)))) :
    SessionAppendPres P allowHs allowRecv allowSt :=
  { net, rnd, pqEv := fun ev _ => pqEv ev, pqSpk := fun b pk => pqEv (.SignedPrekeyPublished b pk),
    pqSt, trNonRecv, trRecv, trSt, cEv
    trExpose := fun ev htr => trNonRecv ev fun _ _ _ _ _ _ heq => by subst heq; exact htr }

theorem aliceStart (hs : SessionAppendPres P allowHs allowRecv allowSt)
    (a b : Participant) (idIdx regB : Nat) (bh : BundleHandles)
    (hHs : allowHs a) (hSt : allowSt a) :
    Preserves P (_root_.DY.Libsignal.Composed.aliceStart a b idIdx regB bh) :=
  preserves_aliceStart_core hs.net hs.rnd (@NonSetupAppendPres.pqEv P hs.toNonSetupAppendPres)
    hs.trNonRecv a b idIdx regB bh
    (fun s d hme => hs.cEv s d (hme ▸ hHs)) (fun st _ => hs.trSt a st hSt)

theorem bobStart (hs : SessionAppendPres P allowHs allowRecv allowSt)
    (b a : Participant) (kh : BobKeyHandles) (regA : Nat) (mh : PreKeyMsgHandles)
    (pqIdx : Nat) (spqrIdx : UInt32)
    (hHs : allowHs b) (hRecv : allowRecv b) (hSt : allowSt b) :
    Preserves P (_root_.DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrIdx) :=
  preserves_bobStart_core hs.net (hs.rnd 32) (@NonSetupAppendPres.pqEv P hs.toNonSetupAppendPres)
    hs.trNonRecv b a kh regA mh pqIdx spqrIdx
    (fun s d hme => hs.cEv s d (hme ▸ hHs))
    (fun s seed salt n rIdx par hme _ => hs.trRecv s seed salt n rIdx par (hme ▸ hRecv))
    (fun st _ => hs.trSt b st hSt)

theorem messageEncrypt (hs : SessionAppendPres P allowHs allowRecv allowSt)
    (me : Participant) (stH coinsLen pqIdx : Nat) (hSt : allowSt me) :
    Preserves P (_root_.DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx) :=
  preserves_messageEncrypt_core hs.net hs.rnd hs.trNonRecv me stH coinsLen pqIdx
    (fun _ st' _ _ _ => hs.trSt me st' hSt)

theorem messageDecrypt (hs : SessionAppendPres P allowHs allowRecv allowSt)
    (me : Participant) (stH msgH pqIdx : Nat) (spqrIdx : UInt32)
    (hRecv : allowRecv me) (hSt : allowSt me) :
    Preserves P (_root_.DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrIdx) :=
  preserves_messageDecrypt_core hs.net (hs.rnd 32) hs.trNonRecv me stH msgH pqIdx spqrIdx
    (fun s seed salt n rIdx par hme => hs.trRecv s seed salt n rIdx par (hme ▸ hRecv))
    (fun _ st' _ _ _ => hs.trSt me st' hSt)

theorem messageDecryptSkipped (hs : SessionAppendPres P allowHs allowRecv allowSt)
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrIdx : UInt32)
    (hRecv : allowRecv me) (hSt : allowSt me) :
    Preserves P
      (_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrIdx) :=
  preserves_messageDecryptSkipped_core hs.net hs.trNonRecv me stH msgH evH pqIdx spqrIdx
    (fun s seed salt n rIdx par hme => hs.trRecv s seed salt n rIdx par (hme ▸ hRecv))
    (fun _ st' _ _ _ => hs.trSt me st' hSt)

end SessionAppendPres

/-! ## Receive-Step 32-Byte Randomness & `TRState` Preservation (`Recv32Pres`, `NonSetupTRPres`) -/

/-- Preservation hooks for receive actions (`bobStart`, `messageDecrypt`, `messageDecryptSkipped`)
which only draw 32-byte randomness and preserve a `TRState` session-info predicate `Q`. -/
structure Recv32Pres (P : ExecTrace → Prop) (Q : Participant → SessionInfo → Prop) : Prop where
  net : ∀ {tr} (m : Bytes), P tr → P (tr.append (NetE m))
  rnd32 : ∀ {tr}, P tr → P (tr.append (RndE 32))
  pqEv : ∀ {tr} (ev : PQXDHEvent),
    (match ev with | .SignedPrekeyPublished .. => False | _ => True) →
    P tr → P (tr.append (PQEvE ev))
  trEv : ∀ {tr} (ev : TREvent), P tr → P (tr.append (TREvE ev))
  cEv : ∀ {tr} (ev : ComposedEvent), P tr → P (tr.append (CEvE ev))
  trSt : ∀ {tr} (p : Participant) (st : TRState), Q p (st.sessionInfo p) →
    P tr → P (tr.append (TRStE p st))
  fromTrace : ∀ {tr} (i : Nat) (p : Participant) (st : TRState),
    P tr → (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE p st) →
    Q p (st.sessionInfo p)

namespace Recv32Pres

variable {P : ExecTrace → Prop} {Q : Participant → SessionInfo → Prop}

theorem bobStart (h : Recv32Pres P Q) (b a : Participant) (kh : BobKeyHandles) (regA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrIdx : UInt32)
    (hQ : ∀ st : TRState, st.initiator = false → Q b (st.sessionInfo b)) :
    Preserves P (_root_.DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrIdx) :=
  preserves_bobStart_core h.net (fun {_} => h.rnd32) (@Recv32Pres.pqEv P Q h)
    (fun ev _ => h.trEv ev) b a kh regA mh pqIdx spqrIdx
    (fun s d _ => h.cEv (.HandshakeSession s d))
    (fun _ _ _ _ _ _ _ _ => h.trEv _)
    (fun st hinit => h.trSt b st (hQ st hinit))

theorem messageDecrypt (h : Recv32Pres P Q) (me : Participant) (stH msgH pqIdx : Nat)
    (spqrIdx : UInt32) :
    Preserves P (_root_.DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrIdx) :=
  preserves_messageDecrypt_core h.net (fun {_} => h.rnd32) (fun ev _ => h.trEv ev)
    me stH msgH pqIdx spqrIdx (fun _ _ _ _ _ _ _ => h.trEv _)
    (fun st st' hP hst hs => h.trSt me st' (hs.symm ▸ h.fromTrace stH me st hP hst))

theorem messageDecryptSkipped (h : Recv32Pres P Q) (me : Participant)
    (stH msgH evH pqIdx : Nat) (spqrIdx : UInt32) :
    Preserves P
      (_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrIdx) :=
  preserves_messageDecryptSkipped_core h.net (fun ev _ => h.trEv ev) me stH msgH evH pqIdx spqrIdx
    (fun _ _ _ _ _ _ _ => h.trEv _)
    (fun st st' hP hst hs => h.trSt me st' (hs.symm ▸ h.fromTrace stH me st hP hst))

end Recv32Pres

/-- Preservation hooks for a trace invariant `P` closed under non-setup protocol actions where
stored `TRState` entries must satisfy a predicate `Q` depending only on `st.sessionInfo p`. -/
structure NonSetupTRPres (P : ExecTrace → Prop) (Q : Participant → SessionInfo → Prop) : Prop
    extends NonSetupAppendPres P where
  trEv : ∀ {tr} (ev : TREvent), P tr → P (tr.append (TREvE ev))
  cEv : ∀ {tr} (ev : ComposedEvent), P tr → P (tr.append (CEvE ev))
  trSt : ∀ {tr} (p : Participant) (st : TRState), Q p (st.sessionInfo p) →
    P tr → P (tr.append (TRStE p st))
  fromTrace : ∀ {tr} (i : Nat) (p : Participant) (st : TRState),
    P tr → (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE p st) →
    Q p (st.sessionInfo p)

namespace NonSetupTRPres

variable {P : ExecTrace → Prop} {Q : Participant → SessionInfo → Prop}

theorem toRecv32Pres (h : NonSetupTRPres P Q) : Recv32Pres P Q :=
  ⟨h.net, h.rnd 32, @NonSetupAppendPres.pqEv P h.toNonSetupAppendPres, h.trEv, h.cEv, h.trSt,
    h.fromTrace⟩

theorem mkNoSpk
    (net : ∀ {tr} (m : Bytes), P tr → P (tr.append (NetE m)))
    (rnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n)))
    (pqEv : ∀ {tr} (ev : PQXDHEvent),
      (match ev with | .SignedPrekeyPublished .. => False | _ => True) →
      P tr → P (tr.append (PQEvE ev)))
    (trEv : ∀ {tr} (ev : TREvent), P tr → P (tr.append (TREvE ev)))
    (cEv : ∀ {tr} (ev : ComposedEvent), P tr → P (tr.append (CEvE ev)))
    (trSt : ∀ {tr} (p : Participant) (st : TRState), Q p (st.sessionInfo p) →
      P tr → P (tr.append (TRStE p st)))
    (fromTrace : ∀ {tr} (i : Nat) (p : Participant) (st : TRState),
      P tr → (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE p st) →
      Q p (st.sessionInfo p)) :
    NonSetupTRPres P Q :=
  { net, rnd, pqEv, trEv, cEv, trSt, fromTrace, trExpose := fun ev _ => trEv ev }

theorem mk'
    (net : ∀ {tr} (m : Bytes), P tr → P (tr.append (NetE m)))
    (rnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n)))
    (pqEv : ∀ {tr} (ev : PQXDHEvent), P tr → P (tr.append (PQEvE ev)))
    (trEv : ∀ {tr} (ev : TREvent), P tr → P (tr.append (TREvE ev)))
    (cEv : ∀ {tr} (ev : ComposedEvent), P tr → P (tr.append (CEvE ev)))
    (trSt : ∀ {tr} (p : Participant) (st : TRState), Q p (st.sessionInfo p) →
      P tr → P (tr.append (TRStE p st)))
    (fromTrace : ∀ {tr} (i : Nat) (p : Participant) (st : TRState),
      P tr → (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some (TRStE p st) →
      Q p (st.sessionInfo p)) :
    NonSetupTRPres P Q :=
  mkNoSpk net rnd (fun ev _ => pqEv ev) trEv cEv trSt fromTrace

theorem aliceStart (h : NonSetupTRPres P Q) (a b : Participant) (idIdx regB : Nat)
    (bh : BundleHandles) (hQ : ∀ st : TRState, st.initiator = true → Q a (st.sessionInfo a)) :
    Preserves P (_root_.DY.Libsignal.Composed.aliceStart a b idIdx regB bh) :=
  preserves_aliceStart_core h.net h.rnd (@NonSetupAppendPres.pqEv P h.toNonSetupAppendPres)
    (fun ev _ => h.trEv ev) a b idIdx regB bh
    (fun s d _ => h.cEv (.HandshakeSession s d)) (fun st hinit => h.trSt a st (hQ st hinit))

theorem bobStart (h : NonSetupTRPres P Q) (b a : Participant) (kh : BobKeyHandles) (regA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrIdx : UInt32)
    (hQ : ∀ st : TRState, st.initiator = false → Q b (st.sessionInfo b)) :
    Preserves P (_root_.DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrIdx) :=
  h.toRecv32Pres.bobStart b a kh regA mh pqIdx spqrIdx hQ

theorem messageEncrypt (h : NonSetupTRPres P Q) (me : Participant) (stH coinsLen pqIdx : Nat) :
    Preserves P (_root_.DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx) :=
  preserves_messageEncrypt_core h.net h.rnd (fun ev _ => h.trEv ev) me stH coinsLen pqIdx
    (fun st st' hP hst hs => h.trSt me st' (hs.symm ▸ h.fromTrace stH me st hP hst))

theorem messageDecrypt (h : NonSetupTRPres P Q) (me : Participant) (stH msgH pqIdx : Nat)
    (spqrIdx : UInt32) :
    Preserves P (_root_.DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrIdx) :=
  h.toRecv32Pres.messageDecrypt me stH msgH pqIdx spqrIdx

theorem messageDecryptSkipped (h : NonSetupTRPres P Q) (me : Participant)
    (stH msgH evH pqIdx : Nat) (spqrIdx : UInt32) :
    Preserves P
      (_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrIdx) :=
  h.toRecv32Pres.messageDecryptSkipped me stH msgH evH pqIdx spqrIdx

end NonSetupTRPres

/-! ## Non-Handshake-Done PQXDH Preservation (`NonDonePQPres`) -/

/-- Preservation hooks for PQXDH actions that emit neither `AliceDone` nor `BobDone`. -/
structure NonDonePQPres (P : ExecTrace → Prop) : Prop where
  net : ∀ {tr} (m : Bytes), P tr → P (tr.append (NetE m))
  rnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n))
  pqEv : ∀ {tr} (ev : PQXDHEvent),
    (match ev with | .AliceDone .. | .BobDone .. => False | _ => True) →
    P tr → P (tr.append (PQEvE ev))

namespace NonDonePQPres

variable {P : ExecTrace → Prop}

theorem registerIdentity (h : NonDonePQPres P)
    (hSt : ∀ {tr} p sk, P tr → P (tr.append (PQStE p { kind := .identity, sk })))
    (p : Participant) : Preserves P (_root_.DY.Libsignal.PQXDH.registerIdentity p) :=
  preserves_registerIdentity (fun _ => h.net) (fun _ => h.rnd)
    (fun _ _ _ _ => h.pqEv _ trivial) (fun _ p sk => hSt p sk) p

theorem genSignedPrekey (h : NonDonePQPres P)
    (hSt : ∀ {tr} b sk, P tr → P (tr.append (PQStE b { kind := .signedPrekey, sk })))
    (b : Participant) (idx : Nat) :
    Preserves P (_root_.DY.Libsignal.PQXDH.genSignedPrekey b idx) :=
  preserves_genSignedPrekey (fun _ => h.net) (fun _ => h.rnd)
    (fun _ _ _ => h.pqEv _ trivial) (fun _ b sk => hSt b sk) b idx

theorem genPQPrekey (h : NonDonePQPres P)
    (hSt : ∀ {tr} b sk, P tr → P (tr.append (PQStE b { kind := .pqPrekey, sk })))
    (b : Participant) (idx : Nat) :
    Preserves P (_root_.DY.Libsignal.PQXDH.genPQPrekey b idx) :=
  preserves_genPQPrekey (fun _ => h.net) (fun _ => h.rnd)
    (fun _ _ _ => h.pqEv _ trivial) (fun _ b sk => hSt b sk) b idx

theorem genOneTimePrekey (h : NonDonePQPres P)
    (hSt : ∀ {tr} b sk, P tr → P (tr.append (PQStE b { kind := .oneTimePrekey, sk })))
    (b : Participant) : Preserves P (_root_.DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  preserves_genOneTimePrekey (fun _ => h.net) (fun _ => h.rnd)
    (fun _ _ _ => h.pqEv _ trivial) (fun _ b sk => hSt b sk) b

/-- Reachability induction discharging the 11 state-free non-Done transitions automatically. -/
theorem reachable_induction (hNil : P _root_.DY.Trace.nil) (h : NonDonePQPres P)
    (hRegId : ∀ p, Preserves P (_root_.DY.Libsignal.PQXDH.registerIdentity p))
    (hGenSpk : ∀ b idx, Preserves P (_root_.DY.Libsignal.PQXDH.genSignedPrekey b idx))
    (hGenPq : ∀ b idx, Preserves P (_root_.DY.Libsignal.PQXDH.genPQPrekey b idx))
    (hGenOpk : ∀ b, Preserves P (_root_.DY.Libsignal.PQXDH.genOneTimePrekey b))
    (hAlice : ∀ a b idIdx regB bh, Preserves P (aliceStart a b idIdx regB bh))
    (hBob : ∀ b a kh regA mh pqIdx spqrIdx, Preserves P (bobStart b a kh regA mh pqIdx spqrIdx))
    (hEnc : ∀ me stH cLen pqIdx, Preserves P (messageEncrypt me stH cLen pqIdx))
    (hDec : ∀ me stH msgH pqIdx spqrIdx, Preserves P (messageDecrypt me stH msgH pqIdx spqrIdx))
    (hDecSkip : ∀ me stH msgH evH pqIdx spqrIdx,
      Preserves P (messageDecryptSkipped me stH msgH evH pqIdx spqrIdx))
    (hExpKey : ∀ me stH k, Preserves P (exposeKey me stH k))
    (hExpSpqr : ∀ me stH, Preserves P (exposeSpqr me stH))
    (hExpSkip : ∀ evH, Preserves P (exposeSkipped evH))
    {tr : ExecTrace} (hReach : tr.Reachable reachability) : P tr :=
  composed_reachable_induction hNil (fun msg _ _ hP => h.net msg hP)
    hRegId
    (preserves_registerCorruptIdentity
      (fun _ _ _ _ => h.pqEv _ trivial) (fun _ _ _ => h.pqEv _ trivial))
    hGenSpk hGenPq hGenOpk hAlice hBob hEnc
    (preserves_messageEncryptAbort (fun _ => h.rnd))
    hDec hDecSkip hExpKey hExpSpqr hExpSkip
    (preserves_compromiseIK (fun _ => h.net) (fun _ _ _ => h.pqEv _ trivial))
    (preserves_compromiseSPK (fun _ => h.net) (fun _ _ _ => h.pqEv _ trivial))
    (preserves_compromisePQSPK (fun _ => h.net) (fun _ _ _ => h.pqEv _ trivial))
    (preserves_compromiseOPK (fun _ => h.net) (fun _ _ _ => h.pqEv _ trivial))
    (preserves_breakDH (fun _ => h.pqEv _ trivial))
    (preserves_breakKEM (fun _ => h.pqEv _ trivial))
    (preserves_invertDH (fun _ => h.net))
    (preserves_invertKEM (fun _ => h.net)) hReach

/-- Reachability induction when `PQStE` stores are also inert. -/
theorem reachable_induction_pqSt (hNil : P _root_.DY.Trace.nil) (h : NonDonePQPres P)
    (hPqSt : ∀ {tr} p st, P tr → P (tr.append (PQStE p st)))
    (hAlice : ∀ a b idIdx regB bh, Preserves P (aliceStart a b idIdx regB bh))
    (hBob : ∀ b a kh regA mh pqIdx spqrIdx, Preserves P (bobStart b a kh regA mh pqIdx spqrIdx))
    (hEnc : ∀ me stH cLen pqIdx, Preserves P (messageEncrypt me stH cLen pqIdx))
    (hDec : ∀ me stH msgH pqIdx spqrIdx, Preserves P (messageDecrypt me stH msgH pqIdx spqrIdx))
    (hDecSkip : ∀ me stH msgH evH pqIdx spqrIdx,
      Preserves P (messageDecryptSkipped me stH msgH evH pqIdx spqrIdx))
    (hExpKey : ∀ me stH k, Preserves P (exposeKey me stH k))
    (hExpSpqr : ∀ me stH, Preserves P (exposeSpqr me stH))
    (hExpSkip : ∀ evH, Preserves P (exposeSkipped evH))
    {tr : ExecTrace} (hReach : tr.Reachable reachability) : P tr :=
  h.reachable_induction hNil
    (h.registerIdentity fun p _ => hPqSt p _) (h.genSignedPrekey fun b _ => hPqSt b _)
    (h.genPQPrekey fun b _ => hPqSt b _) (h.genOneTimePrekey fun b _ => hPqSt b _)
    hAlice hBob hEnc hDec hDecSkip hExpKey hExpSpqr hExpSkip hReach

/-- Reachability induction when all `TREvE` and `TRStE` appends are also inert. -/
theorem reachable_induction_trInert (hNil : P _root_.DY.Trace.nil) (h : NonDonePQPres P)
    (hTrEv : ∀ {tr} ev, P tr → P (tr.append (TREvE ev)))
    (hTrSt : ∀ {tr} p st, P tr → P (tr.append (TRStE p st)))
    (hRegId : ∀ p, Preserves P (_root_.DY.Libsignal.PQXDH.registerIdentity p))
    (hGenSpk : ∀ b idx, Preserves P (_root_.DY.Libsignal.PQXDH.genSignedPrekey b idx))
    (hGenPq : ∀ b idx, Preserves P (_root_.DY.Libsignal.PQXDH.genPQPrekey b idx))
    (hGenOpk : ∀ b, Preserves P (_root_.DY.Libsignal.PQXDH.genOneTimePrekey b))
    (hAlice : ∀ a b idIdx regB bh, Preserves P (aliceStart a b idIdx regB bh))
    (hBob : ∀ b a kh regA mh pqIdx spqrIdx, Preserves P (bobStart b a kh regA mh pqIdx spqrIdx))
    {tr : ExecTrace} (hReach : tr.Reachable reachability) : P tr :=
  h.reachable_induction hNil hRegId hGenSpk hGenPq hGenOpk hAlice hBob
    (preserves_messageEncrypt (fun _ => h.net) (fun _ => h.rnd) (fun _ => hTrEv) (fun _ => hTrSt))
    (preserves_messageDecrypt (fun _ => h.net) (fun _ => h.rnd) (fun _ => hTrEv) (fun _ => hTrSt))
    (preserves_messageDecryptSkipped (fun _ => h.net) (fun _ => hTrEv) (fun _ => hTrSt))
    (preserves_exposeKey (fun _ => h.net) (fun _ => hTrEv))
    (preserves_exposeSpqr (fun _ => h.net) (fun _ => hTrEv))
    (preserves_exposeSkipped (fun _ => h.net) (fun _ => hTrEv)) hReach

end NonDonePQPres

/-! ## `setupAct` and `Move.act` Preservation Combinators -/

private theorem preserves_discard {P : ExecTrace → Prop} {α : Type} {act : Traceful α}
    (h : Preserves P act) : Preserves P (do let _ ← act; pure ()) :=
  Preserves.bind h fun _ => Preserves.pure _

/-- Preservation across `setupAct a b withOpk` from append hooks on its setup events/states. -/
theorem preserves_setupAct {P : ExecTrace → Prop} (a b : Participant) (withOpk : Bool)
    (hNet : ∀ {tr} (msg : Bytes), P tr → P (tr.append (NetE msg)))
    (hRnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n)))
    (hId : ∀ {tr} p ik vk, P tr → P (tr.append (PQEvE (.IdentityRegistered p ik vk true))))
    (hSpk : ∀ {tr} pk, P tr → P (tr.append (PQEvE (.SignedPrekeyPublished b pk))))
    (hPq : ∀ {tr} pk, P tr → P (tr.append (PQEvE (.PQPrekeyPublished b pk))))
    (hOpk : ∀ {tr} pk, P tr → P (tr.append (PQEvE (.OneTimePrekeyPublished b pk))))
    (hPqSt : ∀ {tr} p st, P tr → P (tr.append (PQStE p st))) :
    Preserves P (setupAct a b withOpk) := by
  unfold setupAct
  refine Preserves.bind
      (preserves_registerIdentity (fun _ => hNet) (fun _ => hRnd) (fun _ => hId)
        (fun _ p _ => hPqSt p _) a) fun _ =>
    Preserves.bind
      (preserves_registerIdentity (fun _ => hNet) (fun _ => hRnd) (fun _ => hId)
        (fun _ p _ => hPqSt p _) b) fun idB =>
    Preserves.bind (fun _ h => step_genSignedPrekey b idB h fun _ _ =>
      hNet _ (hNet _ (hPqSt _ _ (hSpk _ (hRnd _ (hRnd _ h)))))) fun _ =>
    Preserves.bind (fun _ h => step_genPQPrekey b idB h fun _ _ =>
      hNet _ (hNet _ (hPqSt _ _ (hPq _ (hRnd _ (hRnd _ h)))))) fun _ => ?_
  cases withOpk
  · exact Preserves.pure _
  · exact preserves_discard fun _ h =>
      step_genOneTimePrekey b (hNet _ (hPqSt _ _ (hOpk _ (hRnd _ h))))

/-- General `Move.act` preservation dispatcher discharging `encryptFail`, `reject`, `compromise*`,
`attackerSend`, and `brkDH`/`brkKEM` uniformly. -/
theorem preserves_move_act {P : ExecTrace → Prop} (m : Move)
    (hSetup : ∀ a b w, m = .setup a b w → Preserves P (setupAct a b w))
    (hAlice : ∀ a b i r h s, m = .aliceStart a b i r h s →
      Preserves P (aliceStart a b i r h))
    (hBob : ∀ b a kh r mh pq sp s, m = .bobStart b a kh r mh pq sp s →
      Preserves P (bobStart b a kh r mh pq sp))
    (hEnc : ∀ me si cl pq, Preserves P (messageEncrypt me si cl pq))
    (hEncAbort : ∀ me si, Preserves P (messageEncryptAbort me si))
    (hDec : ∀ me si mi pq sp, Preserves P (messageDecrypt me si mi pq sp))
    (hDecSkip : ∀ me si mi sk pq sp, Preserves P (messageDecryptSkipped me si mi sk pq sp))
    (hNet : ∀ {tr} (msg : Bytes), P tr → P (tr.append (NetE msg)))
    (hCompPQ : ∀ {tr} (ev : PQXDHEvent),
      (match ev with
       | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedPQSPK ..
       | .CompromisedOPK .. | .BrokenDH | .BrokenKEM => True
       | _ => False) → P tr → P (tr.append (PQEvE ev)))
    (hExpKey : ∀ me si k, m = .exposeKey me si k → Preserves P (exposeKey me si k))
    (hExpSpqr : ∀ me si, m = .exposeSpqr me si → Preserves P (exposeSpqr me si))
    (hExpSkip : ∀ sk, m = .exposeSkipped sk → Preserves P (exposeSkipped sk)) :
    Preserves P m.act := by
  cases m with
  | setup a b w => exact hSetup a b w rfl
  | aliceStart a b i r h s => exact preserves_discard (hAlice a b i r h s rfl)
  | bobStart b a kh r mh pq sp s => exact preserves_discard (hBob b a kh r mh pq sp s rfl)
  | encrypt me si cl pq _ => exact preserves_discard (hEnc me si cl pq)
  | encryptAbort me si => exact preserves_discard (hEncAbort me si)
  | encryptFail me si cl =>
    exact Preserves.bind Preserves.traceLength fun n => preserves_discard (hEnc me si cl (n + 3))
  | decrypt me si mi pq sp _ => exact preserves_discard (hDec me si mi pq sp)
  | decryptSkipped me si mi sk pq sp _ => exact preserves_discard (hDecSkip me si mi sk pq sp)
  | reject _ => exact Preserves.pure _
  | compromiseIK p si =>
    exact preserves_discard
      (preserves_compromiseIK (fun _ => hNet) (fun _ _ _ => hCompPQ _ trivial) p si)
  | compromiseSPK b si =>
    exact preserves_discard
      (preserves_compromiseSPK (fun _ => hNet) (fun _ _ _ => hCompPQ _ trivial) b si)
  | compromisePQSPK b si =>
    exact preserves_discard
      (preserves_compromisePQSPK (fun _ => hNet) (fun _ _ _ => hCompPQ _ trivial) b si)
  | compromiseOPK b si =>
    exact preserves_discard
      (preserves_compromiseOPK (fun _ => hNet) (fun _ _ _ => hCompPQ _ trivial) b si)
  | exposeKey me si k => exact preserves_discard (hExpKey me si k rfl)
  | exposeSpqr me si => exact preserves_discard (hExpSpqr me si rfl)
  | exposeSkipped sk => exact preserves_discard (hExpSkip sk rfl)
  | attackerSend msg => exact preserves_discard (preserves_sendMessage (hNet msg))
  | brkDH => exact preserves_breakDH (fun _ => hCompPQ _ trivial)
  | brkKEM => exact preserves_breakKEM (fun _ => hCompPQ _ trivial)

/-- `Move.act` preservation when all Triple-Ratchet events/states, exposures, compromises, and
network/random appends are inert, leaving only `setup`, `aliceStart`, and `bobStart`. -/
theorem preserves_move_inertTR {P : ExecTrace → Prop} (m : Move)
    (hNet : ∀ {tr} (msg : Bytes), P tr → P (tr.append (NetE msg)))
    (hRnd : ∀ {tr} (n : Nat), P tr → P (tr.append (RndE n)))
    (hTrEv : ∀ {tr} (ev : TREvent), P tr → P (tr.append (TREvE ev)))
    (hTrSt : ∀ {tr} p st, P tr → P (tr.append (TRStE p st)))
    (hCompPQ : ∀ {tr} (ev : PQXDHEvent),
      (match ev with
       | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedPQSPK ..
       | .CompromisedOPK .. | .BrokenDH | .BrokenKEM => True
       | _ => False) → P tr → P (tr.append (PQEvE ev)))
    (hSetup : ∀ a b w, m = .setup a b w → Preserves P (setupAct a b w))
    (hAlice : ∀ a b i r h s, m = .aliceStart a b i r h s →
      Preserves P (aliceStart a b i r h))
    (hBob : ∀ b a kh r mh pq sp s, m = .bobStart b a kh r mh pq sp s →
      Preserves P (bobStart b a kh r mh pq sp)) :
    Preserves P m.act :=
  preserves_move_act m hSetup hAlice hBob
    (preserves_messageEncrypt (fun _ => hNet) (fun _ => hRnd) (fun _ => hTrEv) (fun _ => hTrSt))
    (preserves_messageEncryptAbort (fun _ => hRnd))
    (preserves_messageDecrypt (fun _ => hNet) (fun _ => hRnd) (fun _ => hTrEv) (fun _ => hTrSt))
    (preserves_messageDecryptSkipped (fun _ => hNet) (fun _ => hTrEv) (fun _ => hTrSt))
    hNet hCompPQ
    (fun me si k _ => preserves_exposeKey (fun _ => hNet) (fun _ => hTrEv) me si k)
    (fun me si _ => preserves_exposeSpqr (fun _ => hNet) (fun _ => hTrEv) me si)
    (fun sk _ => preserves_exposeSkipped (fun _ => hNet) (fun _ => hTrEv) sk)

/-- Preservation across the 11 administrative/exposure/compromise/break moves from
`NonSetupAppendPres`. -/
theorem NonSetupAppendPres.preserves_move_admin {P : ExecTrace → Prop}
    (hq : NonSetupAppendPres P) (m : Move)
    (hAdm : match m with
      | .reject _ | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK ..
      | .compromiseOPK .. | .exposeKey .. | .exposeSpqr .. | .exposeSkipped ..
      | .attackerSend _ | .brkDH | .brkKEM => True
      | _ => False) :
    Preserves P m.act := by
  cases m with
  | reject _ => exact Preserves.pure _
  | compromiseIK p si => exact preserves_discard (hq.compromiseIK p si)
  | compromiseSPK b si => exact preserves_discard (hq.compromiseSPK b si)
  | compromisePQSPK b si => exact preserves_discard (hq.compromisePQSPK b si)
  | compromiseOPK b si => exact preserves_discard (hq.compromiseOPK b si)
  | exposeKey me si k => exact preserves_discard (hq.exposeKey me si k)
  | exposeSpqr me si => exact preserves_discard (hq.exposeSpqr me si)
  | exposeSkipped sk => exact preserves_discard (hq.exposeSkipped sk)
  | attackerSend msg => exact preserves_discard (hq.sendMessage msg)
  | brkDH => exact hq.breakDH
  | brkKEM => exact hq.breakKEM
  | _ => exact hAdm.elim

end Symbolic.Proofs.Swarm.Compress.CompPres
