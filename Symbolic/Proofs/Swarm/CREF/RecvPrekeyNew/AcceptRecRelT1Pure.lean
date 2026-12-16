/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1PureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Key Provenance and Record-Relation Glue Instantiation for Pre-Key Session Start

Proves that non-`setup` moves preserve the `PQXDHState` and `IdentityRegistered` entries of
`setupTrace r` (via `DyWP.MoveEntryWP`), and instantiates `RpkT1Glue` from an `XplBlock` explanation
and a `preKeyRepresentations` witness for an accepting `session_recv_prekey` call.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)
open DY.Libsignal.TripleRatchet (TRSignalMsg spqrB2A)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrRecvStateOf)

cref_open
open CryptoGames CryptoGames.LibsignalSession
open CryptoProofLib.Refinement (ExternInterpretation)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.CREF.TR (StE EvE NetE RndE)

/-! ## Setup key & identity provenance via `MoveEntryWP` -/

section SetupProv

open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec MoveHooks TracefulAt PQStEntry PQEvEntry)

private def PQSetupOk (a b : Participant) (opk : Bool) (p : Participant) (st : PQXDHState) : Prop :=
  (p = a ∧ st = { kind := .identity, sk := randTerm 0 32 }) ∨
  (p = b ∧ st = { kind := .identity, sk := randTerm 5 32 }) ∨
  (p = b ∧ st = { kind := .signedPrekey, sk := randTerm 10 32 }) ∨
  (p = b ∧ st = { kind := .pqPrekey, sk := randTerm 16 64 }) ∨
  (p = b ∧ st = { kind := .oneTimePrekey, sk := randTerm 22 32 } ∧ opk = true)

private def IdSetupOk (a b : Participant) (p : Participant) (pk : DY.Bytes) : Prop :=
  (p = a ∧ pk = DY.DiffieHellman.dhPk (randTerm 0 32)) ∨
  (p = b ∧ pk = DY.DiffieHellman.dhPk (randTerm 5 32))

private def setupPQSpec (a b : Participant) (opk : Bool) : EntrySpec where
  Bound := fun _ => True
  PTR := fun _ _ _ _ => True
  PPQ := fun _ _ p st => PQSetupOk a b opk p st
  PEv := fun _ _ ev => ∀ p pk vk hh, ev = .IdentityRegistered p pk vk hh → IdSetupOk a b p pk
  bound_le := fun _ _ => trivial
  ptr_mono := by intros; trivial
  ppq_mono := fun _ _ => id
  pev_mono := fun _ _ => id

private theorem setupPQHooks (a b : Participant) (opk : Bool) : MoveHooks (setupPQSpec a b opk) where
  nonReg := fun _ _ hne _ p pk vk hh h => absurd h (hne p pk vk hh)
  aliceStart := fun _ a' b' id reg bh =>
    TracefulAt.aliceStart_of (fun _ _ hne _ p pk vk hh h => absurd h (hne p pk vk hh))
      a' b' id reg bh (by intros; trivial)
  bobStart := fun _ b' a' kh reg mh pq spqr =>
    TracefulAt.bobStart_of (fun _ _ hne _ p pk vk hh h => absurd h (hne p pk vk hh))
      b' a' kh reg mh pq spqr (by intros; trivial)
  encrypt := by intros; trivial
  noRatchet := by intros; trivial
  ratchet := by intros; trivial
  decryptSkipped := by intros; trivial

private theorem rpkP_setupPQ (r : ProtocolSetup) (hne : r.alice ≠ r.bob) :
    (setupPQSpec r.alice r.bob r.withOpk).TraceOk (setupTrace r) := by
  have step : ∀ {opk tr} {E : Type} [ExecTraceTypes.Has E] {e : E},
      (setupPQSpec r.alice r.bob opk).TraceOk tr →
      (∀ x : PQStEntry, TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) = some x →
        PQSetupOk r.alice r.bob opk x.st.participant x.st.state) →
      (∀ x : PQEvEntry, TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) = some x →
        ∀ p pk vk hh, x.ev = .IdentityRegistered p pk vk hh → IdSetupOk r.alice r.bob p pk) →
      (setupPQSpec r.alice r.bob opk).TraceOk (tr.append e) :=
    fun h hst hev => h.append ⟨fun _ _ => trivial, hst, hev⟩
  rw [TR.setupTrace_eq r hne]
  cases hw : r.withOpk <;>
  · simp only [↓reduceIte, Bool.false_eq_true, TR.setupTr5, TR.setupTr4, TR.setupTr3, TR.setupTr2, TR.setupTr1]
    repeat (first
      | refine step ?_ (fun x h => by rcases x with ⟨⟨_, _⟩⟩; first | (cases h; done) | (cases h; simp [PQSetupOk]))
          (fun x h _ _ _ _ he => by rcases x with ⟨_⟩; first | (cases h; done) | (cases h; cases he; try simp [IdSetupOk]))
      | exact EntrySpec.TraceOk.nil _)

private theorem rpkP_bob_keys_prov {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {ms : List Move}
    (hms : ∀ m ∈ ms, m.isSetup = false) {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk (runTraceMoves r ms) r.bob r.alice kh regA mh pqIdx spqrMsgIdx) :
    w.ikB = setupSecret r 1 ∧ w.spk = setupSecret r 2 ∧ w.pqsk = setupSecret r 4 ∧
      w.ikAPk = setupPublic r 0 ∧
      (w.opk = none ∨ (r.withOpk = true ∧ w.opk = some (setupSecret r 6))) := by
  have hS := (setupPQSpec r.alice r.bob r.withOpk).runMoves_nonSetup_of
    (fun _ _ hm htr hB => (setupPQHooks r.alice r.bob r.withOpk).move_next_nonSetup hm htr hB)
    ms (setupTrace r) hms (rpkP_setupPQ r hne) trivial
  obtain ⟨hs0, hs1, hs2, hs4, hs6⟩ := TR.setupSecret_eq r hne
  obtain ⟨hp0, -, -⟩ := TR.setupPublic_eq r hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1]; rcases (hS.at?_pq w.hik).2 with ⟨hp, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
    · exact absurd hp.symm hne
    · exact congrArg PQXDH.PQXDHState.sk h
    all_goals cases h
  · rw [hs2]; rcases (hS.at?_pq w.hspk).2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
    case inr.inr.inl => exact congrArg PQXDH.PQXDHState.sk h
    all_goals cases h
  · rw [hs4]; rcases (hS.at?_pq w.hpq).2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
    case inr.inr.inr.inl => exact congrArg PQXDH.PQXDHState.sk h
    all_goals cases h
  · rw [hp0, hs0]; rcases (hS.at?_ev w.hreg).2 _ _ _ _ rfl with ⟨_, hpk⟩ | ⟨hp, _⟩
    · exact hpk
    · exact absurd hp hne
  · rcases hki : kh.opk with _ | i <;> rcases ho : w.opk with _ | o
    · exact Or.inl rfl
    · have := w.hopk; rw [hki, ho] at this; exact this.elim
    · exact Or.inl rfl
    · have hat := w.hopk; rw [hki, ho] at hat
      rcases (hS.at?_pq hat).2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, hw⟩
      case inr.inr.inr.inr =>
        exact Or.inr ⟨hw, congrArg some ((congrArg PQXDH.PQXDHState.sk h).trans (hs6 hw).symm)⟩
      all_goals cases h

end SetupProv

/-! ## `newRandoms`, SPQR state, and `RpkT1Glue` instantiation -/

theorem rpkT1_newRandoms_bobStartTr (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg)
    (c' : DY.Libsignal.TripleRatchet.RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    newRandoms tr (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) = [(randTerm tr.length 32, 32)] :=
  newRandoms_bobStartTr tr b a o msg c' spqr' key seed pqSalt m

theorem rpkT1_rng_eq {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms₀ pre post : List Move} {acc : List MachineEvent}
    {b d pt : HwBytes} {p a : Participant} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart p a kh regA mh pqIdx spqrMsgIdx shown :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    g.σ (runTraceMoves r (ms₀ ++ pre)).length 32 = d ∧
      gamma interpretation S g (randTerm (runTraceMoves r (ms₀ ++ pre)).length 32) = d := by
  obtain ⟨hF, ⟨w⟩⟩ := rpkT_bobStart_block hB hpre
  rw [xpl_vis_eq, exposures_nil_of_not_leakKind rfl (by rintro ⟨⟩), List.append_nil] at hF
  simp only [xpl_ownVis, bobVis, w.next_eq, newRandoms_bobStartTr, List.map_cons, List.map_nil, rngEntry] at hF
  rcases shown with _ | _ | k
  · simp at hF
  · simp at hF
  · simp only [List.take_succ_cons, List.cons_append] at hF
    obtain ⟨_, hF2⟩ := List.forall₂_cons.1 hF
    obtain ⟨⟨_, hrng⟩, _⟩ := List.forall₂_cons.1 hF2
    dsimp only [eventBytes, List.map] at hrng
    injection hrng with hd
    exact ⟨by unfold randTerm at hd; rwa [TR.gamma_rand] at hd, hd⟩

theorem rpkT1_rkLen {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    (gamma interpretation S g w.keys.rk).length = 32 := by
  have hag := w.hagree; unfold PQXDH.bobAgreement at hag
  simp only [Pure.pure, Option.some.injEq] at hag
  rw [← hag, (TR.gamma_pqxdhKdf interpretation S g _).1]; exact TR.length_hmacWith _ _ _

unseal DY.Bytes in
private instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeSpqrRecvState S) (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, spqrFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

/-- Relates the post-receive symbolic SPQR state `w.spqr'` under `gamma` to `newPqr`. -/
theorem rpkT1_spqr_of_faithfulInner {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (hRecvState : S.recvState = spqrRecvStateOf interpretation)
    {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    {p : PreKeyFields} (hF : FaithfulInner interpretation S g w.raw p)
    (st0 : SessionState HwBytes) (newPqr : HwBytes) (key : CryptoGames.HKDF.Salt)
    (hpq0 : st0.pqRatchetState = gamma interpretation S g (DY.Spqr.spqrInit w.keys.pqr spqrB2A))
    (hrecv : (pureSpqrEmptyAsNone (DY.Libsignal.Refinement.sha256CompressFunction interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation)).recv
        st0.pqRatchetState p.inner.pqRatchet = Except.ok (newPqr, key)) :
    gamma interpretation S g w.spqr' = newPqr := by
  obtain ⟨msg', hp', _, _, _, _, _, hpqr, _, _⟩ := hF
  rw [w.hparse] at hp'; cases hp'
  have hst := DY.Spqr.spqrRecv_state _ _ _ _ w.hspqr; dsimp only [bobRatchetedSt] at hst
  have hgam : ∀ s m, gamma interpretation S g (({ st := s, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) =
      S.recvState (gamma interpretation S g s) (gamma interpretation S g m) := fun s m => by
    unfold gamma gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll interpretation S g)]; rfl
  rw [hst, hgam, ← hpq0, hpqr, hRecvState]
  unfold pureSpqrEmptyAsNone at hrecv
  unfold spqrRecvStateOf Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateB Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvB
  dsimp only at hrecv ⊢
  rcases h : (Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac
      (DY.Libsignal.Refinement.sha256CompressFunction interpretation)
      (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
      (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation)).recv
      st0.pqRatchetState p.inner.pqRatchet with _ | ⟨st', key?⟩
  · rw [h] at hrecv; cases hrecv
  · rw [h] at hrecv; exact (Prod.mk.inj (Except.ok.inj hrecv)).1

/-- Instantiates `RpkT1Glue` from representation membership and pre-start skipped-key freshness. -/
theorem rpkT1_glue_of_rep {interpretation : ExternInterpretation}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics}
    (hSeq : S = compSemOf interpretation r) {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {acc : List MachineEvent} {b d pt : HwBytes}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat} {p : PreKeyFields} {used : Bool}
    (hparse : parsePreKeyWire b = some p) (hdLen : d.length = 32)
    (hopk_ok : p.preKeyId = none ∨ (r.withOpk = true ∧ used = false ∧ p.preKeyId = some r.opkId))
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (w : BobStartOk (runTraceMoves r (ms₀ ++ pre)) r.bob r.alice kh regA mh pqIdx spqrMsgIdx)
    (hkm : ¬ KyberMismatchOn interpretation r S g p ⟨w.ek, w.ct, w.raw⟩)
    (hrep : ⟨w.ek, w.ct, w.raw⟩ ∈ preKeyRepresentations interpretation r S g (ms₀ ++ pre) b)
    (hfresh : ∀ j < w.msg.counter.toNat, DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceMoves r (ms₀ ++ pre))
        ((rpkR_finalSt w).sessionInfo r.bob)
        (DY.Libsignal.TripleRatchet.kdfCk (DY.Libsignal.TripleRatchet.chainKeyAt
          (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        (UInt32.ofNat j) 2 = false) :
    RpkT1Glue interpretation r S g p d (ms₀ ++ pre) r.alice kh regA mh pqIdx spqrMsgIdx w := by
  have hms : ∀ m ∈ ms₀ ++ pre, m.isSetup = false := fun m hm =>
    hB.run.2.1 m (by rw [← List.append_assoc]; exact List.mem_append_left _ hm)
  obtain ⟨hikB, hspk, hpq, hikA, hopk_prov⟩ := rpkP_bob_keys_prov hwf.1 hms w
  have hopk_named : OpkNamed r b w.opk.isSome := by
    obtain ⟨hF, -⟩ := rpkT_bobStart_block hB hpre
    obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by have := rpkT_bobStart_shown_pos hB; omega⟩
    rw [xpl_vis_eq] at hF
    simp only [xpl_ownVis, bobVis, List.take_succ_cons, List.cons_append] at hF
    obtain ⟨⟨_, hrecv⟩, -⟩ := List.forall₂_cons.1 hF
    have hrec : received (runTraceMoves r (ms₀ ++ pre)) [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
      simp only [received, List.filterMap_cons, List.filterMap_nil,
        rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
        rpkT_getMessageSentAt_of_at? w.hmsg]
    change PreKeyRecvOpkMatches interpretation r S g b
      (received (runTraceMoves r (ms₀ ++ pre)) [mh.ek, mh.ct, mh.msg] ++
        (bobOpkPk r.bob kh (runTraceMoves r (ms₀ ++ pre))).toList) at hrecv
    rw [hrec, bobOpkPk_eq _ _ _ _ w.hopk] at hrecv
    rcases hopk : w.opk with _ | o <;> rw [hopk] at hrecv <;> exact hrecv.2
  have hkeys : TR.bobKeys r p ⟨w.ek, w.ct, w.raw⟩ = some w.keys := by
    obtain ⟨p', hp1, hopk_if⟩ := hopk_named; rw [hparse] at hp1; cases hp1
    have hag := w.hagree; unfold PQXDH.bobAgreement at hag
    rw [hikB, hspk, hpq, hikA] at hag; simp only [Pure.pure, Option.some.injEq] at hag
    unfold TR.bobKeys; dsimp only
    rcases hopk_ok with hnone | ⟨hw, -, hsome⟩
    · have hwopk : w.opk = none := by
        cases h : w.opk with
        | none => rfl
        | some o => rw [h, Option.isSome_some, hnone] at hopk_if; exact nomatch hopk_if.1
      rw [hwopk] at hag; rw [hnone]; exact congrArg some hag
    · have his : w.opk.isSome = true := by
        cases h : w.opk.isSome
        · simp only [h, Bool.false_eq_true, ↓reduceIte, hsome] at hopk_if; cases hopk_if
        · rfl
      have hwopk : w.opk = some (setupSecret r 6) :=
        hopk_prov.elim (fun h0 => by rw [h0] at his; cases his) (·.2)
      rw [hwopk] at hag; rw [hsome]
      simp only [Bind.bind, Option.bind, Pure.pure, hw, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq]
      exact hag
  have hrel0 : ∀ s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)),
      AcceptSt0ModelInvs interpretation r p s.state →
      TR.StateRel interpretation S g (bobInitSt r.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
        (sessionToRecordRec (RpkDHa.rpkSessionNorm (rpkSpkPub interpretation r) s)) := fun s hinv => by
    have hst : bobInitSt r.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey =
        { peer := r.alice, myIk := PQXDH.serializedIk (DY.DiffieHellman.dhPk (setupSecret r 1)),
          peerIk := PQXDH.serializedIk (setupPublic r 0), rk := w.keys.rk, dhs := setupSecret r 2,
          cks := w.keys.ck, ns := 0, pn := 0,
          sid := DY.Concat.concat (DY.X25519.normalizeX25519Key w.msg.ratchetKey) w.keys.rk,
          initiator := false, rIdx := 0, recv := [],
          spqr := DY.Spqr.spqrInit w.keys.pqr spqrB2A } := by
      unfold BobStartOk.out bobOut bobInitSt; dsimp only; rw [hikB, hspk, hikA]
    rw [hst]
    exact rpkN_stateRel_norm hEq hwf (hSeq ▸ rfl) hB.pre.1 hparse hrep hkm hkeys hinv w.msg.ratchetKey
  obtain ⟨_, _, _, _, p', hp1, hF⟩ := hrep; rw [hparse] at hp1; cases hp1
  obtain ⟨_, htheir, hpkLen, hctr⟩ := rpkT1_msgTie_of_faithfulInner w.hparse hF
  refine
    { reach := by
        have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
        rwa [← List.append_assoc, List.take_left] at h
      rel0 := hrel0
      rkLen := rpkT1_rkLen w
      dhsLen := by
        obtain ⟨_, _, hs2, _, _⟩ := TR.gamma_setupSecret interpretation r S g hB.pre.1 hwf.1
        rw [hspk, hs2, (TR.secretBytes_eq r hwf.1).2.2.1]
        exact hwf.2.1 (10, 32) (by rw [TR.setupRandomsAt_eq r hwf.1]; cases r.withOpk <;> decide)
      their := htheir, pkLen := hpkLen, rng := (rpkT1_rng_eq hB hpre).1, dLen := hdLen, ctr := hctr
      spqr := fun st0 newPqr key hinv hrecv =>
        rpkT1_spqr_of_faithfulInner (hSeq ▸ rfl) w hF st0 newPqr key
          (congrArg SessionRec.pqRatchetState
            (hrel0 { state := st0, pendingPreKey := none, pendingKyberPreKey := none,
                     aliceBaseKey := [], remoteRegistrationId := 0, localRegistrationId := 0 }
              hinv).2) hrecv
      fresh := hfresh }

end Symbolic.Swarm.CREF.CliPure
