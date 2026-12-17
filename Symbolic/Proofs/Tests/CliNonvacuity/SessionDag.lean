/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval -- proof-setup: allow-public-import
import all DY.Bytes.Basic
import all DY.ALaCarte.Basic
import all Comparse.Basic
import all Comparse.Formats.Basic
import all Comparse.Formats.Derived
import all DY.Comparse
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB

/-!
# `TRState` Proxy Roots and Computable Session Witnesses

Defines session and handshake memo extractors (`stateAnchorPair`, `trStateProxyRoots`,
`serialize_localTR_memo`, `firstTwoBytesKey`, `macTerms`), kernel-reducible setup witnesses
(`r0Comp`, `S0Comp`, `myGhostComp`), and `attackerKnows_of_getMessageSentAt`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

open scoped DY.Libsignal.Composed

open Comparse.BytesLike (empty)
open Comparse.ExtensibleMessageFormat (list)
open Comparse.NonExtensibleMessageFormat (bool slowBytes slowNat slowString uint32)
open DY.PersistentLocalState (LocalState)
open DY (ExecTrace Trace)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (pqxdhSessionParams)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState RecvChain TRSignalMsg trMsgKeys computeMac)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost TrialCtx node clamp pubBytes kyberDecapsBytes setupPublic randTerm
   concretizeConcat concretizeAll gamma' gamma assumedInjective)
open Symbolic.Swarm.SHARED.SpqrBytes
  (spqrInitOf spqrChainKeyOf spqrSendStateOf spqrSendKeyOf spqrSendMsgOf spqrRecvStateOf spqrRecvKeyOf)
open Symbolic.Swarm.CREF (compSemOf b1_setupPublic_5 b1_setupPublic_6 b1_setupPublic_7)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myParams myInterp mySigBytes freshBytes myKyberPubBytes myKyberSecField
   mkRecords mkRecords_opaqueBytes_6 padSendCoins padCompSemOf mySem)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (r0 S0 myGhostSigma msg0WireTerm msg1WireTerm myGhostAddr myGhost)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval (decEqBytesFast)

unseal DY.Bytes

/-! ## `TRState` Proxy Roots and Memo Extraction -/

@[expose] def recvTailTerm (c : RecvChain) : DY.Bytes :=
  Comparse.concatPrefixes (uint32.serialize c.index ++ slowNat.serialize c.rIdx) empty

@[expose] def stateAnchorPair (ls : LocalState TRState) : DY.Bytes × DY.Bytes :=
  match ls.state.recv.getLast? with
  | none => (ls.state.spqr, empty)
  | some cLast => (cLast.chainKey, recvTailTerm cLast)

@[expose] def trStateProxyRoots (ls : LocalState TRState) : List DY.Bytes :=
  let st := ls.state
  let (a, s) := stateAnchorPair ls
  bool.serialize true ++ bool.serialize false ++ slowString.serialize ls.participant ++
  slowString.serialize st.peer ++ [st.myIk, st.peerIk, st.rk, st.dhs, st.cks] ++
  uint32.serialize st.ns ++ uint32.serialize st.pn ++ [st.sid] ++
  slowNat.serialize st.rIdx ++ [st.spqr, empty, a, s] ++
  st.recv.flatMap fun c =>
    [c.ratchetKey, c.chainKey] ++ uint32.serialize c.index ++ slowNat.serialize c.rIdx

private theorem mem_slowNat_serialize : ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (slowNat.serialize n : List DY.Bytes) →
      p ∈ (bool.serialize true : List DY.Bytes) ++ bool.serialize false
  | 0, _, hp => List.mem_append_right _ hp
  | n + 1, _, hp =>
    (List.mem_append.mp hp).elim (List.mem_append_left _) (mem_slowNat_serialize n)

private theorem concat_gamma' (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a b : DY.Bytes) :
    gamma' i S g (DY.Concat.concat a b) =
      concretizeConcat ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes)
        (fun y _ => gamma' i S g y) :=
  DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)
    ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes)

private theorem concatPrefixes_append : ∀ (xs ys : List DY.Bytes) (s : DY.Bytes),
      Comparse.concatPrefixes (xs ++ ys) s = Comparse.concatPrefixes xs (Comparse.concatPrefixes ys s)
  | [], _, _ => rfl
  | x :: xs, ys, s => congrArg (DY.Concat.concat x) (concatPrefixes_append xs ys s)

private theorem memo_concatPrefixes_anchor (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (a s : DY.Bytes) :
    ∀ (ps : List DY.Bytes),
      let t := Comparse.concatPrefixes (ps ++ [a]) s
      (gamma i S g a ++ gamma i S g s) <:+ (gamma' i S g t).bytes ∧
      ∀ x ∈ (gamma' i S g t).memo, (∃ r ∈ ps ++ [a, s], x ∈ (gamma' i S g r).memo) ∨
        (assumedInjective x.1 = false ∧ (gamma i S g a ++ gamma i S g s) <:+ x.2.2)
  | [] => by
    change _ <:+ (gamma' i S g (DY.Concat.concat a s)).bytes ∧
      ∀ x ∈ (gamma' i S g (DY.Concat.concat a s)).memo, _
    rw [concat_gamma']; simp only [concretizeConcat, node]
    refine ⟨List.suffix_rfl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inr ⟨rfl, List.suffix_rfl⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx'
      exact hx'.elim (fun h => Or.inl ⟨a, by simp, h⟩) (fun h => Or.inl ⟨s, by simp, h⟩)
  | p :: ps => by
    obtain ⟨ihSuf, ihMem⟩ := memo_concatPrefixes_anchor i S g a s ps
    change _ <:+ (gamma' i S g (DY.Concat.concat p (Comparse.concatPrefixes (ps ++ [a]) s))).bytes ∧
      ∀ x ∈ (gamma' i S g (DY.Concat.concat p (Comparse.concatPrefixes (ps ++ [a]) s))).memo, _
    rw [concat_gamma']; simp only [concretizeConcat, node]
    have hsuf' := ihSuf.trans (List.suffix_append (gamma' i S g p).bytes _)
    refine ⟨hsuf', fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inr ⟨rfl, hsuf'⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx'
      rcases hx' with h1 | h2
      · exact Or.inl ⟨p, by simp, h1⟩
      · exact (ihMem x h2).imp (fun ⟨r, hr, hxr⟩ => ⟨r, List.mem_cons_of_mem p hr, hxr⟩) id

private theorem serialize_recvList_append_singleton : ∀ (csInit : List RecvChain) (cLast : RecvChain),
      (list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize (csInit ++ [cLast]) =
      Comparse.concatPrefixes
        (csInit.flatMap (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize)
        (Comparse.concatPrefixes
          ((DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize cLast) empty)
  | [], _ => rfl
  | d :: csInit, cLast => by
    show Comparse.concatPrefixes ((DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize d)
        ((list _).serialize (csInit ++ [cLast])) = _
    rw [serialize_recvList_append_singleton csInit cLast, List.flatMap_cons, concatPrefixes_append]

private theorem serialize_recvChain_eq (c : RecvChain) :
    (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize c =
      (slowNat.serialize (Comparse.BytesLike.length c.ratchetKey) ++ [c.ratchetKey] ++
       slowNat.serialize (Comparse.BytesLike.length c.chainKey)) ++
      [c.chainKey] ++ (uint32.serialize c.index ++ slowNat.serialize c.rIdx) := by
  change (slowNat.serialize _ ++ [c.ratchetKey]) ++
    ((slowNat.serialize _ ++ [c.chainKey]) ++ (uint32.serialize c.index ++ slowNat.serialize c.rIdx)) = _
  simp only [List.append_assoc]

theorem serialize_localTR_memo (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : LocalState TRState) {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo) :
    (∃ r ∈ trStateProxyRoots ls, x ∈ (gamma' i S g r).memo) ∨ (assumedInjective x.1 = false ∧
        (gamma i S g (stateAnchorPair ls).1 ++ gamma i S g (stateAnchorPair ls).2) <:+ x.2.2) := by
  let st := ls.state
  let psBase : List DY.Bytes := slowString.serialize ls.participant ++ slowString.serialize st.peer ++
    slowBytes.serialize st.myIk ++ slowBytes.serialize st.peerIk ++ slowBytes.serialize st.rk ++
    slowBytes.serialize st.dhs ++ slowBytes.serialize st.cks ++ uint32.serialize st.ns ++
    uint32.serialize st.pn ++ slowBytes.serialize st.sid ++ bool.serialize st.initiator ++
    slowNat.serialize st.rIdx ++ slowNat.serialize (Comparse.BytesLike.length st.spqr)
  have hsn : ∀ {r : DY.Bytes} (n : Nat), r ∈ (slowNat.serialize n : List DY.Bytes) →
      r ∈ trStateProxyRoots ls := fun n h => by
    rcases List.mem_append.mp (mem_slowNat_serialize n h) with h1 | h1 <;>
      (dsimp only [trStateProxyRoots]; simp only [List.mem_append, h1, true_or, or_true])
  have hsb : ∀ {r b : DY.Bytes}, r ∈ (slowBytes.serialize b : List DY.Bytes) →
      b ∈ trStateProxyRoots ls → r ∈ trStateProxyRoots ls := fun h hb =>
    (List.mem_append.mp h).elim (hsn _) (fun h2 => List.mem_singleton.mp h2 ▸ hb)
  have hbase_mem : ∀ {r : DY.Bytes}, r ∈ psBase → r ∈ trStateProxyRoots ls := fun hr => by
    dsimp only [psBase] at hr; simp only [List.mem_append] at hr
    rcases hr with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals first
      | (dsimp only [trStateProxyRoots]; simp only [st, List.mem_append, h, true_or, or_true]; done)
      | (exact hsb h (by dsimp only [trStateProxyRoots]; simp only [st, List.mem_append, List.mem_cons, eq_self, true_or, or_true]); done)
      | (cases hi : st.initiator <;> rw [hi] at h <;>
          (dsimp only [trStateProxyRoots]; simp only [List.mem_append, h, true_or, or_true]); done)
      | exact hsn _ h
  have h0 : (DY.Comparse.serialize ls : DY.Bytes) = Comparse.concatPrefixes (psBase ++ [st.spqr])
      ((list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize st.recv) := by
    change Comparse.concatPrefixes (slowString.serialize ls.participant)
      (Comparse.concatPrefixes (slowString.serialize st.peer)
      (Comparse.concatPrefixes (slowBytes.serialize st.myIk)
      (Comparse.concatPrefixes (slowBytes.serialize st.peerIk)
      (Comparse.concatPrefixes (slowBytes.serialize st.rk)
      (Comparse.concatPrefixes (slowBytes.serialize st.dhs)
      (Comparse.concatPrefixes (slowBytes.serialize st.cks)
      (Comparse.concatPrefixes (uint32.serialize st.ns)
      (Comparse.concatPrefixes (uint32.serialize st.pn)
      (Comparse.concatPrefixes (slowBytes.serialize st.sid)
      (Comparse.concatPrefixes (bool.serialize st.initiator)
      (Comparse.concatPrefixes (slowNat.serialize st.rIdx)
      (Comparse.concatPrefixes (slowNat.serialize (Comparse.BytesLike.length st.spqr) ++ [st.spqr])
      ((list (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize st.recv))))))))))))) = _
    simp only [psBase, List.append_assoc, concatPrefixes_append]
  rcases List.eq_nil_or_concat st.recv with hnil | ⟨csInit, cLast, hcat⟩
  · have hanc : stateAnchorPair ls = (st.spqr, empty) := by simp [stateAnchorPair, st, hnil]
    rw [h0, hnil] at hx; rw [hanc]
    refine (memo_concatPrefixes_anchor i S g st.spqr empty psBase).2 x hx |>.imp (fun ⟨r, hr, hxr⟩ => ⟨r, ?_, hxr⟩) id
    rcases List.mem_append.mp hr with hpb | htail
    · exact hbase_mem hpb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with rfl | rfl <;> (dsimp only [trStateProxyRoots]; simp [st])
  · have hcat' : ls.state.recv = csInit ++ [cLast] := by simpa [st] using hcat
    have hanc : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
      simp [stateAnchorPair, hcat']
    let serC := (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize
    let psRecv := (psBase ++ [st.spqr]) ++ csInit.flatMap serC ++
      (slowNat.serialize (Comparse.BytesLike.length cLast.ratchetKey) ++ [cLast.ratchetKey] ++
       slowNat.serialize (Comparse.BytesLike.length cLast.chainKey))
    have hser : (DY.Comparse.serialize ls : DY.Bytes) =
        Comparse.concatPrefixes (psRecv ++ [cLast.chainKey]) (recvTailTerm cLast) := by
      rw [h0, hcat', serialize_recvList_append_singleton, serialize_recvChain_eq cLast]
      simp only [psRecv, serC, recvTailTerm, List.append_assoc, concatPrefixes_append]
    rw [hser] at hx; rw [hanc]
    rcases (memo_concatPrefixes_anchor i S g cLast.chainKey (recvTailTerm cLast) psRecv).2 x hx with
      ⟨r, hr, hxr⟩ | hspine
    · refine Or.inl ⟨r, ?_, hxr⟩
      have hcMem : ∀ {c : RecvChain}, c ∈ ls.state.recv →
          ∀ {u : DY.Bytes}, u ∈ serC c → u ∈ trStateProxyRoots ls := fun {c} hc {u} hu => by
        dsimp only [serC] at hu; rw [serialize_recvChain_eq] at hu
        simp only [List.mem_append, List.mem_singleton] at hu
        have hflat : ∀ {v : DY.Bytes}, v ∈ ([c.ratchetKey, c.chainKey] ++ uint32.serialize c.index ++
            slowNat.serialize c.rIdx) → v ∈ trStateProxyRoots ls := fun hv =>
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
        rcases hu with (((h1 | rfl) | h2) | rfl) | h3 | h4
        · exact hsn _ h1
        · exact hflat (by simp)
        · exact hsn _ h2
        · exact hflat (by simp)
        · exact hflat (by simp [h3])
        · exact hflat (by simp [h4])
      have hcLast : cLast ∈ ls.state.recv := by simp [hcat']
      have hflatLast : ∀ {v : DY.Bytes}, v ∈ ([cLast.ratchetKey, cLast.chainKey] ++ uint32.serialize cLast.index ++
          slowNat.serialize cLast.rIdx) → v ∈ trStateProxyRoots ls := fun hv =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨cLast, hcLast, hv⟩)
      rcases List.mem_append.mp hr with hr1 | hrTail
      · rcases List.mem_append.mp hr1 with hr2 | hLastPart
        · rcases List.mem_append.mp hr2 with hr3 | hrInit
          · rcases List.mem_append.mp hr3 with hpb | hspqr
            · exact hbase_mem hpb
            · rw [List.mem_singleton.mp hspqr]; dsimp only [trStateProxyRoots]; simp [st]
          · obtain ⟨c, hcInit, hrc⟩ := List.mem_flatMap.mp hrInit
            exact hcMem (by simp [hcat', hcInit]) hrc
        · simp only [List.mem_append, List.mem_singleton] at hLastPart
          rcases hLastPart with (h1 | rfl) | h2
          · exact hsn _ h1
          · exact hflatLast (by simp)
          · exact hsn _ h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrTail
        rcases hrTail with rfl | rfl
        · exact hflatLast (by simp)
        · dsimp only [trStateProxyRoots]; rw [hanc]; simp
    · exact Or.inr hspine

@[expose] def firstTwoBytesKey : HwBytes → Nat
  | [] => 0
  | [b0] => b0.toNat + 1
  | b0 :: b1 :: rest => b0.toNat + b1.toNat * 17 + (b0 :: b1 :: rest).length * 31 + 2

theorem suffix_drop_eq {α : Type} {sfx bs : List α} (h : sfx <:+ bs) :
    sfx.length ≤ bs.length ∧ bs.drop (bs.length - sfx.length) = sfx := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨by simp, by rw [show (l ++ sfx).length - sfx.length = l.length by simp, List.drop_left]⟩

/-! ## MAC Term Helper -/

@[expose] def macTerms (honest : List DY.Bytes) (msg : TRSignalMsg) (ctxs : List TrialCtx) :
    List DY.Bytes :=
  msg.mac :: ctxs.flatMap fun ctx =>
    match ctx.seed? with
    | none => []
    | some seed =>
      seed :: (ctx.ownSalts ++ honest).flatMap fun salt =>
        let mk := trMsgKeys salt seed
        [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire]

/-! ## Kernel-Reducible Witnesses and Direct `AttackerKnows` -/

@[expose] def r0Comp : ProtocolSetup :=
  { alice := "alice", bob := "bob", withOpk := false
    regIdA := 10#32, regIdB := 20#32, spkId := 1#32, kpkId := 2#32, opkId := 3#32
    kyberSecB := myKyberSecField, fresh := freshBytes
    opaqueBytes := fun t =>
      match decEqBytesFast t (DY.PQKem.kemPk (randTerm 16 64)) with
      | isTrue _ => myKyberPubBytes
      | isFalse _ => mySigBytes }

theorem r0_eq_comp : r0 = r0Comp := by
  change mkRecords false = r0Comp; unfold mkRecords r0Comp; dsimp only; congr 1; funext t
  rw [b1_setupPublic_6 _ (by show "alice" ≠ "bob"; decide)]
  cases decEqBytesFast t (DY.PQKem.kemPk (randTerm 16 64)) <;> simp [*]

@[expose] def S0Comp : OpaqueSymbolSemantics where
  init := spqrInitOf myInterp
  chainKey := spqrChainKeyOf myInterp
  sendState := fun st c => spqrSendStateOf myInterp st (padSendCoins c)
  sendKey := fun st c => spqrSendKeyOf myInterp st (padSendCoins c)
  sendMsg := fun st c => spqrSendMsgOf myInterp st (padSendCoins c)
  recvState := spqrRecvStateOf myInterp
  recvKey := spqrRecvKeyOf myInterp
  kemPk := fun sk => if sk = freshBytes 16 64 then myKyberPubBytes else 0xFF#8 :: sk
  kemDecap := fun _ ct => (kyberDecapsBytes myInterp (mkRecords false) ct).getD []
  vk := fun sk => pubBytes myInterp (clamp sk)
  sign := fun _ _ _ => mySigBytes

theorem S0_eq_comp : S0 = S0Comp := by
  have ho5 : r0Comp.opaqueBytes (setupPublic r0Comp 5) = mySigBytes := by
    rw [b1_setupPublic_5 r0Comp (by show "alice" ≠ "bob"; decide)]; rfl
  have ho7 : r0Comp.opaqueBytes (setupPublic r0Comp 7) = mySigBytes := by
    rw [b1_setupPublic_7 r0Comp (by show "alice" ≠ "bob"; decide)]; rfl
  change mySem false = S0Comp; unfold mySem padCompSemOf compSemOf S0Comp; dsimp only; congr 1
  · funext sk; rw [mkRecords_opaqueBytes_6 false]; rfl
  · funext _sk _nonce msg; rw [show mkRecords false = r0Comp from r0_eq_comp, ho5, ho7]
    cases msg with | nil => exact ite_self _ | cons _ _ => simp only [ite_self]; split <;> rfl

@[expose] def myGhostComp : Ghost where
  σ := myGhostSigma
  addr := fun t =>
    match decEqBytesFast t msg0WireTerm with
    | isTrue _ => ((pqxdhSessionParams myParams).sendAddrs .A).getD []
    | isFalse _ =>
      match decEqBytesFast t msg1WireTerm with
      | isTrue _ => ((pqxdhSessionParams myParams).sendAddrs .A).getD []
      | isFalse _ => []

theorem myGhost_eq_comp : myGhost = myGhostComp := by
  unfold myGhost myGhostAddr myGhostComp; congr 1; funext t
  cases decEqBytesFast t msg0WireTerm with
  | isTrue h0 => simp [h0]
  | isFalse _ => cases decEqBytesFast t msg1WireTerm <;> simp [*]

theorem attackerKnows_of_getMessageSentAt {tr : ExecTrace} {idx : Nat} {t : DY.Bytes}
    (h : tr.getMessageSentAt idx = some t) : t.AttackerKnows tr :=
  Trace.MessageSentAt_implies_AttackerKnows tr t idx
    ((Trace.MessageSentAt_eq_getMessageSentAt t idx tr).mpr h)

end Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
