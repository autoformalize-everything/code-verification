/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon -- proof-setup: allow-public-import
import DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1bPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1cPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Opk
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainG1bAux
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainLeafA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.DhSafe
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore
import Symbolic.Proofs.Swarm.CREF.TR.G1.KdfProvNon01
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkSpine
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Refinement.Concretization -- shake: keep

/-!
# Explanation Construction for Accepting Pre-Key Calls

Proves `rpk_seedAkHyp`, `rpk_exactRep_of_not_bobStartCollision`, and `slot_rpk_hxpl`, constructing
`MatchedPrefix` and `Clean` symbolic explanations for non-colliding accepting pre-key calls.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open Symbolic.Swarm.CREF.CliPure.RpkCli
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement (opkRemovedIdx)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)

theorem rpkRel_invisible_nil : ∀ (δ : List Move) (tr : ExecTrace), MovesFrom InvisibleNoEffect tr δ →
      (runMoves δ tr).2 = [] ∧ visActorsFrom δ tr = []
  | [], _, _ => ⟨rfl, rfl⟩
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    obtain ⟨h1, h2⟩ := rpkRel_invisible_nil δ (m.next tr) hδ
    exact ⟨by simp only [runMoves, hv, h1, List.nil_append],
      by simp only [visActorsFrom, hv, h2, List.length_nil, List.replicate_zero, List.nil_append]⟩

theorem rpkRel_moveActor_eq_party {m : Move} (h : RecvHeadKind m) : moveActor m = m.party? := by
  cases m <;> first | rfl | exact False.elim h

private theorem rpkRel_pre_vis {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {m : Move} {acc : List MachineEvent} {b d pt : HwBytes}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    (runMoves pre (runTraceMoves r ms₀)).2 = [] ∧
      runVis r (ms₀ ++ (pre ++ m :: post)) = runVis r ms₀ ++ m.vis (runTraceMoves r (ms₀ ++ pre)) ∧
      List.Forall₂ (EventMatchesEntry interpretation r S g)
        [.recv b, .rng d, .accept pt] (m.vis (runTraceMoves r (ms₀ ++ pre))) := by
  have hpreV := (rpkRel_invisible_nil pre (runTraceMoves r ms₀) hpre).1
  have hpostV := (rpkRel_invisible_nil post (m.next (runMoves pre (runTraceMoves r ms₀)).1) hpost).1
  have htr_pre : runTraceMoves r (ms₀ ++ pre) = (runMoves pre (runTraceMoves r ms₀)).1 :=
    TR.runTrace_append r ms₀ pre
  have hrunVis : runVis r (ms₀ ++ (pre ++ m :: post)) =
      runVis r ms₀ ++ m.vis (runTraceMoves r (ms₀ ++ pre)) := by
    rw [TR.runVis_append, b5_runMoves_append_snd, hpreV, List.nil_append, runMoves_cons_snd,
      hpostV, List.append_nil, ← htr_pre]
  have hm := hB.matched
  rw [b5_runMoves_append_snd, hpreV, List.nil_append, runMoves_cons_snd, hpostV,
    List.append_nil, ← htr_pre] at hm
  exact ⟨hpreV, hrunVis, hm⟩

theorem rpk_deltaFaithful_of_roleFaithful {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {caller : Option Participant}
    {acc : List MachineEvent} {b d pt : HwBytes} (hc : caller = some r.bob)
    {who : List Participant} {g : Ghost} {ms₀ δ : List Move}
    (hB : XplBlock interpretation r S who g ms₀ δ acc [.recv b, .rng d, .accept pt])
    (hrf : RoleFaithful r who (ms₀ ++ δ)) (hwho : who[(callStarts acc).length]? = caller) :
    DeltaFaithful r.bob (runTraceMoves r ms₀) δ := by
  have htail : ∀ e ∈ ([.recv b, .rng d, .accept pt] : List MachineEvent).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, _, hm⟩, hpost⟩ :=
    xpl_oneMove hB (rpkA2_blockHead b d pt) (List.cons_ne_nil _ _) htail
  obtain ⟨hpreV, hpreA⟩ := rpkRel_invisible_nil pre (runTraceMoves r ms₀) hpre
  obtain ⟨_, hpostA⟩ := rpkRel_invisible_nil post _ hpost
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm (e := .recv b) rfl
  have hagree : ActorAgrees (moveActor m) (some r.bob) := by
    rw [rpkRel_moveActor_eq_party (xpl_recvHeadKind m _ hv hvk)]
    rcases hp : m.party? with _ | p
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ?_)
      have hrf' := hrf (ms₀.length + pre.length) m p
        (by rw [← List.append_assoc, List.getElem?_append_right (by simp)]; simp) hp
      have htake : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
        rw [← List.append_assoc]; exact List.take_left' (by simp)
      rw [htake, TR.runVis_append, hpreV, List.append_nil,
        Sanitize.callCount_of_forall₂ hB.pre.2.2.2.2.2, hwho, hc] at hrf'
      exact hrf'.symm
  intro a ha
  rw [visActorsFrom_append, hpreA, List.nil_append] at ha
  simp only [visActorsFrom, hpostA, List.append_nil] at ha
  exact (List.eq_of_mem_replicate ha).symm ▸ hagree

theorem rpk_peer_eq_of_peerFaithful {r : ProtocolSetup} {ms₀ pre post : List Move}
    {a : Participant} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    (hpeer : PeerFaithful r
      (ms₀ ++ (pre ++ Move.bobStart r.bob a kh regA mh pqIdx spqrMsgIdx shown :: post))) :
    a = r.alice := by
  simpa [Move.MatchesSetupPeer] using
    hpeer _ (List.mem_append_right ms₀ (List.mem_append_right pre (List.mem_cons_self ..)))

private theorem rpkRel_decVis_absurd {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr tr' : ExecTrace} {si msgIdx : Nat} {b d pt : HwBytes}
    {pf : PreKeyFields} (hparse : parsePreKeyWire b = some pf)
    {v : VisEntry} (hv : v ∈ decVis tr tr' si msgIdx false ++ exposures tr tr') (hvk : v.kind = .recv)
    (hvis : List.Forall₂ (EventMatchesEntry interpretation r S g)
      [.recv b, .rng d, .accept pt] (decVis tr tr' si msgIdx false ++ exposures tr tr')) : False := by
  rcases hmsg : tr.getMessageSentAt msgIdx with _ | raw
  · rcases List.mem_append.1 hv with hv | hv
    · simp only [decVis, hmsg, Option.map_none, Option.toList_none, List.nil_append,
        List.mem_append, List.mem_map] at hv
      rcases hv with ⟨_, _, rfl⟩ | hv
      · simp [rngEntry] at hvk
      · cases hp : receivedPlaintext tr tr' <;> simp [hp] at hv; subst hv; simp at hvk
    · rw [xpl_exposures_kind hv] at hvk; simp at hvk
  · simp only [decVis, hmsg, Option.map_some, Option.toList_some, List.cons_append] at hvis
    cases hvis with
    | cons hme _ =>
      obtain ⟨t, _, hb⟩ := hme.2
      change b = TripleRatchet.Refinement.wireWhisperTag :: gamma interpretation S g t at hb
      rw [hb] at hparse
      simp [parsePreKeyWire, TripleRatchet.Refinement.wireWhisperTag, PQXDH.Refinement.wirePrekeyTag] at hparse

theorem rpk_noDecrypt_of_pathFaithful {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {sent accepted : List HwBytes} {acc : List MachineEvent} {b d pt : HwBytes}
    {pf : PreKeyFields} (hparse : parsePreKeyWire b = some pf)
    (hfresh : ∀ q, parsePreKeyWire b = some q → q.baseKey.take 33 ∉ accepted)
    {g : Ghost} {ms₀ pre post : List Move} {m : Move}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hpath : PathFaithful interpretation r S g (ms₀ ++ (pre ++ m :: post))
      (acc ++ [.recv b, .rng d, .accept pt]))
    (hbook : CBook interpretation r S g ms₀ sent accepted acc) : ¬ DecryptBy r.bob m := by
  intro hdec
  have hi : (ms₀ ++ (pre ++ m :: post))[ms₀.length + pre.length]? = some m := by
    rw [← List.append_assoc, List.getElem?_append_right (by simp)]; simp
  have htake : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
    rw [← List.append_assoc]; exact List.take_left' (by simp)
  obtain ⟨hpreV, _, hvis⟩ := rpkRel_pre_vis hB hpre hpost
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hvis (e := .recv b) rfl
  have hcc : callCount (runVis r ((ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length))) =
      (callStarts acc).length := by
    rw [htake, TR.runVis_append, hpreV, List.append_nil]
    exact Sanitize.callCount_of_forall₂ hB.pre.2.2.2.2.2
  have hcall : (callStarts (acc ++ [.recv b, .rng d, .accept pt]))[
      callCount (runVis r ((ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length)))]? =
      some (.recv b) := by
    rw [hcc, show callStarts (acc ++ [.recv b, .rng d, .accept pt]) = callStarts acc ++ [.recv b]
      by simp [callStarts, List.filter_append, eventKind], List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]
  have hnot_true : m.prekeyPath? ≠ some true := fun hpath_m => by
    obtain ⟨ek, hek, heq⟩ := (hpath (ms₀.length + pre.length) m true b pf hi hpath_m hcall hparse).1 rfl
    rw [htake, XplQuiet.quiet_bobDoneBaseKeys (b2_quietPre hpre)] at hek
    exact hfresh pf hparse (heq ▸ hbook.2.2.2 ek hek)
  cases m with
  | decrypt _ _ _ _ _ wrapped | decryptSkipped _ _ _ _ _ _ wrapped =>
    cases wrapped
    · rw [xpl_vis_eq] at hv hvis; exact rpkRel_decVis_absurd hparse hv hvk hvis
    · exact hnot_true rfl
  | _ => exact False.elim hdec

theorem rpk_roleSnapshots_accept {interpretation : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ δ : List Move} {acc : List MachineEvent} {b d pt : HwBytes}
    (hB : XplBlock interpretation r S who g ms₀ δ acc [.recv b, .rng d, .accept pt])
    (hdf : DeltaFaithful r.bob (runTraceMoves r ms₀) δ)
    (hrole₀ : RoleSnapshots r (runTraceMoves r ms₀)) :
    RoleSnapshots r (runTraceMoves r (ms₀ ++ δ)) := by
  rw [TR.runTrace_append]
  exact roleSnapshots_of_oneMove (fun _ _ ⟨hact, hkind, _⟩ => roleSnapshots_of_rpkMove hwf.1 hact hkind)
    (xplInv_rpk hB hdf (rpkA2_blockShape b d pt)) hrole₀

theorem rpkRel_getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : tr.at? i = some (Symbolic.Swarm.CREF.TR.NetE b)) : tr.getMessageSentAt i = some b :=
  rpkT_getMessageSentAt_of_at? h

private theorem rpkRel_bobStart_head {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {acc : List MachineEvent} {b d pt : HwBytes}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (w : BobStartOk (runTraceMoves r (ms₀ ++ pre)) r.bob r.alice kh regA mh pqIdx spqrMsgIdx) :
    let m := Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown
    (runMoves pre (runTraceMoves r ms₀)).2 = [] ∧ 0 < shown ∧
      runVis r (ms₀ ++ (pre ++ m :: post)) = runVis r ms₀ ++ m.vis (runTraceMoves r (ms₀ ++ pre)) ∧
      ∃ vrng, m.vis (runTraceMoves r (ms₀ ++ pre)) =
        ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk r.bob kh (runTraceMoves r (ms₀ ++ pre))).toList,
          .preKeyRecv, none⟩ :: vrng := by
  obtain ⟨hpreV, hrunVis, hm_vis⟩ := rpkRel_pre_vis hB hpre hpost
  obtain ⟨v₀, vrng, _, _, hvis_eq⟩ := List.forall₂_cons_left_iff.mp hm_vis
  have h1 : 1 ≤ shown := rpkT_bobStart_shown_pos hB
  obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by omega⟩
  have hv₀_eq : v₀ = ⟨.recv, [w.ek, w.ct, w.raw] ++
      (bobOpkPk r.bob kh (runTraceMoves r (ms₀ ++ pre))).toList, .preKeyRecv, none⟩ := by
    have hv := hvis_eq; rw [xpl_vis_eq] at hv
    simp only [xpl_ownVis, bobVis, received, List.filterMap_cons, List.filterMap_nil,
      rpkRel_getMessageSentAt_of_at? w.hek, rpkRel_getMessageSentAt_of_at? w.hct,
      rpkRel_getMessageSentAt_of_at? w.hmsg, List.cons_append] at hv
    exact (List.cons.inj hv).1.symm
  exact ⟨hpreV, by omega, hrunVis, vrng, hv₀_eq ▸ hvis_eq⟩

theorem rpk_rep_of_readFaithful {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {acc : List MachineEvent} {b d pt : HwBytes}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (w : BobStartOk (runTraceMoves r (ms₀ ++ pre)) r.bob r.alice kh regA mh pqIdx spqrMsgIdx)
    (hrf : ReadFaithful interpretation r S g
      (ms₀ ++ (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post))
      (acc ++ [.recv b, .rng d, .accept pt])) :
    ⟨w.ek, w.ct, w.raw⟩ ∈ preKeyRepresentations interpretation r S g (ms₀ ++ pre) b := by
  obtain ⟨_, _, hrunVis, vrng, hvis_eq⟩ := rpkRel_bobStart_head hB hpre hpost w
  let v₀ : VisEntry := ⟨.recv, [w.ek, w.ct, w.raw] ++
    (bobOpkPk r.bob kh (runTraceMoves r (ms₀ ++ pre))).toList, .preKeyRecv, none⟩
  have hzip_mem : (MachineEvent.recv b, v₀) ∈
      (acc ++ [MachineEvent.recv b, .rng d, .accept pt]).zip
        (runVis r (ms₀ ++ (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post))) := by
    rw [hrunVis, List.zip_append hB.pre.2.2.2.2.2.length_eq, hvis_eq]
    exact List.mem_append_right _ List.mem_cons_self
  have hok_read := readFaithful_iff.mp hrf (MachineEvent.recv b, v₀) hzip_mem rfl
  dsimp only [v₀, ReadOKWith, eventBytes, List.cons_append] at hok_read
  have hkn : ∀ {i x}, (runTraceMoves r (ms₀ ++ pre)).at? i = some (TR.NetE x) →
      x.AttackerKnows (runTraceMoves r (ms₀ ++ pre)) := fun h =>
    DY.Trace.MessageSentAt_implies_AttackerKnows _ _ _
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt _ _ _).mpr (rpkRel_getMessageSentAt_of_at? h))
  exact ⟨hkn w.hek, hkn w.hct, hkn w.hmsg, hok_read.2.2.2⟩

theorem rpk_not_kyberMismatchOn_of_clean {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {acc : List MachineEvent}
    {b d pt : HwBytes} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    {pf : PreKeyFields} (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (w : BobStartOk (runTraceMoves r (ms₀ ++ pre)) r.bob r.alice kh regA mh pqIdx spqrMsgIdx)
    (hparse : parsePreKeyWire b = some pf) (hnrc : ¬ ReadCollision interpretation r S g
      (ms₀ ++ (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post))
      (acc ++ [.recv b, .rng d, .accept pt])) :
    ¬ KyberMismatchOn interpretation r S g pf ⟨w.ek, w.ct, w.raw⟩ := by
  intro hkm
  let m := Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown
  obtain ⟨hpreV, hshown, _, _, _⟩ := rpkRel_bobStart_head hB hpre hpost w
  have htk : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
    rw [← List.append_assoc]; exact List.take_left' (by simp)
  apply hnrc
  refine ⟨ms₀.length + pre.length, acc, .recv b, [.rng d, .accept pt], m, rfl,
    by rw [← List.append_assoc, List.getElem?_append_right (by simp)]; simp [m],
    by rw [htk, TR.runVis_append, hpreV, List.append_nil]; exact hB.pre.2.2.2.2.2, ⟨pt, rfl⟩, ?_⟩
  rw [htk]
  exact ⟨hshown, b, pf, w.ek, w.ct, w.raw, rfl, hparse, rpkRel_getMessageSentAt_of_at? w.hek,
    rpkRel_getMessageSentAt_of_at? w.hct, rpkRel_getMessageSentAt_of_at? w.hmsg, hkm⟩

theorem rpkRel_sanitize_clean {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (hc : Clean interpretation r S who ok g ms acc) :
    Clean interpretation r S who ok g (Sanitize.sanitizeMoves (setupTrace r) ms) acc := by
  let ms_s := Sanitize.sanitizeMoves (setupTrace r) ms
  have hpath_s : PathFaithful interpretation r S g ms_s acc := by
    intro i m' promote b' p hi hpath hcall hparse
    rw [Sanitize.getElem?_sanitizeMoves] at hi
    rcases hmi : ms[i]? with _ | m
    · simp [hmi] at hi
    · simp only [hmi, Option.map_some, Option.some.injEq] at hi; subst hi
      simp only [ms_s, Sanitize.sanitizeMoves_take, Sanitize.runVis_sanitizeMoves,
        Sanitize.runTrace_sanitizeMoves] at hcall ⊢
      have hm_path : m.prekeyPath? = some promote := by
        cases m <;> simp only [Sanitize.clearStuckWrap, Move.prekeyPath?] at hpath ⊢
        case bobStart => exact hpath
        case decrypt _ _ mi _ _ _ => revert hpath; cases (_ : Option DY.Bytes).isSome <;> simp
        case decryptSkipped _ _ mi _ _ _ _ => revert hpath; cases (_ : Option DY.Bytes).isSome <;> simp
        all_goals cases hpath
      exact hc.matched.2.2.2.1 i m promote b' p hmi hm_path hcall hparse
  exact ⟨⟨⟨hc.matched.1, Sanitize.modelRun_sanitizeMoves hc.matched.2.1,
    Sanitize.roleFaithful_sanitizeMoves hc.matched.2.2.1, hpath_s,
    Sanitize.readFaithful_sanitizeMoves hc.matched.2.2.2.2.1,
    by simpa [ms_s] using hc.matched.2.2.2.2.2⟩,
    Sanitize.outcomeFaithful_sanitizeMoves hc.1.2⟩,
    mt Sanitize.readCollision_sanitizeMoves_iff.mp hc.2⟩

theorem rpk_clean_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hc : Clean interpretation r S who ok g ms acc) (hok : ok (callStarts acc).length = false) :
    Clean interpretation r S who ok g
      (Sanitize.sanitizeMoves (setupTrace r) ms ++ [.reject (ds.map List.length)])
      (acc ++ (.recv b :: ds.map MachineEvent.rng)) := by
  have hc_s := rpkRel_sanitize_clean hc
  refine clean_snoc_reject b ds hc_s (fun i m' promote b' p hi hpath hcall hparse => ?_) hok
  have hk := Sanitize.callCount_take_lt_of_sanitizeMoves_prekeyPath? hc.matched hi hpath
  have hcs_app : callStarts (acc ++ (.recv b :: ds.map MachineEvent.rng)) = callStarts acc ++ [.recv b] := by
    unfold callStarts; rw [List.filter_append]
    exact congrArg (callStarts acc ++ ·)
      (show MachineEvent.recv b :: callStarts (ds.map MachineEvent.rng) = [.recv b] by rw [rpk_callStarts_map_rng])
  rw [hcs_app, List.getElem?_append_left hk] at hcall
  exact hc_s.matched.2.2.2.1 i m' promote b' p hi hpath hcall hparse

theorem rpk_accept_cOpk {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc : List MachineEvent} {b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    {d ct_wire pt : HwBytes}
    (hA : RpkAcceptHypsPure interpretation r S who ok records sent accepted opkUsed acc b sm pf d ct_wire pt) :
    COpkRelC interpretation r S who ok (opkUsed || (sm.message[opkRemovedIdx]?).any (· != 0#8))
      (acc ++ [.recv b, .rng d, .accept pt]) := by
  cases hu : (opkUsed || (sm.message[opkRemovedIdx]?).any (· != 0#8)) with
  | true => intro _ h; exact Bool.noConfusion h
  | false =>
    have hu' := Bool.or_eq_false_iff.mp hu
    have hk : pf.preKeyId = none := by
      cases hk : pf.preKeyId with
      | none => rfl
      | some _ => have h1 := hA.contract.opk_removed (by rw [hk]; rfl); rw [hu] at h1; cases h1
    exact cOpkRelC_of_exists (used := opkUsed) hA.ready.2.2 (fun _ => hu'.1)
      (fun _ _ => matchedPrefix_prefix_reachable)
      (Or.inl (not_opkNamed_true_of_preKeyId_isNone hA.contract.parse hk))

end Symbolic.Swarm.CREF.CliPure

namespace Symbolic.Swarm.CREF.CliPure

open DY.Libsignal.Composed.Refinement (runTrace_le_append runTrace_snoc)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli)
open DY.Libsignal.HwEvents (StateAndMessage)
open Symbolic.Swarm.CREF.TR (NetE)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)

/-! ## Attacker-Known Receive-Seed Spine Peel (`rpk_seedAkHyp`) -/

section SeedAk

open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain createChain chainKeyAt consumeMessageKey hmac
  hkdfBlock1 hkdfBlock2 kdfCk lit litByte zeroSalt)
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf pqxdhIkm pqxdhLabel discontinuity agree)
open Symbolic.Swarm.CREF.MacInv
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.CREF.TR.G1.Spine
open Symbolic.Swarm.CREF.TR.RecvDecStep

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

private theorem leafB_not_spineRk_bobChain_ckOut_of_view_none
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {ms : List Move} {p : PreKeyFields}
    {x' : PreKeyRep} {keys' : PQXDH.HandshakeKeys} {msg' : TRSignalMsg}
    (hkeys : bobKeys r p x' = some keys')
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    (j : Nat) (b : Bool) :
    ¬ SpineRk (LoggedIkmRk (runTraceMoves r ms)) true
      (ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j)) := by
  intro hsp
  have hsp_ck : SpineRk (LoggedIkmRk (runTraceMoves r ms)) true
      (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j) :=
    match b with | false => hsp | true => spineRk_kdfCk_snd_inv i S g hsp
  obtain ⟨t, hek_dhPk⟩ := G1bAux.ek_eq_dhPk_of_spineRk_rk i S g hne hkeys
    (spineRk_kdfRk_snd_inv i S g (G1bAux.spineRk_of_chainKeyAt i S g j hsp_ck)).1
  rw [hek_dhPk] at hv; dsimp only [DY.DiffieHellman.dhPk] at hv
  rw [DY.BytesView.view_pack] at hv; cases hv

private theorem leafB_peel_bobQ_of_recvChainSpine (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {r : ProtocolSetup} (hne : r.alice ≠ r.bob)
    {ms : List Move} {p : PreKeyFields} {x' : PreKeyRep} {keys' : PQXDH.HandshakeKeys}
    {msg' : TRSignalMsg} (hkeys : bobKeys r p x' = some keys')
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    {c : RecvChain} (hc : RecvChainSpine (runTraceMoves r ms) c) (b_u : Bool)
    {s₁ i₁ : DY.Bytes}
    (hQ : (∃ (j : Nat) (b : Bool), KdfExtract.kdfExtract s₁ i₁ =
        ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j)) ∨
      KdfExtract.kdfExtract s₁ i₁ = keys'.rk)
    (hu_c : KdfExtract.kdfExtract s₁ i₁ = ckOut b_u c.chainKey) :
    s₁.AttackerKnows (runTraceMoves r ms) ∧ i₁.AttackerKnows (runTraceMoves r ms) := by
  obtain ⟨ikm, _, hkeys_eq⟩ := bobKeys_eq_some_iff_bobPreKeyIkm r p x' keys' hkeys
  rcases hc with ⟨rk', t, j_u, -, -, hcj, hH | hprk⟩ | ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j_u, hcj, _⟩
  · obtain ⟨p', st', i', j', hst', hcks, _⟩ := hH
    have hsp0 := G1bAux.spineRk_of_chainKeyAt i S g j'
      (hcks ▸ (spStateRk_of_trStoredAt (traceOkR_runTrace r ms) hst').cks)
    have hsp_u : SpineRk (LoggedIkmRk (runTraceMoves r ms)) true (ckOut b_u c.chainKey) := by
      rw [hcj]
      cases b_u
      · exact spineRk_chainKeyAt hsp0 j_u
      · exact .ckStep2 (spineRk_chainKeyAt hsp0 j_u)
    rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
    · rw [← hu_c, hv_eq] at hsp_u
      exact False.elim (leafB_not_spineRk_bobChain_ckOut_of_view_none i S g hne hkeys hv j_v b_v hsp_u)
    · have heq := hu_c.symm.trans hv_eq
      rw [hcj, hkeys_eq] at heq
      exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq) (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)
  · rw [hcj] at hu_c
    obtain ⟨s'', i'', hsplit, hs'', hi''⟩ := ckOut_hkdfBlock2_split_of_ak hprk b_u j_u
    obtain ⟨rfl, rfl⟩ := kdfExtract_injective (hu_c.trans hsplit)
    exact ⟨hs'', hi''⟩
  · rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
    · have heq := hu_c.symm.trans hv_eq
      rw [hcj] at heq
      exact absurd (hkdfBlock2_inj (ckOut_align (congrArg (fun t => (gamma' i S g t).shape) heq)).2.2).2.symm
        (shape_lit_wr_ne_pq i S g)
    · have heq := hu_c.symm.trans hv_eq
      rw [hcj, hkeys_eq] at heq
      exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq) (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)

private theorem leafB_peel_bobQ_of_view_none (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {ms : List Move} {p : PreKeyFields}
    {x' : PreKeyRep} {keys' : PQXDH.HandshakeKeys} (msg' : TRSignalMsg)
    (hreach : ReachableTrace (runTraceMoves r ms)) (hkeys : bobKeys r p x' = some keys')
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    {s₁ i₁ : DY.Bytes} (hu : (KdfExtract.kdfExtract s₁ i₁).AttackerKnows (runTraceMoves r ms))
    (hQ : (∃ (j : Nat) (b : Bool), KdfExtract.kdfExtract s₁ i₁ =
        ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j)) ∨
      KdfExtract.kdfExtract s₁ i₁ = keys'.rk)
    (h7 : ∀ b1, (gamma' i S g (Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' i S g i₁).shape) :
    s₁.AttackerKnows (runTraceMoves r ms) ∧ i₁.AttackerKnows (runTraceMoves r ms) := by
  obtain ⟨s', i', hu_eq, _, hi, hprov⟩ := peel_outer i S g hreach hu rfl
  obtain ⟨rfl, rfl⟩ := kdfExtract_injective hu_eq.symm
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · obtain ⟨ikm, _, hkeys_eq⟩ := bobKeys_eq_some_iff_bobPreKeyIkm r p x' keys' hkeys
    rcases hH with ⟨me, st, idx, hst, hu_eq | hu_eq | ⟨c, hc, hu_eq⟩⟩ | ⟨k, ses, pk, n, rIdx, src, hev⟩
    · obtain ⟨rk1, k, j_u, _, hrk⟩ := stCksIsCreateChain_of_stored hreach hst
      rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
      · have heq := hu_eq.symm.trans hv_eq
        rw [hrk] at heq
        exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq.symm) (ckOut_ne_hkdfBlock1 b_v _ _ _ _ j_v)
      · have heq := hu_eq.symm.trans hv_eq
        rw [hrk, hkeys_eq] at heq
        exact absurd (hkdfBlock1_inj (congrArg (fun t => (gamma' i S g t).shape) heq)).2
          (shape_lit_wr_ne_pq i S g)
    · rcases hQ with ⟨j_v, b_v, hv_eq⟩ | hv_eq
      · have hsp : SpineRk (LoggedIkmRk (runTraceMoves r ms)) true st.cks :=
          (spStateRk_of_trStoredAt (traceOkR_runTrace r ms) hst).cks
        rw [← hu_eq, hv_eq] at hsp
        exact False.elim (leafB_not_spineRk_bobChain_ckOut_of_view_none i S g hne hkeys hv j_v b_v hsp)
      · obtain ⟨rk1, k, j_u, hcks, _⟩ := stCksIsCreateChain_of_stored hreach hst
        have heq : ckOut false (chainKeyAt (createChain rk1 k st.dhs).2 j_u) = keys'.rk := by
          simpa [ckOut, ← hcks] using hu_eq.symm.trans hv_eq
        rw [hkeys_eq] at heq
        exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq) (ckOut_ne_hkdfBlock1 false _ _ _ _ j_u)
    · exact leafB_peel_bobQ_of_recvChainSpine i S g hne hkeys hv
        ((stRkSpine_of_stored hreach hst).2 c hc) false hQ hu_eq
    · obtain ⟨c, hc, hu_eq⟩ :=
        (jRkSpine_reachable hreach (DY.Trace.le_refl (runTraceMoves r ms))).2 k ses pk n _ rIdx src hev
      exact leafB_peel_bobQ_of_recvChainSpine i S g hne hkeys hv
        (activeRecvChainSpine_imp_recvChainSpine hc) true hQ hu_eq
  · exact absurd hi (h7 b1)
  · exact ⟨hs', hi'⟩

private theorem leafB_agree_sk_ak_of_view_none {T : ExecTrace} (hreach : ReachableTrace T)
    {pk sk : DY.Bytes} (hv : (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = none)
    (h : (PQXDH.agree pk sk).AttackerKnows T) : sk.AttackerKnows T := by
  rcases agree_attackerKnows_inv hreach h with hsk | ⟨s, hs, _⟩
  · exact hsk.2
  · rw [hs] at hv; dsimp only [DY.DiffieHellman.dhPk] at hv; rw [DY.BytesView.view_pack] at hv; cases hv

private theorem leafB_peel_seed_to_seed0_of_view_none
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {ms : List Move} {p : PreKeyFields} {x' : PreKeyRep}
    {keys' : PQXDH.HandshakeKeys} {msg' : TRSignalMsg} {seed' : DY.Bytes} {c' : RecvChain}
    (hreach : ReachableTrace (runTraceMoves r ms)) (hkeys : bobKeys r p x' = some keys')
    (hcmk : consumeMessageKey (bobChain r keys' msg') msg'.counter = some (seed', c'))
    (hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    (hseed_ak : seed'.AttackerKnows (runTraceMoves r ms))
    {ek_x : DY.Bytes} (hek_x_ak : ek_x.AttackerKnows (runTraceMoves r ms)) :
    ∃ opk, OpkSel r p opk ∧
      (kdfCk (chainKeyAt (createChain (bobKeysOf r { ek := ek_x, ct := x'.ct, msg := x'.msg } opk).rk
        msg'.ratchetKey (setupSecret r 2)).2 msg'.counter.toNat)).2.AttackerKnows (runTraceMoves r ms) := by
  let T := runTraceMoves r ms
  obtain ⟨opk, hsel, hkeys_eq⟩ := bobKeys_unpack r p x' keys' hkeys
  have hseed_ak' : (KdfExtract.kdfExtract (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2
      (msg'.counter.toNat - (bobChain r keys' msg').index.toNat)) (litByte 1)).AttackerKnows T :=
    (consumeMessageKey_eq_spine hcmk).1 ▸ hseed_ak
  have hckj_ak := (leafB_peel_bobQ_of_view_none i S g hne msg' hreach hkeys hv hseed_ak'
    (.inl ⟨msg'.counter.toNat - (bobChain r keys' msg').index.toNat, true, rfl⟩)
    (no7_lit i S g (ByteArray.mk #[1]))).1
  have hpeel_ck : ∀ j : Nat,
      (chainKeyAt (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2 j).AttackerKnows T →
      (createChain keys'.rk msg'.ratchetKey (setupSecret r 2)).2.AttackerKnows T := fun j => by
    induction j with
    | zero => exact id
    | succ j ih =>
      intro h; rw [chainKeyAt_succ_eq_kdfCk_fst] at h
      exact ih (leafB_peel_bobQ_of_view_none i S g hne msg' hreach hkeys hv h
        (.inl ⟨j + 1, false, (chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩)
        (no7_lit i S g (ByteArray.mk #[2]))).1
  have hrkd_ak : (KdfExtract.kdfExtract keys'.rk
      (dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (setupSecret r 2))).AttackerKnows T :=
    (leafB_peel_bobQ_of_view_none i S g hne msg' hreach hkeys hv (hpeel_ck _ hckj_ak)
      (.inl ⟨0, false, rfl⟩) (no7_wr2 i S g _)).1
  have hrk_d_pair : keys'.rk.AttackerKnows T ∧
      (dh (DY.X25519.normalizeX25519Key msg'.ratchetKey) (setupSecret r 2)).AttackerKnows T := by
    rcases kdfInputValidProv_of_attackerKnows_reachable hreach hrkd_ak with
      h | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
    · exact h
    all_goals first
      | exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq.symm)
          (shape_literal_ne_dh i S g _ _ _)
      | exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq.symm)
          (shape_concat_ne_dh i S g _ _ _ _)
  let ss := (PQXDH.errToOption (DY.PQKem.kemDecap (setupSecret r 4) x'.ct)).getD
    (DY.PQKem.kemRejKey (setupSecret r 4) x'.ct)
  have hrk'_eq : keys'.rk = KdfExtract.kdfExtract
      (hmac zeroSalt (PQXDH.pqxdhIkm (PQXDH.agree (setupPublic r 0) (setupSecret r 2))
        (PQXDH.agree x'.ek (setupSecret r 1))
        (PQXDH.agree x'.ek (setupSecret r 2)) (opk.map (PQXDH.agree x'.ek ·)) ss))
      (Concat.concat pqxdhLabel (litByte 1)) := by rw [hkeys_eq]; rfl
  have hprk_ak : (KdfExtract.kdfExtract zeroSalt (PQXDH.pqxdhIkm (PQXDH.agree (setupPublic r 0) (setupSecret r 2))
      (PQXDH.agree x'.ek (setupSecret r 1))
      (PQXDH.agree x'.ek (setupSecret r 2)) (opk.map (PQXDH.agree x'.ek ·)) ss)).AttackerKnows T :=
    (leafB_peel_bobQ_of_view_none i S g hne msg' hreach hkeys hv (hrk'_eq ▸ hrk_d_pair.1)
      (.inr hrk'_eq.symm) (no7_x1 i S g pqxdhLabel)).1
  have hikm'_ak : (PQXDH.pqxdhIkm (PQXDH.agree (setupPublic r 0) (setupSecret r 2))
      (PQXDH.agree x'.ek (setupSecret r 1)) (PQXDH.agree x'.ek (setupSecret r 2))
      (opk.map (PQXDH.agree x'.ek ·)) ss).AttackerKnows T := by
    unfold PQXDH.pqxdhIkm PQXDH.agree at hprk_ak ⊢
    rcases kdfInputValidProv_of_attackerKnows_reachable hreach hprk_ak with
      ⟨_, hk'⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
    · exact hk'
    · exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq.symm) (shape_literal_ne_concat i S g _ _ _)
    · exact absurd (congrArg (fun t => (gamma' i S g t).shape) heq.symm) (shape_literal_ne_concat i S g _ _ _)
    · exact absurd (shape_concat_inj i S g (congrArg (fun t => (gamma' i S g t).shape) heq.symm)).1
        (shape_lit_wr_ne_disc i S g)
    all_goals exact absurd (shape_concat_inj i S g (shape_concat_inj i S g
      (congrArg (fun t => (gamma' i S g t).shape) heq.symm)).2).1 (shape_literal_ne_dh i S g _ _ _)
  obtain ⟨hdisc_ak, hk1⟩ := ak_split hikm'_ak
  obtain ⟨hdh1_ak, hk2⟩ := ak_split hk1
  obtain ⟨hdh2_ak, hk3⟩ := ak_split hk2
  obtain ⟨hdh3_ak, hR_ak⟩ := ak_split hk3
  have hek_x_key_ak := attackerKnows_x25519Key hek_x_ak
  have hdh20 := DiffieHellman.attacker_knows_dh _ _ _ hek_x_key_ak (leafB_agree_sk_ak_of_view_none hreach hv hdh2_ak)
  have hdh30 := DiffieHellman.attacker_knows_dh _ _ _ hek_x_key_ak (leafB_agree_sk_ak_of_view_none hreach hv hdh3_ak)
  have hikm0_ak : (PQXDH.pqxdhIkm (PQXDH.agree (setupPublic r 0) (setupSecret r 2))
      (PQXDH.agree ek_x (setupSecret r 1)) (PQXDH.agree ek_x (setupSecret r 2))
      (opk.map (PQXDH.agree ek_x ·)) ss).AttackerKnows T := by
    cases opk with
    | none => exact ak_concat hdisc_ak (ak_concat hdh1_ak (ak_concat hdh20 (ak_concat hdh30 hR_ak)))
    | some o =>
      obtain ⟨hdh4_ak, hss_ak⟩ := ak_split hR_ak
      exact ak_concat hdisc_ak (ak_concat hdh1_ak (ak_concat hdh20 (ak_concat hdh30
        (ak_concat (DiffieHellman.attacker_knows_dh _ _ _ hek_x_key_ak
          (leafB_agree_sk_ak_of_view_none hreach hv hdh4_ak)) hss_ak))))
  exact ⟨opk, hsel, ak_hmac (attackerKnows_chainKeyAt_srk msg'.counter.toNat
    (ak_hkdfBlock2 (ak_hmac (ak_hkdfBlock1 (ak_hmac (ak_lit _) hikm0_ak) (ak_lit _)) hrk_d_pair.2) (ak_lit _)))
    (ak_lit _)⟩

private theorem leafB_tr_bobKeys_eq (r : ProtocolSetup) (p : PreKeyFields) (q : PreKeyRep) :
    TR.bobKeys r p q = bobKeys r p q := by
  unfold TR.bobKeys bobKeys Symbolic.Swarm.Stage1Trials.bobOpk? bobKeysOf
  rcases p.preKeyId with _ | id
  · rfl
  · by_cases h1 : r.withOpk = true <;> by_cases h2 : id = r.opkId <;>
      simp [h1, h2, Bind.bind, Option.bind, Pure.pure, Option.map]

set_option linter.unusedVariables false in
theorem rpk_seedAkHyp {interpretation : ExternInterpretation}
    (hext : ExternContractsHoldCli interpretation) {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} (_hSeq : S = compSemOf interpretation r) :
    RpkSeedAkHyp interpretation r S := by
  intro who g ms acc b ct_wire pt p x' msg' keys' seed' salt' st'' c' hmp hp hnk hct_wire
    hct_len hopk_ok hx' hnbsc hkeys hparse hcmk hspqr hbss hek_len hek_canon hek_notlow hlow'
    hctr'_le hmac_T_gamma hdec_wire hpq_ne hseed_ak
  have hreach : ReachableTrace (runTraceMoves r ms) := hmp.2.1.2.2.1.1
  suffices ∃ ek_x salt0 seed0, ek_x.AttackerKnows (runTraceMoves r ms) ∧
      gamma interpretation S g ek_x = gamma interpretation S g x'.ek ∧
      PQXDH.isCanonicalKey ek_x = true ∧
      TR.bobSaltSeed r p { ek := ek_x, ct := x'.ct, msg := x'.msg } = some (salt0, seed0) ∧
      seed0.AttackerKnows (runTraceMoves r ms) by
    rcases this with ⟨ek_x, salt0, seed0, h1, h2, h3, h4, h5⟩
    exact leaf_forged_exactRep_of_ek hwf hext.1 hmp hp hnk hct_wire hct_len hopk_ok hx' hparse hbss
      hlow' hctr'_le hmac_T_gamma hdec_wire hpq_ne h1 h2 h3 h4 h5
  rcases hv : (DY.X25519.normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF with _ | s
  · let ek_x := litOf (gamma interpretation S g x'.ek)
    have hek_x_ak : ek_x.AttackerKnows (runTraceMoves r ms) := TR.RecvRep.knows_litOf _ _
    obtain ⟨opk, hsel, hseed0_ak⟩ :=
      leafB_peel_seed_to_seed0_of_view_none interpretation S g hwf.1 hreach hkeys hcmk hv hseed_ak hek_x_ak
    let x0 : PreKeyRep := { ek := ek_x, ct := x'.ct, msg := x'.msg }
    let keys0 := bobKeysOf r x0 opk
    have hbk0 : TR.bobKeys r p x0 = some keys0 := by
      rw [leafB_tr_bobKeys_eq]; unfold bobKeys Symbolic.Swarm.Stage1Trials.bobOpk?
      rcases hsel with ⟨hpk, rfl⟩ | ⟨hw, hpk, rfl⟩ <;> simp [keys0, *]
    obtain ⟨_, hcmk0⟩ := TR.consumeMessageKey_index_zero msg'.ratchetKey
      (createChain keys0.rk msg'.ratchetKey (setupSecret r 2)).2 msg'.counter hctr'_le 2
    obtain ⟨_, salt0, hspqr0, _⟩ := TR.spqrRecv_init_b2a_of_gamma_ne_nil interpretation S g
      keys0.pqr msg'.pqRatchet (preKeySpqrIndex p) hpq_ne
    refine ⟨ek_x, salt0, _, hek_x_ak, TR.RecvRep.gamma_litOf interpretation S g _,
      leaf_isCanonicalKey_litOf _ hek_notlow.1, ?_, hseed0_ak⟩
    change TR.bobSaltSeed r p x0 = _
    unfold TR.bobSaltSeed TR.bobChain
    rw [hbk0]; simp only [x0, hparse, Bind.bind, Option.bind, Pure.pure]; rw [hcmk0]; dsimp only; rw [hspqr0]
  · have hek_key : DY.X25519.normalizeX25519Key x'.ek = DY.DiffieHellman.dhPk s.sk := by
      have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key x'.ek)
      rw [hv] at hpv; exact hpv.symm
    let ek_x := DY.X25519.normalizeX25519Key x'.ek
    have hdhPk_var : (DY.DiffieHellman.dhPk s.sk).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none _ _
    have hdhPk_norm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk s.sk) =
        DY.DiffieHellman.dhPk s.sk := by unfold DY.X25519.normalizeX25519Key; rw [hdhPk_var]
    refine ⟨ek_x, salt', seed', attackerKnows_x25519Key hx'.1,
      leaf_gamma_x25519Key_eq interpretation S g hext.1 hext.2.1 hext.2.2 x'.ek s.sk hek_key
        hek_canon hek_notlow.2, ?_, ?_, hseed_ak⟩
    · dsimp only [ek_x]; rw [hek_key]; unfold PQXDH.isCanonicalKey PQXDH.x25519LowOrder
      rw [hdhPk_var, hdhPk_norm]
      dsimp only [DY.Literal.bytesToLiteral, DY.DiffieHellman.dhPk]
      rw [DY.BytesView.view?_pack_eq_none _ _]; rfl
    · rw [← hbss]; unfold TR.bobSaltSeed
      have hagr : ∀ sk, PQXDH.agree ek_x sk = PQXDH.agree x'.ek sk := fun sk => by
        unfold PQXDH.agree; dsimp only [ek_x]; rw [hek_key, hdhPk_norm]
      have hbk : TR.bobKeys r p { ek := ek_x, ct := x'.ct, msg := x'.msg } = TR.bobKeys r p x' := by
        rw [leafB_tr_bobKeys_eq, leafB_tr_bobKeys_eq]; unfold bobKeys bobKeysOf; simp only [Option.map, hagr]
      rw [hbk]

end SeedAk

/-! ## Non-Colliding Exact Representation and `slot_rpk_hxpl` -/

theorem rpk_notSpqrMacHyp (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) : RpkNotSpqrMacHyp interpretation r S := by
  intro g ms b p x' msg' _ hx' hparse' _
  obtain ⟨_, _, msg₀, hparse₀, _, _, hspqr₀, _⟩ := hx'.2.2.2.2
  cases hparse'.symm.trans hparse₀
  exact TR.G1.notSpqrHeaded_of_spqrHeaded_eq_false hspqr₀

theorem rpk_bobTrialGuard_of_contract {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {ok : Nat → Bool} {opkUsed : Bool} {acc : List DY.Libsignal.HwEvents.MachineEvent}
    {sm : StateAndMessage} {b : HwBytes} {p : PreKeyFields} {d ct_wire pt : HwBytes}
    {g' : Ghost} {ms' : List Move} {x' : PreKeyRep} {msg' : TRSignalMsg}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation) (hne : r.alice ≠ r.bob)
    (hC : RecvAcceptContractPure interpretation r opkUsed b sm p d ct_wire pt)
    (hCOpk : COpkRelC interpretation r S who ok opkUsed acc)
    (hc' : Clean interpretation r S who ok g' ms' acc)
    (hx' : x' ∈ preKeyRepresentations interpretation r S g' ms' b)
    (hparse' : parseTrSignalMsg x'.msg = some msg') :
    MacInv.BobTrialGuard r (runTraceMoves r ms') p x' msg' = true := by
  obtain ⟨hek'_gamma, _, msg₀, hparse₀, _, _, _, _, hrk'_gamma, _, _⟩ :=
    TR.rep_ek_ct_gamma interpretation r S g' ms' b p ct_wire x' hC.parse hC.kyber_ct hx'
  cases hparse'.symm.trans hparse₀
  have hek_notlow : PQXDH.x25519LowOrder x'.ek = false :=
    x25519LowOrder_false_of_gamma_notLow interpretation hEq S g'
      (by rw [hek'_gamma]; simpa [TR.ekBytes, List.drop_take] using hC.baseKey_ok.2.2.1)
  have hrk_notlow : TripleRatchet.x25519LowOrder msg'.ratchetKey = false :=
    x25519LowOrder_false_of_gamma_notLow interpretation hEq S g' (by rw [hrk'_gamma]; exact hC.ratchetKey_ok)
  have hcan := decide_eq_true hC.baseKey_ok.2.1
  have hver_b := decide_eq_true (version_eq_messageVersion_of_preKeyRepresentations hC.parse hC.version hx' hparse')
  unfold MacInv.BobTrialGuard Symbolic.Swarm.Stage1Trials.bobOpk? Symbolic.Swarm.Stage1Trials.bobTrialGuard
  rcases hC.opk_ok with hnone | ⟨hw, hu, hsome⟩
  · rw [hnone]; dsimp only [Option.any, Option.all]
    rw [hcan, hC.baseKey_ok.2.2.1, hek_notlow, hver_b, hC.ratchetKey_ok, hrk_notlow]; rfl
  · have hopk_u : PQXDH.opkUsedB (runTraceMoves r ms') r.bob (DY.DiffieHellman.dhPk (setupSecret r 6)) = false := by
      simpa only [← rpk_setupPublic_8 r hne hw] using hCOpk hw hu g' ms' hc'
    rw [hsome]; dsimp only
    simp only [show (r.withOpk && r.opkId == r.opkId) = true by simp [hw], ↓reduceIte, Option.any, Option.all]
    rw [hcan, hC.baseKey_ok.2.2.1, hek_notlow, hver_b, hC.ratchetKey_ok, hrk_notlow, hopk_u]; rfl

theorem rpk_exactRep_of_not_bobStartCollision {interpretation : ExternInterpretation}
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    (hpubcanon : X25519PubCanonical interpretation ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionShiftsRejected interpretation)
    {S : OpaqueSymbolSemantics} {who : List Participant} {g' : Ghost} {ms' : List Move}
    {acc : List MachineEvent} {b ct_wire pt : HwBytes} {p : PreKeyFields} {x' : PreKeyRep}
    {msg' : TRSignalMsg} {keys' : PQXDH.HandshakeKeys} {seed' salt' st'' : DY.Bytes}
    {c' : TripleRatchet.RecvChain} (hns_hyp : RpkNotSpqrMacHyp interpretation r S)
    (hseed_hyp : RpkSeedAkHyp interpretation r S)
    (hmp' : MatchedPrefix interpretation r S who g' ms' acc) (hp : parsePreKeyWire b = some p)
    (hct_wire : p.kyberCiphertext = some (kyberKey ct_wire)) (hct_len : ct_wire.length = 1568)
    (hopk : p.preKeyId = none ∨ (r.withOpk = true ∧ p.preKeyId = some r.opkId))
    (hx' : x' ∈ preKeyRepresentations interpretation r S g' ms' b)
    (hnbsc : ¬ BobSessionStartCollidesOrImplicitRejects interpretation r S g' ms' p x')
    (hbk' : bobKeys r p x' = some keys')
    (hguard : MacInv.BobTrialGuard r (runTraceMoves r ms') p x' msg' = true)
    (hparse' : parseTrSignalMsg x'.msg = some msg')
    (hcmk' : TripleRatchet.consumeMessageKey (bobChain r keys' msg') msg'.counter = some (seed', c'))
    (hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys'.pqr TripleRatchet.spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex p) = some (st'', salt'))
    (hss' : TR.bobSaltSeed r p x' = some (salt', seed'))
    (hek_len : (gamma interpretation S g' x'.ek).length = 32)
    (hek_can : DY.X25519.leValue ((gamma interpretation S g' x'.ek).map BitVec.toNat) < DY.X25519.p25519)
    (hek_notlow : DY.X25519.isLowOrderKey ((gamma interpretation S g' x'.ek).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree (gamma interpretation S g' x'.ek))
    (hlow' : TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hctr : msg'.counter.toNat ≤ TripleRatchet.maxForwardJumps)
    (hmac_len : (gamma interpretation S g' msg'.mac).length = 8)
    (hmac_bytes : gamma interpretation S g' (TripleRatchet.computeMac
      (TripleRatchet.trMsgKeys salt' seed').macKey (PQXDH.serializedIk (setupPublic r 0))
      (PQXDH.serializedIk (setupPublic r 2)) msg'.wire) = gamma interpretation S g' msg'.mac)
    (hdec_wire : interpretation DY.Libsignal.Refinement.aesCbcDecryptSymbol
      [gamma interpretation S g' msg'.ciphertext,
       gamma interpretation S g' (TripleRatchet.trMsgKeys salt' seed').cipherKey,
       (gamma interpretation S g' (TripleRatchet.trMsgKeys salt' seed').iv).take 16] = some pt)
    (hpq_ne : gamma interpretation S g' msg'.pqRatchet ≠ [])
    (hpt_mac : msg'.mac ∉ plaintextTerms (runVis r ms')) :
    ExactPreKeyRepWitness interpretation r S g' ms' b p x' pt := by
  have hreach' : (runTraceMoves r ms').Reachable reachability := hmp'.2.1.2.2.1.1
  by_cases hseed_ak : seed'.AttackerKnows (runTraceMoves r ms')
  · exact hseed_hyp hmp' hp (MacInv.not_kyberMismatchOn_of_noBobStartCollision hnbsc) hct_wire
      hct_len hopk hx' hnbsc hbk' hparse' hcmk' hspqr' hss' hek_len hek_can hek_notlow hlow' hctr
      hmac_bytes hdec_wire hpq_ne hseed_ak
  · rcases MacInv.bs_g1a_case_split interpretation r S g' ms' p x' msg' keys' st'' salt' seed' c'
        hreach' hx'.2.2.1 hbk' hguard hparse' hcmk' hspqr'
        (by intro h; rw [h] at hmac_len; cases hmac_len)
        (hns_hyp hp hx' hparse' hmac_len) hpt_mac
        (MacInv.not_memoCollision_of_noBobStartCollision hparse' hnbsc)
        (MacInv.not_ownSaltMacCollision_of_noBobStartCollision hparse' hnbsc) hmac_bytes with
      hseed_ak' | hCaseB | hCaseC
    · exact False.elim (hseed_ak hseed_ak')
    · obtain ⟨x₁, msg₁, pqSalt_s, m_s, hrest⟩ := rpk_bsG1bHonestSendCase hwf hEq hpubcanon hmp' hp
        hx' hnbsc hbk' hparse' hcmk' hspqr' hss' hek_len hek_can hek_notlow hlow' hdec_wire hpq_ne
        hseed_ak hCaseB
      exact ⟨x₁, msg₁, salt', seed', pqSalt_s, m_s, hrest⟩
    · exact False.elim (rpk_not_bsG1cOwnKeyCase hwf.1 hreach' hx'.1 hx'.2.1 hx'.2.2.1
        (TR.G1.Spine.aliceKemLen32_of_matchedPrefix hmp') hbk' hparse' hcmk' hseed_ak hCaseC)

@[simp] theorem rpk_bobStartCollision_sanitizeMoves {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {p : PreKeyFields} {x : PreKeyRep} :
    BobSessionStartCollidesOrImplicitRejects interpretation r S g (Sanitize.sanitizeMoves (setupTrace r) ms) p x ↔
      BobSessionStartCollidesOrImplicitRejects interpretation r S g ms p x := by
  simp only [BobSessionStartCollidesOrImplicitRejects, Sanitize.runTrace_sanitizeMoves,
    Sanitize.runVis_sanitizeMoves, Sanitize.honestSalts_sanitizeMoves]

private theorem rpk_snoc_attackerSend_step {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} {t : DY.Bytes}
    (hc : Clean interpretation r S who ok g ms acc)
    (hlt : ∀ i (m : Move) promote, ms[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r (ms.take i)) < (callStarts acc).length)
    (ht : t.AttackerKnows (runTraceMoves r ms)) :
    Clean interpretation r S who ok g (ms ++ [.attackerSend t]) acc ∧
    (∀ i (m : Move) promote, (ms ++ [Move.attackerSend t])[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r ((ms ++ [Move.attackerSend t]).take i)) < (callStarts acc).length) ∧
    (runTraceMoves r (ms ++ [.attackerSend t])).at? (runTraceMoves r ms).length = some (NetE t) := by
  refine ⟨DY.Libsignal.Composed.Refinement.clean_attackerSend hc
      (by rw [runTrace_snoc]; exact b5_attackerSend_reachable hc.matched.2.1.2.2.1.1 t ht),
    fun i m promote hi hpath => ?_, ?_⟩
  · rcases Nat.lt_or_ge i ms.length with hlt_i | hge_i
    · rw [List.getElem?_append_left hlt_i] at hi
      rw [List.take_append_of_le_length hlt_i.le]
      exact hlt i m promote hi hpath
    · rcases Nat.eq_or_lt_of_le hge_i with rfl | hgt_i
      · simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; cases hpath
      · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  · rw [runTrace_snoc, b5_attackerSend_next]; exact TR.at?_append_self _ _

theorem rpk_clean_snoc_bobStart {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    {b d pt : HwBytes} {kh : PQXDH.BobKeyHandles} {mh : PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} (hc : Clean interpretation r S who ok g ms acc)
    (hmp_out : MatchedPrefix interpretation r S who g
      (ms ++ [Move.bobStart r.bob r.alice kh 1 mh pqIdx spqrMsgIdx 3])
      (acc ++ [.recv b, .rng d, .accept pt]))
    (hok : ok (callStarts acc).length = true)
    (hnkm : ∀ p ek ct msg, parsePreKeyWire b = some p →
      (runTraceMoves r ms).getMessageSentAt mh.ek = some ek →
      (runTraceMoves r ms).getMessageSentAt mh.ct = some ct →
      (runTraceMoves r ms).getMessageSentAt mh.msg = some msg →
      ¬ KyberMismatchOn interpretation r S g p ⟨ek, ct, msg⟩) :
    Clean interpretation r S who ok g
      (ms ++ [Move.bobStart r.bob r.alice kh 1 mh pqIdx spqrMsgIdx 3])
      (acc ++ [.recv b, .rng d, .accept pt]) := by
  let mBob := Move.bobStart r.bob r.alice kh 1 mh pqIdx spqrMsgIdx 3
  refine ⟨⟨hmp_out, fun i m hi => ?_⟩, not_readCollision_snoc_bobStart hc.not_readCollision
    (DY.Libsignal.Composed.Refinement.matchedPrefix_length_eq hc.matched) hnkm⟩
  rcases Nat.lt_or_ge i ms.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    simpa only [List.take_append_of_le_length hlt.le] using hc.1.2 i m hi
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi; dsimp only
      have htk : (ms ++ [mBob]).take ms.length = ms := by simp
      rw [htk, DY.Libsignal.Composed.Refinement.matchedPrefix_callCount_eq hc.matched]
      exact ⟨(fun _ hrej => nomatch hrej), fun _ => hok⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi

abbrev RpkExplainOKPure (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) : Prop :=
  ∀ (records : Participant → Option HwBytes) (sent accepted : List HwBytes) (opkUsed : Bool)
    (acc : List MachineEvent) (b : HwBytes) (sm : StateAndMessage) (pf : PreKeyFields)
    (d ct_wire pt : HwBytes),
    RpkAcceptHypsPure interpretation r S who ok records sent accepted opkUsed acc b sm pf d ct_wire pt →
    ¬ CollisionAt interpretation r S who ok (acc ++ [.recv b, .rng d, .accept pt]) →
    (∃ g ms, MatchedPrefix interpretation r S who g ms (acc ++ [.recv b, .rng d, .accept pt])) ∧
    (ok (callStarts acc).length = true →
      ∃ g ms, Clean interpretation r S who ok g ms (acc ++ [.recv b, .rng d, .accept pt]))

theorem slot_rpk_hxpl (interpretation : ExternInterpretation)
    (hext : ExternContractsHoldCli interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (S : OpaqueSymbolSemantics) (_hS : SemReady interpretation r S)
    (hSeq : S = compSemOf interpretation r) (who : List Participant) (ok : Nat → Bool) :
    RpkExplainOKPure interpretation r S who ok := by
  intro records sent accepted opkUsed acc b sm p d ct_wire pt hA hcol
  have hC := hA.contract
  have hp : parsePreKeyWire b = some p := hC.parse
  obtain ⟨g₀, ms₀, hc₀⟩ := hA.ready.1
  have hnexc : ¬ PreKeyExcused interpretation r S who ok g₀ ms₀ acc b p := fun hexc => by
    rcases b with _ | ⟨tag, body⟩
    · cases hp
    · exact hcol ⟨acc, .recv (tag :: body), [.rng d, .accept pt], g₀, ms₀, rfl, hc₀.1, ⟨pt, rfl⟩,
        .inr ⟨p, hp, .inr ⟨fun ⟨ek, hek, heq⟩ =>
          hA.fresh p hp (heq ▸ (hA.ready.2.1.clean g₀ ms₀ hc₀).1.2.1.2.2.2 ek hek), hexc⟩⟩⟩
  obtain ⟨g', ms', x', hc', hx', hnbsc⟩ : ∃ g' ms' x', Clean interpretation r S who ok g' ms' acc ∧
      x' ∈ preKeyRepresentations interpretation r S g' ms' b ∧
      ¬ BobSessionStartCollidesOrImplicitRejects interpretation r S g' ms' p x' := by
    by_contra hall
    exact hnexc ⟨rpk_reps_nonempty_of_contract g₀ ms₀ hA.hon hC, fun g' ms' hexpl' hnrc x' hx' => by
      by_contra hcol'; exact hall ⟨g', ms', x', ⟨hexpl', hnrc⟩, hx', hcol'⟩⟩
  set ms_s := Sanitize.sanitizeMoves (setupTrace r) ms'
  have hc_s : Clean interpretation r S who ok g' ms_s acc :=
    _root_.Symbolic.Swarm.CREF.CliPure.rpkRel_sanitize_clean hc'
  have hlt_s : ∀ i (m : Move) promote, ms_s[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r (ms_s.take i)) < (callStarts acc).length :=
    fun _ _ _ hi hpath => Sanitize.callCount_take_lt_of_sanitizeMoves_prekeyPath? hc'.matched hi hpath
  have hx_s : x' ∈ preKeyRepresentations interpretation r S g' ms_s b := by
    rwa [Sanitize.preKeyRepresentations_sanitizeMoves]
  have hnbsc_s : ¬ BobSessionStartCollidesOrImplicitRejects interpretation r S g' ms_s p x' := by
    rwa [rpk_bobStartCollision_sanitizeMoves]
  obtain ⟨x, msg, salt, seed, pqSalt, m, hct_eq, hx, hcan, hparse, hlow, hbss, hpq_ak, hmac, hdec, hpt⟩ :
      ExactPreKeyRepWitness interpretation r S g' ms_s b p x' pt := by
    have hS_ck : S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interpretation := by
      rw [hSeq]; rfl
    obtain ⟨hek'_gamma, _, msg', hparse', hwire'_gamma, hmac'_gamma, _, hcipher'_gamma, hrk'_gamma,
      hpq'_gamma, hctr'_eq, _⟩ :=
      TR.rep_ek_ct_gamma interpretation r S g' ms_s b p ct_wire x' hp hC.kyber_ct hx_s
    have hctr'_le : msg'.counter.toNat ≤ TripleRatchet.maxForwardJumps := hctr'_eq ▸ hC.counter_le
    have hpq'_ne : gamma interpretation S g' msg'.pqRatchet ≠ [] := hpq'_gamma ▸ hC.pqRatchet_ne_nil
    obtain ⟨keys', _, st'', salt', seed', hbk', hcmk', hspqr', hbss', _⟩ :=
      bobSaltSeed_some_of_not_implicitReject hC.opk_ok hparse' hctr'_le hpq'_ne
    obtain ⟨hsalt'_gamma, hseed'_gamma, _⟩ := TR.bobSaltSeed_gamma interpretation hext.1 r hwf S g'
      hc_s.matched.1 opkUsed b p hp ct_wire hC.kyber_ct hC.ct_len hC.opk_ok hC.counter_le
      hC.pqRatchet_ne_nil ms_s x' (MacInv.not_kyberMismatchOn_of_noBobStartCollision hnbsc_s)
      hx_s msg' salt' seed' hparse' hbss'
    have hek_eq : TR.ekBytes p = (p.baseKey.take 33).drop 1 := by simp [TR.ekBytes, List.drop_take]
    obtain ⟨hp0, hp2, _⟩ := TR.gamma_setupPublic_0_2_6 interpretation r S g' hc_s.matched.1 hwf.1
    have hmac_T_gamma : gamma interpretation S g' (TripleRatchet.computeMac
        (TripleRatchet.trMsgKeys salt' seed').macKey (PQXDH.serializedIk (setupPublic r 0))
        (PQXDH.serializedIk (setupPublic r 2)) msg'.wire) = gamma interpretation S g' msg'.mac := by
      rw [TR.gamma_computeMac, TR.gamma_trMsgKeys_macKey, hsalt'_gamma, hseed'_gamma,
        TR.gamma_serializedIk, TR.gamma_serializedIk, hp0, hp2, hwire'_gamma]
      exact (hC.mac_eq S hS_ck).trans hmac'_gamma.symm
    have hdec_s : interpretation DY.Libsignal.Refinement.aesCbcDecryptSymbol
        [gamma interpretation S g' msg'.ciphertext,
         gamma interpretation S g' (TripleRatchet.trMsgKeys salt' seed').cipherKey,
         (gamma interpretation S g' (TripleRatchet.trMsgKeys salt' seed').iv).take 16] = some pt := by
      rw [hcipher'_gamma, TR.gamma_trMsgKeys_cipherKey, TR.gamma_trMsgKeys_iv,
        hsalt'_gamma, hseed'_gamma]; exact hC.dec_eq S hS_ck
    have hmac_len : (gamma interpretation S g' msg'.mac).length = 8 := by
      rw [← hmac_T_gamma, TR.gamma_computeMac]; unfold TR.computeMacBytes
      rw [List.length_take, TR.length_hmacWith]; decide
    have hpt_mac : msg'.mac ∉ plaintextTerms (runVis r ms_s) := by
      have h0 := TR.G1.g1_rep_ptAtoms_tr r ms_s [] (fun _ h => nomatch h) hparse'
      rwa [List.append_nil] at h0
    exact rpk_exactRep_of_not_bobStartCollision hwf hext.1 hext.2
      (rpk_notSpqrMacHyp interpretation r S) (rpk_seedAkHyp hext hwf hSeq)
      hc_s.matched hp hC.kyber_ct hC.ct_len (hC.opk_ok.imp id fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩)
      hx_s hnbsc_s hbk' (rpk_bobTrialGuard_of_contract hext.1 hwf.1 hC hA.ready.2.2 hc_s hx_s hparse')
      hparse' hcmk' hspqr' hbss' (by rw [hek'_gamma, hek_eq]; exact hC.baseKey_ok.1)
      (by rw [hek'_gamma, hek_eq]; exact hC.baseKey_ok.2.1)
      (by rw [hek'_gamma, hek_eq]; exact hC.baseKey_ok.2.2)
      (x25519LowOrder_false_of_gamma_notLow interpretation hext.1 S g' (by rw [hrk'_gamma]; exact hC.ratchetKey_ok))
      hctr'_le hmac_len hmac_T_gamma hdec_s hpq'_ne hpt_mac
  let ms₁ := ms_s ++ [Move.attackerSend x.ek]
  let ms₂ := ms₁ ++ [Move.attackerSend x.ct]
  let ms₃ := ms₂ ++ [Move.attackerSend x.msg]
  let ms₄ := ms₃ ++ [Move.attackerSend pqSalt]
  have hx₁ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend x.ek]) hx
  have hx₂ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend x.ct]) hx₁
  have hx₃ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend x.msg]) hx₂
  have hx₄ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend pqSalt]) hx₃
  have hpq₃ : pqSalt.AttackerKnows (runTraceMoves r ms₃) :=
    DY.Bytes.AttackerKnows_le _ _ _ (runTrace_le_append r ms₂ _)
      (DY.Bytes.AttackerKnows_le _ _ _ (runTrace_le_append r ms₁ _)
        (DY.Bytes.AttackerKnows_le _ _ _ (runTrace_le_append r ms_s _) hpq_ak))
  obtain ⟨hc₁, hlt₁, hek₁⟩ := rpk_snoc_attackerSend_step hc_s hlt_s hx.1
  obtain ⟨hc₂, hlt₂, hct₂⟩ := rpk_snoc_attackerSend_step hc₁ hlt₁ hx₁.2.1
  obtain ⟨hc₃, hlt₃, hmsg₃⟩ := rpk_snoc_attackerSend_step hc₂ hlt₂ hx₂.2.2.1
  obtain ⟨hc₄, hlt₄, hpq₄⟩ := rpk_snoc_attackerSend_step hc₃ hlt₃ hpq₃
  let mh : PQXDH.PreKeyMsgHandles :=
    ⟨(runTraceMoves r ms_s).length, (runTraceMoves r ms₁).length, (runTraceMoves r ms₂).length⟩
  let pqIdx : Nat := (runTraceMoves r ms₃).length
  have hek₄ := rpk_at?_some_of_le (runTrace_le_append r ms₃ [Move.attackerSend pqSalt])
    (rpk_at?_some_of_le (runTrace_le_append r ms₂ [Move.attackerSend x.msg])
      (rpk_at?_some_of_le (runTrace_le_append r ms₁ [Move.attackerSend x.ct]) hek₁))
  have hct₄ := rpk_at?_some_of_le (runTrace_le_append r ms₃ [Move.attackerSend pqSalt])
    (rpk_at?_some_of_le (runTrace_le_append r ms₂ [Move.attackerSend x.msg]) hct₂)
  have hmsg₄ := rpk_at?_some_of_le (runTrace_le_append r ms₃ [Move.attackerSend pqSalt]) hmsg₃
  have hpqSalt := rpk_at?_some_of_le (DY.Trace.append_le _ (TR.NetE salt))
    (rpk_at?_some_of_le (DY.Trace.append_le (runTraceMoves r ms₄) (TR.RndE 32)) hpq₄)
  have hopk_unused : r.withOpk = true → p.preKeyId = some r.opkId →
      PQXDH.opkUsedB (runTraceMoves r ms₄) r.bob (DY.DiffieHellman.dhPk (setupSecret r 6)) = false := by
    intro hw hpk
    have hu : opkUsed = false := hC.opk_ok.elim (fun h => by rw [h] at hpk; cases hpk) (·.2.1)
    simpa only [← rpk_setupPublic_8 r hwf.1 hw] using hA.ready.2.2 hw hu g' ms₄ hc₄
  have hno_done : ∀ q, parsePreKeyWire b = some q → ¬ ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms₄),
      ecKey (gamma interpretation S g' ek) = q.baseKey.take 33 := fun q hq ⟨ek, hek, heq⟩ =>
    hA.fresh q hq (heq ▸ (hA.ready.2.1.clean g' ms₄ hc₄).1.2.1.2.2.2 ek hek)
  obtain ⟨opk, _, hmp_out⟩ :=
    rpk_bobStart_of_exactRep_pqSalt_at (mh := mh) (pqIdx := pqIdx) hwf.1 hc₄.matched hlt₄ hA.who_cs
      hno_done hp hC.version hx₄ hcan hparse hlow hbss hpqSalt hmac hdec hpt hopk_unused hek₄ hct₄ hmsg₄
  let g_out : Ghost :=
    { g' with σ := TR.FreshSigma.updateFreshAt g'.σ (runTraceMoves r ms₄).length 32 d }
  let mBob := Move.bobStart r.bob r.alice (bobKeyHandlesOf opk) 1 mh pqIdx (preKeySpqrIndex p) 3
  refine ⟨⟨g_out, ms₄ ++ [mBob], hmp_out⟩, fun hok_cs => ?_⟩
  have hfr : CBadSigmaFrame g' g_out (runTraceMoves r ms₄).length :=
    cBadSigmaFrame_updateFreshAt g' (Nat.le_refl _) 32 d
  have hnkm_out : ¬ KyberMismatchOn interpretation r S g_out p x :=
    cbadG2_not_kyberMismatchOn_transfer hfr hc₄.matched hx₄.2.1
      ((Symbolic.Swarm.CREF.Stage1Kyber.kyberMismatchOn_congr_ct hct_eq).not.mpr
        (MacInv.not_kyberMismatchOn_of_noBobStartCollision hnbsc_s))
  refine ⟨g_out, ms₄ ++ [mBob], rpk_clean_snoc_bobStart (cbadG2_cleanBy_transfer hfr hc₄) hmp_out hok_cs ?_⟩
  intro p' ek' ct' msg' hp' _ hct' _
  cases hp.symm.trans hp'
  cases (cbadG2_getMessageSentAt_of_at? hct₄).symm.trans hct'
  exact (Symbolic.Swarm.CREF.Stage1Kyber.kyberMismatchOn_congr_ct (x := ⟨ek', x.ct, msg'⟩) rfl).not.mpr hnkm_out

end Symbolic.Swarm.CREF.CliPure
