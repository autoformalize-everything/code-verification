/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
import DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkSincePure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.ModelSplit

/-!
# Pre-Start Skipped-Seed Freshness

Proves that at a fresh `Move.bobStart` explaining an accepting new-session
pre-key receive block `[.recv b, .rng d, .accept pt]`, every skipped-key seed on
`bobRatchetedChain` satisfies `receiverKeyUsedB = false` on `runTraceMoves r (ms₀ ++ pre)`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (kdfCk chainKeyAt SessionInfo TREvent receiverKeyUsedB)
open PQXDH (PQXDHEvent pqxdhIkm pqxdhKdf agree)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompRatchet

private theorem rpkSF_at?_tr_of_quiet : ∀ {tr : ExecTrace} {pre : List Move},
    MovesFrom InvisibleNoEffect tr pre →
    ∀ i, (((runMoves pre tr).1).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent))
  | _, [], _, _ => rfl
  | tr, m :: _, ⟨⟨_, hno⟩, hrest⟩, i => by
    rw [runMoves_cons_fst, rpkSF_at?_tr_of_quiet hrest i]
    have hle : tr ≤ m.next tr := ((Move.act m).run tr).2.property
    by_cases hi : i < tr.length
    · have hi' := Nat.lt_of_lt_of_le hi (DY.Trace.length_le tr (m.next tr) hle)
      simp only [DY.Trace.at?, hi, hi', dite_true, DY.Trace.at_le tr (m.next tr) i hi hle]
    · simp only [DY.Trace.at?, hi, dite_false]
      by_cases hi' : i < (m.next tr).length
      · exact (hno i (by simp only [newIndices, List.mem_range'_1]; omega)).2.2.1
      · simp only [hi', dite_false]

/-- `bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk` has a `CompChainRootFrom1`
derivation from `w`'s PQXDH IKM at step `1`. -/
theorem rpkSF_bobRatchetedChain_root {tr : ExecTrace} {b a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    ∃ ikm_w e_w,
      e_w = (PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
        (DY.PQKem.kemRejKey w.pqsk w.ct) ∧
      ikm_w = pqxdhIkm (agree w.ikAPk w.spk) (agree w.ek w.ikB) (agree w.ek w.spk)
        (w.opk.map (agree w.ek ·)) e_w ∧
      w.keys = pqxdhKdf ikm_w ∧
      CompChainRootFrom1 (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.msg.ratchetKey) w.spk)
        ikm_w 1 (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey := by
  have hbob := w.hagree
  dsimp only [PQXDH.bobAgreement, Option.pure_def] at hbob
  injection hbob with hkeys
  refine ⟨_, _, rfl, rfl, hkeys.symm, ?_⟩
  dsimp only [bobRatchetedChain, BobStartOk.out, bobOut, DY.Libsignal.TripleRatchet.createChain,
    DY.X25519.agree, CompChainRootFrom1]
  rw [← hkeys]; rfl

/-- At a fresh `Move.bobStart` explaining an accepting new-session pre-key receive block
with `q.baseKey.take 33 ∉ accepted`, every skipped-key seed on `bobRatchetedChain` satisfies
`receiverKeyUsedB = false` on the pre-start trace `runTraceMoves r (ms₀ ++ pre)`. -/
theorem rpk_skipped_fresh {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {acc : List MachineEvent}
    {b d pt : HwBytes} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    {accepted : List HwBytes} {q : PreKeyFields}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post)
      acc [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (w : BobStartOk (runTraceMoves r (ms₀ ++ pre)) r.bob r.alice kh regA mh pqIdx spqrMsgIdx)
    (ha2₀ : ∀ ek ∈ bobDoneBaseKeys (runTraceMoves r ms₀), ecKey (gamma interpretation S g ek) ∈ accepted)
    (hq : parsePreKeyWire b = some q) (hfresh : q.baseKey.take 33 ∉ accepted) :
    ∀ j < w.msg.counter.toNat, receiverKeyUsedB (runTraceMoves r (ms₀ ++ pre))
        ((rpkR_finalSt w).sessionInfo r.bob)
        (kdfCk (chainKeyAt (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        (UInt32.ofNat j) 2 = false := by
  intro j _
  apply TR.receiverKeyUsedB_false_of_no_messageKey_tr
  intro pqSalt n rIdx pIdx i hev
  have hev₀ : (runTraceMoves r ms₀).EventLoggedAt
      (TREvent.MessageKey ((rpkR_finalSt w).sessionInfo r.bob) .receiver
        (kdfCk (chainKeyAt (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        pqSalt n rIdx pIdx) i := by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
    have htr := rpkSF_at?_tr_of_quiet hpre i
    rw [← runTrace_append] at htr
    exact htr.symm.trans hev
  have hreach₀ := matchedPrefix_prefix_reachable hB.pre ms₀ [] (List.append_nil _).symm
  obtain ⟨_, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ :=
    (compScheduleInv_reachable hreach₀).eventOK _ ⟨i, hev₀⟩
  obtain ⟨ikm_w, e_w, _, hikm_w_def, _, hroot_w⟩ := rpkSF_bobRatchetedChain_root w
  have hck₀_eq := (chainKeyAt_root_inj hroot_w.isChainRoot hroot.isChainRoot
    (kdfCk_snd_inj hseed)).1.symm
  subst hck₀_eq
  have hikm_eq := (hroot.eq_iff hroot_w).2.1
  obtain ⟨_, _, hrole⟩ := hs
  simp only [show ((rpkR_finalSt w).sessionInfo r.bob).initiator = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at hrole
  obtain ⟨_, _, _, _, _, spkSk', _, _, ek', _, _, _, _, _, hne_ik_spk, hevB, _, _, hikm', _⟩ := hrole
  have hparts := pqxdhIkm_inj_parts (by simpa only [PQXDH.agree] using hikm'.symm.trans (hikm_eq.trans hikm_w_def))
  have hspk_eq : spkSk' = w.spk := Classical.byContradiction fun hne_spk => by
    obtain ⟨hek₁, hek₂⟩ := dh_eq_of_sk_ne hne_spk hparts.2.2.1
    have hdh2 := hparts.2.1; rw [hek₁, hek₂] at hdh2
    rcases dh_eq_dh_dhPk_cases hdh2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_spk (dhPk_inj h1).symm
    · exact hne_ik_spk h2
  subst hspk_eq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcan', -⟩ :=
    (_root_.Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach₀).bobDone
      _ _ _ _ _ _ _ _ _ _ doneIdx hevB
  have hek_eq : ek' = w.ek := by
    rw [← x25519Key_of_isCanonicalKey hcan', ← x25519Key_of_isCanonicalKey w.hcan,
        dh_right_inj hparts.2.2.1]
  subst hek_eq
  have hek_mem : w.ek ∈ bobDoneBaseKeys (runTraceMoves r ms₀) := by
    rw [rpkT_bobDoneBaseKeys_eq, List.mem_filterMap]
    refine ⟨doneIdx, List.mem_range.2 (DY.Trace.EventLoggedAt_implies_i_le_length _ _ _ hevB), ?_⟩
    simp only [rpkT_bdKey, DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hevB]
  obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 :=
    ⟨shown - 1, (Nat.sub_add_cancel (rpkT_bobStart_shown_pos hB)).symm⟩
  exact hfresh (rpkT_bobStart_gamma w (rpkT_bobStart_block hB hpre).1 hq ▸ ha2₀ w.ek hek_mem)

end Symbolic.Swarm.CREF.CliPure
