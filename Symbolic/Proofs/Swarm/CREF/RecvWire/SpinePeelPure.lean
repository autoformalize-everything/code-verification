/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# `DoneOpkEkAk`, `IkmHolesKemK`, and `G1cAttackerBuiltSeedExcl'` for `RecvWire`

Proves `spineRkK_and_ikmHolesK`, `doneOpkEkAk_of_reachable`, `ikmHolesKemK_of_loggedIkmRk`, and
`g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32` (plus `rcv_abs_of_matchedPrefix` and
`rcv_abs_of_xplBlock`) on reachable composed traces.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure (a2b_memo_mem_computeMac_seed)

theorem rcv_resid_modelRun_pre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc blk) :
    ModelRun r₀ (ms₀ ++ pre) := by
  have hreach : (runTraceMoves r₀ (ms₀ ++ pre)).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
    rwa [← List.append_assoc, List.take_left] at h
  have h := hB.run; rw [← List.append_assoc] at h
  exact modelRun_prefix_of_reachable h hreach

theorem memo_mem_of_computeMac_seed (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (salt seed peerIk myIk wire : DY.Bytes)
    {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g seed).memo) :
    e ∈ (gamma' i S g
      (DY.Libsignal.TripleRatchet.computeMac (trMsgKeys salt seed).macKey peerIk myIk wire)).memo :=
  a2b_memo_mem_computeMac_seed i S g salt seed peerIk myIk wire he

theorem pqxdhIkm_tail_eq {a₁ b₁ e₁ a₂ b₂ e₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    {ss₁ ss₂ : DY.Bytes} (h : DY.Libsignal.PQXDH.pqxdhIkm a₁ b₁ e₁ d₁ ss₁ =
      DY.Libsignal.PQXDH.pqxdhIkm a₂ b₂ e₂ d₂ ss₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ := by
  unfold DY.Libsignal.PQXDH.pqxdhIkm at h
  obtain ⟨ha, h2⟩ := TR.G1.concat_injective (TR.G1.concat_injective h).2
  obtain ⟨hb, h3⟩ := TR.G1.concat_injective h2
  exact ⟨ha, hb, (TR.G1.concat_injective h3).1⟩

theorem spineRkK_and_ikmHolesK {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {b : Bool} {v : DY.Bytes} (hv : TR.G1.Spine.SpineRkK K B b v) :
    TR.G1.Spine.SpineRkK K (fun c ikm => B c ikm ∧ TR.G1.Spine.IkmHolesK K ikm) b v := by
  induction hv with
  | hsRk hB hI => exact .hsRk ⟨hB, hI⟩ hI
  | hsCk hB hI => exact .hsCk ⟨hB, hI⟩ hI
  | rkStep1 _ hRk hD ih => exact .rkStep1 ih hRk hD
  | rkStep2 _ hRk hD ih => exact .rkStep2 ih hRk hD
  | ckStep1 _ ih => exact .ckStep1 ih
  | ckStep2 _ ih => exact .ckStep2 ih

section DoneOpkEkAkProof

open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles
  pqxdhIkm pqxdhKdf agree serializedIk)
open DY.Libsignal.TripleRatchet (TREvent spqrA2B)
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompRatchet Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Proofs.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.Compress.CompPres (NonDonePQPres)

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

@[expose] def DoneOpkEkAk (tr : ExecTrace) : Prop :=
  (∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ o, opk = some o → o.AttackerKnows tr) ∧
  (∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ek.AttackerKnows tr)

private theorem doneOpkEkAk_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    (hd : DoneOpkEkAk tr) (e : E)
    (hne : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by rfl) :
    DoneOpkEkAk (tr.append e) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ hev o ho =>
    DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le tr e)
      (hd.1 _ _ _ _ _ _ _ _ _ _ _ (eventLoggedAt_append_other hev hne) o ho),
   fun _ _ _ _ _ _ _ _ _ _ _ hev =>
    DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le tr e)
      (hd.2 _ _ _ _ _ _ _ _ _ _ _ (eventLoggedAt_append_other hev hne))⟩

private theorem doneOpkEkAk_append_pq {tr : ExecTrace} (hd : DoneOpkEkAk tr) {ev : PQXDHEvent}
    (hAlice : ∀ a b ikA ikB spk pqpk opk ek ct keys o,
      ev = .AliceDone a b ikA ikB spk pqpk opk ek ct keys → opk = some o → o.AttackerKnows tr)
    (hBob : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev = .BobDone b a ikB ikA spk pqpk opk ek ct keys → ek.AttackerKnows tr) :
    DoneOpkEkAk (tr.append (PQEvE ev)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ hev o ho =>
    DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le tr _)
      ((eventLoggedAt_append_ev_iff.mp hev).elim
        (fun ⟨_, h⟩ => hd.1 _ _ _ _ _ _ _ _ _ _ _ h o ho)
        (fun ⟨_, heq⟩ => hAlice _ _ _ _ _ _ _ _ _ _ o heq ho)),
   fun _ _ _ _ _ _ _ _ _ _ _ hev =>
    DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le tr _)
      ((eventLoggedAt_append_ev_iff.mp hev).elim
        (fun ⟨_, h⟩ => hd.2 _ _ _ _ _ _ _ _ _ _ _ h)
        (fun ⟨_, heq⟩ => hBob _ _ _ _ _ _ _ _ _ _ heq))⟩

private theorem doneOpkEkAk_preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) :
    CompTrace.Preserves DoneOpkEkAk (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh) :=
  fun tr hd => CompStep.step_aliceStart a b idStateIdx regIdxB bh hd (doneOpkEkAk_append_other hd _)
    fun _ _ _ _ _ _ _ opk _ _ _ _ _ _ _ _ _ hopk _ _ =>
      have hd5 := doneOpkEkAk_append_other (doneOpkEkAk_append_other (doneOpkEkAk_append_other
        (doneOpkEkAk_append_other (doneOpkEkAk_append_other hd _) _) _) _) _
      have hle : tr ≤ _ := Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.le_trans _ _ _
        (Trace.append_le _ _) (Trace.le_trans _ _ _ (Trace.append_le _ _)
          (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _))))
      doneOpkEkAk_append_other (doneOpkEkAk_append_other (doneOpkEkAk_append_other
        (doneOpkEkAk_append_pq hd5
          (fun _ _ _ _ _ _ _ _ _ _ o heq ho => by
            injection heq with _ _ _ _ _ _ hopkEq _ _ _; subst hopkEq
            obtain ⟨_, _, hn⟩ := hopk o ho
            exact DY.Bytes.AttackerKnows_le _ _ _ hle
              (DY.Bytes.AttackerKnows.prove_from_base o tr hn.baseAttackerKnows))
          (fun _ _ _ _ _ _ _ _ _ _ heq => by cases heq)) _) _) _

private theorem doneOpkEkAk_preserves_bobStart (b a : Participant) (kh : BobKeyHandles)
    (regIdxA : Nat) (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves DoneOpkEkAk (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) :=
  fun tr hd => CompStep.step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hd
    (doneOpkEkAk_append_other hd _)
    (fun _ _ _ _ _ => doneOpkEkAk_append_other (doneOpkEkAk_append_other hd _) _)
    (fun _ _ _ _ _ _ _ => doneOpkEkAk_append_pq
      (doneOpkEkAk_append_other (doneOpkEkAk_append_other hd _) _)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h))
    fun _ _ _ _ _ _ ek _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hekNet _ _ _ _ _ _ _ hcons _ _ _ _ hle34 hd4 _ =>
      have hek4 : ek.AttackerKnows _ := DY.Bytes.AttackerKnows_le _ _ _
        (Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)) hle34)
        (DY.Bytes.AttackerKnows.prove_from_base ek tr hekNet.baseAttackerKnows)
      CompStep.step_decryptTail (P := DoneOpkEkAk) b _ _ _ _ _ _ _ _ _ hcons
        (doneOpkEkAk_append_other (doneOpkEkAk_append_other (doneOpkEkAk_append_other
          (doneOpkEkAk_append_pq hd4 (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ _ h => by
              injection h with _ _ _ _ _ _ _ hekEq _ _; exact hekEq ▸ hek4)) _) _) _)
        (fun _ _ _ _ _ _ ht => doneOpkEkAk_append_other ht _)
        (fun _ _ _ hs => doneOpkEkAk_append_other (doneOpkEkAk_append_other
          (doneOpkEkAk_append_other hs _) _) _)

theorem doneOpkEkAk_of_reachable {tr : ExecTrace} (hr : TR.G1.ReachableTrace tr) : DoneOpkEkAk tr :=
  let hND : NonDonePQPres DoneOpkEkAk :=
    { net := fun m h => doneOpkEkAk_append_other h (CompTrace.NetE m)
      rnd := fun n h => doneOpkEkAk_append_other h (CompTrace.RndE n)
      pqEv := fun ev hne h => doneOpkEkAk_append_pq h
        (fun _ _ _ _ _ _ _ _ _ _ _ heq => by subst heq; cases hne)
        (fun _ _ _ _ _ _ _ _ _ _ heq => by subst heq; cases hne) }
  hND.reachable_induction_trInert
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => by
        simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ _ _ _ _ _ h => by
        simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1] at h⟩
    (fun ev h => doneOpkEkAk_append_other h (CompTrace.TREvE ev))
    (fun p st h => doneOpkEkAk_append_other h (CompTrace.TRStE p st))
    (hND.registerIdentity fun p _ h => doneOpkEkAk_append_other h (CompTrace.PQStE p _))
    (hND.genSignedPrekey fun b _ h => doneOpkEkAk_append_other h (CompTrace.PQStE b _))
    (hND.genPQPrekey fun b _ h => doneOpkEkAk_append_other h (CompTrace.PQStE b _))
    (hND.genOneTimePrekey fun b _ h => doneOpkEkAk_append_other h (CompTrace.PQStE b _))
    doneOpkEkAk_preserves_aliceStart doneOpkEkAk_preserves_bobStart hr

theorem pqxdhKdf_inj_ikm {x y : DY.Bytes} (h : pqxdhKdf x = pqxdhKdf y) : x = y :=
  (TR.G1.kdfExtract_injective (TR.G1.kdfExtract_injective (congrArg HandshakeKeys.rk h)).1).2

unseal DY.Bytes in
private theorem kemLeaf_ne_concat_rw {ss l r : DY.Bytes} (hk : KemLeaf ss) :
    ss ≠ Concat.concat l r := by
  rcases hk with ⟨pk, e, rfl⟩ | ⟨sk, ct, rfl⟩ <;>
    exact fun h => DY.BytesView.pack_ne_pack_of_proj_none h

private theorem pqxdhIkm_opt_ss_eq_of_kemLeaf_rw
    {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    (hk₁ : KemLeaf ss₁) (hk₂ : KemLeaf ss₂)
    (h : pqxdhIkm a₁ b₁ e₁ d₁ ss₁ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂) :
    d₁ = d₂ ∧ ss₁ = ss₂ := by
  unfold pqxdhIkm at h
  have htail := (TR.G1.concat_injective (TR.G1.concat_injective (TR.G1.concat_injective
    (TR.G1.concat_injective h).2).2).2).2
  cases d₁ <;> cases d₂
  · exact ⟨rfl, htail⟩
  · exact False.elim (kemLeaf_ne_concat_rw hk₁ htail)
  · exact False.elim (kemLeaf_ne_concat_rw hk₂ htail.symm)
  · exact ⟨congrArg some (TR.G1.concat_injective htail).1, (TR.G1.concat_injective htail).2⟩

theorem ikmHolesKemK_of_loggedIkmRk (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {T : ExecTrace} (hT : TR.G1.ReachableTrace T)
    (hKem32 : TR.G1.Spine.AliceKemLen32 i S g T) {c : Bool} {ikm : DY.Bytes}
    (h : TR.G1.Spine.LoggedIkmRk T c ikm ∧ TR.G1.Spine.IkmHolesK (·.AttackerKnows T) ikm) :
    TR.G1.Spine.IkmHolesKemK i S g T ikm := by
  have hinv := spqrInv_of_reachable _ hT
  have hdok := doneOpkEkAk_of_reachable hT
  obtain ⟨⟨ev, hlog, hd⟩, ⟨a₁, b₁, e₁, d₁, ss₁, hikm₁, ha₁, hb₁, he₁, _⟩⟩ := h
  obtain ⟨j, hev⟩ := TR.G1.Spine.loggedPQEv_iff_eventLogged.mp hlog
  cases c with
  | false =>
    cases ev
    case AliceDone a b ikA ikB spk pqpk opk ek ct keys =>
      obtain ⟨pk, e, a₀, b₀, e₀, d₀, hct, hikm₀, hkeys₀, _, _, _, _⟩ := hd
      obtain ⟨rfl, rfl, rfl⟩ := pqxdhIkm_tail_eq (hikm₀.symm.trans hikm₁)
      obtain ⟨t, sA, rfl, _, _, _, _, hag, _⟩ := hinv.aliceDone a b ikA ikB spk pqpk opk ek ct keys j hev
      obtain ⟨rfl, rfl⟩ := Stage1Kyber.kemEncap_fst_inj (hct.symm.trans (congrArg Prod.fst hag))
      have hd₀Eq : d₀ = opk.map (agree · (randTerm t 32)) :=
        (pqxdhIkm_opt_ss_eq_of_kemLeaf_rw (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩)
          (pqxdhKdf_inj_ikm (hikm₀ ▸ hkeys₀.symm.trans (congrArg Prod.snd hag)))).1
      refine ⟨a₀, b₀, e₀, d₀, _, hikm₀, ha₁, hb₁, he₁, fun v hv => ?_,
        TR.G1.Spine.kemKnownFromTwin_of_aliceDone i S g hT hKem32 hev⟩
      obtain ⟨o, hopk, rfl⟩ := Option.map_eq_some_iff.mp (hd₀Eq ▸ hv)
      exact TR.G1.Spine.dhHoleK_agree t (hdok.1 a b ikA ikB spk pk opk ek ct keys (t + 5) hev o hopk)
    all_goals exact False.elim hd
  | true =>
    cases ev
    case BobDone b a ikB ikA spk pqpk opk ek ct keys =>
      obtain ⟨ss₀, a₀, b₀, e₀, d₀, hleaf₀, hikm₀, hkeys₀, _, _, _, _⟩ := hd
      obtain ⟨rfl, rfl, rfl⟩ := pqxdhIkm_tail_eq (hikm₀.symm.trans hikm₁)
      obtain ⟨_, _, sQ, _, ss, _, _, _, _, ⟨_, hsQ, _⟩, hpqpkEq, hopkAt, _, _, hssEq, hkeysEq, _, _⟩ :=
        hinv.bobDone b a ikB ikA spk pqpk opk ek ct keys j hev
      have hleaf : KemLeaf ss := by
        subst hssEq
        rcases hdec : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sQ ct) with _ | _
        · exact .inr ⟨sQ, ct, rfl⟩
        · obtain ⟨e', _, rfl⟩ := Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hdec
          exact .inl ⟨_, e', rfl⟩
      obtain ⟨hd₀Eq, hss₀Eq⟩ := pqxdhIkm_opt_ss_eq_of_kemLeaf_rw hleaf₀ hleaf
        (pqxdhKdf_inj_ikm (hikm₀ ▸ hkeys₀.symm.trans hkeysEq))
      subst hss₀Eq hssEq
      have hBobAk := TR.G1.Spine.bobDone_ct_pqpk_attackerKnows_of_reachable hT hev
      refine ⟨a₀, b₀, e₀, d₀, _, hikm₀, ha₁, hb₁, he₁, fun v hv => ?_,
        TR.G1.Spine.kemKnownFromTwin_bobKemShare i S g hT hKem32 hsQ hBobAk.1 (hpqpkEq ▸ hBobAk.2)⟩
      obtain ⟨x, ho, rfl⟩ := Option.map_eq_some_iff.mp (hd₀Eq ▸ hv)
      obtain ⟨t, rfl, _⟩ := hopkAt x ho
      exact TR.G1.Spine.dhHoleK_agree t (hdok.2 b a ikB ikA spk pqpk opk ek ct keys j hev)
    all_goals exact False.elim hd

end DoneOpkEkAkProof

theorem g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) {Q : DY.Bytes → Prop}
    (hQ : TR.G1.Spine.SeedSepAKRun interpretation r₀ S g ms Q)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms)) :
    TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms := by
  intro b t₀ msg₀ st₀ mkSeed _ hreach ht₀ hparse₀ _ hst₀ hseed hnk ⟨salt₁, inp₀, _, _, hmac₀, hinp_ak, hsh⟩
  have hrkAK := (TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg ht₀.1 hparse₀).1
  obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh, _, hmemo₀⟩ :=
    TR.G1.hmac_wire_attackerKnows_inv_memo interpretation r₀ S g ms hreach t₀ msg₀ hparse₀ st₀ salt₁
      mkSeed st₀.peerIk st₀.myIk inp₀ hseed hmac₀ hinp_ak hsh
  exact TR.G1.Spine.false_of_oneSidedPeelAK interpretation S g hreach hQ.down
    (ikmHolesKemK_of_loggedIkmRk interpretation S g hreach hKem32) (hQ.sep _ _)
    (spineRkK_and_ikmHolesK (TR.G1.Spine.spineRkK_recvSeed_runTrace hst₀ hrkAK hseed))
    (hQ.seed hst₀ hseed) hnk hseed₀_ak hmemo₀
    (fun _ he => memo_mem_of_computeMac_seed interpretation S g salt₁ mkSeed st₀.peerIk st₀.myIk msg₀.wire he)
    hseed₀_sh

private theorem rcv_abs_of_reach_kem32
    (interpretation : ExternInterpretation) {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} (hT : TR.G1.ReachableTrace (runTraceMoves r ms))
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r ms)) :
    TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g ms := by
  have hRkTwin : TR.G1.Spine.RkTwinStmt interpretation S g (runTraceMoves r ms) :=
    TR.G1.Spine.rkTwin interpretation S g hT
      (TR.G1.Spine.aliceBobTwin_of_reachable interpretation S g hT hKem32)
  exact g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32 interpretation r S g ms
    (TR.G1.Spine.seedSepAKRun_of interpretation r S g ms hT (TR.G1.Spine.recvLinkStored_of_reachable hT)
      hRkTwin (TR.G1.Spine.rkTwinStored interpretation S g hT)
      (TR.G1.Spine.rootTwin interpretation S g hT hKem32 hRkTwin)) hKem32

theorem rcv_abs_of_matchedPrefix
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms : List Move} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g ms τ) :
    TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g ms :=
  rcv_abs_of_reach_kem32 interpretation hmp.2.1.2.2.1.1 (TR.G1.Spine.aliceKemLen32_of_matchedPrefix hmp)

theorem rcv_abs_of_xplBlock (interpretation : ExternInterpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g (ms₀ ++ (pre ++ m :: post)) (acc ++ blk))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk) :
    TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g (ms₀ ++ pre) :=
  rcv_abs_of_reach_kem32 interpretation (rcv_resid_modelRun_pre hB).2.2.1.1
    fun t a b ikA ikB spk pqpk opk ek ct keys hev =>
      TR.G1.Spine.aliceKemLen32_of_matchedPrefix hmp t a b ikA ikB spk pqpk opk ek ct keys
        (Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_mono (by
          rw [← List.append_assoc, TR.runTrace_append (ms₁ := ms₀ ++ pre)]
          exact le_runMoves_fst (m :: post) _) hev)

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
