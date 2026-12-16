/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBinPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedFreshPure
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBobHistPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecCanonPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.ExplainOKPure
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj

/-!
# Fresh Pre-Key `recv` Accept Assembly

Discharges the `code = 0` accept branch of a fresh pre-key `recv` call.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots

cref_open
open Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.CliPure.RpkCli
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open DY.Libsignal.Composed.Refinement (opkRemovedIdx)
open DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn CoinSplit ExternContractsHoldCli cliEntryEvents cliExitEvents)

private theorem rpkRel_current_fields {pf : PreKeyFields} {sm : StateAndMessage}
    (hBin : RpkAcceptBin pf sm) (hlenA : (pf.baseKey.take 33).length = 33)
    {rr : RecordRec} (hrr : sm.state = recordBytes rr) :
    rr.current.aliceBaseKey = pf.baseKey.take 33 ∧
      rr.current.pendingKyberPreKey = none := by
  obtain ⟨_, _, _, hscope, hinv, hclamp, hsm⟩ := hBin.record
  obtain ⟨rr₀, hN, -, hcur₀, -, hkyb₀⟩ :=
    recvPrekey_accept_record hscope hinv hlenA hclamp hsm
  have hcur : TR.normPendingS rr.current = TR.normPendingS rr₀.current :=
    congrArg RecordRec.current (TR.recordBytes_injective (hrr.symm.trans hN))
  have hbk : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
    simpa [TR.normPendingS] using congrArg SessionRec.aliceBaseKey hcur
  have hkyb : (rr.current.pendingKyberPreKey.map fun p =>
      (p.1 ++ p.2, ([] : HwBytes))) = none := by
    have h := congrArg SessionRec.pendingKyberPreKey hcur
    simp only [TR.normPendingS] at h; rw [h, hkyb₀]; rfl
  refine ⟨hbk.trans (by rw [hcur₀]; rfl), ?_⟩
  cases hk : rr.current.pendingKyberPreKey with
  | none => rfl
  | some _ => rw [hk] at hkyb; simp at hkyb

private theorem rpk_accept_cRel {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {ok : Nat → Bool} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {opkUsed : Bool} {acc : List MachineEvent}
    {b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields} {d ct_wire pt : HwBytes}
    (hext : ExternContractsHoldCli interpretation)
    (hwf : ProtocolSetupWF r) (hSeq : S = compSemOf interpretation r)
    (hA : RpkAcceptHypsPure interpretation r S who ok records sent accepted opkUsed
      acc b sm pf d ct_wire pt)
    (hBin : RpkAcceptBin pf sm) (hTie : AcceptD.AcceptTieD interpretation r pf d pt sm) :
    PureCRel interpretation r S who ok
      (fun q => if q = r.bob then some sm.state else records q) sent
      (accepted ++ [pf.baseKey.take 33]) (acc ++ [.recv b, .rng d, .accept pt]) := by
  have hrel := hA.ready.2.1
  have hlenA : (pf.baseKey.take 33).length = 33 := by
    have h := hA.contract.baseKey_ok.1; simp only [List.length_drop] at h; omega
  have hooo' : COooAll (fun q => if q = r.bob then some sm.state else records q) :=
    cOOO_step_update hrel.oooAll
      (AcceptD.newOoo_of_acceptTieD hext.1 hwf hA.contract.baseKey_ok.1 hTie)
  have hbka' : BobRecordBaseKeyInAccepted r
      (fun q => if q = r.bob then some sm.state else records q)
      (accepted ++ [pf.baseKey.take 33]) := fun rr hrr => by
    simp only [↓reduceIte, Option.some.injEq] at hrr
    rw [(rpkRel_current_fields hBin hlenA hrr).1]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hbkn' : PureBobKyberNone r
      (fun q => if q = r.bob then some sm.state else records q) := fun rr hrr => by
    simp only [↓reduceIte, Option.some.injEq] at hrr
    exact (rpkRel_current_fields hBin hlenA hrr).2
  have hcanon : sm.state.length < 2 ^ 32 - 2 ^ 20 →
      TR.PureTRRecordCanon r r.bob sm.state :=
    AcceptD.recCanon_of_acceptTieD hext.1 hwf r.bob hA.contract.baseKey_ok.1 hTie
  obtain ⟨hlen0, hlow0⟩ := rpkBH_senderRatchetKey_len_notLow hext.1 hTie
  refine ⟨hooo', TR.sendsFit_append hrel.sendsFit (rpk_accept_sendsFit b d pt),
    hbka', hbkn', fun g ms hc => ?_⟩
  have hmp := hc.matched
  obtain ⟨ms₀, δ, rfl, hpre₀, hmatch⟩ :=
    matchedPrefix_split hmp (rpkA2_blockHead b d pt)
      (matchedPrefix_prefix_reachable hmp)
  have hc₀ : Clean interpretation r S who ok g ms₀ acc :=
    clean_prefix hpre₀.2.2.2.2.2.length_eq hc
  obtain ⟨⟨hrecs₀, ⟨hs₀, hns₀, ha1₀, ha2₀⟩, hch₀, hrole₀⟩, -⟩ :=
    hrel.clean g ms₀ hc₀
  have hB : XplBlock interpretation r S who g ms₀ δ acc
      [.recv b, .rng d, .accept pt] := ⟨hpre₀, hmp.2.1, hmatch⟩
  have hdf := rpk_deltaFaithful_of_roleFaithful rfl hB hmp.2.2.1 hA.who_cs
  have hrole' := rpk_roleSnapshots_accept hwf hB hdf hrole₀
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, _, hacc⟩, hpost⟩ :=
    xplInv_rpk hB hdf (rpkA2_blockShape b d pt)
  have hbs : BobStartBy r.bob m := (hacc (rpkA2_blockAccept b d pt)).resolve_right
    (rpk_noDecrypt_of_pathFaithful hA.contract.parse hA.fresh hB hpre hpost
      hmp.2.2.2.1 ⟨hs₀, hns₀, ha1₀, ha2₀⟩)
  have hbob : ∀ a kh regA mh pqIdx spqrMsgIdx shown,
      m = .bobStart r.bob a kh regA mh pqIdx spqrMsgIdx shown →
      ∃ w : BobStartOk (runTraceMoves r (ms₀ ++ pre)) r.bob a kh regA mh
          pqIdx spqrMsgIdx,
        RpkRecRel interpretation S g (runTraceMoves r ((ms₀ ++ pre) ++ [m])) r.bob
          (rpkR_finalSt w) sm.state ∧
        TR.TRKeyShape interpretation S g (rpkR_finalSt w) ∧
        gamma interpretation S g w.msg.ratchetKey =
          pf.inner.senderRatchetKey.bytes.toList := by
    intro a kh regA mh pqIdx spqrMsgIdx shown hm; subst hm
    have ha : a = r.alice := rpk_peer_eq_of_peerFaithful hmp.2.1.2.2.2.2.2.1
    subst ha
    obtain ⟨_, ⟨w⟩⟩ := rpkT_bobStart_block hB hpre
    have hG := rpkT1_glue_of_rep hext.1 hwf hSeq hA.contract.parse hA.contract.d_len
      hA.contract.opk_ok hB hpre w
      (rpk_not_kyberMismatchOn_of_clean hB hpre hpost w hA.contract.parse
        hc.not_readCollision)
      (rpk_rep_of_readFaithful hB hpre hpost w hmp.2.2.2.2.1)
      (rpk_skipped_fresh hB hpre w ha2₀ hA.contract.parse
        (hA.fresh pf hA.contract.parse))
    refine ⟨w, rpkT1_of_glue hext.1 hTie hA.state_lt shown hG, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [rpkR_finalSt, bobRatchetedSt]
      rw [(rpkT1_rng_eq hB hpre).2]; exact hA.contract.d_len
    · dsimp only [rpkR_finalSt, bobRatchetedSt]
      unfold DY.Libsignal.TripleRatchet.createChain DY.X25519.agree
        DY.Libsignal.TripleRatchet.kdfRk DY.Libsignal.TripleRatchet.hkdfBlock1
        DY.Libsignal.TripleRatchet.hkdfBlock2
      dsimp only; rw [TR.gamma_hmac]; exact TR.length_hmacWith _ _ _
    · dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [TR.gamma_serializedIk]; rfl
    · dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [TR.gamma_serializedIk]; rfl
    · rw [hG.their]
      exact (Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _
        hG.pkLen).symm
  have htieRec : TR.PureTRRecordStateInv interpretation r S (pureTrSlots r) g
      (ms₀ ++ pre ++ [m]) (fun q => if q = r.bob then some sm.state else none) :=
    rpkR_pureTieRec_reduce hbs hcanon fun a kh regA mh pqIdx spqrMsgIdx shown hm =>
      let ⟨w, hrr, hks, _⟩ := hbob a kh regA mh pqIdx spqrMsgIdx shown hm
      ⟨w, hrr, hks⟩
  have hch_step : TR.CHistStep.CHist interpretation r S g (ms₀ ++ pre ++ [m]) := by
    have hch_pre := XplQuiet.quiet_cHist (b2_quietPre hpre) hch₀
    cases m with
    | bobStart p a kh regA mh pqIdx spqrMsgIdx shown =>
      have hp_bob : p = r.bob := hbs; subst hp_bob
      obtain ⟨w, ⟨_, _, hrel', _, hnd', -⟩, -, hrk_eq⟩ :=
        hbob a kh regA mh pqIdx spqrMsgIdx shown rfl
      exact rpkBH_cHist_bobStart shown w hch_pre hrel' hnd'
        (hrk_eq ▸ hlen0) (hrk_eq ▸ hlow0)
    | _ => exact False.elim hbs
  obtain ⟨ek, hek, hγ⟩ := rpkT_tie_baseKey hA.contract.parse hB hpre hbs
  have hkeys : bobDoneBaseKeys (runTraceMoves r (ms₀ ++ (pre ++ m :: post))) =
      bobDoneBaseKeys (runTraceMoves r ms₀) ++ [ek] := by
    rw [XplQuiet.quiet_bobDoneBaseKeys (b2_quietPost hpost), hek,
      XplQuiet.quiet_bobDoneBaseKeys (b2_quietPre hpre)]
  refine ⟨⟨fun p bs hpb => ?_,
      ⟨by rw [hs₀, rpkA2_sentBodies], rpkA2_nsBound hB hpre hpost hbs hns₀, ?_, ?_⟩,
      ⟨XplQuiet.quiet_cHist (b2_quietPost hpost) hch_step, hrole'⟩⟩,
    fun rr hrr => by
      simp only [↓reduceIte, Option.some.injEq] at hrr
      rw [(rpkRel_current_fields hBin hlenA hrr).1]
      exact bks_bobStart hwf hA.contract.parse hB hpre hpost hbs hrole'⟩
  · by_cases hp : p = r.bob
    · subst hp; simp only [ite_true, Option.some.injEq] at hpb; subst hpb
      refine ⟨Or.inr rfl, fun h => by
        obtain ⟨_, _, _, _, _, _, hstN⟩ := hBin.record
        exact b2_encodeRecord_ne_nil _ (hstN ▸ h),
        Or.inl (XplQuiet.quiet_pureCRecRel (b2_quietPost hpost) (Or.inl htieRec))⟩
    · simp only [hp, ite_false] at hpb
      obtain ⟨hmem, hne, hcr⟩ := hrecs₀ p bs hpb
      exact ⟨hmem, hne,
        rpk_pureCRecRelH_mono (fun _ => rpkA2_frame hwf hB hpre hpost hbs hp) hcr⟩
  · rw [hkeys]; intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨ek', hmem, rfl⟩ := ha1₀ k hk
      exact ⟨ek', List.mem_append_left _ hmem, rfl⟩
    · exact ⟨ek, List.mem_append_right _ (List.mem_singleton_self _),
        (List.mem_singleton.1 hk).trans hγ.symm⟩
  · rw [hkeys]; intro ek' hek'
    rcases List.mem_append.1 hek' with hm | hm
    · exact List.mem_append_left _ (ha2₀ ek' hm)
    · rw [List.mem_singleton.1 hm, hγ]
      exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Reflexive `CoinSplit` on `[.recv c.stdin, .rng c.coins, .accept pt]`. -/
theorem coinSplit_rpkNew_accept {c : CliCall} {peer : Address}
    (hcmd : c.cmd = .recv peer) (hc_ne : c.coins ≠ []) (pt : HwBytes) :
    CoinSplit (cliEntryEvents c ++ cliExitEvents c 0 pt)
      [.recv c.stdin, .rng c.coins, .accept pt] := by
  simp only [cliEntryEvents, cliExitEvents, hcmd]
  change CoinSplit [.recv c.stdin, .rng c.coins, .accept pt]
    (.recv c.stdin :: ([c.coins].map MachineEvent.rng ++ [.accept pt]))
  exact CoinSplit.keep (fun _ h => nomatch h)
    (CoinSplit.split (fun _ hp => (List.mem_singleton.mp hp) ▸ hc_ne) (by simp)
      (CoinSplit.keep (fun _ h => nomatch h) CoinSplit.nil))

/-- Preserves `CReadyPure` and extends `MatchedPrefix` across an accepting fresh pre-key `recv`. -/
theorem rpkNew_accept_cReady {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t t' : CliTurn} {accepted : List HwBytes} {acc_hw : List MachineEvent}
    {b d ct_wire pt : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    (hext : ExternContractsHoldCli interp) (hwf : ProtocolSetupWF r) (hSeq : S = compSemOf interp r)
    (hwho : who[(callStarts acc_hw).length]? = some r.bob)
    (hready : CReadyPure interp r S who ok (t.leakRecords r) t.sent accepted (t.opkUsed r) acc_hw)
    (hhon : HonestIdentity interp r b)
    (hpqh : ∀ q, parsePreKeyWire b = some q → PqFromHonest t.sent q.message)
    (hfresh : ∀ q, parsePreKeyWire b = some q → q.baseKey.take 33 ∉ accepted)
    (hst_lt : sm.state.length < 2 ^ 64)
    (hcontract : RecvAcceptContractPure interp r (t.opkUsed r) b sm pf d ct_wire pt)
    (hBin : RpkAcceptBin pf sm) (hTie : AcceptD.AcceptTieD interp r pf d pt sm)
    (hsent' : t'.sent = t.sent)
    (hleak' : t'.leakRecords r = fun q => if q = r.bob then some sm.state else t.leakRecords r q)
    (hopk' : t'.opkUsed r = (t.opkUsed r || (sm.message[opkRemovedIdx]?).any (· != 0#8))) :
    ((∃ g ms, MatchedPrefix interp r S who g ms (acc_hw ++ [.recv b, .rng d, .accept pt])) ∨
      CollisionAt interp r S who ok (acc_hw ++ [.recv b, .rng d, .accept pt])) ∧
    (¬ CollisionAt interp r S who ok (acc_hw ++ [.recv b, .rng d, .accept pt]) →
      ok (callStarts acc_hw).length = true →
      CReadyPure interp r S who ok (t'.leakRecords r) t'.sent
        (accepted ++ [pf.baseKey.take 33]) (t'.opkUsed r)
        (acc_hw ++ [.recv b, .rng d, .accept pt])) := by
  have hA : RpkAcceptHypsPure interp r S who ok (t.leakRecords r) t.sent accepted (t.opkUsed r)
      acc_hw b sm pf d ct_wire pt :=
    ⟨hready, hwho, hhon, hpqh, hfresh, hst_lt, hcontract⟩
  have hxpl := slot_rpk_hxpl interp hext r hwf S (hSeq ▸ compSemOf_ready interp r hwf) hSeq
    who ok (t.leakRecords r) t.sent accepted (t.opkUsed r) acc_hw b sm pf d ct_wire pt hA
  refine ⟨?_, fun hcol hok => ⟨(hxpl hcol).2 hok,
    by rw [hleak', hsent']; exact rpk_accept_cRel hext hwf hSeq hA hBin hTie,
    by rw [hopk']; exact rpk_accept_cOpk hA⟩⟩
  by_cases hcol : CollisionAt interp r S who ok (acc_hw ++ [.recv b, .rng d, .accept pt])
  · exact Or.inr hcol
  · exact Or.inl (hxpl hcol).1

end Symbolic.Swarm.CREF.Cli.Slots
