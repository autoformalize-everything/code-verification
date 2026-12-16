/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealPtAvoid
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridgePt
public import BugInjection.Proofs.Spec.Common443.WsIdx1CensusDefs

/-!
# Real-Primitive Prefix Cuts & `.send` Plaintext Non-Collision for `Cheval26WeakStateIdx1`

Generalizes `PtPrefixInv38`, `PtPrefixInv78b`, `CliBridgeBase`, and `CliBridgePt` from `compI0` to
arbitrary `(interp, W)` satisfying `CliSetupMatchesRealPinned`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtDead

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix40Enum (matchedPrefix_split_seg)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (coinSplit_nonRng_cons coinSplit_rng_cons)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvFresh
open Symbolic.BugInjection.Proofs.Common443.CompRX0Join
open Symbolic.BugInjection.Proofs.Common443.CompRX0NBSC38
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead35
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead78
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv35
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixReach
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv38
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78b
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtAvoid
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge
  (acceptAt callStarts_map_rng_append cliCoins0 cliCoins0_length cliCoins2 cliCoins2_eq_fast
   cliCoins2_inits_sub cliCoins4 cliCoins4_length cliTrace coinSplit_callStarts_eq init_blk_cut_eq
   init_draws_cliCoins0_eq init_draws_cliCoins4_eq map_rng_kind_local map_rng_snoc_send_kind_local
   send_blk_inits_of_xplBlock6)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace

attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem rpk_blk_bobStart_inv {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {τ₀ : List MachineEvent} {b_wire b_pt : HwBytes} {rs : List MachineEvent}
    {ms₀ δ : List Move} {p : PreKeyFields}
    (hrs : ∀ e ∈ rs, eventKind e = .rng)
    (hw : b_wire.head? = some 3#8)
    (hp : parsePreKeyWire b_wire = some p)
    (hnk : ¬ KnownBaseKey i r S g ms₀ p)
    (hB : XplBlock6 i r S g ms₀ δ τ₀ (.recv b_wire :: (rs ++ [.accept b_pt]))) :
    ∃ (pre₁ post₁ : List Move) (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
      (regIdxA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
      (spqrMsgIdx : UInt32) (shown : Nat) (b_rng : HwBytes),
      let m₀ := Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown
      let tr_pre := (runMoves pre₁ (runTraceMoves r ms₀)).1
      δ = pre₁ ++ m₀ :: post₁ ∧
      rs = [.rng b_rng] ∧
      (m₀.vis tr_pre).any (fun v => v.kind == .recv) = true ∧
      rngEntry (randTerm tr_pre.length 32) ∈ m₀.vis tr_pre ∧
      gamma i S g (randTerm tr_pre.length 32) = b_rng := by
  have hhead : ∀ e ∈ ((.recv b_wire :: (rs ++ [.accept b_pt])) : List MachineEvent).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp at he; subst he; exact Or.inl rfl
  have htail : ∀ e ∈ ((.recv b_wire :: (rs ++ [.accept b_pt])) : List MachineEvent).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; simp only [List.tail_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · rw [hrs e he]; exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by nofun, by nofun, by nofun⟩
  obtain ⟨pre₁, m, post₁, rfl, hpre, ⟨_, _, hm⟩, _⟩ := xpl6_oneMove hB hhead (by simp) htail
  set tr_pre := (runMoves pre₁ (runTraceMoves r ms₀)).1
  have hbob_eq := bobDoneBaseKeys_runMoves_of_movesFrom (runTraceMoves r ms₀) pre₁ hpre
  have hact : ActorIn ((moveActor m).getD r.bob) m := by
    unfold ActorIn; rcases moveActor m with _ | _ <;> simp
  obtain ⟨v_acc, hv_acc, hev_acc⟩ := xpl_forall₂_mem_left hm (.accept b_pt) (by simp)
  have hk_acc : v_acc.kind = .accept := by rw [xpl_kind_of_matches hev_acc]; rfl
  rcases xpl_accept_by m tr_pre hv_acc hk_acc hact with hbob | hdec
  · unfold BobStartBy at hbob
    cases m with
    | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown =>
      let m₀ := Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown
      obtain ⟨v₀, _, hv₀_match, _, hvu⟩ := xpl_forall₂_cons_left hm
      have hany_recv : (m₀.vis tr_pre).any (fun v => v.kind == .recv) = true :=
        List.any_eq_true.mpr ⟨v₀, by rw [hvu]; exact List.mem_cons_self, by rw [← hv₀_match.1]; rfl⟩
      obtain ⟨w⟩ := CompSetupSecrecy.bobStart_accept_ok hv_acc hk_acc
      have hm_next : m₀.next tr_pre = PtPrefixInv78a.bobStartTr tr_pre b a w :=
        PtPrefixInv78a.bobStart_next_eq w
      have hnr : newRandoms tr_pre (m₀.next tr_pre) = [(randTerm tr_pre.length 32, 32)] := by
        rw [hm_next]
        have hlt := PtPrefixInv78a.length_lt_bobStartTr w
        obtain ⟨k, hk⟩ : ∃ k, (PtPrefixInv78a.bobStartTr tr_pre b a w).length - tr_pre.length = k + 1 :=
          ⟨(PtPrefixInv78a.bobStartTr tr_pre b a w).length - tr_pre.length - 1, by omega⟩
        unfold newRandoms newIndices
        rw [hk, List.range'_succ, List.filterMap_cons, PtPrefixInv78a.at?_rnd_bobStartTr w tr_pre.length]
        simp only [↓reduceIte, Option.map_some, List.cons.injEq, true_and]
        rw [List.filterMap_eq_nil_iff]; intro j hj; rw [List.mem_range'_1] at hj
        have hj_ne : j ≠ tr_pre.length := by omega
        rw [PtPrefixInv78a.at?_rnd_bobStartTr w j]
        simp only [hj_ne, ↓reduceIte, Option.map_eq_none_iff]
        exact Symbolic.Swarm.CREF.at?_ge_length tr_pre (by omega)
      have hvis_eq := PtPrefixInv78b.bobStart_vis_eq tr_pre b a kh regIdxA mh pqIdx spqrMsgIdx shown
      change m₀.vis tr_pre = (bobVis tr_pre (m₀.next tr_pre) mh (bobOpkPk b kh tr_pre)).take shown at hvis_eq
      rw [hvis_eq] at hm hv_acc
      rcases hpt : receivedPlaintext tr_pre (m₀.next tr_pre) with _ | ptTerm
      · exfalso; have hv' := List.mem_of_mem_take hv_acc
        unfold bobVis at hv'; rw [hnr, hpt] at hv'
        simp only [List.map, Option.map, Option.toList, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl <;> cases hk_acc
      · unfold bobVis at hm hv_acc; rw [hnr, hpt] at hm hv_acc
        dsimp only [List.map, Option.map, Option.toList, List.cons_append, List.nil_append] at hm hv_acc
        have hsh3 : 3 ≤ shown := by
          rcases shown with _ | _ | _ | _ <;> simp at hv_acc
          · subst hv_acc; cases hk_acc
          · rcases hv_acc with rfl | rfl <;> cases hk_acc
          · omega
        rw [List.take_of_length_le hsh3] at hm
        rcases rs with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
        · have hlen := hm.length_eq; simp at hlen
        · have hk1 := hrs e₁ List.mem_cons_self
          cases e₁ with
          | rng d =>
            rcases hm with _ | ⟨_, _ | ⟨hm_rng, _⟩⟩
            have hd_eq : [gamma i S g (randTerm tr_pre.length 32)] = [d] := hm_rng.2
            refine ⟨pre₁, post₁, b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx, shown, d,
              rfl, rfl, hany_recv, ?_, (List.cons.inj hd_eq).1⟩
            rw [hvis_eq]; unfold bobVis; rw [hnr, hpt]
            dsimp only [List.map, Option.map, Option.toList, List.cons_append, List.nil_append]
            rw [List.take_of_length_le hsh3]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          | _ => cases hk1
        · have hlen := hm.length_eq; simp at hlen
    | _ => exact False.elim hbob
  · exfalso
    obtain ⟨v, _, hv, _, hvu⟩ := xpl_forall₂_cons_left hm
    have hv_mem : v ∈ m.vis tr_pre := by rw [hvu]; exact List.mem_cons_self ..
    have hvk : v.kind = .recv := hv.1.symm
    rw [xpl_vis_eq] at hv_mem
    rcases List.mem_append.1 hv_mem with hown | hexp
    · unfold DecryptBy at hdec
      cases m with
      | decrypt _ _ _ _ _ wrapped | decryptSkipped _ _ _ _ _ _ wrapped =>
        dsimp only [xpl_ownVis, decVis] at hown
        rcases List.mem_append.1 hown with h12 | h3
        · rcases List.mem_append.1 h12 with h1 | h2
          · obtain ⟨b_msg, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h1)
            cases wrapped
            · exact not_eventMatchesEntry_whisper_of_head i r S g b_wire [b_msg] none hw hv
            · refine preKeyInner_rejected_of_foreign i r S g b_wire p
                (sessionBaseKeys tr_pre _) [b_msg] none hp ?_ hv
              exact fun ek hek hbk =>
                hnk ⟨ek, hbob_eq ▸ mem_bobDoneBaseKeys_of_mem_sessionBaseKeys hek, hbk⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2; cases hvk
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h3); cases hvk
      | _ => exact False.elim hdec
    · have hk := xpl_exposures_kind hexp; rw [hvk] at hk; cases hk

theorem rpk_blk_cut_eq_real {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {τ₀ blk : List MachineEvent} {b_wire coins b_pt : HwBytes}
    {ms₀ δ ms_post : List Move} {p : PreKeyFields}
    (hcoins : coins.length = 32)
    (hcs_blk : CoinSplit [.recv b_wire, .rng coins, .accept b_pt] blk)
    (hw : b_wire.head? = some 3#8)
    (hp : parsePreKeyWire b_wire = some p)
    (hnk : ¬ KnownBaseKey i r S g ms₀ p)
    (hB : XplBlock6 i r S g ms₀ δ τ₀ blk)
    (hrng : RngLengthsFaithfulCli i r S g ((ms₀ ++ δ) ++ ms_post)) :
    blk = [.recv b_wire, .rng coins, .accept b_pt] := by
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs_blk
  obtain ⟨pieces, τ2, _, hp_pref, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  obtain ⟨τ3, rfl, hcs3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs2
  cases hcs3
  obtain ⟨pre₁, post₁, b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx, shown, d,
      hδ, hrs_eq, hany_recv, hrng_mem, hd_eq⟩ :=
    rpk_blk_bobStart_inv map_rng_kind_local hw hp hnk hB
  let m₀ := Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown
  have htr_eq : (runMoves pre₁ (runTraceMoves r ms₀)).1 = runTraceMoves r (ms₀ ++ pre₁) :=
    (CompPrefixInvStruct.runTrace_append r ms₀ pre₁).symm
  have hms_full : (ms₀ ++ δ) ++ ms_post = (ms₀ ++ pre₁) ++ (m₀ :: (post₁ ++ ms_post)) := by
    rw [hδ]; simp [m₀, List.append_assoc]
  let idx := (ms₀ ++ pre₁).length
  have hidx : ((ms₀ ++ δ) ++ ms_post)[idx]? = some m₀ := by
    rw [hms_full, List.getElem?_append_right (Nat.le_refl idx), Nat.sub_self]; rfl
  have htake : ((ms₀ ++ δ) ++ ms_post).take idx = ms₀ ++ pre₁ := by
    rw [hms_full, List.take_append_of_le_length (Nat.le_refl idx), List.take_length]
  have hd_len : d.length = 32 := by
    rw [← hd_eq]
    have hs := hrng idx m₀ hidx; rw [htake, ← htr_eq] at hs
    exact hs hany_recv (rngEntry _) _ hrng_mem rfl rfl rfl
  rcases pieces with _ | ⟨d0, _ | ⟨d1, rest⟩⟩ <;> simp at hrs_eq
  subst hrs_eq
  obtain ⟨rest_c, hcoins_eq⟩ := hp_pref
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hcoins_eq
  have hrest_nil : rest_c = [] := List.eq_nil_of_length_eq_zero (by
    have hcl := congrArg List.length hcoins_eq; rw [List.length_append, hd_len, hcoins] at hcl; omega)
  subst hrest_nil; rw [List.append_nil] at hcoins_eq; subst hcoins_eq; rfl

section Pt38And78

attribute [local irreducible] bundle0 call0Rng ptAt rngAt sendAt setupPublic setupSecret

def Pre38PrefixInvReal (i : ExternInterpretation) (r : Records) (S : Sem) (g : Ghost)
    (ms : List Move) (b : HwBytes) : Prop :=
  PqxdhSecretsInv r (runTraceMoves r ms) ∧
  (∀ ls ∈ storedStates r (runTraceMoves r ms),
    ∃ (tr₁ : ExecTrace) (a : Participant) (ikA : DY.Bytes) (hb : DY.Libsignal.PQXDH.BundleHandles),
      (ikA = setupSecret r 0 ∨ ikA = setupSecret r 1) ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv bundle0 :: call0Rng)
        (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
          (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb) ∧
      (ls = ⟨a, iniAliceStartState tr₁ r.bob
          (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)⟩ ∨
       ∃ (tr₂ : ExecTrace) (cl₁ : Nat),
         (cl₁ = 0 ∨ gamma i S g (randTerm (tr₂.length + 1) cl₁) ∈ (rngAt 36).inits) ∧
         ls = ⟨a, encSt tr₂ (iniAliceStartState tr₁ r.bob
           (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁⟩)) ∧
  (∀ v ∈ runVis r ms, v.kind = .send → ∀ u ∈ v.terms,
    PtAvoidFull i r S g ms b u ∨
    ∃ (tr₁ tr₂ : ExecTrace) (a : Participant) (ikA : DY.Bytes)
      (hb : DY.Libsignal.PQXDH.BundleHandles) (cl₁ : Nat),
      (ikA = setupSecret r 0 ∨ ikA = setupSecret r 1) ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv bundle0 :: call0Rng)
        (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
          (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb) ∧
      gamma i S g (randTerm tr₂.length 32) = ptAt 35 ∧
      (cl₁ = 0 ∨ gamma i S g (randTerm (tr₂.length + 1) cl₁) ∈ (rngAt 36).inits) ∧
      u = encOut tr₂ (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
        cl₁ (tr₂.length + 2)) ∧
  PtVisRandTermsInv (runVis r ms)

theorem ptAvoidFull_prefixTerms_of_pre38PrefixInv_real
    {i : ExternInterpretation} {W : CliHooks} {r : Records} {S : Sem}
    {g : Ghost} {ms : List Move} {b : HwBytes}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b = ptAt 38 ∨ b = ptAt 78)
    (hinv : Pre38PrefixInvReal i r S g ms b) :
    ∀ u ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms), PtAvoidFull i r S g ms b u := by
  obtain ⟨hb6, _, hb32⟩ := ptAt38_or_ptAt78_len hb
  have hrs_ek : ∀ e ∈ call0Rng.take 1, b.length < (Common443.Census443Defs.eventBytes e).length :=
    fun e he => Nat.lt_of_le_of_lt hb6 (call0Rng_take_1_gt_6 e he)
  have hrs_dhs : ∀ e ∈ call0Rng.drop 33, b.length < (Common443.Census443Defs.eventBytes e).length :=
    fun e he => Nat.lt_of_le_of_lt hb6 (call0Rng_drop_33_gt_6 e he)
  refine ptAvoidFull_prefixTerms ?_ ?_
    (ptAvoidFull_storedSecrets_of_inv hcompat hwf hb32 hinv.1)
    (ptAvoidFull_ptVis_of_randTermsInv hinv.2.2.2)
  · intro v hv hk u hu
    rcases hinv.2.2.1 v hv hk u hu with
      hav | ⟨tr₁, tr₂, a, ikA, hb_h, cl₁, hid, hm₀_vis, hpt_pin, hcpin, rfl⟩
    · exact hav
    · exact ptAvoidFull_encOut_of_aliceVis_real hlaws hhooks hcompat hwf hb hid hm₀_vis
        hrs_ek hrs_dhs (ptAvoidFull_randTerm_of_mem_rng36_inits_real hb hcpin) hpt_pin
  · intro ls hls
    obtain ⟨tr₁, a, ikA, hb_h, hid, hm₀_vis, rfl | ⟨tr₂, cl₁, hcpin, rfl⟩⟩ := hinv.2.1 ls hls
    · exact ptAvoidFull_iniAliceStartState_of_aliceVis_real hlaws hhooks hcompat hwf hb32
        hid hm₀_vis hrs_ek hrs_dhs
    · exact ptAvoidFull_encSt_of_aliceVis_real hlaws hhooks hcompat hwf hb32 hid hm₀_vis
        hrs_ek hrs_dhs (ptAvoidFull_randTerm_of_mem_rng36_inits_real hb hcpin)

theorem pia_x0_decomp_rs_real {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {bun : HwBytes} {rs rs₁ : List MachineEvent} {pt w : HwBytes}
    (hNe : r.alice ≠ r.bob) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      ((.recv bun :: rs) ++ (.pt pt :: (rs₁ ++ [.send w]))))
    (hrs_len : rs.length = 34) (hrs_kind : ∀ e ∈ rs, eventKind e = .rng)
    (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng)
    (hbun4 : bun[4]? ≠ some 1#8)
    (hw : w.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) :
    ∃ (pre : List Move) (a : Participant) (idS : Nat) (hb : DY.Libsignal.PQXDH.BundleHandles)
      (shown : Nat) (mid : List Move) (cl e c' : Nat) (post : List Move) (ikA : DY.Bytes)
      (tr₁ tr₂ : ExecTrace) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
      (stA : DY.Libsignal.TripleRatchet.TRState),
      tr₁ = (runMoves pre (setupTrace r)).1 ∧
      o = iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none ∧
      stA = iniAliceStartState tr₁ r.bob o ∧
      tr₂ = (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁)).1 ∧
      ms = pre ++ .aliceStart a r.bob idS 6 hb shown :: mid ++
        .encrypt a (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post ∧
      (ikA = setupSecret r 0 ∨ ikA = setupSecret r 1) ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
        (aliceVis tr₁ ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁) hb) ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.pt pt :: (rs₁ ++ [.send w]))
        (encVis tr₂ (encNextTr tr₂ a (tr₁.length + 8) stA cl (tr₂.length + 2)) (some (e, c')) true) ∧
      (Move.aliceStart a r.bob idS 6 hb shown).next tr₁ = iniAliceStartTr tr₁ a r.bob o ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre ∧
      MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁) mid ∧
      MovesFrom InvisibleNoEffect
        ((Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post := by
  let blk₁ : List MachineEvent := .recv bun :: rs
  let blk₂ : List MachineEvent := .pt pt :: (rs₁ ++ [.send w])
  have hhead₂ : ∀ e ∈ blk₂.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [blk₂] at he; subst he; exact Or.inr rfl
  obtain ⟨ms₁, δ₂, hms, hmp₁, hfor₂⟩ :=
    matchedPrefix6_split hmp hhead₂ (matchedPrefix6_prefix_reachable hmp)
  have hB₂ : XplBlock6 i r S g ms₁ δ₂ blk₁ blk₂ := ⟨hmp₁, hms ▸ hmp.2.1, hfor₂⟩
  have hhead₁ : ∀ e ∈ blk₁.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [blk₁] at he; subst he; exact Or.inl rfl
  have hmp₁' : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₁ ([] ++ blk₁) := by simpa using hmp₁
  obtain ⟨ms₀, δ₁, hms₁, hmp₀, hfor₁⟩ :=
    matchedPrefix6_split hmp₁' hhead₁ (matchedPrefix6_prefix_reachable hmp₁')
  have hB₁ : XplBlock6 i r S g ms₀ δ₁ [] blk₁ := ⟨hmp₀, hms₁ ▸ hmp₁.2.1, hfor₁⟩
  have htail₁ : ∀ e ∈ blk₁.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; rw [hrs_kind e he]; decide
  obtain ⟨pre₁, m₀, post₁, rfl, hpre₁, ⟨hs₀, ha₀, hm₀⟩, hpost₁⟩ :=
    xpl6_oneMove hB₁ hhead₁ (by simp [blk₁]) htail₁
  have htail₂ : ∀ e ∈ blk₂.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; simp only [blk₂, List.tail_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl <;> [rw [hrs₁_kind e he]; dsimp [eventKind]] <;> decide
  obtain ⟨pre₂, m₁, post₂, rfl, hpre₂, ⟨_, _, hm₁⟩, hpost₂⟩ :=
    xpl6_oneMove hB₂ hhead₂ (by simp [blk₂]) htail₂
  let pre := ms₀ ++ pre₁; let mid := post₁ ++ pre₂; let tr₁ := (runMoves pre (setupTrace r)).1
  have htr₁_eq : (runMoves pre₁ (runTraceMoves r ms₀)).1 = tr₁ := by
    dsimp [tr₁, pre]; rw [runMoves_append_fst, ← xpl_runTrace_eq]
  rw [htr₁_eq] at ha₀ hm₀ hpost₁
  have hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre := by
    rw [movesFrom_append, ← xpl_runTrace_eq]
    exact ⟨BobDone.movesFrom_invisibleNoEffect_of_matchedPrefix_nil hmp₀, hpre₁⟩
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  have hms₁_eq : ms₁ = pre ++ m₀ :: post₁ := by simp [hms₁, pre, List.append_assoc]
  have hrun_ms₁ : runTraceMoves r ms₁ = (runMoves post₁ (m₀.next tr₁)).1 := by
    rw [hms₁_eq, xpl_runTrace_eq, runMoves_append_fst, runMoves_cons_fst]
  have htr₂_eq : (runMoves pre₂ (runTraceMoves r ms₁)).1 = tr₂ := by
    dsimp [tr₂, mid]; rw [runMoves_append_fst, ← hrun_ms₁]
  rw [htr₂_eq] at hm₁ hpost₂
  have hmid : MovesFrom InvisibleNoEffect (m₀.next tr₁) mid := by
    rw [movesFrom_append, ← hrun_ms₁]; exact ⟨hpost₁, hpre₂⟩
  obtain ⟨me, sIdx, cl, pq, wrap, rfl, hls, hwrap_none, hm₁_vis⟩ := invert_send_rs_move_opt hm₁
  rcases wrap with _ | ⟨e, c'⟩
  · exact absurd (hwrap_none rfl) hw
  have hneff : ¬ NoSessionEffect tr₁ m₀ := by
    intro heff
    have hno₁ : NoTRState tr₁ := noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre
    have hno₂ : NoTRState tr₂ :=
      noTRState_of_movesFrom_invisibleNoEffect (noTRState_of_noSessionEffect hno₁ heff) hmid
    exact hls (encrypt_lastSent_none_of_noTRState hno₂ me sIdx cl pq (some (e, c')))
  obtain ⟨a, b, idS, regB, hb, shown, rfl, _, hdone, hm₀_vis⟩ :=
    invert_ini_move_of_not_noSessionEffect hs₀ ha₀ hm₀ hrs_len hrs_kind hneff
  have hms_eq : ms = pre ++ .aliceStart a b idS regB hb shown :: mid ++
      .encrypt me sIdx cl pq (some (e, c')) :: post₂ := by
    simp [hms, hms₁, pre, mid, List.append_assoc]
  have hms_split : ms = pre ++ (.aliceStart a b idS regB hb shown :: mid ++
      .encrypt me sIdx cl pq (some (e, c')) :: post₂) := by simp [hms_eq, List.append_assoc]
  have hreach₁ : tr₁.Reachable reachability := by
    change (runMoves pre (setupTrace r)).1.Reachable reachability
    rw [← xpl_runTrace_eq]; exact matchedPrefix6_prefix_reachable hmp pre _ hms_split
  have hs_pre : ∀ m ∈ pre, m.isSetup = false :=
    fun m hm => hmp.2.1.2.1 m (by rw [hms_split]; exact List.mem_append_left _ hm)
  have ha_pre : MovesAnchored pre (setupTrace r) := by
    have ha_all := hmp.2.1.2.2.1.2.1; rw [hms_split] at ha_all
    exact (movesAnchored_append' pre _ (setupTrace r) ha_all).1
  have hnb_pre : CompSetupSecrecy.NoBrk r pre :=
    CompSetupSecrecy.noBrk_of_le
      (by rw [hms_split, CompPrefixInvStruct.runTrace_append r pre]; exact Symbolic.Swarm.CREF.runMoves_le _ _) hnb
  obtain ⟨rfl, rfl, _, _, ikA, _, _, hdisj, _, _, _, _, _, _, _, hnext₀⟩ :=
    pia_bundle_inv hNe hnb_pre hs_pre ha_pre hpre hreach₁ hdone hm₀_vis hbun4
  rw [CompRX0NBSC38.aliceStartTrOfOut_eq_ini, CompRX0Join.aliceOut_eq_iniAliceOut] at hnext₀
  have hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1 := by
    rcases hdisj with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> [exact .inl h; exact .inr h]
  let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let stA := iniAliceStartState tr₁ r.bob o
  have hown : ownSaltsFrom (setupTrace r) ms = true := hmp.2.1.2.2.2.2.1
  have hntr : NoTRState tr₁ := noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre
  have hek₁ : NetMsgAt o.ek (tr₁.length + 3) ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁) := by
    rw [hnext₀]; exact netMsgAt_ek_iniAliceStartTr _ _ _ _
  have hct₁ : NetMsgAt o.ct (tr₁.length + 4) ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁) := by
    rw [hnext₀]; exact netMsgAt_ct_iniAliceStartTr _ _ _ _
  have hst₁ : ∀ j : Nat,
      (((Move.aliceStart a r.bob idS 6 hb shown).next tr₁).at? j : Option TRStEntry) =
        if j = tr₁.length + 8 then some (TRStE a stA) else none := by
    rw [hnext₀]; exact at?_trSt_iniAliceStartTr_of_noTRState hntr _ _ _
  obtain ⟨_, hme, hsIdx, hpq, _, hnext₁, _, _, _, _, _, _, _, _, _, _⟩ :=
    pia_enc_inv (stA := stA) hms_eq hpre hmid hpost₂ hown hek₁ hct₁ hst₁ hls
  subst hme hsIdx hpq; rw [hnext₁] at hm₁_vis
  exact ⟨pre, me, idS, hb, shown, mid, cl, e, c', post₂, ikA, tr₁, tr₂, o, stA,
    rfl, rfl, rfl, rfl, hms_eq, hid, hm₀_vis, hm₁_vis, hnext₀, hpre, hmid, hpost₂⟩

theorem take38_inv_cref_rs_real {i : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {rs₁ : List MachineEvent} {b : HwBytes}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng)
    (hrs₁_inits : ∀ c, .rng c ∈ rs₁ → c ∈ (rngAt 36).inits)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      ((.recv bundle0 :: call0Rng) ++ (.pt (ptAt 35) :: (rs₁ ++ [.send (sendAt 37)]))))
    (hb : b = ptAt 38 ∨ b = ptAt 78) :
    RunRandSafe g b (runTraceMoves r ms) ∧ NoSKS (runTraceMoves r ms) ∧
    Pre38PrefixInvReal i r S g ms b ∧ (∀ v ∈ runVis r ms, v.kind ≠ .leak) ∧
    (∀ u : DY.Bytes, (runTraceMoves r ms).BaseAttackerKnows u → PtAvoidFull i r S g ms b u) ∧
    (∀ u ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms), PtAvoidFull i r S g ms b u) := by
  have hNe : r.alice ≠ r.bob := hwf.1
  obtain ⟨hb6, _, hb32⟩ := ptAt38_or_ptAt78_len hb
  have hc : Compat i r S g := hmp.1
  have hmr : ModelRun r ms := hmp.2.1
  obtain ⟨pre, a, idS, hb_h, shown, mid, cl, e, c', post, ikA, tr₁, tr₂, o, stA,
      htr₁, ho, hstA, htr₂, hms, hid, hvis₀, hm₁, hm₀, hpre, hmid, hpost⟩ :=
    pia_x0_decomp_rs_real hNe hnb hmp call0Rng_length call0Rng_kind hrs₁_kind
      bundle0_byte4_ne_one sendAt37_head_ne_whisper
  clear hmp
  have hns : ∀ m ∈ ms, m.isSetup = false := hmr.2.1
  have hanc : MovesAnchored ms (setupTrace r) := hmr.2.2.1.2.1
  have hvA : List.Forall₂ (EventMatchesEntry i r S g) (.recv bundle0 :: call0Rng)
      (aliceVis tr₁ (CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob o) hb_h) := by
    rw [← hm₀]; exact hvis₀
  have henc := encrypt_next_split38_eq_gen (cl := cl) (some (e, c')) hm₀ hmid htr₂
  have htr : runTraceMoves r ms =
      (runMoves post ((Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂)).1 := by
    subst htr₁ htr₂ hms; rw [xpl_runTrace_eq]; simp only [runMoves_append_fst, runMoves]
  have hrs : RunRandSafe g b (runTraceMoves r ms) := by
    rw [hms] at hanc hns
    obtain ⟨hanc01, hanc1⟩ := movesAnchored_append' _ _ _ hanc
    obtain ⟨hancP, hanc0⟩ := movesAnchored_append' _ _ _ hanc01
    have hancPost : MovesAnchored post
        ((Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) := by
      have h := hanc1.2; rw [runMoves_append_fst, ← htr₁] at h
      have h2 : (runMoves (Move.aliceStart a r.bob idS 6 hb_h shown :: mid) tr₁).1 = tr₂ := by
        rw [htr₂]; rfl
      rw [h2] at h; exact h
    have hancMid : MovesAnchored mid ((Move.aliceStart a r.bob idS 6 hb_h shown).next tr₁) := by
      rw [htr₁]; exact hanc0.2
    have hnsPre : ∀ m ∈ pre, m.isSetup = false := fun m hm => hns m (by simp [hm])
    have hnsMid : ∀ m ∈ mid, m.isSetup = false := fun m hm => hns m (by simp [hm])
    have hnsPost : ∀ m ∈ post, m.isSetup = false := fun m hm => hns m (by simp [hm])
    have hek_safe : ∀ ev ∈ call0Rng.take 1, AesSafe b (eventBytes ev) := by
      intro ev hev; refine aesSafe_of_len hb6 ?_ (call0Rng_take_1_ne_16 ev hev)
      rw [eventBytes_eq_census443]; exact call0Rng_take_1_gt_6 ev hev
    have hdhs_safe : ∀ ev ∈ call0Rng.drop 33, AesSafe b (eventBytes ev) := by
      intro ev hev; refine aesSafe_of_len hb6 ?_ (call0Rng_drop_33_ne_16 ev hev)
      rw [eventBytes_eq_census443]; exact call0Rng_drop_33_gt_6 ev hev
    have hpt_safe : AesSafe b (ptAt 35) := by rw [ptAt35_eq_compAesPt1]; exact aesSafe_compAesPt1 hb
    have hc_safe : ∀ c, .rng c ∈ rs₁ → AesSafe b c :=
      fun c hc => mem_rng36_inits_ne_and_perm_ne hb (hrs₁_inits c hc)
    have hA := aliceDraws_aesSafe hb6 hvA hek_safe hdhs_safe
    have hE := encDraws_aesSafe_rs hrs₁_kind hm₁ hpt_safe hc_safe
    intro j n hj hn; rw [htr] at hj; have hj1 := randAt_of_runMoves post _ hpost hancPost hnsPost hj
    rcases randAt_or_mem_next hj1 with hj2 | hmem
    · rw [htr₂] at hj2; have hj3 := randAt_of_runMoves mid _ hmid hancMid hnsMid hj2
      rcases randAt_or_mem_next hj3 with hj4 | hmem
      · rw [htr₁] at hj4; exact aesSafe_setup hc hwf hb6 (randAt_of_runMoves pre _ hpre hancP hnsPre hj4) hn
      · rw [hm₀] at hmem; exact aesSafe_of_mem_newRandoms hA hmem hn
    · rw [henc, ← hstA] at hmem; exact aesSafe_of_mem_newRandoms hE hmem hn
  have hsks : NoSKS (runTraceMoves r ms) := by
    have h₁ : NoSKS tr₁ := by rw [htr₁]; exact noSKS_of_movesFrom_invisibleNoEffect (noSKS_setupTrace r) hpre
    have h₂ : NoSKS tr₂ := by
      rw [htr₂]; refine noSKS_of_movesFrom_invisibleNoEffect ?_ hmid; rw [hm₀]; exact noSKS_iniAliceStartTr h₁ _ _ _
    rw [htr]; refine noSKS_of_movesFrom_invisibleNoEffect ?_ hpost; rw [henc]; exact noSKS_encNextTr h₂ _ _ _ _ _
  obtain ⟨hpt_pin, hcl_cases⟩ := encVis_rs_cases hrs₁_kind hm₁
  have hcpin : cl = 0 ∨ gamma i S g (randTerm (tr₂.length + 1) cl) ∈ (rngAt 36).inits := by
    rcases hcl_cases with ⟨hcl0, _⟩ | ⟨_, c, hrs₁_eq, hpin⟩
    · exact Or.inl hcl0
    · refine Or.inr ?_; rw [(List.cons.inj hpin).1]; exact hrs₁_inits c (by rw [hrs₁_eq]; simp)
  have hrs_ek : ∀ ev ∈ call0Rng.take 1, b.length < (Census443Defs.eventBytes ev).length :=
    fun ev hev => Nat.lt_of_le_of_lt hb6 (call0Rng_take_1_gt_6 ev hev)
  have hrs_dhs : ∀ ev ∈ call0Rng.drop 33, b.length < (Census443Defs.eventBytes ev).length :=
    fun ev hev => Nat.lt_of_le_of_lt hb6 (call0Rng_drop_33_gt_6 ev hev)
  have hst : ∀ ls ∈ storedStates r (runTraceMoves r ms), PtAvoidFull i r S g ms b (Comparse.serialize ls) := by
    intro ls hls; subst htr₁ htr₂ hms ho hstA
    rcases storedStates_split38_cases_gen hpre hmid hpost hm₀ hls with h | h <;> rw [h]
    · exact ptAvoidFull_iniAliceStartState_of_aliceVis_real hlaws hhooks hc hwf hb32 hid hvA hrs_ek hrs_dhs
    · exact ptAvoidFull_encSt_of_aliceVis_real hlaws hhooks hc hwf hb32 hid hvA hrs_ek hrs_dhs
        (ptAvoidFull_randTerm_of_mem_rng36_inits_real hb hcpin)
  have hnoleak : ∀ v ∈ runVis r ms, v.kind ≠ .leak := by
    subst htr₁ htr₂ hms; exact vis_kind_ne_leak_split38_gen hNe hpre hmid hpost
  have hbase := hbase_of_runFacts_no_leak_real hlaws hhooks hmr hc hwf hb hst hsks hnoleak hnb hrs
  have hinv : Pre38PrefixInvReal i r S g ms b := by
    refine ⟨PtPrefixInv35.storedSecrets_inv_of_no_setup hwf hmr.2.1 hmr.2.2.1.1, ?_, ?_, ?_⟩
    · intro ls hls; subst htr₁ htr₂ hms ho hstA
      rcases storedStates_split38_cases_gen hpre hmid hpost hm₀ hls with h | h
      · exact ⟨_, a, ikA, hb_h, hid, hvA, .inl h⟩
      · exact ⟨_, a, ikA, hb_h, hid, hvA, .inr ⟨_, cl, hcpin, h⟩⟩
    · intro v hv hk u hu; subst htr₁ htr₂ hms ho hstA
      rcases send_terms_split38_mem_wrap_gen hNe hpre hmid hpost hm₀ hv hk hu with hr | he
      · exact .inl (ptAvoidFull_of_attackerKnows hbase
          (attackerKnows_of_mem_received (tr₂_le_runTrace_split38 r pre mid post _ _) hr))
      · exact .inr ⟨_, _, a, ikA, hb_h, cl, hid, hvA, hpt_pin, hcpin, he⟩
    · intro v hv hk u hu; subst htr₁ htr₂ hms
      exact ⟨_, 32, pt_terms_split38_mem_gen hNe hpre hmid hpost hm₀ hv hk hu⟩
  exact ⟨hrs, hsks, hinv, hnoleak, hbase,
    ptAvoidFull_prefixTerms_of_pre38PrefixInv_real hlaws hhooks hc hwf hb hinv⟩

theorem ptAvoidFull_randTerm_of_mem_rep64_inits_real {i : ExternInterpretation}
    {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} {idx sz : Nat}
    (hb : b = ptAt 38 ∨ b = ptAt 78)
    (h : sz = 0 ∨ gamma i S g (randTerm idx sz) ∈ cliCoins2Fast.inits) :
    PtAvoidFull i r S g ms b (randTerm idx sz) := by
  by_cases hsz : sz = 0
  · exact ptAvoidFull_randTerm_ne (.inl hsz)
  · have hc := h.resolve_left hsz
    rw [gamma_randTerm_eq_σ idx sz hsz] at hc
    exact ptAvoidFull_randTerm_ne (.inr (mem_rep64_inits_ne_and_perm_ne hb hc).1)

private theorem noBrk_append_left_local {r : Records} {ms₁ ms₂ : List Move}
    (hnb : CompSetupSecrecy.NoBrk r (ms₁ ++ ms₂)) : CompSetupSecrecy.NoBrk r ms₁ :=
  CompSetupSecrecy.noBrk_of_le
    (by rw [CompPrefixInvStruct.runTrace_append]; exact Symbolic.Swarm.CREF.runMoves_le _ _) hnb

theorem step38_to_40_plus_invisible_rs_real
    {i : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ms₃₈ pre₂ mid₃ : List Move} {m₂ : Move}
    {rs₁ rs₂ : List MachineEvent}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hwf : RecordsWF r) (hnb' : CompSetupSecrecy.NoBrk r (ms₃₈ ++ pre₂ ++ m₂ :: mid₃))
    (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng)
    (hrs₁_inits : ∀ c, .rng c ∈ rs₁ → c ∈ (rngAt 36).inits)
    (hrs₂_kind : ∀ e ∈ rs₂, eventKind e = .rng)
    (hrs₂_inits : ∀ c, .rng c ∈ rs₂ → c ∈ cliCoins2Fast.inits)
    (hmp38 : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₃₈
      ((.recv bundle0 :: call0Rng) ++ (.pt (ptAt 35) :: (rs₁ ++ [.send (sendAt 37)]))))
    (hpre₂ : MovesFrom InvisibleNoEffect (runTraceMoves r ms₃₈) pre₂)
    (hm₂_vis : List.Forall₂ (EventMatchesEntry i r S g)
      (.pt (ptAt 38) :: (rs₂ ++ [.send (sendAt 39)]))
      (m₂.vis (runTraceMoves r (ms₃₈ ++ pre₂))))
    (hmid₃ : MovesFrom InvisibleNoEffect (m₂.next (runTraceMoves r (ms₃₈ ++ pre₂))) mid₃)
    (hmr' : ModelRun r (ms₃₈ ++ pre₂ ++ m₂ :: mid₃)) :
    let ms' := ms₃₈ ++ pre₂ ++ m₂ :: mid₃
    (∀ ls ∈ storedStates r (runTraceMoves r ms'), PtAvoidFull i r S g ms' (ptAt 78) (Comparse.serialize ls)) ∧
    (∀ u : DY.Bytes, (runTraceMoves r ms').BaseAttackerKnows u → PtAvoidFull i r S g ms' (ptAt 78) u) ∧
    (∀ v ∈ runVis r ms', v.kind = .send → ∀ u ∈ v.terms, PtAvoidFull i r S g ms' (ptAt 78) u) ∧
    PtVisRandTermsInv (runVis r ms') ∧ (∀ v ∈ runVis r ms', v.kind ≠ .leak) := by
  dsimp only
  let ms' := ms₃₈ ++ pre₂ ++ m₂ :: mid₃
  let tr₃ := runTraceMoves r (ms₃₈ ++ pre₂)
  have hnb38 : CompSetupSecrecy.NoBrk r ms₃₈ := noBrk_append_left_local (noBrk_append_left_local hnb')
  have hc : Compat i r S g := hmp38.1
  obtain ⟨hb6, _, hb32⟩ := ptAt38_or_ptAt78_len (.inr rfl)
  have hrs_ek : ∀ ev ∈ call0Rng.take 1, (ptAt 78).length < (Census443Defs.eventBytes ev).length :=
    fun ev hev => Nat.lt_of_le_of_lt hb6 (call0Rng_take_1_gt_6 ev hev)
  have hrs_dhs : ∀ ev ∈ call0Rng.drop 33, (ptAt 78).length < (Census443Defs.eventBytes ev).length :=
    fun ev hev => Nat.lt_of_le_of_lt hb6 (call0Rng_drop_33_gt_6 ev hev)
  obtain ⟨hrs38, hsks38, hinv38, hnoleak38, _, _⟩ :=
    take38_inv_cref_rs_real hlaws hhooks hwf hnb38 hrs₁_kind hrs₁_inits hmp38 (.inr rfl)
  obtain ⟨me₂, sIdx₂, cl₂, pq₂, wrap₂, rfl, hls₂, _, hm₂_enc⟩ := invert_send_rs_move_opt hm₂_vis
  obtain ⟨st₂, hat₂, hns₂⟩ := encrypt_state_of_lastSent_ne_none hls₂
  have hpq₂ : pq₂ = tr₃.length + 2 := by
    change pq₂ = (runTraceMoves r (ms₃₈ ++ pre₂)).length + 2
    rw [xpl_runTrace_eq]; exact pq_eq_of_ownSaltsFrom_split hmr'.2.2.2.2.1 rfl
  have henc₂ := encrypt_next_eq_encNextTr_of_ownSalt (cl := cl₂) (wrap := wrap₂) hat₂ hns₂ hpq₂
  rw [henc₂] at hm₂_enc
  obtain ⟨hpt₂, hcl₂_cases⟩ := encVis_rs_cases hrs₂_kind hm₂_enc
  have hcpin₂ : cl₂ = 0 ∨ gamma i S g (randTerm (tr₃.length + 1) cl₂) ∈ cliCoins2Fast.inits := by
    rcases hcl₂_cases with ⟨hcl0, _⟩ | ⟨_, c, hrs₂_eq, hpin⟩
    · exact Or.inl hcl0
    · refine Or.inr ?_; rw [(List.cons.inj hpin).1]; exact hrs₂_inits c (by rw [hrs₂_eq]; simp)
  have hcoin₂ : PtAvoidFull i r S g ms' (ptAt 78) (randTerm (tr₃.length + 1) cl₂) :=
    ptAvoidFull_randTerm_of_mem_rep64_inits_real (.inr rfl) hcpin₂
  have hat₂_38 : ((runTraceMoves r ms₃₈).at? sIdx₂ : Option TRStEntry) = some (TRStE me₂ st₂) := by
    have h := hat₂; change ((runTraceMoves r (ms₃₈ ++ pre₂)).at? sIdx₂ : Option TRStEntry) = _ at h
    rwa [CompPrefixInvStruct.runTrace_append, at?_trSt_of_movesFrom_invisibleNoEffect hpre₂ sIdx₂] at h
  have hst₂_mem := mem_storedStates_of_at?_trSt hat₂_38
  have hst38_ms' : ∀ ls ∈ storedStates r (runTraceMoves r ms₃₈),
      PtAvoidFull i r S g ms' (ptAt 78) (Comparse.serialize ls) := by
    intro ls hls; obtain ⟨tr₁, a, ikA, hb_h, hid, hm₀_vis, hcases⟩ := hinv38.2.1 ls hls
    rcases hcases with rfl | ⟨tr₂, cl₁, hcpin, rfl⟩
    · exact ptAvoidFull_iniAliceStartState_of_aliceVis_real hlaws hhooks hc hwf hb32 hid hm₀_vis hrs_ek hrs_dhs
    · exact ptAvoidFull_encSt_of_aliceVis_real hlaws hhooks hc hwf hb32 hid hm₀_vis hrs_ek hrs_dhs
        (ptAvoidFull_randTerm_of_mem_rng36_inits_real (.inr rfl) hcpin)
  have hst' : ∀ ls ∈ storedStates r (runTraceMoves r ms'),
      PtAvoidFull i r S g ms' (ptAt 78) (Comparse.serialize ls) := by
    intro ls hls; rcases storedStates_step_encrypt hpre₂ henc₂ hmid₃ hls with hls_old | rfl
    · exact hst38_ms' ls hls_old
    · obtain ⟨tr₁, a, ikA, hb_h, hid, hm₀_vis, hcases⟩ := hinv38.2.1 _ hst₂_mem
      rcases hcases with heq | ⟨tr₂, cl₁, hcpin₁, heq⟩ <;> (injection heq with hme_eq hst_eq; subst hme_eq hst_eq)
      · exact ptAvoidFull_encSt_of_aliceVis_real hlaws hhooks hc hwf hb32 hid hm₀_vis hrs_ek hrs_dhs hcoin₂
      · exact ptAvoidFull_encSt2_of_aliceVis_real hlaws hhooks hc hwf hb32 hid hm₀_vis hrs_ek hrs_dhs
          (ptAvoidFull_randTerm_of_mem_rng36_inits_real (.inr rfl) hcpin₁) hcoin₂
  have htr' : runTraceMoves r ms' =
      (runMoves mid₃ ((Move.encrypt me₂ sIdx₂ cl₂ pq₂ wrap₂).next tr₃)).1 := by
    change runTraceMoves r ((ms₃₈ ++ pre₂) ++ Move.encrypt me₂ sIdx₂ cl₂ pq₂ wrap₂ :: mid₃) = _
    rw [CompPrefixInvStruct.runTrace_append]; rfl
  have hrs' : RunRandSafe g (ptAt 78) (runTraceMoves r ms') := by
    have hanc := hmr'.2.2.1.2.1; have hns := hmr'.2.1
    obtain ⟨hanc38_pre₂, hanc_m₂⟩ := movesAnchored_append' (ms₃₈ ++ pre₂) _ _ hanc
    obtain ⟨_, hanc_pre₂⟩ := movesAnchored_append' ms₃₈ pre₂ _ hanc38_pre₂
    rw [← xpl_runTrace_eq] at hanc_pre₂ hanc_m₂
    have hanc_mid₃ : MovesAnchored mid₃ ((Move.encrypt me₂ sIdx₂ cl₂ pq₂ wrap₂).next tr₃) := hanc_m₂.2
    have hns_pre₂ : ∀ m ∈ pre₂, m.isSetup = false := fun m hm => hns m (by simp [hm])
    have hns_mid₃ : ∀ m ∈ mid₃, m.isSetup = false := fun m hm => hns m (by simp [hm])
    have hc₂_safe : ∀ c, .rng c ∈ rs₂ → AesSafe (ptAt 78) c :=
      fun c hc => mem_rep64_inits_ne_and_perm_ne (.inr rfl) (hrs₂_inits c hc)
    have hE₂ := encDraws_aesSafe_rs hrs₂_kind hm₂_enc aesSafe_pt78_pt38 hc₂_safe
    intro j n hj hn; rw [htr'] at hj; have hj1 := randAt_of_runMoves mid₃ _ hmid₃ hanc_mid₃ hns_mid₃ hj
    rcases randAt_or_mem_next hj1 with hj2 | hmem
    · change RandAt (runTraceMoves r (ms₃₈ ++ pre₂)) j n at hj2
      rw [CompPrefixInvStruct.runTrace_append] at hj2
      exact hrs38 j n (randAt_of_runMoves pre₂ _ hpre₂ hanc_pre₂ hns_pre₂ hj2) hn
    · rw [henc₂] at hmem; exact aesSafe_of_mem_newRandoms hE₂ hmem hn
  have hsks' : NoSKS (runTraceMoves r ms') := by
    have hsks_tr₃ : NoSKS tr₃ := by
      change NoSKS (runTraceMoves r (ms₃₈ ++ pre₂))
      rw [CompPrefixInvStruct.runTrace_append]; exact noSKS_of_movesFrom_invisibleNoEffect hsks38 hpre₂
    rw [htr']; refine noSKS_of_movesFrom_invisibleNoEffect ?_ hmid₃; rw [henc₂]
    exact noSKS_encNextTr hsks_tr₃ _ _ _ _ _
  have hnoleak' : ∀ v ∈ runVis r ms', v.kind ≠ .leak := by
    intro v hv; rw [runVis_append_invisible_one_invisible hpre₂ hmid₃, encrypt_vis_eq, List.mem_append] at hv
    rcases hv with hv38 | hv2
    · exact hnoleak38 v hv38
    · rcases xpl_encVis_kind hv2 with hk | hk | ⟨_, hk⟩ <;> rw [hk] <;> decide
  have hbase' := hbase_of_runFacts_no_leak_real hlaws hhooks hmr' hc hwf (.inr rfl) hst' hsks' hnoleak' hnb' hrs'
  have htr₃_le : tr₃ ≤ runTraceMoves r ms' := by
    rw [htr']
    exact Trace.le_trans _ _ _ ((Move.encrypt me₂ sIdx₂ cl₂ pq₂ wrap₂).le_next tr₃)
      (Symbolic.Swarm.CREF.runMoves_le mid₃ _)
  have hsend' : ∀ v ∈ runVis r ms', v.kind = .send → ∀ u ∈ v.terms,
      PtAvoidFull i r S g ms' (ptAt 78) u := by
    intro v hv hk u hu
    rw [runVis_append_invisible_one_invisible hpre₂ hmid₃, encrypt_vis_eq, henc₂, List.mem_append] at hv
    rcases hv with hv38 | hv2
    · have h38 : PtAvoidFull i r S g ms₃₈ (ptAt 78) u := by
        rcases hinv38.2.2.1 v hv38 hk u hu with
          hav | ⟨tr₁, tr₂, a, ikA, hb_h, cl₁, hid, hm₀_vis, hpt_pin, hcpin, rfl⟩
        · exact hav
        · exact ptAvoidFull_encOut_of_aliceVis_real hlaws hhooks hc hwf (.inr rfl) hid hm₀_vis
            hrs_ek hrs_dhs (ptAvoidFull_randTerm_of_mem_rng36_inits_real (.inr rfl) hcpin) hpt_pin
      have hassoc : ms' = ms₃₈ ++ (pre₂ ++ Move.encrypt me₂ sIdx₂ cl₂ pq₂ wrap₂ :: mid₃) := by
        simp only [ms', List.append_assoc]
      rw [hassoc]; exact ptAvoidFull_append _ h38
    · unfold encVis at hv2; rw [List.mem_append] at hv2; rcases hv2 with hv_draws | hv_send
      · rcases mem_encDraws_encNextTr hv_draws with rfl | rfl <;> cases hk
      · have hu_cases : (∃ hs, u ∈ received tr₃ hs) ∨ u = encOut tr₃ st₂ cl₂ (tr₃.length + 2) := by
          rw [← hpq₂]
          cases wrap₂ with
          | none => rw [mem_encSend_encNextTr_none hv_send] at hu; exact Or.inr (List.mem_singleton.mp hu)
          | some ec =>
            rcases ec with ⟨e, c⟩; rw [mem_encSend_encNextTr_some hv_send] at hu; dsimp only at hu
            rw [List.mem_append, List.mem_singleton] at hu
            rcases hu with hrec | rfl <;> [exact Or.inl ⟨[e, c], hrec⟩; exact Or.inr rfl]
        rcases hu_cases with ⟨_, hrec⟩ | rfl
        · exact ptAvoidFull_of_attackerKnows hbase' (attackerKnows_of_mem_received htr₃_le hrec)
        · obtain ⟨tr₁, a, ikA, hb_h, hid, hm₀_vis, hcases⟩ := hinv38.2.1 _ hst₂_mem
          rcases hcases with heq | ⟨tr₂, cl₁, hcpin₁, heq⟩ <;> (injection heq with hme_eq hst_eq; subst hme_eq hst_eq)
          · exact ptAvoidFull_encOut_iniAliceStartState_pt78_real hlaws hhooks hc hwf hid hm₀_vis
              hrs_ek hrs_dhs hcoin₂ hpt₂
          · exact ptAvoidFull_encOut2_of_aliceVis_pt78_real hlaws hhooks hc hwf hid hm₀_vis
              hrs_ek hrs_dhs (ptAvoidFull_randTerm_of_mem_rng36_inits_real (.inr rfl) hcpin₁) hcoin₂ hpt₂
  have hpt' : PtVisRandTermsInv (runVis r ms') := by
    intro v hv hk u hu
    rw [runVis_append_invisible_one_invisible hpre₂ hmid₃, encrypt_vis_eq, henc₂, List.mem_append] at hv
    rcases hv with hv38 | hv2
    · exact hinv38.2.2.2 v hv38 hk u hu
    · unfold encVis at hv2; rw [List.mem_append] at hv2; rcases hv2 with hv_draws | hv_send
      · rcases mem_encDraws_encNextTr hv_draws with rfl | rfl <;>
          [exact ⟨tr₃.length, 32, List.mem_singleton.mp hu⟩; cases hk]
      · cases wrap₂ with
        | none => rw [mem_encSend_encNextTr_none hv_send] at hk; cases hk
        | some ec => rcases ec with ⟨_, _⟩; rw [mem_encSend_encNextTr_some hv_send] at hk; cases hk
  exact ⟨hst', hbase', hsend', hpt', hnoleak'⟩

theorem step40_to_43_rs_real {i : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {ms₄₃ : List Move} {rs₁ rs₂ : List MachineEvent}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms₄₃)
    (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng)
    (hrs₁_inits : ∀ c, .rng c ∈ rs₁ → c ∈ (rngAt 36).inits)
    (hrs₂_kind : ∀ e ∈ rs₂, eventKind e = .rng)
    (hrs₂_inits : ∀ c, .rng c ∈ rs₂ → c ∈ cliCoins2Fast.inits)
    (hmp43 : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃
      ((((.recv bundle0 :: call0Rng) ++ (.pt (ptAt 35) :: (rs₁ ++ [.send (sendAt 37)]))) ++
        (.pt (ptAt 38) :: (rs₂ ++ [.send (sendAt 39)]))) ++ seg 40 3)) :
    (∀ ls ∈ storedStates r (runTraceMoves r ms₄₃),
      PtAvoidFull i r S g ms₄₃ (ptAt 78) (Comparse.serialize ls)) ∧
    (∀ v ∈ runVis r ms₄₃, v.kind = .send → ∀ u ∈ v.terms, PtAvoidFull i r S g ms₄₃ (ptAt 78) u) ∧
    PtVisRandTermsInv (runVis r ms₄₃) ∧ (∀ v ∈ runVis r ms₄₃, v.kind ≠ .leak) := by
  have hc : Compat i r S g := hmp43.1
  obtain ⟨_, _, hb32⟩ := ptAt38_or_ptAt78_len (.inr rfl)
  obtain ⟨b_pt, hseg40⟩ := seg40_eq_explicit; obtain ⟨p40, hp40⟩ := wireAt40_parses
  let τ₃₈ := (.recv bundle0 :: call0Rng) ++ (.pt (ptAt 35) :: (rs₁ ++ [.send (sendAt 37)]))
  let blk₂ := .pt (ptAt 38) :: (rs₂ ++ [.send (sendAt 39)])
  let τ₄₀ := τ₃₈ ++ blk₂
  have hmp43' : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃
      (τ₄₀ ++ [.recv (wireAt 40), .rng (rngAt 41), .accept b_pt]) := by rwa [← hseg40]
  have htail₁_bd : ∀ e ∈ rs₁ ++ [.send (sendAt 37)], eventKind e = .rng ∨ eventKind e = .send := by
    intro e he; rcases List.mem_append.mp he with he | he
    · exact Or.inl (hrs₁_kind e he)
    · rw [List.mem_singleton.mp he]; exact Or.inr rfl
  have htail₂_bd : ∀ e ∈ rs₂ ++ [.send (sendAt 39)], eventKind e = .rng ∨ eventKind e = .send := by
    intro e he; rcases List.mem_append.mp he with he | he
    · exact Or.inl (hrs₂_kind e he)
    · rw [List.mem_singleton.mp he]; exact Or.inr rfl
  have hunk40 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₀ τ₄₀ → ¬ KnownBaseKey i r S g ms₀ p40 := by
    intro ms₀ hmp₀
    refine not_knownBaseKey_of_allBobDone_false ?_
    exact BobDone.allBobDone_matchedPrefix_send_tail htail₂_bd
      (fun ms₁ hmp₁ => BobDone.allBobDone_matchedPrefix_send_tail htail₁_bd
        (fun ms₂ hmp₂ => BobDone.allBobDone_matchedPrefix_ini_rs (τ_pre := []) call0Rng_kind
          (fun _ => BobDone.allBobDone_matchedPrefix_nil) (by simpa using hmp₂)) hmp₁) hmp₀
  obtain ⟨ms₄₀, pre₃, post₃, b₃, a₃, kh₃, regA₃, mh₃, pqIdx₃, spqrMsgIdx₃, shown₃,
      hms₄₃, hmp40, hmr43, hpre₃, hpost₃, _, hm₃_vis⟩ :=
    matchedPrefix_rpk_bobStart_only i r S g τ₄₀ (wireAt 40) (rngAt 41) b_pt ms₄₃ p40
      wireAt40_head? hp40 hunk40 hmp43'
  have hhead₂ : ∀ e ∈ blk₂.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [blk₂] at he; subst he; exact Or.inr rfl
  obtain ⟨ms₃₈, δ₂, hms₄₀_δ, hmp38, hfor₂⟩ :=
    matchedPrefix6_split hmp40 hhead₂ (matchedPrefix6_prefix_reachable hmp40)
  have hB₂ : XplBlock6 i r S g ms₃₈ δ₂ τ₃₈ blk₂ := ⟨hmp38, hms₄₀_δ ▸ hmp40.2.1, hfor₂⟩
  have htail₂_xpl : ∀ e ∈ blk₂.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; rcases htail₂_bd e he with h | h <;> rw [h] <;> decide
  obtain ⟨pre₂, m₂, post₂, rfl, hpre₂, ⟨_, _, hm₂_vis⟩, hpost₂⟩ :=
    xpl6_oneMove hB₂ hhead₂ (by simp [blk₂]) htail₂_xpl
  rw [← CompPrefixInvStruct.runTrace_append r ms₃₈ pre₂] at hm₂_vis hpost₂
  have hms₄₀ : ms₄₀ = ms₃₈ ++ pre₂ ++ m₂ :: post₂ := by simp [hms₄₀_δ, List.append_assoc]
  let mid₃ := post₂ ++ pre₃
  let ms' := ms₃₈ ++ pre₂ ++ m₂ :: mid₃
  have hms'_eq : ms₄₀ ++ pre₃ = ms' := by
    dsimp only [ms', mid₃]; rw [hms₄₀]; simp only [List.append_assoc, List.cons_append]
  have hmid₃ : MovesFrom InvisibleNoEffect (m₂.next (runTraceMoves r (ms₃₈ ++ pre₂))) mid₃ := by
    dsimp only [mid₃]; rw [movesFrom_append]; refine ⟨hpost₂, ?_⟩
    have htr40 : (runMoves post₂ (m₂.next (runTraceMoves r (ms₃₈ ++ pre₂)))).1 = runTraceMoves r ms₄₀ := by
      rw [hms₄₀, CompPrefixInvStruct.runTrace_append r (ms₃₈ ++ pre₂) (m₂ :: post₂), runMoves_cons_fst]
    rw [htr40]; exact hpre₃
  have hms₄₃_eq : ms₄₃ = ms' ++ Move.bobStart b₃ a₃ kh₃ regA₃ mh₃ pqIdx₃ spqrMsgIdx₃ shown₃ :: post₃ := by
    rw [hms₄₃, ← List.append_assoc, hms'_eq]
  have hmr' : ModelRun r ms' :=
    modelRun_prefix_of_reachable (hms₄₃_eq ▸ hmr43)
      (CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp43 ms' _ hms₄₃_eq)
  have hnb' : CompSetupSecrecy.NoBrk r ms' := noBrk_append_left_local (hms₄₃_eq ▸ hnb)
  obtain ⟨hst', hbase', hsend', hpt', hnoleak'⟩ :=
    step38_to_40_plus_invisible_rs_real hlaws hhooks hwf hnb'
      hrs₁_kind hrs₁_inits hrs₂_kind hrs₂_inits hmp38 hpre₂ hm₂_vis hmid₃ hmr'
  let m₃ := Move.bobStart b₃ a₃ kh₃ regA₃ mh₃ pqIdx₃ spqrMsgIdx₃ shown₃
  let tr₃' := runTraceMoves r ms'
  have htr₃'_eq : (runMoves pre₃ (runTraceMoves r ms₄₀)).1 = tr₃' := by
    rw [← CompPrefixInvStruct.runTrace_append, hms'_eq]
  rw [htr₃'_eq] at hm₃_vis hpost₃; obtain ⟨w₃, _, _⟩ := bobStartOk_of_rpk_forall2 hp40 hm₃_vis
  have hm₃_next : m₃.next tr₃' = bobStartTr tr₃' b₃ a₃ w₃ := bobStart_next_eq w₃
  have hsh₃ : 3 ≤ shown₃ := by
    have hlen := hm₃_vis.length_eq; rw [bobStart_vis_eq, List.length_take] at hlen
    change 3 = min shown₃ _ at hlen; omega
  have hrnd₃ : ((bobStartTr tr₃' b₃ a₃ w₃).at? tr₃'.length : Option DY.Random.ExecEntryT) =
      some (Symbolic.Swarm.CREF.TR.RndE 32) := by
    rw [at?_rnd_bobStartTr w₃ tr₃'.length]; simp
  have hm₃_vis_bob : List.Forall₂ (EventMatchesEntry i r S g)
      [.recv (wireAt 40), .rng (rngAt 41), .accept b_pt]
      ((bobVis tr₃' (bobStartTr tr₃' b₃ a₃ w₃) mh₃ (bobOpkPk b₃ kh₃ tr₃')).take shown₃) := by
    rwa [bobStart_vis_eq, hm₃_next] at hm₃_vis
  have hrng41_pin : [gamma i S g (randTerm tr₃'.length 32)] = [rngAt 41] := by
    rw [gamma_rng_of_bobVis_forall2 hsh₃ (length_lt_bobStartTr w₃) hrnd₃ hm₃_vis_bob]
  have hrng41_gt : (ptAt 78).length < (rngAt 41).length := by
    rw [PtDead78.ptAt78_length, rngAt41_length]; decide
  have hdhs_bob := ptAvoidFull_randTerm_of_pin (r := r) (ms := ms') hrng41_pin hrng41_gt
  have hbob_st := ptAvoidFull_bobFinalSt_real w₃ hlaws hhooks hc hwf hb32 hmr' (Trace.le_refl _) hbase' hdhs_bob
  have hst43 : ∀ ls ∈ storedStates r (runTraceMoves r ms₄₃),
      PtAvoidFull i r S g ms₄₃ (ptAt 78) (Comparse.serialize ls) := by
    intro ls hls
    have htr43 : runTraceMoves r ms₄₃ = (runMoves post₃ (m₃.next tr₃')).1 := by
      rw [hms₄₃_eq, CompPrefixInvStruct.runTrace_append r ms' (m₃ :: post₃), runMoves_cons_fst]
    rw [htr43] at hls; obtain ⟨j, hge, _, hat⟩ := mem_storedStates_iff.mp hls
    rw [at?_trSt_of_movesFrom_invisibleNoEffect hpost₃ j, hm₃_next] at hat
    have hls_bob : ls ∈ storedStates r (bobStartTr tr₃' b₃ a₃ w₃) :=
      mem_storedStates_iff.mpr ⟨j, hge, XplSteps.xlt_of_at?_some hat, hat⟩
    rw [hms₄₃_eq]; rcases storedStates_bobStartTr w₃ hls_bob with hls_old | rfl
    · exact ptAvoidFull_append _ (hst' ls hls_old)
    · exact ptAvoidFull_append _ hbob_st
  have hvis43 : runVis r ms₄₃ = runVis r ms' ++ m₃.vis tr₃' := by
    simpa [hms₄₃_eq] using runVis_append_invisible_one_invisible
      (ms₀ := ms') (pre := []) (m := m₃) (post := post₃) ⟨⟩ (by simpa using hpost₃)
  have hm₃_no_send_pt_leak : ∀ v ∈ m₃.vis tr₃', v.kind ≠ .send ∧ v.kind ≠ .pt ∧ v.kind ≠ .leak := by
    intro v hv; obtain ⟨ev, hev_mem, hem⟩ := forall2_exists_left' hm₃_vis hv; rw [← hem.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_mem
    rcases hev_mem with rfl | rfl | rfl <;> exact ⟨by nofun, by nofun, by nofun⟩
  refine ⟨hst43, ?_, ?_, ?_⟩
  · intro v hv hk u hu; rw [hvis43, List.mem_append] at hv; rcases hv with hv' | hv3
    · rw [hms₄₃_eq]; exact ptAvoidFull_append _ (hsend' v hv' hk u hu)
    · exact False.elim ((hm₃_no_send_pt_leak v hv3).1 hk)
  · intro v hv hk u hu; rw [hvis43, List.mem_append] at hv; rcases hv with hv' | hv3
    · exact hpt' v hv' hk u hu
    · exact False.elim ((hm₃_no_send_pt_leak v hv3).2.1 hk)
  · intro v hv; rw [hvis43, List.mem_append] at hv; rcases hv with hv' | hv3
    · exact hnoleak' v hv'
    · exact (hm₃_no_send_pt_leak v hv3).2.2

theorem ptAvoidFull_prefixTerms_pre78_rs_real
    {i : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {who₀ : List Participant} {g : Ghost} {ms : List Move}
    {rs₁ rs₂ : List MachineEvent}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng)
    (hrs₁_inits : ∀ c, .rng c ∈ rs₁ → c ∈ (rngAt 36).inits)
    (hrs₂_kind : ∀ e ∈ rs₂, eventKind e = .rng)
    (hrs₂_inits : ∀ c, .rng c ∈ rs₂ → c ∈ cliCoins2Fast.inits)
    (hmp : DY.Libsignal.Composed.Refinement.MatchedPrefix i r S who₀ g ms
      (((((.recv bundle0 :: call0Rng) ++ (.pt (ptAt 35) :: (rs₁ ++ [.send (sendAt 37)]))) ++
        (.pt (ptAt 38) :: (rs₂ ++ [.send (sendAt 39)]))) ++ seg 40 3) ++ seg 43 35)) :
    ∀ u ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms),
      PtAvoidFull i r S g ms (ptAt 78) u := by
  have hcompat : Compat i r S g := hmp.1
  have hmp78 := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
  have hmr78 : ModelRun r ms := hmp78.2.1
  have hsec78 := storedSecrets_inv_of_no_setup hwf hmr78.2.1 hmr78.2.2.1.1
  have hb6 : (ptAt 78).length ≤ 6 := by rw [ptAt78_length]; decide
  have hb32 : (ptAt 78).length < 32 := by rw [ptAt78_length]; decide
  obtain ⟨ms₄₃, pre₄, post₄, m₄, hms, hmp43, hpre₄, hm₄_vis, hpost₄⟩ :=
    matchedPrefix_split_seg hmp78 seg43_kinds (Or.inl rfl) (fun k hk => Or.inl (replicate_rng 34 k hk))
  have hnb_pre₄ : CompSetupSecrecy.NoBrk r (ms₄₃ ++ pre₄) := noBrk_append_left_local (hms ▸ hnb)
  have hnb43 : CompSetupSecrecy.NoBrk r ms₄₃ := noBrk_append_left_local hnb_pre₄
  rw [seg43_eq_explicit] at hm₄_vis
  obtain ⟨hst43, hsend43, hpt43, hnoleak43⟩ :=
    step40_to_43_rs_real hlaws hhooks hwf hnb43 hrs₁_kind hrs₁_inits hrs₂_kind hrs₂_inits hmp43
  let tr₄ := runTraceMoves r (ms₄₃ ++ pre₄)
  have htr₄_eq : (runMoves pre₄ (runTraceMoves r ms₄₃)).1 = tr₄ :=
    (CompPrefixInvStruct.runTrace_append r ms₄₃ pre₄).symm
  have hs₄ : m₄.isSetup = false := hmr78.2.1 m₄ (by rw [hms]; simp)
  have ha₄ : m₄.Anchored tr₄ := by
    have hanc := hmr78.2.2.1.2.1; rw [hms, b5_movesAnchored_append] at hanc; exact hanc.2.1
  have hst_pre₄ : ∀ ls ∈ storedStates r tr₄,
      PtAvoidFull i r S g (ms₄₃ ++ pre₄) (ptAt 78) (Comparse.serialize ls) := by
    intro ls hls; obtain ⟨j, hge, _, hat⟩ := mem_storedStates_iff.mp hls
    rw [← htr₄_eq, at?_trSt_of_movesFrom_invisibleNoEffect hpre₄ j] at hat
    exact ptAvoidFull_append _ (hst43 ls (mem_storedStates_iff.mpr ⟨j, hge, XplSteps.xlt_of_at?_some hat, hat⟩))
  have hvis78 : runVis r ms = runVis r ms₄₃ ++ m₄.vis tr₄ := by
    rw [hms, runVis_append_invisible_one_invisible hpre₄ hpost₄]
  have hm₄_no_send_pt : ∀ v ∈ m₄.vis tr₄, v.kind ≠ .send ∧ v.kind ≠ .pt := by
    intro v hv; obtain ⟨ev, hev_mem, hem⟩ := forall2_exists_left' hm₄_vis hv; rw [← hem.1]
    rcases List.mem_cons.mp hev_mem with rfl | hev_rng
    · exact ⟨by nofun, by nofun⟩
    · rw [call4Rng_kind ev hev_rng]; exact ⟨by nofun, by nofun⟩
  have hsend78 : ∀ v ∈ runVis r ms, v.kind = .send → ∀ u ∈ v.terms,
      PtAvoidFull i r S g ms (ptAt 78) u := by
    intro v hv hk u hu; rw [hvis78, List.mem_append] at hv; rcases hv with hv43 | hv4
    · rw [hms, List.append_assoc]; exact ptAvoidFull_append _ (hsend43 v hv43 hk u hu)
    · exact False.elim ((hm₄_no_send_pt v hv4).1 hk)
  have hpt78 : PtVisRandTermsInv (runVis r ms) := by
    intro v hv hk u hu; rw [hvis78, List.mem_append] at hv; rcases hv with hv43 | hv4
    · exact hpt43 v hv43 hk u hu
    · exact False.elim ((hm₄_no_send_pt v hv4).2 hk)
  refine ptAvoidFull_prefixTerms hsend78 ?_
    (ptAvoidFull_storedSecrets_of_inv hcompat hwf hb32 hsec78)
    (ptAvoidFull_ptVis_of_randTermsInv hpt78)
  intro ls hls
  have htr78 : runTraceMoves r ms = (runMoves post₄ (m₄.next tr₄)).1 := by
    rw [hms, CompPrefixInvStruct.runTrace_append r (ms₄₃ ++ pre₄) (m₄ :: post₄), runMoves_cons_fst]
  rw [htr78] at hls; obtain ⟨j, hge, _, hat⟩ := mem_storedStates_iff.mp hls
  rw [at?_trSt_of_movesFrom_invisibleNoEffect hpost₄ j] at hat
  by_cases heff : NoSessionEffect tr₄ m₄
  · rw [at?_trSt_of_noSessionEffect heff j] at hat
    rw [hms]; exact ptAvoidFull_append _
      (hst_pre₄ ls (mem_storedStates_iff.mpr ⟨j, hge, XplSteps.xlt_of_at?_some hat, hat⟩))
  · obtain ⟨a₄, b₄, idS₄, regB₄, hb₄, shown₄, rfl, _, hdone₄, hm₄_alice⟩ :=
      invert_ini_move_of_not_noSessionEffect hs₄ ha₄ hm₄_vis call4Rng_length call4Rng_kind heff
    have hns_pre₄ : ∀ m ∈ ms₄₃ ++ pre₄, m.isSetup = false :=
      fun m hm => hmr78.2.1 m (by rw [hms]; exact List.mem_append_left _ hm)
    have hreach_pre₄ := CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp78 (ms₄₃ ++ pre₄) _ hms
    have hnoleak_pre₄ : ∀ v ∈ runVis r (ms₄₃ ++ pre₄), v.kind ≠ .leak := by
      intro v hv
      rw [Symbolic.Swarm.CREF.runVis_append, runMoves_snd_of_movesFrom_invisibleNoEffect hpre₄,
        List.append_nil] at hv
      exact hnoleak43 v hv
    obtain ⟨rfl, rfl, _, _, ikA₄, hid₄, hm₄_next⟩ :=
      pia_bundle_inv_of_reachable hwf.1 rfl hns_pre₄ hreach_pre₄ hnoleak_pre₄ hnb_pre₄
        hdone₄ hm₄_alice bundle43_byte4_ne_one
    let o₄ := iniAliceOut tr₄ ikA₄ (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    have hm₄_next' : (Move.aliceStart a₄ r.bob idS₄ 6 hb₄ shown₄).next tr₄ =
        iniAliceStartTr tr₄ a₄ r.bob o₄ := hm₄_next
    rw [hm₄_next'] at hat hm₄_alice; rw [at?_trSt_iniAliceStartTr tr₄ a₄ r.bob o₄ j] at hat
    split_ifs at hat with hj
    · injection hat with hls_eq
      have hls_eq' : ls = ⟨a₄, iniAliceStartState tr₄ r.bob o₄⟩ :=
        congrArg (fun e : TRStEntry => e.st) hls_eq.symm
      subst hls_eq'
      exact ptAvoidFull_iniAliceStartState_of_aliceVis_real hlaws hhooks hcompat hwf hb32 hid₄ hm₄_alice
        (fun e he => Nat.lt_of_le_of_lt hb6 (PtDead78.call4Rng_take_1_gt_6 e he))
        (fun e he => Nat.lt_of_le_of_lt hb6 (PtDead78.call4Rng_drop_33_gt_6 e he))
    · rw [hms]; exact ptAvoidFull_append _
        (hst_pre₄ ls (mem_storedStates_iff.mpr ⟨j, hge, XplSteps.xlt_of_at?_some hat, hat⟩))

end Pt38And78

/-! ## Real-Primitive `.send` Plaintext Collision Refutations (Calls 1, 2, 5) -/

theorem not_pt_cli_2_self_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 2) τ₁ g ms)
    (hem : EventMatchesEntry interp r S g (.pt (ptAt 35)) (ptEntryOfNextEncrypt r ms))
    (hmemo : MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (runTraceMoves r ms) (runVis r ms)
      (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms) : False := by
  have hwf : RecordsWF r := hfit.1.1.1
  have hlaws : ExternCryptoLawsHold interp := hfit.1.2.1.1
  have hhooks : HooksMatchInterpretation interp realCliHooks := hfit.1.2.2
  have htake2 : cliTrace.take 2 = [.recv (wireAt 0), .rng cliCoins0] := rfl
  have hex' : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok [.recv (wireAt 0), .rng cliCoins0] τ₁ g ms :=
    htake2 ▸ hex
  obtain ⟨hτ₁, hexp⟩ := CliCoinSplit.init_exit0_cut_eq (by decide) cliCoins0_length hex'
  rw [init_draws_cliCoins0_eq] at hτ₁
  have htake35 : Witnesses.Cheval26WeakStateIdx1.trace.take 35 =
      .recv PtDead35.bundle0 :: PtDead35.call0Rng := rfl
  rw [htake35] at hτ₁; subst hτ₁
  have hinv := RealPrimsMemoInjGt.iniPrefixStateSecretsInvAt_of_matchedPrefix_ini
    hwf hnb hexp.1 PtPrefixInv35.call0Rng_length PtDead35.call0Rng_kind
    PtPrefixInv35.bundle0_byte4_ne_one
  refine (not_pt_collision_of_ne_bytes hem fun t ht x hx hinj hval_eq => ?_) hmemo
  have hgt : 5 < x.2.2.length :=
    RealPrimsMemoInjGt.memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks
      hlaws hhooks hwf hexp.1 hinv (by decide) PtDead35.call0Rng_kind
      (by intro e he; rw [call0Rng_take_1_eq, List.mem_singleton] at he; subst he
          show 5 < (PtDead35.rngAt 1).length; rw [rngAt1_length]; decide)
      (by intro e he; rw [call0Rng_drop_33_eq, List.mem_singleton] at he; subst he
          show 5 < (PtDead35.rngAt 34).length; rw [rngAt34_length]; decide)
      t ht x hx hinj
  have hlen : (ptAt 35).length = 5 := by rw [PtDead38.ptAt35_eq_fast]; rfl
  rw [hval_eq, hlen] at hgt
  exact Nat.lt_irrefl 5 hgt

theorem not_pt_cli_5_self_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 5) τ₁ g ms)
    (hem : EventMatchesEntry interp r S g (.pt (ptAt 38)) (ptEntryOfNextEncrypt r ms))
    (hmemo : MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (runTraceMoves r ms) (runVis r ms)
      (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms) : False := by
  have hwf : RecordsWF r := hfit.1.1.1
  have hlaws : ExternCryptoLawsHold interp := hfit.1.2.1.1
  have hhooks : HooksMatchInterpretation interp realCliHooks := hfit.1.2.2
  have htake5 : cliTrace.take 5 =
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (CliBridge.rngAt 36), .send (sendAt 37)] := rfl
  have hex' : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (CliBridge.rngAt 36), .send (sendAt 37)]
      τ₁ g ms := htake5 ▸ hex
  obtain ⟨blk₁, hτ₁, hcs₁, hexp⟩ :=
    CliCoinSplit.explainsCli_init_send_decomp (by decide) cliCoins0_length hex'
  rw [init_draws_cliCoins0_eq] at hτ₁
  have htake35 : Witnesses.Cheval26WeakStateIdx1.trace.take 35 =
      .recv PtDead35.bundle0 :: PtDead35.call0Rng := rfl
  rw [htake35] at hτ₁; subst hτ₁
  have hmp6 := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hexp.1
  obtain ⟨_, _, _, hblk₁⟩ := CliCoinSplit.coinSplit_send_exit0_inv hcs₁
  have hhead₁ : ∀ e ∈ blk₁.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; rw [hblk₁] at he; simp at he; subst he; exact Or.inr rfl
  obtain ⟨ms₀, δ₁, hms_eq, hmp₀, hfor₁⟩ :=
    matchedPrefix6_split hmp6 hhead₁ (matchedPrefix6_prefix_reachable hmp6)
  obtain ⟨rs₁, rfl, hrs₁_kind, hrs₁_inits⟩ :=
    send_blk_inits_of_xplBlock6 hcs₁ ⟨hmp₀, hms_eq ▸ hmp6.2.1, hfor₁⟩
  have hpref := (take38_inv_cref_rs_real hlaws hhooks hwf hnb hrs₁_kind hrs₁_inits hmp6 (.inl rfl)).2.2.2.2.2
  exact CompMemoInjGt.not_pt_collision_of_ne_bytes_full hem hpref hmemo

theorem coinSplit_ini_inv {w c : HwBytes} {σ τ : List MachineEvent}
    (h : CoinSplit (.recv w :: .rng c :: σ) τ) :
    ∃ (p : List HwBytes) (τ' : List MachineEvent), (∀ x ∈ p, x ≠ []) ∧ p.flatten <+: c ∧
      τ = (.recv w :: p.map .rng) ++ τ' ∧ CoinSplit σ τ' := by
  obtain ⟨_, rfl, h1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) h
  obtain ⟨p, τ', hp, hpref, rfl, h2⟩ := coinSplit_rng_cons h1
  exact ⟨p, τ', hp, hpref, rfl, h2⟩

theorem coinSplit_send_inv {pt c w : HwBytes} {σ τ : List MachineEvent}
    (h : CoinSplit (.pt pt :: .rng c :: .send w :: σ) τ) :
    ∃ (p : List HwBytes) (τ' : List MachineEvent), (∀ x ∈ p, x ≠ []) ∧ p.flatten <+: c ∧
      τ = (.pt pt :: (p.map .rng ++ [.send w])) ++ τ' ∧ CoinSplit σ τ' := by
  obtain ⟨_, rfl, h1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) h
  obtain ⟨p, _, hp, hpref, rfl, h2⟩ := coinSplit_rng_cons h1
  obtain ⟨τ', rfl, h3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) h2
  exact ⟨p, τ', hp, hpref, by simp [List.append_assoc], h3⟩

theorem coinSplit_rpk_inv {w c acc : HwBytes} {σ τ : List MachineEvent}
    (h : CoinSplit (.recv w :: .rng c :: .accept acc :: σ) τ) :
    ∃ (p : List HwBytes) (τ' : List MachineEvent), (∀ x ∈ p, x ≠ []) ∧ p.flatten <+: c ∧
      τ = (.recv w :: p.map .rng ++ [.accept acc]) ++ τ' ∧ CoinSplit σ τ' := by
  obtain ⟨_, rfl, h1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) h
  obtain ⟨p, _, hp, hpref, rfl, h2⟩ := coinSplit_rng_cons h1
  obtain ⟨τ', rfl, h3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) h2
  exact ⟨p, τ', hp, hpref, by simp [List.append_assoc], h3⟩

theorem allBobDone_b012_false {interp : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {p0 p1 p2 : List HwBytes}
    (h : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      (((.recv (wireAt 0) :: p0.map .rng) ++ (.pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)]))) ++
       (.pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])))) :
    AllBobDone (fun _ => False) (runTraceMoves r ms) := by
  obtain ⟨ms₂, δ₂, rfl, hmp₂, hfor₂⟩ := matchedPrefix6_split h
    (by intro e he; simp at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable h)
  obtain ⟨ms₁, δ₁, rfl, hmp₁, hfor₁⟩ := matchedPrefix6_split hmp₂
    (by intro e he; simp at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable hmp₂)
  have hmp₁' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₁ ([] ++ (.recv (wireAt 0) :: p0.map .rng)) := hmp₁
  obtain ⟨ms₀, δ₀, rfl, hmp₀, hfor₀⟩ := matchedPrefix6_split hmp₁'
    (by intro e he; simp at he; subst he; exact Or.inl rfl) (matchedPrefix6_prefix_reachable hmp₁')
  exact allBobDone_xplBlock_send ⟨hmp₂, h.2.1, hfor₂⟩ map_rng_snoc_send_kind_local
    (allBobDone_xplBlock_send ⟨hmp₁, hmp₂.2.1, hfor₁⟩ map_rng_snoc_send_kind_local
      (allBobDone_xplBlock_ini ⟨hmp₀, hmp₁.2.1, hfor₀⟩ map_rng_kind_local
        (allBobDone_matchedPrefix_nil hmp₀)))

theorem explainsCli_take13_cut_core_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms ms_tail : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hcs : CoinSplit (cliTrace.take 13) τ₁)
    (hmp : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms τ₁)
    (hof : OutcomeFaithfulCli r Witnesses.Cheval26WeakStateIdx1.ok (ms ++ ms_tail))
    (hrng : RngLengthsFaithfulCli interp r S g (ms ++ ms_tail)) :
    ∃ (b1 b2 : List MachineEvent) (ms₁ ms₂ ms₃ δ₁ δ₂ : List Move),
      CoinSplit (seg 35 3) b1 ∧ CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2 ∧
      CoinSplit [.pt (ptAt 38), .rng cliCoins2, .send (wireAt 40)] b2 ∧
      τ₁ = (((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35 ∧
      XplBlock6 interp r S g ms₁ δ₁ (seg 0 35) b1 ∧
      XplBlock6 interp r S g ms₂ δ₂ (seg 0 35 ++ b1) b2 ∧
      ms₂ = ms₁ ++ δ₁ ∧ ms₃ = ms₂ ++ δ₂ := by
  have halice : r.alice = "alice" := hfit.2.2.1
  have htr13 : cliTrace.take 13 =
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (CliBridge.rngAt 36), .send (sendAt 37),
       .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40), .recv (wireAt 40), .rng (CliBridge.rngAt 41),
       .accept (acceptAt 42), .recv (wireAt 43), .rng cliCoins4] := rfl
  rw [htr13] at hcs
  obtain ⟨p0, _, hp0_ne, hp0_pref, rfl, hcs1⟩ := coinSplit_ini_inv hcs
  obtain ⟨p1, _, hp1_ne, hp1_pref, rfl, hcs2⟩ := coinSplit_send_inv hcs1
  obtain ⟨p2, _, hp2_ne, hp2_pref, rfl, hcs3⟩ := coinSplit_send_inv hcs2
  obtain ⟨p3, _, hp3_ne, hp3_pref, rfl, hcs4⟩ := coinSplit_rpk_inv hcs3
  obtain ⟨p4, _, hp4_ne, hp4_pref, rfl, hcs5⟩ := coinSplit_ini_inv hcs4
  cases hcs5
  let b0 : List MachineEvent := .recv (wireAt 0) :: p0.map .rng
  let b1 : List MachineEvent := .pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)])
  let b2 : List MachineEvent := .pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])
  let b3 : List MachineEvent := .recv (wireAt 40) :: p3.map .rng ++ [.accept (acceptAt 42)]
  let b4 : List MachineEvent := .recv (wireAt 43) :: p4.map .rng
  have hmp_a : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms ((((b0 ++ b1) ++ b2) ++ b3) ++ b4) := by
    simpa [b0, b1, b2, b3, b4, List.append_assoc] using hmp
  obtain ⟨ms₄, δ₄, hms₄, hmp₄, hfor₄⟩ :=
    matchedPrefix_split hmp_a (by intro e he; simp [b4] at he; subst he; exact Or.inl rfl)
  obtain ⟨ms₃, δ₃, hms₃, hmp₃, hfor₃⟩ :=
    matchedPrefix_split hmp₄ (by intro e he; simp [b3] at he; subst he; exact Or.inl rfl)
  obtain ⟨ms₂, δ₂, hms₂, hmp₂, hfor₂⟩ :=
    matchedPrefix_split hmp₃ (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl)
  obtain ⟨ms₁, δ₁, hms₁, hmp₁, hfor₁⟩ :=
    matchedPrefix_split hmp₂ (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl)
  have hmp₁' : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms₁ ([] ++ b0) := hmp₁
  obtain ⟨ms₀, δ₀, hms₀, hmp₀, hfor₀⟩ :=
    matchedPrefix_split hmp₁' (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl)
  have hcs_b0 : CoinSplit [.recv (wireAt 0), .rng cliCoins0] b0 := by
    have h : CoinSplit [.recv (wireAt 0), .rng cliCoins0] (.recv (wireAt 0) :: (p0.map .rng ++ [])) :=
      .keep (fun _ h => by cases h) (.split hp0_ne hp0_pref .nil)
    simpa [b0] using h
  have hcs_b1 : CoinSplit (seg 35 3) b1 :=
    .keep (e := .pt (ptAt 35)) (fun _ h => by cases h)
      (.split hp1_ne hp1_pref (.keep (e := .send (sendAt 37)) (fun _ h => by cases h) .nil))
  have hcs_b2_raw : CoinSplit [.pt (ptAt 38), .rng cliCoins2, .send (wireAt 40)] b2 :=
    .keep (e := .pt (ptAt 38)) (fun _ h => by cases h)
      (.split hp2_ne hp2_pref (.keep (e := .send (wireAt 40)) (fun _ h => by cases h) .nil))
  have hcs_b2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2 :=
    .keep (e := .pt (ptAt 38)) (fun _ h => by cases h)
      (.split hp2_ne (Eq.mp (by rw [cliCoins2_eq_fast]; rfl) hp2_pref)
        (.keep (e := .send (wireAt 40)) (fun _ h => by cases h) .nil))
  have hcs_b3 : CoinSplit [.recv (wireAt 40), .rng (CliBridge.rngAt 41), .accept (acceptAt 42)] b3 :=
    .keep (e := .recv (wireAt 40)) (fun _ h => by cases h)
      (.split hp3_ne hp3_pref (.keep (e := .accept (acceptAt 42)) (fun _ h => by cases h) .nil))
  have hcs_b4 : CoinSplit [.recv (wireAt 43), .rng cliCoins4] b4 := by
    have h : CoinSplit [.recv (wireAt 43), .rng cliCoins4] (.recv (wireAt 43) :: (p4.map .rng ++ [])) :=
      .keep (fun _ h => by cases h) (.split hp4_ne hp4_pref .nil)
    simpa [b4] using h
  have hcs_pre4 : CoinSplit (cliTrace.take 11) (((b0 ++ b1) ++ b2) ++ b3) := by
    have h11 : cliTrace.take 11 =
        [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (CliBridge.rngAt 36), .send (sendAt 37),
         .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40), .recv (wireAt 40), .rng (CliBridge.rngAt 41),
         .accept (acceptAt 42)] := rfl
    rw [h11]
    have h : CoinSplit
        [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (CliBridge.rngAt 36), .send (sendAt 37),
         .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40), .recv (wireAt 40), .rng (CliBridge.rngAt 41),
         .accept (acceptAt 42)]
        (.recv (wireAt 0) :: (p0.map .rng ++ (.pt (ptAt 35) :: (p1.map .rng ++
          (.send (sendAt 37) :: (.pt (ptAt 38) :: (p2.map .rng ++
            (.send (wireAt 40) :: (.recv (wireAt 40) :: (p3.map .rng ++ [.accept (acceptAt 42)])))))))))) :=
      .keep (fun _ h => by cases h) (.split hp0_ne hp0_pref
        (.keep (fun _ h => by cases h) (.split hp1_ne hp1_pref
          (.keep (fun _ h => by cases h) (.keep (fun _ h => by cases h) (.split hp2_ne hp2_pref
            (.keep (fun _ h => by cases h) (.keep (fun _ h => by cases h) (.split hp3_ne hp3_pref
              (.keep (fun _ h => by cases h) .nil))))))))))
    simpa [b0, b1, b2, b3, List.append_assoc] using h
  have hms_0 : ms ++ ms_tail = (ms₀ ++ δ₀) ++ (δ₁ ++ δ₂ ++ δ₃ ++ δ₄ ++ ms_tail) := by
    simp [hms₄, hms₃, hms₂, hms₁, hms₀, List.append_assoc]
  have hb0_eq : b0 = seg 0 35 := by
    have h := init_blk_cut_eq cliCoins0_length hcs_b0
      ⟨hmp₀, hms₀ ▸ hmp₁.2.1, hfor₀⟩ (hms₀ ▸ hmp₁') (hms_0 ▸ hof) (hms_0 ▸ hrng) (by rw [halice]; rfl) rfl
    rw [init_draws_cliCoins0_eq] at h; exact h
  have hcc_pre4 : (callStarts (((b0 ++ b1) ++ b2) ++ b3)).length = 4 := by
    rw [coinSplit_callStarts_eq hcs_pre4]; rfl
  have hms_4 : ms ++ ms_tail = (ms₄ ++ δ₄) ++ ms_tail := by simp [hms₄]
  have hb4_eq : b4 = seg 43 35 := by
    have h := init_blk_cut_eq cliCoins4_length hcs_b4
      ⟨hmp₄, hms₄ ▸ hmp_a.2.1, hfor₄⟩ (hms₄ ▸ hmp_a) (hms_4 ▸ hof) (hms_4 ▸ hrng)
      (by rw [hcc_pre4, halice]; rfl) (by rw [hcc_pre4]; rfl)
    rw [init_draws_cliCoins4_eq] at h; exact h
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  have hnk40 : ¬ KnownBaseKey interp r S g ms₃ p40 :=
    not_knownBaseKey_of_allBobDone_false
      (allBobDone_b012_false (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₃))
  have hms_3 : ms ++ ms_tail = (ms₃ ++ δ₃) ++ (δ₄ ++ ms_tail) := by
    simp [hms₄, hms₃, List.append_assoc]
  have hb3_eq : b3 = seg 40 3 :=
    rpk_blk_cut_eq_real PtPrefixInv78b.rngAt41_length hcs_b3 wireAt40_head? hp40 hnk40
      ⟨Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₃,
       hms₃ ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₄).2.1, hfor₃⟩ (hms_3 ▸ hrng)
  have hB1 : XplBlock6 interp r S g ms₁ δ₁ (seg 0 35) b1 :=
    ⟨hb0_eq ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₁,
     hms₁ ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₂).2.1, hfor₁⟩
  have hB2 : XplBlock6 interp r S g ms₂ δ₂ (seg 0 35 ++ b1) b2 :=
    ⟨hb0_eq ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₂,
     hms₂ ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₃).2.1, hfor₂⟩
  refine ⟨b1, b2, ms₁, ms₂, ms₃, δ₁, δ₂, hcs_b1, hcs_b2, hcs_b2_raw, ?_, hB1, hB2, hms₁, hms₂⟩
  rw [← hb0_eq, ← hb3_eq, ← hb4_eq]; simp [b0, b1, b2, b3, b4, List.append_assoc]

theorem not_pt_cli_13_self_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 13) τ₁ g ms)
    (hem : EventMatchesEntry interp r S g (.pt (ptAt 78)) (ptEntryOfNextEncrypt r ms))
    (hmemo : MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
      (runTraceMoves r ms) (runVis r ms)
      (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms) : False := by
  obtain ⟨b1, b2, _, _, _, _, _, hcs_b1, _, hcs_b2, hτ, hB1, hB2, _, _⟩ :=
    explainsCli_take13_cut_core_real (ms_tail := []) hfit hex.1 hex.2.1
      (by simpa using hex.2.2.1) (by simpa using hex.2.2.2)
  obtain ⟨rs₁, hb1_eq, hrs₁_kind, hrs₁_inits⟩ := send_blk_inits_of_xplBlock6 hcs_b1 hB1
  obtain ⟨rs₂, hb2_eq, hrs₂_kind, hrs₂_inits'⟩ := send_blk_inits_of_xplBlock6 hcs_b2 hB2
  have hwire40_eq_send39 : wireAt 40 = sendAt 39 := rfl
  rw [hwire40_eq_send39] at hb2_eq
  have hseg0 : seg 0 35 = .recv PtDead35.bundle0 :: PtDead35.call0Rng := rfl
  have hmp' := hex.2.1; rw [hτ, hseg0, hb1_eq, hb2_eq] at hmp'
  have hpref := ptAvoidFull_prefixTerms_pre78_rs_real hfit.1.2.1.1 hfit.1.2.2 hfit.1.1.1 hnb
    hrs₁_kind hrs₁_inits hrs₂_kind (fun c hc => cliCoins2_inits_sub c (hrs₂_inits' c hc)) hmp'
  exact CompMemoInjGt.not_pt_collision_of_ne_bytes_full hem hpref hmemo

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtDead
