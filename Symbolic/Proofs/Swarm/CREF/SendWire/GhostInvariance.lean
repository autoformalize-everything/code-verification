/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach

/-!
# Ghost Stamp and Prefix Invariance for `SendWire`

Proves that `setSendAddr g ts addr` (and its specializations `sendGhost` and `sendPendingGhost`)
leaves `gamma` unchanged on every term stamped below `ts`, preserving `MatchedPrefix`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.SendWire

open DY.Bytes.PartialProof2 (combine)
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.TR.FreshSigma

section SetSendAddrPP2
unseal DY.Bytes

private theorem isFreshSendWire_eq_false_of_stampsLt (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes)
    (h : MemoStampsLt ts
      (concretizeTrWire g x (fun y _ => DY.Bytes.rec (concretizeAll i S g) y))) :
    isFreshSendWire ts x.pack = false := by
  cases htrue' : isFreshSendWire ts x.pack with
  | false => rfl
  | true =>
    unfold isFreshSendWire at htrue'; rw [BytesView.view_pack] at htrue'; dsimp only at htrue'
    split at htrue'
    · next e he =>
      split at htrue'
      · next r hr =>
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at htrue'
        rcases x with ⟨v, rk, c, pc, ct, pq, ev⟩; dsimp only [concretizeTrWire] at he h
        have hct : MemoStampsLt ts (DY.Bytes.rec (concretizeAll i S g) ct) :=
          memoStampsLt_of_mem h (by simp)
        have hpv_e := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct; rw [he] at hpv_e
        rw [← hpv_e, DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g)] at hct
        rcases e with ⟨k, iv, msg⟩; dsimp only [concretizeSym] at hr hct
        have hmsg : MemoStampsLt ts (DY.Bytes.rec (concretizeAll i S g) msg) :=
          memoStampsLt_of_mem hct (by simp)
        have hpv_r := DY.Bytes.pack_view? DY.Random.Random msg; rw [hr] at hpv_r
        rw [← hpv_r, DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)] at hmsg
        dsimp only [concretizeRandom] at hmsg
        have hsz0 : r.size ≠ 0 := by omega
        simp only [hsz0, ↓reduceIte] at hmsg
        have hlt := hmsg r.pack r.pack (g.σ r.timestamp r.size) r
          (List.mem_cons_self ..) (BytesView.view_pack r)
        omega
      · cases htrue'
    · cases htrue'

theorem isFreshSendWire_eq_false_of_stampsLt_w (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (w : DY.Bytes)
    (hw : StampsLt i S g ts w) : isFreshSendWire ts w = false := by
  cases hvw : w.view? DY.TrWire.TrWireMsg.SubF with
  | none => simp [isFreshSendWire, hvw]
  | some x =>
    have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF w
    rw [hvw] at hpv; rw [← hpv]
    refine isFreshSendWire_eq_false_of_stampsLt i S g ts x ?_
    change MemoStampsLt ts (DY.Bytes.rec (concretizeAll i S g) w) at hw
    rwa [← hpv, DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll i S g)] at hw

private theorem gTrWire0_nonFresh_pp2 (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (σ : Nat → Nat → HwBytes) (addr₁ addr₂ : DY.Bytes → HwBytes) (ts : Nat)
    (haddr : ∀ w, isFreshSendWire ts w = false → addr₂ w = addr₁ w)
    (rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeTrWire ⟨σ, addr₁⟩) (concretizeTrWire ⟨σ, addr₂⟩)
      (DY.Bytes.rec (concretizeAll i S ⟨σ, addr₁⟩)) rec2 (MemoRel ts) := by
  intro x ih h
  have hfalse := isFreshSendWire_eq_false_of_stampsLt i S ⟨σ, addr₁⟩ ts x h
  rcases x with ⟨v, rk, c, pc, ct, pq, ev⟩
  dsimp only [concretizeTrWire, MemoRel] at h ⊢
  have hrk : rec2 rk = DY.Bytes.rec (concretizeAll i S ⟨σ, addr₁⟩) rk :=
    ih rk (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
  have hct : rec2 ct = DY.Bytes.rec (concretizeAll i S ⟨σ, addr₁⟩) ct :=
    ih ct (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
  have hpq : rec2 pq = DY.Bytes.rec (concretizeAll i S ⟨σ, addr₁⟩) pq :=
    ih pq (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
  rw [hrk, hct, hpq, haddr _ hfalse]

private theorem gamma'_of_nonFresh_addr (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (σ : Nat → Nat → HwBytes) (addr₁ addr₂ : DY.Bytes → HwBytes) (ts : Nat)
    (haddr : ∀ w, isFreshSendWire ts w = false → addr₂ w = addr₁ w) (b : DY.Bytes) :
    StampsLt i S ⟨σ, addr₁⟩ ts b → gamma' i S ⟨σ, addr₂⟩ b = gamma' i S ⟨σ, addr₁⟩ b := by
  have hpf : DY.Bytes.Proof2 (concretizeAll i S ⟨σ, addr₁⟩) (concretizeAll i S ⟨σ, addr₂⟩)
      (MemoRel ts) :=
    combine fun
      | ⟨0, _⟩ => by dsimp only [allFuns, DY.Libsignal.Composed.SubF.internal]; exact fun _ _ _ => rfl
      | ⟨1, _⟩ => by dsimp only [allFuns]; exact combine fun ⟨0, _⟩ _ _ _ => rfl
      | ⟨2, _⟩ => by dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gConcat0_pp2 ts _ _
      | ⟨3, _⟩ => by dsimp only [allFuns]; exact combine fun
          | ⟨0, _⟩ => gDhPk_pp2 i ts _ _ | ⟨1, _⟩ => gDh_pp2 i ts _ _
      | ⟨4, _⟩ => by dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gKdf0_pp2 i ts _ _
      | ⟨5, _⟩ => by dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gSym0_pp2 i ts _ _
      | ⟨6, _⟩ => by dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gTrunc0_pp2 ts _ _
      | ⟨7, _⟩ => by dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gVariant0_pp2 ts _ _
      | ⟨8, _⟩ => by dsimp only [allFuns]; exact combine fun
          | ⟨0, _⟩ => gKemPk_pp2 S ts _ _ | ⟨1, _⟩ => gKemEncap_pp2 i ts _ _
          | ⟨2, _⟩ => gKemSS_pp2 i S ts _ _ | ⟨3, _⟩ => gKemRej_pp2 S ts _ _
      | ⟨9, _⟩ => by dsimp only [allFuns]; exact combine fun
          | ⟨0, _⟩ => gVk_pp2 S ts _ _ | ⟨1, _⟩ => gSign_pp2 S ts _ _
      | ⟨10, _⟩ => by dsimp only [allFuns]; exact combine fun
          | ⟨0, _⟩ => gSpqrInit_pp2 S ts _ _ | ⟨1, _⟩ => gSpqrSendState_pp2 S ts _ _
          | ⟨2, _⟩ => gSpqrSendKey_pp2 S ts _ _ | ⟨3, _⟩ => gSpqrSendMsg_pp2 S ts _ _
          | ⟨4, _⟩ => gSpqrRecvState_pp2 S ts _ _ | ⟨5, _⟩ => gSpqrRecvKey_pp2 S ts _ _
          | ⟨6, _⟩ => gSpqrChainKey_pp2 S ts _ _
      | ⟨11, _⟩ => by
          dsimp only [allFuns]
          exact combine fun ⟨0, _⟩ => gTrWire0_nonFresh_pp2 i S σ addr₁ addr₂ ts haddr _
  exact hpf.prove b

theorem gamma'_setSendAddr_of_stampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (addr : HwBytes) (b : DY.Bytes) :
    StampsLt i S g ts b → gamma' i S (setSendAddr g ts addr) b = gamma' i S g b :=
  gamma'_of_nonFresh_addr i S g.σ g.addr (setSendAddr g ts addr).addr ts
    (fun w hw => by simp [setSendAddr, hw]) b

theorem gamma'_setSendAddr_rev_of_stampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (addr : HwBytes) (b : DY.Bytes) :
    StampsLt i S (setSendAddr g ts addr) ts b →
      gamma' i S g b = gamma' i S (setSendAddr g ts addr) b :=
  gamma'_of_nonFresh_addr i S g.σ (setSendAddr g ts addr).addr g.addr ts
    (fun w hw => by simp [setSendAddr, hw]) b

end SetSendAddrPP2

theorem gamma_setSendAddr_of_stampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (addr : HwBytes) (b : DY.Bytes) (h : StampsLt i S g ts b) :
    gamma i S (setSendAddr g ts addr) b = gamma i S g b :=
  congrArg ConcretizedTerm.bytes (gamma'_setSendAddr_of_stampsLt i S g ts addr b h)

section MatchedPrefixTransfer

variable {i : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {g : Ghost} {ts : Nat} {addr : HwBytes}

private theorem preKeyRecvMatches_setSendAddr (b : HwBytes) (terms : List DY.Bytes)
    (hv : ∀ t ∈ terms, StampsLt i S g ts t) :
    PreKeyRecvMatches i r₀ S (setSendAddr g ts addr) b terms ↔ PreKeyRecvMatches i r₀ S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    have hg := fun t ht => gamma_setSendAddr_of_stampsLt i S g ts addr t (hv t ht)
    simp only [PreKeyRecvMatches, hg ek (by simp), hg ct (by simp), hg msg (by simp)]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem eventMatchesEntry_setSendAddr (e : MachineEvent) (v : VisEntry)
    (hv : VisStampsLt i S g ts v) :
    EventMatchesEntry i r₀ S (setSendAddr g ts addr) e v ↔ EventMatchesEntry i r₀ S g e v := by
  obtain ⟨hv, hkeys⟩ := hv
  have hg : ∀ t ∈ v.terms, gamma i S (setSendAddr g ts addr) t = gamma i S g t :=
    fun t ht => gamma_setSendAddr_of_stampsLt i S g ts addr t (hv t ht)
  have hmap : v.terms.map (gamma i S (setSendAddr g ts addr)) = v.terms.map (gamma i S g) :=
    List.map_congr_left hg
  have hg1 : ∀ {t}, v.terms = [t] → gamma i S (setSendAddr g ts addr) t = gamma i S g t :=
    fun ht => hg _ (by simp [ht])
  unfold EventMatchesEntry; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper | leakRecord => exact exists_congr fun _ => and_congr_right fun ht => by rw [hg1 ht]
  | bundle =>
    match htm : v.terms with
    | [a, b, c, d] =>
      simp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch, hg a (by simp [htm]),
        hg b (by simp [htm]), hg c (by simp [htm]), hg d (by simp [htm])]
    | [a, b, c, d, o] =>
      simp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch, hg a (by simp [htm]),
        hg b (by simp [htm]), hg c (by simp [htm]), hg d (by simp [htm]), hg o (by simp [htm])]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  | preKeySend =>
    refine exists_congr fun _ => ?_
    match htm : v.terms with
    | [ek, ct, msg] =>
      simp only [SendMatches, hg ek (by simp [htm]), hg ct (by simp [htm]), hg msg (by simp [htm])]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | preKeyRecv =>
    match htm : v.terms with
    | [ek, ct, msg] | [ek, ct, msg, _] =>
      exact and_congr_left fun _ => preKeyRecvMatches_setSendAddr _ [ek, ct, msg]
        (fun t ht => hv t (by rw [htm]; simp at ht ⊢; tauto))
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun ht => and_congr_right fun _ => ?_
    rw [hg1 ht]
    exact and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => by
      rw [gamma_setSendAddr_of_stampsLt i S g ts addr ek (hkeys ek hek)]
  | fresh _ | unconstrained => rfl
  | kyberCoin _ => exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun ht => by rw [hg1 ht]
  | leakPq pq => cases pq <;> simp [hmap]

private theorem recvRep_setSendAddr {ms : List Move} {b : HwBytes} {t : DY.Bytes}
    (ht : t ∈ recvRepresentations i r₀ S g ms b)
    (htr : TraceEntriesLt i S g ts (runTraceMoves r₀ ms)) (addr : HwBytes) :
    t ∈ recvRepresentations i r₀ S (setSendAddr g ts addr) ms b := by
  have hg : ∀ {u}, StampsLt i S g ts u → gamma i S (setSendAddr g ts addr) u = gamma i S g u :=
    fun hu => gamma_setSendAddr_of_stampsLt i S g ts addr _ hu
  have ht_lt := traceEntriesLt_knows htr ht.1
  refine ⟨ht.1, by rw [hg ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
  obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ := stampsLt_parseTrSignalMsg ht_lt hparse
  have hm := ht.2.2.2 msg hparse
  exact ⟨by rw [hg hw_lt]; exact hm.1, by rw [hg hm_lt]; exact hm.2.1, hm.2.2.1, fun sm hsm =>
    have h := hm.2.2.2 sm hsm
    ⟨by rw [hg hct_lt]; exact h.1, by rw [hg hrk_lt]; exact h.2.1,
     by rw [hg hpq_lt]; exact h.2.2.1, h.2.2.2⟩⟩

private theorem matchedPrefix_send_aux {who : List Participant} {ms : List Move}
    {τ : List MachineEvent} (hmp : MatchedPrefix i r₀ S who g ms τ) (pt coins addr : HwBytes) :
    let g₁ := { g with σ := FreshSigma.updateFreshAt g.σ (runTraceMoves r₀ ms).length 32 pt }
    let g₂ := { g₁ with
      σ := FreshSigma.updateFreshAt g₁.σ ((runTraceMoves r₀ ms).length + 1) coins.length coins }
    MatchedPrefix i r₀ S who (setSendAddr g₂ (runTraceMoves r₀ ms).length addr) ms τ := by
  intro g₁ g₂
  obtain ⟨hc, hmr, hrf, hpf, href, hmp_for⟩ :=
    matchedPrefix_updateFreshAt (matchedPrefix_updateFreshAt hmp (Nat.le_refl _) 32 pt)
      (Nat.le_succ _) coins.length coins
  let ts := (runTraceMoves r₀ ms).length; have hts : (runTraceMoves r₀ ms).length ≤ ts := Nat.le_refl _
  have htr := traceEntriesLt_of_reachable i S g₂ ts hmr.2.2.1.1 hts
  have hg : ∀ {u}, StampsLt i S g₂ ts u → gamma i S (setSendAddr g₂ ts addr) u = gamma i S g₂ u :=
    fun hu => gamma_setSendAddr_of_stampsLt i S g₂ ts addr _ hu
  refine ⟨⟨hc.1, fun t ht => ?_, hc.2.2⟩, hmr, hrf, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (hg (stampsLt_setupPublic hts htr 5)).symm ▸ hc.2.1 r₀.spkSigTerm (by simp)
    · exact (hg (stampsLt_setupPublic hts htr 6)).symm ▸ hc.2.1 r₀.pqpkPubTerm (by simp)
    · exact (hg (stampsLt_setupPublic hts htr 7)).symm ▸ hc.2.1 r₀.pqpkSigTerm (by simp)
  · intro idx mv promote b p hmi hpp hcs hpw
    rw [hpf idx mv promote b p hmi hpp hcs hpw]
    exact exists_congr fun ek => and_congr_right fun hek => by
      rw [hg (stampsLt_of_mem_bobDoneBaseKeys (runTrace_take_le r₀ ms idx) htr hek)]
  · intro ev hev hkind
    have h := href ev hev hkind; revert h; split <;> intro h
    · exact recvRep_setSendAddr h htr addr
    · exact fun p hp => recvRep_setSendAddr (h p hp) htr addr
    · have hek_lt := traceEntriesLt_knows htr h.1; have hct_lt := traceEntriesLt_knows htr h.2.1
      have hmsg_lt := traceEntriesLt_knows htr h.2.2.1
      refine ⟨h.1, h.2.1, h.2.2.1,
        (preKeyRecvMatches_setSendAddr _ [_, _, _]
          (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption)).mpr
          h.2.2.2.1, ?_⟩
      obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := h.2.2.2.2
      obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ := stampsLt_parseTrSignalMsg hmsg_lt hparse
      exact ⟨p, hpw, msg, hparse, by rwa [hg hw_lt], by rwa [hg hm_lt], hspqr,
        by rwa [hg hct_lt'], by rwa [hg hrk_lt], by rwa [hg hpq_lt], hcnt, hver⟩
    · trivial
  · have hfor : ∀ {es vs}, List.Forall₂ (EventMatchesEntry i r₀ S g₂) es vs →
        (∀ v ∈ vs, VisStampsLt i S g₂ ts v) →
        List.Forall₂ (EventMatchesEntry i r₀ S (setSendAddr g₂ ts addr)) es vs := by
      intro es vs h; induction h with
      | nil => intro _; exact .nil
      | cons h0 _ ih =>
        intro hvs
        exact .cons ((eventMatchesEntry_setSendAddr _ _ (hvs _ (by simp))).mpr h0)
          (ih fun v hv => hvs v (List.mem_cons_of_mem _ hv))
    exact hfor hmp_for (runMoves_visStampsLt (r₀.setupMove :: ms) DY.Trace.nil opkNetOK_nil hts htr)

end MatchedPrefixTransfer

theorem matchedPrefix_sendGhost {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r₀ S who g ms τ)
    (pt coins : HwBytes) :
    MatchedPrefix interpretation r₀ S who
      (sendGhost g (runTraceMoves r₀ ms).length pt coins) ms τ :=
  matchedPrefix_send_aux hmp pt coins []

theorem matchedPrefix_sendPendingGhost {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent}
    (hmp : MatchedPrefix interpretation r₀ S who g ms τ) (pt coins : HwBytes) :
    MatchedPrefix interpretation r₀ S who
      (sendPendingGhost g (runTraceMoves r₀ ms).length pt coins) ms τ :=
  matchedPrefix_send_aux hmp pt coins pqHarnessAddrBytes

end Symbolic.Swarm.CREF.SendWire
