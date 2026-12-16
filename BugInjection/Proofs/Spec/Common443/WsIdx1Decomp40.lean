/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1DecompSwap
public import BugInjection.Proofs.Spec.Common443.WsIdx1PreKeyRep
public import BugInjection.Proofs.Spec.Common443.WsIdx1CensusDefs
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
public import BugInjection.Proofs.Spec.Common443.CompRX0Decomp
public import BugInjection.Proofs.Spec.Common443.CliCoinSplit
public import BugInjection.Proofs.Spec.Common443.CompRX0Bytes
public import BugInjection.Proofs.Spec.Common443.CompRX0Gamma
public import BugInjection.Proofs.Spec.Common443.CompRX0Mem
public import BugInjection.Proofs.Spec.Common443.CompRX0SS38
public import BugInjection.Proofs.Spec.Common443.WsIdx1PrefDefs
public import BugInjection.Proofs.Spec.Common443.CompRSchedBSalts

@[expose] public section
set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40

open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.HwEvents
open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
open Symbolic.BugInjection.Proofs.Common443

section Stale

open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.WsIdx1PreKeyRep
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open DY.Libsignal.Refinement
  (paddedVarint encodeField PbValue encodeWith canonicalVariation)

theorem paddedVarint_zero_inj :
    ∀ (s n m : Nat) (r₁ r₂ : HwBytes), n < s →
      paddedVarint n 0 ++ r₁ = paddedVarint m 0 ++ r₂ → n = m ∧ r₁ = r₂
  | 0, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | s + 1, n, m, r₁, r₂, hs, h => by
    rw [paddedVarint.eq_def n 0, paddedVarint.eq_def m 0] at h
    simp only [and_true] at h
    by_cases hn : n < 128 <;> by_cases hm : m < 128
    · simp only [hn, hm, ↓reduceIte, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      have h1 := congrArg BitVec.toNat h.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      exact ⟨by omega, h.2⟩
    · simp only [hn, hm, ↓reduceIte, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      have h1 := congrArg BitVec.toNat h.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
    · simp only [hn, hm, ↓reduceIte, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      have h1 := congrArg BitVec.toNat h.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
    · simp only [hn, hm, ↓reduceIte, List.cons_append, List.cons.injEq] at h
      have h1 := congrArg BitVec.toNat h.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      have ⟨hdiv, hr⟩ :=
        paddedVarint_zero_inj s (n / 128) (m / 128) r₁ r₂ (by omega) h.2
      exact ⟨by omega, hr⟩

theorem encodeField_bytes_inj {t : Nat} {b₁ b₂ r₁ r₂ : HwBytes}
    (h : encodeField t 0 0 (.bytes b₁) ++ r₁ =
      encodeField t 0 0 (.bytes b₂) ++ r₂) :
    b₁ = b₂ ∧ r₁ = r₂ := by
  simp only [encodeField, List.append_assoc] at h
  have ⟨hlen, hbr⟩ :=
    paddedVarint_zero_inj (b₁.length + 1) b₁.length b₂.length
      (b₁ ++ r₁) (b₂ ++ r₂) (by omega) (List.append_cancel_left h)
  exact List.append_inj hbr hlen

end Stale

section Concrete

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
attribute [local irreducible] Symbolic.BugInjection.hexBytes

def sendAt (n : Nat) : HwBytes :=
  match ((Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.trace)[n]? :
      Option MachineEvent) with
  | some (.send b) => b
  | _ => []

def ptAt (n : Nat) : HwBytes :=
  match ((Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.trace)[n]? :
      Option MachineEvent) with
  | some (.pt b) => b
  | _ => []

def rngAt (n : Nat) : HwBytes :=
  match ((Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.trace)[n]? :
      Option MachineEvent) with
  | some (.rng b) => b
  | _ => []

def rs0 : List MachineEvent :=
  ((Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.trace).take 35).tail

theorem rs0_length : rs0.length = 34 := rfl
theorem rs0_map_kind : rs0.map eventKind = List.replicate 34 .rng := rfl

theorem rs0_kind : ∀ e ∈ rs0, eventKind e = .rng :=
  fun _ he => List.eq_of_mem_replicate (rs0_map_kind ▸ List.mem_map_of_mem he)

theorem sendAt39_eq_wireAt40 : sendAt 39 = wireAt 40 := rfl

def wire0Chars : List Char := tf_chars_of_hex (wireAt 0)
def send37Chars : List Char := tf_chars_of_hex (sendAt 37)

theorem wireAt0_eq_hex :
    wireAt 0 = hexBytes (tf_str_of_hex (wireAt 0)) := rfl

theorem sendAt37_eq_hex :
    sendAt 37 = hexBytes (tf_str_of_hex (sendAt 37)) := rfl

set_option maxRecDepth 200000 in
theorem wire0Str_eq : (tf_str_of_hex (wireAt 0)) = String.ofList wire0Chars := rfl

set_option maxRecDepth 200000 in
theorem send37Str_eq :
    (tf_str_of_hex (sendAt 37)) = String.ofList send37Chars := rfl

def wire0Fast : HwBytes := hexBytes.go hexDigit wire0Chars
def send37Fast : HwBytes := hexBytes.go hexDigit send37Chars

theorem wireAt0_eq_fast : wireAt 0 = wire0Fast := by
  rw [wireAt0_eq_hex, wire0Str_eq, hexBytes_ofList]
  rfl

theorem sendAt37_eq_fast : sendAt 37 = send37Fast := by
  rw [sendAt37_eq_hex, send37Str_eq, hexBytes_ofList]
  rfl

set_option maxRecDepth 200000 in
theorem wire0Fast_byte4 : wire0Fast[4]? ≠ some 1#8 := by decide +kernel

theorem wireAt0_byte4 : (wireAt 0)[4]? ≠ some 1#8 := by
  rw [wireAt0_eq_fast]
  exact wire0Fast_byte4

set_option maxRecDepth 200000 in
theorem send37Fast_head? : send37Fast.head? = some 0x03#8 := by decide +kernel

theorem sendAt37_head? : (sendAt 37).head? = some 0x03#8 := by
  rw [sendAt37_eq_fast]
  exact send37Fast_head?

set_option maxRecDepth 200000 in
theorem send37Fast_len : send37Fast.length < 2 ^ 63 := by decide +kernel

theorem sendAt37_len : (sendAt 37).length < 2 ^ 63 := by
  rw [sendAt37_eq_fast]
  exact send37Fast_len

set_option maxRecDepth 200000 in
theorem wire40Fast_len : wire40Fast.length < 2 ^ 63 := by decide +kernel

theorem sendAt39_len : (sendAt 39).length < 2 ^ 63 := by
  rw [sendAt39_eq_wireAt40, wireAt40_eq_fast]
  exact wire40Fast_len

set_option maxRecDepth 200000 in
theorem send37Fast_parses : (parsePreKeyWire send37Fast).isSome = true := by
  decide +kernel

theorem sendAt37_parses : ∃ q, parsePreKeyWire (sendAt 37) = some q := by
  rw [sendAt37_eq_fast]
  exact Option.isSome_iff_exists.mp send37Fast_parses

set_option maxRecDepth 200000 in
theorem send37Fast_hasTag4 : CompRBobInit.hasTag4 send37Fast = false := by
  decide +kernel

theorem rs0_eq_cons : rs0 = .rng (rngAt 1) :: rs0.tail := rfl

set_option maxRecDepth 200000 in
theorem clamp_rng1_lookup :
    compLookupPub (clamp (rngAt 1)) = WsIdx1CensusDefs.ek1PubKey := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem rs0_coinHeads_eq :
    CompRX0Gamma.coinHeads (rs0.tail.take 32) = compKyberE1 := by decide +kernel

set_option maxRecDepth 200000 in
theorem compKyberEncaps_e1_take1568 :
    (compKyberEncaps compKyberE1).take 1568 = compKyberCt1 := by decide +kernel

set_option maxRecDepth 200000 in
theorem send37Fast_baseKey :
    (parsePreKeyWire send37Fast).map (·.baseKey) =
      some (ecKey WsIdx1CensusDefs.ek1PubKey) := by decide +kernel

set_option maxRecDepth 200000 in
theorem send37Fast_kyberCiphertext :
    (parsePreKeyWire send37Fast).bind (·.kyberCiphertext) =
      some (kyberKey compKyberCt1) := by decide +kernel

set_option maxRecDepth 200000 in
theorem wire40Fast_baseKey_full :
    (parsePreKeyWire wire40Fast).map (·.baseKey) =
      some (ecKey WsIdx1CensusDefs.ek1PubKey) := by decide +kernel

set_option maxRecDepth 200000 in
theorem wire40Fast_kyberCiphertext :
    (parsePreKeyWire wire40Fast).bind (·.kyberCiphertext) =
      some (kyberKey compKyberCt1) := by decide +kernel

open DY.Libsignal.Refinement (encodeField encodeWith canonicalVariation)

def canonicalVariationFast : DY.Libsignal.Refinement.EncodingVariation :=
  ⟨4, [], 0, 0, [.known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0]⟩

theorem canonicalVariationFast_eq : canonicalVariationFast = canonicalVariation :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.canonicalVariation_eq.symm

def innerWirePrefixAtFast (c : Nat) (p : PreKeyFields) : HwBytes :=
  encodeWith canonicalVariationFast
      ⟨4, p.inner.senderRatchetKey.bytes.toList, c, 0, p.inner.ciphertext⟩ ++
    encodeField 5 0 0 (.bytes p.inner.pqRatchet)

theorem innerWirePrefixAtFast_eq (c : Nat) (p : PreKeyFields) :
    innerWirePrefixAtFast c p = WsIdx1PreKeyRep.innerWirePrefixAt c p := by
  unfold innerWirePrefixAtFast WsIdx1PreKeyRep.innerWirePrefixAt
  rw [canonicalVariationFast_eq]

def checkCanonAt (c : Nat) (w : HwBytes) : Bool :=
  match parsePreKeyWire w with
  | none => false
  | some p =>
    let body := p.message.take (p.message.length - 8)
    let pfx := innerWirePrefixAtFast c p
    decide (p.inner.counter = BitVec.ofNat 32 c) &&
    decide (p.inner.messageVersion = 4) &&
    decide (body = pfx ++ body.drop pfx.length)

theorem canon_of_checkCanonAt {c : Nat} {w : HwBytes}
    (h : checkCanonAt c w = true) (p : PreKeyFields)
    (hp : parsePreKeyWire w = some p) :
    WsIdx1PreKeyRep.InnerWireCanonicalAt c p := by
  unfold checkCanonAt at h
  rw [hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, innerWirePrefixAtFast_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

set_option maxRecDepth 200000 in
theorem check_wire40Fast : checkCanonAt 1 wire40Fast = true := by decide +kernel

theorem wireAt40_canon {p : PreKeyFields}
    (hp : parsePreKeyWire (wireAt 40) = some p) :
    WsIdx1PreKeyRep.InnerWireCanonicalAt 1 p := by
  rw [wireAt40_eq_fast] at hp
  exact canon_of_checkCanonAt check_wire40Fast p hp

set_option maxRecDepth 200000 in
theorem checkOuter_wire40Fast :
    CompFitsNames.checkPreKeyOuter
      Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.setup
      compI0 wire40Fast = true := by decide +kernel

theorem sendAt37_baseKey {q : PreKeyFields}
    (hq : parsePreKeyWire (sendAt 37) = some q) :
    q.baseKey = ecKey WsIdx1CensusDefs.ek1PubKey := by
  have h1 := send37Fast_baseKey
  rw [sendAt37_eq_fast] at hq
  rw [hq] at h1
  exact Option.some.inj h1

theorem sendAt37_kyberCiphertext {q : PreKeyFields}
    (hq : parsePreKeyWire (sendAt 37) = some q) :
    q.kyberCiphertext = some (kyberKey compKyberCt1) := by
  have h1 := send37Fast_kyberCiphertext
  rw [sendAt37_eq_fast] at hq
  rw [hq] at h1
  exact h1

theorem wireAt40_baseKey_full {q : PreKeyFields}
    (hq : parsePreKeyWire (wireAt 40) = some q) :
    q.baseKey = ecKey WsIdx1CensusDefs.ek1PubKey := by
  have h1 := wire40Fast_baseKey_full
  rw [wireAt40_eq_fast] at hq
  rw [hq] at h1
  exact Option.some.inj h1

theorem wireAt40_kyberCiphertext {q : PreKeyFields}
    (hq : parsePreKeyWire (wireAt 40) = some q) :
    q.kyberCiphertext = some (kyberKey compKyberCt1) := by
  have h1 := wire40Fast_kyberCiphertext
  rw [wireAt40_eq_fast] at hq
  rw [hq] at h1
  exact h1

end Concrete

theorem at?_trSt_encNextTr' (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq j : Nat) :
    ((encNextTr tr₂ me sIdx stA cl pq).at? j : Option TRStEntry) =
      if j = tr₂.length + 5 then some (TRStE me (encSt tr₂ stA cl))
      else (tr₂.at? j : Option TRStEntry) :=
  CompRVariantFree38.at?_trSt_encNextTr tr₂ me sIdx stA cl pq j

theorem runMoves_cons_fst₀ (m : Move) (ms : List Move) (tr : ExecTrace) :
    (runMoves (m :: ms) tr).1 = (runMoves ms (m.next tr)).1 := rfl

theorem aliceStartState_ns_zero (tr₁ : ExecTrace) (b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    (aliceStartState tr₁ b o).ns = 0 := rfl

theorem aliceStartState_pn_zero (tr₁ : ExecTrace) (b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    (aliceStartState tr₁ b o).pn = 0 := rfl

theorem explains_swap2 {i : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {τ : List MachineEvent} {P₁ mid₂ post : List Move} {me : Participant}
    {s₁ cl₁ pq₁ e₁ c₁ s₂ cl₂ pq₂ e₂ c₂ e' c' : Nat} {ek ct : DY.Bytes}
    (hek : NetMsgAt ek e' (runTraceMoves r P₁))
    (hct : NetMsgAt ct c' (runTraceMoves r P₁))
    (hγ₁ : (received (runTraceMoves r P₁) [e₁, c₁]).map (gamma i S g) =
      [gamma i S g ek, gamma i S g ct])
    (hγ₂ : (received
        (runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂))
        [e₂, c₂]).map (gamma i S g) = [gamma i S g ek, gamma i S g ct])
    (hex : ExplainsMoves i r S who ok g
      (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: post) τ) :
    let ms := P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
      .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: post
    let ms' := P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e', c')) :: mid₂ ++
      .encrypt me s₂ cl₂ pq₂ (some (e', c')) :: post
    ExplainsMoves i r S who ok g ms' τ ∧
      runTraceMoves r ms' = runTraceMoves r ms ∧
      preKeyRepresentations i r S g ms' = preKeyRepresentations i r S g ms := by
  dsimp only
  have hA : ∀ (w₁ w₂ : Option (Nat × Nat)) (X : List Move),
      P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ w₂ :: X =
      P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ ::
        (mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: X) := by
    intros
    simp only [List.append_assoc, List.cons_append]
  rw [hA] at hex
  obtain ⟨hex₁, htr₁, hrep₁⟩ :=
    WsIdx1DecompSwap.explains_swap_append hek hct hγ₁ hex
  rw [← hA] at hex₁ htr₁ hrep₁
  rw [← hA (some (e₁, c₁))] at htr₁ hrep₁
  have htrP :
      runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e', c')) :: mid₂) =
      runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂) := by
    rw [WsIdx1DecompSwap.runTrace_append, WsIdx1DecompSwap.runTrace_append,
      runMoves_cons_fst₀, runMoves_cons_fst₀,
      WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _
        (some (e', c')) (some (e₁, c₁))]
  have hekP :
      NetMsgAt ek e'
        (runTraceMoves r
          (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e', c')) :: mid₂)) := by
    rw [WsIdx1DecompSwap.runTrace_append]
    exact netMsgAt_runMoves _ hek
  have hctP :
      NetMsgAt ct c'
        (runTraceMoves r
          (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e', c')) :: mid₂)) := by
    rw [WsIdx1DecompSwap.runTrace_append]
    exact netMsgAt_runMoves _ hct
  obtain ⟨hex₂, htr₂, hrep₂⟩ :=
    WsIdx1DecompSwap.explains_swap_append hekP hctP
      (by rw [htrP]; exact hγ₂) hex₁
  exact ⟨hex₂, htr₂.trans htr₁, hrep₂.trans hrep₁⟩

theorem runTrace_snoc (r : Records) (P : List Move) (m : Move) :
    runTraceMoves r (P ++ [m]) = m.next (runTraceMoves r P) := by
  rw [xpl_runTrace_eq, xpl_runTrace_eq, runMoves_append_fst]
  rfl

theorem decrypt_next_eq_of_invisibleNoEffect {tr : ExecTrace} {m : Move}
    (hm : InvisibleNoEffect tr m) (hd : m.decryptMsgIdx? ≠ none) :
    m.next tr = tr := by
  have hv := hm.1
  cases m with
  | decrypt me si mi pq sm w =>
    apply XplSteps.xpl_decrypt_next
    rcases h : tr.getMessageSentAt mi with _ | b
    · rfl
    · exfalso
      simp [Move.vis, decVis, h] at hv
  | decryptSkipped me si mi k pq sm w =>
    apply XplSteps.xpl_decryptSkipped_next
    rcases h : tr.getMessageSentAt mi with _ | b
    · rfl
    · exfalso
      simp [Move.vis, decVis, h] at hv
  | _ => simp [Move.decryptMsgIdx?] at hd

theorem decryptNoop_snoc {r : Records} {P : List Move} {m : Move}
    (hP : WsIdx1DecryptNoop.DecryptNoop r P)
    (hm : m.decryptMsgIdx? ≠ none →
      m.vis (runTraceMoves r P) = [] ∧
        m.next (runTraceMoves r P) = runTraceMoves r P) :
    WsIdx1DecryptNoop.DecryptNoop r (P ++ [m]) := by
  intro k m' hk hd
  rcases Nat.lt_or_ge k P.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length hlt.le]
    exact hP k m' hk hd
  · rw [List.getElem?_append_right hge] at hk
    obtain rfl : k = P.length := by
      rcases h : k - P.length with _ | n
      · omega
      · rw [h] at hk
        simp at hk
    rw [Nat.sub_self] at hk
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    rw [List.take_left]
    exact hm hd

theorem decryptNoop_append_movesFrom {r : Records} :
    ∀ {P seg : List Move},
      WsIdx1DecryptNoop.DecryptNoop r P →
      MovesFrom InvisibleNoEffect (runTraceMoves r P) seg →
      WsIdx1DecryptNoop.DecryptNoop r (P ++ seg)
  | P, [], hP, _ => by
    rw [List.append_nil]
    exact hP
  | P, m :: seg, hP, ⟨hm, hseg⟩ => by
    have h1 := decryptNoop_snoc hP
      (fun hd => ⟨hm.1, decrypt_next_eq_of_invisibleNoEffect hm hd⟩)
    have h2 := decryptNoop_append_movesFrom h1
      (by rw [runTrace_snoc]; exact hseg)
    simpa only [List.append_assoc, List.singleton_append] using h2

theorem decryptNoop_split40 {r : Records} {pre mid mid₂ post₂ : List Move}
    {A E₁ E₂ : Move} (hA : A.decryptMsgIdx? = none)
    (hE₁ : E₁.decryptMsgIdx? = none) (hE₂ : E₂.decryptMsgIdx? = none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect (A.next (runTraceMoves r pre)) mid)
    (hmid₂ : MovesFrom InvisibleNoEffect
      (E₁.next (runTraceMoves r (pre ++ A :: mid))) mid₂)
    (hpost : MovesFrom InvisibleNoEffect
      (E₂.next (runTraceMoves r (pre ++ A :: mid ++ E₁ :: mid₂))) post₂) :
    WsIdx1DecryptNoop.DecryptNoop r
      (pre ++ A :: mid ++ E₁ :: mid₂ ++ E₂ :: post₂) := by
  have h0 : WsIdx1DecryptNoop.DecryptNoop r [] := fun k m hk => by simp at hk
  have h1 := decryptNoop_append_movesFrom h0
    (by rw [xpl_runTrace_eq]; exact hpre)
  rw [List.nil_append] at h1
  have h2 := decryptNoop_snoc h1 (fun hd => absurd hA hd)
  have h3 := decryptNoop_append_movesFrom h2
    (by rw [runTrace_snoc]; exact hmid)
  have h4 := decryptNoop_snoc h3 (fun hd => absurd hE₁ hd)
  have h5 := decryptNoop_append_movesFrom h4 (by
    rw [runTrace_snoc, List.append_assoc, List.singleton_append]
    exact hmid₂)
  have h6 := decryptNoop_snoc h5 (fun hd => absurd hE₂ hd)
  have h7 := decryptNoop_append_movesFrom h6 (by
    rw [runTrace_snoc]
    simpa only [List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using hpost)
  simpa only [List.append_assoc, List.singleton_append,
    List.cons_append, List.nil_append] using h7

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts

theorem census_encSt_eq : @Census443Defs.encSt = @CompPrefixInvEnc.encSt := rfl

theorem census_encNextTr_eq :
    @Census443Defs.encNextTr = @CompPrefixInvEnc.encNextTr := rfl

attribute [local irreducible] setupPublic setupSecret

theorem split3_take_get {α : Type _} (P : List α) (a : α) (M : List α) (b : α)
    (N : List α) (c : α) (Q : List α) :
    let L := P ++ a :: M ++ b :: N ++ c :: Q
    L.take P.length = P ∧ L[P.length]? = some a ∧
      L.take (P ++ a :: M).length = P ++ a :: M ∧
      L[(P ++ a :: M).length]? = some b ∧
      L.take (P ++ a :: M ++ b :: N).length = P ++ a :: M ++ b :: N ∧
      L[(P ++ a :: M ++ b :: N).length]? = some c := by
  dsimp only
  have h₁ : P ++ a :: M ++ b :: N ++ c :: Q =
      P ++ a :: (M ++ b :: N ++ c :: Q) := by
    simp only [List.append_assoc, List.cons_append]
  have h₂ : P ++ a :: M ++ b :: N ++ c :: Q =
      (P ++ a :: M) ++ b :: (N ++ c :: Q) := by
    simp only [List.append_assoc, List.cons_append]
  refine ⟨by rw [h₁]; exact List.take_left, by rw [h₁]; simp,
    by rw [h₂]; exact List.take_left, by rw [h₂]; simp, List.take_left, by simp⟩

theorem split3_lt₁ {α : Type _} (P : List α) {a : α} (M : List α) :
    P.length < (P ++ a :: M).length := by
  simp only [List.length_append, List.length_cons]
  omega

theorem split3_lt₂ {α : Type _} (P : List α) {b : α} (N : List α) :
    P.length < (P ++ b :: N).length := by
  simp only [List.length_append, List.length_cons]
  omega

theorem c_out_eq : @Census443Defs.iniAliceOut = @CompTrace.aliceOut := rfl

theorem c_st_eq :
    @Census443Defs.iniAliceStartState = @CompPrefixInvBundle.aliceStartState := rfl

theorem c_tr_eq :
    @Census443Defs.iniAliceStartTr = @CompPrefixInvBundle.aliceStartTrOfOut := rfl

theorem a_out_eq : @CompPrefixInvAlice.iniAliceOut = @CompTrace.aliceOut := rfl

theorem a_tr_eq :
    @CompPrefixInvAlice.iniAliceStartTr =
      @CompPrefixInvBundle.aliceStartTrOfOut := rfl

theorem links40Own_of {r : Records} {pre mid mid₂ post₂ : List Move}
    {hb : DY.Libsignal.PQXDH.BundleHandles} {sh s₁ s₂ cl₁ cl₂ : Nat}
    {tr₁ tr₂ tr₃ : ExecTrace} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {stA : DY.Libsignal.TripleRatchet.TRState}
    (ho : o = aliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none)
    (hstA : stA = aliceStartState tr₁ r.bob o)
    (htr₁ : runTraceMoves r pre = tr₁)
    (htr₂ : runTraceMoves r
      (pre ++ .aliceStart r.alice r.bob 4 6 hb sh :: mid) = tr₂)
    (htr₃ : runTraceMoves r
      (pre ++ .aliceStart r.alice r.bob 4 6 hb sh :: mid ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂) = tr₃)
    (hA : (Move.aliceStart r.alice r.bob 4 6 hb sh).next tr₁ =
      aliceStartTrOfOut tr₁ r.alice r.bob o)
    (hE₁ : (Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
      encNextTr tr₂ r.alice s₁ stA cl₁ (tr₂.length + 2))
    (hE₂ : (Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₃ =
      encNextTr tr₃ r.alice s₂ (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2)) :
    WsIdx1PrefDefs.Links40Own r
      (pre ++ .aliceStart r.alice r.bob 4 6 hb sh :: mid ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂ ++
        .encrypt r.alice s₂ cl₂ (tr₃.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: post₂)
      tr₁ tr₂ tr₃ cl₁ cl₂ := by
  obtain ⟨t₁, g₁, t₂, g₂, t₃, g₃⟩ :=
    split3_take_get pre (.aliceStart r.alice r.bob 4 6 hb sh) mid
      (.encrypt r.alice s₁ cl₁ (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))) mid₂
      (.encrypt r.alice s₂ cl₂ (tr₃.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))) post₂
  refine ⟨_, _, _, hb, sh, s₁, s₂, split3_lt₁ pre mid,
    split3_lt₂ (pre ++ _ :: mid) mid₂,
    by rw [t₁, htr₁], g₁, by rw [t₂, htr₂], g₂, by rw [t₃, htr₃], g₃,
    by rw [c_tr_eq, c_out_eq, ← ho]; exact hA,
    by rw [census_encNextTr_eq, c_st_eq, c_out_eq, ← ho, ← hstA]; exact hE₁,
    by rw [census_encNextTr_eq, census_encSt_eq, c_st_eq, c_out_eq, ← ho,
      ← hstA]; exact hE₂⟩

theorem movesFrom_census {tr : ExecTrace} {δ : List Move}
    (hnb : CompRX0Top.NoBrkTr (runMoves δ tr).1)
    (h : MovesFrom InvisibleNoEffect tr δ) :
    Census443Defs.MovesFrom Census443Defs.InvisibleNoEffect tr δ :=
  CompRX0SS38.movesFrom_to_census443 hnb h

theorem aliceOut_ek_eq (tr : ExecTrace) (ikA ikB spk pqpk : DY.Bytes) :
    (aliceOut tr ikA ikB spk pqpk none).ek =
      DY.DiffieHellman.dhPk (randTerm tr.length 32) := rfl

theorem x40_eq (r : Records) (tr₁ tr₂ tr₃ : ExecTrace) (cl₁ cl₂ : Nat) :
    let o := aliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    WsIdx1CensusDefs.x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂ =
      ⟨o.ek, o.ct,
        encOut tr₃ (encSt tr₂ (aliceStartState tr₁ r.bob o) cl₁)
          cl₂ (tr₃.length + 2)⟩ := rfl

theorem census_recvAt_eq : @WsIdx1CensusDefs.recvAt = @wireAt := rfl

theorem prk_x40_eq : @WsIdx1PreKeyRep.x40Idx1 = @WsIdx1CensusDefs.x40Idx1 := rfl

theorem prk_recvAt_eq : @WsIdx1PreKeyRep.recvAt = @WsIdx1CensusDefs.recvAt := rfl

theorem prk_wire3_eq :
    WsIdx1PreKeyRep.wire3Idx1Bytes = WsIdx1CensusDefs.wire3Idx1Bytes := by
  show WsIdx1PreKeyRep.recvAt 40 = WsIdx1CensusDefs.recvAt 40
  rw [prk_recvAt_eq]

theorem census_wire3_eq : WsIdx1CensusDefs.wire3Idx1Bytes = wireAt 40 := by
  show WsIdx1CensusDefs.recvAt 40 = wireAt 40
  rw [census_recvAt_eq]

end Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40
