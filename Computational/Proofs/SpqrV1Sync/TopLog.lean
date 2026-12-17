/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSpqrWindowHonest -- proof-setup: allow-public-import

/-!
# SPQR V1 Ghost-Log Agreement, Good Runs, and Honest FIFO Acceptance

Relates the SPQR game's receiver window `spqrWindowOk` to the binary chain invariant via `LogAgree`
(`spqrWindowOk_iff`). Proves via the coupled braid-and-chain invariant `TopInv` that KEM-good
executions of `spqrGame (spqrV1SessionUniformCoins F K)` never set `win` (`goodRun_win_false`), and
that honest FIFO schedules are accepted with the sender's salt (`fifoRun_accepted`).
-/

public section

namespace CryptoVerification.SpqrV1Sync.TopLog

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoGames.LibsignalSession (ShaCompress SpqrLog spqrPos spqrWindowOk)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (inSync_of_a inSync_of_b inSync_recvA_stay
  inSync_recvB_stay inSync_advanceA inSync_advanceB inSync_codec genAt_congr inSync_sendA_tight
  inSync_sendB_tight runT_inSync length_keyAt)

/-! ## Ghost-log agreement and receiver window -/

private def elp_payloadBytes {P : PolyApi} : MessagePayload P → Bytes
  | .hdr c | .ek c | .ekCt1Ack c | .ct1 c | .ct2 c => encode_chunk c
  | .none | .ct1Ack _ => []

theorem spqrPos_serialize {P : PolyApi} (m : Message P) (idx : BitVec 32) (hE : m.epoch ≠ 0#64) :
    spqrPos (m.serialize idx) = some (m.epoch.toNat, idx.toNat) := by
  have hpre : msg_preamble (m.serialize idx) =
      .ok { version := 1#8, epoch := m.epoch, index := idx,
            remaining := (MessageType.from_payload m.payload).toU8 :: elp_payloadBytes m.payload } := by
    have hser : m.serialize idx = 1#8 :: (encode_varint m.epoch [] ++ (encode_varint (idx.zeroExtend 64) [] ++
        ((MessageType.from_payload m.payload).toU8 :: elp_payloadBytes m.payload))) := by
      rcases m with ⟨_, p⟩; cases p <;> simp [Message.serialize, elp_payloadBytes, encode_chunk,
                 encode_varint, List.append_assoc]
    have h32 : (idx.zeroExtend 64).toNat < 2 ^ 32 := by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; have := idx.isLt; omega
    have hidx : (idx.zeroExtend 64).setWidth 32 = idx := by
      simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by omega : 32 ≤ 64), BitVec.setWidth_eq]
    rw [hser]
    simp only [msg_preamble, LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec.decode_varint_encode_varint, hE, h32, hidx, bind, Except.bind, ↓reduceIte]
  rw [msg_preamble_eq_msgPreamble?] at hpre
  unfold spqrPos
  cases hp : CryptoVerification.LibsignalSpqr.msgPreamble? (m.serialize idx) with
  | none => simp [hp] at hpre
  | some p =>
    simp only [hp, Except.ok.injEq, MsgPreamble.ofLibsignalSpqr] at hpre
    rcases p with ⟨_, _, _, _⟩; injection hpre with _ hep hix _; subst hep hix; rfl

abbrev posList (ms : List (List (BitVec 8))) : List (ℕ × ℕ) := ms.filterMap spqrPos

/-- Agreement between a party's `SpqrLog` header positions and the chain ghost `(sE, sC, R)`. -/
structure LogAgree (log : SpqrLog) (sE : ℕ) (sC : ℕ → ℕ) (R : ℕ → Finset ℕ) : Prop where
  hsE : sE = log.maxSendEpoch - 1
  hsent : ∀ E i, (E, i) ∈ posList log.sent ↔ 1 ≤ E ∧ 1 ≤ i ∧ i ≤ sC (E - 1)
  hsentParse : ∀ m ∈ log.sent, (spqrPos m).isSome
  hrecvd : ∀ E i, (E, i) ∈ posList log.recvd ↔ 1 ≤ E ∧ i ∈ R (E - 1)

theorem logAgree_init : LogAgree default 0 (fun _ => 0) (fun _ => ∅) :=
  ⟨rfl, fun _ _ => ⟨fun h => (by cases h), fun ⟨_, _, _⟩ => (by omega)⟩, fun _ hm => (by cases hm),
    fun _ _ => ⟨fun h => (by cases h), fun ⟨_, hi⟩ => (by simp at hi)⟩⟩

private theorem elc_foldl_max_eq_sup (L : List (ℕ × ℕ)) (a : ℕ) :
    L.foldl (fun m p => max m p.2) a = max a ((L.map Prod.snd).toFinset.sup id) := by
  induction L generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.toFinset_cons, Finset.sup_insert, id_eq, ih]
    exact Nat.max_assoc a p.2 _

theorem recvCtr_eq_sup {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (E : ℕ) (hE : 1 ≤ E) : log.recvCtr E = (R (E - 1)).sup id := by
  unfold SpqrLog.recvCtr
  rw [elc_foldl_max_eq_sup, Nat.zero_max]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  exact ⟨fun ⟨E', i', ⟨hm, hE'⟩, hi'⟩ => hE' ▸ hi' ▸ ((h.hrecvd E' i').mp hm).2, fun hi =>
    ⟨E, i, ⟨(h.hrecvd E i).mpr ⟨hE, hi⟩, rfl⟩, rfl⟩⟩

private theorem elw_sup_mem_of_pos (S : Finset ℕ) (h : 1 ≤ S.sup id) : S.sup id ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert a s _ ih =>
    rw [Finset.sup_insert, id_eq] at h ⊢; rw [Finset.mem_insert]
    rcases le_total (s.sup id) a with hle | hle
    · exact Or.inl (sup_eq_left.2 hle)
    · rw [sup_eq_right.2 hle] at h ⊢
      exact Or.inr (ih h)

/-- Under `LogAgree`, `spqrWindowOk` on header `(E, i)` with `1 ≤ E` matches the chain acceptance
conditions at epoch `E - 1`. -/
theorem spqrWindowOk_iff {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (m : List (BitVec 8)) (E i : ℕ) (hpos : spqrPos m = some (E, i))
    (hE : 1 ≤ E) :
    spqrWindowOk log m = true ↔
      (sE - 1 ≤ E - 1 ∧ 1 ≤ i ∧ i ∉ R (E - 1) ∧
        ((R (E - 1)).sup id < i → i - (R (E - 1)).sup id ≤ 25000) ∧
        (i < (R (E - 1)).sup id → (R (E - 1)).sup id ≤ i + 2000)) := by
  have hsE := h.hsE; have hE0 : E ≠ 0 := by omega
  have hrecvd : (E, i) ∈ posList log.recvd ↔ i ∈ R (E - 1) := by
    rw [h.hrecvd E i]
    exact and_iff_right hE
  simp only [spqrWindowOk, hpos, hE0, ↓reduceIte, recvCtr_eq_sup h E hE, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.eq_false_iff, ne_eq, List.contains, List.elem_iff]
  rw [show (E, i) ∈ log.recvd.filterMap spqrPos ↔ i ∈ R (E - 1) from hrecvd]
  refine ⟨fun ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩, h6⟩ => ⟨by omega, h2, h6, h4, h5⟩, fun ⟨h1, h2, h6, h4, h5⟩ =>
    ⟨⟨⟨⟨⟨by omega, h2⟩, fun he => h6 (he ▸ elw_sup_mem_of_pos (R (E - 1)) (he ▸ h2))⟩, h4⟩, h5⟩, h6⟩⟩

private theorem els_foldl_max_init {α : Type} (f : α → ℕ) (xs : List α) (a : ℕ) :
    xs.foldl (fun m p => max m (f p)) a = max a (xs.foldl (fun m p => max m (f p)) 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max a (f x)), ih (f x), Nat.max_assoc]

private theorem els_foldl_max_cons {α : Type} (f : α → ℕ) (x : α) (xs : List α) :
    (x :: xs).foldl (fun m p => max m (f p)) 0 = max (f x) (xs.foldl (fun m p => max m (f p)) 0) := by
  simp only [List.foldl_cons, Nat.zero_max, els_foldl_max_init f xs (f x)]

private theorem els_maxSendEpoch_cons (log : SpqrLog) (m : List (BitVec 8)) (E i : ℕ) (hpos : spqrPos m = some (E, i)) :
    ({ log with sent := m :: log.sent } : SpqrLog).maxSendEpoch = max E log.maxSendEpoch := by
  simp [SpqrLog.maxSendEpoch, hpos, els_foldl_max_cons (fun p : ℕ × ℕ => p.1)]

theorem logAgree_send {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (m : List (BitVec 8)) (E : ℕ) (hE : 1 ≤ E)
    (hmono : log.maxSendEpoch ≤ E) (hpos : spqrPos m = some (E, sC (E - 1) + 1)) :
    LogAgree { log with sent := m :: log.sent } (E - 1)
      (Function.update sC (E - 1) (sC (E - 1) + 1)) R := by
  refine ⟨by rw [els_maxSendEpoch_cons log m E _ hpos]; omega, fun E' i => ?_, fun m' hm' =>
            (List.mem_cons.mp hm').elim (fun h' => by simp [h', hpos]) (h.hsentParse m'), h.hrecvd⟩
  simp only [posList, List.filterMap_cons, hpos, List.mem_cons, Prod.mk.injEq, h.hsent E' i]
  by_cases hEE : E' = E
  · subst hEE
    rw [Function.update_self]
    omega
  · by_cases hE'1 : 1 ≤ E'
    · rw [Function.update_of_ne (by omega : E' - 1 ≠ E - 1)]
      simp [hEE]
    · omega

theorem logAgree_recv {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (m : List (BitVec 8)) (E i : ℕ) (hE : 1 ≤ E)
    (hpos : spqrPos m = some (E, i)) :
    LogAgree { log with recvd := m :: log.recvd } sE sC
      (Function.update R (E - 1) (insert i (R (E - 1)))) := by
  refine ⟨h.hsE, h.hsent, h.hsentParse, fun E' i' => ?_⟩
  simp only [posList, List.filterMap_cons_some hpos, List.mem_cons, Prod.mk.injEq, h.hrecvd]
  by_cases hEE : E' = E
  · subst hEE
    simp only [true_and, Function.update_self, Finset.mem_insert]
    exact ⟨fun h' => ⟨hE, h'.imp id And.right⟩, fun ⟨_, h'⟩ => h'.imp id fun hm => ⟨hE, hm⟩⟩
  · simp only [hEE, false_and, false_or]
    exact ⟨fun ⟨hE', hi'⟩ => ⟨hE', by rwa [Function.update_of_ne (by omega : E' - 1 ≠ E - 1)]⟩,
      fun ⟨hE', hi'⟩ => ⟨hE', by rwa [Function.update_of_ne (by omega : E' - 1 ≠ E - 1)] at hi'⟩⟩

theorem sendCtr_le_length {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (E : ℕ) (hE : 1 ≤ E) : sC (E - 1) ≤ log.sent.length := by
  let S := (Finset.Icc 1 (sC (E - 1))).map ⟨fun i => (E, i), fun _ _ heq => (Prod.mk.injEq .. |>.mp heq).2⟩
  have hsub : S ⊆ (posList log.sent).toFinset := fun p hp => by
    rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩; rw [Finset.mem_Icc] at hi; exact List.mem_toFinset.mpr
                                  ((h.hsent E i).mpr ⟨hE, hi.1, hi.2⟩)
  exact ((by simp [S, Nat.card_Icc] : sC (E - 1) = S.card) ▸ Finset.card_le_card hsub).trans
            ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

theorem sendCtr_sum_le_length {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (n : ℕ) : ∑ e ∈ Finset.range n, sC e ≤ log.sent.length := by
  let S := ((Finset.range n).sigma fun e => Finset.Icc 1 (sC e)).map
    ⟨fun p =>
      (p.1 + 1, p.2),
        by rintro ⟨_, _⟩ ⟨_, _⟩ heq; simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢; omega⟩
  have hsub : S ⊆ (posList log.sent).toFinset := fun p hp => by
    rcases Finset.mem_map.mp hp with ⟨⟨e, i⟩, hm, rfl⟩; rw [Finset.mem_sigma,
                                  Finset.mem_Icc] at hm; exact List.mem_toFinset.mpr
                                    ((h.hsent (e + 1) i).mpr ⟨by omega, hm.2.1, hm.2.2⟩)
  exact ((by simp [S, Finset.card_sigma, Nat.card_Icc] : ∑ e ∈ Finset.range n, sC e =
            S.card) ▸ Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

theorem recvSet_sup_le {logP logQ : SpqrLog} {sEP sEQ : ℕ} {sCP sCQ : ℕ → ℕ}
    {RP RQ : ℕ → Finset ℕ} (hP : LogAgree logP sEP sCP RP) (hQ : LogAgree logQ sEQ sCQ RQ)
    (hsub : ∀ p ∈ posList logQ.recvd, p ∈ posList logP.sent) (E : ℕ) (hE : 1 ≤ E) :
    (RQ (E - 1)).sup id ≤ sCP (E - 1) :=
  Finset.sup_le fun i hi => ((hP.hsent E i).mp (hsub (E, i) ((hQ.hrecvd E i).mpr ⟨hE, hi⟩))).2.2

theorem spqrWindowOk_congr {log log' : SpqrLog} {m m' : List (BitVec 8)}
    (hs : posList log.sent = posList log'.sent) (hr : posList log.recvd = posList log'.recvd)
    (hm : spqrPos m = spqrPos m') : spqrWindowOk log m = spqrWindowOk log' m' := by
  unfold spqrWindowOk SpqrLog.maxSendEpoch SpqrLog.recvCtr
  unfold posList at hs hr
  rw [hm, hs, hr]

/-! ## Coupled game invariant and `GoodRun` -/

open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.InSync (St Msg Seed)
open CryptoVerification.SpqrV1Sync.TopSync (PartyTop chainCur)
open CryptoGames.LibsignalSM.Corr (SpqrGameState spqrSendStep spqrDeliverStep spqrDir)

@[expose] def braidParty : CryptoGames.Party → Braid.Party
  | .A => .a
  | .B => .b

@[expose] def partyDir (P : CryptoGames.Party) : Direction :=
  Direction.ofSpqrDirection (spqrDir P)

theorem partyDir_other (P : CryptoGames.Party) : partyDir P.other = (partyDir P).switch := by
  cases P <;> rfl

/-- Ghost state coupling a tight honest braid run (`RunT`), logged sends, and per-party chain
counters. -/
structure Ghost (F : ShaCompress) where
  e : Epoch
  auth : Authenticator
  c : Coins
  st : CryptoGames.Party → St F
  toP : CryptoGames.Party → List Msg
  sentB : List (Msg × BitVec 32)
  secret : ℕ → Bytes
  sendCtr : CryptoGames.Party → ℕ → ℕ
  recvSet : CryptoGames.Party → ℕ → Finset ℕ

abbrev authOf (k : BitVec 256) : Bytes := CryptoGames.HMAC.keyToBytes32 k

@[expose] def initGhost (F : ShaCompress) (k : BitVec 256) (stA stB : St F) : Ghost F where
  e := 1#64
  auth := Authenticator.new F (authOf k) 1#64
  c := .init
  st := fun P => match P with | .A => stA | .B => stB
  toP := fun _ => []
  sentB := []
  secret := fun _ => []
  sendCtr := fun _ _ => 0
  recvSet := fun _ _ => ∅

/-- Ghost transition for a successful `send` by `P` with coins `r`. -/
@[expose] def ghostSend (F : ShaCompress) (K : MlKem) (g : Ghost F) (P : CryptoGames.Party)
    (r : BitVec 512) : Ghost F :=
  match (g.st P).send K (coinBytes r) with
  | .ok (out, _) =>
    let E := out.msg.epoch.toNat - 1
    let n := g.sendCtr P E
    { g with
      c := nextCoins F g.c (g.st P) (coinBytes r)
      st := Function.update g.st P out.state
      toP := Function.update g.toP P.other (g.toP P.other ++ [out.msg])
      sentB := g.sentB ++ [(out.msg, BitVec.ofNat 32 (n + 1))]
      secret := match out.key with
        | some es => Function.update g.secret es.epoch.toNat es.secret
        | none => g.secret
      sendCtr := Function.update g.sendCtr P (Function.update (g.sendCtr P) E (n + 1)) }
  | .error _ => g

/-- Ghost transition for a committed, accepted delivery of send `j` to `P`. -/
@[expose] def ghostDeliver (F : ShaCompress) (K : MlKem) (g : Ghost F) (P : CryptoGames.Party)
    (j : ℕ) : Ghost F :=
  match g.sentB[j]? with
  | none => g
  | some (m, i) =>
    match (g.st P).recv K m with
    | .ok out =>
      let E := m.epoch.toNat - 1
      let g1 : Ghost F :=
        { g with
          st := Function.update g.st P out.state
          secret := match out.key with
            | some es => Function.update g.secret es.epoch.toNat es.secret
            | none => g.secret
          recvSet := Function.update g.recvSet P
            (Function.update (g.recvSet P) E (insert i.toNat (g.recvSet P E))) }
      if m = noneMsg (g.e + 1#64) then
        match g.c with
        | .both s r => { g1 with e := g.e + 1#64, auth := authNext F K g.e g.auth s r, c := .init }
        | _ => g1
      else g1
    | .error _ => g

/-- Per-party invariant combining `PartyTop` and `LogAgree` against `g`. -/
@[expose] def PartyOk (F : ShaCompress) (K : MlKem) (k : BitVec 256) (s : SpqrGameState (List (BitVec 8)))
    (g : Ghost F) (P : CryptoGames.Party) : Prop :=
  ∃ sE, PartyTop F K (authOf k) (partyDir P) g.secret (g.st P) sE (g.sendCtr P) (g.recvSet P)
      (s.st P).1 ∧
    LogAgree (s.st P).2 sE (g.sendCtr P) (g.recvSet P)

/-- Coupled braid, chain, and log invariant for `spqrGame (spqrV1SessionUniformCoins F K)` implying
`s.win = false`. -/
structure TopInv (F : ShaCompress) (K : MlKem) (k : BitVec 256)
    (s : SpqrGameState (List (BitVec 8))) (g : Ghost F) : Prop where
  hrun : RunT F K (authOf k) g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B)
  hparty : ∀ P, PartyOk F K k s g P
  hsize : ∀ P, (s.st P).1.length < 2 ^ 64
  hsecret : ∀ sd rd, g.c = .both sd rd → g.secret g.e.toNat = secOf F K g.e sd rd
  hsentLen : s.sent.length = g.sentB.length
  hlogSent : ∀ P, (s.st P).2.sent.length ≤ s.sent.length
  hsent : ∀ (j : ℕ) (Q : CryptoGames.Party) (msg : List (BitVec 8)) (salt : CryptoGames.HKDF.Salt),
    s.sent[j]? = some (Q, msg, salt) →
    ∃ m i, g.sentB[j]? = some (m, i) ∧ msg = m.serialize i ∧ m ∈ g.toP Q.other ∧
      1 ≤ m.epoch.toNat ∧ m.payload ≠ .ct1Ack false ∧
      1 ≤ i.toNat ∧ i.toNat ≤ g.sendCtr Q (m.epoch.toNat - 1) ∧
      salt = some ⟨keyAt F (seedAt F (authOf k) g.secret (partyDir Q) (m.epoch.toNat - 1))
        (i.toNat - 1), length_keyAt _ _ _⟩
  hepochSent : ∀ n, 2 ≤ n → n ≤ g.e.toNat → ∃ p ∈ g.sentB, p.1.epoch.toNat = n
  hdeliv : ∀ P, ∀ p ∈ posList (s.st P).2.recvd, p ∈ posList (s.st P.other).2.sent
  hwin : s.win = false

/-- KEM correctness event on the encapsulation coins drawn by `P` during a send step. -/
@[expose] def KemGood (F : ShaCompress) (K : MlKem) (g : Ghost F) (P : CryptoGames.Party) (r : BitVec 512) :
    Prop :=
  ekSide g.e ≠ braidParty P → ∀ (s : Seed) (r' : EncRand), DrawsEnc F g.c (g.st P) s →
    r'.toList = (coinBytes r).take 32 → KemOk K s r'

/-- Reachable executions of `spqrGame` paired with their `Ghost` in which every send satisfies
`KemGood`. -/
inductive GoodRun (F : ShaCompress) (K : MlKem) (k : BitVec 256) :
    SpqrGameState (List (BitVec 8)) → Ghost F → Prop
  | init (stA stB : St F)
      (hA : States.init_a spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stA)
      (hB : States.init_b spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stB) :
      GoodRun F K k
        ⟨fun P => (spqrV1SessionUniformCoins F K).withLog.init (spqrDir P) k, [], false⟩
        (initGhost F k stA stB)
  | send {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} (hr : GoodRun F K k s g)
      (P : CryptoGames.Party) (r : BitVec 512) (hkem : KemGood F K g P r) :
      GoodRun F K k (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2
        (if (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2.sent.length = s.sent.length + 1
          then ghostSend F K g P r else g)
  | deliver {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} (hr : GoodRun F K k s g)
      (P : CryptoGames.Party) (j : ℕ) (commit : Bool) :
      GoodRun F K k (spqrDeliverStep (spqrV1SessionUniformCoins F K) s P j commit).2
        (if (spqrDeliverStep (spqrV1SessionUniformCoins F K) s P j commit).2.st P ≠ s.st P
          then ghostDeliver F K g P j else g)

theorem partyTop_sendCtr_fresh {F : ShaCompress} {K : MlKem} {authKey : Bytes} {dir : Direction}
    {secret : ℕ → Bytes} {st : St F} {sendEp : ℕ} {sendCtr : ℕ → ℕ} {recvSet : ℕ → Finset ℕ}
    {bytes : Bytes} (h : PartyTop F K authKey dir secret st sendEp sendCtr recvSet bytes)
    (e : ℕ) (he : chainCur st < e) : sendCtr e = 0 :=
  let ⟨_, _, _, hw⟩ := h; hw.hok.hfreshSend e (hw.hcur.symm ▸ he)

theorem epoch_le_of_sent (L : List (Msg × BitVec 32)) (E : ℕ)
    (h : ∀ n, 2 ≤ n → n ≤ E → ∃ p ∈ L, p.1.epoch.toNat = n) : E ≤ L.length + 1 := by
  have hcard := Finset.card_le_card (show Finset.Icc 2 E ⊆ (L.map fun p => p.1.epoch.toNat).toFinset from fun n hn => by
    rw [Finset.mem_Icc] at hn; obtain ⟨p, hp, rfl⟩ :=
      h n hn.1 hn.2; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have h2 := List.toFinset_card_le (L.map fun p => p.1.epoch.toNat)
  rw [Nat.card_Icc] at hcard
  rw [List.length_map] at h2
  omega

theorem TopInv.epoch_le {F : ShaCompress} {K : MlKem} {k : BitVec 256}
    {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} (h : TopInv F K k s g) :
    g.e.toNat ≤ s.sent.length + 1 :=
  h.hsentLen ▸ epoch_le_of_sent g.sentB g.e.toNat h.hepochSent

theorem TopInv.epoch_lt {F : ShaCompress} {K : MlKem} {k : BitVec 256}
    {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} (h : TopInv F K k s g) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (hlen : s.sent.length ≤ q) : g.e.toNat + 2 < 2 ^ 64 := by
  have := h.epoch_le
  omega

theorem runT_epoch_pos {F : ShaCompress} {K : MlKem} {authKey : Bytes} {e : Epoch}
    {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
    (hr : RunT F K authKey e auth c stA stB toA toB) : 1 ≤ e.toNat := by
  induction hr <;> first | assumption | decide | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem fcc_inSyncE_chainCur (F : ShaCompress) (K : MlKem) (e : Epoch)
    (auth : Authenticator) (c : Coins) (x y : St F) (toY toX : List Msg)
    (h : InSyncE F K e auth c x y toY toX) (he : 1 ≤ e.toNat) :
    (chainCur x = e.toNat - 1 ∨ (chainCur x = e.toNat ∧ ∃ sd rd, c = .both sd rd)) ∧
      (chainCur y = e.toNat - 1 ∨ (chainCur y = e.toNat ∧ ∃ sd rd, c = .both sd rd)) := by
  have hep := h.hepoch; have hx := h.hx; have hy := h.hy
  refine ⟨?_, ?_⟩
  · rcases c with _ | s | ⟨s, r⟩
    · rcases hx with rfl; exact Or.inl rfl
    · rcases hx with ⟨_, _, rfl⟩; exact Or.inl rfl
    · rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr
          ⟨by simp only [chainCur, States.epoch, Chunked.SendCt.NoHeaderReceived.epoch, TopSync.keyedB,
             Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]; omega, s, r, rfl⟩
  · rcases c with _ | s | ⟨s, r⟩
    · rcases hy with rfl; exact Or.inl rfl
    · rcases hy with ⟨_, _, _, _, rfl⟩ | rfl <;> exact Or.inl rfl
    · refine Or.inr ⟨?_, s, r, rfl⟩
      rcases hy with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        (simp only [chainCur, States.epoch, Chunked.SendCt.Ct1Sampled.epoch,
          Chunked.SendCt.EkReceivedCt1Sampled.epoch, Chunked.SendCt.Ct1Acknowledged.epoch,
          Chunked.SendCt.Ct2Sampled.epoch, TopSync.keyedB, ↓reduceIte]; omega)

theorem inSync_chainCur (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (he : 1 ≤ e.toNat) :
    (chainCur stA = e.toNat - 1 ∨ (chainCur stA = e.toNat ∧ ∃ sd rd, c = .both sd rd)) ∧
      (chainCur stB = e.toNat - 1 ∨ (chainCur stB = e.toNat ∧ ∃ sd rd, c = .both sd rd)) := by
  rcases hs : ekSide e with _ | _
  · exact fcc_inSyncE_chainCur F K e auth c stA stB toB toA ((inSync_of_a hs).1 h) he
  · exact (fcc_inSyncE_chainCur F K e auth c stB stA toA toB ((inSync_of_b hs).1 h) he).symm

theorem send_key_fresh (F : ShaCompress) (K : MlKem) (k : BitVec 256) (g : Ghost F)
    (hrun : RunT F K (authOf k) g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B))
    (P : CryptoGames.Party) (r : BitVec 512) (hkem : KemGood F K g P r) (m : Msg)
    (es : EpochSecret) (st' : St F) (tape' : Bytes)
    (hsend : (g.st P).send K (coinBytes r) = .ok ({ msg := m, key := some es, state := st' }, tape')) :
    es.epoch = g.e ∧
      (∃ sd rd, nextCoins F g.c (g.st P) (coinBytes r) = .both sd rd ∧
        es.secret = secOf F K g.e sd rd) ∧
      ∀ Q, chainCur (g.st Q) + 1 = g.e.toNat := by
  have hsync := runT_inSync F K (authOf k) hrun
  have he_pos := runT_epoch_pos hrun
  have htape : 64 ≤ (coinBytes r).length := by rw [coinBytes_length]
  have hcs : CoinStep F K g.e (coinBytes r) g.c (nextCoins F g.c (g.st P) (coinBytes r)) (some es) := by
    cases P
    · obtain ⟨_, _, _, _, hsend', hcs, -⟩ :=
        inSync_sendA_tight F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync
          (coinBytes r) htape fun hs => hkem (by rw [hs]; decide)
      rw [hsend] at hsend'
      cases hsend'
      exact hcs
    · obtain ⟨_, _, _, _, hsend', hcs, -⟩ :=
        inSync_sendB_tight F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync
          (coinBytes r) htape fun hs => hkem (by rw [hs]; decide)
      rw [hsend] at hsend'
      cases hsend'
      exact hcs
  rcases hcs with ⟨-, hnone⟩ | ⟨-, hnone, -⟩ | ⟨sd, rd, hc, -, hnext, hkey⟩
  · cases hnone
  · cases hnone
  · cases hkey
    have hcur := inSync_chainCur F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync he_pos
    exact ⟨rfl, ⟨sd, rd, hnext, rfl⟩, fun Q => by
      cases Q <;> [rcases hcur.1 with h1 | ⟨-, _, _, hboth⟩; rcases hcur.2 with h1
                                                                             | ⟨-, _, _,
                                                                               hboth⟩] <;>
                                                                                 first
                                                                                   | omega
                                                                                   | (rw [hc] at hboth; cases hboth)⟩

private theorem partyTop_length_lt_of_runT (F : ShaCompress) (K : MlKem) (k : BitVec 256)
    (e : Epoch) (auth : Authenticator) (c : Coins) (st : CryptoGames.Party → St F) (toA toB : List Msg)
    (hrun : RunT F K (authOf k) e auth c (st .A) (st .B) toA toB)
    (he_le : e.toNat ≤ 2 ^ 40) (P : CryptoGames.Party) (secret : ℕ → Bytes) (sE : ℕ)
    (sC : ℕ → ℕ) (R : ℕ → Finset ℕ) (bytes : Bytes)
    (hpt : PartyTop F K (authOf k) (partyDir P) secret (st P) sE sC R bytes)
    (hrecv : ∑ ep ∈ Finset.range (chainCur (st P) + 1), (R ep).sup id ≤ 2 ^ 40) :
    bytes.length < 2 ^ 64 := by
  have hcur_both :=
    inSync_chainCur F K e auth c (st .A) (st .B) toA toB (runT_inSync F K (authOf k) hrun) (runT_epoch_pos hrun)
  have hraw := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.runT_rawV1State_le F K (authOf k) hrun
  exact LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.partyTop_length_lt F K (authOf k) (partyDir P) secret (st P) sE sC R bytes hpt
    (by simp [authOf, CryptoGames.HMAC.keyToBytes32])
    (by cases P <;> [rcases hcur_both.1 with h1 | ⟨h1, -⟩; rcases hcur_both.2 with h1 | ⟨h1, -⟩] <;> omega)
    hrecv (by cases P <;> [exact hraw.1; exact hraw.2])

theorem topInv_init (F : ShaCompress) (K : MlKem) (k : BitVec 256) (stA stB : St F)
    (hA : States.init_a spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stA)
    (hB : States.init_b spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stB) :
    TopInv F K k ⟨fun P => (spqrV1SessionUniformCoins F K).withLog.init (spqrDir P) k, [], false⟩
      (initGhost F k stA stB) := by
  have hpt : ∀ P, PartyTop F K (authOf k) (partyDir P) (fun _ => []) ((initGhost F k stA stB).st P) 0
      (fun _ => 0) (fun _ => ∅) (((spqrV1SessionUniformCoins F K).withLog.init (spqrDir P) k).1) := fun P =>
    LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.top_init F K (spqrDir P) k (fun _ => []) _ (by cases P <;> assumption)
  have hrun := RunT.init (K := K) stA stB hA hB
  exact ⟨hrun, fun P => ⟨0, hpt P, logAgree_init⟩,
    fun P => partyTop_length_lt_of_runT F K k _ _ _ (initGhost F k stA stB).st [] [] hrun
      (by decide) P _ 0 _ _ _ (hpt P) (by simp),
    fun _ _ hc => (by cases hc), rfl, fun _ => le_rfl, fun _ _ _ _ hj => (by simp at hj),
    fun n h2 h1 => (by change n ≤ 1 at h1; omega), fun _ _ hp => (by cases hp), rfl⟩

private theorem fts_send_runT (F : ShaCompress) (K : MlKem) (k : BitVec 256) (g : Ghost F)
    (hrun : RunT F K (authOf k) g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B))
    (P : CryptoGames.Party) (r : BitVec 512) (hkem : KemGood F K g P r) :
    ∃ (m : Msg) (key : Option EpochSecret) (st' : St F) (tape' : Bytes),
      (g.st P).send K (coinBytes r) = .ok ({ msg := m, key := key, state := st' }, tape') ∧
      CoinStep F K g.e (coinBytes r) g.c (nextCoins F g.c (g.st P) (coinBytes r)) key ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) (g.st P).into_pb = .ok (g.st P) ∧
      RunT F K (authOf k) g.e g.auth (nextCoins F g.c (g.st P) (coinBytes r))
        (Function.update g.st P st' .A) (Function.update g.st P st' .B)
        (Function.update g.toP P.other (g.toP P.other ++ [m]) .A)
        (Function.update g.toP P.other (g.toP P.other ++ [m]) .B) := by
  have hsync := runT_inSync F K (authOf k) hrun
  have hcod := inSync_codec F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync
  have htape : 64 ≤ (coinBytes r).length := by rw [coinBytes_length]
  cases P
  · have hkemA : ekSide g.e = .b → _ := fun hs => hkem (by rw [hs]; decide)
    obtain ⟨m, key, stA', tape', hsend, hcs, -⟩ :=
      inSync_sendA_tight F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync (coinBytes r) htape hkemA
    exact ⟨m, key, stA', tape', hsend, hcs, hcod.1,
      by simpa [CryptoGames.Party.other] using RunT.sendA hrun (coinBytes r) htape hkemA m key stA' tape' hsend⟩
  · have hkemB : ekSide g.e = .a → _ := fun hs => hkem (by rw [hs]; decide)
    obtain ⟨m, key, stB', tape', hsend, hcs, -⟩ :=
      inSync_sendB_tight F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync (coinBytes r) htape hkemB
    exact ⟨m, key, stB', tape', hsend, hcs, hcod.2,
      by simpa [CryptoGames.Party.other] using RunT.sendB hrun (coinBytes r) htape hkemB m key stB' tape' hsend⟩

private def fts_secret (secret : ℕ → Bytes) (key : Option EpochSecret) : ℕ → Bytes :=
  match key with | some es => Function.update secret es.epoch.toNat es.secret | none => secret

private theorem fts_secret_facts (F : ShaCompress) (K : MlKem) (k : BitVec 256) (g : Ghost F)
    (hrun : RunT F K (authOf k) g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B))
    (hsecret : ∀ sd rd, g.c = .both sd rd → g.secret g.e.toNat = secOf F K g.e sd rd)
    (P : CryptoGames.Party) (r : BitVec 512) (hkem : KemGood F K g P r)
    (m : Msg) (key : Option EpochSecret) (st' : St F) (tape' : Bytes)
    (hsend : (g.st P).send K (coinBytes r) = .ok ({ msg := m, key := key, state := st' }, tape'))
    (hcs : CoinStep F K g.e (coinBytes r) g.c (nextCoins F g.c (g.st P) (coinBytes r)) key) :
    (∀ Q e, 1 ≤ e → e ≤ chainCur (g.st Q) → fts_secret g.secret key e = g.secret e) ∧
      (∀ es, key = some es → es.secret = fts_secret g.secret key es.epoch.toNat) ∧
      (∀ sd rd, nextCoins F g.c (g.st P) (coinBytes r) = .both sd rd →
        fts_secret g.secret key g.e.toNat = secOf F K g.e sd rd) := by
  cases key with
  | none =>
    refine ⟨fun _ _ _ _ => rfl, nofun, fun sd rd hboth => ?_⟩
    rcases hcs with ⟨hc, -⟩ | ⟨-, -, _, -, hc⟩ | ⟨_, _, -, -, -, hnone⟩
    · exact hsecret sd rd (hc ▸ hboth)
    · rw [hc] at hboth
      cases hboth
    · cases hnone
  | some es =>
    obtain ⟨hes_ep, ⟨sd, rd, hnext, hes_sec⟩, hcur⟩ := send_key_fresh F K k g hrun P r hkem m es st' tape' hsend
    refine ⟨fun Q e _ he => Function.update_of_ne (by have := hcur Q; rw [hes_ep]; omega) _ _,
      fun _ hes' => by cases hes'; exact (Function.update_self es.epoch.toNat es.secret g.secret).symm,
      fun sd' rd' hboth => by rw [hnext] at hboth; cases hboth; simp [fts_secret, hes_ep, hes_sec]⟩

private theorem fts_partyTop_length_lt (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : TopInv F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party)
    (secret' : ℕ → Bytes) (st' : St F) (sE' : ℕ) (sC' : ℕ → ℕ) (bytes' : Bytes)
    (hpt' : PartyTop F K (authOf k) (partyDir P) secret' st' sE' sC' (g.recvSet P) bytes')
    (c' : Coins) (toP' : CryptoGames.Party → List Msg)
    (hrun' : RunT F K (authOf k) g.e g.auth c'
      (Function.update g.st P st' .A) (Function.update g.st P st' .B) (toP' .A) (toP' .B)) :
    bytes'.length < 2 ^ 64 := by
  obtain ⟨_, _, hlaP⟩ := h.hparty P; obtain ⟨_, _, hlaQ⟩ := h.hparty P.other
  have hle_sum : ∑ e ∈ Finset.range (chainCur st' + 1), (g.recvSet P e).sup id ≤
    ∑ e ∈ Finset.range (chainCur st' + 1), g.sendCtr P.other e :=
    Finset.sum_le_sum fun e _ => by simpa using recvSet_sup_le hlaQ hlaP (h.hdeliv P) (e + 1) (by omega)
  have hsum_len := sendCtr_sum_le_length hlaQ (chainCur st' + 1)
  have hlogQ :=
    h.hlogSent P.other; have hep_le := h.epoch_le
  exact partyTop_length_lt_of_runT F K k _ _ _ (Function.update g.st P st') _ _ hrun'
    (by omega) P secret' sE' sC' (g.recvSet P) bytes'
    (by simp [hpt']) (by simp only [Function.update_self]; omega)

private theorem tl_sendPanics_eq_false_of_isSome (F : ShaCompress) (K : MlKem)
    (st : List (BitVec 8)) (r : BitVec 512) (h : ((spqrV1SessionUniformCoins F K).send st r).isSome) :
    (spqrV1SessionUniformCoins F K).sendPanics st r = false := by
  simp only [spqrV1SessionUniformCoins, spqrV1_eq, toSpqrModel, sendPanicsPureB] at h ⊢
  split at h
  · rename_i heq
    rw [heq]
  · simp at h

theorem topInv_send (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : TopInv F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party) (r : BitVec 512)
    (hkem : KemGood F K g P r) :
    (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2.sent.length = s.sent.length + 1 ∧
      TopInv F K k (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2 (ghostSend F K g P r) := by
  have hsentLen := h.hsentLen
  obtain ⟨sE, hpt, hla⟩ := h.hparty P
  have hep_pos : 1 ≤ (g.st P).epoch.toNat := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.partyTop_epoch_pos hpt
  obtain ⟨m, key, st', tape', hsendB, hcs, hcodec, hrun'⟩ := fts_send_runT F K k g h.hrun P r hkem
  obtain ⟨hm_ep, _, hpay, -⟩ := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.send_facts F K (g.st P) st' (coinBytes r) tape' m key hsendB
  have hE1 : 1 ≤ m.epoch.toNat := hm_ep ▸ hep_pos
  have he_ne : m.epoch ≠ 0#64 := fun h0 => by have : m.epoch.toNat = 0 := congrArg BitVec.toNat h0; omega
  obtain ⟨hsec_eq, hsec_key, hsecret'⟩ := fts_secret_facts F K k g h.hrun h.hsecret P r hkem m key st' tape' hsendB hcs
  let secret' := fts_secret g.secret key
  have hctr_le := sendCtr_le_length hla (g.st P).epoch.toNat hep_pos
  have hlogP := h.hlogSent P
  have hctr : g.sendCtr P ((g.st P).epoch.toNat - 1) + 1 < 2 ^ 32 := by omega
  obtain ⟨bytes', htop_send, hpt'⟩ := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.top_send F K (authOf k) (partyDir P) secret' (g.st P) st' sE
    (g.sendCtr P) (g.recvSet P) (s.st P).1 (LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.partyTop_congr secret' hpt (hsec_eq P)) (h.hsize P) hcodec
      (coinBytes r) tape' m key hsendB hsec_key hctr
  rw [← hm_ep] at htop_send hpt' hctr
  let eP :=
    m.epoch.toNat - 1; let n := g.sendCtr P eP; let idx := BitVec.ofNat 32 (n + 1); let msg₀ := Message.serialize m idx
  let salt₀ : CryptoGames.HKDF.Salt :=
    some ⟨keyAt F (seedAt F (authOf k) secret' (partyDir P) eP) n, length_keyAt _ _ _⟩
  let stP' : List (BitVec 8) × SpqrLog := (bytes', { (s.st P).2 with sent := msg₀ :: (s.st P).2.sent })
  have hnp : (spqrV1 F K).sendPanics (s.st P).1 (coinBytes r) = false :=
    tl_sendPanics_eq_false_of_isSome F K (s.st P).1 r
      (by change ((spqrV1 F K).send (s.st P).1 (coinBytes r)).isSome = true; rw [htop_send]; rfl)
  rw [show (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2 =
    { s with st := Function.update s.st P stP', sent := s.sent ++ [(P, msg₀, salt₀)] } by
        unfold spqrSendStep; rw [h.hwin]; simp only [Bool.false_eq_true, ↓reduceIte,
          CryptoGames.LibsignalSession.Spqr.withLog, spqrV1SessionUniformCoins, hnp, htop_send,
          Option.map]; rfl,
      show ghostSend F K g P r = { g with
          c := nextCoins F g.c (g.st P) (coinBytes r), st := Function.update g.st P st',
          toP := Function.update g.toP P.other (g.toP P.other ++ [m]), sentB :=
            g.sentB ++ [(m, idx)], secret := secret',
          sendCtr :=
            Function.update g.sendCtr P
              (Function.update (g.sendCtr P) eP (n + 1)) } by unfold ghostSend; rw [hsendB]; rfl]
  have hidx_nat : idx.toNat = n + 1 := by
    simp only [idx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hctr
  have hpos : spqrPos msg₀ = some (m.epoch.toNat, n + 1) := hidx_nat ▸ spqrPos_serialize m idx he_ne
  have hmono : (s.st P).2.maxSendEpoch ≤ m.epoch.toNat := by
    obtain ⟨_, _, _, hw⟩ := hpt; have := hla.hsE; have := hw.hsendLe; rw [hm_ep]; omega
  refine ⟨by simp,
            ⟨hrun', fun Q => ?_, fun Q => ?_, hsecret', by simp [hsentLen], fun Q => ?_, fun j Q msg salt hj => ?_,
    fun n' h2 hn' =>
      let ⟨p, hp, hpn⟩ := h.hepochSent n' h2 hn'; ⟨p, List.mem_append_left _ hp, hpn⟩, fun Q p hp => ?_, h.hwin⟩⟩
  · by_cases hQP : Q = P
    · subst Q
      simp only [PartyOk, Function.update_self, stP']
      exact ⟨eP, hpt', logAgree_send hla msg₀ m.epoch.toNat hE1 hmono hpos⟩
    · obtain ⟨sEQ, hptQ, hlaQ⟩ :=
        h.hparty Q; simp only [PartyOk, Function.update_of_ne hQP]; exact
          ⟨sEQ, LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.partyTop_congr secret' hptQ (hsec_eq Q), hlaQ⟩
  · by_cases hQP : Q = P
    · subst Q
      simp only [Function.update_self, stP']
      exact fts_partyTop_length_lt F K k q hq s g h hlen P secret' st' eP
        (Function.update (g.sendCtr P) eP (n + 1)) bytes' hpt' _ _ hrun'
    · simp only [Function.update_of_ne hQP]
      exact h.hsize Q
  · by_cases hQP : Q = P
    · subst Q
      simp only [Function.update_self, stP', List.length_cons, List.length_append]
      omega
    · have := h.hlogSent Q
      simp only [Function.update_of_ne hQP, List.length_append]
      omega
  · dsimp only at hj ⊢
    by_cases hj_lt : j < s.sent.length
    · rw [List.getElem?_append_left hj_lt] at hj
      obtain ⟨m', i', hsentB_j, hmsg, hm'_toP, hE1', hpay', hi1', hi_le', hsalt⟩ := h.hsent j Q msg salt hj
      refine ⟨m', i', by rw [List.getElem?_append_left (by omega)]; exact hsentB_j, hmsg, ?_, hE1', hpay', hi1', ?_, ?_⟩
      · by_cases hQPo : Q.other = P.other
        · rw [hQPo, Function.update_self]
          exact List.mem_append_left _ (hQPo ▸ hm'_toP)
        · rw [Function.update_of_ne hQPo]
          exact hm'_toP
      · by_cases hQP : Q = P
        · subst Q
          rw [Function.update_self]
          by_cases he : m'.epoch.toNat - 1 = eP
          · rw [he, Function.update_self]
            dsimp only [n]
            rw [← he]
            omega
          · rw [Function.update_of_ne he]
            exact hi_le'
        · rw [Function.update_of_ne hQP]
          exact hi_le'
      · obtain ⟨_, hptQ, _⟩ := h.hparty Q
        have hcurQ : m'.epoch.toNat - 1 ≤ chainCur (g.st Q) := by
          by_contra hgt; have := partyTop_sendCtr_fresh hptQ (m'.epoch.toNat - 1) (by omega); omega
        have hseed : seedAt F (authOf k) secret' (partyDir Q) (m'.epoch.toNat - 1) =
          seedAt F (authOf k) g.secret (partyDir Q) (m'.epoch.toNat - 1) := by
          unfold seedAt
          rw [genAt_congr F (authOf k) g.secret secret' _ fun i h1 h2 => hsec_eq Q i h1 (by omega)]
        rw [hseed]
        exact hsalt
    · rw [List.getElem?_append_right (by omega)] at hj
      cases hk : j - s.sent.length with
      | zero =>
        rw [hk] at hj; simp only [List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hj; obtain ⟨rfl, rfl, rfl⟩ := hj
        have hj_eq : j = g.sentB.length := by omega
        subst hj_eq
        exact ⟨m, idx,
          by simp, rfl,
            by rw [Function.update_self]; exact List.mem_append_right _ (List.mem_singleton_self m), hE1,
              hpay, by omega,
          by simp only [eP, Function.update_self, hidx_nat, le_rfl],
            by simp only [hidx_nat, Nat.add_sub_cancel, salt₀, eP, n]⟩
      | succ _ =>
        rw [hk] at hj
        simp at hj
  · dsimp only at hp ⊢
    rw [show (Function.update s.st P stP' Q).2.recvd =
      (s.st Q).2.recvd by by_cases hQP : Q = P <;> [subst Q; simp [Function.update_of_ne hQP]]; simp [stP']] at hp
    have hsent_old := h.hdeliv Q p hp
    by_cases hQPo : Q.other = P
    · rw [hQPo, Function.update_self]
      simp only [stP', posList, List.filterMap_cons, hpos, List.mem_cons]
      exact Or.inr (hQPo ▸ hsent_old)
    · rw [Function.update_of_ne hQPo]
      exact hsent_old

private theorem fiw_ghostDeliver_facts (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : TopInv F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party) (j : ℕ)
    (m : Msg) (i : BitVec 32) (hjB : g.sentB[j]? = some (m, i)) (hm_toP : m ∈ g.toP P) :
    let g' := ghostDeliver F K g P j
    ∃ key stP',
      (g.st P).recv K m = .ok { key := key, state := stP' } ∧
      (∀ es, key = some es → es.secret = g.secret es.epoch.toNat) ∧
      g'.st = Function.update g.st P stP' ∧
      g'.secret = g.secret ∧
      g'.toP = g.toP ∧
      g'.sentB = g.sentB ∧
      g'.sendCtr = g.sendCtr ∧
      g'.recvSet = Function.update g.recvSet P
        (Function.update (g.recvSet P) (m.epoch.toNat - 1)
          (insert i.toNat (g.recvSet P (m.epoch.toNat - 1)))) ∧
      RunT F K (authOf k) g'.e g'.auth g'.c (g'.st .A) (g'.st .B) (g'.toP .A) (g'.toP .B) ∧
      (∀ sd rd, g'.c = .both sd rd → g'.secret g'.e.toNat = secOf F K g'.e sd rd) ∧
      (∀ n, 2 ≤ n → n ≤ g'.e.toNat → ∃ p ∈ g'.sentB, p.1.epoch.toNat = n) := by
  have hsync := runT_inSync F K (authOf k) h.hrun
  have hnext : g.e.toNat + 2 < 2 ^ 64 := h.epoch_lt q hq hlen
  by_cases hne : m = noneMsg (g.e + 1#64)
  · have hadv : ∃ sd rd, g.c = .both sd rd ∧ ∃ stP', (g.st P).recv K m = .ok { key := none, state := stP' } ∧
        RunT F K (authOf k) (g.e + 1#64) (authNext F K g.e g.auth sd rd) .init
          (Function.update g.st P stP' .A) (Function.update g.st P stP' .B) (g.toP .A) (g.toP .B) := by
      cases P
      · obtain ⟨sd, rd, hc, stA', hrecv, _⟩ :=
          inSync_advanceA F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync (hne ▸ hm_toP) hnext
        exact ⟨sd, rd, hc, stA', hne.symm ▸ hrecv, RunT.advanceA (hc ▸ h.hrun) (hne ▸ hm_toP) hnext stA' hrecv⟩
      · obtain ⟨sd, rd, hc, stB', hrecv, _⟩ :=
          inSync_advanceB F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync (hne ▸ hm_toP) hnext
        exact ⟨sd, rd, hc, stB', hne.symm ▸ hrecv, RunT.advanceB (hc ▸ h.hrun) (hne ▸ hm_toP) hnext stB' hrecv⟩
    obtain ⟨sd, rd, hc, stP', hrecvB, hrun'⟩ := hadv
    have hg' : ghostDeliver F K g P j = { g with
        e := g.e + 1#64, auth := authNext F K g.e g.auth sd rd, c := .init, st := Function.update g.st P stP',
        recvSet :=
          Function.update g.recvSet P
            (Function.update (g.recvSet P) (m.epoch.toNat - 1)
              (insert i.toNat (g.recvSet P (m.epoch.toNat - 1)))) } := by
      unfold ghostDeliver
      rw [hjB]
      dsimp only
      rw [hrecvB]
      dsimp only
      rw [ite_eq_left hne, hc]
    refine ⟨none, stP', hrecvB, nofun, ?_⟩
    rw [hg']
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hrun', nofun, fun n hn2 hn_le => ?_⟩
    dsimp only at hn_le ⊢
    have he1 : (g.e + 1#64).toNat = g.e.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    by_cases hn : n ≤ g.e.toNat
    · exact h.hepochSent n hn2 hn
    · exact ⟨(m, i), List.mem_of_getElem? hjB, by rw [hne]; change (g.e + 1#64).toNat = n; omega⟩
  · have hstay : ∃ key stP', (g.st P).recv K m = .ok { key := key, state := stP' } ∧ RecvKey F K g.e g.c key ∧
        RunT F K (authOf k) g.e g.auth g.c (Function.update g.st P stP' .A) (Function.update g.st P stP' .B)
          (g.toP .A) (g.toP .B) := by
      cases P
      · obtain ⟨key, stA', hrecv, hkey, _⟩ :=
          inSync_recvA_stay F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync m hm_toP hne
        exact ⟨key, stA', hrecv, hkey, RunT.recvA h.hrun m hm_toP hne key stA' hrecv⟩
      · obtain ⟨key, stB', hrecv, hkey, _⟩ :=
          inSync_recvB_stay F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync m hm_toP hne
        exact ⟨key, stB', hrecv, hkey, RunT.recvB h.hrun m hm_toP hne key stB' hrecv⟩
    obtain ⟨key, stP', hrecvB, hkey, hrun'⟩ := hstay
    have hsec : ∀ es, key = some es → es.secret = g.secret es.epoch.toNat := fun es hes => by
      rcases hkey with rfl | ⟨sd, rd, hc, hkey'⟩
      · cases hes
      · rw [hes, Option.some.injEq] at hkey'
        subst hkey'
        exact (h.hsecret sd rd hc).symm
    have hg' : ghostDeliver F K g P j = { g with
        st := Function.update g.st P stP',
        recvSet :=
          Function.update g.recvSet P
            (Function.update (g.recvSet P) (m.epoch.toNat - 1)
              (insert i.toNat (g.recvSet P (m.epoch.toNat - 1)))) } := by
      unfold ghostDeliver
      rw [hjB]
      dsimp only
      rw [hrecvB]
      dsimp only
      rw [ite_eq_right hne]
      cases key with
      | none => rfl
      | some es =>
        dsimp only
        rw [hsec es rfl, Function.update_eq_self]
    refine ⟨key, stP', hrecvB, hsec, ?_⟩
    rw [hg']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hrun', h.hsecret, h.hepochSent⟩

theorem deliver_inWindow (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : TopInv F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party) (j : ℕ)
    (msg : List (BitVec 8)) (salt : CryptoGames.HKDF.Salt)
    (hj : s.sent[j]? = some (P.other, msg, salt)) (hinW : spqrWindowOk (s.st P).2 msg = true) :
    ∃ st', (spqrV1SessionUniformCoins F K).withLog.recv (s.st P) msg = .ok (st', salt) ∧ st' ≠ s.st P ∧
      TopInv F K k { s with st := Function.update s.st P st' } (ghostDeliver F K g P j) := by
  obtain ⟨m, i, hjB, hmsg, hm_toPO, hE1, hpay, hi1, hi_le, hsalt⟩ := h.hsent j P.other msg salt hj
  have hm_toP : m ∈ g.toP P := by cases P <;> exact hm_toPO
  have hpos : spqrPos msg = some (m.epoch.toNat, i.toNat) :=
    hmsg ▸ spqrPos_serialize m i (fun h0 => by have : m.epoch.toNat = 0 := congrArg BitVec.toNat h0; omega)
  obtain ⟨sE, hpt, hla⟩ := h.hparty P; obtain ⟨_, _, hlaO⟩ := h.hparty P.other
  obtain ⟨h1, _, hnew, hjump, htrim⟩ := (spqrWindowOk_iff hla msg m.epoch.toNat i.toNat hpos hE1).mp hinW
  have hctrO : g.sendCtr P.other (m.epoch.toNat - 1) ≤ q :=
    (sendCtr_le_length hlaO m.epoch.toNat hE1).trans ((h.hlogSent P.other).trans hlen)
  have hsup_le := recvSet_sup_le hlaO hla (h.hdeliv P) m.epoch.toNat hE1
  have hsync := runT_inSync F K (authOf k) h.hrun
  have hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) (g.st P).into_pb = .ok (g.st P) := by
    have hc := inSync_codec F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync
    cases P <;> [exact hc.1; exact hc.2]
  have hEcur : m.epoch.toNat ≤ chainCur (g.st P) + 1 := by
    cases P
    · exact LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.inSync_toA_chainCur F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync m hm_toP
    · exact LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.inSync_toB_chainCur F K g.e g.auth g.c (g.st .A) (g.st .B) (g.toP .A) (g.toP .B) hsync m hm_toP
  obtain ⟨key, stP', hrecvB, hsec, hg_st, hg_sec, hg_toP, hg_sentB, hg_sC, hg_rS, hrun', hsecret', hepochSent'⟩ :=
    fiw_ghostDeliver_facts F K k q hq s g h hlen P j m i hjB hm_toP
  obtain ⟨bytes', htop_recv, hpt'⟩ := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.top_recv F K (authOf k) (partyDir P) g.secret (g.st P) stP' sE
    (g.sendCtr P) (g.recvSet P) (s.st P).1 hpt (h.hsize P) hcodec m key hrecvB hsec hpay hE1 hEcur
      (by omega) i.toNat hi1 hnew hjump htrim (by omega) (by omega)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hmsg, ← partyDir_other P, ← hsalt] at htop_recv
  let log' : SpqrLog := { (s.st P).2 with recvd := msg :: (s.st P).2.recvd }
  let st' : List (BitVec 8) × SpqrLog := (bytes', log')
  have hla' := logAgree_recv hla msg m.epoch.toNat i.toNat hE1 hpos
  have hdelivP' : ∀ p ∈ posList log'.recvd, p ∈ posList (s.st P.other).2.sent := fun p hp => by
    simp only [log', posList, List.filterMap_cons_some hpos, List.mem_cons] at hp
    exact hp.elim (fun he => he ▸ (hlaO.hsent m.epoch.toNat i.toNat).mpr ⟨hE1, hi1, hi_le⟩) (h.hdeliv P p)
  have hsizeP' : bytes'.length < 2 ^ 64 := by
    have hEq : (ghostDeliver F K g P j).st P = stP' := by rw [hg_st, Function.update_self]
    have hep_le : (ghostDeliver F K g P j).e.toNat ≤ s.sent.length + 1 := by
      rw [h.hsentLen, ← hg_sentB]
      exact epoch_le_of_sent _ _ hepochSent'
    have hsum1 : ∑ e ∈ Finset.range (chainCur stP' + 1),
      (Function.update (g.recvSet P) (m.epoch.toNat - 1) (insert i.toNat (g.recvSet P (m.epoch.toNat - 1))) e).sup id ≤
        ∑ e ∈ Finset.range (chainCur stP' + 1), g.sendCtr P.other e :=
          Finset.sum_le_sum fun e _ => recvSet_sup_le hlaO hla' hdelivP' (e + 1) (by omega)
    have hsum2 := sendCtr_sum_le_length hlaO (chainCur stP' + 1)
    have hlogO := h.hlogSent P.other
    exact partyTop_length_lt_of_runT F K k _ _ _ (ghostDeliver F K g P j).st _ _ hrun'
      (by omega) P g.secret sE (g.sendCtr P) _ bytes' (hEq ▸ hpt') (by rw [hEq]; omega)
  have hsent_eq : ∀ Q, (Function.update s.st P st' Q).2.sent = (s.st Q).2.sent := fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      simp [st', log']
    · simp [hQ]
  refine ⟨st', by dsimp [CryptoGames.LibsignalSession.Spqr.withLog, spqrV1SessionUniformCoins]; rw [htop_recv]; rfl,
    fun heq => by have := congrArg (fun x : List (BitVec 8) × SpqrLog => x.2.recvd.length) heq; simp [st',
                 log'] at this,
    ⟨hrun', fun Q => ?_, fun Q => ?_, hsecret', by rw [hg_sentB]; exact h.hsentLen,
      fun Q => by dsimp only; rw [hsent_eq Q]; exact h.hlogSent Q,
      fun j' Q msg' salt' hj' =>
        by rw [hg_sentB, hg_toP, hg_sC, hg_sec]; exact h.hsent j' Q msg' salt' hj', hepochSent', fun Q p hp =>
          ?_, h.hwin⟩⟩
  · unfold PartyOk
    rw [hg_sec, hg_st, hg_sC, hg_rS]
    by_cases hQ : Q = P
    · subst hQ
      simp only [Function.update_self]
      exact ⟨sE, hpt', hla'⟩
    · simp only [Function.update_of_ne hQ]
      exact h.hparty Q
  · dsimp only
    by_cases hQ : Q = P
    · subst hQ
      simp only [Function.update_self]
      exact hsizeP'
    · simp only [Function.update_of_ne hQ]
      exact h.hsize Q
  · dsimp only at hp ⊢
    rw [hsent_eq Q.other]
    by_cases hQ : Q = P
    · subst hQ
      rw [Function.update_self] at hp
      exact hdelivP' p hp
    · rw [Function.update_of_ne hQ] at hp
      exact h.hdeliv Q p hp

private theorem tl_recvPanics_eq_false_of_ok (F : ShaCompress) (K : MlKem)
    (st : List (BitVec 8) × SpqrLog) (msg : List (BitVec 8)) (st' : List (BitVec 8) × SpqrLog)
    (salt : CryptoGames.HKDF.Salt)
    (h : (spqrV1SessionUniformCoins F K).withLog.recv st msg = .ok (st', salt)) :
    (spqrV1SessionUniformCoins F K).withLog.recvPanics st msg = false := by
  simp only [CryptoGames.LibsignalSession.Spqr.withLog, spqrV1SessionUniformCoins, spqrV1_eq,
    toSpqrModel, recvPanicsB] at h ⊢
  cases hr : LibsignalSpqrV1.recv (spqrDeps F K) (spqrHkdfWith F) st.1 msg with
  | ok _ => rfl
  | error e => cases e with | err _ => rfl | panic _ => rw [hr] at h; cases h

/-! ## Honest FIFO schedules -/

open CryptoGames.LibsignalSpqrWindowHonest (SimState honestMsg spqrPos_honestMsg
  honest_fifo_in_window)

@[expose] def sendIdx (sent : List (CryptoGames.Party × List (BitVec 8) × CryptoGames.HKDF.Salt))
    (Q : CryptoGames.Party) : List ℕ :=
  (List.range sent.length).filter fun j => decide ((sent[j]?.map Prod.fst) = some Q)

/-- Index in `s.sent` of the oldest undelivered message from `P.other` to `P`. -/
@[expose] def fifoNext (s : SpqrGameState (List (BitVec 8))) (P : CryptoGames.Party) : Option ℕ :=
  (sendIdx s.sent P.other)[(s.st P).2.recvd.length]?

def pendingPos (s : SpqrGameState (List (BitVec 8))) (Q : CryptoGames.Party) : List (ℕ × ℕ) :=
  ((sendIdx s.sent Q).drop (s.st Q.other).2.recvd.length).filterMap fun j =>
    s.sent[j]?.bind fun p => spqrPos p.2.1

@[expose] def maxRecvEpoch (log : SpqrLog) : ℕ :=
  (posList log.recvd).foldl (fun m p => max m p.1) 0

/-- `GoodRun` executions whose deliveries follow per-direction FIFO order without drops or replays. -/
inductive FifoRun (F : ShaCompress) (K : MlKem) (k : BitVec 256) :
    SpqrGameState (List (BitVec 8)) → Ghost F → Prop
  | init (stA stB : St F)
      (hA : States.init_a spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stA)
      (hB : States.init_b spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stB) :
      FifoRun F K k
        ⟨fun P => (spqrV1SessionUniformCoins F K).withLog.init (spqrDir P) k, [], false⟩
        (initGhost F k stA stB)
  | send {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} (hr : FifoRun F K k s g)
      (P : CryptoGames.Party) (r : BitVec 512) (hkem : KemGood F K g P r) :
      FifoRun F K k (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2
        (if (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2.sent.length = s.sent.length + 1
          then ghostSend F K g P r else g)
  | deliver {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} (hr : FifoRun F K k s g)
      (P : CryptoGames.Party) (j : ℕ) (hj : fifoNext s P = some j) :
      FifoRun F K k (spqrDeliverStep (spqrV1SessionUniformCoins F K) s P j true).2
        (if (spqrDeliverStep (spqrV1SessionUniformCoins F K) s P j true).2.st P ≠ s.st P
          then ghostDeliver F K g P j else g)

/-- Simulation relation coupling `(s, g)` to `LibsignalSpqrWindowHonest.SimState` on header
positions. -/
structure FifoSim (F : ShaCompress) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (sim : SimState) : Prop where
  hsent : ∀ P, posList (sim.log P).sent = posList (s.st P).2.sent
  hrecvd : ∀ P, posList (sim.log P).recvd = posList (s.st P).2.recvd
  hinFlight : ∀ Q, sim.inFlight Q = pendingPos s Q
  hcount : ∀ Q, (s.st Q.other).2.recvd.length ≤ (sendIdx s.sent Q).length
  hlast : ∀ P, sim.last P =
    ((s.st P).2.maxSendEpoch, g.sendCtr P ((s.st P).2.maxSendEpoch - 1))
  hmaxRecv : ∀ P, sim.maxRecv P = maxRecvEpoch (s.st P).2
  hhonest : sim.honest = true

/-- Invariant combining `TopInv`, braid epoch causality, and `FifoSim` for an honest simulator
schedule. -/
structure FifoAll (F : ShaCompress) (K : MlKem) (k : BitVec 256)
    (s : SpqrGameState (List (BitVec 8))) (g : Ghost F) : Prop where
  htop : TopInv F K k s g
  hcausal : ∀ P, (g.st P).epoch.toNat ≤ maxRecvEpoch (s.st P).2 + 1
  hsim : ∃ evs : List CryptoGames.LibsignalSpqrWindowHonest.Ev,
    (evs.filter CryptoGames.LibsignalSpqrWindowHonest.Ev.isSend).length = s.sent.length ∧
      FifoSim F s g (CryptoGames.LibsignalSpqrWindowHonest.run evs)

private theorem elf_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem elf_foldl_max_ge (L : List (ℕ × ℕ)) (a : ℕ) :
    a ≤ L.foldl (fun m p => max m p.1) a ∧ ∀ p ∈ L, p.1 ≤ L.foldl (fun m p => max m p.1) a := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (max a x.1); simp only [List.foldl_cons]
    exact ⟨le_trans (le_max_left _ _) h1, fun p hp =>
      (List.mem_cons.mp hp).elim (fun he => by rw [he]; exact le_trans (le_max_right _ _) h1) (h2 p)⟩

theorem init_epoch (F : ShaCompress) (authKey : Bytes) (stA stB : St F)
    (hA : States.init_a spqrPolyApi (spqrAuthApi F) authKey = .ok stA)
    (hB : States.init_b spqrPolyApi (spqrAuthApi F) authKey = .ok stB) :
    stA.epoch = 1#64 ∧ stB.epoch = 1#64 := by
  constructor
  · unfold States.init_a Chunked.SendEk.KeysUnsampled.new Unchunked.SendEk.KeysUnsampled.new at hA
    obtain ⟨_, h1, h2⟩ := elf_bind_ok hA; cases h2; obtain ⟨_, h3, h4⟩ :=
      elf_bind_ok h1; cases h4; obtain ⟨_, -, h6⟩ := elf_bind_ok h3; cases h6; rfl
  · unfold States.init_b Chunked.SendCt.NoHeaderReceived.new Unchunked.SendCt.NoHeaderReceived.new at hB
    obtain ⟨_, h1, h2⟩ := elf_bind_ok hB; cases h2; obtain ⟨_, -, h4⟩ := elf_bind_ok h1; obtain ⟨_, h5, h6⟩ :=
      elf_bind_ok h4; obtain ⟨_, -, h8⟩ := elf_bind_ok h5; cases h8
    split at h6 <;> cases h6; rfl

theorem ghostSend_st_other (F : ShaCompress) (K : MlKem) (g : Ghost F) (P Q : CryptoGames.Party)
    (r : BitVec 512) (hQ : Q ≠ P) : (ghostSend F K g P r).st Q = g.st Q := by
  unfold ghostSend; split <;> first | exact Function.update_of_ne hQ _ _ | rfl

theorem ghostDeliver_st_other (F : ShaCompress) (K : MlKem) (g : Ghost F) (P Q : CryptoGames.Party)
    (j : ℕ) (hQ : Q ≠ P) : (ghostDeliver F K g P j).st Q = g.st Q := by
  unfold ghostDeliver
  repeat' split
  all_goals first | rfl | exact Function.update_of_ne hQ _ _

theorem ghostDeliver_sendCtr (F : ShaCompress) (K : MlKem) (g : Ghost F) (P : CryptoGames.Party)
    (j : ℕ) : (ghostDeliver F K g P j).sendCtr = g.sendCtr := by
  unfold ghostDeliver
  repeat' split
  all_goals rfl

theorem recv_epoch_causal (F : ShaCompress) (K : MlKem) (st st' : St F) (m : Msg)
    (key : Option EpochSecret) (h : st.recv K m = .ok { key := key, state := st' }) :
    st'.epoch.toNat ≤ max st.epoch.toNat (m.epoch.toNat + 1) :=
  LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.rec_recv_epoch_causal F K st st' m key h

theorem ghostDeliver_epoch_le (F : ShaCompress) (K : MlKem) (g : Ghost F) (P : CryptoGames.Party)
    (j : ℕ) (m : Msg) (i : BitVec 32) (hj : g.sentB[j]? = some (m, i)) :
    ((ghostDeliver F K g P j).st P).epoch.toNat ≤
      max (g.st P).epoch.toNat (m.epoch.toNat + 1) := by
  unfold ghostDeliver
  rw [hj]
  dsimp only
  cases hrecv : (g.st P).recv K m with
  | error _ => exact le_max_left _ _
  | ok out =>
    have hc := recv_epoch_causal F K (g.st P) out.state m out.key hrecv; dsimp only
    split
    · split <;> simpa only [Function.update_self] using hc
    · simpa only [Function.update_self] using hc

theorem withLog_recv_ok {PQ PQC : Type} (S : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (st : PQ × SpqrLog) (msg : List (BitVec 8)) (st' : PQ × SpqrLog) (salt : CryptoGames.HKDF.Salt)
    (h : S.withLog.recv st msg = .ok (st', salt)) :
    S.recv st.1 msg = .ok (st'.1, salt) ∧ st'.2 = { st.2 with recvd := msg :: st.2.recvd } := by
  simp only [CryptoGames.LibsignalSession.Spqr.withLog] at h
  cases hr : S.recv st.1 msg with
  | error _ =>
    rw [hr] at h
    cases h
  | ok _ =>
    rw [hr] at h
    simp only [Except.map] at h
    cases h
    exact ⟨rfl, rfl⟩

theorem spqrSendStep_succ {PQ PQC : Type} (S : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (s : SpqrGameState PQ) (P : CryptoGames.Party) (r : PQC)
    (h : (spqrSendStep S s P r).2.sent.length = s.sent.length + 1) :
    ∃ st' salt msg, S.send (s.st P).1 r = some (st', salt, msg) ∧
      (spqrSendStep S s P r).2 =
        { s with st := Function.update s.st P (st', { (s.st P).2 with sent := msg :: (s.st P).2.sent })
                 sent := s.sent ++ [(P, msg, salt)] } := by
  unfold spqrSendStep at h ⊢
  by_cases hw : s.win
  · simp [hw] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at h ⊢
  by_cases hp : S.sendPanics (s.st P).1 r = true
  · simp [CryptoGames.LibsignalSession.Spqr.withLog, hp] at h
  cases hs : S.send (s.st P).1 r with
  | none => simp [CryptoGames.LibsignalSession.Spqr.withLog, hs, hp] at h
  | some x =>
    obtain ⟨st', salt, msg⟩ :=
      x; exact ⟨st', salt, msg, rfl, by simp [CryptoGames.LibsignalSession.Spqr.withLog, hs, hp]⟩

theorem spqrDeliverStep_accept {PQ PQC : Type} (S : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (s : SpqrGameState PQ) (P : CryptoGames.Party) (j : ℕ) (msg : List (BitVec 8))
    (salt : CryptoGames.HKDF.Salt) (st' : PQ × SpqrLog) (hwin : s.win = false)
    (hj : s.sent[j]? = some (P.other, msg, salt))
    (hrecv : S.withLog.recv (s.st P) msg = .ok (st', salt))
    (hnp : S.withLog.recvPanics (s.st P) msg = false) :
    spqrDeliverStep S s P j true = (some salt, { s with st := Function.update s.st P st' }) := by
  simp only [spqrDeliverStep, hwin, hj, hnp, hrecv, Bool.false_eq_true, ↓reduceIte, ne_eq,
    not_true_eq_false, decide_false]

theorem sendIdx_append_self (sent : List (CryptoGames.Party × List (BitVec 8) × CryptoGames.HKDF.Salt))
    (Q : CryptoGames.Party) (x : List (BitVec 8) × CryptoGames.HKDF.Salt) :
    sendIdx (sent ++ [(Q, x)]) Q = sendIdx sent Q ++ [sent.length] := by
  unfold sendIdx
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  exact congrArg₂ (· ++ ·)
    (List.filter_congr fun i hi => by simp only [List.getElem?_append_left (List.mem_range.mp hi)]) (by simp)

theorem sendIdx_append_other (sent : List (CryptoGames.Party × List (BitVec 8) × CryptoGames.HKDF.Salt))
    (Q Q' : CryptoGames.Party) (x : List (BitVec 8) × CryptoGames.HKDF.Salt) (hQ : Q' ≠ Q) :
    sendIdx (sent ++ [(Q, x)]) Q' = sendIdx sent Q' := by
  unfold sendIdx
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  rw [show List.filter (fun j => decide (((sent ++ [(Q, x)])[j]?.map Prod.fst) = some Q')) [sent.length] =
    [] by simp [Ne.symm hQ],
    List.append_nil]
  exact List.filter_congr fun i hi => by simp only [List.getElem?_append_left (List.mem_range.mp hi)]

theorem fifoNext_sent (s : SpqrGameState (List (BitVec 8))) (P : CryptoGames.Party) (j : ℕ)
    (hj : fifoNext s P = some j) :
    ∃ msg salt, s.sent[j]? = some (P.other, msg, salt) := by
  have hQ := ((List.mem_filter.mp (List.mem_of_getElem? hj)).2 |> decide_eq_true_eq.mp)
  cases hs : s.sent[j]? with
  | none =>
    rw [hs] at hQ
    cases hQ
  | some p =>
    rw [hs] at hQ; rcases p with ⟨_, msg, salt⟩; simp only [Option.map_some, Option.some.injEq] at hQ; subst hQ; exact
                              ⟨msg, salt, rfl⟩

theorem pendingPos_head (s : SpqrGameState (List (BitVec 8))) (P : CryptoGames.Party) (j : ℕ)
    (hj : fifoNext s P = some j) (msg : List (BitVec 8)) (salt : CryptoGames.HKDF.Salt)
    (hjs : s.sent[j]? = some (P.other, msg, salt)) (E i : ℕ) (hpos : spqrPos msg = some (E, i)) :
    pendingPos s P.other = (E, i) ::
      ((sendIdx s.sent P.other).drop ((s.st P).2.recvd.length + 1)).filterMap fun j =>
        s.sent[j]?.bind fun p => spqrPos p.2.1 := by
  unfold fifoNext at hj
  unfold pendingPos
  rw [CryptoGames.Party.other_other]
  obtain ⟨hlt, hget⟩ :=
    List.getElem?_eq_some_iff.mp hj; rw [List.drop_eq_getElem_cons hlt, hget]; simp only [List.filterMap_cons,
    hjs, Option.bind_some, hpos]

theorem sendIdx_lt (sent : List (CryptoGames.Party × List (BitVec 8) × CryptoGames.HKDF.Salt))
    (Q : CryptoGames.Party) (j : ℕ) (hj : j ∈ sendIdx sent Q) : j < sent.length :=
  List.mem_range.mp (List.mem_filter.mp hj).1

theorem filterMap_sent_append
    (sent : List (CryptoGames.Party × List (BitVec 8) × CryptoGames.HKDF.Salt))
    (x : CryptoGames.Party × List (BitVec 8) × CryptoGames.HKDF.Salt) (Q : CryptoGames.Party)
    (n : ℕ) :
    ((sendIdx sent Q).drop n).filterMap (fun j => (sent ++ [x])[j]?.bind fun p => spqrPos p.2.1) =
      ((sendIdx sent Q).drop n).filterMap (fun j => sent[j]?.bind fun p => spqrPos p.2.1) :=
  List.filterMap_congr fun j hj => by rw [List.getElem?_append_left (sendIdx_lt sent Q j (List.mem_of_mem_drop hj))]

private theorem elf_drop_append_of_le {α : Type} (l1 l2 : List α) (n : ℕ) (h : n ≤ l1.length) :
    (l1 ++ l2).drop n = l1.drop n ++ l2 := by
  induction l1 generalizing n with | nil => simp at h; subst h; rfl
                                     | cons _ _ ih => cases n with | zero => rfl
                                                                     | succ n => exact ih n (by simpa using h)

theorem le_maxSendEpoch (log : SpqrLog) (E i : ℕ) (h : (E, i) ∈ posList log.sent) :
    E ≤ log.maxSendEpoch :=
  (elf_foldl_max_ge _ 0).2 _ h

theorem sendCtr_eq_zero_of_lt {log : SpqrLog} {sE : ℕ} {sC : ℕ → ℕ} {R : ℕ → Finset ℕ}
    (h : LogAgree log sE sC R) (E : ℕ) (hE : 1 ≤ E) (hlt : log.maxSendEpoch < E) :
    sC (E - 1) = 0 := by
  by_contra hne; have := le_maxSendEpoch log E 1 ((h.hsent E 1).mpr ⟨hE, le_refl 1, by omega⟩); omega

theorem PartyOk.maxSendEpoch_le {F : ShaCompress} {K : MlKem} {k : BitVec 256}
    {s : SpqrGameState (List (BitVec 8))} {g : Ghost F} {P : CryptoGames.Party}
    (h : PartyOk F K k s g P) : (s.st P).2.maxSendEpoch ≤ (g.st P).epoch.toNat := by
  obtain ⟨_, ⟨_, _, _, hw⟩, hla⟩ := h; have := hla.hsE; have := hw.hsendLe; omega

theorem maxRecvEpoch_cons (log : SpqrLog) (m : List (BitVec 8)) (E i : ℕ)
    (hpos : spqrPos m = some (E, i)) :
    maxRecvEpoch { log with recvd := m :: log.recvd } = max E (maxRecvEpoch log) := by
  unfold maxRecvEpoch
  simp only [posList, List.filterMap_cons, hpos]
  exact els_foldl_max_cons (fun p : ℕ × ℕ => p.1) (E, i) _

theorem send_step_shape (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : TopInv F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party) (r : BitVec 512)
    (hkem : KemGood F K g P r) :
    ∃ bytes' salt msg,
      (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2 =
        { s with
          st := Function.update s.st P (bytes', { (s.st P).2 with sent := msg :: (s.st P).2.sent })
          sent := s.sent ++ [(P, msg, salt)] } ∧
      spqrPos msg = some ((g.st P).epoch.toNat,
        g.sendCtr P ((g.st P).epoch.toNat - 1) + 1) ∧
      ((ghostSend F K g P r).st P).epoch = (g.st P).epoch ∧
      (ghostSend F K g P r).sendCtr = Function.update g.sendCtr P
        (Function.update (g.sendCtr P) ((g.st P).epoch.toNat - 1)
          (g.sendCtr P ((g.st P).epoch.toNat - 1) + 1)) := by
  obtain ⟨hsucc, hinv'⟩ := topInv_send F K k q hq s g h hlen P r hkem
  obtain ⟨bytes', salt, msg, -, hstep⟩ := spqrSendStep_succ (spqrV1SessionUniformCoins F K) s P r hsucc
  refine ⟨bytes', salt, msg, hstep, ?_⟩
  cases hbraid : (g.st P).send K (coinBytes r) with
  | error _ => have := hinv'.hsentLen; have := h.hsentLen; simp only [ghostSend, hbraid] at *; omega
  | ok val =>
    rcases val with ⟨⟨m, key, st'⟩, tape'⟩
    obtain ⟨hm_ep, hst'_ep, -, -⟩ := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.send_facts F K (g.st P) st' (coinBytes r) tape' m key hbraid
    obtain ⟨m', i', hget_sentB, hmsg, -, hE1, -, -, -, -⟩ := hinv'.hsent s.sent.length P msg salt (by rw [hstep]; simp)
    have hget_sentB' : (ghostSend F K g P r).sentB[s.sent.length]? =
      some (m, BitVec.ofNat 32 (g.sendCtr P ((g.st P).epoch.toNat - 1) + 1)) := by
      simp only [ghostSend, hbraid, hm_ep, h.hsentLen, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    rw [hget_sentB'] at hget_sentB
    cases hget_sentB
    obtain ⟨_, -, hla⟩ := h.hparty P
    have hctr_le := sendCtr_le_length hla (g.st P).epoch.toNat (hm_ep ▸ hE1)
    have := h.hlogSent P
    have hi_toNat : (BitVec.ofNat 32 (g.sendCtr P ((g.st P).epoch.toNat - 1) + 1)).toNat =
      g.sendCtr P ((g.st P).epoch.toNat - 1) + 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨by rw [hmsg, spqrPos_serialize m _ (fun h0 => by rw [h0] at hE1; simp at hE1), hm_ep, hi_toNat],
      by simp only [ghostSend, hbraid, Function.update_self, hst'_ep], by simp only [ghostSend, hbraid, hm_ep]⟩

theorem fifoAll_init (F : ShaCompress) (K : MlKem) (k : BitVec 256) (stA stB : St F)
    (hA : States.init_a spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stA)
    (hB : States.init_b spqrPolyApi (spqrAuthApi F) (authOf k) = .ok stB) :
    FifoAll F K k ⟨fun P => (spqrV1SessionUniformCoins F K).withLog.init (spqrDir P) k, [], false⟩
      (initGhost F k stA stB) :=
  let hep := init_epoch F (authOf k) stA stB hA hB
  ⟨topInv_init F K k stA stB hA hB, fun P => by cases P <;> simp [initGhost, hep.1, hep.2],
    [], rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => rfl, fun _ => rfl, rfl⟩⟩

theorem fifo_window (F : ShaCompress) (K : MlKem) (k : BitVec 256)
    (s : SpqrGameState (List (BitVec 8))) (g : Ghost F) (h : FifoAll F K k s g)
    (hlen : s.sent.length < 2 ^ 32) (P : CryptoGames.Party) (j : ℕ) (hj : fifoNext s P = some j) :
    ∃ msg salt, s.sent[j]? = some (P.other, msg, salt) ∧ spqrWindowOk (s.st P).2 msg = true := by
  obtain ⟨msg, salt, hjs⟩ := fifoNext_sent s P j hj; refine ⟨msg, salt, hjs, ?_⟩
  obtain ⟨m, i, -, hmsg, -, hE1, -, -, -, -⟩ := h.htop.hsent j P.other msg salt hjs
  have hpos : spqrPos msg = some (m.epoch.toNat, i.toNat) :=
    hmsg ▸ spqrPos_serialize m i (fun h0 => by rw [h0] at hE1; simp at hE1)
  obtain ⟨evs, hcnt, hsim⟩ := h.hsim
  have hfl := pendingPos_head s P j hj msg salt hjs _ _ hpos ▸ hsim.hinFlight P.other
  have hrun : CryptoGames.LibsignalSpqrWindowHonest.run (evs ++ [.deliver P]) =
    (CryptoGames.LibsignalSpqrWindowHonest.run evs).step (.deliver P) := by
    simp only [CryptoGames.LibsignalSpqrWindowHonest.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hw := honest_fifo_in_window (evs ++ [.deliver P])
    (by rw [List.filter_append, List.length_append,
       hcnt]; simpa [CryptoGames.LibsignalSpqrWindowHonest.Ev.isSend] using hlen)
    (by rw [hrun]; simp only [SimState.step, hfl]; exact hsim.hhonest)
  rw [hrun] at hw
  simp only [SimState.step, hfl, Bool.and_eq_true] at hw
  rw [spqrWindowOk_congr (m := msg) (m' := honestMsg m.epoch.toNat i.toNat) (hsim.hsent P).symm
    (hsim.hrecvd P).symm (by rw [hpos, spqrPos_honestMsg hE1 m.epoch.isLt i.isLt])]
  exact hw.2

theorem fifoAll_send (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : FifoAll F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party) (r : BitVec 512)
    (hkem : KemGood F K g P r) :
    (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2.sent.length = s.sent.length + 1 ∧
      FifoAll F K k (spqrSendStep (spqrV1SessionUniformCoins F K) s P r).2 (ghostSend F K g P r) := by
  obtain ⟨hsucc, htop'⟩ := topInv_send F K k q hq s g h.htop hlen P r hkem
  obtain ⟨bytes', salt, msg, hstep, hpos0, hep, hctr⟩ := send_step_shape F K k q hq s g h.htop hlen P r hkem
  refine ⟨hsucc, ?_⟩
  rw [hstep] at htop' ⊢
  have hne := CryptoGames.Party.other_ne P
  have hQo : ∀ Q, Q ≠ P → Q.other = P := fun Q hQ => by cases P <;> cases Q <;> first | rfl | exact absurd rfl hQ
  obtain ⟨_, hpt, hla⟩ := h.htop.hparty P
  have hE1 := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.partyTop_epoch_pos hpt
  have hn := le_trans (sendCtr_le_length hla _ hE1) (h.htop.hlogSent P)
  have hMle := (h.htop.hparty P).maxSendEpoch_le
  have hposH :=
    spqrPos_honestMsg hE1 (g.st P).epoch.isLt (by omega : g.sendCtr P ((g.st P).epoch.toNat - 1) + 1 < 2 ^ 32)
  obtain ⟨evs, hcnt, hsim⟩ := h.hsim
  have ham : (if ((CryptoGames.LibsignalSpqrWindowHonest.run evs).last P).1 = (g.st P).epoch.toNat
      then ((CryptoGames.LibsignalSpqrWindowHonest.run evs).last P).2 + 1 else 1) =
        g.sendCtr P ((g.st P).epoch.toNat - 1) + 1 := by
    rw [hsim.hlast P]
    dsimp only
    split
    · rename_i heq
      rw [heq]
    · rename_i hneq
      rw [sendCtr_eq_zero_of_lt hla _ hE1 (lt_of_le_of_ne hMle hneq)]
  have hrun : CryptoGames.LibsignalSpqrWindowHonest.run (evs ++ [.send P (g.st P).epoch.toNat]) =
    (CryptoGames.LibsignalSpqrWindowHonest.run evs).step (.send P (g.st P).epoch.toNat) := by
    simp only [CryptoGames.LibsignalSpqrWindowHonest.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨htop', fun Q => by
      by_cases hQ : Q = P
      · subst Q
        simp only [Function.update_self, hep]
        exact h.hcausal P
      · simp only [Function.update_of_ne hQ, ghostSend_st_other F K g P Q r hQ]
        exact h.hcausal Q,
    evs ++ [.send P (g.st P).epoch.toNat], by simp only [List.filter_append, List.length_append,
                                             List.length_singleton, hcnt]; rfl, ?_⟩
  rw [hrun]
  refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_,
    by simp [SimState.step, hsim.hhonest, hsim.hlast P, hsim.hmaxRecv P, hE1, hMle, h.hcausal P]⟩
  · by_cases hQ : Q = P
    · subst Q; have h0 := hsim.hsent P; simp only [posList] at h0 ⊢; simp only [SimState.step,
        Function.update_self]; rw [ham]; simp only [List.filterMap_cons,
        hposH, hpos0, h0]
    · simp only [SimState.step, Function.update_of_ne hQ]
      exact hsim.hsent Q
  · by_cases hQ : Q = P
    · subst Q
      simp only [SimState.step, Function.update_self]
      exact hsim.hrecvd P
    · simp only [SimState.step, Function.update_of_ne hQ]
      exact hsim.hrecvd Q
  · by_cases hQ : Q = P
    · subst Q
      simp only [SimState.step, Function.update_self]
      rw [ham, hsim.hinFlight P]
      unfold pendingPos
      simp only [Function.update_of_ne hne]
      rw [sendIdx_append_self, elf_drop_append_of_le _ _ _ (hsim.hcount P), List.filterMap_append,
        filterMap_sent_append]
      simp [hpos0]
    · simp only [SimState.step, Function.update_of_ne hQ]
      rw [hsim.hinFlight Q]
      unfold pendingPos
      rw [hQo Q hQ]
      simp only [Function.update_self]
      rw [sendIdx_append_other _ _ _ _ hQ, filterMap_sent_append]
  · by_cases hQ : Q = P
    · subst Q; simp only [Function.update_of_ne hne]; rw [sendIdx_append_self, List.length_append,
        List.length_singleton]; have := hsim.hcount P; omega
    · have := hsim.hcount Q
      rw [hQo Q hQ] at this ⊢
      simp only [Function.update_self]
      rw [sendIdx_append_other _ _ _ _ hQ]
      exact this
  · by_cases hQ : Q = P
    · subst Q
      simp only [SimState.step, Function.update_self]
      rw [ham, hctr,
        show ({ (s.st P).2 with sent := msg :: (s.st P).2.sent } : SpqrLog).maxSendEpoch =
          (g.st P).epoch.toNat by rw [els_maxSendEpoch_cons _ _ _ _ hpos0]; omega]
      simp only [Function.update_self]
    · simp only [SimState.step, Function.update_of_ne hQ]
      rw [hsim.hlast Q, hctr]
      simp only [Function.update_of_ne hQ]
  · by_cases hQ : Q = P
    · subst Q
      simp only [SimState.step, Function.update_self]
      rw [hsim.hmaxRecv P]
      rfl
    · simp only [SimState.step, Function.update_of_ne hQ]
      exact hsim.hmaxRecv Q

theorem fifoAll_deliver (F : ShaCompress) (K : MlKem) (k : BitVec 256) (q : ℕ)
    (hq : q + 2000 ≤ 2 ^ 32) (s : SpqrGameState (List (BitVec 8))) (g : Ghost F)
    (h : FifoAll F K k s g) (hlen : s.sent.length ≤ q) (P : CryptoGames.Party) (j : ℕ)
    (hj : fifoNext s P = some j) :
    (spqrDeliverStep (spqrV1SessionUniformCoins F K) s P j true).2.st P ≠ s.st P ∧
      FifoAll F K k (spqrDeliverStep (spqrV1SessionUniformCoins F K) s P j true).2 (ghostDeliver F K g P j) := by
  obtain ⟨msg, salt, hjs, hwin⟩ := fifo_window F K k s g h (by omega) P j hj
  obtain ⟨st', hrecv, hst', htop'⟩ := deliver_inWindow F K k q hq s g h.htop hlen P j msg salt hjs hwin
  rw [spqrDeliverStep_accept (spqrV1SessionUniformCoins F K) s P j msg salt st' h.htop.hwin hjs hrecv
    (tl_recvPanics_eq_false_of_ok F K (s.st P) msg st' salt hrecv)]
  dsimp only
  refine ⟨by simp only [Function.update_self]; exact hst', ?_⟩
  obtain ⟨-, hlog⟩ := withLog_recv_ok (spqrV1SessionUniformCoins F K) (s.st P) msg st' salt hrecv
  obtain ⟨m, i, hmi, hmsg, -, hE1, -, -, -, -⟩ := h.htop.hsent j P.other msg salt hjs
  have hpos : spqrPos msg = some (m.epoch.toNat, i.toNat) :=
    hmsg ▸ spqrPos_serialize m i (fun h0 => by rw [h0] at hE1; simp at hE1)
  have hposH := spqrPos_honestMsg hE1 m.epoch.isLt i.isLt
  have hne := CryptoGames.Party.other_ne P
  obtain ⟨hltj, -⟩ :=
    List.getElem?_eq_some_iff.mp hj; obtain ⟨evs, hcnt, hsim⟩ := h.hsim
  have hfl := pendingPos_head s P j hj msg salt hjs _ _ hpos ▸ hsim.hinFlight P.other
  have hrun : CryptoGames.LibsignalSpqrWindowHonest.run (evs ++ [.deliver P]) =
    (CryptoGames.LibsignalSpqrWindowHonest.run evs).step (.deliver P) := by
    simp only [CryptoGames.LibsignalSpqrWindowHonest.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hmaxR : maxRecvEpoch st'.2 = max m.epoch.toNat (maxRecvEpoch (s.st P).2) := by
    rw [hlog]
    exact maxRecvEpoch_cons _ _ _ _ hpos
  refine ⟨htop', fun Q => by
      by_cases hQ : Q = P
      · subst Q
        simp only [Function.update_self]
        rw [hmaxR]
        exact (ghostDeliver_epoch_le F K g P j m i hmi).trans
          (max_le ((h.hcausal P).trans (Nat.add_le_add_right (le_max_right _ _) 1))
            (Nat.add_le_add_right (le_max_left _ _) 1))
      · simp only [Function.update_of_ne hQ, ghostDeliver_st_other F K g P Q j hQ]
        exact h.hcausal Q,
    evs ++ [.deliver P], by rw [List.filter_append, List.length_append, hcnt]; rfl, ?_⟩
  rw [hrun]
  simp only [SimState.step, hfl]
  refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, hsim.hhonest⟩
  · by_cases hQ : Q = P
    · subst Q
      simp only [Function.update_self, hlog]
      exact hsim.hsent P
    · simp only [Function.update_of_ne hQ]
      exact hsim.hsent Q
  · by_cases hQ : Q = P
    · subst Q; have h0 := hsim.hrecvd P; simp only [posList] at h0 ⊢; simp only [Function.update_self,
        hlog, List.filterMap_cons, hposH, hpos, h0]
    · simp only [Function.update_of_ne hQ]
      exact hsim.hrecvd Q
  · by_cases hQ : Q = P.other
    · subst Q
      simp only [Function.update_self]
      unfold pendingPos
      simp only [CryptoGames.Party.other_other, Function.update_self, hlog, List.length_cons]
    · have hQP : Q = P := by cases P <;> cases Q <;> first | rfl | exact absurd rfl hQ
      subst Q
      simp only [Function.update_of_ne hne.symm]
      rw [hsim.hinFlight P]
      unfold pendingPos
      simp only [Function.update_of_ne hne]
  · by_cases hQ : Q = P.other
    · subst Q
      simp only [CryptoGames.Party.other_other, Function.update_self, hlog, List.length_cons]
      omega
    · have hQP : Q = P := by cases P <;> cases Q <;> first | rfl | exact absurd rfl hQ
      subst Q
      simp only [Function.update_of_ne hne]
      exact hsim.hcount P
  · by_cases hQ : Q = P
    · subst Q
      simp only [Function.update_self, hlog, ghostDeliver_sendCtr]
      exact hsim.hlast P
    · simp only [Function.update_of_ne hQ, ghostDeliver_sendCtr]
      exact hsim.hlast Q
  · by_cases hQ : Q = P
    · subst Q
      simp only [Function.update_self]
      rw [hmaxR, hsim.hmaxRecv P, max_comm]
    · simp only [Function.update_of_ne hQ]
      exact hsim.hmaxRecv Q

end CryptoVerification.SpqrV1Sync.TopLog
