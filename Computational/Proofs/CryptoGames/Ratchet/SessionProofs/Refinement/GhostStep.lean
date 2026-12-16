/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalSimShallow -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import Computational.Proofs.CryptoGames.AEAD.HKDFProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs

/-!
# Single-step `toGhost` and `lFig8` correspondence

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves deterministic single-step correspondence between `toGhost` on libsignal session operations
(`initA`, `initB`, `send`, `receive`) and `lFig8` paired with `simSend` and `simRecv`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {Pt PQ PQC : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  [DecidableEq PQ] [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}

local macro "Bytes" : term => `(List (BitVec 8))
local macro "BV256" : term => `(BitVec 256)
local macro "CK" : term => `(LibsignalSession.ChainKey)
local macro "RRecv" : term => `(RatchetReceiverState (BitVec 256) (BitVec 256))
local macro "LMPP" : term => `(LibsignalMsgPublicPart)
local macro "MirGS" l:term:max : term => `(SM.GameState Unit (Plain $l) (List (BitVec 8)))
local macro "lFig8_25k" Dh:term:max encPt:term:max P:term:max l:term:max encT:term:max
    idOf:term:max lam:term:max : term =>
  `(lFig8 $Dh $encPt ($P).C ($P).codec $l $encT $idOf 25000 $lam)
local macro "lAeadM" P:term:max l:term:max encT:term:max idOf:term:max : term =>
  `((lAead ($P).C ($P).codec $l $encT $idOf).movePubPartToAD (lPubOf ($P).codec))

/-! ## Wire MAC and parsing helpers -/

private theorem getLsbD_leFold {w : ℕ} (f : Bytes → BitVec w)
    (h0 : f [] = 0) (hc : ∀ b tl, f (b :: tl) = (f tl <<< 8) ||| b.zeroExtend w) (bs : Bytes) :
    ∀ j k, k < 8 → 8 * j + k < w → (f bs).getLsbD (8 * j + k) = (bs[j]?.getD 0#8).getLsbD k := by
  induction bs with
  | nil => intro j k _ _; simp [h0]
  | cons b tl ih =>
    intro j k hk hlt
    rw [hc]; simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and]
    cases j with
    | zero => simp [hk]
    | succ j' =>
      have hge : ¬ 8 * (j' + 1) + k < 8 := by omega
      simp [hge, BitVec.getLsbD_of_ge b (8 * (j' + 1) + k) (by omega), show 8 * (j' + 1) + k - 8 = 8 * j' + k by omega, ih j' k hk (by omega)]

@[local simp] theorem length_tagBytes (t : BitVec 64) : (tagBytes t).length = 8 := by simp [tagBytes]

theorem tagBytes_tag8 {bs : Bytes} (hbs : bs.length = 8) : tagBytes (bytesToWord64LE bs) = bs := by
  apply List.ext_getElem?; intro j
  by_cases hj : j < 8
  · have hjl : j < bs.length := by omega
    rw [show (tagBytes (bytesToWord64LE bs))[j]? = some (((bytesToWord64LE bs) >>> (8 * j)).truncate 8) by
      simp [tagBytes, hj], List.getElem?_eq_getElem hjl]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp only [hk, decide_true, Bool.true_and, Nat.add_comm (8 * j) k]
    rw [Nat.add_comm k (8 * j), getLsbD_leFold bytesToWord64LE rfl (fun _ _ => rfl) bs j k hk (by omega),
      List.getElem?_eq_getElem hjl, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem tag8_tagBytes (t : BitVec 64) : bytesToWord64LE (tagBytes t) = t := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  have heq : 8 * (m / 8) + m % 8 = m := Nat.div_add_mod m 8
  rw [← heq, getLsbD_leFold bytesToWord64LE rfl (fun _ _ => rfl) (tagBytes t) (m / 8) (m % 8)
    (Nat.mod_lt m (by decide)) (by omega)]
  simp [tagBytes, show m / 8 < 8 by omega, show m % 8 < 8 by omega,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Nat.add_comm (8 * (m / 8)) (m % 8), heq]

theorem length_hmacWith (F : ShaState → Bytes → ShaState) (k m : Bytes) : (hmacWith F k m).length = 32 := by
  unfold hmacWith sha256With; generalize (chunks64 (sha256Pad _)).foldl F sha256IV = s
  rcases s with ⟨_, hl⟩; simp [toBEBytes, List.length_flatMap, hl]

theorem length_computeMac (F : ShaCompress) (s r : IdentityKey) (mk : BV256) (m : Bytes) :
    (computeMac F s r mk m).length = 8 := by simp [computeMac, hmacSha256Trunc8, length_hmacWith]

theorem computeMac_beq_eq_hmacScheme_beq (F : ShaCompress) (s r : IdentityKey) (mk : BV256)
    (m theirMac : Bytes) (htheir : theirMac.length = 8) :
    (computeMac F s r mk m == theirMac) =
      ((hmacScheme F).tag mk ((macIds s r).toList ++ m) == bytesToWord64LE theirMac) := by
  change (computeMac F s r mk m == theirMac) =
    (bytesToWord64LE (computeMac F s r mk m) == bytesToWord64LE theirMac)
  by_cases h : computeMac F s r mk m = theirMac
  · subst h; simp
  · have hne : bytesToWord64LE (computeMac F s r mk m) ≠ bytesToWord64LE theirMac := fun he =>
      h (by rw [← tagBytes_tag8 (length_computeMac F s r mk m), ← tagBytes_tag8 htheir, he])
    simp [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 hne]

theorem tryFrom_of_parse (codec : SignalMessageProtoCodec) (w : Bytes)
    (h : SignalHeader) (body : Bytes) (hlen : ¬ w.length < 9)
    (hparse : (signalWireCodec codec).parse (w.take (w.length - 8)) = some (h, body)) :
    SignalMessage.tryFrom codec w =
      .ok ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩ := by
  unfold signalWireCodec at hparse; dsimp only at hparse
  unfold SignalMessage.tryFrom at hparse ⊢
  rw [show macLength = 8 from rfl] at hparse ⊢
  set ser := w.take (w.length - 8)
  have hser_len : ser.length = w.length - 8 := by simp [ser]
  have hhead : (ser ++ List.replicate 8 0).head?.getD 0#8 = w.head?.getD 0#8 := by
    rcases w with _ | ⟨b, bs⟩
    · simp at hlen
    · rcases Nat.exists_eq_succ_of_ne_zero (show (b :: bs).length - 8 ≠ 0 by simp at hlen ⊢; omega) with ⟨k, hk⟩
      rw [show ser = b :: bs.take k by change List.take ((b :: bs).length - 8) (b :: bs) = _; rw [hk, List.take_succ_cons]]; rfl
  have hhd : ∀ l : Bytes, l.headD 0 = l.head?.getD 0#8 := fun l => by cases l <;> rfl
  simp only [show (ser ++ List.replicate 8 0).length = w.length by simp [hser_len]; omega,
    hlen, ↓reduceIte, show (ser ++ List.replicate 8 0).take (w.length - 8) = ser by rw [← hser_len, List.take_left],
    show w.take (w.length - 8) = ser from rfl, hhd, hhead, show ser.drop 1 = ser.tail by cases ser <;> rfl] at hparse ⊢
  by_cases hv1 : (w.head?.getD 0#8) >>> 4 < preKyberVersion
  · simp [hv1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hparse
  · by_cases hv2 : currentVersion < (w.head?.getD 0#8) >>> 4
    · simp [hv1, hv2, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hparse
    · simp only [hv1, hv2, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hparse ⊢
      cases hd : codec.decode ser.tail with
      | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at hparse
      | some p =>
        rw [hd] at hparse; dsimp only at hparse ⊢
        cases hrk : p.ratchetKey with
        | none => simp [hrk, throw, throwThe, MonadExceptOf.throw] at hparse
        | some rk =>
          rw [hrk] at hparse; dsimp only at hparse ⊢
          cases hdes : PublicKey.deserialize rk with
          | error _ => simp [hdes] at hparse
          | ok srk =>
            rw [hdes] at hparse; dsimp only at hparse ⊢
            cases hctr : p.counter with
            | none => simp [hctr, throw, throwThe, MonadExceptOf.throw] at hparse
            | some ctr =>
              rw [hctr] at hparse; dsimp only at hparse ⊢
              cases hct : p.ciphertext with
              | none => simp [hct, throw, throwThe, MonadExceptOf.throw] at hparse
              | some ct =>
                rw [hct] at hparse; dsimp only at hparse ⊢
                injection hparse with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl

theorem tryFrom_isError_of_parse_none (codec : SignalMessageProtoCodec) (w : Bytes)
    (h : w.length < 9 ∨ (signalWireCodec codec).parse (w.take (w.length - 8)) = none) :
    ∃ e, SignalMessage.tryFrom codec w = .error e := by
  cases htm : SignalMessage.tryFrom codec w with
  | error e => exact ⟨e, rfl⟩
  | ok msg =>
    rcases tryFrom_parse_eq codec w msg htm with ⟨hlen, hparse⟩
    rcases h with hlt | hnone
    · exact False.elim (hlen hlt)
    · rw [hparse] at hnone; cases hnone

/-! ## Ghost-state and eager-sender helpers -/

@[expose] def idOfP (P : Params PQ PQC) (R : Party) : IdentityKey :=
  if R == Party.A then P.idA else P.idB

private theorem idOf_eq_idOfP (P : Params PQ PQC) (idOf : Party → IdentityKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (R : Party) : idOf R = idOfP P R := by
  cases R <;> [exact hid.1; exact hid.2]

private theorem lIds_eq_macIds_of_sendsIn (P : Params PQ PQC) (idOf : Party → IdentityKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (Q : Party) (t : ℕ) (hsends : Q.sendsIn t = true) :
    lIds idOf t = macIds (idOfP P Q) (idOfP P Q.other) := by
  have hs : Party.senderOf t = Q := by cases Q <;> simp [Party.sendsIn, Party.senderOf] at hsends ⊢ <;> omega
  unfold lIds; rw [hs, idOf_eq_idOfP P idOf hid Q, idOf_eq_idOfP P idOf hid Q.other]

theorem lIds_eq_macIds_of_not_sendsIn (P : Params PQ PQC) (idOf : Party → IdentityKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (Q : Party) (t : ℕ) (hrecv : Q.sendsIn t = false) :
    lIds idOf t = macIds (idOfP P Q.other) (idOfP P Q) := by
  have hs : Party.senderOf t = Q.other := by cases Q <;> simp [Party.sendsIn, Party.senderOf, Party.other] at hrecv ⊢ <;> omega
  unfold lIds; rw [hs, Party.other_other, idOf_eq_idOfP P idOf hid Q.other, idOf_eq_idOfP P idOf hid Q]

@[expose] def toRecvChain (st : Fig8St Pt) (g : GhostChain) : ReceiverChain :=
  match st.vR g.epoch with
  | some v =>
    ⟨g.key.getD dummyKey, some ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩,
      g.skipped.filterMap fun j => (v.skippedKeys.lookup j).map fun mk => ⟨keyToBytes32 mk, BitVec.ofNat 32 (j - 1)⟩⟩
  | none => ⟨g.key.getD dummyKey, none, []⟩

@[expose] def withEager (g : GhostState PQ) (rk : LibsignalSession.RootKey)
    (sc : Option SenderChain) (pn : BitVec 32) : GhostState PQ :=
  { g with session := { g.session with rootKey := rk, senderChain := sc, previousCounter := pn } }

@[expose] def fig8StepS (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes)
    (C : Crypto) (st : Fig8St Pt) (rc : BV256) : Fig8St Pt :=
  let c := (dhScheme Dh).send st.γ rc
  let p := (rootPRNG C.F encPt).up st.root c.2.2
  { st with tcur := st.tcur + 1, γ := c.1, curCkaMsg := some c.2.1, root := p.1, vS := some ⟨p.2, 0⟩ }

private theorem toGhost_fig8StepS (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt)
    (T : Pt) (hγ : st.γ = .pub T) (rc : BV256) (pn : BitVec 32) :
    toGhost P { s with pn := Function.update s.pn Q pn } Q (fig8StepS Dh encPt P.C st rc) =
      let p := (rootPRNG P.C.F encPt).up st.root (Dh.dh rc T)
      withEager (toGhost P s Q st) p.1 (some ⟨KeyPair.generate P.C rc, ⟨p.2, 0⟩⟩) pn := by
  unfold toGhost fig8StepS withEager dhScheme; rw [hγ]; simp [Function.update_self]

/-! ## Initialization correspondence -/

section GhostInit
variable (P : Params PQ PQC) (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

theorem libSessionR_initB_toGhost_eq (lam : Pt) (k_root : Ratchet.RootKey) (x₀ x₁ pqrKey : BV256) :
    (libsignalSessionScheme P ℓ encPt lam).initB (k_root, x₀, x₁, pqrKey) =
      toGhost (ℓ := ℓ) P (initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) .B
        ((lFig8_25k Dh encPt P ℓ encT idOf lam).initB (k_root, x₀)) := rfl

theorem libSessionR_initA_toGhost_eq (hX : X25519RealizesDh P.C Dh encPt encT)
    (lam : Pt) (k_root : Ratchet.RootKey) (x₀ x₁ pqrKey : BV256) :
    let stA := (lFig8_25k Dh encPt P ℓ encT idOf lam).initA (k_root, x₀)
    let s₀ : SimState PQ Pt ℓ :=
      { initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey) with
        chains := fun Q => if Q == Party.A then [⟨some (encT (Dh.dh x₀ Dh.base)), 0, 0, []⟩] else [] }
    let p := (rootPRNG P.C.F encPt).up stA.root (Dh.dh x₁ (Dh.dh x₀ Dh.base))
    (libsignalSessionScheme P ℓ encPt lam).initA (k_root, x₀, x₁, pqrKey) =
      withEager (toGhost P s₀ .A stA) p.1 (some ⟨KeyPair.generate P.C x₁, ⟨p.2, 0⟩⟩) 0 ∧
    (libsignalSessionScheme P ℓ encPt lam).initA (k_root, x₀, x₁, pqrKey) =
      toGhost P s₀ .A (fig8StepS Dh encPt P.C stA x₁) := by
  dsimp only
  have hM := libX25519Rel_model hX
  have hrc := rootCreateChain_generate_honest P.C hM (rootKdf P.C.F k_root (encPt lam)).1 x₁
    (hM.dh_ne_zero x₀ Dh.base hM.base_ne_zero) (encT_bytes_toList hX (Dh.dh x₀ Dh.base))
  unfold libsignalSessionScheme Params.initA initializeInitiatorSession lFig8 SM.Construction.scheme
    SM.Construction.initParty lFS FSAEAD.fromAEADPRG dhScheme
  dsimp only; rw [keyPair_generate_publicKey hX x₀, hrc]
  simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains, toGhost, withEager,
    fig8StepS, initSim, dhScheme, rootPRNG]

end GhostInit

/-! ## Send correspondence -/

theorem keyToBytes32_bytesToKey32 (bs : Bytes) (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  apply List.ext_getElem?; intro j
  by_cases hj : j < 32
  · have hjl : j < bs.length := by omega
    simp only [keyToBytes32, List.getElem?_ofFn, hj, ↓reduceDIte, List.getElem?_eq_getElem hjl]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb']; simp only [hk, decide_true, Bool.true_and]
    rw [getLsbD_leFold bytesToKey32 rfl (fun _ _ => rfl) bs j k hk (by omega), List.getElem?_eq_getElem hjl, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp [keyToBytes32]; omega), List.getElem?_eq_none (by omega)]

theorem keyToBytes32_hmacPRF_tag (F : ShaState → Bytes → ShaState) (ck : BV256) (seed : BitVec 8) :
    keyToBytes32 ((hmacPRF F).tag ck seed) = Ratchet.chainHmac F ck seed :=
  keyToBytes32_bytesToKey32 _ (length_hmacWith F _ [seed])

theorem nextChainKey_of_lt (F : ShaCompress) (ck : BV256) {n : ℕ} (h : n < 2 ^ 32 - 1) :
    ChainKey.nextChainKey F ⟨ck, BitVec.ofNat 32 n⟩ =
      .ok ⟨(hmacPRF F).tag ck Ratchet.chainKeySeed, BitVec.ofNat 32 (n + 1)⟩ := by
  have hne : BitVec.ofNat 32 n ≠ BitVec.allOnes 32 := fun heq => by
    have h1 := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, BitVec.toNat_allOnes] at h1; omega
  have hadd : BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_ofNat])
  unfold ChainKey.nextChainKey; rw [ite_eq_right hne, hadd]; rfl

theorem sendsIn_succ_of_sendsIn (Q : Party) (t : ℕ) (h : Q.sendsIn t = true) :
    Q.sendsIn (t + 1) = false := by cases Q <;> simp [Party.sendsIn] at h ⊢ <;> omega

theorem sendsIn_succ_of_not_sendsIn (Q : Party) (t : ℕ) (h : Q.sendsIn t = false) :
    Q.sendsIn (t + 1) = true := by cases Q <;> simp [Party.sendsIn] at h ⊢ <;> omega

section GhostSend
variable (P : Params PQ PQC) (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

private theorem send_toGhost_eq_gen (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt) (hst_id : st.id = Q)
    (hmir_ep : (if Q.sendsIn (s.mir.epoch Q) then s.mir.epoch Q else s.mir.epoch Q + 1) = st.tcur)
    (x : BV256) (hγ : st.γ = .exp x)
    (v : RatchetSenderState BV256) (hvS : st.vS = some v) (hv_lt : v.lastIndex < 2 ^ 32 - 1)
    (hT : (st.curCkaMsg.map encT).getD dummyKey = (KeyPair.generate P.C x).publicKey)
    (hsends : Q.sendsIn st.tcur = true)
    (m : Plain ℓ) (pqCoins : PQC) (pq' : PQ) (salt : Salt) (pqMsg : Bytes)
    (hspqr : P.spqr.send (s.pq Q) pqCoins = some (pq', salt, pqMsg))
    (hnp : P.spqr.sendPanics (s.pq Q) pqCoins = false)
    (mir' : MirGS ℓ) (hmir'_ep : mir'.epoch Q = st.tcur)
    (honest' : List (Bytes × Fig8C Pt)) (rc : BV256) :
    let addrs := if Q == Party.A && s.unackA then P.addrAB else none
    let pub : LMPP := ⟨s.pn Q, pqMsg, effectiveHkdfSalt32 salt, addrs⟩
    let (st', c) := (lFig8_25k Dh encPt P ℓ encT idOf lam).send st (pub, m) rc
    let s' : SimState PQ Pt ℓ := { s with mir := mir', pq := Function.update s.pq Q pq', honest := honest' }
    P.send (toGhost P s Q st) m.toList pqCoins = (toGhost P s' Q st', toWire c) := by
  dsimp only
  have hnot_succ : st.id.sendsIn (st.tcur + 1) = false := hst_id ▸ sendsIn_succ_of_sendsIn Q st.tcur hsends
  have hgen : ((ChainKey.messageKeys P.C.F ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩).generateKeys P.C.F salt) =
      let k := deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt))
        (keyToBytes32 ((hmacPRF P.C.F).tag v.chainKey Ratchet.messageKeySeed))
      ⟨k.1.1, k.2, k.1.2, BitVec.ofNat 32 v.lastIndex⟩ := by
    unfold ChainKey.messageKeys MessageKeyGenerator.generateKeys; dsimp only
    rw [keyToBytes32_hmacPRF_tag, msgKeys_effSalt P.C.F salt]
  have hcbc : ∀ k iv, aesCbcEncrypt P.C.E k iv m.toList =
      ((cbcPkcs7EncryptOnly P.C.E ℓ).enc (k, iv) m).toList.flatMap blockToBytesLE := fun _ _ => by rcases m with ⟨_, rfl⟩; rfl
  have htag : ∀ mk bs, tagBytes ((hmacScheme P.C.F).tag mk ((macIds (idOfP P Q) (idOfP P Q.other)).toList ++ bs)) =
      computeMac P.C.F (idOfP P Q) (idOfP P Q.other) mk bs := fun mk bs =>
    tagBytes_tag8 (length_computeMac P.C.F (idOfP P Q) (idOfP P Q.other) mk bs)
  have haddr : (if (Q == Party.A && s.unackA) = true then P.sendAddrs Q else none) =
      (if (Q == Party.A && s.unackA) = true then P.addrAB else none) := by cases Q <;> simp [Params.sendAddrs]
  have hver1 : ¬ (BitVec.ofNat 32 currentVersion.toNat : BitVec 32) = 0 := by decide
  have hver2 : ¬ 256 ≤ (BitVec.ofNat 32 currentVersion.toNat : BitVec 32).toNat := by decide
  have hver3 : BitVec.ofNat 8 (BitVec.ofNat 32 currentVersion.toNat : BitVec 32).toNat = currentVersion := by decide
  unfold Params.send SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState
    OutgoingTripleRatchet.encrypt OutgoingTripleRatchet.applyToSessionState
    SessionState.takePqRatchetState SessionState.encryptAddresses SessionState.version
    lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG
    AEADScheme.movePubPartToAD lAead lAeadK lWire libsignalWireAead wireEncode signalWireCodec
    lChainPRG lHeader toWire SignalMessage.new toGhost
  dsimp only
  simp only [hγ, hvS, hnot_succ, Bool.false_eq_true, ↓reduceIte, Mut.exec_bind, Mut.exec_get,
    Mut.exec_modifyGet, Mut.exec_pure, hnp, hspqr, hgen, nextChainKey_of_lt P.C.F v.chainKey hv_lt,
    Mut.exec_liftE_ok, Mut.exec_set, hmir_ep, hmir'_ep, Function.update_self, Option.map_some,
    Prod.mk.eta, haddr, hver1, hver2, hver3, show (if Q == Party.A then P.idA else P.idB) = idOfP P Q from rfl,
    show (if Q.other == Party.A then P.idA else P.idB) = idOfP P Q.other from rfl,
    hcbc, ← hT, Nat.add_sub_cancel, lIds_eq_macIds_of_sendsIn P idOf hid Q st.tcur hsends, htag]

/-- Single-step send correspondence between `P.send` on `toGhost` and `lFig8` in a sending epoch. -/
theorem send_toGhost_eq (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt)
    (hst_id : st.id = Q) (hmir_ep : s.mir.epoch Q = st.tcur)
    (x : BV256) (hγ : st.γ = .exp x)
    (v : RatchetSenderState BV256) (hvS : st.vS = some v) (hv_lt : v.lastIndex < 2 ^ 32 - 1)
    (hT : (st.curCkaMsg.map encT).getD dummyKey = (KeyPair.generate P.C x).publicKey)
    (hsends : Q.sendsIn st.tcur = true)
    (m : Plain ℓ) (pqCoins : PQC) (pq' : PQ) (salt : Salt) (pqMsg : Bytes)
    (hspqr : P.spqr.send (s.pq Q) pqCoins = some (pq', salt, pqMsg))
    (hnp : P.spqr.sendPanics (s.pq Q) pqCoins = false)
    (mir' : MirGS ℓ) (hmir'_ep : mir'.epoch Q = st.tcur)
    (honest' : List (Bytes × Fig8C Pt)) (rc : BV256) :
    let addrs := if Q == Party.A && s.unackA then P.addrAB else none
    let pub : LMPP := ⟨s.pn Q, pqMsg, effectiveHkdfSalt32 salt, addrs⟩
    let (st', c) := (lFig8_25k Dh encPt P ℓ encT idOf lam).send st (pub, m) rc
    let s' : SimState PQ Pt ℓ := { s with mir := mir', pq := Function.update s.pq Q pq', honest := honest' }
    P.send (toGhost P s Q st) m.toList pqCoins = (toGhost P s' Q st', toWire c) :=
  send_toGhost_eq_gen P Dh encPt encT idOf lam hid s Q st hst_id (by simp [hmir_ep, hsends])
    x hγ v hvS hv_lt hT hsends m pqCoins pq' salt pqMsg hspqr hnp mir' hmir'_ep honest' rc

/-- Single-step send correspondence between `P.send` with eager sender state and `lFig8` in a
receiving window. -/
theorem send_withEager_toGhost_eq (hX : X25519RealizesDh P.C Dh encPt encT)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt)
    (hst_id : st.id = Q) (hmir_ep : s.mir.epoch Q = st.tcur)
    (T_other : Pt) (hγ : st.γ = .pub T_other) (hrecv : Q.sendsIn st.tcur = false) (pn : BitVec 32)
    (m : Plain ℓ) (pqCoins : PQC) (pq' : PQ) (salt : Salt) (pqMsg : Bytes)
    (hspqr : P.spqr.send (s.pq Q) pqCoins = some (pq', salt, pqMsg))
    (hnp : P.spqr.sendPanics (s.pq Q) pqCoins = false)
    (mir' : MirGS ℓ) (hmir'_ep : mir'.epoch Q = st.tcur + 1)
    (honest' : List (Bytes × Fig8C Pt)) (rc : BV256) :
    let p := (rootPRNG P.C.F encPt).up st.root (Dh.dh rc T_other)
    let addrs := if Q == Party.A && s.unackA then P.addrAB else none
    let pub : LMPP := ⟨pn, pqMsg, effectiveHkdfSalt32 salt, addrs⟩
    let (st', c) := (lFig8_25k Dh encPt P ℓ encT idOf lam).send st (pub, m) rc
    let s' : SimState PQ Pt ℓ :=
      { s with mir := mir', pq := Function.update s.pq Q pq', pn := Function.update s.pn Q pn, honest := honest' }
    P.send (withEager (toGhost P s Q st) p.1 (some ⟨KeyPair.generate P.C rc, ⟨p.2, 0⟩⟩) pn)
        m.toList pqCoins = (toGhost P s' Q st', toWire c) := by
  dsimp only
  have hsends_succ := sendsIn_succ_of_not_sendsIn Q st.tcur hrecv
  have hst_succ : st.id.sendsIn (st.tcur + 1) = true := hst_id ▸ hsends_succ
  have hlFig8_eq : ∀ pm, (lFig8_25k Dh encPt P ℓ encT idOf lam).send st pm rc =
      (lFig8_25k Dh encPt P ℓ encT idOf lam).send (fig8StepS Dh encPt P.C st rc) pm rc := fun pm => by
    have hnot2 : (fig8StepS Dh encPt P.C st rc).id.sendsIn ((fig8StepS Dh encPt P.C st rc).tcur + 1) = false :=
      sendsIn_succ_of_sendsIn st.id (st.tcur + 1) hst_succ
    unfold lFig8 SM.Construction.scheme SM.Construction.send; dsimp only
    simp only [hst_succ, hnot2, Bool.false_eq_true, ↓reduceIte]; rfl
  have htg := toGhost_fig8StepS P Dh encPt s Q st T_other hγ rc pn
  dsimp only at htg; rw [← htg]
  set st₁ := fig8StepS Dh encPt P.C st rc
  set s₀ : SimState PQ Pt ℓ := { s with pn := Function.update s.pn Q pn }
  have hstep := send_toGhost_eq_gen P Dh encPt encT idOf lam hid s₀ Q st₁ hst_id
    (by simp [s₀, st₁, fig8StepS, hmir_ep, hrecv]) rc (by simp [st₁, fig8StepS, hγ, dhScheme])
    ⟨((rootPRNG P.C.F encPt).up st.root (Dh.dh rc T_other)).2, 0⟩
    (by simp [st₁, fig8StepS, hγ, dhScheme]) (by simp)
    (by simp [st₁, fig8StepS, hγ, dhScheme, keyPair_generate_publicKey hX rc])
    hsends_succ m pqCoins pq' salt pqMsg hspqr hnp mir' hmir'_ep honest' rc
  dsimp only [s₀] at hstep; simp only [Function.update_self] at hstep
  exact hstep.trans (congrArg (fun x => (toGhost P _ Q x.1, toWire x.2)) (hlFig8_eq _).symm)

end GhostSend

/-! ## Receiver-chain synchronization -/

@[expose] def mkSkippedList (skipped : List ℕ) (dict : List (ℕ × BV256)) : List MessageKeyGenerator :=
  skipped.filterMap fun j => (dict.lookup j).map fun mk => ⟨keyToBytes32 mk, BitVec.ofNat 32 (j - 1)⟩

/-- Synchronization invariant between a `GhostChain` and its Fig. 6 `RatchetReceiverState`. -/
structure ChainSync (g : GhostChain) (v : RRecv) : Prop where
  last_eq : g.last = v.lastIndex
  last_lt : v.lastIndex < 2 ^ 32
  nodup_skipped : g.skipped.Nodup
  len_skipped : g.skipped.length ≤ 2000
  mem_skipped : ∀ j ∈ g.skipped, 1 ≤ j ∧ j ≤ v.lastIndex ∧ (v.skippedKeys.lookup j).isSome
  skippedKeys_le : ∀ p ∈ v.skippedKeys, p.1 ≤ v.lastIndex

theorem ChainSync.init (key : Option PublicKey) (t : ℕ) (ck : BV256) :
    ChainSync ⟨key, t, 0, []⟩ ⟨ck, 0, []⟩ :=
  ⟨rfl, by simp, List.nodup_nil, by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem lookup_filter_ne (dict : List (ℕ × BV256)) {i j : ℕ} (hne : j ≠ i) :
    (dict.filter (fun p => p.1 != i)).lookup j = dict.lookup j := by
  induction dict with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, val⟩
    by_cases hkj : (j == k) = true
    · have hjk := beq_iff_eq.1 hkj; subst hjk; simp [List.filter, bne_iff_ne.2 hne, List.lookup]
    · by_cases hki : (k != i) = true <;> simp [List.filter, hki, List.lookup, Bool.eq_false_iff.2 hkj, ih]

private theorem findIdx_mkSkippedList_none_of_not_mem {l : List ℕ} {dict : List (ℕ × BV256)}
    {counter : BitVec 32} (hmem : ∀ j ∈ l, 1 ≤ j ∧ j ≤ 2 ^ 32) (hnot : (counter.toNat + 1) ∉ l) :
    (mkSkippedList l dict).findIdx? (·.counter == counter) = none := by
  rw [List.findIdx?_eq_none_iff]; intro mk hmk
  rcases List.mem_filterMap.1 hmk with ⟨j, hj, hmap⟩
  cases hlk : dict.lookup j with
  | none => simp [hlk] at hmap
  | some _ =>
    rw [hlk] at hmap; injection hmap with heq; subst heq
    apply beq_eq_false_iff_ne.2; intro hce
    rcases hmem j hj with ⟨hj1, hj2⟩
    have hto := congrArg BitVec.toNat hce; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    exact hnot ((show j = counter.toNat + 1 by omega) ▸ hj)

private theorem findIdx_mkSkippedList_of_mem {l : List ℕ} {dict : List (ℕ × BV256)}
    {counter : BitVec 32} {key : BV256} (hnodup : l.Nodup)
    (hmem : ∀ j ∈ l, 1 ≤ j ∧ j ≤ 2 ^ 32 ∧ (dict.lookup j).isSome)
    (hi : (counter.toNat + 1) ∈ l) (hlk : dict.lookup (counter.toNat + 1) = some key) :
    ∃ pos, (mkSkippedList l dict).findIdx? (·.counter == counter) = some pos ∧
      (mkSkippedList l dict)[pos]? = some ⟨keyToBytes32 key, counter⟩ ∧
      (mkSkippedList l dict).eraseIdx pos = mkSkippedList (l.erase (counter.toNat + 1)) dict := by
  induction l with
  | nil => cases hi
  | cons j js ih =>
    rcases List.nodup_cons.1 hnodup with ⟨_, hnd_js⟩
    rcases hmem j (List.mem_cons_self ..) with ⟨hj1, hj2, hlk_j⟩
    rcases Option.isSome_iff_exists.1 hlk_j with ⟨kj, hkj⟩
    have hcons : mkSkippedList (j :: js) dict = ⟨keyToBytes32 kj, BitVec.ofNat 32 (j - 1)⟩ :: mkSkippedList js dict := by
      simp [mkSkippedList, hkj]
    by_cases hji : j = counter.toNat + 1
    · subst hji; rw [hlk] at hkj; injection hkj with hkj_eq; subst hkj_eq
      have hctr : BitVec.ofNat 32 (counter.toNat + 1 - 1) = counter := by simp
      exact ⟨0, by rw [hcons, hctr]; simp [List.findIdx?_cons], by rw [hcons, hctr]; rfl,
        by rw [hcons, List.erase_cons_head]; rfl⟩
    · have hne : (BitVec.ofNat 32 (j - 1) == counter) = false := beq_eq_false_iff_ne.2 fun heq => by
        have hto := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; omega
      rcases ih hnd_js (fun x hx => hmem x (List.mem_cons_of_mem j hx))
        ((List.mem_cons.1 hi).resolve_left (Ne.symm hji)) with ⟨pos, hf, hg, he⟩
      exact ⟨pos + 1, by rw [hcons, List.findIdx?_cons, hne, hf]; rfl, by rw [hcons, List.getElem?_cons_succ, hg],
        by rw [hcons, List.eraseIdx_cons_succ, he, List.erase_cons_tail (by simp [hji])]; simp [mkSkippedList, hkj]⟩

private theorem mkSkippedList_eq_map {l : List ℕ} {dict : List (ℕ × BV256)} (h : ∀ j ∈ l, (dict.lookup j).isSome) :
    mkSkippedList l dict = l.map fun j => ⟨keyToBytes32 ((dict.lookup j).getD 0), BitVec.ofNat 32 (j - 1)⟩ := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    rcases Option.isSome_iff_exists.1 (h j (List.mem_cons_self ..)) with ⟨_, hkj⟩
    unfold mkSkippedList at ih ⊢; simp [List.filterMap, hkj, ih fun x hx => h x (List.mem_cons_of_mem j hx)]

theorem dropLast_eq_take {α : Type} (M : List α) : M.dropLast = M.take (M.length - 1) := by
  induction M with
  | nil => rfl
  | cons a ms ih =>
    cases ms with
    | nil => rfl
    | cons b rest => change a :: (b :: rest).dropLast = a :: (b :: rest).take ((b :: rest).length - 1); rw [ih]

private theorem mkSkippedList_cons_take2000 (F : ShaCompress) (w : BV256) (p : ℕ)
    (sk : List ℕ) (dict : List (ℕ × BV256))
    (hsk : ∀ j ∈ sk, j ≤ p ∧ (dict.lookup j).isSome) (hlen : sk.length ≤ 2000) :
    let keys := ChainKey.messageKeys F ⟨w, BitVec.ofNat 32 p⟩ :: mkSkippedList sk dict
    (if maxMessageKeys < keys.length then keys.dropLast else keys) =
      mkSkippedList (((p + 1) :: sk).take 2000) ((p + 1, ((lChainPRG F p).gen w).2) :: dict) := by
  dsimp only
  have hlen_mk : (mkSkippedList sk dict).length ≤ 2000 := by
    rw [mkSkippedList_eq_map fun j hj => (hsk j hj).2, List.length_map]; exact hlen
  have hstore : ∀ {α : Type} {x : α} {L : List α}, L.length ≤ 2000 →
      (if maxMessageKeys < (x :: L).length then (x :: L).dropLast else x :: L) = (x :: L).take 2000 := fun {α x L} hL => by
    change (if 2000 < (x :: L).length then (x :: L).dropLast else x :: L) = _
    by_cases hlt : 2000 < (x :: L).length
    · rw [ite_eq_left hlt, dropLast_eq_take, show (x :: L).length - 1 = 2000 by simp at hlt ⊢; omega]
    · rw [ite_eq_right hlt, List.take_of_length_le (by omega)]
  rw [hstore hlen_mk]
  have hmem' : ∀ j ∈ (p + 1) :: sk, (List.lookup j ((p + 1, ((lChainPRG F p).gen w).2) :: dict)).isSome := fun j hj => by
    rcases List.mem_cons.1 hj with rfl | hj'
    · simp [List.lookup]
    · simp [List.lookup, beq_eq_false_iff_ne.2 (show j ≠ p + 1 by have := (hsk j hj').1; omega), (hsk j hj').2]
  rw [mkSkippedList_eq_map fun j hj => hmem' j (List.mem_of_mem_take hj), List.map_take, ← mkSkippedList_eq_map hmem']
  congr 1; unfold mkSkippedList ChainKey.messageKeys lChainPRG; dsimp only [List.filterMap, List.lookup]
  rw [beq_self_eq_true, Option.map_some, keyToBytes32_hmacPRF_tag, Nat.add_sub_cancel]
  congr 1; exact List.filterMap_congr fun j hj => by
    simp [List.lookup, beq_eq_false_iff_ne.2 (show j ≠ p + 1 by have := (hsk j hj).1; omega)]

theorem findIdx_set_same_key (cs : List ReceiverChain) (their : PublicKey) (ci : ℕ)
    (hfind : cs.findIdx? (·.senderRatchetKey == their) = some ci)
    (c' : ReceiverChain) (hc' : c'.senderRatchetKey = their) :
    (cs.set ci c').findIdx? (·.senderRatchetKey == their) = some ci := by
  induction cs generalizing ci with
  | nil => simp [List.findIdx?_nil] at hfind
  | cons c cs ih =>
    cases ci with
    | zero => simp [List.set, List.findIdx?_cons, hc']
    | succ k =>
      simp only [List.findIdx?_cons] at hfind
      cases hck : c.senderRatchetKey == their with
      | true => simp [hck] at hfind
      | false =>
        simp only [hck, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfind
        rcases hfind with ⟨k', hk', hsucc⟩; injection hsucc with hk_eq; subst hk_eq
        simp [List.set, List.findIdx?_cons, hck, ih k' hk']

private theorem getElem?_of_findIdx_eq {α β : Type} [BEq β] [LawfulBEq β] (f : α → β)
    (l : List α) (b : β) (ci : ℕ) (hfind : l.findIdx? (fun x => f x == b) = some ci) :
    ∃ x, l[ci]? = some x ∧ f x = b := by
  rcases List.findIdx?_eq_some_iff_getElem.mp hfind with ⟨hlt, hfx, _⟩
  exact ⟨l[ci], List.getElem?_eq_getElem hlt, beq_iff_eq.1 hfx⟩

theorem getElem?_of_findIdx_some (cs : List ReceiverChain) (their : PublicKey) (ci : ℕ)
    (hfind : cs.findIdx? (·.senderRatchetKey == their) = some ci) :
    ∃ c, cs[ci]? = some c ∧ c.senderRatchetKey = their :=
  getElem?_of_findIdx_eq (·.senderRatchetKey) cs their ci hfind

theorem getElem?_of_findIdx_ghost (cs : List GhostChain) (their : PublicKey) (ci : ℕ)
    (hfind : cs.findIdx? (·.key == some their) = some ci) :
    ∃ g, cs[ci]? = some g ∧ g.key = some their :=
  getElem?_of_findIdx_eq (·.key) cs (some their) ci hfind

@[expose] def updChain (s : RatchetState) (ci : ℕ) (their : PublicKey) (c₀ : Option CK)
    (sk : List ℕ) (dict : List (ℕ × BV256)) : RatchetState :=
  { s with receiverChains := s.receiverChains.set ci ⟨their, c₀, mkSkippedList sk dict⟩ }

private theorem updChain_find_get (s : RatchetState) (ci : ℕ) (their : PublicKey)
    (c₀ : Option CK) (sk : List ℕ) (dict : List (ℕ × BV256))
    (hfind : s.findReceiverChainIndex their = some ci) :
    (updChain s ci their c₀ sk dict).findReceiverChainIndex their = some ci ∧
    (updChain s ci their c₀ sk dict).receiverChains[ci]? = some ⟨their, c₀, mkSkippedList sk dict⟩ := by
  rcases getElem?_of_findIdx_some s.receiverChains their ci hfind with ⟨_, hc_init, _⟩
  exact ⟨findIdx_set_same_key s.receiverChains their ci hfind _ rfl,
    by simp [updChain, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc_init).1]⟩

private theorem exec_advanceChain_skipKeys (F : ShaCompress) (s : RatchetState) (ci : ℕ)
    (their : PublicKey) (c₀ : Option CK) (counter : BitVec 32)
    (hfind : s.findReceiverChainIndex their = some ci) (k : ℕ) :
    ∀ (p : ℕ) (w : BV256) (sk : List ℕ) (dict : List (ℕ × BV256)),
      p + k = counter.toNat → (∀ j ∈ sk, 1 ≤ j ∧ j ≤ p ∧ (dict.lookup j).isSome) →
      (∀ q ∈ dict, q.1 ≤ p) → sk.Nodup → sk.length ≤ 2000 →
      let (w₁, dict') := FSAEAD.skipKeys (lChainPRG F) k w p dict
      let sk' := ((List.range k).map (fun d => p + k - d) ++ sk).take 2000
      Mut.exec (RatchetState.advanceChain F their counter k ⟨w, BitVec.ofNat 32 p⟩)
          (updChain s ci their c₀ sk dict) =
        (.ok ⟨w₁, counter⟩, updChain s ci their c₀ sk' dict') ∧
      sk'.Nodup ∧ sk'.length ≤ 2000 ∧
      (∀ j ∈ sk', 1 ≤ j ∧ j ≤ p + k ∧ (dict'.lookup j).isSome) ∧ (∀ q ∈ dict', q.1 ≤ p + k) := by
  induction k with
  | zero =>
    intro p w sk dict hp hsk hdict hnd hlen
    have hctr : BitVec.ofNat 32 p = counter := by simp [show p = counter.toNat by omega]
    simp only [FSAEAD.skipKeys, List.range_zero, List.map_nil, List.nil_append, List.take_of_length_le hlen, hctr]
    exact ⟨rfl, hnd, hlen, fun j hj => by simpa using hsk j hj, fun q hq => by simpa using hdict q hq⟩
  | succ k ih =>
    intro p w sk dict hp hsk hdict hnd hlen
    have hctr_lt := counter.isLt
    have hbv_lt : (BitVec.ofNat 32 p < counter) = true := by simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    rcases updChain_find_get s ci their c₀ sk dict hfind with ⟨hfu, hgu⟩
    have hstore : Mut.exec (RatchetState.storeSkippedKey their (ChainKey.messageKeys F ⟨w, BitVec.ofNat 32 p⟩))
        (updChain s ci their c₀ sk dict) =
        (.ok (), updChain s ci their c₀ (((p + 1) :: sk).take 2000) ((p + 1, ((lChainPRG F p).gen w).2) :: dict)) := by
      unfold RatchetState.storeSkippedKey; simp only [Mut.exec_bind, Mut.exec_get, hfu, hgu, Mut.exec_set]
      rw [mkSkippedList_cons_take2000 F w p sk dict (fun j hj => ⟨(hsk j hj).2.1, (hsk j hj).2.2⟩) hlen]
      simp [updChain, List.set_set]
    have hnext : ChainKey.nextChainKey F ⟨w, BitVec.ofNat 32 p⟩ =
        .ok ⟨((lChainPRG F p).gen w).1, BitVec.ofNat 32 (p + 1)⟩ := nextChainKey_of_lt F w (by omega)
    set sk₁ := ((p + 1) :: sk).take 2000; set dict₁ := (p + 1, ((lChainPRG F p).gen w).2) :: dict
    have hsk₁ : ∀ j ∈ sk₁, 1 ≤ j ∧ j ≤ p + 1 ∧ (dict₁.lookup j).isSome := fun j hj => by
      rcases List.mem_cons.1 (List.mem_of_mem_take hj) with rfl | hj'
      · exact ⟨by omega, le_rfl, by simp [dict₁, List.lookup]⟩
      · rcases hsk j hj' with ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, by simp [dict₁, List.lookup, beq_eq_false_iff_ne.2 (show j ≠ p + 1 by omega), h3]⟩
    have hdict₁ : ∀ q ∈ dict₁, q.1 ≤ p + 1 := fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact le_rfl
      · exact Nat.le_trans (hdict q hq') (Nat.le_succ p)
    have hih := ih (p + 1) ((lChainPRG F p).gen w).1 sk₁ dict₁ (by omega) hsk₁ hdict₁
      ((List.take_sublist 2000 _).nodup (List.nodup_cons.2 ⟨fun hm => by have := (hsk (p + 1) hm).2.1; omega, hnd⟩))
      (List.length_take_le 2000 _)
    have hsk_eq : ((List.range k).map (fun d => (p + 1) + k - d) ++ sk₁).take 2000 =
        ((List.range (k + 1)).map (fun d => p + (k + 1) - d) ++ sk).take 2000 := by
      rw [show ∀ (A B : List ℕ), (A ++ B.take 2000).take 2000 = (A ++ B).take 2000 by
        intro A B; simp [List.take_append, List.take_take, Nat.sub_le],
        List.range_succ, List.map_append, List.append_assoc]
      congr 1; congr 1
      · exact List.map_congr_left fun d _ => by omega
      · simp; omega
    rw [hsk_eq, show p + 1 + k = p + (k + 1) by omega] at hih
    dsimp only [FSAEAD.skipKeys] at hih ⊢; rcases hih with ⟨hexec, hrest⟩
    exact ⟨by unfold RatchetState.advanceChain; simp only [hbv_lt, ↓reduceIte, Mut.exec_bind, hstore, hnext, Mut.exec_liftE_ok]; exact hexec, hrest⟩

theorem nextChainKey_counter_of_lt (F : ShaCompress) (ck : BV256) (counter : BitVec 32)
    (h : counter.toNat + 1 < 2 ^ 32) :
    ChainKey.nextChainKey F ⟨ck, counter⟩ =
      .ok ⟨((lChainPRG F counter.toNat).gen ck).1, BitVec.ofNat 32 (counter.toNat + 1)⟩ := by
  simpa [lChainPRG] using nextChainKey_of_lt F ck (show counter.toNat < 2 ^ 32 - 1 by omega)

theorem nextChainKey_counter_of_ge (F : ShaCompress) (ck : BV256) (counter : BitVec 32)
    (h : 2 ^ 32 ≤ counter.toNat + 1) : ∃ e, ChainKey.nextChainKey F ⟨ck, counter⟩ = .error e := by
  have hlt := counter.isLt
  have heq : counter = BitVec.allOnes 32 := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_allOnes]; omega)
  unfold ChainKey.nextChainKey; rw [ite_eq_left heq]; exact ⟨_, rfl⟩

theorem updChain_eq_self (s : RatchetState) (ci : ℕ) (their : PublicKey)
    (c₀ : Option CK) (sk : List ℕ) (dict : List (ℕ × BV256))
    (hget : s.receiverChains[ci]? = some ⟨their, c₀, mkSkippedList sk dict⟩) :
    updChain s ci their c₀ sk dict = s := by
  unfold updChain
  have hset : s.receiverChains.set ci ⟨their, c₀, mkSkippedList sk dict⟩ = s.receiverChains := by
    apply List.ext_getElem (by simp); intro j _ hj₂
    by_cases hj : ci = j
    · subst hj; rw [List.getElem_set_self]; exact Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hj₂))
    · rw [List.getElem_set_ne hj]
  cases s; simp [hset]

private theorem exec_consumeMessageKey_rejects (F : ShaCompress) (s : RatchetState) (ci : ℕ)
    (their : PublicKey) (counter : BitVec 32) (msgType : MessageType)
    (hfind : s.findReceiverChainIndex their = some ci) (hmax : s.maxForwardJumps = 25000)
    {g : GhostChain} {v : RRecv} (hsync : ChainSync g v) (hrej : g.rejects (counter.toNat + 1) = true) :
    let ck : CK := ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩
    ∃ e s_out, Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType)
        (updChain s ci their (some ck) g.skipped v.skippedKeys) = (.error e, s_out) := by
  dsimp only; set ck : CK := ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩
  rcases updChain_find_get s ci their (some ck) g.skipped v.skippedKeys hfind with ⟨hfu, hgu⟩
  have hle_eq := hsync.last_eq; have hlt := hsync.last_lt; have hct := counter.isLt
  by_cases hle : counter.toNat + 1 ≤ g.last
  · have hbv : (counter < BitVec.ofNat 32 v.lastIndex) = true := by simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    have hfm := findIdx_mkSkippedList_none_of_not_mem (dict := v.skippedKeys)
      (fun j hj => ⟨(hsync.mem_skipped j hj).1, by have := (hsync.mem_skipped j hj).2.1; omega⟩)
      (by simpa [GhostChain.rejects, hle] using hrej)
    unfold RatchetState.consumeMessageKey RatchetState.takeSkippedKey
    simp [ck, hbv, Mut.exec_bind, Mut.exec_get, hfu, hgu, hfm, Mut.exec_pure, Mut.exec_throw]
  · have hbv : (counter < BitVec.ofNat 32 v.lastIndex) = false := by simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    have hjp : (counter - BitVec.ofNat 32 v.lastIndex).toNat = counter.toNat - v.lastIndex := by
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hmu : (updChain s ci their (some ck) g.skipped v.skippedKeys).maxForwardJumps = 25000 := hmax
    by_cases hj : 25000 < counter.toNat - v.lastIndex
    · unfold RatchetState.consumeMessageKey; simp [ck, hbv, hjp, Mut.exec_bind, Mut.exec_get, hmu, hj, Mut.exec_throw]
    · have hge : 2 ^ 32 ≤ counter.toNat + 1 := by
        unfold GhostChain.rejects at hrej; rw [ite_eq_right hle, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrej; omega
      rcases exec_advanceChain_skipKeys F s ci their (some ck) counter hfind (counter.toNat - v.lastIndex)
        v.lastIndex v.chainKey g.skipped v.skippedKeys (by omega) hsync.mem_skipped hsync.skippedKeys_le
        hsync.nodup_skipped hsync.len_skipped with ⟨hadv, _⟩
      rcases nextChainKey_counter_of_ge F
        (FSAEAD.skipKeys (lChainPRG F) (counter.toNat - v.lastIndex) v.chainKey v.lastIndex v.skippedKeys).1
        counter hge with ⟨_, hne⟩
      unfold RatchetState.consumeMessageKey
      simp [ck, hbv, hjp, Mut.exec_bind, Mut.exec_get, hmu, hj, hadv, hne, Mut.exec_liftE_error]

theorem exec_consumeMessageKey_accepts (F : ShaCompress) (s : RatchetState) (ci : ℕ)
    (their : PublicKey) (counter : BitVec 32) (msgType : MessageType)
    (hfind : s.findReceiverChainIndex their = some ci) (hmax : s.maxForwardJumps = 25000)
    {g : GhostChain} {v : RRecv} (hsync : ChainSync g v) (hacc : g.rejects (counter.toNat + 1) = false) :
    let i := counter.toNat + 1
    let ck : CK := ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩
    ∃ (key : BV256) (v' : RRecv),
      Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType)
        (updChain s ci their (some ck) g.skipped v.skippedKeys) =
        (.ok ⟨keyToBytes32 key, counter⟩,
          updChain s ci their (some ⟨v'.chainKey, BitVec.ofNat 32 v'.lastIndex⟩)
            (g.accept i).skipped v'.skippedKeys) ∧
      ChainSync (g.accept i) v' ∧
      ∀ {α M E : Type} (ae : AEADScheme BV256 (ℕ × α) M E) (a : α) (e : E),
        (FSAEAD.fromAEADPRG ae (lChainPRG F) 25000).receive v a (i, e) =
          (ae.dec key (i, a) e).map (fun m => (v', i, m)) := by
  dsimp only; set ck : CK := ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩
  rcases updChain_find_get s ci their (some ck) g.skipped v.skippedKeys hfind with ⟨hfu, hgu⟩
  have hle_eq := hsync.last_eq; have hlt := hsync.last_lt; have hct := counter.isLt
  by_cases hle : counter.toNat + 1 ≤ g.last
  · have hbv : (counter < BitVec.ofNat 32 v.lastIndex) = true := by simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    have hmem : counter.toNat + 1 ∈ g.skipped := by simpa [GhostChain.rejects, hle] using hacc
    rcases Option.isSome_iff_exists.1 (hsync.mem_skipped _ hmem).2.2 with ⟨key, hlk⟩
    rcases findIdx_mkSkippedList_of_mem hsync.nodup_skipped
      (fun j hj => ⟨(hsync.mem_skipped j hj).1, by have := (hsync.mem_skipped j hj).2.1; omega, (hsync.mem_skipped j hj).2.2⟩)
      hmem hlk with ⟨pos, hpf, hpg, hpe⟩
    set v' : RRecv := { v with skippedKeys := v.skippedKeys.filter (·.1 != counter.toNat + 1) }
    have hne : counter.toNat + 1 ∉ g.skipped.erase (counter.toNat + 1) :=
      (List.Nodup.mem_erase_iff hsync.nodup_skipped).not.2 (·.1 rfl)
    have hlt_f : ¬ g.last < counter.toNat + 1 := by omega
    have herase : (mkSkippedList g.skipped v.skippedKeys).eraseIdx pos =
        mkSkippedList (g.accept (counter.toNat + 1)).skipped v'.skippedKeys := by
      rw [hpe, show (g.accept (counter.toNat + 1)).skipped = g.skipped.erase (counter.toNat + 1) by simp [GhostChain.accept, hlt_f]]
      symm; exact List.filterMap_congr fun j hj => by
        rw [lookup_filter_ne v.skippedKeys fun (h : j = counter.toNat + 1) => hne (h ▸ hj)]
    refine ⟨key, v', ?_,
      ⟨by simp [GhostChain.accept, hle_eq, show ¬ v.lastIndex < counter.toNat + 1 by omega, v'], hlt,
       by simp [GhostChain.accept, hlt_f, hsync.nodup_skipped.erase],
       by simp only [GhostChain.accept, hlt_f, ↓reduceIte]; exact Nat.le_trans (List.length_erase_le ..) hsync.len_skipped,
       fun j hj => by
         simp only [GhostChain.accept, hlt_f, ↓reduceIte] at hj
         rcases hsync.mem_skipped j (List.mem_of_mem_erase hj) with ⟨h1, h2, h3⟩
         exact ⟨h1, h2, by dsimp only [v']; rwa [lookup_filter_ne v.skippedKeys fun (h : j = counter.toNat + 1) => hne (h ▸ hj)]⟩,
       fun p hp => hsync.skippedKeys_le p (List.mem_of_mem_filter hp)⟩,
      fun ae a e => by simp [FSAEAD.fromAEADPRG, hlk, v']⟩
    unfold RatchetState.consumeMessageKey RatchetState.takeSkippedKey
    simp only [ck, hbv, ↓reduceIte, Mut.exec_bind, Mut.exec_get, hfu, hgu, hpf, hpg, Mut.exec_set, Mut.exec_pure, herase, v']
    simp [updChain, List.set_set]
  · have hgt : g.last < counter.toNat + 1 := by omega
    have hbv : (counter < BitVec.ofNat 32 v.lastIndex) = false := by simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    have hjp : (counter - BitVec.ofNat 32 v.lastIndex).toNat = counter.toNat - v.lastIndex := by
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hmu : (updChain s ci their (some ck) g.skipped v.skippedKeys).maxForwardJumps = 25000 := hmax
    have ⟨hj_le, hi_lt⟩ : ¬ 25000 < counter.toNat - v.lastIndex ∧ counter.toNat + 1 < 2 ^ 32 := by
      unfold GhostChain.rejects at hacc
      rw [ite_eq_right hle, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hacc; omega
    have hpk : v.lastIndex + (counter.toNat - v.lastIndex) = counter.toNat := by omega
    rcases exec_advanceChain_skipKeys F s ci their (some ck) counter hfind (counter.toNat - v.lastIndex)
      v.lastIndex v.chainKey g.skipped v.skippedKeys hpk hsync.mem_skipped hsync.skippedKeys_le
      hsync.nodup_skipped hsync.len_skipped with ⟨hadv, hnd', hlen', hsk', hdict'⟩
    have hacc_sk : (g.accept (counter.toNat + 1)).skipped =
        ((List.range (counter.toNat - v.lastIndex)).map (fun d => v.lastIndex + (counter.toNat - v.lastIndex) - d) ++ g.skipped).take 2000 := by
      simp [GhostChain.accept, hgt, hle_eq, hpk, show v.lastIndex ≤ counter.toNat by omega]
    rw [← hacc_sk] at hadv hnd' hlen' hsk'
    set step := FSAEAD.skipKeys (lChainPRG F) (counter.toNat - v.lastIndex) v.chainKey v.lastIndex v.skippedKeys
    set gen := (lChainPRG F counter.toNat).gen step.1
    set v' : RRecv := ⟨gen.1, counter.toNat + 1, step.2⟩
    rcases updChain_find_get s ci their (some ck) (g.accept (counter.toNat + 1)).skipped step.2 hfind with ⟨hfu2, hgu2⟩
    have hset : Mut.exec (RatchetState.setReceiverChainKey their ⟨gen.1, BitVec.ofNat 32 (counter.toNat + 1)⟩)
        (updChain s ci their (some ck) (g.accept (counter.toNat + 1)).skipped step.2) =
        (.ok (), updChain s ci their (some ⟨gen.1, BitVec.ofNat 32 (counter.toNat + 1)⟩)
          (g.accept (counter.toNat + 1)).skipped step.2) := by
      unfold RatchetState.setReceiverChainKey
      simp only [Mut.exec_bind, Mut.exec_get, hfu2, hgu2, Mut.exec_set]; simp [updChain, List.set_set]
    have hmk : ChainKey.messageKeys F ⟨step.1, counter⟩ = ⟨keyToBytes32 gen.2, counter⟩ := by
      unfold ChainKey.messageKeys; dsimp only [gen, lChainPRG]; rw [keyToBytes32_hmacPRF_tag]
    have hlk_none : v.skippedKeys.lookup (counter.toNat + 1) = none := by
      have h0 : ∀ d : List (ℕ × BV256), (∀ q ∈ d, q.1 ≤ v.lastIndex) → d.lookup (counter.toNat + 1) = none := by
        intro d hd; induction d with
        | nil => rfl
        | cons q qs ih =>
          simp [List.lookup, beq_eq_false_iff_ne.2 (show counter.toNat + 1 ≠ q.1 by have := hd q (List.mem_cons_self ..); omega),
            ih fun p hp => hd p (List.mem_cons_of_mem q hp)]
      exact h0 v.skippedKeys hsync.skippedKeys_le
    refine ⟨gen.2, v', ?_, ⟨by simp [GhostChain.accept, hgt, v'], hi_lt, hnd', hlen',
        fun j hj => by rcases hsk' j hj with ⟨h1, h2, h3⟩; dsimp only [v']; exact ⟨h1, by omega, h3⟩,
        fun q hq => by have := hdict' q hq; dsimp only [v']; omega⟩, ?_⟩
    · unfold RatchetState.consumeMessageKey
      simp only [ck, hbv, Bool.false_eq_true, ↓reduceIte, hjp, Mut.exec_bind, Mut.exec_get,
        hmu, hj_le, hadv, nextChainKey_counter_of_lt F step.1 counter hi_lt, Mut.exec_liftE_ok, hset, Mut.exec_pure, hmk, v', step, gen]
    · intro α M E ae a e; unfold FSAEAD.fromAEADPRG; dsimp only
      rw [hlk_none, ite_eq_right (by omega), show counter.toNat + 1 - v.lastIndex - 1 = counter.toNat - v.lastIndex by omega, Nat.add_sub_cancel]

private theorem version_toNat_ne_iff (v : BitVec 8) :
    (BitVec.ofNat 32 currentVersion.toNat : BitVec 32).toNat ≠ v.toNat ↔ v ≠ currentVersion := by
  rw [show (BitVec.ofNat 32 currentVersion.toNat : BitVec 32).toNat = currentVersion.toNat by decide]
  exact ⟨fun h heq => h (congrArg BitVec.toNat heq).symm, fun h heq => h (BitVec.eq_of_toNat_eq heq.symm)⟩

theorem lAead_pubMsg_dec_eq (P : Params PQ PQC) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (Q : Party) (t : ℕ) (T? : Option Pt) (hrecv : Q.sendsIn t = false)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hver : h.messageVersion = currentVersion) (hkey : (T?.map encT).getD dummyKey = h.senderRatchetKey)
    (key : BV256) (salt : Salt) :
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8))
    let i := h.counter.toNat + 1
    let pub : LMPP := ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩
    let msg : SignalMessage := ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
    let mk := (MessageKeyGenerator.mk (keyToBytes32 key) h.counter).generateKeys P.C.F salt
    let macOk := SignalMessage.verifyMac P.C.F msg (idOfP P Q.other) (idOfP P Q) mk.macKey
    (lAeadM P ℓ encT idOf).dec key (i, (t, T?)) ((ser, tag), effectiveHkdfSalt32 salt) =
      if macOk = true then (aesCbcDecrypt P.C.D mk.cipherKey mk.iv body).map (fun m_raw => (pub, padOrTruncatePlain ℓ m_raw))
      else none := by
  dsimp only
  set ser := w.take (w.length - 8); set tag := bytesToWord64LE (w.drop (w.length - 8))
  set pub : LMPP := ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩
  set mk := (MessageKeyGenerator.mk (keyToBytes32 key) h.counter).generateKeys P.C.F salt
  have hmac_eq : ((hmacScheme P.C.F).tag mk.macKey ((lIds idOf t).toList ++ ser) == tag) =
      SignalMessage.verifyMac P.C.F
        ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
        (idOfP P Q.other) (idOfP P Q) mk.macKey := by
    unfold SignalMessage.verifyMac; dsimp only
    rw [show macLength = 8 from rfl, lIds_eq_macIds_of_not_sendsIn P idOf hid Q t hrecv]
    exact (computeMac_beq_eq_hmacScheme_beq P.C.F (idOfP P Q.other) (idOfP P Q) mk.macKey ser
      (w.drop (w.length - 8)) (by simp [List.length_drop]; omega)).symm
  have hhdr : lHeader encT (h.counter.toNat + 1) (t, T?) pub = h := by
    dsimp only [pub, lHeader]; cases h; simp at hver hkey ⊢; exact ⟨hver.symm, hkey⟩
  have hmk_mac : (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt)) (keyToBytes32 key)).2 = mk.macKey := by rw [← msgKeys_effSalt]; rfl
  have hmk_cip : (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt)) (keyToBytes32 key)).1.1 = mk.cipherKey := by rw [← msgKeys_effSalt]; rfl
  have hmk_iv : (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt)) (keyToBytes32 key)).1.2 = mk.iv := by rw [← msgKeys_effSalt]; rfl
  unfold AEADScheme.movePubPartToAD lPubOf lAead lAeadK lWire libsignalWireAead libsignalReceiveWire aesCbcDecrypt
  simp only [ser, tag, pub, hparse, Option.map_some, ne_eq, not_true_eq_false, ↓reduceIte,
    hmk_mac, hmk_cip, hmk_iv, hmac_eq, show addressCheckPasses none none = true from rfl]
  by_cases hmac : SignalMessage.verifyMac P.C.F
      ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
      (idOfP P Q.other) (idOfP P Q) mk.macKey = true
  · simp only [hmac, ↓reduceIte]
    cases cbcDecRaw P.C.D mk.cipherKey mk.iv body with
    | none => rfl
    | some _ => dsimp only; rw [ite_eq_left hhdr.symm]; rfl
  · simp [hmac]

theorem findIdx_toRecvChain_gen (st : Fig8St Pt) (cs : List GhostChain) (their : PublicKey)
    (h : ∀ g ∈ cs, g.key = none → their ≠ dummyKey) :
    (cs.map (toRecvChain st)).findIdx? (·.senderRatchetKey == their) = cs.findIdx? (·.key == some their) := by
  induction cs with
  | nil => rfl
  | cons g cs ih =>
    have hg : ((toRecvChain st g).senderRatchetKey == their) = (g.key == some their) := by
      rw [show (toRecvChain st g).senderRatchetKey = g.key.getD dummyKey by unfold toRecvChain; cases st.vR g.epoch <;> rfl]
      cases hgk : g.key with
      | none => simp [Option.getD, beq_eq_false_iff_ne.2 (h g (List.mem_cons_self ..) hgk).symm]
      | some _ => simp [Option.getD]
    simp only [List.map, List.findIdx?_cons, hg, ih fun x hx => h x (List.mem_cons_of_mem g hx)]

@[local simp] theorem accept_epoch (g : GhostChain) (i : ℕ) : (g.accept i).epoch = g.epoch := by
  unfold GhostChain.accept; split <;> rfl

@[local simp] theorem accept_key (g : GhostChain) (i : ℕ) : (g.accept i).key = g.key := by
  unfold GhostChain.accept; split <;> rfl

theorem map_epoch_set_accept (cs : List GhostChain) (ci : ℕ) (g : GhostChain) (i : ℕ)
    (hget : cs[ci]? = some g) : ((cs.set ci (g.accept i)).map (·.epoch)) = cs.map (·.epoch) := by
  rw [List.map_set, accept_epoch]; apply List.ext_getElem (by simp); intro j _ hj₂
  by_cases hj : ci = j
  · subst hj; rw [List.getElem_set_self, List.getElem_map]
    rw [Option.some.inj ((List.getElem?_eq_getElem (by simpa using hj₂)).symm.trans hget)]
  · rw [List.getElem_set_ne hj]

theorem tryDecryptFromRecord_of_stepChain_error (P : Params PQ PQC) (Q : Party)
    (msg : SignalMessage) (rc : BV256) (rec : SessionState PQ)
    (hrec_rem : rec.remoteIdentity = some (idOfP P Q.other))
    (e : SignalProtocolError) (r_out : RatchetState)
    (hstep : Mut.exec
      (do let ck ← RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc
          RatchetState.consumeMessageKey P.C.F msg.senderRatchetKey ck msg.counter .whisper)
      { rootKey := rec.rootKey, senderChain := rec.senderChain, receiverChains := rec.receiverChains,
        previousCounter := rec.previousCounter, maxForwardJumps := 25000 } = (.error e, r_out)) :
    ∃ e', SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs Q) msg .whisper rc rec = (.error e', rec) := by
  unfold SessionState.tryDecryptFromRecord
  by_cases hver : rec.version.toNat ≠ msg.messageVersion.toNat
  · rw [ite_eq_left hver]; exact ⟨_, rfl⟩
  · rw [ite_eq_right hver]
    unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState TripleRatchet.decrypt TripleRatchet.onRatchet zoom
    cases h_ens : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc)
        ⟨rec.rootKey, rec.senderChain, rec.receiverChains, rec.previousCounter, 25000⟩ with
    | mk r_ens s_ens =>
      rw [Mut.exec_bind, h_ens] at hstep
      cases r_ens with
      | error _ =>
        simp [Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set, hrec_rem,
          Mut.exec_pure, show maxForwardJumps = 25000 from rfl, h_ens, Mut.exec_liftE_error]
      | ok _ =>
        dsimp only at hstep
        simp [Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set, hrec_rem,
          Mut.exec_pure, show maxForwardJumps = 25000 from rfl, h_ens, hstep, Mut.exec_liftE_ok, Mut.exec_liftE_error]

@[local simp]
private theorem Mut_exec_map {σ α β : Type} (f : α → β) (m : Mut σ α) (s : σ) :
    Mut.exec (f <$> m) s = match Mut.exec m s with | (.ok a, s') => (.ok (f a), s') | (.error e, s') => (.error e, s') := by
  change Mut.exec (m >>= fun a => pure (f a)) s = _; rw [Mut.exec_bind]
  cases Mut.exec m s with | mk r _ => cases r <;> rfl

private theorem tryDecryptFromRecord_of_stepChain_ok (P : Params PQ PQC) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (Q : Party) (t : ℕ) (T? : Option Pt) (hrecv : Q.sendsIn t = false)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (hkey : (T?.map encT).getD dummyKey = h.senderRatchetKey) (rec : SessionState PQ)
    (hrec_ver : rec.sessionVersion = BitVec.ofNat 32 currentVersion.toNat)
    (hrec_loc : rec.localIdentity = idOfP P Q) (hrec_rem : rec.remoteIdentity = some (idOfP P Q.other))
    (pq' : PQ) (salt : Salt) (hspqr : P.spqr.recv rec.pqRatchetState h.pqRatchet = .ok (pq', salt))
    (hnpR : P.spqr.recvPanics rec.pqRatchetState h.pqRatchet = false)
    (rc key : BV256) (r_out : RatchetState)
    (hstep : Mut.exec
      (do let ck ← RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc
          RatchetState.consumeMessageKey P.C.F h.senderRatchetKey ck h.counter .whisper)
      { rootKey := rec.rootKey, senderChain := rec.senderChain, receiverChains := rec.receiverChains,
        previousCounter := rec.previousCounter, maxForwardJumps := 25000 } = (.ok ⟨keyToBytes32 key, h.counter⟩, r_out)) :
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8)); let i := h.counter.toNat + 1
    let msg : SignalMessage := ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
    match (lAeadM P ℓ encT idOf).dec key (i, (t, T?)) ((ser, tag), effectiveHkdfSalt32 salt) with
    | none => ∃ e', SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs Q) msg .whisper rc rec = (.error e', rec)
    | some (pub, m) =>
      pub = ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩ ∧
      ∃ m_raw : Bytes, m = padOrTruncatePlain ℓ m_raw ∧
        SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs Q) msg .whisper rc rec =
          (.ok m_raw,
            { sessionVersion := rec.sessionVersion, localIdentity := rec.localIdentity,
              remoteIdentity := rec.remoteIdentity, rootKey := r_out.rootKey, previousCounter := r_out.previousCounter,
              senderChain := r_out.senderChain, receiverChains := r_out.receiverChains,
              pendingPreKey := false, pqRatchetState := pq' }) := by
  dsimp only
  set msg : SignalMessage := ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
  have hver_rec : rec.version = BitVec.ofNat 32 currentVersion.toNat := by
    unfold SessionState.version; rw [hrec_ver, ite_eq_right (by decide)]
  by_cases hver : h.messageVersion = currentVersion
  · have hver_not : ¬ rec.version.toNat ≠ msg.messageVersion.toNat := by
      rw [hver_rec]; exact (version_toNat_ne_iff h.messageVersion).not.2 (not_not.2 hver)
    have hdec := lAead_pubMsg_dec_eq (ℓ := ℓ) P encT idOf hid Q t T? hrecv w hw_len h body hparse hver hkey key salt
    dsimp only at hdec; rw [hdec]
    set mk := (MessageKeyGenerator.mk (keyToBytes32 key) h.counter).generateKeys P.C.F salt
    set macOk := SignalMessage.verifyMac P.C.F msg (idOfP P Q.other) (idOfP P Q) mk.macKey
    have hmac_addrs : SignalMessage.verifyMacWithAddresses P.C.F msg (P.expectedAddrs Q) (idOfP P Q.other) rec.localIdentity mk.macKey = macOk := by
      unfold SignalMessage.verifyMacWithAddresses; rw [hrec_loc]
      change (macOk && addressCheckPasses h.addresses (P.expectedAddrs Q)) = macOk; rw [haddrs, Bool.and_true]
    unfold SessionState.tryDecryptFromRecord; rw [ite_eq_right hver_not]
    unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState TripleRatchet.decrypt TripleRatchet.onRatchet zoom
    cases h_ens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc)
        ⟨rec.rootKey, rec.senderChain, rec.receiverChains, rec.previousCounter, 25000⟩ with
    | mk r_ens _ =>
      rw [Mut.exec_bind, h_ens] at hstep
      cases r_ens with
      | error _ => cases hstep
      | ok _ =>
        dsimp only at hstep; dsimp only [msg, mk] at hmac_addrs
        simp only [msg, Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set,
          Mut.exec_liftE_ok, hrec_rem, Mut.exec_pure, show maxForwardJumps = 25000 from rfl,
          h_ens, hstep, hnpR, Bool.false_eq_true, ↓reduceIte, hspqr, hmac_addrs]
        by_cases hmac : macOk = true
        · simp only [hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hcbc : aesCbcDecrypt P.C.D mk.cipherKey mk.iv body with
          | none => dsimp only [mk] at hcbc; simp [hcbc, Mut.exec_throw, Mut.exec_liftE_error]
          | some _ =>
            dsimp only [mk] at hcbc
            simp [hcbc, Mut.exec_modify, Mut.exec_pure, Mut.exec_liftE_ok,
              TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage, hrec_rem]
        · simp [Bool.eq_false_iff.2 hmac, Mut.exec_throw, Mut.exec_liftE_error]
  · have hver_ne : rec.version.toNat ≠ msg.messageVersion.toNat := by
      rw [hver_rec]; exact (version_toNat_ne_iff h.messageVersion).2 hver
    have hdec_none : (lAeadM P ℓ encT idOf).dec key (h.counter.toNat + 1, (t, T?))
        ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt) = none := by
      have hne : h ≠ lHeader encT (h.counter.toNat + 1) (t, T?) ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩ :=
        fun heq => hver (congrArg SignalHeader.messageVersion heq)
      unfold AEADScheme.movePubPartToAD lPubOf lAead lAeadK lWire libsignalWireAead libsignalReceiveWire
      simp only [hparse, Option.map_some, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hmac : ((hmacScheme P.C.F).tag (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt)) (keyToBytes32 key)).2
          ((lIds idOf t).toList ++ w.take (w.length - 8)) == bytesToWord64LE (w.drop (w.length - 8))) = true
      · simp only [hmac, ↓reduceIte]
        cases cbcDecRaw P.C.D (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt)) (keyToBytes32 key)).1.1
          (deriveMessageKeys P.C.F (some (effectiveHkdfSalt32 salt)) (keyToBytes32 key)).1.2 body <;> simp [addressCheckPasses, hne]
      · simp [hmac]
    rw [hdec_none]; unfold SessionState.tryDecryptFromRecord; rw [ite_eq_left hver_ne]; exact ⟨_, rfl⟩

/-- Single-step receive correspondence on a known receiver chain. -/
theorem receive_knownChain_withEager_toGhost_eq (P : Params PQ PQC)
    (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt) (hst_id : st.id = Q)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (pq' : PQ) (salt : Salt) (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hnpR : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false)
    (ci : ℕ) (hfind_g : (s.chains Q).findIdx? (·.key == some h.senderRatchetKey) = some ci)
    (hdummy : ∀ g ∈ s.chains Q, g.key = none → h.senderRatchetKey ≠ dummyKey)
    (g : GhostChain) (hg_get : (s.chains Q)[ci]? = some g)
    (hg_ep : g.epoch ≤ st.tcur) (hrecv : Q.sendsIn g.epoch = false)
    (v : RRecv) (hvR : st.vR g.epoch = some v) (hsync : ChainSync g v)
    (T? : Option Pt) (hT : (T?.map encT).getD dummyKey = h.senderRatchetKey)
    (hdistinct : ∀ j < (s.chains Q).length, j ≠ ci → ∀ g_j, (s.chains Q)[j]? = some g_j → g_j.epoch ≠ g.epoch)
    (mir' : MirGS ℓ) (hmir' : mir'.epoch Q = s.mir.epoch Q)
    (rk : LibsignalSession.RootKey) (sc : Option SenderChain) (pn : BitVec 32) (rc : BV256) :
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8)); let i := h.counter.toNat + 1
    let c : Fig8C Pt := ((g.epoch, T?), i, (ser, tag), effectiveHkdfSalt32 salt)
    let g_in := withEager (toGhost P s Q st) rk sc pn
    (g.rejects i = true → P.receive g_in w rc = none) ∧
    (g.rejects i = false →
      match (lFig8_25k Dh encPt P ℓ encT idOf lam).receive st c with
      | none => P.receive g_in w rc = none
      | some (st', t', i', (pub, m)) =>
        t' = g.epoch ∧ i' = i ∧
        pub = ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩ ∧
        (∃ v', st' = { st with vR := Function.update st.vR g.epoch (some v') } ∧ ChainSync (g.accept i) v') ∧
        ∃ m_raw : Bytes, m = padOrTruncatePlain ℓ m_raw ∧
          let s' : SimState PQ Pt ℓ := { s with
            mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A,
            chains := Function.update s.chains Q ((s.chains Q).set ci (g.accept i)) }
          P.receive g_in w rc = some (withEager (toGhost P s' Q st') rk sc pn, g.epoch, i, m_raw)) := by
  dsimp only
  set ser := w.take (w.length - 8); set tag := bytesToWord64LE (w.drop (w.length - 8))
  set i := h.counter.toNat + 1; set c : Fig8C Pt := ((g.epoch, T?), i, (ser, tag), effectiveHkdfSalt32 salt)
  set g_in := withEager (toGhost P s Q st) rk sc pn
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  rcases getElem?_of_findIdx_ghost (s.chains Q) h.senderRatchetKey ci hfind_g with ⟨g₀, hg₀_get, hg₀_key⟩
  have hg_eq : g₀ = g := Option.some.inj (hg₀_get.symm.trans hg_get); subst hg_eq
  set ck : CK := ⟨v.chainKey, BitVec.ofNat 32 v.lastIndex⟩
  set r_in : RatchetState := ⟨rk, sc, (s.chains Q).map (toRecvChain st), pn, 25000⟩
  have hfind_r : r_in.findReceiverChainIndex h.senderRatchetKey = some ci := by
    unfold RatchetState.findReceiverChainIndex; dsimp only [r_in]
    rw [findIdx_toRecvChain_gen st (s.chains Q) h.senderRatchetKey hdummy, hfind_g]
  have hupd_self := updChain_eq_self r_in ci h.senderRatchetKey (some ck) g₀.skipped v.skippedKeys (by
    dsimp only [r_in]; rw [List.getElem?_map, hg₀_get, Option.map_some]; simp [toRecvChain, hvR, hg₀_key, mkSkippedList, ck])
  have hens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc) r_in = (.ok ck, r_in) := by
    rw [← hupd_self]; rcases updChain_find_get r_in ci h.senderRatchetKey (some ck) g₀.skipped v.skippedKeys hfind_r with ⟨hfu, hgu⟩
    unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
    simp [Mut.exec_bind, Mut.exec_get, hfu, hgu, Mut.exec_liftE_ok, Mut.exec_pure]
  have hrec_rem : g_in.session.remoteIdentity = some (idOfP P Q.other) := by simp [g_in, withEager, toGhost, idOfP]
  constructor
  · intro hrej
    rcases exec_consumeMessageKey_rejects P.C.F r_in ci h.senderRatchetKey h.counter .whisper hfind_r rfl hsync hrej with ⟨e, r_out, hcons⟩
    rw [hupd_self] at hcons
    rcases tryDecryptFromRecord_of_stepChain_error P Q
      ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
      rc g_in.session hrec_rem e r_out (by change Mut.exec _ r_in = _; rw [Mut.exec_bind, hens]; exact hcons) with ⟨_, hdec_err⟩
    unfold Params.receive; rw [htry, show g_in.party = Q from rfl]; dsimp only; rw [hdec_err]
  · intro hacc
    rcases exec_consumeMessageKey_accepts P.C.F r_in ci h.senderRatchetKey h.counter .whisper hfind_r rfl hsync hacc with ⟨key, v', hcons, hsync', hfs⟩
    rw [hupd_self] at hcons
    set r_out := updChain r_in ci h.senderRatchetKey (some ⟨v'.chainKey, BitVec.ofNat 32 v'.lastIndex⟩) (g₀.accept i).skipped v'.skippedKeys
    have hfig8 : (lFig8_25k Dh encPt P ℓ encT idOf lam).receive st c =
        ((lAeadM P ℓ encT idOf).dec key (i, (g₀.epoch, T?)) ((ser, tag), effectiveHkdfSalt32 salt)).map
          (fun pm => ({ st with vR := Function.update st.vR g₀.epoch (some v') }, g₀.epoch, i, pm)) := by
      unfold lFig8 SM.Construction.scheme SM.Construction.receive lFS; dsimp only [c]
      have hcond1 : (st.id.sendsIn g₀.epoch || decide (st.tcur + 1 < g₀.epoch)) = false := by rw [hst_id, hrecv]; simp; omega
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte, show ¬ g₀.epoch = st.tcur + 1 by omega, hvR]
      rw [hfs _ (g₀.epoch, T?) ((ser, tag), effectiveHkdfSalt32 salt)]
      cases (lAeadM P ℓ encT idOf).dec key (i, (g₀.epoch, T?)) ((ser, tag), effectiveHkdfSalt32 salt) <;> rfl
    have htry_ok := tryDecryptFromRecord_of_stepChain_ok (ℓ := ℓ) P encT idOf hid Q g₀.epoch T?
      hrecv w hw_len h body hparse haddrs hT g_in.session rfl rfl hrec_rem pq' salt hspqr hnpR rc key r_out
      (by change Mut.exec _ r_in = _; rw [Mut.exec_bind, hens]; exact hcons)
    dsimp only at htry_ok; rw [hfig8]
    cases hdec : (lAeadM P ℓ encT idOf).dec key (i, (g₀.epoch, T?)) ((ser, tag), effectiveHkdfSalt32 salt) with
    | none =>
      rw [hdec] at htry_ok; rcases htry_ok with ⟨_, hdec_err⟩
      unfold Params.receive; rw [htry, show g_in.party = Q from rfl]; dsimp only; rw [hdec_err]; rfl
    | some pm =>
      rcases pm with ⟨pub, m⟩; rw [hdec] at htry_ok; rcases htry_ok with ⟨hpub, m_raw, hm_eq, hdec_ok⟩
      dsimp only [Option.map]; refine ⟨rfl, rfl, hpub, ⟨v', rfl, hsync'⟩, m_raw, hm_eq, ?_⟩
      unfold Params.receive; rw [htry, show g_in.party = Q from rfl]; dsimp only; rw [hdec_ok]; dsimp only
      set st' : Fig8St Pt := { st with vR := Function.update st.vR g₀.epoch (some v') }
      have hgetD_ep : g_in.chainEpochs.getD ci 0 = g₀.epoch := by
        change ((s.chains Q).map (·.epoch))[ci]?.getD 0 = _; rw [List.getElem?_map, hg₀_get, Option.map_some, Option.getD_some]
      have hlen_drop : List.drop (g_in.chainEpochs.length - r_out.receiverChains.length) g_in.chainEpochs =
          ((s.chains Q).set ci (g₀.accept i)).map (·.epoch) := by
        rw [show g_in.chainEpochs.length - r_out.receiverChains.length = 0 by simp [g_in, withEager, toGhost, r_out, updChain, r_in], List.drop_zero]
        exact (map_epoch_set_accept (s.chains Q) ci g₀ i hg₀_get).symm
      have hrc_eq : r_out.receiverChains = ((s.chains Q).set ci (g₀.accept i)).map (toRecvChain st') := by
        have hacc_c : toRecvChain st' (g₀.accept i) =
            ⟨h.senderRatchetKey, some ⟨v'.chainKey, BitVec.ofNat 32 v'.lastIndex⟩, mkSkippedList (g₀.accept i).skipped v'.skippedKeys⟩ := by
          simp [toRecvChain, st', accept_epoch, accept_key, hg₀_key, Function.update_self, mkSkippedList]
        dsimp only [r_out, updChain, r_in]; rw [← hacc_c, List.map_set]
        apply List.ext_getElem (by simp); intro j hj₁ _
        by_cases hj : ci = j
        · subst hj; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne hj, List.getElem_set_ne hj, List.getElem_map, List.getElem_map]
          have hj_lt : j < (s.chains Q).length := by simpa using hj₁
          unfold toRecvChain; simp [st', Function.update_of_ne (hdistinct j hj_lt (Ne.symm hj) _ (List.getElem?_eq_getElem hj_lt))]
      have hppk : (Q == Party.A && (s.unackA && Q != Party.A)) = false := by cases Q <;> simp
      rw [show g_in.session.receiverChains.findIdx? (·.senderRatchetKey == h.senderRatchetKey) = some ci from hfind_r]
      dsimp only; rw [hgetD_ep, hlen_drop, hrc_eq]
      simp [g_in, withEager, toGhost, toRecvChain, mkSkippedList, i, r_out, updChain, r_in, hmir', Function.update_self, hppk]; rfl

/-! ## New-chain receive correspondence -/

theorem evictReceiverChains_append_singleton (cs : List ReceiverChain) (c : ReceiverChain) :
    RatchetState.evictReceiverChains (cs ++ [c]) = List.drop ((cs.length + 1) - 5) cs ++ [c] := by
  unfold RatchetState.evictReceiverChains; rw [show maxReceiverChains = 5 from rfl, List.length_append, List.length_singleton]
  exact List.drop_append_of_le_length (by omega)

theorem pushChain_eq_drop_append (cs : List GhostChain) (g : GhostChain) :
    pushChain cs g = List.drop ((cs.length + 1) - 5) cs ++ [g] := by
  unfold pushChain; dsimp only; rw [List.length_append, List.length_singleton]; exact List.drop_append_of_le_length (by omega)

theorem findIdx_drop_none_of_none {α : Type} (l : List α) (p : α → Bool) (k : ℕ)
    (hnone : l.findIdx? p = none) : (l.drop k).findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff] at hnone ⊢; exact fun x hx => hnone x (List.mem_of_mem_drop hx)

theorem findIdx_append_singleton_of_none {α : Type} (l : List α) (x : α) (p : α → Bool)
    (hnone : l.findIdx? p = none) (hx : p x = true) : (l ++ [x]).findIdx? p = some l.length := by
  induction l with
  | nil => simp [List.findIdx?_cons, hx]
  | cons a as ih =>
    simp only [List.findIdx?_cons] at hnone
    cases ha : p a with
    | true => simp [ha] at hnone
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hnone
      simp [List.findIdx?_cons, ha, ih hnone]

theorem exec_dhRatchetStep_honest (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (rk : Ratchet.RootKey) (x_prev ck_prev : BV256) (idx_prev : BitVec 32)
    (rcs : List ReceiverChain) (pn : BitVec 32)
    (their : PublicKey) (T : Pt) (hT_ne0 : T ≠ 0) (hencT : encT T = their) (rc : BV256) :
    let p₁ := (rootPRNG P.C.F encPt).up rk (Dh.dh x_prev T)
    let p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
    let pn_new := if idx_prev = 0 then 0 else idx_prev - 1
    Mut.exec (RatchetState.dhRatchetStep P.C their rc)
      { rootKey := rk, senderChain := some ⟨KeyPair.generate P.C x_prev, ⟨ck_prev, idx_prev⟩⟩,
        receiverChains := rcs, previousCounter := pn, maxForwardJumps := 25000 } =
      (.ok ⟨p₁.2, 0⟩,
        { rootKey := p₂.1, senderChain := some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩,
          receiverChains := RatchetState.evictReceiverChains (rcs ++ [⟨their, some ⟨p₁.2, 0⟩, []⟩]),
          previousCounter := pn_new, maxForwardJumps := 25000 }) := by
  dsimp only; have hM := libX25519Rel_model hX
  have hpub : their.bytes.toList = encPt T := hencT ▸ encT_bytes_toList hX T
  have hrc1 := rootCreateChain_generate_honest P.C hM rk x_prev hT_ne0 hpub
  have hrc2 := rootCreateChain_generate_honest P.C hM ((rootPRNG P.C.F encPt).up rk (Dh.dh x_prev T)).1 rc hT_ne0 hpub
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey
  simp [Mut.exec_bind, Mut.exec_get, Mut.exec_modifyGet, Mut.exec_modify, Mut.exec_pure, hrc1, hrc2, Mut.exec_liftE_ok]

theorem exec_ensureReceiverChain_new (C : Crypto) (s : RatchetState) (their : PublicKey) (rc : BV256)
    (hfind : s.findReceiverChainIndex their = none) :
    Mut.exec (RatchetState.ensureReceiverChain C their rc) s = Mut.exec (RatchetState.dhRatchetStep C their rc) s := by
  unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
  simp [Mut.exec_bind, Mut.exec_get, hfind, Mut.exec_liftE_ok]

/-- Single-step receive correspondence on a new receiver chain, matching `dhRatchetStep` and FIFO
chain eviction. -/
theorem receive_newChain_toGhost_eq (P : Params PQ PQC)
    (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt)
    (hst_id : st.id = Q) (hmir_ep : s.mir.epoch Q = st.tcur) (hrecv : Q.sendsIn (st.tcur + 1) = false)
    (x_prev : BV256) (hγ : st.γ = .exp x_prev) (v_prev : RatchetSenderState BV256) (hvS : st.vS = some v_prev)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (pq' : PQ) (salt : Salt) (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hnpR : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false)
    (hfind_none : (s.chains Q).findIdx? (·.key == some h.senderRatchetKey) = none)
    (hdummy : ∀ g ∈ s.chains Q, g.key = none → h.senderRatchetKey ≠ dummyKey)
    (hchains_ep : ∀ g ∈ s.chains Q, g.epoch ≠ st.tcur + 1)
    (T : Pt) (hT_ne0 : T ≠ 0) (hencT : encT T = h.senderRatchetKey)
    (mir' : MirGS ℓ) (hmir' : mir'.epoch Q = st.tcur + 1) (rc : BV256) :
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8))
    let i := h.counter.toNat + 1; let t := st.tcur + 1
    let c : Fig8C Pt := ((t, some T), i, (ser, tag), effectiveHkdfSalt32 salt)
    let g_init : GhostChain := ⟨some h.senderRatchetKey, t, 0, []⟩
    let p₁ := (rootPRNG P.C.F encPt).up st.root (Dh.dh x_prev T)
    let p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
    let pn_new : BitVec 32 := if BitVec.ofNat 32 v_prev.lastIndex = 0 then 0 else BitVec.ofNat 32 v_prev.lastIndex - 1
    (g_init.rejects i = true → P.receive (toGhost P s Q st) w rc = none) ∧
    (g_init.rejects i = false →
      match (lFig8_25k Dh encPt P ℓ encT idOf lam).receive st c with
      | none => P.receive (toGhost P s Q st) w rc = none
      | some (st', t', i', (pub, m)) =>
        t' = t ∧ i' = i ∧
        pub = ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩ ∧
        (∃ v', st' = { st with root := p₁.1, vR := Function.update st.vR t (some v'), γ := .pub T, tcur := t } ∧
          ChainSync (g_init.accept i) v') ∧
        ∃ m_raw : Bytes, m = padOrTruncatePlain ℓ m_raw ∧
          let s' : SimState PQ Pt ℓ := { s with
            mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A,
            chains := Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i)) }
          P.receive (toGhost P s Q st) w rc =
            some (withEager (toGhost P s' Q st') p₂.1 (some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩) pn_new, t, i, m_raw) ∧
          P.receive (toGhost P s Q st) w rc =
            some (toGhost P { s' with pn := Function.update s'.pn Q pn_new } Q (fig8StepS Dh encPt P.C st' rc), t, i, m_raw)) := by
  dsimp only
  set ser := w.take (w.length - 8); set tag := bytesToWord64LE (w.drop (w.length - 8))
  set i := h.counter.toNat + 1; set t := st.tcur + 1
  set c : Fig8C Pt := ((t, some T), i, (ser, tag), effectiveHkdfSalt32 salt)
  set g_init : GhostChain := ⟨some h.senderRatchetKey, t, 0, []⟩
  set p₁ := (rootPRNG P.C.F encPt).up st.root (Dh.dh x_prev T)
  set p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
  set pn_new : BitVec 32 := if BitVec.ofNat 32 v_prev.lastIndex = 0 then 0 else BitVec.ofNat 32 v_prev.lastIndex - 1
  set g_in := toGhost P s Q st
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  set r_in : RatchetState :=
    ⟨st.root, some ⟨KeyPair.generate P.C x_prev, ⟨v_prev.chainKey, BitVec.ofNat 32 v_prev.lastIndex⟩⟩,
      (s.chains Q).map (toRecvChain st), s.pn Q, 25000⟩
  have hr_in_eq : (⟨g_in.session.rootKey, g_in.session.senderChain, g_in.session.receiverChains,
      g_in.session.previousCounter, 25000⟩ : RatchetState) = r_in := by dsimp only [g_in, toGhost, r_in]; rw [hγ, hvS]; rfl
  have hfind_r_in : r_in.findReceiverChainIndex h.senderRatchetKey = none := by
    unfold RatchetState.findReceiverChainIndex; dsimp only [r_in]
    rw [findIdx_toRecvChain_gen st (s.chains Q) h.senderRatchetKey hdummy, hfind_none]
  set L₁ := List.drop (((s.chains Q).map (toRecvChain st)).length + 1 - 5) ((s.chains Q).map (toRecvChain st))
  set r_mid : RatchetState :=
    ⟨p₂.1, some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩,
      RatchetState.evictReceiverChains ((s.chains Q).map (toRecvChain st) ++ [⟨h.senderRatchetKey, some ⟨p₁.2, 0⟩, []⟩]),
      pn_new, 25000⟩
  have hens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc) r_in = (.ok ⟨p₁.2, 0⟩, r_mid) := by
    rw [exec_ensureReceiverChain_new P.C r_in h.senderRatchetKey rc hfind_r_in]
    exact exec_dhRatchetStep_honest P Dh encPt encT hX st.root x_prev v_prev.chainKey
      (BitVec.ofNat 32 v_prev.lastIndex) ((s.chains Q).map (toRecvChain st)) (s.pn Q) h.senderRatchetKey T hT_ne0 hencT rc
  have hmid_rc : r_mid.receiverChains = L₁ ++ [⟨h.senderRatchetKey, some ⟨p₁.2, 0⟩, []⟩] :=
    evictReceiverChains_append_singleton ((s.chains Q).map (toRecvChain st)) _
  set ci_new := L₁.length
  have hfind_mid : r_mid.findReceiverChainIndex h.senderRatchetKey = some ci_new := by
    unfold RatchetState.findReceiverChainIndex; rw [hmid_rc]
    exact findIdx_append_singleton_of_none L₁ _ _ (findIdx_drop_none_of_none _ _ _ hfind_r_in) (by simp)
  set v_init : RRecv := ⟨p₁.2, 0, []⟩
  have hsync_init : ChainSync g_init v_init := ChainSync.init (some h.senderRatchetKey) t p₁.2
  have hupd_mid : updChain r_mid ci_new h.senderRatchetKey
      (some ⟨v_init.chainKey, BitVec.ofNat 32 v_init.lastIndex⟩) g_init.skipped v_init.skippedKeys = r_mid :=
    updChain_eq_self r_mid ci_new h.senderRatchetKey _ g_init.skipped v_init.skippedKeys
      (by rw [hmid_rc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
  have hrec_rem : g_in.session.remoteIdentity = some (idOfP P Q.other) := by simp [g_in, toGhost, idOfP]
  constructor
  · intro hrej
    rcases exec_consumeMessageKey_rejects P.C.F r_mid ci_new h.senderRatchetKey h.counter .whisper hfind_mid rfl hsync_init hrej with ⟨e, r_out, hcons⟩
    rw [hupd_mid] at hcons
    rcases tryDecryptFromRecord_of_stepChain_error P Q
        (SignalMessage.mk h.messageVersion h.senderRatchetKey h.counter h.previousCounter body h.pqRatchet h.addresses w)
        rc g_in.session hrec_rem e r_out (by rw [hr_in_eq, Mut.exec_bind, hens]; exact hcons) with ⟨_, hdec_err⟩
    unfold Params.receive; rw [htry, show g_in.party = Q from rfl]; dsimp only; rw [hdec_err]
  · intro hacc
    rcases exec_consumeMessageKey_accepts P.C.F r_mid ci_new h.senderRatchetKey h.counter .whisper hfind_mid rfl hsync_init hacc with ⟨key, v', hcons, hsync', hfs⟩
    rw [hupd_mid] at hcons
    set r_out := updChain r_mid ci_new h.senderRatchetKey (some ⟨v'.chainKey, BitVec.ofNat 32 v'.lastIndex⟩) (g_init.accept i).skipped v'.skippedKeys
    have hfig8 : (lFig8_25k Dh encPt P ℓ encT idOf lam).receive st c =
        ((lAeadM P ℓ encT idOf).dec key (i, (t, some T)) ((ser, tag), effectiveHkdfSalt32 salt)).map
          (fun pm => ({ st with root := p₁.1, vR := Function.update st.vR t (some v'), γ := .pub T, tcur := t }, t, i, pm)) := by
      unfold lFig8 SM.Construction.scheme SM.Construction.receive lFS dhScheme; dsimp only [c, t]
      have hcond1 : (st.id.sendsIn (st.tcur + 1) || decide (st.tcur + 1 < st.tcur + 1)) = false := by rw [hst_id, hrecv]; simp
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hγ, Function.update_self]
      have hinit_eq : (FSAEAD.fromAEADPRG (lAeadM P ℓ encT idOf) (lChainPRG P.C.F) 25000).initReceiver
          ((rootPRNG P.C.F encPt).up st.root (Dh.dh x_prev T)).2 = v_init := rfl
      rw [hinit_eq, hfs (lAeadM P ℓ encT idOf) (t, some T) ((ser, tag), effectiveHkdfSalt32 salt)]
      cases (lAeadM P ℓ encT idOf).dec key (i, (t, some T)) ((ser, tag), effectiveHkdfSalt32 salt) with
      | none => rfl
      | some _ => simp [Function.update_idem, p₁, i]
    have htry_ok := tryDecryptFromRecord_of_stepChain_ok (ℓ := ℓ) P encT idOf hid Q t (some T)
      hrecv w hw_len h body hparse haddrs (by simp [hencT]) g_in.session rfl rfl hrec_rem pq' salt hspqr hnpR rc key r_out
      (by rw [hr_in_eq, Mut.exec_bind, hens]; exact hcons)
    dsimp only at htry_ok; rw [hfig8]
    cases hdec : (lAeadM P ℓ encT idOf).dec key (i, (t, some T)) ((ser, tag), effectiveHkdfSalt32 salt) with
    | none =>
      rw [hdec] at htry_ok; rcases htry_ok with ⟨_, hdec_err⟩
      unfold Params.receive; rw [htry, show g_in.party = Q from rfl]; dsimp only; rw [hdec_err]; rfl
    | some pm =>
      rcases pm with ⟨pub, m⟩; rw [hdec] at htry_ok; rcases htry_ok with ⟨hpub, m_raw, hm_eq, hdec_ok⟩
      dsimp only [Option.map]
      set st' : Fig8St Pt := { st with root := p₁.1, vR := Function.update st.vR t (some v'), γ := .pub T, tcur := t }
      set s' : SimState PQ Pt ℓ := { s with
        mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A,
        chains := Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i)) }
      have hrecv_eq : P.receive g_in w rc =
          some (withEager (toGhost P s' Q st') p₂.1 (some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩) pn_new, t, i, m_raw) := by
        unfold Params.receive; rw [htry, show g_in.party = Q from rfl]; dsimp only; rw [hdec_ok]; dsimp only
        have hr_out_rc : r_out.receiverChains = L₁ ++ [⟨h.senderRatchetKey, some ⟨v'.chainKey, BitVec.ofNat 32 v'.lastIndex⟩,
            mkSkippedList (g_init.accept i).skipped v'.skippedKeys⟩] := by
          dsimp only [r_out, updChain]; rw [hmid_rc]
          have hset_app : ∀ {α : Type} (l : List α) (x x' : α), (l ++ [x]).set l.length x' = l ++ [x'] := by
            intro _ l _ _; induction l with | nil => rfl | cons _ _ ih => simp [List.set, ih]
          exact hset_app L₁ _ _
        have hlen_drop : List.drop ((g_in.chainEpochs ++ [g_in.epoch + 1]).length - r_out.receiverChains.length)
            (g_in.chainEpochs ++ [g_in.epoch + 1]) = (pushChain (s.chains Q) (g_init.accept i)).map (·.epoch) := by
          rw [show g_in.epoch + 1 = (g_init.accept i).epoch by simp [g_in, toGhost, hmir_ep, g_init, t],
            pushChain_eq_drop_append, List.map_append, List.map_singleton, List.map_drop]
          have hsub : ((s.chains Q).map (·.epoch) ++ [(g_init.accept i).epoch]).length - r_out.receiverChains.length =
              ((s.chains Q).length + 1) - 5 := by
            rw [hr_out_rc, List.length_append, List.length_singleton]; simp [L₁, List.length_drop]; omega
          change List.drop (((s.chains Q).map (·.epoch) ++ [(g_init.accept i).epoch]).length - r_out.receiverChains.length) _ = _
          rw [hsub]; exact List.drop_append_of_le_length (by simp [g_in, toGhost])
        have hrc_eq : r_out.receiverChains = (pushChain (s.chains Q) (g_init.accept i)).map (toRecvChain st') := by
          have hmap_old : (s.chains Q).map (toRecvChain st') = (s.chains Q).map (toRecvChain st) :=
            List.map_congr_left fun g hg => by unfold toRecvChain; simp [st', Function.update_of_ne (hchains_ep g hg)]
          have hacc_c : toRecvChain st' (g_init.accept i) =
              ⟨h.senderRatchetKey, some ⟨v'.chainKey, BitVec.ofNat 32 v'.lastIndex⟩, mkSkippedList (g_init.accept i).skipped v'.skippedKeys⟩ := by
            simp [toRecvChain, st', g_init, accept_epoch, accept_key, Function.update_self, mkSkippedList]
          rw [hr_out_rc, pushChain_eq_drop_append, List.map_append, List.map_singleton, List.map_drop, hmap_old, hacc_c]; simp [L₁]
        have hppk : (Q == Party.A && (s.unackA && Q != Party.A)) = false := by cases Q <;> simp
        rw [show g_in.session.receiverChains.findIdx? (·.senderRatchetKey == h.senderRatchetKey) = none from hfind_r_in]
        dsimp only; rw [hlen_drop, hrc_eq, show g_in.epoch + 1 = t by simp [g_in, toGhost, hmir_ep, t]]
        simp [g_in, s', st', withEager, toGhost, toRecvChain, mkSkippedList, i, r_out, updChain, r_mid, hmir', Function.update_self, hppk]
        intro _ _; rfl
      refine ⟨rfl, rfl, hpub, ⟨v', rfl, hsync'⟩, m_raw, hm_eq, hrecv_eq, ?_⟩
      rw [hrecv_eq, (toGhost_fig8StepS P Dh encPt s' Q st' T rfl rc pn_new).symm]

end CryptoGames.LibsignalSM.Proofs.Refinement
