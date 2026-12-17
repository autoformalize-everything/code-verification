/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.SaltK4 -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Sync

/-!
# Corruption-snapshot receive prediction

**Checked by Lean.** Connects `predictReceiveWithSnapshots` (`snapshotMessageKeySeed` and
`decryptWithKnownSeed` over the corruption snapshot log `snaps`) to Fig. 8 `receive`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open CryptoGames.LibsignalSM.Proofs.Correctness CryptoGames.LibsignalSM.Proofs.SaltMismatch
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

local macro "BV256" : term => `(BitVec 256)
local macro "Bytes" : term => `(List (BitVec 8))
local notation "PubPlain" => LibsignalMsgPublicPart × Plain ℓ
local notation "F8GS" => SM.GameState (Fig8St Pt) PubPlain (Fig8C Pt)
local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "SStC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local macro "f8" P:term:max Dh:term:max encPt:term:max encT:term:max idOf:term:max lam:term:max : term =>
  `(lFig8 $Dh $encPt ($P).C ($P).codec ℓ $encT $idOf 25000 $lam)
local macro "fs25" P:term:max encT:term:max idOf:term:max : term =>
  `(lFS ($P).C ($P).codec ℓ $encT $idOf 25000)
local macro "aeadAD" P:term:max encT:term:max idOf:term:max : term =>
  `((lAead ($P).C ($P).codec ℓ $encT $idOf).movePubPartToAD (lPubOf ($P).codec))

/-! ## Snapshot receive prediction -/

section EvalCK
variable
  (fig : SMScheme (BV256 × BV256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) BV256 (Fig8C Pt))
  (fs : FSAEADScheme BV256 (FSAEAD.RatchetSenderState BV256)
    (FSAEAD.RatchetReceiverState BV256 BV256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32))
  (P : Params PQ PQC) (s : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : Bytes) (c c' : Fig8C Pt)

omit [Zero Pt] [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem evalCK_of_evalC_some {r : Option (ℕ × ℕ × PubPlain)}
    (heval : predictReceive (fig := fig) (fs := fs) s Q c c' = some r) :
    predictReceiveWithSnapshots fig fs P s Q w c c' = some r := by
  unfold predictReceiveWithSnapshots; rw [heval]; rfl

omit [Zero Pt] [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem evalCK_of_evalC_none
    (heval : predictReceive (fig := fig) (fs := fs) s Q c c' = none) :
    predictReceiveWithSnapshots fig fs P s Q w c c' =
      (snapshotMessageKeySeed P s.snaps Q c.1.1 w).map (kDecryptFig8 P ℓ Q w c') := by
  unfold predictReceiveWithSnapshots; rw [heval]; rfl

omit [Zero Pt] [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem evalCK_eq_none_iff :
    predictReceiveWithSnapshots fig fs P s Q w c c' = none ↔
      predictReceive (fig := fig) (fs := fs) s Q c c' = none ∧
      snapshotMessageKeySeed P s.snaps Q c.1.1 w = none := by
  unfold predictReceiveWithSnapshots
  cases predictReceive (fig := fig) (fs := fs) s Q c c' <;>
    cases snapshotMessageKeySeed P s.snaps Q c.1.1 w <;> simp [Option.orElse]

end EvalCK

/-! ## Snapshot invariant -/

def ratchetStateOf {PQ : Type} (g : GhostState PQ) : RatchetState :=
  { rootKey := g.session.rootKey
    senderChain := g.session.senderChain
    receiverChains := g.session.receiverChains
    previousCounter := g.session.previousCounter
    maxForwardJumps := 25000 }

/-- Invariant linking `s.snaps`, the `EpochTrace` `tr`, and the `EpochSyncK` keys `K` of `SimInvCX`. -/
structure SnapsInv (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (s_R : GGS) (s : SStC) (s_fig8 : F8GS) (epExp : ℕ → BV256)
    (tr : EpochTrace P.C.F Dh encPt) (K : ℕ → BV256) (maxAcc : Party → ℕ → ℕ) : Prop where
  htFront : tr.tFront = max (maxActiveEp s.base.mir .A) (maxActiveEp s.base.mir .B)
  hx : ∀ t ≤ tr.tFront, tr.x t = epExp t
  hck : ∀ t ≤ tr.tFront, tr.ck t = K t
  hK : EpochSyncK P ℓ encT idOf Dh encPt s.base.honest s.sent s.snaps s_fig8.st K tr.rk epExp
  hsnaps : ∀ Q, ∀ snap ∈ s.snaps,
    SnapInv P.C Dh encPt encT tr Q (ratchetStateOf (s_R.st Q)) (maxAcc Q) snap
  hsnap_ep : ∀ Q e g, (Q, e, g) ∈ s.snaps → e ≤ s.base.mir.epoch Q
  hstored : ∀ Q e g t, (Q, e, g) ∈ s.snaps → t < e →
    t ∈ (s.base.chains Q).map (·.epoch) → t ∈ storedEpochs Q e
  hcur_chains : ∀ Q (ci : ℕ) (g : GhostChain), (s.base.chains Q)[ci]? = some g →
    ∃ c, (ratchetStateOf (s_R.st Q)).receiverChains[ci]? = some c ∧
      maxAcc Q g.epoch = g.last ∧ RcvChainInv P.C.F (tr.ck g.epoch) g.last c

/-! ## Decryption equivalence -/

theorem lChainAt_eq_chainKeyValAt (F : ShaCompress) (ck0 : BV256) :
    ∀ n : ℕ, lChainAt F ck0 n = chainKeyValAt F ck0 n
  | 0 => rfl
  | n + 1 => by simp only [lChainAt, chainKeyValAt, lChainAt_eq_chainKeyValAt F ck0 n]; rfl

theorem keyToBytes32_lSeedAt (F : ShaCompress) (ck0 : BV256) (i : ℕ) :
    keyToBytes32 (lSeedAt F ck0 i) = msgSeedAt F ck0 (i - 1) := by
  unfold lSeedAt msgSeedAt lChainPRG; dsimp only
  rw [keyToBytes32_hmacPRF_tag, lChainAt_eq_chainKeyValAt]

omit [Inhabited PQ] [SampleableType PQC] in
theorem kDecrypt_eq_of_tryFrom (P : Params PQ PQC) (Q : Party) (w : Bytes)
    (salt : Salt) (seed : Bytes) (msg : SignalMessage)
    (htry : SignalMessage.tryFrom P.codec w = .ok msg)
    (haddrs : addressCheckPasses msg.addresses (P.expectedAddrs Q) = true) :
    decryptWithKnownSeed P Q w salt seed =
      let mk := (MessageKeyGenerator.mk seed msg.counter).generateKeys P.C.F salt
      if SignalMessage.verifyMac P.C.F msg (idOfP P Q.other) (idOfP P Q) mk.macKey = true then
        aesCbcDecrypt P.C.D mk.cipherKey mk.iv msg.ciphertext
      else none := by
  unfold decryptWithKnownSeed MessageKeyGenerator.generateKeys
  rw [htry]; dsimp only
  generalize deriveMessageKeys P.C.F salt seed = k
  unfold SignalMessage.verifyMacWithAddresses idOfP
  rw [haddrs, Bool.and_true]
  cases SignalMessage.verifyMac P.C.F msg (if Q.other == Party.A then P.idA else P.idB)
    (if Q == Party.A then P.idA else P.idB) k.2 <;> rfl

/-- On a parsed wire with valid addresses for `Q`, `kDecryptFig8` on `c'` at `keyToBytes32 key` agrees
with Fig. 8 AEAD decryption under `key`. -/
theorem kDecryptFig8_eq_lAead_dec (P : Params PQ PQC) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (Q : Party) (t : ℕ) (T? : Option Pt) (hrecv : Q.sendsIn t = false)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hver : h.messageVersion = currentVersion)
    (hkey : (T?.map encT).getD dummyKey = h.senderRatchetKey)
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (c' : Fig8C Pt) (hc'_1 : c'.1 = (t, T?)) (hc'_21 : c'.2.1 = h.counter.toNat + 1)
    (hc'_221 : c'.2.2.1 = (w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))))
    (key : BV256) :
    kDecryptFig8 P ℓ Q w c' (keyToBytes32 key) =
      ((aeadAD P encT idOf).dec key (c'.2.1, c'.1) c'.2.2).map fun m => (c'.1.1, c'.2.1, m) := by
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  have hc'_22 : c'.2.2 =
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))),
        effectiveHkdfSalt32 (some c'.2.2.2)) := by
    rcases c' with ⟨_, _, _, _⟩; dsimp only at hc'_221 ⊢; rw [hc'_221]; rfl
  have _ : DecidableEq PQ := Classical.typeDecidableEq PQ
  have hdec := lAead_pubMsg_dec_eq (ℓ := ℓ) P encT idOf hid Q t T? hrecv w hw_len h body
    hparse hver hkey key (some c'.2.2.2)
  dsimp only at hdec
  have hpub : lPubOf P.codec c'.2.2 =
      some ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 (some c'.2.2.2), h.addresses⟩ := by
    rw [hc'_22]; unfold lPubOf; dsimp only; rw [hparse]; rfl
  let smsg : SignalMessage := ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter,
    body, h.pqRatchet, h.addresses, w⟩
  have hkdec := kDecrypt_eq_of_tryFrom P Q w (some c'.2.2.2) (keyToBytes32 key) smsg htry haddrs
  dsimp only [smsg] at hkdec
  rw [← hc'_21, ← hc'_1, ← hc'_22] at hdec
  unfold kDecryptFig8
  rw [hpub, hkdec, hdec, congrArg Prod.fst hc'_1, hc'_21]
  generalize (MessageKeyGenerator.mk (keyToBytes32 key) h.counter).generateKeys P.C.F
    (some c'.2.2.2) = mk
  cases SignalMessage.verifyMac P.C.F
      ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
      (idOfP P Q.other) (idOfP P Q) mk.macKey
  · rfl
  · cases aesCbcDecrypt P.C.D mk.cipherKey mk.iv body <;> rfl

/-! ## Soundness against Fig. 8 receive -/

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
/-- Soundness of `snapshotMessageKeySeed` against `msgSeedAt` under `SnapSync`. -/
theorem knownSeedR_eq_msgSeedAt_of_snapSync (P : Params PQ PQC)
    {Dh : DHFun BV256 Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hDh : Dh.Commutes)
    (tr : EpochTrace P.C.F Dh encPt) {snaps : List (Party × ℕ × GhostState PQ)}
    (hsnaps : ∀ snap ∈ snaps, SnapSync P.C Dh encT tr.ck tr.rk tr.x tr.tFront snap)
    {Q : Party} {t : ℕ} (ht : t ≤ tr.tFront) {w : Bytes} {msg : SignalMessage}
    (hw : SignalMessage.tryFrom P.codec w = .ok msg)
    (hY : msg.senderRatchetKey = encT (tr.T t))
    {seed : Bytes} (hk : snapshotMessageKeySeed P snaps Q t w = some seed) :
    seed = msgSeedAt P.C.F (tr.ck t) msg.counter.toNat := by
  unfold snapshotMessageKeySeed at hk; rw [hw] at hk; dsimp only at hk
  have hor {a b : Option Bytes} (h : (a <|> b) = some seed) : a = some seed ∨ b = some seed := by
    cases a <;> cases b <;> simp_all [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
  rcases hor hk with hk1 | hk324
  · rcases mem_of_findSome?_eq_some hk1 with ⟨snap, hmem, hbody⟩
    split at hbody; swap; · cases hbody
    rw [Option.bind_eq_some_iff] at hbody; rcases hbody with ⟨rc, hfind, hk1_rc⟩
    have hrc_key : rc.senderRatchetKey = msg.senderRatchetKey := by simpa using List.find?_some hfind
    rcases hsnaps snap hmem with ⟨_, hsnap_tf, _, _, hrcs, _⟩
    rcases hrcs rc (List.mem_of_find?_eq_some hfind) with ⟨ep, hep_le, hsrk, ⟨j, hj, hck⟩, hmk_eq⟩
    have hep_eq : ep = t := tr.hDistinct ep (le_trans hep_le hsnap_tf) t ht
      (Correctness.encT_injective hX (hsrk.symm.trans (hrc_key.trans hY)))
    subst hep_eq
    cases hmk : rc.messageKeys.find? (·.counter == msg.counter) with
    | some mk =>
      rw [hmk] at hk1_rc; injection hk1_rc with hseed_eq
      rw [← hseed_eq, hmk_eq mk (List.mem_of_find?_eq_some hmk)]
      have hcnt : mk.counter = msg.counter := by simpa using List.find?_some hmk
      rw [hcnt, keyToBytes32_lSeedAt, Nat.add_sub_cancel]
    | none =>
      rw [hmk, hck, Option.bind_some, lChainAt_eq_chainKeyValAt] at hk1_rc
      by_cases hle : j ≤ msg.counter.toNat
      · rw [chainSeedAt_chainKeyValAt P.C.F (tr.ck ep) hj msg.counter hle] at hk1_rc
        exact (Option.some.inj hk1_rc).symm
      · unfold chainSeedAt at hk1_rc
        have hidx : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
        simp [hidx, show msg.counter.toNat < j by omega] at hk1_rc
  rcases hor hk324 with hk3 | hk24
  · rcases mem_of_findSome?_eq_some hk3 with ⟨snap, hmem, hbody⟩
    split at hbody; swap; · cases hbody
    rcases hsnaps snap hmem with ⟨_, hsnap_tf, _, ⟨j, hj, hsc_eq⟩, _, _⟩
    rw [hsc_eq, Option.bind_some, lChainAt_eq_chainKeyValAt] at hbody
    have hpk : (KeyPair.generate P.C (tr.x snap.2.1)).publicKey = msg.senderRatchetKey := by
      split at hbody
      · assumption
      · cases hbody
    rw [KeyPair_generate_publicKey hX, hY] at hpk
    have hep : snap.2.1 = t := tr.hDistinct _ hsnap_tf _ ht (Correctness.encT_injective hX hpk)
    exact hep ▸ k3Seed_eq_msgSeedAt hj
      (rfl : (⟨KeyPair.generate P.C (tr.x snap.2.1),
        ⟨chainKeyValAt P.C.F (tr.ck snap.2.1) j, BitVec.ofNat 32 j⟩⟩ : SenderChain).chainKey = _)
      hbody
  rcases hor hk24 with hk2 | hk4
  · rcases mem_of_findSome?_eq_some hk2 with ⟨snap, hmem, hbody⟩
    split at hbody; swap; · cases hbody
    rename_i hcond; rcases hcond with ⟨_, _, ht_eq⟩
    rcases hsnaps snap hmem with ⟨_, _, hrk_eq, ⟨j, _, hsc_eq⟩, _, _⟩
    rw [lChainAt_eq_chainKeyValAt] at hsc_eq
    have h2 := k2Seed_eq_some_of_trace hX hDh tr (e := snap.2.1) (by omega)
      (sc := ⟨KeyPair.generate P.C (tr.x snap.2.1),
        ⟨chainKeyValAt P.C.F (tr.ck snap.2.1) j, BitVec.ofNat 32 j⟩⟩) rfl msg.counter
    unfold k2Seed at h2; simp only [hrk_eq, hsc_eq, Option.bind_some, hY, ht_eq] at hbody h2
    exact ht_eq ▸ Option.some.inj (hbody.symm.trans h2)
  · rw [Option.bind_eq_some_iff] at hk4; rcases hk4 with ⟨p, hfind_cur, hfind_prev⟩
    rcases mem_of_findSome?_eq_some hfind_cur with ⟨e_cur, hmem_cur, hbody_cur⟩
    split at hbody_cur; swap; · cases hbody_cur
    rename_i hcur_cond; rcases hcur_cond with ⟨_, ht_cur⟩
    rcases hsnaps e_cur hmem_cur with ⟨_, _, _, ⟨j_cur, _, hsc_cur_eq⟩, _, hlast_cur⟩
    rw [lChainAt_eq_chainKeyValAt] at hsc_cur_eq; rw [hsc_cur_eq, Option.bind_some] at hbody_cur
    split at hbody_cur; swap; · cases hbody_cur
    rw [Option.map_eq_some_iff] at hbody_cur; rcases hbody_cur with ⟨rc_last, hlast, hp_eq⟩; subst hp_eq
    rcases mem_of_findSome?_eq_some hfind_prev with ⟨e_prev, hmem_prev, hbody_prev⟩
    split at hbody_prev; swap; · cases hbody_prev
    rename_i hprev_cond; rcases hprev_cond with ⟨_, _, ht_prev⟩
    rcases hsnaps e_prev hmem_prev with ⟨_, _, hrk_prev, ⟨j_prev, _, hsc_prev_eq⟩, _, _⟩
    rw [lChainAt_eq_chainKeyValAt] at hsc_prev_eq
    rcases hlast_cur (by omega) with ⟨rc_last', hlast', hrc_last_rk⟩
    rw [hlast] at hlast'; injection hlast' with hrc_eq; subst hrc_eq; rw [ht_cur] at hrc_last_rk
    have hprev_ep : e_prev.2.1 = t - 2 := by omega
    have h4 := k4Seed_eq_some_of_trace hX hDh tr (t := t) (by omega) ht
      (sc_cur := ⟨KeyPair.generate P.C (tr.x e_cur.2.1),
        ⟨chainKeyValAt P.C.F (tr.ck e_cur.2.1) j_cur, BitVec.ofNat 32 j_cur⟩⟩)
      (sc_prev := ⟨KeyPair.generate P.C (tr.x e_prev.2.1),
        ⟨chainKeyValAt P.C.F (tr.ck e_prev.2.1) j_prev, BitVec.ofNat 32 j_prev⟩⟩)
      (rc_last := rc_last) (by simp [ht_cur]) hrc_last_rk (by simp [hprev_ep]) msg.counter
    unfold k4Seed at h4
    have hpk_cur : (KeyPair.generate P.C (tr.x e_cur.2.1)).publicKey = encT (tr.T t) := by
      rw [ht_cur, KeyPair_generate_publicKey hX, EpochTrace.T]
    simp only [Option.bind_some, hpk_cur, ↓reduceIte, ← hprev_ep] at h4
    simp only [hrk_prev, hsc_prev_eq, Option.bind_some] at hbody_prev
    exact Option.some.inj (hbody_prev.symm.trans h4)

/-- Soundness of `predictReceiveWithSnapshots` against `lFig8.receive` on `c'` and `c` under `SimInvCX`. -/
theorem KeptInv.evalCK_spec (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (qep q r : ℕ) (hX : X25519RealizesDh P.C Dh encPt encT) (hDh : Dh.Commutes)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (x₀ : BV256)
    (s_R : GGS) (sC : SStC) (s_fig8 : F8GS)
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hwin : s_fig8.win = false) (Q : Party) (w : Bytes) (c c' : Fig8C Pt)
    (hmem : (w, c) ∈ sC.base.honest) (hsnd : Party.senderOf c.1.1 = Q.other)
    (htr : (sC.base.mir.inTransit Q.other w).isSome)
    (h1 : c'.1 = c.1) (h2 : c'.2.1 = c.2.1) (h3 : c'.2.2.1 = c.2.2.1) :
    (predictReceiveWithSnapshots (fig := f8 P Dh encPt encT idOf lam)
        (fs := fs25 P encT idOf) P sC Q w c c' = some none →
      (f8 P Dh encPt encT idOf lam).receive (s_fig8.st Q) c' = none) ∧
    (∀ x, predictReceiveWithSnapshots (fig := f8 P Dh encPt encT idOf lam)
        (fs := fs25 P encT idOf) P sC Q w c c' = some (some x) →
      (∃ st', (f8 P Dh encPt encT idOf lam).receive (s_fig8.st Q) c' = some (st', x) ∧
        ∃ pm, (f8 P Dh encPt encT idOf lam).receive (s_fig8.st Q) c = some (st', (x.1, x.2.1, pm))) ∨
      ((f8 P Dh encPt encT idOf lam).receive (s_fig8.st Q) c' = none ∧
        (f8 P Dh encPt encT idOf lam).receive (s_fig8.st Q) c = none)) := by
  let fig := f8 P Dh encPt encT idOf lam; let fs := fs25 P encT idOf
  have hspec := KeptInv.evalC_spec P Inv Dh encPt encT idOf lam qep q r x₀ s_R sC
    s_fig8 ec winBefore epExp hinv hwin Q w c c' hmem hsnd htr h1 h2 h3
  cases hevC : predictReceive (fig := fig) (fs := fs) sC Q c c' with
  | some r_e =>
    rw [evalCK_of_evalC_some fig fs P sC Q w c c' hevC]
    exact ⟨fun h => hspec.1 (hevC.trans h), fun x h => hspec.2 x (hevC.trans h)⟩
  | none =>
    rw [evalCK_of_evalC_none fig fs P sC Q w c c' hevC]
    obtain ⟨K, rk, hK⟩ := hinv.hsync hwin
    rcases hinv.hsim.hhon (w, c) hmem with ⟨hhon_c, _, hsends_snd, hc_le_snd⟩
    rcases hhon_c with ⟨_, hw_len, ht1, hraw_c, hi_ge, _, hT_c, h, body, hparse, hver, hsrk, hctr, haddrs_raw, _⟩
    have hother_snd : (Party.senderOf c.1.1).other = Q := by rw [hsnd]; cases Q <;> rfl
    have haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true := hother_snd ▸ haddrs_raw
    have hQ_recv : Q.sendsIn c.1.1 = false := by
      have h := sendsIn_other_eq_not Q c.1.1; rw [← hsnd, hsends_snd] at h; simpa using h
    let tFront := max (s_fig8.st .A).tcur (s_fig8.st .B).tcur
    have htFront_le : tFront ≤ max (maxActiveEp sC.base.mir .A) (maxActiveEp sC.base.mir .B) := by
      have hle : ∀ R, (s_fig8.st R).tcur ≤ maxActiveEp sC.base.mir R := fun R => by
        rw [hinv.hsim.htcur R]; dsimp [maxActiveEp]; split_ifs <;> omega
      exact max_le (le_trans (hle .A) (Nat.le_max_left _ _)) (le_trans (hle .B) (Nat.le_max_right _ _))
    have ht_le : c.1.1 ≤ tFront := by
      have hc_le_snd' : c.1.1 ≤ (s_fig8.st (Party.senderOf c.1.1)).tcur := by
        rw [hinv.hsim.htcur (Party.senderOf c.1.1)]; exact hc_le_snd
      cases hsnd_p : Party.senderOf c.1.1 <;> rw [hsnd_p] at hc_le_snd'
      · exact le_trans hc_le_snd' (Nat.le_max_left _ _)
      · exact le_trans hc_le_snd' (Nat.le_max_right _ _)
    let tr : EpochTrace P.C.F Dh encPt :=
      { tFront, rk, ck := K, x := epExp, hFront_pos := le_trans ht1 ht_le, hStep := hK.hStep,
        hDistinct := fun e₁ he₁ e₂ he₂ hdh =>
          hinv.hsim.hcoll e₁ e₂ (le_trans he₁ htFront_le) (le_trans he₂ htFront_le) hdh }
    have htry := tryFrom_of_parse P.codec w h body hw_len hparse
    have hkey_T : (c.1.2.map encT).getD dummyKey = h.senderRatchetKey := by
      rw [hT_c, Option.map_some, Option.getD_some, hsrk]
    have hkdec_eq : ∀ seed, snapshotMessageKeySeed P sC.snaps Q c.1.1 w = some seed →
        kDecryptFig8 P ℓ Q w c' seed =
          ((aeadAD P encT idOf).dec (lSeedAt P.C.F (K c.1.1) c.2.1) (c.2.1, c.1) c'.2.2).map
            fun m => (c.1.1, c.2.1, m) := fun seed hk => by
      have hseed := knownSeedR_eq_msgSeedAt_of_snapSync P hX hDh tr hK.hsnaps ht_le htry hsrk hk
      have hseed_l : seed = keyToBytes32 (lSeedAt P.C.F (K c.1.1) c.2.1) := by
        rw [hseed, keyToBytes32_lSeedAt]; dsimp only [tr] at hctr ⊢; rw [← hctr, Nat.add_sub_cancel]
      rw [hseed_l, kDecryptFig8_eq_lAead_dec P encT idOf hid Q c.1.1 c.1.2 hQ_recv w hw_len h body
        hparse hver hkey_T haddrs c' h1 (by rw [h2, hctr]) (by rw [h3, hraw_c])
        (lSeedAt P.C.F (K c.1.1) c.2.1), h1, h2]
    obtain ⟨pm, hdec_c⟩ : ∃ pm,
        (aeadAD P encT idOf).dec (lSeedAt P.C.F (K c.1.1) c.2.1) (c.2.1, c.1) c.2.2 = some pm := by
      obtain ⟨res, hres⟩ := hK.hhon (w, c) hmem
      have hres' : (fs25 P encT idOf).receive ⟨lChainAt P.C.F (K c.1.1) (c.2.1 - 1), c.2.1 - 1, []⟩
          c.1 (c.2.1, c.2.2) = some res := hres
      rw [lFS_receive_fresh P encT idOf (K c.1.1) c.2.1 hi_ge c.1 c.2.2, Option.map_eq_some_iff] at hres'
      rcases hres' with ⟨pm, hdec, _⟩; exact ⟨pm, hdec⟩
    have heval := eval_of_aead_dec h1 h2 hdec_c
      (lFig8_receive_dichotomy P Inv Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp
        hinv K rk hK Q w c hmem hsnd)
    refine ⟨fun hmap => ?_, fun x hmap => ?_⟩
    · rw [Option.map_eq_some_iff] at hmap; rcases hmap with ⟨seed, hk, hkdec⟩
      exact (heval none (hkdec.symm.trans (hkdec_eq seed hk))).1 rfl
    · rw [Option.map_eq_some_iff] at hmap; rcases hmap with ⟨seed, hk, hkdec⟩
      exact (heval (some x) (hkdec.symm.trans (hkdec_eq seed hk))).2 x rfl

end CryptoGames.LibsignalSM.Proofs.Refinement
