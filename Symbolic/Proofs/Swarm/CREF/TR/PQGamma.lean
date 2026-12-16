/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.GammaBridge -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Refinement.X25519Covered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# PQXDH and Triple Ratchet Concretization Lemmas

Proves concretization (`gamma`) commutation lemmas over `DY.Libsignal.Composed.Refinement.gamma` for
symmetric encryption, HMAC, Triple Ratchet message-key derivation, X25519 agreement, PQXDH and
Double Ratchet KDFs, KEM decapsulation, and Bob's initial pre-key salt/seed (`bobSaltSeed_gamma`).
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY.Libsignal.Refinement (torsionShift x25519PublicKeySymbol x25519AgreementSymbol
  sha256CompressFunction ExternCryptoLawsHold)

cref_open
open DY.DiffieHellman DY.Signature DY.PQKem DY.SymEnc
open DY.Concat DY.Literal DY.Trunc DY.KdfExtract
open DY.X25519 (leValue p25519)
open ByteSpecs (hmacWith sha256With toBEBytes)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf pqxdhIkm agree errToOption serializedIk encodeEC
  pqxdhLabel discontinuity)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)

/-! ## Pure Byte-Level KDF, MAC, and Cipher Helpers -/

@[expose] def dhAgreeBytes (interpretation : ExternInterpretation) (sk pk : HwBytes) : HwBytes :=
  (interpretation x25519AgreementSymbol [clamp sk, pk]).getD []

@[expose] def discontinuityBytes : HwBytes := List.replicate 32 0xFF#8

@[expose] def pqxdhLabelBytes : HwBytes :=
  ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8

@[expose] def whisperRatchetBytes : HwBytes := ofByteArray "WhisperRatchet".toUTF8
@[expose] def whisperMessageKeysBytes : HwBytes := ofByteArray "WhisperMessageKeys".toUTF8

@[expose] def pqxdhIkmBytes (dh1 dh2 dh3 : HwBytes) (dh4 : Option HwBytes) (ss : HwBytes) :
    HwBytes :=
  discontinuityBytes ++ (dh1 ++ (dh2 ++ (dh3 ++ match dh4 with | some d => d ++ ss | none => ss)))

@[expose] def hkdfBlock1Bytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (prk info : HwBytes) : HwBytes := hmacWith F prk (info ++ [1#8])

@[expose] def hkdfBlock2Bytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (prk info : HwBytes) : HwBytes := hmacWith F prk (hkdfBlock1Bytes F prk info ++ (info ++ [2#8]))

@[expose] def hkdfBlock3Bytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (prk info : HwBytes) : HwBytes := hmacWith F prk (hkdfBlock2Bytes F prk info ++ (info ++ [3#8]))

@[expose] def pqxdhKdfBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (ikm : HwBytes) : HwBytes × HwBytes × HwBytes :=
  let prk := hmacWith F (List.replicate 32 0#8) ikm
  (hkdfBlock1Bytes F prk pqxdhLabelBytes, hkdfBlock2Bytes F prk pqxdhLabelBytes,
   hkdfBlock3Bytes F prk pqxdhLabelBytes)

@[expose] def createChainKeyBytes (interpretation : ExternInterpretation)
    (rk theirPk ourSk : HwBytes) : HwBytes :=
  let F := sha256CompressFunction interpretation
  hkdfBlock2Bytes F (hmacWith F rk (dhAgreeBytes interpretation ourSk theirPk)) whisperRatchetBytes

@[expose] def chainKeyAtBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (ck : HwBytes) : Nat → HwBytes
  | 0 => ck
  | n + 1 => chainKeyAtBytes F (hmacWith F ck [0x02#8]) n

@[expose] def recvSeedBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (ck : HwBytes) (n : Nat) : HwBytes := hmacWith F (chainKeyAtBytes F ck n) [0x01#8]

@[expose] def spqrIdxBytes (idx : UInt32) : HwBytes :=
  ofByteArray ⟨#[idx.toUInt8, (idx >>> 8).toUInt8, (idx >>> 16).toUInt8, (idx >>> 24).toUInt8]⟩

@[expose] def trMacKeyBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (salt seed : HwBytes) : HwBytes :=
  hkdfBlock2Bytes F (hmacWith F salt seed) whisperMessageKeysBytes

@[expose] def computeMacBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (macKey ikA ikB wire : HwBytes) : HwBytes :=
  (hmacWith F macKey (ikA ++ (ikB ++ wire))).take 8

@[expose] def trCipherKeyBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (salt seed : HwBytes) : HwBytes :=
  hkdfBlock1Bytes F (hmacWith F salt seed) whisperMessageKeysBytes

@[expose] def trIvBytes (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (salt seed : HwBytes) : HwBytes :=
  hkdfBlock3Bytes F (hmacWith F salt seed) whisperMessageKeysBytes

/-- Bob's PQXDH handshake keys for pre-key message `p` and representation `x`. -/
@[expose] def bobKeys (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep) :
    Option HandshakeKeys := do
  let opk ← match p.preKeyId with
    | none => some none
    | some id => if r.withOpk && id == r.opkId then some (some (setupSecret r 6)) else none
  let ss := (errToOption (DY.PQKem.kemDecap (setupSecret r 4) x.ct)).getD
    (DY.PQKem.kemRejKey (setupSecret r 4) x.ct)
  pure (pqxdhKdf (pqxdhIkm (agree (setupPublic r 0) (setupSecret r 2))
    (agree x.ek (setupSecret r 1)) (agree x.ek (setupSecret r 2))
    (opk.map (agree x.ek ·)) ss))

/-- Bob's initial receiving chain for `msg` under handshake keys `keys`. -/
@[expose] def bobChain (r : ProtocolSetup) (keys : HandshakeKeys) (msg : TRSignalMsg) :
    RecvChain :=
  { ratchetKey := msg.ratchetKey, chainKey := (createChain keys.rk msg.ratchetKey (setupSecret r 2)).2
    index := 0, rIdx := 2 }

/-! ## Basic `gamma` Unfolding Lemmas -/

section GammaBasic
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

private theorem gamma_rec_eq {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (f : DY.Bytes.PartialFunction SubF ConcretizedTerm)
    [DY.Bytes.SubFunction f (concretizeAll interpretation S g)] (x : SubF DY.Bytes) :
    gamma interpretation S g (DY.BytesView.pack x) =
      (f x (fun y _ => gamma' interpretation S g y)).bytes := by
  unfold gamma gamma'; rw [DY.Bytes.rec_eq f (concretizeAll interpretation S g)]

theorem gamma_rand (t n : Nat) :
    gamma interpretation S g (({timestamp := t, size := n} : DY.Random.Random DY.Bytes).pack) =
      if n = 0 then [] else g.σ t n := by
  rw [gamma_rec_eq _ _ _ (concretizeRandom g)]; unfold concretizeRandom node; split <;> rfl

theorem gamma_lit (b : ByteArray) :
    gamma interpretation S g (DY.Literal.literalToBytes b) = ofByteArray b :=
  gamma_rec_eq _ _ _ concretizeLit {lit := b}

theorem gamma_concat (l r : DY.Bytes) :
    gamma interpretation S g (DY.Concat.concat l r) =
      gamma interpretation S g l ++ gamma interpretation S g r :=
  gamma_rec_eq _ _ _ concretizeConcat {lhs := l, rhs := r}

theorem gamma_trunc8 (x : DY.Bytes) :
    gamma interpretation S g (DY.Trunc.trunc8 x) = (gamma interpretation S g x).take 8 :=
  gamma_rec_eq _ _ _ concretizeTrunc {input := x}

theorem gamma_kdfExtract (salt ikm : DY.Bytes) :
    gamma interpretation S g (DY.KdfExtract.kdfExtract salt ikm) =
      hmacWith (sha256CompressFunction interpretation)
        (gamma interpretation S g salt) (gamma interpretation S g ikm) :=
  gamma_rec_eq _ _ _ (concretizeKdf interpretation) {salt, ikm}

theorem gamma_hmac (key msg : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.hmac key msg) =
      hmacWith (sha256CompressFunction interpretation)
        (gamma interpretation S g key) (gamma interpretation S g msg) :=
  gamma_kdfExtract interpretation S g key msg

theorem gamma_dhPk (sk : DY.Bytes) :
    gamma interpretation S g (DY.DiffieHellman.dhPk sk) =
      (interpretation x25519PublicKeySymbol [clamp (gamma interpretation S g sk)]).getD [] :=
  gamma_rec_eq _ _ _ (concretizeDhPk interpretation) {sk}

theorem gamma_dh_raw (pk sk : DY.Bytes) :
    gamma interpretation S g (({pk, sk} : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) =
      (interpretation x25519AgreementSymbol
        [clamp (gamma interpretation S g sk), gamma interpretation S g pk]).getD [] :=
  gamma_rec_eq _ _ _ (concretizeDh interpretation) {pk, sk}

end GammaBasic

theorem gamma_dh (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pk sk : DY.Bytes) :
    gamma interpretation S g (DY.DiffieHellman.dh pk sk) =
      (interpretation x25519AgreementSymbol
        [clamp (gamma interpretation S g sk), gamma interpretation S g pk]).getD [] := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq; rw [heq] at hv; simp only at hv; subst hv
    split
    · rw [gamma_dh_raw]
    · rw [gamma_dh_raw]
      show (interpretation x25519AgreementSymbol
          [clamp (gamma interpretation S g sk2), gamma interpretation S g (dhPk sk)]).getD [] =
        (interpretation x25519AgreementSymbol
          [clamp (gamma interpretation S g sk), gamma interpretation S g (dhPk sk2)]).getD []
      rw [gamma_dhPk, gamma_dhPk, hEq.x25519_agreement_commutes]
  · rw [gamma_dh_raw]

section GammaOps
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem gamma_kemEncap_fst (pk e : DY.Bytes) :
    gamma interpretation S g (DY.PQKem.kemEncap pk e).1 =
      if (gamma interpretation S g e).length = 32 then
        ((interpretation kyberEncapsSymbol
          [gamma interpretation S g pk, gamma interpretation S g e]).getD []).take 1568
      else [] := Symbolic.Swarm.CREF.Stage1Kyber.gamma_kemEncap_fst interpretation S g pk e

theorem gamma_kemEncap_snd (pk e : DY.Bytes) :
    gamma interpretation S g (DY.PQKem.kemEncap pk e).2 =
      if (gamma interpretation S g e).length = 32 then
        ((interpretation kyberEncapsSymbol
          [gamma interpretation S g pk, gamma interpretation S g e]).getD []).drop 1568
      else [] := Symbolic.Swarm.CREF.Stage1Kyber.gamma_kemEncap_snd interpretation S g pk e

theorem gamma_spqrChainKey (k p i : DY.Bytes) :
    gamma interpretation S g (DY.Spqr.spqrChainKey k p i) =
      spqrKeyBytes (S.chainKey (gamma interpretation S g k)
        (gamma interpretation S g p) (gamma interpretation S g i)) :=
  gamma_rec_eq _ _ _ (concretizeSpqrChainKey S) {authKey := k, params := p, idx := i}

theorem gamma_zeroKey :
    gamma interpretation S g DY.Spqr.zeroKey = List.replicate 32 0#8 := by
  unfold DY.Spqr.zeroKey; rw [gamma_lit]; decide

theorem gamma_litByte (b : UInt8) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.litByte b) = [b.toBitVec] := by
  unfold DY.Libsignal.TripleRatchet.litByte; rw [gamma_lit]; rfl

theorem gamma_serializedIk (pk : DY.Bytes) :
    gamma interpretation S g (serializedIk pk) = ecKey (gamma interpretation S g pk) := by
  unfold serializedIk encodeEC; rw [gamma_concat, gamma_litByte]; rfl

end GammaOps

/-! ## Setup Trace, `setupSecret`, and `setupPublic` Under `gamma` -/

theorem setupRandomsAt_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupRandomsAt r =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        (if r.withOpk then [(22, 32)] else []) :=
  Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe

theorem secretBytes_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    secretBytes r 0 = r.fresh 0 32 ∧ secretBytes r 1 = r.fresh 5 32 ∧
    secretBytes r 2 = r.fresh 10 32 ∧ secretBytes r 4 = r.fresh 16 64 ∧
    (r.withOpk = true → secretBytes r 6 = r.fresh 22 32) := by
  refine ⟨?_, ?_, ?_, ?_, fun hopk => by rw [secretBytes, setupRandomsAt_eq r hNe, hopk]; rfl⟩ <;>
    (rw [secretBytes, setupRandomsAt_eq r hNe]; cases r.withOpk <;> rfl)

theorem setupSecret_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupSecret r 0 = randTerm 0 32 ∧ setupSecret r 1 = randTerm 5 32 ∧
    setupSecret r 2 = randTerm 10 32 ∧ setupSecret r 4 = randTerm 16 64 ∧
    (r.withOpk = true → setupSecret r 6 = randTerm 22 32) := by
  refine ⟨?_, ?_, ?_, ?_, fun hopk => by rw [setupSecret, setupRandoms_eq r hNe, hopk]; rfl⟩ <;>
    (rw [setupSecret, setupRandoms_eq r hNe]; cases r.withOpk <;> rfl)

theorem setupPublic_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 0 = DY.DiffieHellman.dhPk (setupSecret r 0) ∧
    setupPublic r 2 = DY.DiffieHellman.dhPk (setupSecret r 1) ∧
    setupPublic r 6 = DY.PQKem.kemPk (setupSecret r 4) := by
  obtain ⟨hs0, hs1, _, hs4, -⟩ := setupSecret_eq r hNe; rw [hs0, hs1, hs4]
  have hlen4 : (setupTr4 r.alice r.bob).length = 22 := by
    simp only [setupTr4, setupTr3, setupTr2, setupTr1, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hlen5 : (setupTr5 r.alice r.bob).length = 26 := by
    simp only [setupTr5, setupTr4, setupTr3, setupTr2, setupTr1, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hr22 : List.range' 0 (22 - 0) =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] := rfl
  have hr26 : List.range' 0 (26 - 0) =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [setupPublic, setupSent, setupTrace_eq r hNe]
    cases r.withOpk <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, newIndices, DY.Trace.length_eq_1, hlen4, hlen5,
        hr22, hr26, List.filterMap_cons, List.filterMap_nil]
      simp [DY.Trace.getMessageSentAt_eq_1, setupTr5, setupTr4, setupTr3, setupTr2, setupTr1,
        DY.Trace.append_eq_1, DY.Trace.at?, DY.Trace.at_eq_2,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]; rfl

theorem gamma_setupSecret (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (hCompat : GhostAndSemMatchSetup interpretation r S g) (hNe : r.alice ≠ r.bob) :
    gamma interpretation S g (setupSecret r 0) = secretBytes r 0 ∧
    gamma interpretation S g (setupSecret r 1) = secretBytes r 1 ∧
    gamma interpretation S g (setupSecret r 2) = secretBytes r 2 ∧
    gamma interpretation S g (setupSecret r 4) = secretBytes r 4 ∧
    (r.withOpk = true → gamma interpretation S g (setupSecret r 6) = secretBytes r 6) := by
  obtain ⟨hs0, hs1, hs2, hs4, hs6⟩ := setupSecret_eq r hNe
  obtain ⟨hb0, hb1, hb2, hb4, hb6⟩ := secretBytes_eq r hNe
  have hmem : ∀ (t s : Nat), s ≠ 0 → (t, s) ∈ setupRandomsAt r →
      gamma interpretation S g (randTerm t s) = r.fresh t s := fun t s hnz hm =>
    (gamma_rand interpretation S g t s).trans (by
      simp only [hnz, ↓reduceIte]; exact hCompat.1 (t, s) hm)
  refine ⟨by rw [hs0, hb0]; exact hmem 0 32 (by decide) (by rw [setupRandomsAt_eq r hNe]; cases r.withOpk <;> simp),
    by rw [hs1, hb1]; exact hmem 5 32 (by decide) (by rw [setupRandomsAt_eq r hNe]; cases r.withOpk <;> simp),
    by rw [hs2, hb2]; exact hmem 10 32 (by decide) (by rw [setupRandomsAt_eq r hNe]; cases r.withOpk <;> simp),
    by rw [hs4, hb4]; exact hmem 16 64 (by decide) (by rw [setupRandomsAt_eq r hNe]; cases r.withOpk <;> simp),
    fun hopk => by
      rw [hs6 hopk, hb6 hopk]
      exact hmem 22 32 (by decide) (by rw [setupRandomsAt_eq r hNe, hopk]; simp)⟩

theorem gamma_setupPublic_0_2_6 (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (hCompat : GhostAndSemMatchSetup interpretation r S g) (hNe : r.alice ≠ r.bob) :
    gamma interpretation S g (setupPublic r 0) = pubBytes interpretation (secretBytes r 0) ∧
    gamma interpretation S g (setupPublic r 2) = pubBytes interpretation (secretBytes r 1) ∧
    gamma interpretation S g (setupPublic r 6) = r.opaqueBytes (setupPublic r 6) := by
  obtain ⟨hp0, hp2, -⟩ := setupPublic_eq r hNe
  obtain ⟨hs0, hs1, -⟩ := gamma_setupSecret interpretation r S g hCompat hNe
  exact ⟨by rw [hp0, gamma_dhPk, hs0]; rfl, by rw [hp2, gamma_dhPk, hs1]; rfl,
    hCompat.2.1 r.pqpkPubTerm (by simp)⟩

/-! ## Symmetric Encryption, HMAC, and Message-Key Concretization -/

private theorem length_flatMap_toBEBytes : ∀ l : List (BitVec 32),
    (l.flatMap (toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | _ :: xs => by simp [List.flatMap_cons, toBEBytes, length_flatMap_toBEBytes xs]; omega

theorem length_hmacWith (F : ByteSpecs.ShaState → List (BitVec 8) → ByteSpecs.ShaState)
    (k m : List (BitVec 8)) : (hmacWith F k m).length = 32 := by
  unfold hmacWith sha256With; rw [length_flatMap_toBEBytes]; simp

section GammaKdf
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem gamma_whisperRatchet :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") =
      whisperRatchetBytes := by
  unfold DY.Libsignal.TripleRatchet.lit whisperRatchetBytes; rw [gamma_lit]

theorem gamma_hkdfBlock1 (prk info : DY.Bytes) :
    gamma interpretation S g (hkdfBlock1 prk info) =
      hkdfBlock1Bytes (sha256CompressFunction interpretation)
        (gamma interpretation S g prk) (gamma interpretation S g info) := by
  unfold hkdfBlock1 hkdfBlock1Bytes; rw [gamma_hmac, gamma_concat, gamma_litByte]; rfl

theorem gamma_hkdfBlock2 (prk info : DY.Bytes) :
    gamma interpretation S g (hkdfBlock2 prk info) =
      hkdfBlock2Bytes (sha256CompressFunction interpretation)
        (gamma interpretation S g prk) (gamma interpretation S g info) := by
  unfold hkdfBlock2 hkdfBlock2Bytes
  rw [gamma_hmac, gamma_concat, gamma_hkdfBlock1, gamma_concat, gamma_litByte]; rfl

private theorem gamma_hkdfBlock3_aux (prk info : DY.Bytes) :
    gamma interpretation S g (hkdfBlock3 prk info) =
      hkdfBlock3Bytes (sha256CompressFunction interpretation)
        (gamma interpretation S g prk) (gamma interpretation S g info) := by
  unfold hkdfBlock3 hkdfBlock3Bytes
  rw [gamma_hmac, gamma_concat, gamma_hkdfBlock2, gamma_concat, gamma_litByte]; rfl

theorem gamma_trMsgKeys_cipherKey (salt seed : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).cipherKey =
      trCipherKeyBytes (sha256CompressFunction interpretation)
        (gamma interpretation S g salt) (gamma interpretation S g seed) := by
  unfold DY.Libsignal.TripleRatchet.trMsgKeys trCipherKeyBytes
    DY.Libsignal.TripleRatchet.lit whisperMessageKeysBytes
  rw [gamma_hkdfBlock1, gamma_hmac, gamma_lit]

theorem gamma_trMsgKeys_iv (salt seed : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).iv =
      trIvBytes (sha256CompressFunction interpretation)
        (gamma interpretation S g salt) (gamma interpretation S g seed) := by
  unfold DY.Libsignal.TripleRatchet.trMsgKeys trIvBytes
    DY.Libsignal.TripleRatchet.lit whisperMessageKeysBytes
  rw [gamma_hkdfBlock3_aux, gamma_hmac, gamma_lit]

theorem gamma_trMsgKeys_macKey (salt seed : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).macKey =
      trMacKeyBytes (sha256CompressFunction interpretation)
        (gamma interpretation S g salt) (gamma interpretation S g seed) := by
  unfold DY.Libsignal.TripleRatchet.trMsgKeys trMacKeyBytes
    DY.Libsignal.TripleRatchet.lit whisperMessageKeysBytes
  rw [gamma_hkdfBlock2, gamma_hmac, gamma_lit]

theorem gamma_computeMac (macKey ikA ikB wire : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.computeMac macKey ikA ikB wire) =
      computeMacBytes (sha256CompressFunction interpretation)
        (gamma interpretation S g macKey) (gamma interpretation S g ikA)
        (gamma interpretation S g ikB) (gamma interpretation S g wire) := by
  unfold DY.Libsignal.TripleRatchet.computeMac computeMacBytes
  rw [gamma_trunc8, gamma_hmac, gamma_concat, gamma_concat]

end GammaKdf

/-! ## DH Agreement and Key-Schedule Commutation -/

theorem length_leBytes : ∀ n w, (leBytes n w).length = n := DY.Libsignal.Refinement.length_leBytes
theorem leValue_leBytes : ∀ n w, leValue ((leBytes n w).map BitVec.toNat) = w % 256 ^ n :=
  DY.Libsignal.Refinement.leValue_leBytes
theorem p25519_lt : p25519 < 2 ^ 255 := DY.Libsignal.Refinement.p25519_lt
theorem p25519_pos : 0 < p25519 := DY.Libsignal.Refinement.p25519_pos
theorem uOf_lt (b : HwBytes) : x25519UCoord b < p25519 := DY.Libsignal.Refinement.uOf_lt b
theorem uOf_leBytes (w : Nat) (hw : w < 2 ^ 256) :
    x25519UCoord (leBytes 32 w) = w % 2 ^ 255 % p25519 := DY.Libsignal.Refinement.uOf_leBytes w hw
theorem variantBytes_spec (b : HwBytes) (hb : b.length = 32) (v : Fin 4) :
    (variantBytes b v).length = 32 ∧ x25519UCoord (variantBytes b v) = x25519UCoord b :=
  DY.Libsignal.Refinement.variantBytes_spec b hb v

theorem gamma_agree (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pk sk : DY.Bytes) :
    gamma interpretation S g (agree pk sk) =
      (interpretation x25519AgreementSymbol
        [clamp (gamma interpretation S g sk), gamma interpretation S g pk]).getD [] := by
  unfold agree; rw [gamma_dh interpretation hEq]; unfold DY.X25519.normalizeX25519Key
  cases hview : pk.view? DY.X25519.Variant.SubF with
  | none => rfl
  | some v =>
    dsimp only
    have hpack : v.pack = pk := by
      have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk; simpa [hview] using hp
    have hgamma_pk : gamma interpretation S g pk = variantBytes (torsionShift interpretation
        (gamma interpretation S g v.key) v.torsion) v.variation := by
      rw [← hpack]; exact gamma_rec_eq interpretation S g (concretizeVariant interpretation) v
    rw [hgamma_pk]
    by_cases hlen : (gamma interpretation S g v.key).length = 32
    · have hlen' : (torsionShift interpretation (gamma interpretation S g v.key) v.torsion).length =
          32 := by
        unfold torsionShift
        split
        · exact hlen
        · split
          · split
            · rename_i _ _ hq; omega
            · exact hlen
          · exact hlen
      have hspec := variantBytes_spec _ hlen' v.variation
      rw [← hEq.x25519_agreement_torsion_invariant (clamp (gamma interpretation S g sk))
          (gamma interpretation S g v.key) v.torsion,
        hEq.x25519_agreement_reads_u_coordinate _ _ _ hlen' hspec.1 hspec.2.symm]
    · simp [torsionShift, variantBytes, hlen]

section GammaSched
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem gamma_pqxdhIkm (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes) :
    gamma interpretation S g (pqxdhIkm dh1 dh2 dh3 dh4 ss) =
      pqxdhIkmBytes (gamma interpretation S g dh1) (gamma interpretation S g dh2)
        (gamma interpretation S g dh3) (dh4.map (gamma interpretation S g))
        (gamma interpretation S g ss) := by
  have hdisc : gamma interpretation S g discontinuity = discontinuityBytes := by
    unfold discontinuity discontinuityBytes; rw [gamma_lit]; decide
  unfold pqxdhIkm pqxdhIkmBytes; cases dh4 <;> simp [gamma_concat, hdisc]

theorem gamma_pqxdhKdf (ikm : DY.Bytes) :
    let F := sha256CompressFunction interpretation
    let k := pqxdhKdf ikm
    let (rkB, ckB, pqrB) := pqxdhKdfBytes F (gamma interpretation S g ikm)
    gamma interpretation S g k.rk = rkB ∧ gamma interpretation S g k.ck = ckB ∧
    gamma interpretation S g k.pqr = pqrB := by
  have hzs : gamma interpretation S g zeroSalt = List.replicate 32 0#8 := by
    unfold zeroSalt; rw [gamma_lit]; decide
  have hlbl : gamma interpretation S g pqxdhLabel = pqxdhLabelBytes := by
    unfold pqxdhLabel DY.Libsignal.TripleRatchet.lit pqxdhLabelBytes; rw [gamma_lit]
  unfold pqxdhKdf pqxdhKdfBytes
  exact ⟨by rw [gamma_hkdfBlock1, gamma_hmac, hzs, hlbl],
    by rw [gamma_hkdfBlock2, gamma_hmac, hzs, hlbl],
    by rw [gamma_hkdfBlock3_aux, gamma_hmac, hzs, hlbl]⟩

end GammaSched

theorem gamma_createChain_snd (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (rk theirPk ourSk : DY.Bytes) :
    gamma interpretation S g (createChain rk theirPk ourSk).2 = createChainKeyBytes interpretation
        (gamma interpretation S g rk) (gamma interpretation S g theirPk)
        (gamma interpretation S g ourSk) := by
  have hcc : (createChain rk theirPk ourSk).2 =
      hkdfBlock2 (DY.Libsignal.TripleRatchet.hmac rk (agree theirPk ourSk))
        (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") := rfl
  rw [hcc, gamma_hkdfBlock2, gamma_hmac, gamma_agree interpretation hEq, gamma_whisperRatchet]; rfl

section GammaCkSpqr
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem gamma_kdfCk_fst (ck : DY.Bytes) :
    gamma interpretation S g (kdfCk ck).1 =
      hmacWith (sha256CompressFunction interpretation) (gamma interpretation S g ck) [0x02#8] := by
  unfold kdfCk; rw [gamma_hmac, gamma_litByte]; rfl

theorem gamma_kdfCk_snd (ck : DY.Bytes) :
    gamma interpretation S g (kdfCk ck).2 =
      hmacWith (sha256CompressFunction interpretation) (gamma interpretation S g ck) [0x01#8] := by
  unfold kdfCk; rw [gamma_hmac, gamma_litByte]; rfl

theorem gamma_chainKeyAt (ck : DY.Bytes) (n : Nat) :
    gamma interpretation S g (chainKeyAt ck n) =
      chainKeyAtBytes (sha256CompressFunction interpretation) (gamma interpretation S g ck) n := by
  induction n generalizing ck with
  | zero => rfl
  | succ n ih => simp only [chainKeyAt, chainKeyAtBytes]; rw [ih, gamma_kdfCk_fst]

end GammaCkSpqr

theorem consumeMessageKey_index_zero (rk ck : DY.Bytes) (counter : UInt32)
    (hle : counter.toNat ≤ maxForwardJumps) (rIdx : Nat := 0) :
    ∃ c' : RecvChain,
      consumeMessageKey { ratchetKey := rk, chainKey := ck, index := 0, rIdx := rIdx } counter =
        some ((kdfCk (chainKeyAt ck counter.toNat)).2, c') := by
  unfold consumeMessageKey
  have h1 : ¬ (counter < (0 : UInt32)) := fun hlt => Nat.not_lt_zero counter.toNat hlt
  have h2 : ¬ (counter.toNat - (0 : UInt32).toNat > maxForwardJumps) := by
    change ¬ (counter.toNat - 0 > maxForwardJumps); omega
  have h3 : counter ≠ u32Max := by
    rintro rfl; have : u32Max.toNat = 4294967295 := rfl; have : maxForwardJumps = 25000 := rfl; omega
  simp only [h1, h2, h3, ↓reduceIte]; exact ⟨_, rfl⟩

@[expose] def spqrSaltBytes (S : OpaqueSymbolSemantics) (pqr : HwBytes) (idx : UInt32) : HwBytes :=
  if idx = 0 then List.replicate 32 0#8 else spqrKeyBytes (S.chainKey pqr [0#8] (spqrIdxBytes idx))

section GammaSpqr
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem spqrEmptyMsg_false_of_gamma_ne_nil (pq : DY.Bytes)
    (hne : gamma interpretation S g pq ≠ []) : DY.Spqr.spqrEmptyMsg pq = false := by
  unfold DY.Spqr.spqrEmptyMsg
  cases hlit : DY.Literal.bytesToLiteral pq with
  | none => rfl
  | some ba =>
    dsimp only; rw [beq_eq_false_iff_ne]; intro hsz; apply hne
    have hpq : pq = DY.Literal.literalToBytes ba := by
      have hinv := DY.Literal.literalToBytes_bytesToLiteral pq; rwa [hlit] at hinv
    rw [hpq, gamma_lit]; unfold ofByteArray; simp [List.eq_nil_of_length_eq_zero hsz]

theorem gamma_spqrParams_a2b :
    gamma interpretation S g (DY.Spqr.encodeSpqrDirectionParams .a2b) = [0#8] := by
  unfold DY.Spqr.encodeSpqrDirectionParams; rw [gamma_lit]; decide

theorem gamma_spqrIdx (idx : UInt32) :
    gamma interpretation S g (DY.Spqr.encodeSpqrIndexTerm idx) = spqrIdxBytes idx := by
  unfold DY.Spqr.encodeSpqrIndexTerm spqrIdxBytes; rw [gamma_lit]

theorem spqrRecv_init_b2a_of_gamma_ne_nil (pqr pq : DY.Bytes) (idx : UInt32)
    (hne : gamma interpretation S g pq ≠ []) :
    ∃ st' salt : DY.Bytes,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit pqr (DY.Spqr.encodeSpqrDirectionParams .b2a)) pq idx =
        some (st', salt) ∧
      gamma interpretation S g salt = spqrSaltBytes S (gamma interpretation S g pqr) idx := by
  have hempty := spqrEmptyMsg_false_of_gamma_ne_nil interpretation S g pq hne
  refine ⟨({st := DY.Spqr.spqrInit pqr (DY.Spqr.encodeSpqrDirectionParams .b2a), msg := pq} :
      DY.Spqr.RecvState.SubF DY.Bytes).pack,
    if idx = 0 then DY.Spqr.zeroKey
    else DY.Spqr.spqrChainKey pqr (DY.Spqr.encodeSpqrDirectionParams .a2b)
      (DY.Spqr.encodeSpqrIndexTerm idx),
    by unfold DY.Spqr.spqrRecv; rw [hempty]
       simp [DY.Spqr.spqrInit, BytesView.view_pack, DY.Spqr.Direction.flip],
    by unfold spqrSaltBytes; split
       · exact gamma_zeroKey interpretation S g
       · rw [gamma_spqrChainKey, gamma_spqrParams_a2b, gamma_spqrIdx]⟩

end GammaSpqr

/-! ## KEM Decapsulation and Bob Pre-Key Salt, Seed, and MAC Soundness -/

theorem kemDecap_eq_some_iff (sk cipher ss : DY.Bytes) :
    errToOption (DY.PQKem.kemDecap sk cipher) = some ss →
    ∃ e : DY.Bytes, cipher = (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 ∧
      ss = (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2 :=
  Symbolic.Swarm.CREF.Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp

theorem gamma_kemSS_of_not_implicitReject
    (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (p : PreKeyFields) (x : PreKeyRep) (ct_wire : HwBytes)
    (hCompat : GhostAndSemMatchSetup interpretation r S g) (hNe : r.alice ≠ r.bob)
    (hnk : ¬ KyberMismatchOn interpretation r S g p x)
    (hct_p : p.kyberCiphertext = some (kyberKey ct_wire))
    (hct_len : ct_wire.length = 1568) (hct_x : gamma interpretation S g x.ct = ct_wire) :
    ∃ ss : DY.Bytes, (errToOption (DY.PQKem.kemDecap (setupSecret r 4) x.ct)).getD
        (DY.PQKem.kemRejKey (setupSecret r 4) x.ct) = ss ∧
      gamma interpretation S g ss = (kyberDecapsBytes interpretation r ct_wire).getD [] :=
  ⟨_, rfl, by
    have h := Symbolic.Swarm.CREF.Stage1Kyber.gamma_bobKemShare
      hNe hCompat hnk (hct_x.symm ▸ hct_p) (hct_x.symm ▸ hct_len)
    rwa [hct_x] at h⟩

@[expose] def ekBytes (p : PreKeyFields) : HwBytes := (p.baseKey.drop 1).take 32

@[expose] def bobExpectedMacBytes (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (p : PreKeyFields) (ct_wire : HwBytes) : HwBytes :=
  let F := sha256CompressFunction interpretation
  let ikABytes := pubBytes interpretation (secretBytes r 0)
  let ikBBytes := pubBytes interpretation (secretBytes r 1)
  let ikBskBytes := secretBytes r 1; let spkBytes := secretBytes r 2; let ek := ekBytes p
  let dh1 := dhAgreeBytes interpretation spkBytes ikABytes
  let dh2 := dhAgreeBytes interpretation ikBskBytes ek
  let dh3 := dhAgreeBytes interpretation spkBytes ek
  let dh4 := p.preKeyId.map (fun _ => dhAgreeBytes interpretation (secretBytes r 6) ek)
  let ss := (kyberDecapsBytes interpretation r ct_wire).getD []
  let (rk, _, pqr) := pqxdhKdfBytes F (pqxdhIkmBytes dh1 dh2 dh3 dh4 ss)
  let ck0 := createChainKeyBytes interpretation rk p.inner.senderRatchetKey.bytes.toList spkBytes
  let seed := recvSeedBytes F ck0 p.inner.counter.toNat
  let salt := spqrSaltBytes S pqr (preKeySpqrIndex p)
  computeMacBytes F (trMacKeyBytes F salt seed) (ecKey ikABytes) (ecKey ikBBytes)
    (p.message.take (p.message.length - 8))

@[expose] def bobSaltSeedBytes (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (p : PreKeyFields) (ct_wire : HwBytes) : HwBytes × HwBytes :=
  let F := sha256CompressFunction interpretation
  let ikABytes := pubBytes interpretation (secretBytes r 0)
  let ikBskBytes := secretBytes r 1; let spkBytes := secretBytes r 2; let ek := ekBytes p
  let dh1 := dhAgreeBytes interpretation spkBytes ikABytes
  let dh2 := dhAgreeBytes interpretation ikBskBytes ek
  let dh3 := dhAgreeBytes interpretation spkBytes ek
  let dh4 := p.preKeyId.map (fun _ => dhAgreeBytes interpretation (secretBytes r 6) ek)
  let ss := (kyberDecapsBytes interpretation r ct_wire).getD []
  let (rk, _, pqr) := pqxdhKdfBytes F (pqxdhIkmBytes dh1 dh2 dh3 dh4 ss)
  let ck0 := createChainKeyBytes interpretation rk p.inner.senderRatchetKey.bytes.toList spkBytes
  (spqrSaltBytes S pqr (preKeySpqrIndex p), recvSeedBytes F ck0 p.inner.counter.toNat)

@[expose] def bobSaltSeed (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep) :
    Option (DY.Bytes × DY.Bytes) := do
  let keys ← bobKeys r p x; let msg ← parseTrSignalMsg x.msg
  let (seed, _) ← consumeMessageKey (bobChain r keys msg) msg.counter
  let (_, salt) ← DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A) msg.pqRatchet
    (preKeySpqrIndex p)
  pure (salt, seed)

@[expose] def bobMac (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep) : Option DY.Bytes := do
  let keys ← bobKeys r p x; let msg ← parseTrSignalMsg x.msg
  let (seed, _) ← consumeMessageKey (bobChain r keys msg) msg.counter
  let (_, salt) ← DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A) msg.pqRatchet
    (preKeySpqrIndex p)
  let mk := trMsgKeys salt seed
  pure (computeMac mk.macKey (serializedIk (setupPublic r 0))
    (serializedIk (setupPublic r 2)) msg.wire)

theorem rep_ek_ct_gamma (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms' : List Move) (b : HwBytes) (p : PreKeyFields)
    (ct_wire : HwBytes) (x : PreKeyRep) (hp : parsePreKeyWire b = some p)
    (hct_p : p.kyberCiphertext = some (kyberKey ct_wire))
    (hx : x ∈ preKeyRepresentations interpretation r S g ms' b) :
    gamma interpretation S g x.ek = ekBytes p ∧ gamma interpretation S g x.ct = ct_wire ∧
    FaithfulInner interpretation S g x.msg p := by
  rcases hx with ⟨_, _, _, ⟨p₁, hp₁, hbk₁, hct₁, _⟩, p₂, hp₂, hFaith⟩
  cases hp.symm.trans hp₁; cases hp.symm.trans hp₂
  have hek : gamma interpretation S g x.ek = ekBytes p := by
    have hdrop := congrArg (List.drop 1) hbk₁; rw [List.drop_take] at hdrop; exact hdrop.symm
  have hct : gamma interpretation S g x.ct = ct_wire := by
    rw [hct_p] at hct₁; unfold kyberKey at hct₁
    injection hct₁ with hct₁; injection hct₁ with _ heq; exact heq.symm
  exact ⟨hek, hct, hFaith⟩

/-- Concretization of `bobSaltSeed` matches the byte-level handshake and initial receiving-chain
key schedule. -/
theorem bobSaltSeed_gamma (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (hCompat : GhostAndSemMatchSetup interpretation r S g) (used : Bool) (b : HwBytes)
    (p : PreKeyFields) (hp : parsePreKeyWire b = some p) (ct_wire : HwBytes)
    (hct_p : p.kyberCiphertext = some (kyberKey ct_wire)) (hct_len : ct_wire.length = 1568)
    (hopk : p.preKeyId = none ∨ (r.withOpk = true ∧ used = false ∧ p.preKeyId = some r.opkId))
    (hctr : p.inner.counter.toNat ≤ maxForwardJumps) (hpqne : p.inner.pqRatchet ≠ [])
    (ms' : List Move) (x : PreKeyRep) (hnk : ¬ KyberMismatchOn interpretation r S g p x)
    (hx : x ∈ preKeyRepresentations interpretation r S g ms' b) (msg : TRSignalMsg)
    (salt seed : DY.Bytes) (hparse0 : parseTrSignalMsg x.msg = some msg)
    (hss : bobSaltSeed r p x = some (salt, seed)) :
    gamma interpretation S g salt = (bobSaltSeedBytes interpretation r S p ct_wire).1 ∧
    gamma interpretation S g seed = (bobSaltSeedBytes interpretation r S p ct_wire).2 ∧
    gamma interpretation S g msg.ciphertext = p.inner.ciphertext := by
  have hNe : r.alice ≠ r.bob := hwf.1
  obtain ⟨hek_g, hct_g, msg₁, hparse, _, _, _, hcipher, hrk_g, hpq_g, hctr_eq, _⟩ :=
    rep_ek_ct_gamma interpretation r S g ms' b p ct_wire x hp hct_p hx
  cases Option.some.inj (hparse0.symm.trans hparse)
  obtain ⟨ss, hdec, hss_g⟩ := gamma_kemSS_of_not_implicitReject interpretation r S g p x ct_wire
    hCompat hNe hnk hct_p hct_len hct_g
  obtain ⟨_, hs1, hs2, _, hs6⟩ := gamma_setupSecret interpretation r S g hCompat hNe
  obtain ⟨hp0, _, _⟩ := gamma_setupPublic_0_2_6 interpretation r S g hCompat hNe
  let opk : Option DY.Bytes := p.preKeyId.map fun _ => setupSecret r 6
  set ikA := setupPublic r 0; set ikBsk := setupSecret r 1; set spk := setupSecret r 2
  set ikm := pqxdhIkm (agree ikA spk) (agree x.ek ikBsk) (agree x.ek spk) (opk.map (agree x.ek ·)) ss
  set keys := pqxdhKdf ikm
  have hopk_g : Option.map (gamma interpretation S g) (Option.map (agree x.ek ·) opk) =
      p.preKeyId.map fun _ => dhAgreeBytes interpretation (secretBytes r 6) (ekBytes p) := by
    rcases hopk with hnone | ⟨hw, _, hsome⟩
    · simp [opk, hnone]
    · simp [opk, hsome, gamma_agree interpretation hEq, hs6 hw, hek_g, dhAgreeBytes]
  have hbobKeys : bobKeys r p x = some keys := by
    unfold bobKeys
    rcases hopk with hnone | ⟨hw, _, hsome⟩ <;> simp [opk, keys, ikm, ikA, ikBsk, spk, *]
  obtain ⟨_, hcmk⟩ := consumeMessageKey_index_zero msg.ratchetKey
    (createChain keys.rk msg.ratchetKey spk).2 msg.counter (hctr_eq ▸ hctr) 2
  obtain ⟨_, salt₀, hspqr, hsalt_g⟩ := spqrRecv_init_b2a_of_gamma_ne_nil interpretation S g
    keys.pqr msg.pqRatchet (preKeySpqrIndex p) (hpq_g.symm ▸ hpqne)
  have hbss : bobSaltSeed r p x =
      some (salt₀, (kdfCk (chainKeyAt (createChain keys.rk msg.ratchetKey spk).2
        msg.counter.toNat)).2) := by
    unfold bobSaltSeed; simp only [hbobKeys, hparse0, Bind.bind, Option.bind, Pure.pure, bobChain]
    rw [hcmk]; dsimp only; rw [hspqr]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hbss.symm.trans hss))
  have hikm_g : gamma interpretation S g ikm =
      pqxdhIkmBytes
        (dhAgreeBytes interpretation (secretBytes r 2) (pubBytes interpretation (secretBytes r 0)))
        (dhAgreeBytes interpretation (secretBytes r 1) (ekBytes p))
        (dhAgreeBytes interpretation (secretBytes r 2) (ekBytes p))
        (p.preKeyId.map fun _ => dhAgreeBytes interpretation (secretBytes r 6) (ekBytes p))
        ((kyberDecapsBytes interpretation r ct_wire).getD []) := by
    rw [gamma_pqxdhIkm, hopk_g, gamma_agree interpretation hEq _ _ ikA spk,
      gamma_agree interpretation hEq _ _ x.ek ikBsk,
      gamma_agree interpretation hEq _ _ x.ek spk, hp0, hs1, hs2, hek_g, hss_g]; rfl
  obtain ⟨hrk_kdf, _, hpqr_kdf⟩ := by
    have hk := gamma_pqxdhKdf interpretation S g ikm; dsimp only at hk; rwa [hikm_g] at hk
  refine ⟨by rw [hsalt_g, hpqr_kdf]; rfl, ?_, hcipher⟩
  rw [gamma_kdfCk_snd, gamma_chainKeyAt, hctr_eq,
    gamma_createChain_snd interpretation hEq, hrk_kdf, hrk_g, hs2]; rfl

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Comparse DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet
  (RecvChain setRecvChain consumeMessageKey kdfCk createChain)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst run_bind_snd)

namespace RecvDecStep

/-! ## Key-Length and Identity-Key Trace Predicates -/

def IsKey32 (u : DY.Bytes) : Prop :=
  ∀ (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost),
    (gamma interpretation S g u).length = 32

private theorem isKey32_of_hmac {u : DY.Bytes}
    (h : ∀ i S g, ∃ F k d, gamma i S g u = CryptoGames.HMAC.hmacWith F k d) : IsKey32 u :=
  fun i S g => let ⟨F, k, d, heq⟩ := h i S g; heq ▸ CryptoVerification.LibsignalSpqrV1.length_hmacWith F k d

private theorem isKey32_pqxdhKdf_ck (ikm : DY.Bytes) :
    IsKey32 (DY.Libsignal.PQXDH.pqxdhKdf ikm).ck :=
  isKey32_of_hmac fun i S g => ⟨_, _, _, (gamma_pqxdhKdf i S g ikm).2.1⟩

private theorem isKey32_createChain_fst (rk pk sk : DY.Bytes) :
    IsKey32 (createChain rk pk sk).1 :=
  isKey32_of_hmac fun i S g => ⟨_, _, _, gamma_hkdfBlock1 i S g _ _⟩

private theorem isKey32_createChain_snd (rk pk sk : DY.Bytes) :
    IsKey32 (createChain rk pk sk).2 :=
  isKey32_of_hmac fun i S g => ⟨_, _, _, gamma_hkdfBlock2 i S g _ _⟩

private theorem isKey32_consumeMessageKey {c c' : RecvChain} {ctr : UInt32} {seed : DY.Bytes}
    (hcm : consumeMessageKey c ctr = some (seed, c')) : IsKey32 c'.chainKey := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm; exact isKey32_of_hmac fun i S g => ⟨_, _, _, gamma_kdfCk_fst i S g _⟩

private theorem isKey32_setRecvChain {recv : List RecvChain} {c' : RecvChain}
    (hr : ∀ c ∈ recv, IsKey32 c.chainKey) (hc' : IsKey32 c'.chainKey) :
    ∀ c ∈ setRecvChain recv c', IsKey32 c.chainKey := fun c hc => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  by_cases h : (x.ratchetKey == c'.ratchetKey) = true <;> simp [h]
  · exact hc'
  · exact hr x hx

private def IkPkIsInit (pk : DY.Bytes) : Prop :=
  pk = dhPk (randTerm 0 32) ∨ pk = dhPk (randTerm 5 32)

private def TrStateIkInit (st : TRState) : Prop :=
  (st.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 0 32)) ∨
   st.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 5 32))) ∧
  (st.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 0 32)) ∨
   st.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 5 32))) ∧
  IsKey32 st.rk ∧ (∀ c ∈ st.recv, IsKey32 c.chainKey)

private def ikiSpec : EntrySpec where
  Bound _ := True
  PTR _ _ _ st := TrStateIkInit st
  PPQ _ _ _ st := st.kind = .identity → IkPkIsInit (dhPk st.sk)
  PEv _ _ ev := ∀ p ikPk vkPk honest, ev = .IdentityRegistered p ikPk vkPk honest → IkPkIsInit ikPk
  bound_le _ h := h
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem ik_ser_or {pk : DY.Bytes} (h : IkPkIsInit pk) :
    DY.Libsignal.PQXDH.serializedIk pk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 0 32)) ∨
    DY.Libsignal.PQXDH.serializedIk pk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 5 32)) :=
  h.imp (congrArg DY.Libsignal.PQXDH.serializedIk) (congrArg DY.Libsignal.PQXDH.serializedIk)

private theorem isKey32_recvHalfStep {dr : TripleRatchet.DRState} {pk rk1 : DY.Bytes}
    {c : RecvChain} (hhalf : recvHalfStep dr pk = some (rk1, c)) : IsKey32 c.chainKey := by
  unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
  cases hhalf; exact isKey32_createChain_snd _ _ _

private theorem ikiHooks : MoveHooks ikiSpec :=
  { nonReg := fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim
    aliceStart := fun _ a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        a b idStateIdx regIdxB bh
        fun _ _ _ o _ _ _ hppq _ hpev _ _ _ hikA _ hag _ _ _ _ _ => by
          have hck : IsKey32 o.keys.ck := by
            unfold DY.Libsignal.PQXDH.aliceAgreement at hag
            simp only [Prod.mk.injEq] at hag
            rw [← hag.2]; exact isKey32_pqxdhKdf_ck _
          refine ⟨ik_ser_or (hikA ▸ hppq rfl), ik_ser_or (hpev _ _ _ _ rfl),
            isKey32_createChain_fst _ _ _, fun c hc => ?_⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact hck
    bobStart := fun _ b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        b a kh regIdxA mh pqIdx spqrMsgIdx
        fun _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ hppq_ik _ _ _ _ _ _ hpev _ _ _ hikB _ _ _ _
            hhalf hcm _ _ _ _ _ =>
          ⟨ik_ser_or (hikB ▸ hppq_ik rfl), ik_ser_or (hpev _ _ _ _ rfl),
           isKey32_createChain_fst _ _ _,
           isKey32_setRecvChain (fun x hx => by
             have hx' := List.mem_of_mem_drop hx; simp at hx'; subst hx'
             exact isKey32_recvHalfStep hhalf) (isKey32_consumeMessageKey hcm)⟩
    encrypt := fun _ _ _ _ _ _ _ hst _ _ => hst
    noRatchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hcm _ _ =>
      ⟨hst.1, hst.2.1, hst.2.2.1, isKey32_setRecvChain hst.2.2.2 (isKey32_consumeMessageKey hcm)⟩
    ratchet := fun _ _ _ _ _ _ _ c _ _ _ _ _ _ hst _ _ _ hhalf hcm _ _ =>
      ⟨hst.1, hst.2.1, isKey32_createChain_fst _ _ _,
       isKey32_setRecvChain (fun x hx => by
         rcases List.mem_append.mp (List.mem_of_mem_drop hx) with h1 | h2
         · exact hst.2.2.2 x h1
         · simp at h2; subst h2; exact isKey32_recvHalfStep hhalf) (isKey32_consumeMessageKey hcm)⟩
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ => hst }

private theorem traceIkInit_registerIdentity_at {tr : ExecTrace} (p : Participant)
    (htr : ikiSpec.TraceOk tr) (hlen : tr.length = 0 ∨ tr.length = 5) :
    ikiSpec.TraceOk ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val :=
  (TracefulAt.registerIdentity_of (S := ikiSpec) p
    (fun _ _ _ _ _ _ _ h => by
      injection h with _ hik; subst hik
      exact hlen.imp (congrArg fun k => dhPk (randTerm k 32)) (congrArg fun k => dhPk (randTerm k 32)))
    (fun _ _ _ _ => hlen.imp (congrArg fun k => dhPk (randTerm k 32))
      (congrArg fun k => dhPk (randTerm k 32)))
    htr trivial).1

private theorem traceIkInit_setupTrace (r₀ : ProtocolSetup) (hNe : r₀.alice ≠ r₀.bob) :
    ikiSpec.TraceOk (setupTrace r₀) := by
  have htr1 : ikiSpec.TraceOk (setupTr1 r₀.alice) :=
    (runs_registerIdentity_a r₀.alice).2 ▸
      traceIkInit_registerIdentity_at r₀.alice (EntrySpec.TraceOk.nil ikiSpec)
        (.inl DY.Trace.length_eq_1)
  have htr2 : ikiSpec.TraceOk (setupTr2 r₀.alice r₀.bob) :=
    (runs_registerIdentity_b hNe).2 ▸
      traceIkInit_registerIdentity_at r₀.bob htr1
        (.inr (by simp [setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]))
  have htr3 : ikiSpec.TraceOk (setupTr3 r₀.alice r₀.bob) :=
    (runs_genSignedPrekey r₀.alice r₀.bob).2 ▸
      (TracefulAt.genSignedPrekey_of (S := ikiSpec) r₀.bob 9
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htr2 trivial).1
  have htr4 : ikiSpec.TraceOk (setupTr4 r₀.alice r₀.bob) :=
    (runs_genPQPrekey r₀.alice r₀.bob).2 ▸
      (TracefulAt.genPQPrekey_of (S := ikiSpec) r₀.bob 9
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htr3 trivial).1
  have htr5 : ikiSpec.TraceOk (setupTr5 r₀.alice r₀.bob) :=
    (runs_genOneTimePrekey r₀.alice r₀.bob).2 ▸
      (TracefulAt.genOneTimePrekey_of (S := ikiSpec) r₀.bob
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htr4 trivial).1
  rw [setupTrace_eq r₀ hNe]; cases r₀.withOpk <;> assumption

/-! ## Stored-State Theorem -/

/-- Identity-key provenance and 32-byte root/receiver-chain key lengths for a stored `TRState`. -/
structure TrStateRkCkIk (r₀ : ProtocolSetup) (st : TRState) : Prop where
  myIk : st.myIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 0) ∨
    st.myIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 2)
  peerIk : st.peerIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 0) ∨
    st.peerIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 2)
  rk_len : ∀ (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost),
    ProtocolSetupWF r₀ → GhostAndSemMatchSetup interpretation r₀ S g →
    (gamma interpretation S g st.rk).length = 32
  recv_ck_len : ∀ (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost),
    ProtocolSetupWF r₀ → GhostAndSemMatchSetup interpretation r₀ S g →
    ∀ c ∈ st.recv, (gamma interpretation S g c.chainKey).length = 32

theorem trStateRkCkIk_of_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState} (hrun : ModelRun r₀ ms)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) :
    TrStateRkCkIk r₀ st := by
  have hNe := Symbolic.Swarm.CREF.TR.FreshSigma.alice_ne_bob_of_modelRun hrun
  have htr_ik : ikiSpec.TraceOk (runTraceMoves r₀ ms) := by
    rw [runTraceMoves, runMoves, setupMove_next_nil]
    exact ikiSpec.runMoves_nonSetup_of (fun _ _ hm h _ => ikiHooks.move_next_nonSetup hm h trivial)
      ms (setupTrace r₀) hrun.2.1 (traceIkInit_setupTrace r₀ hNe) trivial
  have hik := ((TracefulAt.getLocalState_tr (S := ikiSpec) p stateIdx htr_ik trivial).2 st hst).2.2
  have hpub0 : setupPublic r₀ 0 = dhPk (randTerm 0 32) := by
    rw [(setupPublic_eq r₀ hNe).1, (setupSecret_eq r₀ hNe).1]
  have hpub2 : setupPublic r₀ 2 = dhPk (randTerm 5 32) := by
    rw [(setupPublic_eq r₀ hNe).2.1, (setupSecret_eq r₀ hNe).2.1]
  exact ⟨by rw [hpub0, hpub2]; exact hik.1, by rw [hpub0, hpub2]; exact hik.2.1,
    fun i S g _ _ => hik.2.2.1 i S g, fun i S g _ _ c hc => hik.2.2.2 c hc i S g⟩

end RecvDecStep

end Symbolic.Swarm.CREF.TR
