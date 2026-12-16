/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec

/-!
# Shared Base for `DirBridge`: `CliSpecDirReadEquivTotal`, Protobuf Rewrapper & `wkgAdv`

Provides the shared definitions and lemmas used by `DirBridgeHopA`, `DirBridgeHopB`, and
`DirBridge`:
1. `CliSpecDirReadEquivTotal` (total `FsReadEquiv` spec on the 5-clause `CliSpecPqxdh` domain);
2. Constructive protobuf `SessionRecord` extras rewrapper `rewrapSessionRecord` and roundtrip
   `rewrapSessionRecord_encodeRecordUnderExtras`;
3. Black-box `keygen` ↔ legacy CLI wrapper adversary `wkgHandle` / `wkgAdv` and its query-bound
   preservation theorem `wkgAdv_perInstanceBounded`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase

open OracleComp OracleSpec
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (GhostState PublicKey)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey decodeVarint encodeKey encodeVarint)
open LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec (decodeKey_encodeKey decodeVarint_encodeVarint encodeVarint_ne_nil)
open CryptoVerification.E2E (
  Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded PEParams PreKeyBundleFields
  PreKeyMessageFields RecordExtras bhDecodePreKeyMsgE bhDrvSessionInitPrin? bhExpectedPreKeyMsg
  bhInitRegId bhPartneredInnerBytes bytesField cliGameSpec encPendingKyberX encPendingPreKeyX
  encReceiverChain encSenderChain encStateUnderExtras encodeRecordUnderExtras initiateTapeLen
  kyberKey lenField msgField shortCiphertext u8Vec uint32Field wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  CliRun FsReadEquiv Inputs InputsFsValid OutcomeDirReadEquiv PksmRejectedAt PqParty PqSessionMatches
  PqxdhPartyInSpecDomain cliProcessInputs filesOf pqInitInputs pqRecvInputs pqSendInputs
  stdinCapBytes
)

/-! ## 1. Total `FsReadEquiv` specification seam -/

/-- Total `FsReadEquiv` preservation satisfied by `patchRunWithKeygen`, scoped to the exact
6-clause domain of `CliSpecPqxdh` (definitionally matching `KeygenPatchRun.CliPqxdhSpecInputs`). -/
@[expose] def CliSpecDirReadEquivTotal (run₀ : CliRun) (W : PEParams) : Prop :=
  ∀ i₁ i₂ : Inputs,
    (∃ st : PqParty, PqxdhPartyInSpecDomain W st ∧
      ((st.session = none ∧
          ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
            i₁ = pqInitInputs W st b t) ∨
        (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
          m.length < 2 ^ 32 ∧ i₁ = pqSendInputs W st m r) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ i₁ = pqRecvInputs W st (wireWhisper :: c) rc) ∨
        (∃ (m : PreKeyMessageFields) (rc : BitVec 256),
          m.inner.length + 2048 < 2 ^ 32 ∧
          (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) ∧
          i₁ = pqRecvInputs W st (wirePrekey :: m.bytes) rc) ∨
        (∃ (c : List (BitVec 8)) (rc : BitVec 256),
          c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧ c.head? ≠ some wirePrekey ∧
          i₁ = pqRecvInputs W st c rc) ∨
        (∃ (body : List (BitVec 8)) (rc : BitVec 256),
          body.length < 2 ^ 32 ∧ PksmRejectedAt st body ∧
          i₁ = pqRecvInputs W st (wirePrekey :: body) rc))) →
    InputsFsValid i₂ →
    i₁.argv = i₂.argv →
    i₁.stdin = i₂.stdin →
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
                (Arm64.Process.initFsState (cliProcessInputs i₂)) →
    ∃ o₁ o₂,
      run₀ i₁ = some o₁ ∧
      run₀ i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂

/-! ## 2. Protobuf `SessionRecord` extras rewrapper -/

@[expose] def scanSessionFields :
    ℕ → Bytes → Bytes × Bool × Bytes → Option (Bytes × Bool × Bytes)
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | fuel + 1, bs@(_ :: _), acc =>
      match decodeKey bs with
      | none => none
      | some ((tag, wt), rest) =>
          let next? : Option Bytes :=
            match wt with
            | .varint => (decodeVarint rest).map Prod.snd
            | .lengthDelimited =>
                match decodeVarint rest with
                | none => none
                | some (len, rest1) =>
                    if rest1.length < len.toNat then none
                    else some (rest1.drop len.toNat)
            | _ => none
          match next? with
          | none => none
          | some rest' =>
              let rawField := bs.take (bs.length - rest'.length)
              let acc' :=
                if tag ≤ 7 then (acc.1 ++ rawField, acc.2.1, acc.2.2)
                else if tag == 9 then (acc.1, true, acc.2.2)
                else if tag ≤ 14 then acc
                else (acc.1, acc.2.1, acc.2.2 ++ rawField)
              scanSessionFields fuel rest' acc'

@[expose] def rewrapSessionRecord (x1 : RecordExtras) (raw : Bytes) : Bytes :=
  match decodeKey raw with
  | some ((1, .lengthDelimited), rest1) =>
      match decodeVarint rest1 with
      | some (len, rest2) =>
          if rest2.length == len.toNat then
            match scanSessionFields rest2.length rest2 ([], false, []) with
            | some (pre, hasPend, suf) =>
                msgField 1 (some (pre ++
                  msgField 9 (if hasPend then some (encPendingPreKeyX x1.pending) else none) ++
                  uint32Field 10 x1.remoteRegistrationId ++
                  uint32Field 11 x1.localRegistrationId ++
                  bytesField 13 x1.aliceBaseKey ++
                  msgField 14 (if hasPend then x1.kyber.map encPendingKyberX else none) ++
                  suf))
            | none => raw
          else raw
      | none => raw
  | _ => raw

private def ScanTo (bs : Bytes) (acc r : Bytes × Bool × Bytes) : Prop :=
  ∀ n, bs.length ≤ n → scanSessionFields n bs acc = some r

private theorem scanTo_nil (acc : Bytes × Bool × Bytes) : ScanTo [] acc acc := by
  intro n _
  cases n <;> rfl

private theorem scanTo_varint_field (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28) (v : BitVec 64)
    (rest : Bytes) (acc r : Bytes × Bool × Bytes) :
    let f := encodeKey t .varint ++ encodeVarint v
    let acc' :=
      if t ≤ 7 then (acc.1 ++ f, acc.2.1, acc.2.2)
      else if t == 9 then (acc.1, true, acc.2.2)
      else if t ≤ 14 then acc
      else (acc.1, acc.2.1, acc.2.2 ++ f)
    ScanTo rest acc' r → ScanTo (f ++ rest) acc r := by
  intro f acc' hrest n hn
  have hkey_ne : encodeKey t .varint ≠ [] := encodeVarint_ne_nil _
  have hf_ne : f ≠ [] := by
    intro h
    exact hkey_ne (List.append_eq_nil_iff.mp h).1
  have hf_pos : 1 ≤ f.length := List.length_pos_iff.mpr hf_ne
  cases n with
  | zero =>
      simp only [List.length_append] at hn
      omega
  | succ fuel =>
      cases hbs : f ++ rest with
      | nil =>
          exact absurd (List.append_eq_nil_iff.mp hbs).1 hf_ne
      | cons b tl =>
          unfold scanSessionFields
          rw [← hbs]
          have hassoc : f ++ rest = encodeKey t .varint ++ (encodeVarint v ++ rest) := by
            simp [f, List.append_assoc]
          rw [hassoc, decodeKey_encodeKey t .varint (encodeVarint v ++ rest) h1 h2]
          dsimp only
          rw [decodeVarint_encodeVarint v rest]
          simp only [Option.map_some]
          rw [← hassoc]
          have htake : (f ++ rest).take ((f ++ rest).length - rest.length) = f := by
            simp
          rw [htake]
          exact hrest fuel (by simp only [List.length_append] at hn; omega)

private theorem scanTo_len_field (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (payload rest : Bytes) (hlen : payload.length < 2 ^ 64)
    (acc r : Bytes × Bool × Bytes) :
    let f := lenField t payload
    let acc' :=
      if t ≤ 7 then (acc.1 ++ f, acc.2.1, acc.2.2)
      else if t == 9 then (acc.1, true, acc.2.2)
      else if t ≤ 14 then acc
      else (acc.1, acc.2.1, acc.2.2 ++ f)
    ScanTo rest acc' r → ScanTo (f ++ rest) acc r := by
  intro f acc' hrest n hn
  have hkey_ne : encodeKey t .lengthDelimited ≠ [] := encodeVarint_ne_nil _
  have hf_ne : f ≠ [] := by
    intro h
    have h1' := (List.append_eq_nil_iff.mp h).1
    exact hkey_ne (List.append_eq_nil_iff.mp h1').1
  have hf_pos : 1 ≤ f.length := List.length_pos_iff.mpr hf_ne
  cases n with
  | zero =>
      simp only [List.length_append] at hn
      omega
  | succ fuel =>
      cases hbs : f ++ rest with
      | nil =>
          exact absurd (List.append_eq_nil_iff.mp hbs).1 hf_ne
      | cons b tl =>
          unfold scanSessionFields
          rw [← hbs]
          have hassoc : f ++ rest =
              encodeKey t .lengthDelimited ++
                (encodeVarint (BitVec.ofNat 64 payload.length) ++ (payload ++ rest)) := by
            simp [f, lenField, List.append_assoc]
          rw [hassoc, decodeKey_encodeKey t .lengthDelimited _ h1 h2]
          dsimp only
          rw [decodeVarint_encodeVarint _ (payload ++ rest)]
          dsimp only
          have htoNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt hlen
          rw [htoNat]
          have hnotlt : ¬ ((payload ++ rest).length < payload.length) := by
            rw [List.length_append]; omega
          simp only [hnotlt, ↓reduceIte, List.drop_left]
          rw [← hassoc]
          have htake : (f ++ rest).take ((f ++ rest).length - rest.length) = f := by
            simp
          rw [htake]
          exact hrest fuel (by simp only [List.length_append] at hn; omega)

private theorem scanTo_uint32Field_le7 (t : ℕ) (h1 : 1 ≤ t) (h7 : t ≤ 7) (v : BitVec 32)
    (rest : Bytes) (pre : Bytes) (pend : Bool) (suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (pre ++ uint32Field t v, pend, suf) r) :
    ScanTo (uint32Field t v ++ rest) (pre, pend, suf) r := by
  unfold uint32Field at hrest ⊢
  by_cases hv : v = 0
  · simpa [hv] using hrest
  · simp only [hv, ↓reduceIte] at hrest ⊢
    have hstep := scanTo_varint_field t h1 (by omega) (v.setWidth 64) rest (pre, pend, suf) r
    simp only [h7, ↓reduceIte] at hstep
    exact hstep hrest

private theorem scanTo_uint32Field_drop (t : ℕ) (h10 : 10 ≤ t) (h14 : t ≤ 14) (v : BitVec 32)
    (rest : Bytes) (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest acc r) :
    ScanTo (uint32Field t v ++ rest) acc r := by
  unfold uint32Field
  by_cases hv : v = 0
  · simpa [hv] using hrest
  · simp only [hv, ↓reduceIte]
    have hstep := scanTo_varint_field t (by omega) (by omega) (v.setWidth 64) rest acc r
    have hnot7 : ¬ (t ≤ 7) := by omega
    have hne9 : (t == 9) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hnot7, hne9, h14, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hstep hrest

private theorem scanTo_bytesField_le7 (t : ℕ) (h1 : 1 ≤ t) (h7 : t ≤ 7) (v rest : Bytes)
    (hlen : v.length < 2 ^ 64) (pre : Bytes) (pend : Bool) (suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (pre ++ bytesField t v, pend, suf) r) :
    ScanTo (bytesField t v ++ rest) (pre, pend, suf) r := by
  unfold bytesField at hrest ⊢
  by_cases hv : v = []
  · simpa [hv] using hrest
  · simp only [hv, ↓reduceIte] at hrest ⊢
    have hstep := scanTo_len_field t h1 (by omega) v rest hlen (pre, pend, suf) r
    simp only [h7, ↓reduceIte] at hstep
    exact hstep hrest

private theorem scanTo_bytesField_drop (t : ℕ) (h10 : 10 ≤ t) (h14 : t ≤ 14) (v rest : Bytes)
    (hlen : v.length < 2 ^ 64) (acc r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest acc r) :
    ScanTo (bytesField t v ++ rest) acc r := by
  unfold bytesField
  by_cases hv : v = []
  · simpa [hv] using hrest
  · simp only [hv, ↓reduceIte]
    have hstep := scanTo_len_field t (by omega) (by omega) v rest hlen acc r
    have hnot7 : ¬ (t ≤ 7) := by omega
    have hne9 : (t == 9) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hnot7, hne9, h14, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hstep hrest

private theorem scanTo_bytesField_ge15 (t : ℕ) (h15 : 15 ≤ t) (h28 : t < 2 ^ 28) (v rest : Bytes)
    (hlen : v.length < 2 ^ 64) (pre : Bytes) (pend : Bool) (suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (pre, pend, suf ++ bytesField t v) r) :
    ScanTo (bytesField t v ++ rest) (pre, pend, suf) r := by
  unfold bytesField at hrest ⊢
  by_cases hv : v = []
  · simpa [hv] using hrest
  · simp only [hv, ↓reduceIte] at hrest ⊢
    have hstep := scanTo_len_field t (by omega) h28 v rest hlen (pre, pend, suf) r
    have hnot7 : ¬ (t ≤ 7) := by omega
    have hne9 : (t == 9) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hnot14 : ¬ (t ≤ 14) := by omega
    simp only [hnot7, hne9, hnot14, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hstep hrest

private theorem scanTo_msgField_le7 (t : ℕ) (h1 : 1 ≤ t) (h7 : t ≤ 7) (opt : Option Bytes)
    (rest : Bytes) (hlen : ∀ b, opt = some b → b.length < 2 ^ 64)
    (pre : Bytes) (pend : Bool) (suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (pre ++ msgField t opt, pend, suf) r) :
    ScanTo (msgField t opt ++ rest) (pre, pend, suf) r := by
  cases opt with
  | none => simpa [msgField] using hrest
  | some b =>
      simp only [msgField] at hrest ⊢
      have hstep := scanTo_len_field t h1 (by omega) b rest (hlen b rfl) (pre, pend, suf) r
      simp only [h7, ↓reduceIte] at hstep
      exact hstep hrest

private theorem scanTo_msgField_tag9 (opt : Option Bytes) (rest : Bytes)
    (hlen : ∀ b, opt = some b → b.length < 2 ^ 64)
    (pre suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest (pre, opt.isSome, suf) r) :
    ScanTo (msgField 9 opt ++ rest) (pre, false, suf) r := by
  cases opt with
  | none => simpa [msgField] using hrest
  | some b =>
      simp only [msgField, Option.isSome_some] at hrest ⊢
      have hstep := scanTo_len_field 9 (by omega) (by omega) b rest (hlen b rfl) (pre, false, suf) r
      simp only [show ¬ (9 ≤ 7) by omega, ↓reduceIte, beq_self_eq_true] at hstep
      exact hstep hrest

private theorem scanTo_msgField_drop (t : ℕ) (h10 : 10 ≤ t) (h14 : t ≤ 14) (opt : Option Bytes)
    (rest : Bytes) (hlen : ∀ b, opt = some b → b.length < 2 ^ 64)
    (acc r : Bytes × Bool × Bytes) (hrest : ScanTo rest acc r) :
    ScanTo (msgField t opt ++ rest) acc r := by
  cases opt with
  | none => simpa [msgField] using hrest
  | some b =>
      simp only [msgField]
      have hstep := scanTo_len_field t (by omega) (by omega) b rest (hlen b rfl) acc r
      have hnot7 : ¬ (t ≤ 7) := by omega
      have hne9 : (t == 9) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hnot7, hne9, h14, Bool.false_eq_true, ↓reduceIte] at hstep
      exact hstep hrest

private theorem scanTo_receiverChains
    (cs : List CryptoGames.LibsignalSession.ReceiverChain) (rest : Bytes)
    (hlen : (cs.map fun c => lenField 7 (encReceiverChain c)).flatten.length < 2 ^ 64)
    (pre : Bytes) (pend : Bool) (suf : Bytes) (r : Bytes × Bool × Bytes)
    (hrest : ScanTo rest
      (pre ++ (cs.map fun c => lenField 7 (encReceiverChain c)).flatten, pend, suf) r) :
    ScanTo ((cs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest)
      (pre, pend, suf) r := by
  induction cs generalizing pre with
  | nil => simpa using hrest
  | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hlen hrest ⊢
      have hc_lt : (encReceiverChain c).length < 2 ^ 64 := by
        simp only [lenField, List.length_append] at hlen
        omega
      have hcs_lt : (cs.map fun c => lenField 7 (encReceiverChain c)).flatten.length < 2 ^ 64 := by
        simp only [List.length_append] at hlen
        omega
      have hstep := scanTo_len_field 7 (by omega) (by omega) (encReceiverChain c)
        ((cs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest) hc_lt
        (pre, pend, suf) r
      simp only [le_refl, ↓reduceIte] at hstep
      exact hstep (ih hcs_lt (pre ++ lenField 7 (encReceiverChain c)) (by
        simpa [List.append_assoc] using hrest))

private theorem bytesField_inner_length_le (t : ℕ) (v : Bytes) :
    v.length ≤ (bytesField t v).length := by
  unfold bytesField
  by_cases hv : v = []
  · simp [hv]
  · simp only [hv, ↓reduceIte, lenField, List.length_append]
    omega

private theorem msgField_inner_length_le (t : ℕ) {opt : Option Bytes} {b : Bytes}
    (h : opt = some b) : b.length ≤ (msgField t opt).length := by
  subst h
  simp only [msgField, lenField, List.length_append]
  omega

theorem rewrapSessionRecord_encodeRecordUnderExtras (x0 x1 : RecordExtras)
    (g : GhostState Bytes) (hlen : (encStateUnderExtras x0 g.session).length < 2 ^ 64) :
    rewrapSessionRecord x1 (encodeRecordUnderExtras (fun _ => x0) g) =
      encodeRecordUnderExtras (fun _ => x1) g := by
  set st := g.session
  set s0 := encStateUnderExtras x0 st
  set pre :=
    uint32Field 1 st.sessionVersion ++
    bytesField 2 st.localIdentity.serialize ++
    bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []) ++
    bytesField 4 (keyToBytes32 st.rootKey) ++
    uint32Field 5 st.previousCounter ++
    msgField 6 (st.senderChain.map encSenderChain) ++
    (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten
  set suf := bytesField 15 st.pqRatchetState
  have hs0_len : s0.length < 2 ^ 64 := hlen
  have hL2 : st.localIdentity.serialize.length < 2 ^ 64 := by
    have h1 := bytesField_inner_length_le 2 st.localIdentity.serialize
    have h2 : (bytesField 2 st.localIdentity.serialize).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL3 : ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []).length < 2 ^ 64 := by
    have h1 := bytesField_inner_length_le 3
      ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD [])
    have h2 : (bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD [])).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL4 : (keyToBytes32 st.rootKey).length < 2 ^ 64 := by
    have h1 := bytesField_inner_length_le 4 (keyToBytes32 st.rootKey)
    have h2 : (bytesField 4 (keyToBytes32 st.rootKey)).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL6 : ∀ b, st.senderChain.map encSenderChain = some b → b.length < 2 ^ 64 := by
    intro b hb
    have h1 := msgField_inner_length_le 6 hb
    have h2 : (msgField 6 (st.senderChain.map encSenderChain)).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL7 : (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten.length < 2 ^ 64 := by
    have h2 : (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten.length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL9 : ∀ b, (if st.pendingPreKey then some (encPendingPreKeyX x0.pending) else none) = some b →
      b.length < 2 ^ 64 := by
    intro b hb
    have h1 := msgField_inner_length_le 9 hb
    have h2 : (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x0.pending) else none)).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL13 : x0.aliceBaseKey.length < 2 ^ 64 := by
    have h1 := bytesField_inner_length_le 13 x0.aliceBaseKey
    have h2 : (bytesField 13 x0.aliceBaseKey).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL14 : ∀ b, (if st.pendingPreKey then x0.kyber.map encPendingKyberX else none) = some b →
      b.length < 2 ^ 64 := by
    intro b hb
    have h1 := msgField_inner_length_le 14 hb
    have h2 : (msgField 14 (if st.pendingPreKey then x0.kyber.map encPendingKyberX else none)).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hL15 : st.pqRatchetState.length < 2 ^ 64 := by
    have h1 := bytesField_inner_length_le 15 st.pqRatchetState
    have h2 : (bytesField 15 st.pqRatchetState).length ≤ s0.length := by
      simp only [s0, encStateUnderExtras, List.length_append]; omega
    omega
  have hPend : (if st.pendingPreKey then some (encPendingPreKeyX x0.pending) else none).isSome =
      st.pendingPreKey := by
    cases st.pendingPreKey <;> rfl
  have hScan : ScanTo s0 ([], false, []) (pre, st.pendingPreKey, suf) := by
    have hs0_eq : s0 =
        uint32Field 1 st.sessionVersion ++
        (bytesField 2 st.localIdentity.serialize ++
        (bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []) ++
        (bytesField 4 (keyToBytes32 st.rootKey) ++
        (uint32Field 5 st.previousCounter ++
        (msgField 6 (st.senderChain.map encSenderChain) ++
        ((st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten ++
        (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x0.pending) else none) ++
        (uint32Field 10 x0.remoteRegistrationId ++
        (uint32Field 11 x0.localRegistrationId ++
        (bytesField 13 x0.aliceBaseKey ++
        (msgField 14 (if st.pendingPreKey then x0.kyber.map encPendingKyberX else none) ++
        (bytesField 15 st.pqRatchetState ++ [])))))))))))) := by
      simp only [s0, encStateUnderExtras, List.append_assoc, List.append_nil]
    rw [hs0_eq]
    refine scanTo_uint32Field_le7 1 (by omega) (by omega) _ _ _ _ _ _ ?_
    refine scanTo_bytesField_le7 2 (by omega) (by omega) _ _ hL2 _ _ _ _ ?_
    refine scanTo_bytesField_le7 3 (by omega) (by omega) _ _ hL3 _ _ _ _ ?_
    refine scanTo_bytesField_le7 4 (by omega) (by omega) _ _ hL4 _ _ _ _ ?_
    refine scanTo_uint32Field_le7 5 (by omega) (by omega) _ _ _ _ _ _ ?_
    refine scanTo_msgField_le7 6 (by omega) (by omega) _ _ hL6 _ _ _ _ ?_
    refine scanTo_receiverChains _ _ hL7 _ _ _ _ ?_
    simp only [List.nil_append]
    have hpre_eq :
        ((((((uint32Field 1 st.sessionVersion ++ bytesField 2 st.localIdentity.serialize) ++
          bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD [])) ++
          bytesField 4 (keyToBytes32 st.rootKey)) ++
          uint32Field 5 st.previousCounter) ++
          msgField 6 (st.senderChain.map encSenderChain)) ++
          (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten) = pre := rfl
    rw [hpre_eq]
    refine scanTo_msgField_tag9 _ _ hL9 pre [] _ ?_
    rw [hPend]
    refine scanTo_uint32Field_drop 10 (by omega) (by omega) _ _ _ _ ?_
    refine scanTo_uint32Field_drop 11 (by omega) (by omega) _ _ _ _ ?_
    refine scanTo_bytesField_drop 13 (by omega) (by omega) _ _ hL13 _ _ ?_
    refine scanTo_msgField_drop 14 (by omega) (by omega) _ _ hL14 _ _ ?_
    refine scanTo_bytesField_ge15 15 (by omega) (by omega) _ _ hL15 _ _ _ _ ?_
    simpa [suf] using scanTo_nil (pre, st.pendingPreKey, suf)
  have hOuter :
      rewrapSessionRecord x1 (lenField 1 s0) =
        msgField 1 (some (pre ++
          msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x1.pending) else none) ++
          uint32Field 10 x1.remoteRegistrationId ++
          uint32Field 11 x1.localRegistrationId ++
          bytesField 13 x1.aliceBaseKey ++
          msgField 14 (if st.pendingPreKey then x1.kyber.map encPendingKyberX else none) ++
          suf)) := by
    unfold rewrapSessionRecord lenField
    rw [List.append_assoc, decodeKey_encodeKey 1 .lengthDelimited _ (by omega) (by omega)]
    simp only [decodeVarint_encodeVarint]
    have htoNat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hs0_len
    simp only [htoNat, beq_self_eq_true, ↓reduceIte, hScan s0.length le_rfl]
  change rewrapSessionRecord x1 (lenField 1 s0) = _
  rw [hOuter]
  simp only [encodeRecordUnderExtras, msgField, lenField, encStateUnderExtras, pre, suf, st,
    List.append_assoc]

/-! ## 3. Black-box `keygen` ↔ legacy CLI adversary wrapper `wkgAdv` -/

@[expose] def bv256LowU32 (r : BitVec 256) : BitVec 32 :=
  let bs := keyToBytes32 r
  BitVec.ofNat 32
    ((bs.getD 0 0#8).toNat + 256 * ((bs.getD 1 0#8).toNat +
      256 * ((bs.getD 2 0#8).toNat + 256 * (bs.getD 3 0#8).toNat)))

@[expose] def clampScalar25519_32 (sk : SignalPqxdh.Bytes) : SignalPqxdh.Bytes :=
  if sk.length == 32 then SignalPqxdh.clampScalar25519 sk else sk

@[expose] def shiftBundleUp (b : SignalPqxdh.PreKeyBundleInput) : SignalPqxdh.PreKeyBundleInput :=
  { b with
    spkId := b.spkId + 1
    opkB? := b.opkB?.map fun (id, pk) => (id + 1, pk)
    pqspkId := b.pqspkId + 1 }

@[expose] def shiftBundleDown (b : SignalPqxdh.PreKeyBundleInput) : SignalPqxdh.PreKeyBundleInput :=
  { b with
    spkId := b.spkId - 1
    opkB? := b.opkB?.map fun (id, pk) => (id - 1, pk)
    pqspkId := b.pqspkId - 1 }

@[expose] def shiftHdrUp (h : SignalPqxdh.HandshakeHdr) : SignalPqxdh.HandshakeHdr :=
  { h with
    spkId := h.spkId + 1
    opkId? := h.opkId?.map (· + 1)
    pqspkId := h.pqspkId + 1 }

@[expose] def shiftHdrDown (h : SignalPqxdh.HandshakeHdr) : SignalPqxdh.HandshakeHdr :=
  { h with
    spkId := h.spkId - 1
    opkId? := h.opkId?.map (· - 1)
    pqspkId := h.pqspkId - 1 }

@[expose] def translateKeyIndQDown {S : Setup} :
    SignalPqxdh.KeyIndQuery S → SignalPqxdh.KeyIndQuery S
  | .initiateOPK u i bnd => .initiateOPK u i (shiftBundleDown bnd)
  | .initiateNoOPK u i bnd => .initiateNoOPK u i (shiftBundleDown bnd)
  | .acceptOPK k j o hdr => .acceptOPK k j o (shiftHdrDown hdr)
  | .acceptNoOPK k j l hdr => .acceptNoOPK k j l (shiftHdrDown hdr)
  | q => q

@[expose] def translateKeyIndRUp : SignalPqxdh.KeyIndResponse → SignalPqxdh.KeyIndResponse
  | .corrResp sk1 sk2 => .corrResp (clampScalar25519_32 sk1) (clampScalar25519_32 sk2)
  | .bundleResp bnd => .bundleResp (shiftBundleUp bnd)
  | .hdrResp hdr => .hdrResp (shiftHdrUp hdr)
  | .initUnfreshResp dk hdr => .initUnfreshResp dk (shiftHdrUp hdr)
  | .spkSkResp sk => .spkSkResp (clampScalar25519_32 sk)
  | r => r

@[expose] def keygenExtrasA (randRegIdA randRegIdB : BitVec 32)
    (hdr1 : SignalPqxdh.HandshakeHdr) : RecordExtras :=
  let base : PublicKey := ⟨u8Vec 32 hdr1.ekAPk⟩
  { pending :=
      { preKeyId := hdr1.opkId?.map (fun id => BitVec.ofNat 32 id.toNat)
        signedPreKeyId := BitVec.ofNat 32 hdr1.spkId.toNat
        baseKey := base
        timestamp := 0#64 }
    kyber := some
      { preKeyId := BitVec.ofNat 32 hdr1.pqspkId.toNat
        ciphertext := kyberKey (u8Vec SignalPqxdh.kyberCtLen hdr1.kemCt) }
    remoteRegistrationId := randRegIdB
    localRegistrationId := randRegIdA
    aliceBaseKey := base.serialize }

@[expose] def keygenExtrasB (randRegIdB bobRemoteRegId : BitVec 32)
    (hdr1 : SignalPqxdh.HandshakeHdr) : RecordExtras :=
  let base : PublicKey := ⟨u8Vec 32 hdr1.ekAPk⟩
  { pending := { preKeyId := none, signedPreKeyId := 0#32, baseKey := base, timestamp := 0#64 }
    kyber := none
    remoteRegistrationId := bobRemoteRegId
    localRegistrationId := randRegIdB
    aliceBaseKey := base.serialize }

structure WkgInstMeta where
  randRegIdA : BitVec 32
  randRegIdB : BitVec 32
  bobRemoteRegId : BitVec 32
  hdr1 : SignalPqxdh.HandshakeHdr
  origRegIdA : BitVec 32
  hdr0 : SignalPqxdh.HandshakeHdr
  bobAcc : Bool := false
  aliceAcked : Bool := false

structure WkgState (S : Setup) where
  prins : List (Fin S.N_id × SignalPqxdh.Bytes × BitVec 32) := []
  bundles : List ((Fin S.N_id × Fin S.N_recv) × (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) := []
  opks : List ((Fin S.N_id × Fin S.N_recv × Fin S.N_opk) × SignalPqxdh.Bytes) := []
  sends : List (SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput ×
    SignalPqxdh.HandshakeHdr) := []
  insts : ℕ → Option WkgInstMeta := fun _ => none

@[expose] def stepWkgMirrorNonInit {S : Setup} (σ : WkgState S)
    (kq0 : SignalPqxdh.KeyIndQuery S) (kr0 : SignalPqxdh.KeyIndResponse) : WkgState S :=
  match kq0, kr0 with
  | .genSPK u j, .bundleResp bnd =>
      { σ with bundles := ((u, j), (bnd.spkB, bnd.pqspkB)) :: σ.bundles }
  | .genOPK u j o, .pkResp pk =>
      { σ with opks := ((u, j, o), pk) :: σ.opks }
  | .initiateOPK u i bnd, .hdrResp hdr =>
      { σ with sends := (.sendOPK u i, bnd, hdr) :: σ.sends }
  | .initiateNoOPK u i bnd, .hdrResp hdr =>
      { σ with sends := (.sendNoOPK u i, bnd, hdr) :: σ.sends }
  | _, _ => σ

@[expose] def guardPromoteWkg {S : Setup} (σ : WkgState S)
    (sid : SignalPqxdh.SessionId S) : Option WkgInstMeta := do
  let (_, bnd0, hdr0) ← σ.sends.find? (fun (s, _, _) => s == sid)
  let ((u_resp, j_resp), _) ← σ.bundles.find? fun ((_, j), (spkB, pqspkB)) =>
    spkB == bnd0.spkB && pqspkB == bnd0.pqspkB &&
      hdr0.spkId == UInt32.ofNat j.val && hdr0.pqspkId == UInt32.ofNat j.val
  let (_, _, randRegIdB) ← σ.prins.find? fun (u', pk, _) => u' == u_resp && pk == bnd0.ikB
  let opkOk : Bool :=
    match bnd0.opkB? with
    | none => true
    | some (opkId, opkPk) =>
        σ.opks.any fun ((u', j', o), pk) =>
          u' == u_resp && j' == j_resp && UInt32.ofNat o.val == opkId &&
            o.val == opkId.toNat && pk == opkPk
  if !opkOk then none
  else
    let origRegIdA := bhInitRegId sid
    let randRegIdA :=
      ((bhDrvSessionInitPrin? sid).bind fun u =>
        (σ.prins.find? fun (u', _, _) => u' == u).map (·.2.2)).getD origRegIdA
    let hdr1 := shiftHdrUp hdr0
    some {
      randRegIdA := randRegIdA
      randRegIdB := randRegIdB
      bobRemoteRegId := randRegIdA
      hdr1 := hdr1
      origRegIdA := origRegIdA
      hdr0 := hdr0
      bobAcc := false
      aliceAcked := false
    }

@[expose] def wkgLiftUnif {S : Setup} {ℓ : ℕ} {α : Type} (c : ProbComp α) :
    OracleComp (cliGameSpec S ℓ (BitVec 512)) α :=
  simulateQ (fun n => query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inl n)))) c

@[expose] def wkgWithInst {S : Setup} {ℓ : ℕ} {α : Type}
    (qStart i : ℕ) (defaultVal : α)
    (f : WkgState S → WkgInstMeta →
      StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α) :
    StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α := do
  if !(i < qStart) then return defaultVal
  else
    let σ ← get
    match σ.insts i with
    | none => return defaultVal
    | some im => f σ im

@[expose] def wkgHandle (S : Setup) (ℓ qStart : ℕ)
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain) :
    StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512)))
      ((cliGameSpec S ℓ (BitVec 512)).Range q) :=
  match q with
  | .inl (.inl (.inl n)) =>
      StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inl n))))
  | .inl (.inl (.inr kq)) =>
      match kq with
      | .roQuery secrets =>
          StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inr (.roQuery secrets)))))
      | .genOPK u j o => do
          let σ ← get
          if !σ.prins.any (fun (u', _, _) => u' == u) then
            return .noneResp
          else
            let kr0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inl (.inl (.inr (.genOPK u j o)))))
            set (stepWkgMirrorNonInit σ (.genOPK u j o) kr0)
            return translateKeyIndRUp kr0
      | .initPrin u => do
          let kr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
            (.inl (.inl (.inr (.initPrin u)))))
          match kr with
          | .initPrinResp ikPk ikSignPk =>
              let r256 ← StateT.lift (wkgLiftUnif (S := S) (ℓ := ℓ) ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
              let randReg := bv256LowU32 r256
              modify fun σ => { σ with prins := (u, ikPk, randReg) :: σ.prins }
              return .initPrinResp ikPk ikSignPk
          | _ => return translateKeyIndRUp kr
      | _ => do
          let kq0 := translateKeyIndQDown kq
          let kr0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
            (.inl (.inl (.inr kq0))))
          modify fun σ => stepWkgMirrorNonInit σ kq0 kr0
          return translateKeyIndRUp kr0
  | .inl (.inr (.startDR sid)) => do
      let optIdx ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
        (.inl (.inr (.startDR sid))))
      match optIdx with
      | none => return none
      | some idx =>
          let σ ← get
          match guardPromoteWkg σ sid with
          | none => return some idx
          | some im =>
              set { σ with insts := fun j => if j = idx then some im else σ.insts j }
              return some idx
  | .inr ⟨i, sq⟩ =>
      match sq with
      | .inl (.inl (.inl (.inl (p, m, r)))) =>
          wkgWithInst qStart i (none : Option Bytes) fun _ im => do
            let optC0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩))
            match optC0 with
            | none => return none
            | some c0 =>
                if p == .B || im.aliceAcked then return some c0
                else
                  match bhDecodePreKeyMsgE c0 with
                  | some m0 =>
                      return some (wirePrekey ::
                        (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 m0.inner).bytes)
                  | none => return some c0
      | .inl (.inl (.inl (.inr (p, m0, m1, r)))) =>
          wkgWithInst qStart i (none : Option Bytes) fun _ im => do
            let optC0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩))
            match optC0 with
            | none => return none
            | some c0 =>
                if p == .B || im.aliceAcked then return some c0
                else
                  match bhDecodePreKeyMsgE c0 with
                  | some msg0 =>
                      return some (wirePrekey ::
                        (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 msg0.inner).bytes)
                  | none => return some c0
      | .inl (.inl (.inr (.A, c))) =>
          wkgWithInst qStart i none fun σ im => do
            let optRr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩))
            match optRr with
            | some (.accepted _ _ _) =>
                let im' := { im with aliceAcked := true }
                set { σ with insts := fun j => if j = i then some im' else σ.insts j }
                return optRr
            | _ => return optRr
      | .inl (.inr (.A, c)) =>
          wkgWithInst qStart i none fun σ im => do
            let optRr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inl (.inr (.A, c))⟩))
            match optRr with
            | some (.accepted _ _ _) =>
                let im' := { im with aliceAcked := true }
                set { σ with insts := fun j => if j = i then some im' else σ.insts j }
                return optRr
            | _ => return optRr
      | .inl (.inl (.inr (.B, c))) =>
          wkgWithInst qStart i none fun σ im =>
            match bhDecodePreKeyMsgE c with
            | some m =>
                match bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
                | none => do
                    let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                      (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩))
                    return none
                | some inner =>
                    if inner.isEmpty then do
                      let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩))
                      return none
                    else if !im.bobAcc then do
                      let c0 := wirePrekey ::
                        (bhExpectedPreKeyMsg im.origRegIdA im.hdr0 inner).bytes
                      let optRr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, c0)))⟩))
                      match optRr with
                      | some (.accepted _ _ _) =>
                          let im' := { im with bobRemoteRegId := m.regId, bobAcc := true }
                          set { σ with insts := fun j => if j = i then some im' else σ.insts j }
                          return optRr
                      | _ => return optRr
                    else if (bhDecodePreKeyMsgE inner).isSome then do
                      let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, [])))⟩))
                      return none
                    else
                      StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inl (.inr (.B, wireWhisper :: inner)))⟩))
            | none =>
                StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                  (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))
      | .inl (.inr (.B, c)) =>
          wkgWithInst qStart i none fun _ im =>
            match bhDecodePreKeyMsgE c with
            | some m =>
                if !im.bobAcc then do
                  let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                    (.inr ⟨i, .inl (.inr (.B, []))⟩))
                  return none
                else if decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                    decide (m.inner.length + 2048 < 2 ^ 32) then
                  match bhPartneredInnerBytes true im.randRegIdA im.hdr1 c with
                  | none => do
                      let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inr (.B, []))⟩))
                      return none
                  | some inner =>
                      StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                        (.inr ⟨i, .inl (.inr (.B, wireWhisper :: inner))⟩))
                else do
                  let _ ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                    (.inr ⟨i, .inl (.inr (.B, []))⟩))
                  return none
            | none =>
                StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
                  (.inr ⟨i, .inl (.inr (.B, c))⟩))
      | .inr p =>
          wkgWithInst qStart i none fun _ im => do
            let optBs ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨i, .inr p⟩))
            match optBs with
            | none => return none
            | some bs =>
                let x1 := match p with
                  | .A => keygenExtrasA im.randRegIdA im.randRegIdB im.hdr1
                  | .B => keygenExtrasB im.randRegIdB im.bobRemoteRegId im.hdr1
                return some { bs with bytes := rewrapSessionRecord x1 bs.bytes }

@[expose] def wkgAdv (S : Setup) (ℓ qStart : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) : CliGameAdversary S ℓ (BitVec 512) :=
  ⟨Prod.fst <$> (simulateQ (wkgHandle S ℓ qStart) A.run).run {}⟩

private theorem simulateQ_run_stateT_of_step_le_kg
    {ι κ σ α : Type} {G : OracleSpec κ} {T : OracleSpec ι}
    {P_src : κ → Prop} [DecidablePred P_src] {P_tgt : ι → Prop} [DecidablePred P_tgt]
    {impl : QueryImpl G (StateT σ (OracleComp T))}
    (hstep : ∀ q s, ((impl q).run s).IsQueryBoundP P_tgt (if P_src q then 1 else 0))
    {oa : OracleComp G α} {n : ℕ}
    (hoa : oa.IsQueryBoundP P_src n) (s : σ) :
    ((simulateQ impl oa).run s).IsQueryBoundP P_tgt n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    rw [simulateQ_query_bind, StateT.run_bind]
    by_cases hp : P_src q
    · have hpos : 0 < n := hoa.1.resolve_left (not_not.mpr hp)
      have hcont : ∀ u, (cont u).IsQueryBoundP P_src (n - 1) := fun u => by
        simpa [hp] using hoa.2 u
      refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (hcont z.1) z.2).mono ?_
      simp only [hp, ↓reduceIte]
      omega
    · have hcont : ∀ u, (cont u).IsQueryBoundP P_src n := fun u => by
        simpa [hp] using hoa.2 u
      refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (hcont z.1) z.2).mono ?_
      simp only [hp, ↓reduceIte]
      omega

private theorem isQueryBoundP_query_lift {ι : Type} {spec : OracleSpec ι}
    {P : ι → Prop} [DecidablePred P] (q : ι) {n : ℕ} (hn : P q → 1 ≤ n) :
    (query (spec := spec) q : OracleComp spec (spec.Range q)).IsQueryBoundP P n := by
  change (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)).IsQueryBoundP P n
  rw [isQueryBoundP_query_iff]
  intro hq
  have := hn hq
  omega

private theorem wkgLiftUnif_isQueryBoundP_zero {S : Setup} {ℓ : ℕ} {α : Type}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    (hUnif : ∀ n, ¬ P (.inl (.inl (.inl n)))) (c : ProbComp α) :
    (wkgLiftUnif (S := S) (ℓ := ℓ) c).IsQueryBoundP P 0 := by
  unfold wkgLiftUnif
  induction c using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind n cont ih =>
    rw [simulateQ_query_bind]
    exact (isQueryBoundP_bind
      (isQueryBoundP_query_lift (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inl n)))
        (n := 0) (fun h => absurd h (hUnif n)))
      (m := 0) (fun u _ => ih u)).mono (by omega)

private theorem isQueryBoundP_lift_query {ι σ : Type} {spec : OracleSpec ι}
    {P : ι → Prop} [DecidablePred P] (q : ι) {n : ℕ} (hn : P q → 1 ≤ n) (s : σ) :
    ((StateT.lift (query (spec := spec) q) :
      StateT σ (OracleComp spec) (spec.Range q)).run s).IsQueryBoundP P n := by
  simp only [StateT.run_lift]
  exact (isQueryBoundP_bind (isQueryBoundP_query_lift (spec := spec) q hn) (m := 0)
    (fun _ _ => by simp)).mono (by omega)

private theorem isQueryBoundP_lift_query_bind {ι σ α : Type} {spec : OracleSpec ι}
    {P : ι → Prop} [DecidablePred P] (q : ι) {n : ℕ} (hn : P q → 1 ≤ n)
    {k : spec.Range q → StateT σ (OracleComp spec) α} (s : σ)
    (hk : ∀ x, ((k x).run s).IsQueryBoundP P 0) :
    (((StateT.lift (query (spec := spec) q) :
      StateT σ (OracleComp spec) (spec.Range q)) >>= k).run s).IsQueryBoundP P n := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact (isQueryBoundP_bind (isQueryBoundP_query_lift (spec := spec) q hn) (m := 0)
    (fun x _ => hk x)).mono (by omega)

private theorem isQueryBoundP_wkgWithInst {S : Setup} {ℓ : ℕ} {α : Type}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    {qStart i n : ℕ} {defaultVal : α} {σ : WkgState S}
    {f : WkgState S → WkgInstMeta →
      StateT (WkgState S) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α}
    (hf : ∀ im, ((f σ im).run σ).IsQueryBoundP P n) :
    ((wkgWithInst qStart i defaultVal f).run σ).IsQueryBoundP P n := by
  unfold wkgWithInst
  split_ifs
  · simp [StateT.run_pure]
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases σ.insts i with
    | none => simp [StateT.run_pure]
    | some im => exact hf im

theorem wkgHandle_step_queryBound {S : Setup} {ℓ qStart : ℕ}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    (hUnif : ∀ n, ¬ P (.inl (.inl (.inl n))))
    (hKi : ∀ kq, P (.inl (.inl (.inr (translateKeyIndQDown kq)))) → P (.inl (.inl (.inr kq))))
    (hSm : ∀ i sq₁ sq₂, P (.inr ⟨i, sq₁⟩) → P (.inr ⟨i, sq₂⟩)) :
    ∀ q σ, ((wkgHandle S ℓ qStart q).run σ).IsQueryBoundP P (if P q then 1 else 0) := by
  intro q σ
  rcases q with ((n | kq) | cq) | ⟨i, sq⟩
  · exact isQueryBoundP_lift_query _ (fun h => absurd h (hUnif n)) σ
  · cases kq with
    | roQuery secrets =>
        exact isQueryBoundP_lift_query _ (fun h => by simp [h]) σ
    | genOPK u j o =>
        simp only [wkgHandle, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hpr : (!σ.prins.any fun x => x.1 == u) = true
        · simp [hpr, StateT.run_pure]
        · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
          exact isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun _ => by
            simp [StateT.run_set]
    | initPrin u =>
        exact isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun kr => by
          cases kr with
          | initPrinResp ikPk ikSignPk =>
              simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
              exact (isQueryBoundP_bind (wkgLiftUnif_isQueryBoundP_zero hUnif _) (m := 0)
                fun _ _ => by
                  simp [StateT.run_modify]).mono (by omega)
          | _ => simp [StateT.run_pure]
    | _ =>
        exact isQueryBoundP_lift_query_bind _ (fun h => by have := hKi _ h; simp [this]) σ fun _ => by
          simp [StateT.run_modify]
  · cases cq with
    | startDR sid =>
        exact isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun optIdx => by
          cases optIdx with
          | none => simp [StateT.run_pure]
          | some idx =>
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases guardPromoteWkg σ sid <;> simp [StateT.run_set, StateT.run_pure]
  · rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · exact isQueryBoundP_wkgWithInst fun im =>
        isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun optC0 => by
          cases optC0 with
          | none => simp [StateT.run_pure]
          | some c0 =>
              by_cases hp : (p == .B || im.aliceAcked) = true
              · simp [hp, StateT.run_pure]
              · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                cases bhDecodePreKeyMsgE c0 <;> simp [StateT.run_pure]
    · exact isQueryBoundP_wkgWithInst fun im =>
        isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun optC0 => by
          cases optC0 with
          | none => simp [StateT.run_pure]
          | some c0 =>
              by_cases hp : (p == .B || im.aliceAcked) = true
              · simp [hp, StateT.run_pure]
              · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                cases bhDecodePreKeyMsgE c0 <;> simp [StateT.run_pure]
    · cases p with
      | A =>
          exact isQueryBoundP_wkgWithInst fun im =>
            isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun optRr => by
              cases optRr with
              | none => simp [StateT.run_pure]
              | some rr => cases rr <;> simp [StateT.run_set, StateT.run_pure]
      | B =>
          refine isQueryBoundP_wkgWithInst fun im => ?_
          cases bhDecodePreKeyMsgE c with
          | none => exact isQueryBoundP_lift_query _ (fun h => by simp [h]) σ
          | some m =>
              cases bhPartneredInnerBytes im.bobAcc im.randRegIdA im.hdr1 c with
              | none =>
                  exact isQueryBoundP_lift_query_bind _
                    (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun _ => by simp [StateT.run_pure]
              | some inner =>
                  by_cases he : inner.isEmpty = true
                  · simp only [he, ↓reduceIte]
                    exact isQueryBoundP_lift_query_bind _
                      (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun _ => by simp [StateT.run_pure]
                  · simp only [he, Bool.false_eq_true, ↓reduceIte]
                    by_cases hba : (!im.bobAcc) = true
                    · simp only [hba, ↓reduceIte]
                      exact isQueryBoundP_lift_query_bind _
                        (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun optRr => by
                          cases optRr with
                          | none => simp [StateT.run_pure]
                          | some rr => cases rr <;> simp [StateT.run_set, StateT.run_pure]
                    · simp only [hba, Bool.false_eq_true, ↓reduceIte]
                      by_cases hpk : (bhDecodePreKeyMsgE inner).isSome = true
                      · simp only [hpk, ↓reduceIte]
                        exact isQueryBoundP_lift_query_bind _
                          (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun _ => by simp [StateT.run_pure]
                      · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
                        exact isQueryBoundP_lift_query _
                          (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ
    · cases p with
      | A =>
          exact isQueryBoundP_wkgWithInst fun im =>
            isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun optRr => by
              cases optRr with
              | none => simp [StateT.run_pure]
              | some rr => cases rr <;> simp [StateT.run_set, StateT.run_pure]
      | B =>
          refine isQueryBoundP_wkgWithInst fun im => ?_
          cases bhDecodePreKeyMsgE c with
          | none => exact isQueryBoundP_lift_query _ (fun h => by simp [h]) σ
          | some m =>
              by_cases hba : (!im.bobAcc) = true
              · simp only [hba, ↓reduceIte]
                exact isQueryBoundP_lift_query_bind _
                  (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun _ => by simp [StateT.run_pure]
              · simp only [hba, Bool.false_eq_true, ↓reduceIte]
                by_cases hsc : (decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                    decide (m.inner.length + 2048 < 2 ^ 32)) = true
                · simp only [hsc, ↓reduceIte]
                  cases bhPartneredInnerBytes true im.randRegIdA im.hdr1 c with
                  | none =>
                      exact isQueryBoundP_lift_query_bind _
                        (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun _ => by simp [StateT.run_pure]
                  | some inner =>
                      exact isQueryBoundP_lift_query _
                        (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ
                · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
                  exact isQueryBoundP_lift_query_bind _
                    (fun h => by split_ifs with hq; exact le_rfl; exact absurd (hSm i _ _ h) hq) σ fun _ => by simp [StateT.run_pure]
    · exact isQueryBoundP_wkgWithInst fun im =>
        isQueryBoundP_lift_query_bind _ (fun h => by simp [h]) σ fun optBs => by
          cases optBs <;> simp [StateT.run_pure]

theorem wkgAdv_isQueryBoundP {S : Setup} {ℓ qStart n : ℕ}
    {P : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P]
    (hUnif : ∀ m, ¬ P (.inl (.inl (.inl m))))
    (hKi : ∀ kq, P (.inl (.inl (.inr (translateKeyIndQDown kq)))) → P (.inl (.inl (.inr kq))))
    (hSm : ∀ i sq₁ sq₂, P (.inr ⟨i, sq₁⟩) → P (.inr ⟨i, sq₂⟩))
    {A : CliGameAdversary S ℓ (BitVec 512)} (hA : A.run.IsQueryBoundP P n) :
    (wkgAdv S ℓ qStart A).run.IsQueryBoundP P n := by
  unfold wkgAdv
  rw [map_eq_bind_pure_comp]
  exact (isQueryBoundP_bind
    (simulateQ_run_stateT_of_step_le_kg (wkgHandle_step_queryBound hUnif hKi hSm) hA {})
    (m := 0) (fun _ _ => by simp)).mono (by omega)

theorem wkgAdv_perInstanceBounded {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {A : CliGameAdversary S ℓ (BitVec 512)}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliGameAdversaryPerInstanceBounded (wkgAdv S ℓ qStart A) b qStart qs := by
  rcases hA with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun k hk => ?_⟩
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun kq h => by cases kq <;> (dsimp only [translateKeyIndQDown] at h; exact h))
      (fun _ _ _ h => h) h1
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun kq h => by cases kq <;> (dsimp only [translateKeyIndQDown] at h; exact h))
      (fun _ _ _ h => h) h2
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun kq h => by cases kq <;> (dsimp only [translateKeyIndQDown] at h; exact h))
      (fun _ _ _ h => h) h3
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun kq h => by cases kq <;> (dsimp only [translateKeyIndQDown] at h; exact h))
      (fun _ _ _ h => h) h4
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun kq h => by cases kq <;> (dsimp only [translateKeyIndQDown] at h; exact h))
      (fun _ _ _ h => h) h5
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun _ h => h) (fun _ _ _ h => h) h6
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun _ h => h) (fun _ _ _ h => h) h7
  · exact wkgAdv_isQueryBoundP (fun _ => by simp)
      (fun _ h => h) (fun _ _ _ h => h) h8
  · exact wkgAdv_isQueryBoundP (fun _ => by simp [CryptoVerification.E2E.bhIsInstQueryWithSpqr])
      (fun _ h => h)
      (fun _ _ _ h => by simpa [CryptoVerification.E2E.bhIsInstQueryWithSpqr] using h)
      (h9 k hk)

end Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
