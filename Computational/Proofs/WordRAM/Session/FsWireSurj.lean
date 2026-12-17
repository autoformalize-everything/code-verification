/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.WireSurjIso  -- proof-setup: allow-public-import statements mention WireSurj/WireBij
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs  -- proof-setup: allow-public-import statements mention saltPrfTargetIface/wireOtccaTargetIface/slotOtccaTargetIface/fsaeadPubTargetIface/coinOnlyBaseIface
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import statements mention SaltPrfG/WireG/SlotG/FsPubG

/-!
# Wire bijections and surjections of the FS base target interfaces (SC2)

Untrusted, proofs only. Discharges `saltPrfWireBij`, `slotOtccaWireBij`, `fsaeadPubWireBij`,
`wireOtccaSurj` (with 66-byte `lIds` retract `wireOtccaSurj_ofQ_toQ`), and verbatim coin forwarding
`*_fwdU` for all FS base target interfaces.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsWireSurj

open OracleComp OracleSpec
open _root_.ReductionDsl (atomicSig coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface
  slotOtccaTargetIface fsaeadPubTargetIface OTCCATag FSAEADTag fitBytesN salt32V salt32OfV
  wireSignalHdrT wireSignalHdrV wireSignalHdrOfV wireSaltCtT wireSaltCtV wireSaltCtOfV lctT lctV
  lctOfV fig8PubAdT fig8PubAdV fig8PubAdOfV slotAdT slotAdV slotAdOfV fsSendStT fsSendStV
  fsSendStOfV fsRecvStT fsRecvStV fsRecvStOfV fsRrT fsRrEnc fsRrDec)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open _root_.CryptoGames.Ratchet.LibsignalInst (Salt32 LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart lIds)
open _root_.CryptoGames.LibsignalSession (IdentityKey SignalHeader)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.FSAEAD (ReceiveResult RatchetSenderState RatchetReceiverState)
open _root_.CryptoVerification.E2E.RAM (SaltPrfG WireG SlotG FsPubG)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)

/-! ## 1. Round-trip helpers for `TargetCodecs` value conversions -/

private theorem extractLsb'_zero_bytesToKey32_cons (b : BitVec 8) (acc : BitVec 256) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h256 : i < 256 := by omega
  simp [hi, h256]

private theorem extractLsb'_succ_bytesToKey32_cons (b : BitVec 8) (acc : BitVec 256) (j : ℕ)
    (hj : j + 1 < 32) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
      acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < 256 := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false :=
    Nat.testBit_lt_two_pow
      (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [h1, h2, h3, hb]

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : ℕ)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero => simpa [bytesToKey32] using extractLsb'_zero_bytesToKey32_cons b (bytesToKey32 rest)
    | succ j =>
      rw [show bytesToKey32 (b :: rest) = (bytesToKey32 rest <<< 8) ||| b.zeroExtend 256 from rfl,
        extractLsb'_succ_bytesToKey32_cons b (bytesToKey32 rest) j h32, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

@[simp] theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    bytesToKey32 (keyToBytes32 k) = k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (extractLsb'_bytesToKey32 (keyToBytes32 k) (i / 8) (by simp [keyToBytes32, hj]) hj)
  simpa only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and, Nat.div_add_mod] using hbyte

theorem keyToBytes32_bytesToKey32 (bs : List (BitVec 8)) (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs :=
  List.ext_getElem (by simp [keyToBytes32, h]) fun j _ h2 => by
    simp only [keyToBytes32, List.getElem_ofFn]
    exact extractLsb'_bytesToKey32 bs j h2 (by omega)

@[simp] theorem keyToBytesVec32_toList (x : BitVec 256) :
    (keyToBytesVec32 x).toList = keyToBytes32 x := rfl

@[simp] theorem salt32OfV_salt32V (s : Salt32) : salt32OfV (salt32V s) = s := by
  apply List.Vector.eq
  simpa [salt32OfV, salt32V] using keyToBytes32_bytesToKey32 s.toList s.toList_length

@[simp] theorem salt32V_salt32OfV (x : BitVec 256) : salt32V (salt32OfV x) = x := by
  simp [salt32V, salt32OfV]

@[simp] theorem fitBytesN_toList {n : ℕ} (v : List.Vector (BitVec 8) n) :
    fitBytesN n v.toList = v := by
  apply List.Vector.eq
  simp [fitBytesN, List.take_append_of_le_length (le_of_eq v.toList_length.symm)]

theorem fitBytesN_toList_of_length {n : ℕ} {bs : List (BitVec 8)} (h : bs.length = n) :
    (fitBytesN n bs).toList = bs := by
  simp [fitBytesN, List.take_append_of_le_length (le_of_eq h.symm), h]

section RoundTrips

variable {ℓ : ℕ} {Pt : Type}

@[simp] theorem wireSignalHdrOfV_wireSignalHdrV (h : SignalHeader) :
    wireSignalHdrOfV (ℓ := ℓ) (Pt := Pt) (wireSignalHdrV h) = h := by cases h; rfl

@[simp] theorem wireSignalHdrV_wireSignalHdrOfV (v : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    wireSignalHdrV (ℓ := ℓ) (Pt := Pt) (wireSignalHdrOfV v) = v := by
  rcases v with ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨_, _⟩⟩; rfl

@[simp] theorem wireSaltCtOfV_wireSaltCtV (c : LibsignalCiphertextWithSalt32) :
    wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) (wireSaltCtV c) = c := by
  rcases c with ⟨_, _⟩; simp [wireSaltCtV, wireSaltCtOfV]

@[simp] theorem wireSaltCtV_wireSaltCtOfV (v : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    wireSaltCtV (ℓ := ℓ) (Pt := Pt) (wireSaltCtOfV v) = v := by
  rcases v with ⟨_, _⟩; simp [wireSaltCtV, wireSaltCtOfV]

@[simp] theorem lctOfV_lctV (c : ℕ × LibsignalCiphertextWithSalt32) :
    lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c) = c := by rcases c with ⟨_, _⟩; simp [lctV, lctOfV]

@[simp] theorem lctV_lctOfV (v : (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    lctV (ℓ := ℓ) (Pt := Pt) (lctOfV v) = v := by rcases v with ⟨_, _⟩; simp [lctV, lctOfV]

@[simp] theorem fig8PubAdOfV_fig8PubAdV (a : Header Pt × LibsignalMsgPublicPart) :
    fig8PubAdOfV (ℓ := ℓ) (Pt := Pt) (fig8PubAdV a) = a := by
  rcases a with ⟨_, ⟨_, _, _, _⟩⟩
  simp [fig8PubAdV, fig8PubAdOfV, ReductionDsl.lpubV, ReductionDsl.lpubOfV]

@[simp] theorem fig8PubAdV_fig8PubAdOfV (v : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    fig8PubAdV (ℓ := ℓ) (Pt := Pt) (fig8PubAdOfV v) = v := by
  rcases v with ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩
  simp [fig8PubAdV, fig8PubAdOfV, ReductionDsl.lpubV, ReductionDsl.lpubOfV]

@[simp] theorem slotAdOfV_slotAdV (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) :
    slotAdOfV (ℓ := ℓ) (Pt := Pt) (slotAdV a) = a := by
  rcases a with ⟨_, _⟩; simp [slotAdV, slotAdOfV]

@[simp] theorem slotAdV_slotAdOfV (v : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    slotAdV (ℓ := ℓ) (Pt := Pt) (slotAdOfV v) = v := by
  rcases v with ⟨_, _⟩; simp [slotAdV, slotAdOfV]

@[simp] theorem fsSendStOfV_fsSendStV (s : RatchetSenderState (BitVec 256)) :
    fsSendStOfV (ℓ := ℓ) (Pt := Pt) (fsSendStV s) = s := by cases s; rfl

@[simp] theorem fsSendStV_fsSendStOfV (v : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    fsSendStV (ℓ := ℓ) (Pt := Pt) (fsSendStOfV v) = v := by cases v; rfl

@[simp] theorem fsRecvStOfV_fsRecvStV (r : RatchetReceiverState (BitVec 256) (BitVec 256)) :
    fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (fsRecvStV r) = r := by cases r; rfl

@[simp] theorem fsRecvStV_fsRecvStOfV (v : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    fsRecvStV (ℓ := ℓ) (Pt := Pt) (fsRecvStOfV v) = v := by rcases v with ⟨_, ⟨_, _⟩⟩; rfl

@[simp] theorem fsRrDec_fsRrEnc_id {msgT : ReductionDsl.Ty (atomicSig ℓ Pt)}
    (r : ReceiveResult msgT.denote) :
    fsRrDec (ℓ := ℓ) (Pt := Pt) id (fsRrEnc (ℓ := ℓ) (Pt := Pt) id r) = r := by
  cases r with | rejected => rfl | accepted _ m => cases m <;> rfl

@[simp] theorem fsRrEnc_fsRrDec_id {msgT : ReductionDsl.Ty (atomicSig ℓ Pt)}
    (v : (fsRrT (ℓ := ℓ) (Pt := Pt) msgT).denote) :
    fsRrEnc (ℓ := ℓ) (Pt := Pt) id (fsRrDec (ℓ := ℓ) (Pt := Pt) id v) = v := by
  rcases v with ⟨⟩ | ⟨_, _ | _⟩ <;> rfl

end RoundTrips

/-! ## 2. Wire bijections for `saltPrf`, `slotOtcca`, `fsaeadPub` -/

variable (ℓ : ℕ) (Pt : Type)

/-- **Wire bijection of `saltPrfTargetIface`** onto `SaltPrfG`. -/
@[expose] def saltPrfWireBij : WireBij SaltPrfG (saltPrfTargetIface ℓ Pt) where
  toQ _ x := salt32OfV x
  enc_eq _ _ := rfl
  ofQ s := ⟨(), salt32V s⟩
  ofQ_toQ := fun ⟨⟩ x => congrArg (Sigma.mk ()) (salt32V_salt32OfV x)
  toQ_ofQ := salt32OfV_salt32V
  ansBack _ _ r := r
  dec_heq _ _ := HEq.rfl
  ansFwd _ _ r := r
  back_fwd _ _ _ := rfl
  fwd_back _ _ _ := rfl

/-- **Wire bijection of `slotOtccaTargetIface`** onto `SlotG Pt ℓ`. -/
@[expose] def slotOtccaWireBij : WireBij (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt) where
  toQ
    | .enc, (a, m) => .inl (slotAdOfV a, m)
    | .dec, (a, c) => .inr (slotAdOfV a, wireSaltCtOfV c)
  enc_eq := by rintro (_ | _) ⟨_, _⟩ <;> rfl
  ofQ
    | .inl (a, m) => ⟨.enc, (slotAdV a, m)⟩
    | .inr (a, c) => ⟨.dec, (slotAdV a, wireSaltCtV c)⟩
  ofQ_toQ := by rintro (_ | _) ⟨_, _⟩ <;> dsimp <;> simp
  toQ_ofQ := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> dsimp <;> simp
  ansBack | .enc, _ => (·.map wireSaltCtV) | .dec, _ => id
  dec_heq := by rintro (_ | _) ⟨_, _⟩ <;> exact HEq.rfl
  ansFwd | .enc, _ => (·.map wireSaltCtOfV) | .dec, _ => id
  back_fwd := by rintro (_ | _) ⟨_, _⟩ (_ | _) <;> simp
  fwd_back := by rintro (_ | _) ⟨_, _⟩ (_ | _) <;> simp

/-- **Wire bijection of `fsaeadPubTargetIface`** onto `FsPubG Pt ℓ`. -/
@[expose] def fsaeadPubWireBij : WireBij (FsPubG Pt ℓ) (fsaeadPubTargetIface ℓ Pt) where
  toQ
    | .tr, (a, m) => .inl (.inl (.inl (.inl (.inl (fig8PubAdOfV a, m)))))
    | .ch, (a, (m0, m1)) => .inl (.inl (.inl (.inl (.inr (fig8PubAdOfV a, (m0, m1))))))
    | .cs, () => .inl (.inl (.inl (.inr ())))
    | .cr, () => .inl (.inl (.inr ()))
    | .dl, (a, c) => .inl (.inr (fig8PubAdOfV a, lctOfV c))
    | .ij, (a, c) => .inr (fig8PubAdOfV a, lctOfV c)
  enc_eq := by rintro (_ | _ | _ | _ | _ | _) x <;> rcases x with ⟨_, _, _⟩ <;> rfl
  ofQ
    | .inl (.inl (.inl (.inl (.inl (a, m))))) => ⟨.tr, (fig8PubAdV a, m)⟩
    | .inl (.inl (.inl (.inl (.inr (a, (m0, m1)))))) => ⟨.ch, (fig8PubAdV a, (m0, m1))⟩
    | .inl (.inl (.inl (.inr ()))) => ⟨.cs, ()⟩
    | .inl (.inl (.inr ())) => ⟨.cr, ()⟩
    | .inl (.inr (a, c)) => ⟨.dl, (fig8PubAdV a, lctV c)⟩
    | .inr (a, c) => ⟨.ij, (fig8PubAdV a, lctV c)⟩
  ofQ_toQ := by
    rintro (_ | _ | _ | _ | _ | _) x <;>
      first | (rcases x with ⟨_, _, _⟩; dsimp; simp) | (rcases x with ⟨_, _⟩; dsimp; simp) | (cases x; rfl)
  toQ_ofQ := by
    rintro (((((⟨_, _⟩ | ⟨_, _, _⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> dsimp <;> simp
  ansBack
    | .tr, _ | .ch, _ => (·.map lctV)
    | .cs, _ => (·.map fsSendStV)
    | .cr, _ => (·.map fun (ss, rs) => (fsSendStV ss, fsRecvStV rs))
    | .dl, _ | .ij, _ => (·.map (fsRrEnc id))
  dec_heq := by rintro (_ | _ | _ | _ | _ | _) _ <;> exact HEq.rfl
  ansFwd
    | .tr, _ | .ch, _ => (·.map lctOfV)
    | .cs, _ => (·.map fsSendStOfV)
    | .cr, _ => (·.map fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
    | .dl, _ | .ij, _ => (·.map (fsRrDec id))
  back_fwd := by
    rintro (_ | _ | _ | _ | _ | _) _ (_ | x) <;>
      first | rfl | (simp; done) | (rcases x with ⟨_, _⟩; simp; done)
            | (rcases x with ⟨⟩ | ⟨_, _ | _⟩ <;> rfl)
  fwd_back := by
    rintro (_ | _ | _ | _ | _ | _) _ (_ | x) <;>
      first | rfl | (simp; done) | (rcases x with ⟨_, _⟩; simp; done)
            | (cases x with | rejected => rfl | accepted _ m => cases m <;> rfl)

/-! ## 3. Wire surjection and 66-byte retract for `wireOtccaTargetIface` -/

/-- **Wire surjection of `wireOtccaTargetIface`** onto `WireG ℓ` (section: `ad ↦ ad.toList`). -/
@[expose] def wireOtccaSurj : WireSurj (WireG ℓ) (wireOtccaTargetIface ℓ Pt) where
  toQ
    | .enc, (ad, (h, m)) => .inl (fitBytesN 66 ad, wireSignalHdrOfV h, m)
    | .dec, (ad, (w, tag)) => .inr (fitBytesN 66 ad, (w, tag))
  enc_eq := by rintro (_ | _) ⟨_, _, _⟩ <;> rfl
  ofQ
    | .inl (ad, h, m) => ⟨.enc, (ad.toList, (wireSignalHdrV h, m))⟩
    | .inr (ad, (w, tag)) => ⟨.dec, (ad.toList, (w, tag))⟩
  toQ_ofQ := by rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> dsimp <;> simp
  ansBack | .enc, _ => id | .dec, _ => (·.map fun (h, m') => (wireSignalHdrV h, m'))
  dec_heq := by rintro (_ | _) ⟨_, _, _⟩ <;> exact HEq.rfl
  ansFwd | .enc, _ => id | .dec, _ => (·.map fun (h, m') => (wireSignalHdrOfV h, m'))
  back_fwd := by rintro (_ | _) ⟨_, _, _⟩ (_ | ⟨_, _⟩) <;> simp
  fwd_back := by rintro (_ | _) ⟨_, _, _⟩ (_ | ⟨_, _⟩) <;> simp

/-- **Domain-restricted retract (`WireInjOn`) of `wireOtccaSurj`**: on every query whose associated
data has exact byte length `66`, `ofQ (toQ g x) = ⟨g, x⟩`. -/
theorem wireOtccaSurj_ofQ_toQ (g : (wireOtccaTargetIface ℓ Pt).Tag)
    (x : ((wireOtccaTargetIface ℓ Pt).dom g).denote)
    (had : (match g, x with | .enc, (ad, _) => ad.length | .dec, (ad, _) => ad.length) = 66) :
    (wireOtccaSurj ℓ Pt).ofQ ((wireOtccaSurj ℓ Pt).toQ g x) = ⟨g, x⟩ := by
  rcases g with _ | _ <;> rcases x with ⟨_, _, _⟩ <;>
    simp [wireOtccaSurj, fitBytesN_toList_of_length had]

/-- Every `lIds` associated-data vector issued by `lWireRed` has exact length `66`. -/
theorem lIds_toList_length (idOf : Party → IdentityKey) (t : ℕ) :
    (lIds idOf t).toList.length = 66 :=
  (lIds idOf t).toList_length

/-! ## 4. Verbatim coin forwarding (`hIU`) for the FS base interfaces -/

theorem saltPrfTargetIface_fwdU (u : ℕ) :
    (saltPrfTargetIface ℓ Pt).fwdU u =
      (liftM ((unifSpec + SaltPrfG).query (.inl u)) :
        OracleComp (unifSpec + SaltPrfG) (unifSpec.Range u)) := rfl

theorem slotOtccaTargetIface_fwdU (u : ℕ) :
    (slotOtccaTargetIface ℓ Pt).fwdU u =
      (liftM ((unifSpec + SlotG Pt ℓ).query (.inl u)) :
        OracleComp (unifSpec + SlotG Pt ℓ) (unifSpec.Range u)) := rfl

theorem fsaeadPubTargetIface_fwdU (u : ℕ) :
    (fsaeadPubTargetIface ℓ Pt).fwdU u =
      (liftM ((unifSpec + FsPubG Pt ℓ).query (.inl u)) :
        OracleComp (unifSpec + FsPubG Pt ℓ) (unifSpec.Range u)) := rfl

theorem wireOtccaTargetIface_fwdU (u : ℕ) :
    (wireOtccaTargetIface ℓ Pt).fwdU u =
      (liftM ((unifSpec + WireG ℓ).query (.inl u)) :
        OracleComp (unifSpec + WireG ℓ) (unifSpec.Range u)) := rfl

theorem coinOnlyBaseIface_fwdU (u : ℕ) :
    (coinOnlyBaseIface ℓ Pt).fwdU u =
      (liftM (unifSpec.query u) : OracleComp unifSpec (unifSpec.Range u)) := rfl

end Computational.Proofs.WordRAM.Session.FsWireSurj
