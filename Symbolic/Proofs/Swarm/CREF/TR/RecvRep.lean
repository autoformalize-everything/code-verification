/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.X25519 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Refinement.X25519Covered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Canonical Symbolic Representations for Parsed Whisper Messages

Proves `decrypt_recvRepresentations_nonempty_of_tryFrom` and `recvRepresentations_nonempty_of_tryFrom`:
any byte sequence `b` parsed by `SignalMessage.tryFrom` admits an attacker-known canonical symbolic
representation in `recvRepresentations`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.RecvRep

open DY.Bytes.PartialFunction (combine_eq)

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.LibsignalSession
open CryptoVerification.LibsignalProtoCodec
open DY.DiffieHellman DY.Literal DY.X25519
open DY.Libsignal.Refinement (EncodingVariation)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)

/-! ## Little-Endian and `x25519KeyTerm` Helpers -/

theorem length_leBytes : ∀ n w, (leBytes n w).length = n :=
  DY.Libsignal.Refinement.length_leBytes

theorem leValue_leBytes : ∀ n w, leValue ((leBytes n w).map BitVec.toNat) = w % 256 ^ n :=
  DY.Libsignal.Refinement.leValue_leBytes

theorem leBytes_leValue : ∀ b : HwBytes, leBytes b.length (leValue (b.map BitVec.toNat)) = b :=
  DY.Libsignal.Refinement.leBytes_leValue

theorem leValue_lt : ∀ b : HwBytes, leValue (b.map BitVec.toNat) < 256 ^ b.length :=
  DY.Libsignal.Refinement.leValue_lt

theorem p25519_lt : p25519 < 2 ^ 255 := DY.Libsignal.Refinement.p25519_lt
theorem p25519_pos : 0 < p25519 := DY.Libsignal.Refinement.p25519_pos
theorem uOf_lt (b : HwBytes) : x25519UCoord b < p25519 := DY.Libsignal.Refinement.uOf_lt b

theorem uOf_leBytes (w : Nat) (hw : w < 2 ^ 256) :
    x25519UCoord (leBytes 32 w) = w % 2 ^ 255 % p25519 :=
  DY.Libsignal.Refinement.uOf_leBytes w hw

def keyValue (b : HwBytes) : Nat := leValue (b.map BitVec.toNat)

def keyVariation (b : HwBytes) : Fin 4 :=
  if 2 ^ 255 ≤ keyValue b then (if p25519 ≤ keyValue b % 2 ^ 255 then 3 else 1)
  else (if p25519 ≤ keyValue b % 2 ^ 255 then 2 else 0)

def x25519KeyTerm (b : HwBytes) : DY.Bytes :=
  x25519Variant (litOf (leBytes 32 (x25519UCoord b))) (keyVariation b)

/-! ## Composed `gamma` and `AttackerKnows` Helpers -/

section SubFuns
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

local macro "mk_subf" : term =>
  `(@DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, litFuns, trWireFuns, concatFuns, x25519Funs,
      combine_eq]; rfl⟩)

unseal DY.Bytes in
instance : DY.Bytes.SubFunction concretizeLit (concretizeAll interpretation S g) := mk_subf
unseal DY.Bytes in
instance : DY.Bytes.SubFunction (concretizeTrWire g) (concretizeAll interpretation S g) := mk_subf
unseal DY.Bytes in
instance : DY.Bytes.SubFunction concretizeConcat (concretizeAll interpretation S g) := mk_subf
unseal DY.Bytes in
instance : DY.Bytes.SubFunction (concretizeVariant interpretation)
    (concretizeAll interpretation S g) := mk_subf

theorem gamma_litOf (b : HwBytes) : gamma interpretation S g (litOf b) = b :=
  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_litOf interpretation S g b

theorem gamma_trWireMsg (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : EncodingVariation) :
    let w : DY.TrWire.TrWireMsg.SubF DY.Bytes :=
      { version := v, senderRatchetKey := rk, counter := c, previousCounter := pc,
        ciphertext := ct, pqRatchet := pq, encodingVariation := ev }
    gamma interpretation S g (DY.TrWire.trWireMsg v rk c pc ct pq ev) =
      trWireBytes (g.addr w.pack) ev
        { version := v.toNat, ratchetKey := gamma interpretation S g rk, counter := c.toNat,
          previousCounter := pc.toNat, ciphertext := gamma interpretation S g ct }
        (gamma interpretation S g pq) :=
  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_trWireMsg interpretation S g v rk c pc ct pq ev

theorem gamma_concat (l r : DY.Bytes) :
    gamma interpretation S g (Concat.concat l r) =
      gamma interpretation S g l ++ gamma interpretation S g r :=
  Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_concat_tr interpretation S g l r

/-- `x25519KeyTerm b` concretizes to `b` for any 32-byte list `b`. -/
theorem gamma_x25519KeyTerm (b : HwBytes) (hb : b.length = 32) :
    gamma interpretation S g (x25519KeyTerm b) = b := by
  have hL : keyValue b < 2 ^ 256 := by
    have := leValue_lt b; rw [hb] at this; unfold keyValue; omega
  have hu : x25519UCoord b = keyValue b % 2 ^ 255 % p25519 := rfl
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  have hnorm : normalizeX25519Key (litOf (leBytes 32 (x25519UCoord b))) =
      litOf (leBytes 32 (x25519UCoord b)) := by
    unfold normalizeX25519Key litOf; rw [DY.BytesView.view?_pack_eq_none _ _]
  have huc : x25519UCoord (leBytes 32 (x25519UCoord b)) = x25519UCoord b := by
    have hlt := uOf_lt b; have hplt := p25519_lt
    have h256 : x25519UCoord b < 2 ^ 256 := by omega
    have h255 : x25519UCoord b < 2 ^ 255 := by omega
    rw [uOf_leBytes _ h256, Nat.mod_eq_of_lt h255, Nat.mod_eq_of_lt hlt]
  have hvar : ∀ (v : Fin 4), v ≠ 0 →
      gamma interpretation S g (x25519Variant (litOf (leBytes 32 (x25519UCoord b))) v) =
      leBytes 32 (let u' := if v.val / 2 = 1 ∧ x25519UCoord b + p25519 < 2 ^ 255
          then x25519UCoord b + p25519 else x25519UCoord b
        if v.val % 2 = 1 then u' + 2 ^ 255 else u') := fun v hv => by
    simp only [x25519Variant, hnorm, hv, ↓reduceIte]
    have hraw : gamma interpretation S g
        (({key := litOf (leBytes 32 (x25519UCoord b)), variation := v, torsion := 0} :
          DY.X25519.Variant.SubF DY.Bytes).pack) =
        variantBytes (gamma interpretation S g (litOf (leBytes 32 (x25519UCoord b)))) v := by
      unfold gamma gamma'
      rw [DY.Bytes.rec_eq (concretizeVariant interpretation) (concretizeAll interpretation S g)]; rfl
    rw [hraw, gamma_litOf]; simp only [variantBytes, length_leBytes, ↓reduceIte, huc]
  have hb' : leBytes 32 (keyValue b) = b := by rw [← hb]; exact leBytes_leValue b
  refine Eq.trans ?_ hb'
  unfold x25519KeyTerm keyVariation
  by_cases h1 : 2 ^ 255 ≤ keyValue b <;> by_cases h2 : p25519 ≤ keyValue b % 2 ^ 255 <;>
    simp only [h1, h2, ↓reduceIte]
  · rw [hvar 3 (by decide)]; apply congrArg (leBytes 32)
    rw [show (((3 : Fin 4) : Nat)) = 3 from rfl]; rw [hp] at hu h2 ⊢
    generalize keyValue b = L at *; generalize x25519UCoord b = u at *
    by_cases hc : u + (2 ^ 255 - 19) < 2 ^ 255 <;>
      simp (config := {decide := true}) only [hc, ↓reduceIte] <;> omega
  · rw [hvar 1 (by decide)]; apply congrArg (leBytes 32)
    rw [show (((1 : Fin 4) : Nat)) = 1 from rfl]; rw [hp] at hu h2 ⊢
    generalize keyValue b = L at *; generalize x25519UCoord b = u at *
    by_cases hc : u + (2 ^ 255 - 19) < 2 ^ 255 <;>
      simp (config := {decide := true}) only [hc, ↓reduceIte] <;> omega
  · rw [hvar 2 (by decide)]; apply congrArg (leBytes 32)
    rw [show (((2 : Fin 4) : Nat)) = 2 from rfl]; rw [hp] at hu h2 ⊢
    generalize keyValue b = L at *; generalize x25519UCoord b = u at *
    by_cases hc : u + (2 ^ 255 - 19) < 2 ^ 255 <;>
      simp (config := {decide := true}) only [hc, ↓reduceIte] <;> omega
  · simp only [x25519Variant, hnorm, ↓reduceIte, gamma_litOf]
    apply congrArg (leBytes 32)
    rw [hp] at hu h2; generalize keyValue b = L at *; generalize x25519UCoord b = u at *; omega

end SubFuns

theorem knows_litOf (bs : HwBytes) (tr : ExecTrace) : (litOf bs).AttackerKnows tr :=
  Literal.attacker_knows_literalToBytes _ _

theorem length_litOf (bs : HwBytes) : (litOf bs).length = bs.length := by
  change DY.Bytes.length (DY.Literal.literalToBytes ⟨(bs.map UInt8.ofBitVec).toArray⟩) = bs.length
  rw [DY.Literal.length_literalToBytes]; simp [ByteArray.size]

theorem knows_x25519KeyTerm (b : HwBytes) (tr : ExecTrace) :
    (x25519KeyTerm b).AttackerKnows tr := by
  apply DY.Bytes.AttackerKnows.prove X25519.x25519Variant.attackerKnowledge
  exact ⟨litOf (leBytes 32 (x25519UCoord b)), keyVariation b, 0,
    by simp [x25519KeyTerm, x25519Variant, x25519TorsionVariant],
    Literal.attacker_knows_literalToBytes _ _⟩

/-! ## Symbolic Wire Parsing and Non-Emptiness of `recvRepresentations` -/

theorem u8OfNat_mod16_toNat : ∀ v < 16, (UInt8.ofNat v % 16).toNat = v := by decide

theorem parseTrSignalMsg_concat_trWireMsg (v : Nat) (rk : DY.Bytes) (c pc : Nat)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) (mac : DY.Bytes)
    (hmac : mac.length = Trunc.trunc8Length) :
    let wire := DY.TrWire.trWireMsg (UInt8.ofNat v) rk (UInt32.ofNat c) (UInt32.ofNat pc) ct pq ev
    parseTrSignalMsg (Concat.concat wire mac) = some
      { wire := wire, mac := mac, version := UInt8.ofNat v % 16,
        ratchetKey := rk, counter := UInt32.ofNat c, ciphertext := ct, pqRatchet := pq } := by
  intro wire; unfold parseTrSignalMsg
  rw [show (Concat.concat wire mac).length - Trunc.trunc8Length = wire.length by
    rw [Concat.length_concat, hmac]; omega, Concat.split_concat]
  simp [Bind.bind, Pure.pure, wire, DY.TrWire.trWireMsgFields?_trWireMsg]

/-- Whenever `SignalMessage.tryFrom protoSignalCodec b = .ok parsed`, there is a canonical symbolic
representation `t ∈ recvRepresentations interpretation r₀ S g ms b`. -/
theorem decrypt_recvRepresentations_nonempty_of_tryFrom (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (b : HwBytes)
    (parsed : SignalMessage) (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) :
    ∃ (t : DY.Bytes) (msg : TRSignalMsg), t ∈ recvRepresentations interpretation r₀ S g ms b ∧
      parseTrSignalMsg t = some msg ∧
      msg.ratchetKey = x25519KeyTerm parsed.senderRatchetKey.bytes.toList ∧
      msg.ciphertext = litOf parsed.ciphertext ∧
      msg.pqRatchet = litOf parsed.pqRatchet := by
  obtain ⟨v, f, mac, _, hb, hmac_len, hv3, hv4, hrk_len, hc_lt, hpc_lt, hver_m, hrk_m, hctr_m, _,
    hct_m⟩ := DY.Libsignal.TripleRatchet.Refinement.trWireBytes_covered_uniform b parsed hTryFrom
  let rk_t := x25519KeyTerm f.ratchetKey; let ct_t := litOf f.ciphertext
  let pq_t := litOf parsed.pqRatchet; let mac_t := litOf mac
  let wire := DY.TrWire.trWireMsg (UInt8.ofNat f.version) rk_t
    (UInt32.ofNat f.counter) (UInt32.ofNat f.previousCounter) ct_t pq_t v
  let t := Concat.concat wire mac_t
  let msg : TRSignalMsg :=
    { wire := wire, mac := mac_t, version := UInt8.ofNat f.version % 16,
      ratchetKey := rk_t, counter := UInt32.ofNat f.counter, ciphertext := ct_t, pqRatchet := pq_t }
  have hrk_g := gamma_x25519KeyTerm interpretation S g f.ratchetKey hrk_len
  have hct_g := gamma_litOf interpretation S g f.ciphertext
  have hpq_g := gamma_litOf interpretation S g parsed.pqRatchet
  have hmac_g := gamma_litOf interpretation S g mac
  have hmac8 : mac.length = 8 := hmac_len
  have hparse : parseTrSignalMsg t = some msg :=
    parseTrSignalMsg_concat_trWireMsg f.version rk_t f.counter f.previousCounter
      ct_t pq_t v mac_t (by dsimp only [mac_t]; rw [length_litOf, hmac_len]; rfl)
  have hv_n : (UInt8.ofNat f.version).toNat = f.version := Nat.mod_eq_of_lt (by omega)
  have hc_n : (UInt32.ofNat f.counter).toNat = f.counter := Nat.mod_eq_of_lt hc_lt
  have hpc_n : (UInt32.ofNat f.previousCounter).toNat = f.previousCounter := Nat.mod_eq_of_lt hpc_lt
  have hwire_g : gamma interpretation S g wire = trWireBytes (g.addr wire) v f parsed.pqRatchet := by
    dsimp only [wire]; rw [gamma_trWireMsg, hrk_g, hct_g, hpq_g, hv_n, hc_n, hpc_n]; cases f; rfl
  have hb_inst := hb (g.addr wire) parsed.pqRatchet
  have hknows : t.AttackerKnows (runTraceMoves r₀ ms) := by
    apply Concat.attacker_knows_concat
    · exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _
        (knows_x25519KeyTerm _ _) (knows_litOf _ _) (knows_litOf _ _)
    · exact knows_litOf _ _
  have hMem : t ∈ recvRepresentations interpretation r₀ S g ms b := by
    refine ⟨hknows, by dsimp only [t]; rw [gamma_concat, hwire_g, hmac_g, ← hb_inst],
      by rw [hparse]; rfl, fun msg' hmsg' => ?_⟩
    cases Option.some.inj (hparse.symm.trans hmsg')
    refine ⟨by dsimp only [msg]; rw [hwire_g, hb_inst, List.length_append, hmac8,
        Nat.add_sub_cancel]; exact (List.take_left' rfl).symm,
      by dsimp only [msg]; rw [hmac_g, hb_inst, List.length_append, hmac8,
        Nat.add_sub_cancel]; exact (List.drop_left' rfl).symm,
      by dsimp only [msg, mac_t]; unfold spqrHeaded litOf
         rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF,
           DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF,
           DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF,
           DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF,
           DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF,
           DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF,
           DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]; rfl,
      fun m hm_try => ?_⟩
    cases Except.ok.inj (hTryFrom.symm.trans hm_try)
    exact ⟨by dsimp only [msg]; rw [hct_g, hct_m], by dsimp only [msg]; rw [hrk_g, hrk_m],
      hpq_g, by dsimp only [msg]; rw [hc_n, hctr_m],
      by dsimp only [msg]; rw [u8OfNat_mod16_toNat f.version (by omega), hver_m]⟩
  exact ⟨t, msg, hMem, hparse, by dsimp only [msg, rk_t]; rw [hrk_m],
    by dsimp only [msg, ct_t]; rw [hct_m], rfl⟩

/-- Any byte sequence `b` parsed by `SignalMessage.tryFrom` has a symbolic representation in
`recvRepresentations`. -/
theorem recvRepresentations_nonempty_of_tryFrom (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (b : HwBytes)
    (parsed : SignalMessage) (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed) :
    ∃ t, t ∈ recvRepresentations interpretation r₀ S g ms b :=
  let ⟨t, _, ht, _⟩ :=
    decrypt_recvRepresentations_nonempty_of_tryFrom interpretation r₀ S g ms b parsed hTryFrom
  ⟨t, ht⟩

end Symbolic.Swarm.CREF.TR.RecvRep
