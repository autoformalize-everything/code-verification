/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Clean-Prefix `+Δ` Shift Safety, MAC Shapes, and Step Extractors (`ShiftLiftSafe`)

Provides `MacLenOk`, interpretation-independent `StrictShiftSafe`, trace invariant
`TraceShiftSafe`, `StepsNetSafe`, MAC-shape extractors, and `bobDoneBaseKeys` preservation.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant Trace Traceful)
open DY.Concat (concat)
open DY.DiffieHellman (dh dhPk)
open DY.KdfExtract (kdfExtract)
open DY.Literal (literalToBytes)
open DY.PQKem (kemDecap kemEncap kemPk kemRejKey)
open DY.Signature (sign vk)
open DY.Spqr (spqrInit spqrRecv spqrSend)
open DY.SymEnc (symDec symEnc)
open DY.Trunc (trunc8)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles KeyKind PQXDHEvent PQXDHState PreKeyMsgHandles
   agree bobAgreement encodeEC encodeKEM getKey pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyDir PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg TRState
   chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain findRecvChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac initAliceState
   initBobState kdfCk logMessageKeyAndStore logSkippedKeys messageVersion
   parseTrSignalMsg pushRecvChain recvHalfStep setRecvChain trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (Ghost ProtocolSetup Step assumedInjective bobDoneBaseKeys lastSent litOf randTerm
   setupTrace spqrHeaded)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup assumedInjectiveKg spqrHeadedKg)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_cases at?_append_eq at?_append_of_lt)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (baseLen setupTr4_length setupTr5_length setupTrace_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (CEvE TREvE TRStE aliceStart_exact_shape append_length bobStart_run_shape compromise_step_cases
   expose_step_cases expose_step_cases_ev getEventAt_eq_map getMessageSentAt_append_self
   getMessageSentAt_eq_map messageDecryptSkipped_run_shape messageDecrypt_run_shape
   messageEncrypt_run_shape run_bind_some run_bind_step run_bind_tr_eq run_genRand_eq
   run_logEvent_eq run_receiveMessage_some run_sendMessage_eq run_storeLocalState_eq
   run_traceLength_eq run_verifyMacAndDecrypt_props stepIn_next_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (ShiftSafe mapRandIdx mapRandIdx_assumedInjectiveKg mapRandIdx_concat mapRandIdx_dhPk
   mapRandIdx_kdf mapRandIdx_kemEncap mapRandIdx_kemPk mapRandIdx_kemRej mapRandIdx_kemSS
   mapRandIdx_literalToBytes mapRandIdx_randTerm mapRandIdx_spqrHeadedKg mapRandIdx_sym
   mapRandIdx_trWire mapRandIdx_trunc shiftIdx shiftTRSignalMsg shiftTerm
   shiftTerm_parseTrSignalMsg_of_mac_length8 shiftSafe_concat shiftSafe_dh shiftSafe_dhPk
   shiftSafe_kdf shiftSafe_kemEncap shiftSafe_kemPk shiftSafe_kemRej shiftSafe_kemSS
   shiftSafe_lit shiftSafe_randTerm shiftSafe_sign shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg
   shiftSafe_spqrSendSt shiftSafe_sym shiftSafe_trWire shiftSafe_trunc shiftSafe_var shiftSafe_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (IsShiftableStep)

/-! ## 1. `MacLenOk`, `parseTrSignalMsg`, `spqrHeadedKg`, and `assumedInjectiveKg` -/

/-- Structural sub-algebra of `DY.Bytes` whose symbolic `Bytes.length` is preserved by
`mapRandIdx f`. -/
inductive MacLenOk : DY.Bytes → Prop where
  | rand (ts sz : Nat) : MacLenOk (randTerm ts sz)
  | lit (b : ByteArray) : MacLenOk (literalToBytes b)
  | concat {a b : DY.Bytes} : MacLenOk a → MacLenOk b → MacLenOk (concat a b)
  | kdf (a b : DY.Bytes) : MacLenOk (kdfExtract a b)
  | sym {k i m : DY.Bytes} : MacLenOk m → MacLenOk (symEnc k i m)
  | trunc {a : DY.Bytes} : MacLenOk a → MacLenOk (trunc8 a)
  | kemPk (s : DY.Bytes) : MacLenOk (kemPk s)
  | kemEncap (pk e : DY.Bytes) : MacLenOk (kemEncap pk e).1
  | kemSS (pk e : DY.Bytes) : MacLenOk (kemEncap pk e).2
  | kemRej (sk c : DY.Bytes) : MacLenOk (kemRejKey sk c)
  | trWire (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
      (ev : DY.TrWire.EncodingVariation) :
      MacLenOk rk → MacLenOk ct → MacLenOk pq →
      MacLenOk (DY.TrWire.trWireMsg v rk c pc ct pq ev)

theorem macLenOk_computeMac (mk sIk rIk w : DY.Bytes) :
    MacLenOk (computeMac mk sIk rIk w) := .trunc (.kdf _ _)

theorem macLenOk_litOf (bs : HwBytes) : MacLenOk (litOf bs) := .lit _

theorem macLenOk_trunc_kdf (a b : DY.Bytes) : MacLenOk (trunc8 (kdfExtract a b)) :=
  .trunc (.kdf a b)

section LengthHelpers
unseal DY.Bytes

private theorem length_randTerm_eq (ts sz : Nat) : (randTerm ts sz).length = sz := by
  change DY.Bytes.length (({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack) = sz
  rw [DY.Bytes.length.eq]; exact DY.Random.Random.length_eq_1 ts sz _

private theorem length_kdfExtract_eq (a b : DY.Bytes) : (kdfExtract a b).length = 32 := by
  change DY.Bytes.length (({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack) = 32
  rw [DY.Bytes.length.eq]; exact DY.KdfExtract.KdfExtract.SubF.length_eq_1 { salt := a, ikm := b } _

end LengthHelpers

private theorem length_symEnc_eq (k i m : DY.Bytes) :
    (symEnc k i m).length = 16 * (m.length / 16 + 1) := by
  simp only [symEnc]; grind [DY.SymEnc.Enc.SubF.length]

private theorem length_kemPk_eq (s : DY.Bytes) : (kemPk s).length = 1568 := by
  simp only [kemPk]; grind [DY.PQKem.Pk.SubF.length]

private theorem length_kemEncap_eq (pk e : DY.Bytes) : (kemEncap pk e).1.length = 1568 := by
  simp only [kemEncap]; grind [DY.PQKem.Encap.SubF.length]

private theorem length_kemSS_eq (pk e : DY.Bytes) : (kemEncap pk e).2.length = 32 := by
  simp only [kemEncap]; grind [DY.PQKem.SharedSecret.SubF.length]

private theorem length_kemRej_eq (sk c : DY.Bytes) : (kemRejKey sk c).length = 32 := by
  simp only [kemRejKey]; grind [DY.PQKem.RejKey.SubF.length]

private theorem length_trWireMsg_eq (v : UInt8) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    (DY.TrWire.trWireMsg v rk c pc ct pq ev).length =
      1 + rk.length + 4 + 4 + ct.length + pq.length := by
  simp only [DY.TrWire.trWireMsg]; grind [DY.TrWire.TrWireMsg.SubF.length]

theorem mapRandIdx_length_of_macLenOk (f : Nat → Nat) {u : DY.Bytes} (hu : MacLenOk u) :
    (mapRandIdx f u).length = u.length := by
  induction hu with
  | rand ts sz => rw [mapRandIdx_randTerm, length_randTerm_eq, length_randTerm_eq]
  | lit b => rw [mapRandIdx_literalToBytes]
  | concat _ _ ih1 ih2 => rw [mapRandIdx_concat, DY.Concat.length_concat, DY.Concat.length_concat, ih1, ih2]
  | kdf a b => rw [mapRandIdx_kdf, length_kdfExtract_eq, length_kdfExtract_eq]
  | sym _ ih => rw [mapRandIdx_sym, length_symEnc_eq, length_symEnc_eq, ih]
  | trunc _ ih => rw [mapRandIdx_trunc, DY.Trunc.length_trunc8, DY.Trunc.length_trunc8, ih]
  | kemPk s => rw [mapRandIdx_kemPk, length_kemPk_eq, length_kemPk_eq]
  | kemEncap pk e =>
    change (mapRandIdx f ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).length = _
    rw [mapRandIdx_kemEncap]; exact (length_kemEncap_eq _ _).trans (length_kemEncap_eq _ _).symm
  | kemSS pk e =>
    change (mapRandIdx f ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).length = _
    rw [mapRandIdx_kemSS]; exact (length_kemSS_eq _ _).trans (length_kemSS_eq _ _).symm
  | kemRej sk c =>
    change (mapRandIdx f ({ sk, cipher := c } : DY.PQKem.RejKey.SubF DY.Bytes).pack).length = _
    rw [mapRandIdx_kemRej]; exact (length_kemRej_eq _ _).trans (length_kemRej_eq _ _).symm
  | trWire v rk c pc ct pq ev _ _ _ ih1 ih2 ih3 =>
    have h1 := mapRandIdx_trWire f (DY.TrWire.TrWireMsg.SubF.mk v rk c pc ct pq ev)
    rw [show mapRandIdx f (DY.TrWire.trWireMsg v rk c pc ct pq ev) =
      DY.TrWire.trWireMsg v (mapRandIdx f rk) c pc (mapRandIdx f ct) (mapRandIdx f pq) ev from h1,
      length_trWireMsg_eq, length_trWireMsg_eq, ih1, ih2, ih3]

theorem parseTrSignalMsg_mac_length {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) : msg.mac.length = 8 := by
  unfold parseTrSignalMsg at hp
  rcases hsp : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsp] at hp; cases hp
  · rw [hsp] at hp; dsimp only [Bind.bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; dsimp only [Pure.pure] at hp; injection hp with hmsg; subst hmsg
      have ⟨hlen, hsum⟩ := DY.Concat.length_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp
      have hwire_len : 9 ≤ wire.length := by
        rw [DY.TrWire.trWireMsg_of_fields? hwf, length_trWireMsg_eq]; omega
      have htr8 : DY.Trunc.trunc8Length = 8 := rfl
      rw [htr8] at hlen hsum; dsimp only; omega

theorem shiftTerm_parseTrSignalMsg_of_macLenOk (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) (hm : MacLenOk msg.mac) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) :=
  shiftTerm_parseTrSignalMsg_of_mac_length8 L₀ Δ hp
    ((mapRandIdx_length_of_macLenOk (shiftIdx L₀ Δ) hm).trans (parseTrSignalMsg_mac_length hp))

theorem spqrHeadedKg_shiftTerm (L₀ Δ : Nat) (t : DY.Bytes) :
    spqrHeadedKg (shiftTerm L₀ Δ t) = spqrHeaded t :=
  mapRandIdx_spqrHeadedKg (shiftIdx L₀ Δ) t

theorem assumedInjectiveKg_shiftTerm (L₀ Δ : Nat) (t : DY.Bytes) :
    assumedInjectiveKg (shiftTerm L₀ Δ t) = assumedInjective t :=
  mapRandIdx_assumedInjectiveKg (shiftIdx L₀ Δ) t

/-! ## 2. Zero-Burden `StrictShiftSafe` and Automatic `TraceShiftSafe` -/

/-- Interpretation- and ghost-independent shift safety. -/
@[expose] def StrictShiftSafe (t : DY.Bytes) : Prop :=
  ∀ (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost), ShiftSafe interp ks g0 t

theorem strictShiftSafe_to_shiftSafe {t : DY.Bytes} (h : StrictShiftSafe t)
    (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost) :
    ShiftSafe interp ks g0 t := h interp ks g0

theorem strictShiftSafe_randTerm {ts sz : Nat}
    (h : sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    StrictShiftSafe (randTerm ts sz) :=
  fun i k g => (shiftSafe_randTerm i k g ts sz).mpr h

theorem strictShiftSafe_randTerm_of_ge18 {ts sz : Nat} (hge : 18 ≤ ts) :
    StrictShiftSafe (randTerm ts sz) :=
  strictShiftSafe_randTerm (Or.inr (by omega))

theorem strictShiftSafe_lit (b : ByteArray) : StrictShiftSafe (literalToBytes b) :=
  fun i k g => shiftSafe_lit i k g b

theorem strictShiftSafe_litOf (bs : HwBytes) : StrictShiftSafe (litOf bs) := strictShiftSafe_lit _

theorem strictShiftSafe_concat {l r : DY.Bytes} :
    StrictShiftSafe (concat l r) ↔ StrictShiftSafe l ∧ StrictShiftSafe r :=
  ⟨fun h => ⟨fun i k g => ((shiftSafe_concat i k g).mp (h i k g)).1,
             fun i k g => ((shiftSafe_concat i k g).mp (h i k g)).2⟩,
   fun ⟨hl, hr⟩ i k g => (shiftSafe_concat i k g).mpr ⟨hl i k g, hr i k g⟩⟩

theorem strictShiftSafe_dhPk {s : DY.Bytes} : StrictShiftSafe (dhPk s) ↔ StrictShiftSafe s :=
  ⟨fun h i k g => (shiftSafe_dhPk i k g).mp (h i k g),
   fun h i k g => (shiftSafe_dhPk i k g).mpr (h i k g)⟩

theorem strictShiftSafe_dh {a b : DY.Bytes} (ha : StrictShiftSafe a) (hb : StrictShiftSafe b) :
    StrictShiftSafe (dh a b) := fun i k g => shiftSafe_dh i k g (ha i k g) (hb i k g)

theorem strictShiftSafe_kdf {a b : DY.Bytes} :
    StrictShiftSafe (kdfExtract a b) ↔ StrictShiftSafe a ∧ StrictShiftSafe b :=
  ⟨fun h => ⟨fun i k g => ((shiftSafe_kdf i k g).mp (h i k g)).1,
             fun i k g => ((shiftSafe_kdf i k g).mp (h i k g)).2⟩,
   fun ⟨ha, hb⟩ i k g => (shiftSafe_kdf i k g).mpr ⟨ha i k g, hb i k g⟩⟩

theorem strictShiftSafe_sym {k iv m : DY.Bytes} :
    StrictShiftSafe (symEnc k iv m) ↔
      StrictShiftSafe k ∧ StrictShiftSafe iv ∧ StrictShiftSafe m :=
  ⟨fun h => ⟨fun i ks g => ((shiftSafe_sym i ks g).mp (h i ks g)).1,
             fun i ks g => ((shiftSafe_sym i ks g).mp (h i ks g)).2.1,
             fun i ks g => ((shiftSafe_sym i ks g).mp (h i ks g)).2.2⟩,
   fun ⟨hk, hiv, hm⟩ i ks g => (shiftSafe_sym i ks g).mpr ⟨hk i ks g, hiv i ks g, hm i ks g⟩⟩

theorem strictShiftSafe_symDec {k iv ct pt : DY.Bytes}
    (hdec : (symDec k iv ct : Option DY.Bytes) = some pt) (hct : StrictShiftSafe ct) :
    StrictShiftSafe pt := by
  rw [DY.SymEnc.symDec_eq_some k iv ct pt hdec] at hct; exact (strictShiftSafe_sym.mp hct).2.2

theorem strictShiftSafe_trunc {a : DY.Bytes} : StrictShiftSafe (trunc8 a) ↔ StrictShiftSafe a :=
  ⟨fun h i k g => (shiftSafe_trunc i k g).mp (h i k g),
   fun h i k g => (shiftSafe_trunc i k g).mpr (h i k g)⟩

theorem strictShiftSafe_normalizeX25519Key {t : DY.Bytes} (ht : StrictShiftSafe t) :
    StrictShiftSafe (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t; rw [hv] at hp; rw [← hp] at ht
    exact fun i k g => (shiftSafe_var i k g).mp (ht i k g)

theorem strictShiftSafe_agree {a b : DY.Bytes} (ha : StrictShiftSafe a) (hb : StrictShiftSafe b) :
    StrictShiftSafe (agree a b) := strictShiftSafe_dh (strictShiftSafe_normalizeX25519Key ha) hb

theorem strictShiftSafe_kemPk_16 : StrictShiftSafe (kemPk (randTerm 16 64)) :=
  fun i k g => (shiftSafe_kemPk i k g).mpr (Or.inl rfl)

theorem strictShiftSafe_kemEncap {pk e : DY.Bytes}
    (hpk : StrictShiftSafe pk) (he : StrictShiftSafe e) : StrictShiftSafe (kemEncap pk e).1 :=
  fun i k g => (shiftSafe_kemEncap i k g (x := { pk, entropy := e })).mpr ⟨hpk i k g, he i k g⟩

theorem strictShiftSafe_kemSS {pk e : DY.Bytes}
    (hpk : StrictShiftSafe pk) (he : StrictShiftSafe e) : StrictShiftSafe (kemEncap pk e).2 :=
  fun i k g => (shiftSafe_kemSS i k g (x := { pk, entropy := e })).mpr ⟨hpk i k g, he i k g⟩

theorem strictShiftSafe_kemRej_16 {ct : DY.Bytes} (hct : StrictShiftSafe ct) :
    StrictShiftSafe (kemRejKey (randTerm 16 64) ct) := fun i k g =>
  (shiftSafe_kemRej i k g (x := { sk := randTerm 16 64, cipher := ct })).mpr ⟨Or.inl rfl, hct i k g⟩

theorem strictShiftSafe_kemDecap {sk ct ss : DY.Bytes}
    (hdec : kemDecap sk ct = some ss) (hct : StrictShiftSafe ct) : StrictShiftSafe ss := by
  dsimp only [kemDecap, DY.PQKem.instCanPQKemBytes] at hdec
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec; dsimp only at hdec
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct; rw [hv] at hp; rw [← hp] at hct
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at hdec; cases hdec
    | some p =>
      rw [hv2] at hdec; dsimp only at hdec; split at hdec
      · injection hdec with hss; subst hss; intro i k g
        exact (shiftSafe_kemSS i k g (x := { pk := x.pk, entropy := x.entropy })).mpr
          ((shiftSafe_kemEncap i k g (x := x)).mp (hct i k g))
      · cases hdec

theorem strictShiftSafe_vk {s : DY.Bytes} (hs : StrictShiftSafe s) : StrictShiftSafe (vk s) :=
  fun i k g => (shiftSafe_vk i k g).mpr (hs i k g)

theorem strictShiftSafe_sign_11 {sk msg : DY.Bytes}
    (hsk : StrictShiftSafe sk) (hm : StrictShiftSafe msg) :
    StrictShiftSafe (sign sk (randTerm 11 64) msg) := fun i k g =>
  (shiftSafe_sign i k g (x := { sk, nonce := randTerm 11 64, msg })).mpr ⟨hsk i k g, Or.inl rfl, hm i k g⟩

theorem strictShiftSafe_sign_17 {sk msg : DY.Bytes}
    (hsk : StrictShiftSafe sk) (hm : StrictShiftSafe msg) :
    StrictShiftSafe (sign sk (randTerm 17 64) msg) := fun i k g =>
  (shiftSafe_sign i k g (x := { sk, nonce := randTerm 17 64, msg })).mpr
    ⟨hsk i k g, Or.inr (Or.inl rfl), hm i k g⟩

theorem strictShiftSafe_spqrInit {a p : DY.Bytes} (ha : StrictShiftSafe a) (hp : StrictShiftSafe p) :
    StrictShiftSafe (spqrInit a p) := fun i k g =>
  (shiftSafe_spqrInit i k g (x := { authKey := a, params := p })).mpr ⟨ha i k g, hp i k g⟩

theorem strictShiftSafe_spqrSend {st coins : DY.Bytes}
    (h1 : StrictShiftSafe st) (h2 : StrictShiftSafe coins) :
    StrictShiftSafe (spqrSend st coins).1 ∧ StrictShiftSafe (spqrSend st coins).2.1 ∧
    StrictShiftSafe (spqrSend st coins).2.2 := by
  simp only [spqrSend]
  refine ⟨fun i k g => (shiftSafe_spqrSendSt i k g (x := { st, coins })).mpr ⟨h1 i k g, h2 i k g⟩, ?_,
          fun i k g => (shiftSafe_spqrSendMsg i k g (x := { st, coins })).mpr ⟨h1 i k g, h2 i k g⟩⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact fun i k g => (shiftSafe_spqrSendKey i k g (x := { st, coins })).mpr ⟨h1 i k g, h2 i k g⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st; rw [hv] at hp; rw [← hp] at h1
    intro i k g; have ⟨ha, hp'⟩ := (shiftSafe_spqrInit i k g (x := x)).mp (h1 i k g)
    exact (shiftSafe_spqrChainKey i k g (x := { authKey := x.authKey, params := x.params, idx := _ })).mpr
      ⟨ha, hp', shiftSafe_lit i k g _⟩

theorem strictShiftSafe_spqrRecv {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (h1 : StrictShiftSafe st) (h2 : StrictShiftSafe msg) (hr : spqrRecv st msg idx = some r) :
    StrictShiftSafe r.1 ∧ StrictShiftSafe r.2 := by
  simp only [spqrRecv] at hr; split at hr; cases hr
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv] at hr; injection hr with hr'; subst hr'
    exact ⟨fun i k g => (shiftSafe_spqrRecvSt i k g (x := { st, msg })).mpr ⟨h1 i k g, h2 i k g⟩,
           fun i k g => (shiftSafe_spqrRecvKey i k g (x := { st, msg })).mpr ⟨h1 i k g, h2 i k g⟩⟩
  | some x =>
    rw [hv] at hr; dsimp only at hr
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st; rw [hv] at hp; rw [← hp] at h1
    cases hd : DY.Spqr.spqrParamsDir? x.params with
    | none => rw [hd] at hr; cases hr
    | some _ =>
      rw [hd] at hr; injection hr with hr'; subst hr'
      refine ⟨fun i k g => by
        rw [← hp]; exact (shiftSafe_spqrRecvSt i k g (x := { st := x.pack, msg })).mpr ⟨h1 i k g, h2 i k g⟩, ?_⟩
      split
      · exact strictShiftSafe_lit _
      · intro i k g; have ⟨ha, _⟩ := (shiftSafe_spqrInit i k g (x := x)).mp (h1 i k g)
        exact (shiftSafe_spqrChainKey i k g (x := { authKey := x.authKey, params := _, idx := _ })).mpr
          ⟨ha, shiftSafe_lit i k g _, shiftSafe_lit i k g _⟩

theorem strictShiftSafe_encodeEC {k : DY.Bytes} (hk : StrictShiftSafe k) :
    StrictShiftSafe (encodeEC k) := strictShiftSafe_concat.mpr ⟨strictShiftSafe_lit _, hk⟩

theorem strictShiftSafe_encodeKEM {k : DY.Bytes} (hk : StrictShiftSafe k) :
    StrictShiftSafe (encodeKEM k) := strictShiftSafe_concat.mpr ⟨strictShiftSafe_lit _, hk⟩

theorem strictShiftSafe_serializedIk {k : DY.Bytes} (hk : StrictShiftSafe k) :
    StrictShiftSafe (serializedIk k) := strictShiftSafe_concat.mpr ⟨strictShiftSafe_lit _, hk⟩

theorem strictShiftSafe_pqxdhIkm {d1 d2 d3 : DY.Bytes} {d4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : StrictShiftSafe d1) (h2 : StrictShiftSafe d2) (h3 : StrictShiftSafe d3)
    (h4 : ∀ x, d4 = some x → StrictShiftSafe x) (hss : StrictShiftSafe ss) :
    StrictShiftSafe (pqxdhIkm d1 d2 d3 d4 ss) := by
  unfold pqxdhIkm; cases d4 with
  | none => simp only [strictShiftSafe_concat]; exact ⟨strictShiftSafe_lit _, h1, h2, h3, hss⟩
  | some x => simp only [strictShiftSafe_concat]; exact ⟨strictShiftSafe_lit _, h1, h2, h3, h4 x rfl, hss⟩

theorem strictShiftSafe_hmac {k d : DY.Bytes} (hk : StrictShiftSafe k) (hd : StrictShiftSafe d) :
    StrictShiftSafe (hmac k d) := strictShiftSafe_kdf.mpr ⟨hk, hd⟩

theorem strictShiftSafe_hkdfBlock1 {prk info : DY.Bytes}
    (hp : StrictShiftSafe prk) (hi : StrictShiftSafe info) : StrictShiftSafe (hkdfBlock1 prk info) :=
  strictShiftSafe_hmac hp (strictShiftSafe_concat.mpr ⟨hi, strictShiftSafe_lit _⟩)

theorem strictShiftSafe_hkdfBlock2 {prk info : DY.Bytes}
    (hp : StrictShiftSafe prk) (hi : StrictShiftSafe info) : StrictShiftSafe (hkdfBlock2 prk info) :=
  strictShiftSafe_hmac hp (strictShiftSafe_concat.mpr
    ⟨strictShiftSafe_hkdfBlock1 hp hi, strictShiftSafe_concat.mpr ⟨hi, strictShiftSafe_lit _⟩⟩)

theorem strictShiftSafe_hkdfBlock3 {prk info : DY.Bytes}
    (hp : StrictShiftSafe prk) (hi : StrictShiftSafe info) : StrictShiftSafe (hkdfBlock3 prk info) :=
  strictShiftSafe_hmac hp (strictShiftSafe_concat.mpr
    ⟨strictShiftSafe_hkdfBlock2 hp hi, strictShiftSafe_concat.mpr ⟨hi, strictShiftSafe_lit _⟩⟩)

theorem strictShiftSafe_pqxdhKdf {ikm : DY.Bytes} (h : StrictShiftSafe ikm) :
    StrictShiftSafe (pqxdhKdf ikm).rk ∧ StrictShiftSafe (pqxdhKdf ikm).ck ∧
    StrictShiftSafe (pqxdhKdf ikm).pqr :=
  let hp := strictShiftSafe_hmac (strictShiftSafe_lit _) h
  ⟨strictShiftSafe_hkdfBlock1 hp (strictShiftSafe_lit _),
   strictShiftSafe_hkdfBlock2 hp (strictShiftSafe_lit _),
   strictShiftSafe_hkdfBlock3 hp (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_createChain {rk theirPk ourSk : DY.Bytes}
    (h1 : StrictShiftSafe rk) (h2 : StrictShiftSafe theirPk) (h3 : StrictShiftSafe ourSk) :
    StrictShiftSafe (createChain rk theirPk ourSk).1 ∧
    StrictShiftSafe (createChain rk theirPk ourSk).2 :=
  let hp := strictShiftSafe_hmac h1 (strictShiftSafe_agree h2 h3)
  ⟨strictShiftSafe_hkdfBlock1 hp (strictShiftSafe_lit _),
   strictShiftSafe_hkdfBlock2 hp (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_kdfCk {ck : DY.Bytes} (h : StrictShiftSafe ck) :
    StrictShiftSafe (kdfCk ck).1 ∧ StrictShiftSafe (kdfCk ck).2 :=
  ⟨strictShiftSafe_hmac h (strictShiftSafe_lit _), strictShiftSafe_hmac h (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_chainKeyAt {ck : DY.Bytes} (h : StrictShiftSafe ck) :
    ∀ n, StrictShiftSafe (chainKeyAt ck n)
  | 0 => h
  | n + 1 => strictShiftSafe_chainKeyAt (strictShiftSafe_kdfCk h).1 n

theorem strictShiftSafe_trMsgKeys {pqSalt seed : DY.Bytes}
    (h1 : StrictShiftSafe pqSalt) (h2 : StrictShiftSafe seed) :
    StrictShiftSafe (trMsgKeys pqSalt seed).cipherKey ∧
    StrictShiftSafe (trMsgKeys pqSalt seed).macKey ∧
    StrictShiftSafe (trMsgKeys pqSalt seed).iv :=
  let hp := strictShiftSafe_hmac h1 h2
  ⟨strictShiftSafe_hkdfBlock1 hp (strictShiftSafe_lit _),
   strictShiftSafe_hkdfBlock2 hp (strictShiftSafe_lit _),
   strictShiftSafe_hkdfBlock3 hp (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_computeMac {mk sIk rIk w : DY.Bytes}
    (h1 : StrictShiftSafe mk) (h2 : StrictShiftSafe sIk)
    (h3 : StrictShiftSafe rIk) (h4 : StrictShiftSafe w) :
    StrictShiftSafe (computeMac mk sIk rIk w) :=
  strictShiftSafe_trunc.mpr
    (strictShiftSafe_hmac h1 (strictShiftSafe_concat.mpr ⟨h2, strictShiftSafe_concat.mpr ⟨h3, h4⟩⟩))

theorem strictShiftSafe_trHonestWireMsg {rk ct pq : DY.Bytes} (c pc : UInt32)
    (h1 : StrictShiftSafe rk) (h2 : StrictShiftSafe ct) (h3 : StrictShiftSafe pq) :
    StrictShiftSafe (trHonestWireMsg rk c pc ct pq) := fun i k g =>
  (shiftSafe_trWire i k g (x := DY.TrWire.TrWireMsg.SubF.mk _ rk c pc ct pq _)).mpr
    ⟨h1 i k g, h2 i k g, h3 i k g⟩

theorem strictShiftSafe_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) (ht : StrictShiftSafe t) :
    StrictShiftSafe msg.wire ∧ StrictShiftSafe msg.mac ∧ StrictShiftSafe msg.ratchetKey ∧
    StrictShiftSafe msg.ciphertext ∧ StrictShiftSafe msg.pqRatchet := by
  obtain ⟨hteq, x, hwire, hrk, hct, hpq⟩ :=
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim.parseTrSignalMsg_subterms hp
  rw [hteq] at ht; obtain ⟨hw, hm⟩ := strictShiftSafe_concat.mp ht
  refine ⟨hw, hm, ?_, ?_, ?_⟩
  · intro i k g; rw [hwire] at hw; rw [← hrk]; exact ((shiftSafe_trWire i k g (x := x)).mp (hw i k g)).1
  · intro i k g; rw [hwire] at hw; rw [← hct]; exact ((shiftSafe_trWire i k g (x := x)).mp (hw i k g)).2.1
  · intro i k g; rw [hwire] at hw; rw [← hpq]; exact ((shiftSafe_trWire i k g (x := x)).mp (hw i k g)).2.2

/-- Every `DY.Bytes` field inside `TRState` satisfies `StrictShiftSafe`. -/
@[expose] def TRStateStrictSafe (st : TRState) : Prop :=
  StrictShiftSafe st.myIk ∧ StrictShiftSafe st.peerIk ∧ StrictShiftSafe st.rk ∧
  StrictShiftSafe st.dhs ∧ StrictShiftSafe st.cks ∧ StrictShiftSafe st.sid ∧
  StrictShiftSafe st.spqr ∧
  ∀ c ∈ st.recv, StrictShiftSafe c.ratchetKey ∧ StrictShiftSafe c.chainKey

/-- Every `DY.Bytes` field inside `TREvent` needed by protocol reads/views satisfies `StrictShiftSafe`. -/
@[expose] def TREventStrictSafe : TREvent → Prop
  | .SkippedKeyStored s pk _ seed _ _ => StrictShiftSafe s.sid ∧ StrictShiftSafe pk ∧ StrictShiftSafe seed
  | .Sent _ _ pk _ m => StrictShiftSafe pk ∧ StrictShiftSafe m
  | .Received _ _ pk _ m => StrictShiftSafe pk ∧ StrictShiftSafe m
  | _ => True

/-- Every `DY.Bytes` field inside `PQXDHEvent` needed by protocol reads/views satisfies `StrictShiftSafe`. -/
@[expose] def PQXDHEventStrictSafe : PQXDHEvent → Prop
  | .IdentityRegistered _ ik vk _ => StrictShiftSafe ik ∧ StrictShiftSafe vk
  | .BobDone _ _ ikB ikA spk pqpk opk ek ct keys =>
    StrictShiftSafe ikB ∧ StrictShiftSafe ikA ∧ StrictShiftSafe spk ∧ StrictShiftSafe pqpk ∧
    (∀ x, opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe ek ∧ StrictShiftSafe ct ∧
    StrictShiftSafe keys.rk ∧ StrictShiftSafe keys.ck ∧ StrictShiftSafe keys.pqr
  | .AliceDone _ _ ikA ikB spk pqpk opk ek ct keys =>
    StrictShiftSafe ikA ∧ StrictShiftSafe ikB ∧ StrictShiftSafe spk ∧ StrictShiftSafe pqpk ∧
    (∀ x, opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe ek ∧ StrictShiftSafe ct ∧
    StrictShiftSafe keys.rk ∧ StrictShiftSafe keys.ck ∧ StrictShiftSafe keys.pqr
  | _ => True

/-- Automatic trace-level invariant guaranteeing `StrictShiftSafe` on all protocol terms and exact
canonical handles for Bob's Kyber pre-key (`randTerm 16 64`) and OPK (`randTerm 22 32`). -/
structure TraceShiftSafe (L₀ : Nat) (tr0 : ExecTrace) : Prop where
  hL0 : 18 ≤ L₀
  len_ge : L₀ ≤ tr0.length
  net_safe : ∀ i m, tr0.getMessageSentAt i = some m → StrictShiftSafe m
  trSt_safe : ∀ i ls, tr0.getLocalStateAt TRState i = some ls → TRStateStrictSafe ls.state
  pqSt_safe : ∀ i ls, tr0.getLocalStateAt PQXDHState i = some ls →
    (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
    (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
    (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk)
  trEv_safe : ∀ i ev, tr0.getEventAt TREvent i = some ev → TREventStrictSafe ev
  pqEv_safe : ∀ i ev, tr0.getEventAt PQXDHEvent i = some ev → PQXDHEventStrictSafe ev

private structure TraceShiftSafeCore (tr0 : ExecTrace) : Prop where
  net_safe : ∀ i m, tr0.getMessageSentAt i = some m → StrictShiftSafe m
  trSt_safe : ∀ i ls, tr0.getLocalStateAt TRState i = some ls → TRStateStrictSafe ls.state
  pqSt_safe : ∀ i ls, tr0.getLocalStateAt PQXDHState i = some ls →
    (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
    (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
    (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk)
  trEv_safe : ∀ i ev, tr0.getEventAt TREvent i = some ev → TREventStrictSafe ev
  pqEv_safe : ∀ i ev, tr0.getEventAt PQXDHEvent i = some ev → PQXDHEventStrictSafe ev

private theorem core_append_gen {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E)
    (hs : TraceShiftSafeCore tr)
    (hNet : ∀ x, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option DY.Network.ExecEntryT) = some ⟨x⟩ → StrictShiftSafe x := by intro _ h; cases h)
    (hTrSt : ∀ ls, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) = some ⟨ls⟩ → TRStateStrictSafe ls.state :=
      by intro _ h; cases h)
    (hPqSt : ∀ ls, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) = some ⟨ls⟩ →
        (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
        (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
        (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk) := by intro _ h; cases h)
    (hTrEv : ∀ ev, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some ⟨ev⟩ → TREventStrictSafe ev :=
      by intro _ h; cases h)
    (hPqEv : ∀ ev, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some ⟨ev⟩ → PQXDHEventStrictSafe ev :=
      by intro _ h; cases h) :
    TraceShiftSafeCore (tr.append e) where
  net_safe i x hx := by
    rw [getMessageSentAt_eq_map] at hx; rcases Option.map_eq_some_iff.mp hx with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hp⟩
    · exact hs.net_safe i a.msg (by rw [getMessageSentAt_eq_map]; simp [hlt])
    · cases a; exact hNet _ hp
  trSt_safe i ls hls := by
    unfold DY.ExecTrace.getLocalStateAt at hls; rcases Option.map_eq_some_iff.mp hls with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hp⟩
    · exact hs.trSt_safe i a.st (by simp [DY.ExecTrace.getLocalStateAt, hlt])
    · cases a; exact hTrSt _ hp
  pqSt_safe i ls hls := by
    unfold DY.ExecTrace.getLocalStateAt at hls; rcases Option.map_eq_some_iff.mp hls with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hp⟩
    · exact hs.pqSt_safe i a.st (by simp [DY.ExecTrace.getLocalStateAt, hlt])
    · cases a; exact hPqSt _ hp
  trEv_safe i ev hev := by
    rw [getEventAt_eq_map] at hev; rcases Option.map_eq_some_iff.mp hev with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hp⟩
    · exact hs.trEv_safe i a.ev (by rw [getEventAt_eq_map]; simp [hlt])
    · cases a; exact hTrEv _ hp
  pqEv_safe i ev hev := by
    rw [getEventAt_eq_map] at hev; rcases Option.map_eq_some_iff.mp hev with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hp⟩
    · exact hs.pqEv_safe i a.ev (by rw [getEventAt_eq_map]; simp [hlt])
    · cases a; exact hPqEv _ hp

private theorem tss_of_core {L₀ : Nat} {tr : ExecTrace} (hL0 : 18 ≤ L₀)
    (hlen : L₀ ≤ tr.length) (hc : TraceShiftSafeCore tr) : TraceShiftSafe L₀ tr :=
  ⟨hL0, hlen, hc.net_safe, hc.trSt_safe, hc.pqSt_safe, hc.trEv_safe, hc.pqEv_safe⟩

private theorem tss_append {E : Type} [ExecTraceTypes.Has E] {L₀ : Nat} {tr : ExecTrace} (e : E)
    (hs : TraceShiftSafe L₀ tr)
    (hc : TraceShiftSafeCore tr → TraceShiftSafeCore (tr.append e)) :
    TraceShiftSafe L₀ (tr.append e) :=
  tss_of_core hs.hL0 (by rw [append_length]; have := hs.len_ge; omega)
    (hc ⟨hs.net_safe, hs.trSt_safe, hs.pqSt_safe, hs.trEv_safe, hs.pqEv_safe⟩)

private theorem tss_net {L₀ : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (hs : TraceShiftSafe L₀ tr) (hm : StrictShiftSafe m) : TraceShiftSafe L₀ (tr.append (NetE m)) :=
  tss_append (NetE m) hs (core_append_gen _ · (hNet := fun _ h => by injection h with h1; cases h1; exact hm))

private theorem tss_rnd {L₀ : Nat} {tr : ExecTrace} (sz : Nat) (hs : TraceShiftSafe L₀ tr) :
    TraceShiftSafe L₀ (tr.append (RndE sz)) :=
  tss_append (RndE sz) hs (core_append_gen _)

private theorem tss_trSt {L₀ : Nat} {tr : ExecTrace} {p : Participant} {st : TRState}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st) : TraceShiftSafe L₀ (tr.append (TRStE p st)) :=
  tss_append (TRStE p st) hs (core_append_gen _ · (hTrSt := fun _ h => by injection h with h1; cases h1; exact hst))

private theorem tss_trEv {L₀ : Nat} {tr : ExecTrace} {ev : TREvent}
    (hs : TraceShiftSafe L₀ tr) (hev : TREventStrictSafe ev) : TraceShiftSafe L₀ (tr.append (TREvE ev)) :=
  tss_append (TREvE ev) hs (core_append_gen _ · (hTrEv := fun _ h => by injection h with h1; cases h1; exact hev))

private theorem tss_pqEv {L₀ : Nat} {tr : ExecTrace} {ev : PQXDHEvent}
    (hs : TraceShiftSafe L₀ tr) (hev : PQXDHEventStrictSafe ev) : TraceShiftSafe L₀ (tr.append (EvE ev)) :=
  tss_append (EvE ev) hs (core_append_gen _ · (hPqEv := fun _ h => by injection h with h1; cases h1; exact hev))

private theorem tss_cEv {L₀ : Nat} {tr : ExecTrace} {ev : ComposedEvent} (hs : TraceShiftSafe L₀ tr) :
    TraceShiftSafe L₀ (tr.append (CEvE ev)) :=
  tss_append (CEvE ev) hs (core_append_gen _)

private theorem traceShiftSafe_setup_base (a b : Participant) (withOpk : Bool) :
    TraceShiftSafe (baseLen withOpk) (if withOpk then setupTr5 a b else setupTr4 a b) := by
  have hNil : TraceShiftSafeCore Trace.nil :=
    ⟨fun _ _ h => by rw [getMessageSentAt_eq_map] at h; simp [DY.Trace.at?] at h,
     fun _ _ h => by unfold DY.ExecTrace.getLocalStateAt at h; simp [DY.Trace.at?] at h,
     fun _ _ h => by unfold DY.ExecTrace.getLocalStateAt at h; simp [DY.Trace.at?] at h,
     fun _ _ h => by rw [getEventAt_eq_map] at h; simp [DY.Trace.at?] at h,
     fun _ _ h => by rw [getEventAt_eq_map] at h; simp [DY.Trace.at?] at h⟩
  have hRnd := fun {tr} (sz : Nat) (h : TraceShiftSafeCore tr) => core_append_gen (RndE sz) h
  have hNet := fun {tr} (m : DY.Bytes) (hm : StrictShiftSafe m) (h : TraceShiftSafeCore tr) =>
    core_append_gen (NetE m) h (hNet := fun _ he => by injection he with h1; cases h1; exact hm)
  have hEv := fun {tr} (ev : PQXDHEvent) (hev : PQXDHEventStrictSafe ev) (h : TraceShiftSafeCore tr) =>
    core_append_gen (EvE ev) h (hPqEv := fun _ he => by injection he with h1; cases h1; exact hev)
  have hSt := fun {tr} (p : Participant) (st : PQXDHState)
      (h1 : st.kind = .pqPrekey → st.sk = randTerm 16 64)
      (h2 : st.kind = .oneTimePrekey → st.sk = randTerm 22 32)
      (h3 : st.kind ≠ .pqPrekey → StrictShiftSafe st.sk) (h : TraceShiftSafeCore tr) =>
    core_append_gen (StE p st) h (hPqSt := fun _ he => by injection he with h'; cases h'; exact ⟨h1, h2, h3⟩)
  have hr0 : StrictShiftSafe (randTerm 0 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hr5 : StrictShiftSafe (randTerm 5 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hr10 : StrictShiftSafe (randTerm 10 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hr22 : StrictShiftSafe (randTerm 22 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hTr1 : TraceShiftSafeCore (Symbolic.Swarm.CREF.TR.setupTr1 a) :=
    hSt a { kind := .identity, sk := randTerm 0 32 } (fun h => by cases h) (fun h => by cases h) (fun _ => hr0)
      (hNet _ (strictShiftSafe_vk hr0) (hNet _ (strictShiftSafe_dhPk.mpr hr0)
        (hEv _ ⟨strictShiftSafe_dhPk.mpr hr0, strictShiftSafe_vk hr0⟩ (hRnd 32 hNil))))
  have hTr2 : TraceShiftSafeCore (Symbolic.Swarm.CREF.TR.setupTr2 a b) :=
    hSt b { kind := .identity, sk := randTerm 5 32 } (fun h => by cases h) (fun h => by cases h) (fun _ => hr5)
      (hNet _ (strictShiftSafe_vk hr5) (hNet _ (strictShiftSafe_dhPk.mpr hr5)
        (hEv _ ⟨strictShiftSafe_dhPk.mpr hr5, strictShiftSafe_vk hr5⟩ (hRnd 32 hTr1))))
  have hTr3 : TraceShiftSafeCore (Symbolic.Swarm.CREF.TR.setupTr3 a b) :=
    hNet _ (strictShiftSafe_sign_11 hr5 (strictShiftSafe_encodeEC (strictShiftSafe_dhPk.mpr hr10)))
      (hNet _ (strictShiftSafe_dhPk.mpr hr10)
        (hSt b { kind := .signedPrekey, sk := randTerm 10 32 } (fun h => by cases h) (fun h => by cases h)
          (fun _ => hr10) (hEv _ trivial (hRnd 64 (hRnd 32 hTr2)))))
  have hTr4 : TraceShiftSafeCore (setupTr4 a b) :=
    hNet _ (strictShiftSafe_sign_17 hr5 (strictShiftSafe_encodeKEM strictShiftSafe_kemPk_16))
      (hNet _ strictShiftSafe_kemPk_16
        (hSt b { kind := .pqPrekey, sk := randTerm 16 64 } (fun _ => rfl) (fun h => by cases h)
          (fun h => False.elim (h rfl)) (hEv _ trivial (hRnd 64 (hRnd 64 hTr3)))))
  cases withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte, baseLen]
    exact tss_of_core (by omega) (by rw [setupTr4_length]) hTr4
  · simp only [↓reduceIte, baseLen]
    exact tss_of_core (by omega) (by rw [setupTr5_length])
      (hNet _ (strictShiftSafe_dhPk.mpr hr22)
        (hSt b { kind := .oneTimePrekey, sk := randTerm 22 32 } (fun h => by cases h) (fun _ => rfl)
          (fun _ => hr22) (hEv _ trivial (hRnd 32 hTr4))))

theorem traceShiftSafe_setup (r0 : ProtocolSetup) (hNe : r0.alice ≠ r0.bob) :
    TraceShiftSafe (baseLen r0.withOpk) (setupTrace r0) := by
  rw [setupTrace_eq_explicit r0 hNe]; exact traceShiftSafe_setup_base r0.alice r0.bob r0.withOpk

/-! ### Internal `StrictShiftSafe` / `TraceShiftSafe` Helpers -/

private theorem strictShiftSafe_recvHalfStep {st : DRState} {pk rk' : DY.Bytes} {c : RecvChain}
    (hrk : StrictShiftSafe st.rk) (hdhs : StrictShiftSafe st.dhs) (hpk : StrictShiftSafe pk)
    (h : recvHalfStep st pk = some (rk', c)) :
    StrictShiftSafe rk' ∧ StrictShiftSafe c.ratchetKey ∧ StrictShiftSafe c.chainKey := by
  unfold recvHalfStep at h; split at h; cases h
  injection h with he; injection he with h1 h2; subst h1 h2
  have hcc := strictShiftSafe_createChain hrk hpk hdhs; exact ⟨hcc.1, hpk, hcc.2⟩

private theorem strictShiftSafe_consumeMessageKey {c c' : RecvChain} {counter : UInt32}
    {seed : DY.Bytes} (hrk : StrictShiftSafe c.ratchetKey) (hck : StrictShiftSafe c.chainKey)
    (h : consumeMessageKey c counter = some (seed, c')) :
    StrictShiftSafe seed ∧ StrictShiftSafe c'.ratchetKey ∧ StrictShiftSafe c'.chainKey := by
  unfold consumeMessageKey at h
  split at h; cases h; split at h; cases h; split at h; cases h
  injection h with he; injection he with h1 h2; subst h1 h2
  have hkdf := strictShiftSafe_kdfCk (strictShiftSafe_chainKeyAt hck (counter.toNat - c.index.toNat))
  exact ⟨hkdf.2, hrk, hkdf.1⟩

private theorem trStateStrictSafe_initAliceState {peer : Participant}
    {myIk peerIk dhs theirPk rk ck pqr : DY.Bytes}
    (h1 : StrictShiftSafe myIk) (h2 : StrictShiftSafe peerIk) (h3 : StrictShiftSafe dhs)
    (h4 : StrictShiftSafe theirPk) (h5 : StrictShiftSafe rk) (h6 : StrictShiftSafe ck)
    (h7 : StrictShiftSafe pqr) :
    TRStateStrictSafe (initAliceState peer myIk peerIk dhs theirPk rk ck pqr) := by
  have hcc := strictShiftSafe_createChain h5 h4 h3
  refine ⟨h1, h2, hcc.1, h3, hcc.2, strictShiftSafe_concat.mpr ⟨strictShiftSafe_dhPk.mpr h3, h5⟩,
    strictShiftSafe_spqrInit h7 (strictShiftSafe_lit _), ?_⟩
  intro c hc; simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact ⟨h4, h6⟩

private theorem trStateStrictSafe_initBobState {peer : Participant}
    {myIk peerIk spkSk theirPk rk ck pqr : DY.Bytes}
    (h1 : StrictShiftSafe myIk) (h2 : StrictShiftSafe peerIk) (h3 : StrictShiftSafe spkSk)
    (h4 : StrictShiftSafe theirPk) (h5 : StrictShiftSafe rk) (h6 : StrictShiftSafe ck)
    (h7 : StrictShiftSafe pqr) :
    TRStateStrictSafe (initBobState peer myIk peerIk spkSk theirPk rk ck pqr) :=
  ⟨h1, h2, h5, h3, h6, strictShiftSafe_concat.mpr ⟨strictShiftSafe_normalizeX25519Key h4, h5⟩,
   strictShiftSafe_spqrInit h7 (strictShiftSafe_lit _), fun _ hc => by simp [initBobState] at hc⟩

private theorem tss_logSkippedKeys {L₀ : Nat} {s : SessionInfo} {pk : DY.Bytes}
    {rIdx srcIdx : Nat} (hsid : StrictShiftSafe s.sid) (hpk : StrictShiftSafe pk) :
    ∀ k ck n tr, TraceShiftSafe L₀ tr → StrictShiftSafe ck →
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr).1 = some () ∧
      TraceShiftSafe L₀ ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr).2.val
  | 0, _, _, _, hs, _ => by unfold logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, hs⟩
  | k + 1, ck, n, tr, hs, hck => by
    unfold logSkippedKeys
    have hl := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) tr
    have hb := run_bind_step (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k) hl.1 hl.2
    rw [hb.1, hb.2]; have hkc := strictShiftSafe_kdfCk hck
    exact tss_logSkippedKeys hsid hpk k (kdfCk ck).1 (n + 1) _ (tss_trEv hs ⟨hsid, hpk, hkc.2⟩) hkc.1

private theorem tss_logMessageKeyAndStore {L₀ : Nat} {me : Participant}
    {s : SessionInfo} {dir : KeyDir} {seed pqSalt : DY.Bytes} {n : UInt32}
    {rIdx parentIdx : Nat} {st : TRState} {tr : ExecTrace}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st) :
    TraceShiftSafe L₀ ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parentIdx st).run tr).2.val := by
  unfold logMessageKeyAndStore
  have h1 := run_logEvent_eq (TREvent.MessageKey s dir seed pqSalt n rIdx parentIdx) tr
  rw [run_bind_tr_eq h1.1 h1.2, (run_storeLocalState_eq me st _).2]
  exact tss_trSt (tss_trEv hs trivial) hst

private theorem tss_pending_logRatchet {L₀ : Nat} {me : Participant} {p : PendingDecrypt}
    {tr : ExecTrace} (hs : TraceShiftSafe L₀ tr) :
    ((p.logRatchet me).run tr).1 = some () ∧ TraceShiftSafe L₀ ((p.logRatchet me).run tr).2.val := by
  unfold PendingDecrypt.logRatchet; cases p.ratcheted
  · simp [DY.Traceful.run_pure]; exact hs
  · simp only [↓reduceIte]
    have h1 := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (dhPk p.st.dhs)) tr
    have hb := run_bind_step (f := fun _ => DY.ProtocolEvent.logEvent
      (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))) h1.1 h1.2
    rw [hb.1, hb.2, (run_logEvent_eq _ _).1, (run_logEvent_eq _ _).2]
    exact ⟨rfl, tss_trEv (tss_trEv hs trivial) trivial⟩

private theorem tss_pending_commit {L₀ : Nat} {me : Participant}
    {p : PendingDecrypt} {parentIdx : Option Nat} {tr : ExecTrace}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe p.st)
    (hmsg_rk : StrictShiftSafe p.msg.ratchetKey) (hck : StrictShiftSafe p.c.chainKey)
    (hc'_rk : StrictShiftSafe p.c'.ratchetKey) (hc'_ck : StrictShiftSafe p.c'.chainKey)
    (hspqr' : StrictShiftSafe p.spqr') (hpt : StrictShiftSafe p.plaintext) :
    TraceShiftSafe L₀ ((p.commit me parentIdx).run tr).2.val := by
  have hst' : TRStateStrictSafe { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' } := by
    refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', ?_⟩
    intro rc hrc; unfold setRecvChain at hrc; obtain ⟨rc0, hrc0, rfl⟩ := List.mem_map.mp hrc
    split
    · exact ⟨hc'_rk, hc'_ck⟩
    · exact hst.2.2.2.2.2.2.2 rc0 hrc0
  have htail : ∀ lineageIdx tr0, TraceShiftSafe L₀ tr0 →
      TraceShiftSafe L₀ ((do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr0).2.val := by
    intro lineageIdx tr0 hs0
    have hsk := tss_logSkippedKeys (s := p.st.sessionInfo me) (pk := p.msg.ratchetKey)
      (rIdx := p.c.rIdx) (srcIdx := lineageIdx) hst.2.2.2.2.2.1 hmsg_rk
      (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr0 hs0 hck
    rw [run_bind_tr_eq hsk.1 rfl, run_bind_tr_eq (run_logEvent_eq _ _).1 (run_logEvent_eq _ _).2]
    exact tss_logMessageKeyAndStore (tss_trEv hsk.2 ⟨hmsg_rk, hpt⟩) hst'
  unfold PendingDecrypt.commit; cases parentIdx with
  | some idx => exact htail idx tr hs
  | none => have htl := run_traceLength_eq tr; rw [run_bind_tr_eq htl.1 htl.2]; exact htail _ tr hs

private theorem run_ensureReceiverChain_props {L₀ : Nat} {st : TRState} {theirPk : DY.Bytes}
    {tr : ExecTrace} {res : TRState × RecvChain × Bool}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st) (hpk : StrictShiftSafe theirPk)
    (hrun : ((ensureReceiverChain st theirPk).run tr).1 = some res) :
    TraceShiftSafe L₀ ((ensureReceiverChain st theirPk).run tr).2.val ∧
    TRStateStrictSafe res.1 ∧
    StrictShiftSafe res.2.1.ratchetKey ∧ StrictShiftSafe res.2.1.chainKey ∧
    res.1.peerIk = st.peerIk ∧ res.1.myIk = st.myIk := by
  unfold ensureReceiverChain at hrun ⊢
  cases hfc : findRecvChain st.recv theirPk with
  | some c0 =>
    simp only [hfc, DY.Traceful.run_pure, Option.some.injEq] at hrun ⊢; subst hrun
    have hc0 := hst.2.2.2.2.2.2.2 c0 (List.mem_of_find?_eq_some hfc)
    exact ⟨hs, hst, hc0.1, hc0.2, rfl, rfl⟩
  | none =>
    simp only [hfc] at hrun ⊢
    obtain ⟨⟨st', c0⟩, hdh, hpure, htr1⟩ := run_bind_some hrun
    dsimp only at hpure htr1; rw [DY.Traceful.run_pure] at hpure htr1; injection hpure with hres; subst hres
    unfold dhRatchetStep at hdh htr1 ⊢
    cases hrh : recvHalfStep st.toDRState theirPk with
    | none => simp [hrh, DY.Traceful.run_failure] at hdh
    | some p =>
      rcases p with ⟨rk1, c1⟩; simp only [hrh] at hdh htr1 ⊢
      obtain ⟨hrk1, hc1_rk, hc1_ck⟩ := strictShiftSafe_recvHalfStep hst.2.2.1 hst.2.2.2.1 hpk hrh
      obtain ⟨dhs, hgr, hp2, htr2⟩ := run_bind_some hdh
      have hgen := run_genRand_eq 32 tr; rw [hgen.1] at hgr; injection hgr with hdhs; subst hdhs
      rw [hgen.2, DY.Traceful.run_pure] at hp2 htr2
      injection hp2 with hp'; injection hp' with hst' hc0; subst hst' hc0
      have hdhs_s : StrictShiftSafe (randTerm tr.length 32) :=
        strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs.hL0 hs.len_ge)
      have hcc := strictShiftSafe_createChain hrk1 hpk hdhs_s
      have hpush : ∀ rc ∈ pushRecvChain st.recv c1,
          StrictShiftSafe rc.ratchetKey ∧ StrictShiftSafe rc.chainKey := fun rc hrc =>
        (List.mem_append.mp (List.mem_of_mem_drop hrc)).elim (hst.2.2.2.2.2.2.2 rc)
          (fun hsing => by simp only [List.mem_singleton] at hsing; subst hsing; exact ⟨hc1_rk, hc1_ck⟩)
      refine ⟨by rw [htr1, htr2]; exact tss_rnd 32 hs,
        ⟨hst.1, hst.2.1, hcc.1, hdhs_s, hcc.2, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hpush⟩,
        hc1_rk, hc1_ck, rfl, rfl⟩

private theorem run_decryptInMemory_props {L₀ : Nat} {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr : ExecTrace} {p : PendingDecrypt}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st0)
    (hmsg : StrictShiftSafe msg.wire ∧ StrictShiftSafe msg.mac ∧ StrictShiftSafe msg.ratchetKey ∧
            StrictShiftSafe msg.ciphertext ∧ StrictShiftSafe msg.pqRatchet)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr).1 = some p) :
    TraceShiftSafe L₀ ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr).2.val ∧
    TRStateStrictSafe p.st ∧ p.msg = msg ∧
    StrictShiftSafe p.c.chainKey ∧ StrictShiftSafe p.c'.ratchetKey ∧
    StrictShiftSafe p.c'.chainKey ∧ StrictShiftSafe p.spqr' ∧ StrictShiftSafe p.plaintext ∧
    ∃ pqSalt seed, msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st0.peerIk st0.myIk msg.wire := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st1, c, rat⟩, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hs1, hst1, hc_rk, hc_ck, hpeer, hmy⟩ := run_ensureReceiverChain_props hs hst hmsg.2.2.1 h1
  cases hcm : consumeMessageKey c msg.counter with
  | none => simp [hcm, DY.Traceful.run_failure] at h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩; simp only [hcm] at h2 htr1
    obtain ⟨_, hc'_rk, hc'_ck⟩ := strictShiftSafe_consumeMessageKey hc_rk hc_ck hcm
    cases hsp : spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩; simp only [hsp] at h2 htr1
      obtain ⟨hspqr', hkey⟩ := strictShiftSafe_spqrRecv hst1.2.2.2.2.2.2.1 hmsg.2.2.2.2 hsp
      obtain ⟨_, _, h4, htr2⟩ := run_bind_some h2; rw [(run_sendMessage_eq key _).2] at h4 htr2
      obtain ⟨pqSalt, h5, h6, htr3⟩ := run_bind_some h4; rw [(run_receiveMessage_some h5).2] at h6 htr3
      obtain ⟨pt, h7, hpure, htr4⟩ := run_bind_some h6
      obtain ⟨htr_vmd, hmac_eq, hdec_eq⟩ := run_verifyMacAndDecrypt_props h7
      rw [htr_vmd, DY.Traceful.run_pure] at hpure htr4; injection hpure with hp_eq; subst hp_eq
      refine ⟨by rw [htr1, htr2, htr3, htr4]; exact tss_net hs1 hkey,
        hst1, rfl, hc_ck, hc'_rk, hc'_ck, hspqr', strictShiftSafe_symDec hdec_eq hmsg.2.2.2.1,
        pqSalt, seed, by rw [← hpeer, ← hmy]; exact hmac_eq⟩

private theorem run_decryptInMemory_mac {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr : ExecTrace} {p : PendingDecrypt}
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr).1 = some p) : MacLenOk msg.mac := by
  unfold decryptInMemory at hrun; obtain ⟨⟨st1, c, _⟩, _, h2, _⟩ := run_bind_some hrun
  cases hcm : consumeMessageKey c msg.counter with
  | none => simp [hcm, DY.Traceful.run_failure] at h2
  | some _ =>
    simp only [hcm] at h2
    cases hsp : spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some _ =>
      simp only [hsp] at h2; obtain ⟨_, _, h4, _⟩ := run_bind_some h2
      obtain ⟨_, _, h6, _⟩ := run_bind_some h4; obtain ⟨_, h7, _, _⟩ := run_bind_some h6
      rw [(run_verifyMacAndDecrypt_props h7).2.1]; exact macLenOk_computeMac _ _ _ _

/-- Steps that preserve `TraceShiftSafe` (all shiftable steps except `compromisePQSPK` /
`invertDH` / `invertKEM`, which `checkEventsCompat` excludes). -/
@[expose] def IsCleanShiftStep (s : Step) : Prop :=
  IsShiftableStep s ∧ (∀ b idx, s ≠ .compromisePQSPK b idx) ∧
  (∀ h, s ≠ .invertDH h) ∧ (∀ h, s ≠ .invertKEM h)

/-- Every `.network msg` step in `ss` carries a `StrictShiftSafe` message. -/
@[expose] def StepsNetSafe (ss : List Step) : Prop :=
  ∀ s ∈ ss, ∀ msg, s = .network msg → StrictShiftSafe msg

theorem stepsNetSafe_nil : StepsNetSafe [] := fun _ h => nomatch h

theorem stepsNetSafe_cons {s : Step} {ss : List Step} :
    StepsNetSafe (s :: ss) ↔ (∀ msg, s = .network msg → StrictShiftSafe msg) ∧ StepsNetSafe ss :=
  ⟨fun h => ⟨fun msg hm => h s List.mem_cons_self msg hm, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩,
   fun ⟨h1, h2⟩ x hx => (List.mem_cons.mp hx).elim (· ▸ h1) (h2 x)⟩

theorem stepsNetSafe_append {ss₁ ss₂ : List Step} :
    StepsNetSafe (ss₁ ++ ss₂) ↔ StepsNetSafe ss₁ ∧ StepsNetSafe ss₂ :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩,
   fun ⟨h1, h2⟩ x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x)⟩

theorem stepsNetSafe_of_no_network {ss : List Step}
    (h : ∀ s ∈ ss, ∀ msg, s ≠ .network msg) : StepsNetSafe ss :=
  fun s hs msg hm => False.elim (h s hs msg hm)

theorem traceShiftSafe_step {L₀ : Nat} {tr0 : ExecTrace} {s : Step}
    (hs : TraceShiftSafe L₀ tr0) (hcl : IsCleanShiftStep s)
    (hnet : ∀ msg, s = .network msg → StrictShiftSafe msg)
    (hok : s.cls ≠ .invisible → s.ok tr0 = true) :
    TraceShiftSafe L₀ (s.next tr0) := by
  have hexpose : ((∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
      (∃ idx, s = .exposeSkipped idx)) → TraceShiftSafe L₀ (s.next tr0) := fun hkind => by
    rcases expose_step_cases_ev (tr := tr0) hkind with ⟨_, hnext⟩ | ⟨_, ev, val, hnext, hev_e, hsrc⟩
    · rw [hnext]; exact hs
    · rw [hnext]
      have hev : TREventStrictSafe ev := by cases ev <;> trivial
      have hval : StrictShiftSafe val := by
        rcases hsrc with ⟨me, idx, st, hst, hf⟩ | ⟨idx, si, pk, n, rIdx, srcIdx, hev'⟩
        · have hst_s := hs.trSt_safe _ _ hst
          rcases hf with rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩
          · exact hst_s.2.2.1
          · exact hst_s.2.2.2.1
          · exact hst_s.2.2.2.2.1
          · exact hst_s.2.2.2.2.2.2.1
          · exact (hst_s.2.2.2.2.2.2.2 c hc).2
        · exact (hs.trEv_safe _ _ hev').2.2
      exact tss_net (tss_trEv hs hev) hval
  have hcomp : ((∃ p idx, s = .compromiseIK p idx) ∨ (∃ b idx, s = .compromiseSPK b idx) ∨
      (∃ b idx, s = .compromiseOPK b idx)) → s.cls ≠ .invisible → TraceShiftSafe L₀ (s.next tr0) :=
    fun hkind hcls => by
      obtain ⟨p, idx, k, sk, ev, hne, hSt, hev_or, hnext⟩ := compromise_step_cases hkind (hok hcls)
      rw [hnext]
      have hev_s : PQXDHEventStrictSafe ev := by rcases hev_or with rfl | rfl | rfl <;> trivial
      exact tss_net (tss_pqEv hs hev_s) ((hs.pqSt_safe _ _ hSt).2.2 hne)
  cases s with
  | network msg =>
    have hn : (Step.network msg).next tr0 = ((DY.Network.sendMessage msg).run tr0).2.val :=
      stepIn_next_eq DY.Network.reachability msg tr0
    rw [hn, (run_sendMessage_eq msg tr0).2]; exact tss_net hs (hnet msg rfl)
  | registerIdentity _ | registerCorruptIdentity _ _
  | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _
  | messageEncryptAbort _ _ => exact False.elim hcl.1
  | compromisePQSPK b idx => exact False.elim (hcl.2.1 b idx rfl)
  | invertDH h => exact False.elim (hcl.2.2.1 h rfl)
  | invertKEM h => exact False.elim (hcl.2.2.2 h rfl)
  | breakDH =>
    have hn : Step.breakDH.next tr0 = (DY.Libsignal.PQXDH.breakDH.run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.breakDH; rw [(run_logEvent_eq PQXDHEvent.BrokenDH tr0).2]
    exact tss_pqEv hs trivial
  | breakKEM =>
    have hn : Step.breakKEM.next tr0 = (DY.Libsignal.PQXDH.breakKEM.run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.breakKEM; rw [(run_logEvent_eq PQXDHEvent.BrokenKEM tr0).2]
    exact tss_pqEv hs trivial
  | exposeKey me idx k => exact hexpose (Or.inl ⟨me, idx, k, rfl⟩)
  | exposeSpqr me idx => exact hexpose (Or.inr (Or.inl ⟨me, idx, rfl⟩))
  | exposeSkipped idx => exact hexpose (Or.inr (Or.inr ⟨idx, rfl⟩))
  | compromiseIK p idx => exact hcomp (Or.inl ⟨p, idx, rfl⟩) (by simp [Step.cls])
  | compromiseSPK b idx => exact hcomp (Or.inr (Or.inl ⟨b, idx, rfl⟩)) (by simp [Step.cls])
  | compromiseOPK b idx => exact hcomp (Or.inr (Or.inr ⟨b, idx, rfl⟩)) (by simp [Step.cls])
  | aliceStart a b idI regB bh =>
    obtain ⟨ikA, ikB, _, spk, _, pqpk, _, opk, _, _, hikA, hregB, hspk, _, hpq, _, _, _, hopk, htr⟩ :=
      aliceStart_exact_shape (hok (by simp [Step.cls]))
    dsimp only at htr; rw [htr]
    have hikA_s : StrictShiftSafe ikA := (hs.pqSt_safe _ _ hikA).2.2 (fun h => by cases h)
    have hikB_s : StrictShiftSafe ikB := (hs.pqEv_safe _ _ hregB).1
    have hspk_s := hs.net_safe _ _ hspk; have hpqpk_s := hs.net_safe _ _ hpq
    have hopk_s : ∀ x, opk = some x → StrictShiftSafe x := fun x hx => by
      obtain ⟨oi, _, hoi⟩ := hopk x hx; exact hs.net_safe _ _ hoi
    have hge18 : 18 ≤ tr0.length := Nat.le_trans hs.hL0 hs.len_ge
    have hek_s : StrictShiftSafe (randTerm tr0.length 32) := strictShiftSafe_randTerm_of_ge18 hge18
    have hent_s : StrictShiftSafe (randTerm (tr0.length + 1) 32) := strictShiftSafe_randTerm_of_ge18 (by omega)
    have hdhs_s : StrictShiftSafe (randTerm (tr0.length + 2) 32) := strictShiftSafe_randTerm_of_ge18 (by omega)
    have hct_s := strictShiftSafe_kemEncap hpqpk_s hent_s
    have hkeys_s := strictShiftSafe_pqxdhKdf (strictShiftSafe_pqxdhIkm
      (strictShiftSafe_agree hspk_s hikA_s) (strictShiftSafe_agree hikB_s hek_s)
      (strictShiftSafe_agree hspk_s hek_s)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx; exact strictShiftSafe_agree (hopk_s y hy) hek_s)
      (strictShiftSafe_kemSS hpqpk_s hent_s))
    have hst_s := trStateStrictSafe_initAliceState (peer := b)
      (strictShiftSafe_serializedIk (strictShiftSafe_dhPk.mpr hikA_s)) (strictShiftSafe_serializedIk hikB_s)
      hdhs_s hspk_s hkeys_s.1 hkeys_s.2.1 hkeys_s.2.2
    have h5 := tss_net (tss_net (tss_rnd 32 (tss_rnd 32 (tss_rnd 32 hs))) (strictShiftSafe_dhPk.mpr hek_s)) hct_s
    exact tss_trSt (tss_cEv (tss_trEv (tss_pqEv h5
      ⟨strictShiftSafe_dhPk.mpr hikA_s, hikB_s, hspk_s, hpqpk_s, hopk_s, strictShiftSafe_dhPk.mpr hek_s,
       hct_s, hkeys_s.1, hkeys_s.2.1, hkeys_s.2.2⟩) trivial)) hst_s
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    obtain ⟨ikB, spk, pqsk, ikA, _, ek, ct, raw, opkSk, _, o, msg, pending, trO, doneIdx,
      hikB, hspk, hpq, _, hopk_s, hopk_n, hregA, hek, hct, hrawNet, hp_msg, hbag, ho_eq,
      hdec, htrO, hnext⟩ := bobStart_run_shape (hok (by simp [Step.cls]))
    have hpq_eq : pqsk = randTerm 16 64 := (hs.pqSt_safe _ _ hpq).1 rfl; subst hpq_eq
    have hikB_s : StrictShiftSafe ikB := (hs.pqSt_safe _ _ hikB).2.2 (fun h => by cases h)
    have hspk_s : StrictShiftSafe spk := (hs.pqSt_safe _ _ hspk).2.2 (fun h => by cases h)
    have hikA_s : StrictShiftSafe ikA := (hs.pqEv_safe _ _ hregA).1
    have hek_s := hs.net_safe _ _ hek; have hct_s := hs.net_safe _ _ hct
    have hopkSk_s : ∀ s, opkSk = some s → StrictShiftSafe s := fun s hs' => by
      cases hko : kh.opk with
      | none => rw [hopk_n hko] at hs'; cases hs'
      | some i =>
        obtain ⟨s', hs1, hStO, _⟩ := hopk_s i hko
        rw [hs1] at hs'; injection hs' with hs'; subst hs'
        exact (hs.pqSt_safe _ _ hStO).2.2 (fun h => by cases h)
    have hss_s : StrictShiftSafe ((DY.Libsignal.PQXDH.errToOption (kemDecap (randTerm 16 64) ct)).getD
        (kemRejKey (randTerm 16 64) ct)) := by
      cases hd : kemDecap (randTerm 16 64) ct with
      | none => exact strictShiftSafe_kemRej_16 hct_s
      | some ss => exact strictShiftSafe_kemDecap hd hct_s
    have hkeys_s : StrictShiftSafe o.keys.rk ∧ StrictShiftSafe o.keys.ck ∧ StrictShiftSafe o.keys.pqr := by
      unfold bobAgreement at hbag; injection hbag with hk; rw [← hk]
      exact strictShiftSafe_pqxdhKdf (strictShiftSafe_pqxdhIkm (strictShiftSafe_agree hikA_s hspk_s)
        (strictShiftSafe_agree hek_s hikB_s) (strictShiftSafe_agree hek_s hspk_s)
        (fun x hx => by obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx; exact strictShiftSafe_agree hek_s (hopkSk_s y hy))
        hss_s)
    have ho_s : StrictShiftSafe o.ikB ∧ StrictShiftSafe o.ikA ∧ StrictShiftSafe o.spk ∧
        StrictShiftSafe o.spkSk ∧ StrictShiftSafe o.pqpk ∧
        (∀ x, o.opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe o.ek ∧ StrictShiftSafe o.ct := by
      rw [ho_eq]
      exact ⟨strictShiftSafe_dhPk.mpr hikB_s, hikA_s, strictShiftSafe_dhPk.mpr hspk_s, hspk_s,
        strictShiftSafe_kemPk_16, fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx; exact strictShiftSafe_dhPk.mpr (hopkSk_s y hy),
        hek_s, hct_s⟩
    have hmsg_s := strictShiftSafe_parseTrSignalMsg hp_msg (hs.net_safe _ _ hrawNet)
    have hst0_s := trStateStrictSafe_initBobState (peer := a)
      (strictShiftSafe_serializedIk ho_s.1) (strictShiftSafe_serializedIk ho_s.2.1)
      ho_s.2.2.2.1 hmsg_s.2.2.1 hkeys_s.1 hkeys_s.2.1 hkeys_s.2.2
    obtain ⟨hs_dec, hpst_s, hpmsg_eq, hck_s, hc'_rk, hc'_ck, hspqr'_s, hppt_s, _⟩ :=
      run_decryptInMemory_props hs hst0_s hmsg_s hdec
    have hs_trO : TraceShiftSafe L₀ trO := by
      rw [htrO]; cases o.opk with
      | none => exact hs_dec
      | some _ => exact tss_pqEv hs_dec trivial
    rw [hnext]
    have hs_bd := tss_pqEv (ev := .BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) hs_trO
      ⟨ho_s.1, ho_s.2.1, ho_s.2.2.1, ho_s.2.2.2.2.1, ho_s.2.2.2.2.2.1, ho_s.2.2.2.2.2.2.1,
       ho_s.2.2.2.2.2.2.2, hkeys_s.1, hkeys_s.2.1, hkeys_s.2.2⟩
    exact tss_pending_commit (tss_cEv (tss_pending_logRatchet (me := b) (p := pending) hs_bd).2)
      hpst_s (by rw [hpmsg_eq]; exact hmsg_s.2.2.1) hck_s hc'_rk hc'_ck hspqr'_s hppt_s
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    obtain ⟨st, pqSalt, hSt, hpqNet, hnext⟩ := messageEncrypt_run_shape (hok (by simp [Step.cls]))
    rw [hnext]; have hst_s := hs.trSt_safe _ _ hSt
    have hm_s : StrictShiftSafe (randTerm tr0.length 32) :=
      strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs.hL0 hs.len_ge)
    have hs1 := tss_rnd 32 hs
    set coins0 := randTerm (tr0.append (RndE 32)).length coinsLen
    have hc_s : StrictShiftSafe coins0 :=
      strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs1.hL0 hs1.len_ge)
    have hspqr := strictShiftSafe_spqrSend hst_s.2.2.2.2.2.2.1 hc_s
    have hs3 := tss_net (tss_rnd coinsLen hs1) hspqr.2.1
    have hkc := strictShiftSafe_kdfCk hst_s.2.2.2.2.1
    have hmk := strictShiftSafe_trMsgKeys (hs3.net_safe _ _ hpqNet) hkc.2
    have hwire := strictShiftSafe_trHonestWireMsg st.ns st.pn
      (strictShiftSafe_dhPk.mpr hst_s.2.2.2.1) (strictShiftSafe_sym.mpr ⟨hmk.1, hmk.2.2, hm_s⟩) hspqr.2.2
    have hst'_s : TRStateStrictSafe
        ({ st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (spqrSend st.spqr coins0).1 }) :=
      ⟨hst_s.1, hst_s.2.1, hst_s.2.2.1, hst_s.2.2.2.1, hkc.1, hst_s.2.2.2.2.2.1, hspqr.1, hst_s.2.2.2.2.2.2.2⟩
    exact tss_net (tss_trSt (tss_trEv (tss_trEv hs3 ⟨strictShiftSafe_dhPk.mpr hst_s.2.2.2.1, hm_s⟩) trivial) hst'_s)
      (strictShiftSafe_concat.mpr ⟨hwire, strictShiftSafe_computeMac hmk.2.1 hst_s.1 hst_s.2.1 hwire⟩)
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    obtain ⟨st, raw, msg, pending, hSt, hrawNet, hp_msg, hdec, hnext⟩ :=
      messageDecrypt_run_shape (hok (by simp [Step.cls]))
    have hmsg_s := strictShiftSafe_parseTrSignalMsg hp_msg (hs.net_safe _ _ hrawNet)
    obtain ⟨hs_dec, hpst_s, hpmsg_eq, hck_s, hc'_rk, hc'_ck, hspqr'_s, hppt_s, _⟩ :=
      run_decryptInMemory_props hs (hs.trSt_safe _ _ hSt) hmsg_s hdec
    rw [hnext]
    exact tss_pending_commit (tss_pending_logRatchet (me := me) (p := pending) hs_dec).2
      hpst_s (by rw [hpmsg_eq]; exact hmsg_s.2.2.1) hck_s hc'_rk hc'_ck hspqr'_s hppt_s
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    obtain ⟨st, raw, msg, s, pk, seed, pqSalt, pt, spqr', key, n, rIdx, srcIdx, hSt, hrawNet, hp_msg,
      _, hpk_eq, hsp, _, hdec_eq, hnext⟩ := messageDecryptSkipped_run_shape (hok (by simp [Step.cls]))
    rw [hnext]; have hst_s := hs.trSt_safe _ _ hSt
    have hmsg_s := strictShiftSafe_parseTrSignalMsg hp_msg (hs.net_safe _ _ hrawNet)
    obtain ⟨hspqr', hkey⟩ := strictShiftSafe_spqrRecv hst_s.2.2.2.2.2.2.1 hmsg_s.2.2.2.2 hsp
    exact tss_trSt (tss_trEv (tss_trEv (tss_trEv (tss_net hs hkey) trivial)
      ⟨by rw [hpk_eq]; exact hmsg_s.2.2.1, strictShiftSafe_symDec hdec_eq hmsg_s.2.2.2.1⟩) trivial)
      ⟨hst_s.1, hst_s.2.1, hst_s.2.2.1, hst_s.2.2.2.1, hst_s.2.2.2.2.1,
       hst_s.2.2.2.2.2.1, hspqr', hst_s.2.2.2.2.2.2.2⟩

/-! ## 3. Step-Level Extractors (MAC Shapes, `bobStart` Key Handles, `bobDoneBaseKeys`) -/

private theorem bobDoneBaseKeys_append_nonPq {E : Type} [ExecTraceTypes.Has E]
    (trX : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by rfl) :
    bobDoneBaseKeys (trX.append e) = bobDoneBaseKeys trX := by
  unfold bobDoneBaseKeys
  rw [append_length, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (trX.append e).getEventAt PQXDHEvent trX.length = none := by
    rw [getEventAt_eq_map]
    cases hat : ((trX.append e).at? trX.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rfl
    | some _ =>
      rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hp⟩
      · omega
      · rw [hnone] at hp; cases hp
  rw [hlast]; simp only [List.append_nil]
  refine List.filterMap_congr fun i hi => ?_
  rw [List.mem_range] at hi; rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt trX e hi]

private theorem bobDoneBaseKeys_append_pq (trX : ExecTrace) (ev : PQXDHEvent) :
    bobDoneBaseKeys (trX.append (EvE ev)) = bobDoneBaseKeys trX ++
      (match ev with | .BobDone _ _ _ _ _ _ _ ek _ _ => [ek] | _ => []) := by
  unfold bobDoneBaseKeys
  rw [append_length, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (trX.append (EvE ev)).getEventAt PQXDHEvent trX.length = some ev := by
    rw [getEventAt_eq_map, at?_append_eq trX (EvE ev)]; rfl
  rw [hlast]; congr 1
  · refine List.filterMap_congr fun i hi => ?_
    rw [List.mem_range] at hi; rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt trX _ hi]
  · cases ev <;> rfl

private theorem bobDoneBaseKeys_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ k ck n trX,
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run trX).1 = some () ∧
      bobDoneBaseKeys ((logSkippedKeys s pk rIdx srcIdx ck n k).run trX).2.val = bobDoneBaseKeys trX
  | 0, _, _, _ => by unfold logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | k + 1, ck, n, trX => by
    unfold logSkippedKeys
    have hl := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) trX
    have hb := run_bind_step (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k) hl.1 hl.2
    rw [hb.1, hb.2]
    have ih := bobDoneBaseKeys_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1)
      (trX.append (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx)))
    exact ⟨ih.1, ih.2.trans (bobDoneBaseKeys_append_nonPq _ _)⟩

private theorem bobDoneBaseKeys_logMessageKeyAndStore (me : Participant)
    (s : SessionInfo) (dir : KeyDir) (seed pqSalt : DY.Bytes) (n : UInt32)
    (rIdx parentIdx : Nat) (st : TRState) (trX : ExecTrace) :
    bobDoneBaseKeys ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parentIdx st).run trX).2.val =
      bobDoneBaseKeys trX := by
  unfold logMessageKeyAndStore
  have h1 := run_logEvent_eq (TREvent.MessageKey s dir seed pqSalt n rIdx parentIdx) trX
  rw [run_bind_tr_eq h1.1 h1.2, (run_storeLocalState_eq me st _).2,
    bobDoneBaseKeys_append_nonPq, bobDoneBaseKeys_append_nonPq]

private theorem bobDoneBaseKeys_pendingLogRatchet (p : PendingDecrypt) (me : Participant) (trX : ExecTrace) :
    ((p.logRatchet me).run trX).1 = some () ∧
    bobDoneBaseKeys ((p.logRatchet me).run trX).2.val = bobDoneBaseKeys trX := by
  unfold PendingDecrypt.logRatchet; cases p.ratcheted
  · simp [DY.Traceful.run_pure]
  · simp only [↓reduceIte]
    have h1 := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (dhPk p.st.dhs)) trX
    have hb := run_bind_step (f := fun _ => DY.ProtocolEvent.logEvent
      (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))) h1.1 h1.2
    rw [hb.1, hb.2, (run_logEvent_eq _ _).1, (run_logEvent_eq _ _).2]
    exact ⟨rfl, by rw [bobDoneBaseKeys_append_nonPq, bobDoneBaseKeys_append_nonPq]⟩

private theorem bobDoneBaseKeys_pendingCommit (p : PendingDecrypt) (me : Participant)
    (parentIdx : Option Nat) (trX : ExecTrace) :
    bobDoneBaseKeys ((p.commit me parentIdx).run trX).2.val = bobDoneBaseKeys trX := by
  have htail : ∀ lineageIdx tr0,
      bobDoneBaseKeys ((do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr0).2.val =
      bobDoneBaseKeys tr0 := fun lineageIdx tr0 => by
    have hsk := bobDoneBaseKeys_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
      lineageIdx (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr0
    rw [run_bind_tr_eq hsk.1 rfl, run_bind_tr_eq (run_logEvent_eq _ _).1 (run_logEvent_eq _ _).2,
      bobDoneBaseKeys_logMessageKeyAndStore, bobDoneBaseKeys_append_nonPq, hsk.2]
  unfold PendingDecrypt.commit; cases parentIdx with
  | some idx => exact htail idx trX
  | none => have htl := run_traceLength_eq trX; rw [run_bind_tr_eq htl.1 htl.2]; exact htail _ trX

private theorem bobDoneBaseKeys_decryptInMemory {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {trX : ExecTrace} {p : PendingDecrypt}
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trX).1 = some p) :
    bobDoneBaseKeys ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trX).2.val = bobDoneBaseKeys trX := by
  unfold decryptInMemory at hrun ⊢; obtain ⟨⟨st1, c, _⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have hbd1 : bobDoneBaseKeys ((ensureReceiverChain st0 msg.ratchetKey).run trX).2.val = bobDoneBaseKeys trX := by
    unfold ensureReceiverChain at h1 ⊢
    cases hfc : findRecvChain st0.recv msg.ratchetKey with
    | some _ => simp only [DY.Traceful.run_pure]
    | none =>
      simp only [hfc] at h1 ⊢; obtain ⟨_, hdh, _, htr_e⟩ := run_bind_some h1
      rw [DY.Traceful.run_pure] at htr_e; unfold dhRatchetStep at hdh htr_e ⊢
      cases hrh : recvHalfStep st0.toDRState msg.ratchetKey with
      | none => simp [hrh, DY.Traceful.run_failure] at hdh
      | some _ =>
        simp only [hrh] at hdh htr_e ⊢; obtain ⟨_, _, _, htr_d⟩ := run_bind_some hdh
        rw [(run_genRand_eq 32 trX).2, DY.Traceful.run_pure] at htr_d
        rw [htr_e, htr_d, bobDoneBaseKeys_append_nonPq]
  cases hcm : consumeMessageKey c msg.counter with
  | none => simp [hcm, DY.Traceful.run_failure] at h2
  | some _ =>
    simp only [hcm] at h2 htr1
    cases hsp : spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some sk =>
      simp only [hsp] at h2 htr1
      obtain ⟨_, _, h4, htr2⟩ := run_bind_some h2; rw [(run_sendMessage_eq sk.2 _).2] at h4 htr2
      obtain ⟨_, h5, h6, htr3⟩ := run_bind_some h4; rw [(run_receiveMessage_some h5).2] at h6 htr3
      obtain ⟨_, h7, _, htr4⟩ := run_bind_some h6; rw [(run_verifyMacAndDecrypt_props h7).1] at htr4
      rw [htr1, htr2, htr3, htr4, DY.Traceful.run_pure, bobDoneBaseKeys_append_nonPq, hbd1]

theorem messageEncrypt_lastSent_macLenOk {tr0 : ExecTrace}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat} {msg : DY.Bytes}
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr0 = true)
    (hlast : lastSent tr0 ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0) = some msg) :
    ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac := by
  obtain ⟨st, pqSalt, _, _, hnext⟩ := messageEncrypt_run_shape hok
  set m := randTerm tr0.length 32; set coins := randTerm (tr0.append (RndE 32)).length coinsLen
  set spqrOut := spqrSend st.spqr coins; set ckOut := kdfCk st.cks; set keys := trMsgKeys pqSalt ckOut.2
  set w := trHonestWireMsg (dhPk st.dhs) st.ns st.pn (symEnc keys.cipherKey keys.iv m) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk w
  have hlast_eq : lastSent tr0 ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0) =
      some (concat w mac) := by
    rw [hnext]; unfold lastSent
    set tr6 := (((((tr0.append (RndE 32)).append (RndE coinsLen)).append (NetE spqrOut.2.1)).append
      (TREvE (.Sent me st.peer (dhPk st.dhs) st.ns m))).append
      (TREvE (.MessageKey (st.sessionInfo me) .sender ckOut.2 pqSalt st.ns st.rIdx stateIdx))).append
      (TRStE me { st with cks := ckOut.1, ns := st.ns + 1, spqr := spqrOut.1 })
    have hlt : tr0.length < (tr6.append (NetE (concat w mac))).length := by
      simp [tr6, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    simp only [hlt, ↓reduceIte]; rw [append_length, Nat.add_sub_cancel, getMessageSentAt_append_self]
  have hmeq : msg = concat w mac := Option.some.inj (hlast.symm.trans hlast_eq); subst hmeq
  have hmac_len : mac.length = 8 := by
    dsimp only [mac]; unfold computeMac hmac; rw [DY.Trunc.length_trunc8, length_kdfExtract_eq]; rfl
  refine ⟨{ wire := w, mac, version := messageVersion, ratchetKey := dhPk st.dhs, counter := st.ns,
            ciphertext := symEnc keys.cipherKey keys.iv m, pqRatchet := spqrOut.2.2 },
    ?_, macLenOk_computeMac _ _ _ _⟩
  unfold parseTrSignalMsg
  have hsub : (concat w mac).length - DY.Trunc.trunc8Length = w.length := by
    rw [DY.Concat.length_concat, hmac_len]; unfold DY.Trunc.trunc8Length; omega
  rw [hsub, DY.Concat.split_concat]
  simp only [Bind.bind, Option.bind, Pure.pure, w, trHonestWireMsg, DY.TrWire.trWireMsgFields?_trWireMsg]; rfl

theorem bobStart_ok_extract {L₀ : Nat} {tr0 : ExecTrace}
    {b a : Participant} {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} (hs : TraceShiftSafe L₀ tr0)
    (hok : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).ok tr0 = true) :
    ((getKey b kh.pqspk .pqPrekey).run tr0).1 = some (randTerm 16 64) ∧
    (∀ i, kh.opk = some i → ((getKey b i .oneTimePrekey).run tr0).1 = some (randTerm 22 32)) ∧
    (∀ raw, tr0.getMessageSentAt mh.msg = some raw → ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac) ∧
    ∃ ek, tr0.getMessageSentAt mh.ek = some ek ∧
      ek ∈ bobDoneBaseKeys ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0) ∧
      ∀ ek', ek' ∈ bobDoneBaseKeys ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0) →
        ek' ∈ bobDoneBaseKeys tr0 ∨ ek' = ek := by
  obtain ⟨_, _, pqsk, _, _, ek, _, raw0, _, _, o, msg, pending, trO, _,
    _, _, hpq, hgkPq, hopk_s, _, _, hek, _, hrawNet, hp_msg, _, ho_eq, hdec, htrO, hnext⟩ :=
    bobStart_run_shape hok
  have hpq_eq : pqsk = randTerm 16 64 := (hs.pqSt_safe _ _ hpq).1 rfl; subst hpq_eq
  have hbd_trO : bobDoneBaseKeys trO = bobDoneBaseKeys tr0 := by
    rw [htrO]; cases o.opk with
    | none => exact bobDoneBaseKeys_decryptInMemory hdec
    | some _ => rw [bobDoneBaseKeys_append_pq, List.append_nil, bobDoneBaseKeys_decryptInMemory hdec]
  have hbd_final : bobDoneBaseKeys ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0) =
      bobDoneBaseKeys tr0 ++ [ek] := by
    rw [hnext, bobDoneBaseKeys_pendingCommit, bobDoneBaseKeys_append_nonPq,
      (bobDoneBaseKeys_pendingLogRatchet pending b _).2, bobDoneBaseKeys_append_pq, hbd_trO, ho_eq]
  refine ⟨hgkPq, fun i hi => by
      obtain ⟨s, _, hStO, hgkO⟩ := hopk_s i hi
      have hs_eq : s = randTerm 22 32 := (hs.pqSt_safe _ _ hStO).2.1 rfl
      rw [hs_eq] at hgkO; exact hgkO,
    fun raw hraw => by
      have : raw = raw0 := Option.some.inj (hraw.symm.trans hrawNet); subst this
      exact ⟨msg, hp_msg, run_decryptInMemory_mac hdec⟩,
    ek, hek, by rw [hbd_final]; simp, fun ek' hek' => by
      rw [hbd_final, List.mem_append, List.mem_singleton] at hek'; exact hek'⟩

theorem messageDecrypt_ok_macLenOk {tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr0 = true)
    {raw : DY.Bytes} (hraw : tr0.getMessageSentAt msgIdx = some raw) :
    ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac := by
  obtain ⟨_, raw0, msg, _, _, hrawNet, hp_msg, hdec, _⟩ := messageDecrypt_run_shape hok
  have : raw = raw0 := Option.some.inj (hraw.symm.trans hrawNet); subst this
  exact ⟨msg, hp_msg, run_decryptInMemory_mac hdec⟩

theorem messageDecryptSkipped_ok_macLenOk {tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr0 = true)
    {raw : DY.Bytes} (hraw : tr0.getMessageSentAt msgIdx = some raw) :
    ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac := by
  obtain ⟨_, raw0, msg, _, _, _, _, _, _, _, _, _, _, _, hrawNet, hp_msg, _, _, _, hmac, _, _⟩ :=
    messageDecryptSkipped_run_shape hok
  have : raw = raw0 := Option.some.inj (hraw.symm.trans hrawNet); subst this
  exact ⟨msg, hp_msg, by rw [hmac]; exact macLenOk_computeMac _ _ _ _⟩

theorem bobDoneBaseKeys_eq_of_ne_bobStart {tr0 : ExecTrace} {s : Step}
    (hcl : IsCleanShiftStep s) (hne : ∀ b a kh r mh p i, s ≠ .bobStart b a kh r mh p i)
    (hok : s.cls ≠ .invisible → s.ok tr0 = true) :
    bobDoneBaseKeys (s.next tr0) = bobDoneBaseKeys tr0 := by
  have hexpose : ((∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
      (∃ idx, s = .exposeSkipped idx)) → bobDoneBaseKeys (s.next tr0) = bobDoneBaseKeys tr0 := fun hkind => by
    rcases expose_step_cases (tr := tr0) hkind with ⟨_, hnext⟩ | ⟨_, _, _, hnext, _, _⟩
    · rw [hnext]
    · rw [hnext, bobDoneBaseKeys_append_nonPq, bobDoneBaseKeys_append_nonPq]
  have hcomp : ((∃ p idx, s = .compromiseIK p idx) ∨ (∃ b idx, s = .compromiseSPK b idx) ∨
      (∃ b idx, s = .compromiseOPK b idx)) → s.cls ≠ .invisible →
      bobDoneBaseKeys (s.next tr0) = bobDoneBaseKeys tr0 := fun hkind hcls => by
    obtain ⟨_, _, _, _, ev, _, _, hev_or, hnext⟩ := compromise_step_cases hkind (hok hcls)
    rw [hnext, bobDoneBaseKeys_append_nonPq, bobDoneBaseKeys_append_pq]
    rcases hev_or with rfl | rfl | rfl <;> exact List.append_nil _
  cases s with
  | network msg =>
    have hn : (Step.network msg).next tr0 = ((DY.Network.sendMessage msg).run tr0).2.val :=
      stepIn_next_eq DY.Network.reachability msg tr0
    rw [hn, (run_sendMessage_eq msg tr0).2, bobDoneBaseKeys_append_nonPq]
  | registerIdentity _ | registerCorruptIdentity _ _
  | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _
  | messageEncryptAbort _ _ => exact False.elim hcl.1
  | compromisePQSPK b idx => exact False.elim (hcl.2.1 b idx rfl)
  | invertDH h => exact False.elim (hcl.2.2.1 h rfl)
  | invertKEM h => exact False.elim (hcl.2.2.2 h rfl)
  | bobStart b a kh r mh p i => exact False.elim (hne b a kh r mh p i rfl)
  | breakDH =>
    have hn : Step.breakDH.next tr0 = (DY.Libsignal.PQXDH.breakDH.run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.breakDH
    rw [(run_logEvent_eq PQXDHEvent.BrokenDH tr0).2, bobDoneBaseKeys_append_pq, List.append_nil]
  | breakKEM =>
    have hn : Step.breakKEM.next tr0 = (DY.Libsignal.PQXDH.breakKEM.run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.breakKEM
    rw [(run_logEvent_eq PQXDHEvent.BrokenKEM tr0).2, bobDoneBaseKeys_append_pq, List.append_nil]
  | exposeKey me idx k => exact hexpose (Or.inl ⟨me, idx, k, rfl⟩)
  | exposeSpqr me idx => exact hexpose (Or.inr (Or.inl ⟨me, idx, rfl⟩))
  | exposeSkipped idx => exact hexpose (Or.inr (Or.inr ⟨idx, rfl⟩))
  | compromiseIK p idx => exact hcomp (Or.inl ⟨p, idx, rfl⟩) (by simp [Step.cls])
  | compromiseSPK b idx => exact hcomp (Or.inr (Or.inl ⟨b, idx, rfl⟩)) (by simp [Step.cls])
  | compromiseOPK b idx => exact hcomp (Or.inr (Or.inr ⟨b, idx, rfl⟩)) (by simp [Step.cls])
  | aliceStart a b idI regB bh =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htr⟩ :=
      aliceStart_exact_shape (hok (by simp [Step.cls]))
    dsimp only at htr; rw [htr]
    repeat first | rw [bobDoneBaseKeys_append_nonPq] | rw [bobDoneBaseKeys_append_pq, List.append_nil]
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    obtain ⟨_, _, _, _, hnext⟩ := messageEncrypt_run_shape (hok (by simp [Step.cls]))
    rw [hnext]; repeat rw [bobDoneBaseKeys_append_nonPq]
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    obtain ⟨_, _, _, pending, _, _, _, hdec, hnext⟩ := messageDecrypt_run_shape (hok (by simp [Step.cls]))
    rw [hnext, bobDoneBaseKeys_pendingCommit,
      (bobDoneBaseKeys_pendingLogRatchet pending me _).2, bobDoneBaseKeys_decryptInMemory hdec]
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnext⟩ :=
      messageDecryptSkipped_run_shape (hok (by simp [Step.cls]))
    rw [hnext]; repeat rw [bobDoneBaseKeys_append_nonPq]

theorem bobDoneBaseKeys_setupTrace (r0 : ProtocolSetup) (hNe : r0.alice ≠ r0.bob) :
    bobDoneBaseKeys (setupTrace r0) = [] := by
  have hNil : bobDoneBaseKeys Trace.nil = [] := by simp [bobDoneBaseKeys, DY.Trace.length_eq_1]
  have h4 : bobDoneBaseKeys (setupTr4 r0.alice r0.bob) = [] := by
    unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2 Symbolic.Swarm.CREF.TR.setupTr1
    repeat first | rw [bobDoneBaseKeys_append_nonPq] | rw [bobDoneBaseKeys_append_pq, List.append_nil]
    exact hNil
  rw [setupTrace_eq_explicit r0 hNe]
  cases r0.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h4
  · simp only [↓reduceIte]; unfold setupTr5
    repeat first | rw [bobDoneBaseKeys_append_nonPq] | rw [bobDoneBaseKeys_append_pq, List.append_nil]
    exact h4

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
