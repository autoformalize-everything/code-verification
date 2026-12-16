/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal

/-!
# Shared Algebraic Closure and Homomorphism Kit (`BytesAlgKit`)

Factors the protocol key-schedule closure (`AlgPredCore`) and homomorphism (`AlgHomCore`)
combinators reused across `TermProjAlg`, `ShiftLiftCore`, `ShiftLiftTrace`, `ShiftLiftSafe`,
and `ShiftLiftNoOrd` (`hmac`, `hkdfBlock1..3`, `kdfCk`, `kdfRk`, `createChain`, `trMsgKeys`,
`computeMac`, `chainKeyAt`, `skippedSeeds`, `encodeEC`, `encodeKEM`, `serializedIk`, `pqxdhIkm`,
`pqxdhKdf`, `normalizeX25519Key`, `symDec`, `kemDecap`, `spqrSend`, `spqrRecv`,
`parseTrSignalMsg`, and `consumeMessageKey`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (litOf)
open DY.Libsignal.PQXDH
  (HandshakeKeys agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (MessageKeys RecvChain TRSignalMsg chainKeyAt computeMac consumeMessageKey createChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte parseTrSignalMsg skippedSeeds
   trHonestWireMsg trMsgKeys)

/-! ## 1. Canonical `Dh` Helper -/

theorem dh_pack_of_ord (x : DY.DiffieHellman.Dh.SubF DY.Bytes)
    (hord : ∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) :
    DY.DiffieHellman.dh x.pk x.sk = x.pack := by
  simp only [DY.DiffieHellman.dh]
  cases hp : x.pk.view? DY.DiffieHellman.DhPk.SubF with
  | none => rfl
  | some s =>
    have hpk : x.pk = DY.DiffieHellman.dhPk s.sk := by
      have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk
      rw [hp] at hv; exact hv.symm
    dsimp only; simp only [hord s.sk hpk, ↓reduceIte]
    cases x; dsimp only at hpk ⊢; rw [hpk]; rfl

/-! ## 2. Predicate Closure Kit (`AlgPredCore` and Structural Combinators) -/

/-- Minimal 4-constructor closure core (`lit`, `concat`, `kdfExtract`, `trunc8`) generating
all key-schedule, MAC, and PQXDH encoding closure lemmas for a predicate `P`. -/
structure AlgPredCore (P : DY.Bytes → Prop) : Prop where
  lit : ∀ b : ByteArray, P (DY.Literal.literalToBytes b)
  concat : ∀ {l r}, P l → P r → P (DY.Concat.concat l r)
  kdf : ∀ {a b}, P a → P b → P (DY.KdfExtract.kdfExtract a b)
  trunc : ∀ {a}, P a → P (DY.Trunc.trunc8 a)

namespace AlgPredCore

theorem and {P Q : DY.Bytes → Prop} (hP : AlgPredCore P) (hQ : AlgPredCore Q) :
    AlgPredCore (fun t => P t ∧ Q t) where
  lit b := ⟨hP.lit b, hQ.lit b⟩
  concat hl hr := ⟨hP.concat hl.1 hr.1, hQ.concat hl.2 hr.2⟩
  kdf ha hb := ⟨hP.kdf ha.1 hb.1, hQ.kdf ha.2 hb.2⟩
  trunc ha := ⟨hP.trunc ha.1, hQ.trunc ha.2⟩

theorem forallI {ι : Sort*} {P : ι → DY.Bytes → Prop} (hP : ∀ i, AlgPredCore (P i)) :
    AlgPredCore (fun t => ∀ i, P i t) where
  lit b i := (hP i).lit b
  concat hl hr i := (hP i).concat (hl i) (hr i)
  kdf ha hb i := (hP i).kdf (ha i) (hb i)
  trunc ha i := (hP i).trunc (ha i)

theorem litOf_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) (v : HwBytes) : P (litOf v) :=
  h.lit _

theorem lit_str {P : DY.Bytes → Prop} (h : AlgPredCore P) (s : String) :
    P (DY.Libsignal.TripleRatchet.lit s) :=
  h.lit _

theorem litByte_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) (b : UInt8) : P (litByte b) :=
  h.lit _

theorem hmac_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {k m : DY.Bytes}
    (hk : P k) (hm : P m) : P (hmac k m) :=
  h.kdf hk hm

theorem hkdfBlock1_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {prk info : DY.Bytes}
    (hp : P prk) (hi : P info) : P (hkdfBlock1 prk info) :=
  h.hmac_ok hp (h.concat hi (h.litByte_ok 1))

theorem hkdfBlock2_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {prk info : DY.Bytes}
    (hp : P prk) (hi : P info) : P (hkdfBlock2 prk info) :=
  h.hmac_ok hp (h.concat (h.hkdfBlock1_ok hp hi) (h.concat hi (h.litByte_ok 2)))

theorem hkdfBlock3_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {prk info : DY.Bytes}
    (hp : P prk) (hi : P info) : P (hkdfBlock3 prk info) :=
  h.hmac_ok hp (h.concat (h.hkdfBlock2_ok hp hi) (h.concat hi (h.litByte_ok 3)))

theorem kdfRk_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {rk dhOut : DY.Bytes}
    (hrk : P rk) (hdh : P dhOut) : P (kdfRk rk dhOut).1 ∧ P (kdfRk rk dhOut).2 :=
  ⟨h.hkdfBlock1_ok (h.hmac_ok hrk hdh) (h.lit_str _),
   h.hkdfBlock2_ok (h.hmac_ok hrk hdh) (h.lit_str _)⟩

theorem kdfCk_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {ck : DY.Bytes} (hck : P ck) :
    P (kdfCk ck).1 ∧ P (kdfCk ck).2 :=
  ⟨h.hmac_ok hck (h.litByte_ok 0x02), h.hmac_ok hck (h.litByte_ok 0x01)⟩

theorem chainKeyAt_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {ck : DY.Bytes} (hck : P ck) :
    ∀ n, P (chainKeyAt ck n)
  | 0 => hck
  | n + 1 => h.chainKeyAt_ok (h.kdfCk_ok hck).1 n

theorem trMsgKeys_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {pqSalt seed : DY.Bytes}
    (hp : P pqSalt) (hs : P seed) :
    P (trMsgKeys pqSalt seed).cipherKey ∧
    P (trMsgKeys pqSalt seed).macKey ∧
    P (trMsgKeys pqSalt seed).iv :=
  ⟨h.hkdfBlock1_ok (h.hmac_ok hp hs) (h.lit_str _),
   h.hkdfBlock2_ok (h.hmac_ok hp hs) (h.lit_str _),
   h.hkdfBlock3_ok (h.hmac_ok hp hs) (h.lit_str _)⟩

theorem computeMac_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {mk sIk rIk w : DY.Bytes}
    (h1 : P mk) (h2 : P sIk) (h3 : P rIk) (h4 : P w) : P (computeMac mk sIk rIk w) :=
  h.trunc (h.hmac_ok h1 (h.concat h2 (h.concat h3 h4)))

theorem encodeEC_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {k : DY.Bytes} (hk : P k) :
    P (encodeEC k) :=
  h.concat (h.litByte_ok _) hk

theorem encodeKEM_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {k : DY.Bytes} (hk : P k) :
    P (encodeKEM k) :=
  h.concat (h.litByte_ok _) hk

theorem serializedIk_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {k : DY.Bytes} (hk : P k) :
    P (serializedIk k) :=
  h.encodeEC_ok hk

theorem pqxdhIkm_ok {P : DY.Bytes → Prop} (h : AlgPredCore P)
    {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : P dh1) (h2 : P dh2) (h3 : P dh3) (h4 : ∀ d, dh4 = some d → P d) (hss : P ss) :
    P (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  cases dh4 with
  | none =>
    exact h.concat (h.lit _) (h.concat h1 (h.concat h2 (h.concat h3 hss)))
  | some d =>
    exact h.concat (h.lit _) (h.concat h1 (h.concat h2 (h.concat h3 (h.concat (h4 d rfl) hss))))

theorem pqxdhKdf_ok {P : DY.Bytes → Prop} (h : AlgPredCore P) {ikm : DY.Bytes} (hikm : P ikm) :
    P (pqxdhKdf ikm).rk ∧ P (pqxdhKdf ikm).ck ∧ P (pqxdhKdf ikm).pqr :=
  ⟨h.hkdfBlock1_ok (h.hmac_ok (h.lit _) hikm) (h.lit_str _),
   h.hkdfBlock2_ok (h.hmac_ok (h.lit _) hikm) (h.lit_str _),
   h.hkdfBlock3_ok (h.hmac_ok (h.lit _) hikm) (h.lit_str _)⟩

theorem consumeMessageKey_ok {P : DY.Bytes → Prop} (h : AlgPredCore P)
    {c : RecvChain} {counter : UInt32} {seed : DY.Bytes} {c' : RecvChain}
    (hrk : P c.ratchetKey) (hck : P c.chainKey)
    (hres : consumeMessageKey c counter = some (seed, c')) :
    P seed ∧ P c'.ratchetKey ∧ P c'.chainKey := by
  unfold consumeMessageKey at hres
  split at hres
  · cases hres
  · split at hres
    · cases hres
    · split at hres
      · cases hres
      · injection hres with hpair
        have h1 : seed = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).2 :=
          (congrArg Prod.fst hpair).symm
        have h2 : c' = { c with
            chainKey := (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1,
            index := counter + 1 } := (congrArg Prod.snd hpair).symm
        have hstep := h.kdfCk_ok (h.chainKeyAt_ok hck (counter.toNat - c.index.toNat))
        rw [h1, h2]
        exact ⟨hstep.2, hrk, hstep.1⟩

end AlgPredCore

theorem pred_dh_of_dhPk_dhPack {P : DY.Bytes → Prop}
    (hDhPk : ∀ {s}, P (DY.DiffieHellman.dhPk s) ↔ P s)
    (hDh : ∀ {x : DY.DiffieHellman.Dh.SubF DY.Bytes}, P x.pk → P x.sk → P x.pack)
    {a b : DY.Bytes} (ha : P a) (hb : P b) :
    P (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact hDh ha hb
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · exact hDh (by change P (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha) hb
    · rw [ha_eq, hDhPk] at ha
      exact hDh (hDhPk.mpr hb) ha

theorem pred_normalizeX25519Key {P : DY.Bytes → Prop}
    (hVar : ∀ {x : DY.X25519.Variant.SubF DY.Bytes}, P x.pack → P x.key)
    {t : DY.Bytes} (ht : P t) :
    P (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp] at ht; exact hVar ht

theorem pred_x25519TorsionVariant {P : DY.Bytes → Prop}
    (hVarMp : ∀ {x : DY.X25519.Variant.SubF DY.Bytes}, P x.pack → P x.key)
    (hVarMpr : ∀ {x : DY.X25519.Variant.SubF DY.Bytes}, P x.key → P x.pack)
    {t : DY.Bytes} (v : Fin 4) (tor : Fin 8) (ht : P t) :
    P (DY.X25519.x25519TorsionVariant t v tor) := by
  unfold DY.X25519.x25519TorsionVariant
  split
  · exact pred_normalizeX25519Key hVarMp ht
  · exact hVarMpr (pred_normalizeX25519Key hVarMp ht)

theorem pred_symDec {P : DY.Bytes → Prop}
    (hSymMp : ∀ {k i m}, P (DY.SymEnc.symEnc k i m) → P m)
    {k iv ct pt : DY.Bytes}
    (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt)
    (hct : P ct) : P pt := by
  rw [DY.SymEnc.symDec_eq_some k iv ct pt hdec] at hct
  exact hSymMp hct

theorem pred_kemDecap {P : DY.Bytes → Prop}
    (hEncapMp : ∀ {x : DY.PQKem.Encap.SubF DY.Bytes}, P x.pack → P x.pk ∧ P x.entropy)
    (hSSMpr : ∀ {x : DY.PQKem.SharedSecret.SubF DY.Bytes}, P x.pk → P x.entropy → P x.pack)
    {sk ct ss : DY.Bytes} (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : P ct) :
    P ss := by
  dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes] at hdec
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec; dsimp only at hdec
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp] at hct
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at hdec; cases hdec
    | some p =>
      rw [hv2] at hdec; dsimp only at hdec
      split at hdec
      · injection hdec with hss; subst hss
        have ⟨h1, h2⟩ := hEncapMp hct
        exact hSSMpr h1 h2
      · cases hdec

theorem pred_spqrSend {P : DY.Bytes → Prop}
    (hLit : ∀ b : ByteArray, P (DY.Literal.literalToBytes b))
    (hInitMp : ∀ {x : DY.Spqr.InitState.SubF DY.Bytes}, P x.pack → P x.authKey ∧ P x.params)
    (hSendSt : ∀ {x : DY.Spqr.SendState.SubF DY.Bytes}, P x.st → P x.coins → P x.pack)
    (hSendKey : ∀ {x : DY.Spqr.SendKey.SubF DY.Bytes}, P x.st → P x.coins → P x.pack)
    (hSendMsg : ∀ {x : DY.Spqr.SendMsg.SubF DY.Bytes}, P x.st → P x.coins → P x.pack)
    (hChainKey : ∀ {x : DY.Spqr.ChainKey.SubF DY.Bytes},
      P x.authKey → P x.params → P x.idx → P x.pack)
    {st coins : DY.Bytes} (hst : P st) (hc : P coins) :
    P (DY.Spqr.spqrSend st coins).1 ∧
    P (DY.Spqr.spqrSend st coins).2.1 ∧
    P (DY.Spqr.spqrSend st coins).2.2 := by
  simp only [DY.Spqr.spqrSend]
  refine ⟨hSendSt hst hc, ?_, hSendMsg hst hc⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact hSendKey hst hc
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp] at hst
    have ⟨ha, hp'⟩ := hInitMp hst
    exact hChainKey ha hp' (hLit _)

theorem pred_spqrRecv {P : DY.Bytes → Prop}
    (hLit : ∀ b : ByteArray, P (DY.Literal.literalToBytes b))
    (hInitMp : ∀ {x : DY.Spqr.InitState.SubF DY.Bytes}, P x.pack → P x.authKey ∧ P x.params)
    (hRecvSt : ∀ {x : DY.Spqr.RecvState.SubF DY.Bytes}, P x.st → P x.msg → P x.pack)
    (hRecvKey : ∀ {x : DY.Spqr.RecvKey.SubF DY.Bytes}, P x.st → P x.msg → P x.pack)
    (hChainKey : ∀ {x : DY.Spqr.ChainKey.SubF DY.Bytes},
      P x.authKey → P x.params → P x.idx → P x.pack)
    {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hst : P st) (hmsg : P msg) (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    P r.1 ∧ P r.2 := by
  unfold DY.Spqr.spqrRecv at hr
  split at hr
  · cases hr
  · cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hr; injection hr with hr; subst hr
      exact ⟨hRecvSt hst hmsg, hRecvKey hst hmsg⟩
    | some x =>
      rw [hv] at hr; dsimp only at hr
      cases hd : DY.Spqr.spqrParamsDir? x.params with
      | none => rw [hd] at hr; cases hr
      | some dir =>
        rw [hd] at hr; injection hr with hr; subst hr
        refine ⟨hRecvSt hst hmsg, ?_⟩
        split
        · exact hLit _
        · have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
          rw [hv] at hp; rw [← hp] at hst
          exact hChainKey (hInitMp hst).1 (hLit _) (hLit _)

theorem pred_parseTrSignalMsg {P : DY.Bytes → Prop}
    (hConcatMp : ∀ {l r}, P (DY.Concat.concat l r) → P l ∧ P r)
    (hTrWireMp : ∀ {x : DY.TrWire.TrWireMsg.SubF DY.Bytes},
      P x.pack → P x.senderRatchetKey ∧ P x.ciphertext ∧ P x.pqRatchet)
    {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) (ht : P t) :
    P msg.wire ∧ P msg.mac ∧ P msg.ratchetKey ∧ P msg.ciphertext ∧ P msg.pqRatchet := by
  unfold parseTrSignalMsg at hp
  rcases hsp : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsp] at hp; cases hp
  · rw [hsp] at hp; dsimp only [Bind.bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; dsimp only [Pure.pure] at hp
      injection hp with hmsg; subst hmsg
      have hcat : DY.Concat.concat wire mac = t :=
        DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp
      rw [← hcat] at ht
      have ⟨hw, hm⟩ := hConcatMp ht
      have hwire_eq : wire = x.pack := DY.TrWire.trWireMsg_of_fields? hwf
      have hw' := hw
      rw [hwire_eq] at hw'
      have ⟨hrk, hct, hpq⟩ := hTrWireMp hw'
      exact ⟨hw, hm, hrk, hct, hpq⟩

/-! ## 3. Homomorphism Kit (`AlgHomCore` and Structural Combinators) -/

/-- Minimal 4-constructor homomorphism core (`lit`, `concat`, `kdfExtract`, `trunc8`) generating
all key-schedule, MAC, and PQXDH encoding commutation lemmas for `f : DY.Bytes → DY.Bytes`. -/
structure AlgHomCore (f : DY.Bytes → DY.Bytes) : Prop where
  lit : ∀ b : ByteArray, f (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b
  concat : ∀ l r, f (DY.Concat.concat l r) = DY.Concat.concat (f l) (f r)
  kdf : ∀ a b, f (DY.KdfExtract.kdfExtract a b) = DY.KdfExtract.kdfExtract (f a) (f b)
  trunc : ∀ a, f (DY.Trunc.trunc8 a) = DY.Trunc.trunc8 (f a)

namespace AlgHomCore

theorem lit_str {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (s : String) :
    f (DY.Libsignal.TripleRatchet.lit s) = DY.Libsignal.TripleRatchet.lit s :=
  h.lit _

theorem litByte_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (b : UInt8) :
    f (litByte b) = litByte b := h.lit _

theorem hmac_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (k m : DY.Bytes) :
    f (hmac k m) = hmac (f k) (f m) := h.kdf k m

theorem hkdfBlock1_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (prk info : DY.Bytes) :
    f (hkdfBlock1 prk info) = hkdfBlock1 (f prk) (f info) := by
  simp only [hkdfBlock1, h.hmac_eq, h.concat, h.litByte_eq]

theorem hkdfBlock2_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (prk info : DY.Bytes) :
    f (hkdfBlock2 prk info) = hkdfBlock2 (f prk) (f info) := by
  simp only [hkdfBlock2, h.hmac_eq, h.concat, h.hkdfBlock1_eq, h.litByte_eq]

theorem hkdfBlock3_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (prk info : DY.Bytes) :
    f (hkdfBlock3 prk info) = hkdfBlock3 (f prk) (f info) := by
  simp only [hkdfBlock3, h.hmac_eq, h.concat, h.hkdfBlock2_eq, h.litByte_eq]

theorem kdfRk_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (rk dhOut : DY.Bytes) :
    (f (kdfRk rk dhOut).1, f (kdfRk rk dhOut).2) = kdfRk (f rk) (f dhOut) := by
  simp only [kdfRk, h.hmac_eq, h.hkdfBlock1_eq, h.hkdfBlock2_eq, h.lit_str]

theorem kdfCk_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (ck : DY.Bytes) :
    (f (kdfCk ck).1, f (kdfCk ck).2) = kdfCk (f ck) := by
  simp only [kdfCk, h.hmac_eq, h.litByte_eq]

theorem chainKeyAt_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (ck : DY.Bytes) :
    ∀ n, f (chainKeyAt ck n) = chainKeyAt (f ck) n
  | 0 => rfl
  | n + 1 => by
    simp only [chainKeyAt]
    rw [h.chainKeyAt_eq _ n]
    have h1 := congrArg Prod.fst (h.kdfCk_eq ck)
    dsimp only at h1; rw [h1]

theorem trMsgKeys_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (pqSalt seed : DY.Bytes) :
    ({ cipherKey := f (trMsgKeys pqSalt seed).cipherKey
       macKey := f (trMsgKeys pqSalt seed).macKey
       iv := f (trMsgKeys pqSalt seed).iv } : MessageKeys) =
      trMsgKeys (f pqSalt) (f seed) := by
  simp only [trMsgKeys, h.hmac_eq, h.hkdfBlock1_eq, h.hkdfBlock2_eq, h.hkdfBlock3_eq, h.lit_str]

theorem computeMac_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f)
    (mk sIk rIk w : DY.Bytes) :
    f (computeMac mk sIk rIk w) = computeMac (f mk) (f sIk) (f rIk) (f w) := by
  simp only [computeMac, h.trunc, h.hmac_eq, h.concat]

theorem encodeEC_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (k : DY.Bytes) :
    f (encodeEC k) = encodeEC (f k) := by
  simp only [encodeEC, h.concat, h.litByte_eq]

theorem encodeKEM_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (k : DY.Bytes) :
    f (encodeKEM k) = encodeKEM (f k) := by
  simp only [encodeKEM, h.concat, h.litByte_eq]

theorem pqxdhIkm_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f)
    (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes) :
    f (pqxdhIkm dh1 dh2 dh3 dh4 ss) =
      pqxdhIkm (f dh1) (f dh2) (f dh3) (dh4.map f) (f ss) := by
  cases dh4 <;>
    simp [pqxdhIkm, DY.Libsignal.PQXDH.discontinuity, h.concat, h.lit]

theorem pqxdhKdf_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f) (ikm : DY.Bytes) :
    ({ rk := f (pqxdhKdf ikm).rk, ck := f (pqxdhKdf ikm).ck, pqr := f (pqxdhKdf ikm).pqr } :
      HandshakeKeys) = pqxdhKdf (f ikm) := by
  simp only [pqxdhKdf, DY.Libsignal.TripleRatchet.zeroSalt, DY.Libsignal.PQXDH.pqxdhLabel,
    h.hmac_eq, h.hkdfBlock1_eq, h.hkdfBlock2_eq, h.hkdfBlock3_eq, h.lit_str, h.lit]

theorem consumeMessageKey_eq {f : DY.Bytes → DY.Bytes} (h : AlgHomCore f)
    (c : RecvChain) (counter : UInt32) :
    (consumeMessageKey c counter).map (fun r =>
        (f r.1, { r.2 with ratchetKey := f r.2.ratchetKey, chainKey := f r.2.chainKey })) =
      consumeMessageKey { c with ratchetKey := f c.ratchetKey, chainKey := f c.chainKey } counter := by
  unfold consumeMessageKey
  dsimp only
  by_cases h1 : counter < c.index
  · simp only [h1, ↓reduceIte, Option.map_none]
  · by_cases h2 : counter.toNat - c.index.toNat > DY.Libsignal.TripleRatchet.maxForwardJumps
    · simp only [h1, h2, ↓reduceIte, Option.map_none]
    · by_cases h3 : counter = DY.Libsignal.TripleRatchet.u32Max
      · simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte, Option.map_none]
      · simp only [h1, h2, h3, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq]
        have hck := h.kdfCk_eq (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))
        rw [h.chainKeyAt_eq] at hck
        exact ⟨congrArg Prod.snd hck, by congr 1; exact congrArg Prod.fst hck⟩

end AlgHomCore

theorem hom_spqrSend {f : DY.Bytes → DY.Bytes}
    (hLit : ∀ b : ByteArray, f (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b)
    (hViewInit : ∀ t, (f t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map (fun x => { authKey := f x.authKey, params := f x.params }))
    (hSendSt : ∀ x : DY.Spqr.SendState.SubF DY.Bytes,
      f x.pack = ({ st := f x.st, coins := f x.coins } : DY.Spqr.SendState.SubF DY.Bytes).pack)
    (hSendKey : ∀ x : DY.Spqr.SendKey.SubF DY.Bytes,
      f x.pack = ({ st := f x.st, coins := f x.coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack)
    (hSendMsg : ∀ x : DY.Spqr.SendMsg.SubF DY.Bytes,
      f x.pack = ({ st := f x.st, coins := f x.coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
    (hChainKey : ∀ x : DY.Spqr.ChainKey.SubF DY.Bytes,
      f x.pack = ({ authKey := f x.authKey, params := f x.params, idx := f x.idx } :
        DY.Spqr.ChainKey.SubF DY.Bytes).pack)
    (st coins : DY.Bytes) :
    (f (DY.Spqr.spqrSend st coins).1,
     f (DY.Spqr.spqrSend st coins).2.1,
     f (DY.Spqr.spqrSend st coins).2.2) =
      DY.Spqr.spqrSend (f st) (f coins) := by
  simp only [DY.Spqr.spqrSend, hViewInit, hSendSt, hSendMsg]
  cases st.view? DY.Spqr.InitState.SubF with
  | none =>
    simp only [Option.map_none, hSendKey]
  | some x =>
    simp only [Option.map_some, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrIndexTerm,
      hChainKey, hLit]

theorem hom_spqrRecv {f : DY.Bytes → DY.Bytes}
    (hLit : ∀ b : ByteArray, f (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b)
    (hViewInit : ∀ t, (f t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map (fun x => { authKey := f x.authKey, params := f x.params }))
    (hRecvSt : ∀ x : DY.Spqr.RecvState.SubF DY.Bytes,
      f x.pack = ({ st := f x.st, msg := f x.msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack)
    (hRecvKey : ∀ x : DY.Spqr.RecvKey.SubF DY.Bytes,
      f x.pack = ({ st := f x.st, msg := f x.msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)
    (hChainKey : ∀ x : DY.Spqr.ChainKey.SubF DY.Bytes,
      f x.pack = ({ authKey := f x.authKey, params := f x.params, idx := f x.idx } :
        DY.Spqr.ChainKey.SubF DY.Bytes).pack)
    (hEmpty : ∀ t, DY.Spqr.spqrEmptyMsg (f t) = DY.Spqr.spqrEmptyMsg t)
    (hDir : ∀ t, DY.Spqr.spqrParamsDir? (f t) = DY.Spqr.spqrParamsDir? t)
    (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (f r.1, f r.2)) =
      DY.Spqr.spqrRecv (f st) (f msg) idx := by
  simp only [DY.Spqr.spqrRecv, hEmpty, hViewInit]
  split
  · rfl
  · cases st.view? DY.Spqr.InitState.SubF with
    | none =>
      simp only [Option.map_none, Option.map_some, hRecvSt, hRecvKey]
    | some x =>
      simp only [Option.map_some, hDir]
      cases DY.Spqr.spqrParamsDir? x.params with
      | none => rfl
      | some dir =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, hRecvSt, true_and]
        split
        · exact hLit _
        · simp only [DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrDirectionParams,
            DY.Spqr.encodeSpqrIndexTerm, hChainKey, hLit]

theorem hom_parseTrSignalMsg_of_mac_length8 {f : DY.Bytes → DY.Bytes}
    (hConcat : ∀ l r, f (DY.Concat.concat l r) = DY.Concat.concat (f l) (f r))
    (hFields : ∀ t, DY.TrWire.trWireMsgFields? (f t) =
      (DY.TrWire.trWireMsgFields? t).map (fun x =>
        { x with
            senderRatchetKey := f x.senderRatchetKey,
            ciphertext := f x.ciphertext,
            pqRatchet := f x.pqRatchet }))
    {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hlen : (f msg.mac).length = 8) :
    parseTrSignalMsg (f t) = some
      { wire := f msg.wire
        mac := f msg.mac
        version := msg.version
        ratchetKey := f msg.ratchetKey
        counter := msg.counter
        ciphertext := f msg.ciphertext
        pqRatchet := f msg.pqRatchet } := by
  unfold parseTrSignalMsg at hp ⊢
  rcases hsplit : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsplit] at hp; cases hp
  · rw [hsplit] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp
      injection hp with hmsg; subst hmsg
      have hcat : DY.Concat.concat wire mac = t :=
        DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsplit
      rw [← hcat, hConcat]
      have hsub : (DY.Concat.concat (f wire) (f mac)).length -
          DY.Trunc.trunc8Length = (f wire).length := by
        rw [DY.Concat.length_concat, hlen]; unfold DY.Trunc.trunc8Length; omega
      rw [hsub, DY.Concat.split_concat]
      dsimp only [bind, Option.bind]
      rw [hFields, hwf]
      rfl

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
