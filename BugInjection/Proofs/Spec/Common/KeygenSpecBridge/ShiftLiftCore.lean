/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.KdfExtract

/-!
# Core `+Δ` Term Shift, Structural Invariants, and `gamma'` Lift for `KeygenSpecBridge.ShiftLift`

Provides the pure injective timestamp shift `shiftIdx L₀ Δ` / `shiftTerm L₀ Δ` (and its left
inverse `unshiftIdx L₀ Δ` / `unshiftTerm L₀ Δ`) lifting legacy `setupTrace r0` (`L₀ = 22` or `26`)
terms onto `setupTraceN ks` (`L₀ + Δ = 34` or `44`) while keeping `DY.DiffieHellman.dh` canonical:

1. `mapRandIdx` / `shiftTerm` / `unshiftTerm` with exact 23-constructor unfolding equations,
   constructor/view preservation, left-inverse `unshiftTerm_shiftTerm`, and injectivity
   `shiftTerm_inj_of_dhNormalized`;
2. Structural predicates `DhNormalized`, `Transparent`, `NoOpaqueInDh`, `ShiftSafe`,
   `NoRand11_17`, and `dhSkSubterms`;
3. 12-theory commutation (`dh`, `agree`, `pqxdhIkm`, `pqxdhKdf`, `hmac`, `hkdfBlock*`, `kdfRk`,
   `kdfCk`, `createChain`, `trMsgKeys`, `computeMac`, `trHonestWireMsg`, `symDec`, `kemDecap`,
   `verify`, `spqrSend`, `spqrRecv`, `chainKeyAt`, `parseTrSignalMsg`, `assumedInjective`,
   `spqrHeaded`);
4. `shiftGhost` and recovery lemmas (`shiftGhost_sigma_shiftIdx`, `shiftGhost_addr_shiftTerm`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (HandshakeKeys agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState MessageKeys RecvChain SessionInfo TRSignalMsg TRState chainKeyAt computeMac createChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte parseTrSignalMsg trHonestWireMsg
   trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics gamma gamma' litOf node randTerm)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup assumedInjectiveKg spqrHeadedKg)
open Symbolic.BugInjection (fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (ComposedHomSpec ComposedPredSpec ComposedRecSpec composedBytes_ind composedHom composedPred
   composedRec composedRec_concat composedRec_dhPk composedRec_dh_pack composedRec_kdf
   composedRec_kemEncap composedRec_kemPk composedRec_kemRej composedRec_kemSS composedRec_lit
   composedRec_rand composedRec_sign composedRec_spqrChainKey composedRec_spqrInit
   composedRec_spqrRecvKey composedRec_spqrRecvSt composedRec_spqrSendKey composedRec_spqrSendMsg
   composedRec_spqrSendSt composedRec_sym composedRec_trWire composedRec_trunc composedRec_var
   composedRec_vk ctorIdx ctorIdx_concat ctorIdx_dh ctorIdx_dhPk ctorIdx_dh_fun ctorIdx_inv
   ctorIdx_kdf ctorIdx_kemEncap ctorIdx_kemPk ctorIdx_kemRej ctorIdx_kemSS ctorIdx_lit
   ctorIdx_rand ctorIdx_sign ctorIdx_spqrChainKey ctorIdx_spqrInit ctorIdx_spqrRecvKey
   ctorIdx_spqrRecvSt ctorIdx_spqrSendKey ctorIdx_spqrSendMsg ctorIdx_spqrSendSt ctorIdx_sym
   ctorIdx_trWire ctorIdx_trunc ctorIdx_var ctorIdx_vk isSome_view?_of_ctorIdx pack_concat
   pack_dhPk pack_kdf pack_kemPk pack_sym pack_trunc pack_vk rec_eq_concretizeAll
   view?_eq_map_of_ctorIdx)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
  (AlgHomCore dh_pack_of_ord hom_parseTrSignalMsg_of_mac_length8 hom_spqrRecv hom_spqrSend
   pred_dh_of_dhPk_dhPack)

/-! ## 1. Pure Timestamp Index Shift (`shiftIdx`, `unshiftIdx`) -/

/-- Shifts post-setup trace indices (`≥ L₀`) up by `Δ`, leaving setup indices (`< L₀`) fixed. -/
@[expose] def shiftIdx (L₀ Δ i : Nat) : Nat :=
  if i < L₀ then i else i + Δ

/-- Left inverse of `shiftIdx L₀ Δ` (maps `< L₀` identically and `≥ L₀` down by `Δ`). -/
@[expose] def unshiftIdx (L₀ Δ i : Nat) : Nat :=
  if i < L₀ then i else i - Δ

theorem shiftIdx_of_lt {L₀ Δ i : Nat} (h : i < L₀) : shiftIdx L₀ Δ i = i := by
  simp [shiftIdx, h]

theorem shiftIdx_of_ge {L₀ Δ i : Nat} (h : L₀ ≤ i) : shiftIdx L₀ Δ i = i + Δ := by
  have hnot : ¬ (i < L₀) := by omega
  simp [shiftIdx, hnot]

theorem unshiftIdx_shiftIdx (L₀ Δ i : Nat) : unshiftIdx L₀ Δ (shiftIdx L₀ Δ i) = i := by
  unfold shiftIdx unshiftIdx
  split <;> rename_i h
  · simp
  · have hnot : ¬ (i + Δ < L₀) := by omega
    simp [hnot]

theorem shiftIdx_inj {L₀ Δ i j : Nat} (h : shiftIdx L₀ Δ i = shiftIdx L₀ Δ j) : i = j := by
  have h' := congrArg (unshiftIdx L₀ Δ) h
  simpa [unshiftIdx_shiftIdx] using h'

/-! ## 2. Generic Random-Timestamp Homomorphism (`mapRandIdx`, `shiftTerm`, `unshiftTerm`) -/

private def mapRandIdxSpec (f : Nat → Nat) : ComposedHomSpec where
  onRand x _ := randTerm (f x.timestamp) x.size

/-- Applies `f` to every `Random` timestamp inside `t`, re-canonicalizing `Dh.SubF` via
`DY.DiffieHellman.dh` and preserving all other constructors homomorphically. -/
def mapRandIdx (f : Nat → Nat) (t : DY.Bytes) : DY.Bytes :=
  composedHom (mapRandIdxSpec f) t

/-- Pure `+Δ` term shift preserving setup timestamps `< L₀` and shifting `≥ L₀` by `+Δ`. -/
@[expose] def shiftTerm (L₀ Δ : Nat) (t : DY.Bytes) : DY.Bytes :=
  mapRandIdx (shiftIdx L₀ Δ) t

/-- Left inverse of `shiftTerm L₀ Δ` on `DhNormalized` terms. -/
@[expose] def unshiftTerm (L₀ Δ : Nat) (t : DY.Bytes) : DY.Bytes :=
  mapRandIdx (unshiftIdx L₀ Δ) t

local macro "def_mr_s2 " n:ident "(" ty:term ")" a:ident b:ident cr:ident : command => `(
  theorem $n (f : Nat → Nat) (x : $ty) :
      mapRandIdx f x.pack = (⟨mapRandIdx f x.$a, mapRandIdx f x.$b⟩ : $ty).pack :=
    $cr (mapRandIdxSpec f).toComposedRecSpec x)

theorem mapRandIdx_rand (f : Nat → Nat) (x : DY.Random.Random DY.Bytes) :
    mapRandIdx f x.pack = randTerm (f x.timestamp) x.size :=
  composedRec_rand (mapRandIdxSpec f).toComposedRecSpec x
theorem mapRandIdx_randTerm (f : Nat → Nat) (ts sz : Nat) :
    mapRandIdx f (randTerm ts sz) = randTerm (f ts) sz := mapRandIdx_rand f ⟨ts, sz⟩
theorem mapRandIdx_lit (f : Nat → Nat) (x : DY.Literal.Literal.SubF DY.Bytes) :
    mapRandIdx f x.pack = x.pack := composedRec_lit (mapRandIdxSpec f).toComposedRecSpec x
theorem mapRandIdx_literalToBytes (f : Nat → Nat) (b : ByteArray) :
    mapRandIdx f (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  mapRandIdx_lit f { lit := b }
theorem mapRandIdx_litOf (f : Nat → Nat) (v : HwBytes) :
    mapRandIdx f (litOf v) = litOf v := mapRandIdx_lit f _
theorem mapRandIdx_concat (f : Nat → Nat) (l r : DY.Bytes) :
    mapRandIdx f (DY.Concat.concat l r) = DY.Concat.concat (mapRandIdx f l) (mapRandIdx f r) :=
  composedRec_concat (mapRandIdxSpec f).toComposedRecSpec l r
theorem mapRandIdx_dhPk (f : Nat → Nat) (s : DY.Bytes) :
    mapRandIdx f (DY.DiffieHellman.dhPk s) = DY.DiffieHellman.dhPk (mapRandIdx f s) :=
  composedRec_dhPk (mapRandIdxSpec f).toComposedRecSpec s
theorem mapRandIdx_dh_pack (f : Nat → Nat) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    mapRandIdx f x.pack = DY.DiffieHellman.dh (mapRandIdx f x.pk) (mapRandIdx f x.sk) :=
  composedRec_dh_pack (mapRandIdxSpec f).toComposedRecSpec x
theorem mapRandIdx_kdf (f : Nat → Nat) (s i : DY.Bytes) :
    mapRandIdx f (DY.KdfExtract.kdfExtract s i) =
      DY.KdfExtract.kdfExtract (mapRandIdx f s) (mapRandIdx f i) :=
  composedRec_kdf (mapRandIdxSpec f).toComposedRecSpec s i
theorem mapRandIdx_sym (f : Nat → Nat) (k i m : DY.Bytes) :
    mapRandIdx f (DY.SymEnc.symEnc k i m) =
      DY.SymEnc.symEnc (mapRandIdx f k) (mapRandIdx f i) (mapRandIdx f m) :=
  composedRec_sym (mapRandIdxSpec f).toComposedRecSpec k i m
theorem mapRandIdx_trunc (f : Nat → Nat) (a : DY.Bytes) :
    mapRandIdx f (DY.Trunc.trunc8 a) = DY.Trunc.trunc8 (mapRandIdx f a) :=
  composedRec_trunc (mapRandIdxSpec f).toComposedRecSpec a
theorem mapRandIdx_var (f : Nat → Nat) (x : DY.X25519.Variant.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ x with key := mapRandIdx f x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
  composedRec_var (mapRandIdxSpec f).toComposedRecSpec x
theorem mapRandIdx_kemPk (f : Nat → Nat) (s : DY.Bytes) :
    mapRandIdx f (DY.PQKem.kemPk s) = DY.PQKem.kemPk (mapRandIdx f s) :=
  composedRec_kemPk (mapRandIdxSpec f).toComposedRecSpec s
def_mr_s2 mapRandIdx_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pk entropy composedRec_kemEncap
def_mr_s2 mapRandIdx_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pk entropy composedRec_kemSS
def_mr_s2 mapRandIdx_kemRej (DY.PQKem.RejKey.SubF DY.Bytes) sk cipher composedRec_kemRej
theorem mapRandIdx_vk (f : Nat → Nat) (s : DY.Bytes) :
    mapRandIdx f (DY.Signature.vk s) = DY.Signature.vk (mapRandIdx f s) :=
  composedRec_vk (mapRandIdxSpec f).toComposedRecSpec s
theorem mapRandIdx_sign (f : Nat → Nat) (x : DY.Signature.Sign.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      DY.Signature.sign (mapRandIdx f x.sk) (mapRandIdx f x.nonce) (mapRandIdx f x.msg) :=
  composedRec_sign (mapRandIdxSpec f).toComposedRecSpec x
def_mr_s2 mapRandIdx_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) authKey params composedRec_spqrInit
def_mr_s2 mapRandIdx_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins composedRec_spqrSendSt
def_mr_s2 mapRandIdx_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins composedRec_spqrSendKey
def_mr_s2 mapRandIdx_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins composedRec_spqrSendMsg
def_mr_s2 mapRandIdx_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg composedRec_spqrRecvSt
def_mr_s2 mapRandIdx_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg composedRec_spqrRecvKey
theorem mapRandIdx_spqrChainKey (f : Nat → Nat) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ authKey := mapRandIdx f x.authKey, params := mapRandIdx f x.params,
         idx := mapRandIdx f x.idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack :=
  composedRec_spqrChainKey (mapRandIdxSpec f).toComposedRecSpec x
theorem mapRandIdx_trWire (f : Nat → Nat) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ x with
        senderRatchetKey := mapRandIdx f x.senderRatchetKey,
        ciphertext := mapRandIdx f x.ciphertext,
        pqRatchet := mapRandIdx f x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack :=
  composedRec_trWire (mapRandIdxSpec f).toComposedRecSpec x

theorem mapRandIdx_dh (f : Nat → Nat) (a b : DY.Bytes) :
    mapRandIdx f (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (mapRandIdx f a) (mapRandIdx f b) := by
  conv => lhs; simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [mapRandIdx_dh_pack]
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · rw [mapRandIdx_dh_pack]
      change DY.DiffieHellman.dh (mapRandIdx f (DY.DiffieHellman.dhPk s.sk)) _ = _
      rw [← ha_eq]
    · rw [mapRandIdx_dh_pack]
      change DY.DiffieHellman.dh (mapRandIdx f (DY.DiffieHellman.dhPk b)) (mapRandIdx f s.sk) = _
      rw [mapRandIdx_dhPk, DY.DiffieHellman.dh_commutes, ← mapRandIdx_dhPk, ← ha_eq]

section BasicLengths
unseal DY.Bytes

theorem length_kdfExtract (salt ikm : DY.Bytes) :
    (DY.KdfExtract.kdfExtract salt ikm).length = 32 := by
  change (({ salt, ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).length = 32
  rw [DY.Bytes.length.eq]
  exact DY.KdfExtract.KdfExtract.SubF.length_eq_1 { salt, ikm } _

theorem length_trunc8 (a : DY.Bytes) :
    (DY.Trunc.trunc8 a).length = Nat.min a.length DY.Trunc.trunc8Length := by
  change (({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).length = _
  rw [DY.Bytes.length.eq]
  rfl

end BasicLengths

theorem length_computeMac (macKey senderIk receiverIk wire : DY.Bytes) :
    (computeMac macKey senderIk receiverIk wire).length = 8 := by
  unfold computeMac hmac
  rw [length_trunc8, length_kdfExtract]
  rfl

/-! ## 3. Constructor Index and `view?` Preservation for `mapRandIdx` -/

private theorem mapRandIdx_ctorIdx (f : Nat → Nat) (t : DY.Bytes) :
    ctorIdx (mapRandIdx f t) = ctorIdx t := by
  refine composedBytes_ind (P := fun u => ctorIdx (mapRandIdx f u) = ctorIdx u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk,
      mapRandIdx_rand, mapRandIdx_lit, mapRandIdx_concat, mapRandIdx_dhPk, mapRandIdx_dh_pack,
      mapRandIdx_kdf, mapRandIdx_sym, mapRandIdx_trunc, mapRandIdx_var, mapRandIdx_kemPk,
      mapRandIdx_kemEncap, mapRandIdx_kemSS, mapRandIdx_kemRej, mapRandIdx_vk, mapRandIdx_sign,
      mapRandIdx_spqrInit, mapRandIdx_spqrSendSt, mapRandIdx_spqrSendKey, mapRandIdx_spqrSendMsg,
      mapRandIdx_spqrRecvSt, mapRandIdx_spqrRecvKey, mapRandIdx_spqrChainKey, mapRandIdx_trWire,
      randTerm, ctorIdx_rand, ctorIdx_dh, ctorIdx_dh_fun, ctorIdx_var, ctorIdx_kemEncap,
      ctorIdx_kemSS, ctorIdx_kemRej, ctorIdx_spqrInit, ctorIdx_spqrSendSt, ctorIdx_spqrSendKey,
      ctorIdx_spqrSendMsg, ctorIdx_spqrRecvSt, ctorIdx_spqrRecvKey, ctorIdx_spqrChainKey,
      ctorIdx_trWire]
    try first
    | rfl
    | exact (ctorIdx_concat _).trans (ctorIdx_concat _).symm
    | exact (ctorIdx_dhPk _).trans (ctorIdx_dhPk _).symm
    | exact (ctorIdx_kdf _).trans (ctorIdx_kdf _).symm
    | exact (ctorIdx_sym _).trans (ctorIdx_sym _).symm
    | exact (ctorIdx_trunc _).trans (ctorIdx_trunc _).symm
    | exact (ctorIdx_kemPk _).trans (ctorIdx_kemPk _).symm
    | exact (ctorIdx_vk _).trans (ctorIdx_vk _).symm
    | exact (ctorIdx_sign _).trans (ctorIdx_sign _).symm

theorem mapRandIdx_view?_rand (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Random.Random =
      (t.view? DY.Random.Random).map (fun x => ⟨f x.timestamp, x.size⟩) :=
  view?_eq_map_of_ctorIdx 0 ctorIdx_rand (fun u => (ctorIdx_inv u).rand)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (mapRandIdx_rand f) t

theorem mapRandIdx_view?_lit (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Literal.Literal.SubF = t.view? DY.Literal.Literal.SubF := by
  simpa using view?_eq_map_of_ctorIdx 1 ctorIdx_lit (fun u => (ctorIdx_inv u).lit)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) id (mapRandIdx_lit f) t

theorem mapRandIdx_view?_concat (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Concat.Concat.SubF =
      (t.view? DY.Concat.Concat.SubF).map
        (fun x => { lhs := mapRandIdx f x.lhs, rhs := mapRandIdx f x.rhs }) :=
  view?_eq_map_of_ctorIdx 2 ctorIdx_concat (fun u => (ctorIdx_inv u).concat)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (fun x => mapRandIdx_concat f x.lhs x.rhs) t

theorem mapRandIdx_view?_dhPk (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.DiffieHellman.DhPk.SubF =
      (t.view? DY.DiffieHellman.DhPk.SubF).map (fun x => { sk := mapRandIdx f x.sk }) :=
  view?_eq_map_of_ctorIdx 3 ctorIdx_dhPk (fun u => (ctorIdx_inv u).dhPk)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (fun x => mapRandIdx_dhPk f x.sk) t

theorem mapRandIdx_view?_symEnc (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.SymEnc.Enc.SubF =
      (t.view? DY.SymEnc.Enc.SubF).map
        (fun x => { key := mapRandIdx f x.key, iv := mapRandIdx f x.iv, msg := mapRandIdx f x.msg }) :=
  view?_eq_map_of_ctorIdx 6 ctorIdx_sym (fun u => (ctorIdx_inv u).sym)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (fun x => mapRandIdx_sym f x.key x.iv x.msg) t

theorem mapRandIdx_view?_var (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.X25519.Variant.SubF =
      (t.view? DY.X25519.Variant.SubF).map (fun x => { x with key := mapRandIdx f x.key }) :=
  view?_eq_map_of_ctorIdx 8 ctorIdx_var (fun u => (ctorIdx_inv u).var)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (mapRandIdx_var f) t

theorem mapRandIdx_view?_kemPk (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.PQKem.Pk.SubF =
      (t.view? DY.PQKem.Pk.SubF).map (fun x => { sk := mapRandIdx f x.sk }) :=
  view?_eq_map_of_ctorIdx 9 ctorIdx_kemPk (fun u => (ctorIdx_inv u).kemPk)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (fun x => mapRandIdx_kemPk f x.sk) t

theorem mapRandIdx_view?_kemEncap (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.PQKem.Encap.SubF =
      (t.view? DY.PQKem.Encap.SubF).map
        (fun x => { pk := mapRandIdx f x.pk, entropy := mapRandIdx f x.entropy }) :=
  view?_eq_map_of_ctorIdx 10 ctorIdx_kemEncap (fun u => (ctorIdx_inv u).kemEncap)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (mapRandIdx_kemEncap f) t

theorem mapRandIdx_view?_sign (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Signature.Sign.SubF =
      (t.view? DY.Signature.Sign.SubF).map
        (fun x => { sk := mapRandIdx f x.sk, nonce := mapRandIdx f x.nonce, msg := mapRandIdx f x.msg }) :=
  view?_eq_map_of_ctorIdx 14 ctorIdx_sign (fun u => (ctorIdx_inv u).sign)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (mapRandIdx_sign f) t

theorem mapRandIdx_view?_spqrInit (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map
        (fun x => { authKey := mapRandIdx f x.authKey, params := mapRandIdx f x.params }) :=
  view?_eq_map_of_ctorIdx 15 ctorIdx_spqrInit (fun u => (ctorIdx_inv u).spqrInit)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (mapRandIdx_spqrInit f) t

theorem mapRandIdx_view?_trWire (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.TrWire.TrWireMsg.SubF =
      (t.view? DY.TrWire.TrWireMsg.SubF).map
        (fun x =>
          { x with
              senderRatchetKey := mapRandIdx f x.senderRatchetKey,
              ciphertext := mapRandIdx f x.ciphertext,
              pqRatchet := mapRandIdx f x.pqRatchet }) :=
  view?_eq_map_of_ctorIdx 22 ctorIdx_trWire (fun u => (ctorIdx_inv u).trWire)
    (mapRandIdx f) (mapRandIdx_ctorIdx f) _ (mapRandIdx_trWire f) t

theorem mapRandIdx_assumedInjectiveKg (f : Nat → Nat) (t : DY.Bytes) :
    assumedInjectiveKg (mapRandIdx f t) = assumedInjectiveKg t := by
  unfold assumedInjectiveKg
  rw [mapRandIdx_view?_rand,
      isSome_view?_of_ctorIdx 3 ctorIdx_dhPk (fun u => (ctorIdx_inv u).dhPk) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 4 ctorIdx_dh (fun u => (ctorIdx_inv u).dh) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 5 ctorIdx_kdf (fun u => (ctorIdx_inv u).kdf) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 6 ctorIdx_sym (fun u => (ctorIdx_inv u).sym) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 7 ctorIdx_trunc (fun u => (ctorIdx_inv u).trunc) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 10 ctorIdx_kemEncap (fun u => (ctorIdx_inv u).kemEncap) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 11 ctorIdx_kemSS (fun u => (ctorIdx_inv u).kemSS) _ (mapRandIdx_ctorIdx f)]
  cases t.view? DY.Random.Random <;> rfl

theorem mapRandIdx_spqrHeadedKg (f : Nat → Nat) (t : DY.Bytes) :
    spqrHeadedKg (mapRandIdx f t) = spqrHeadedKg t := by
  unfold spqrHeadedKg
  rw [isSome_view?_of_ctorIdx 15 ctorIdx_spqrInit (fun u => (ctorIdx_inv u).spqrInit) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 16 ctorIdx_spqrSendSt (fun u => (ctorIdx_inv u).spqrSendSt) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 17 ctorIdx_spqrSendKey (fun u => (ctorIdx_inv u).spqrSendKey) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 18 ctorIdx_spqrSendMsg (fun u => (ctorIdx_inv u).spqrSendMsg) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 19 ctorIdx_spqrRecvSt (fun u => (ctorIdx_inv u).spqrRecvSt) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 20 ctorIdx_spqrRecvKey (fun u => (ctorIdx_inv u).spqrRecvKey) _ (mapRandIdx_ctorIdx f),
      isSome_view?_of_ctorIdx 21 ctorIdx_spqrChainKey (fun u => (ctorIdx_inv u).spqrChainKey) _ (mapRandIdx_ctorIdx f)]

/-! ## 4. Structural Predicates (`DhNormalized`, `Transparent`, `NoOpaqueInDh`, `ShiftSafe`, `NoRand11_17`) -/

private structure TermPredSpec where
  pRand : Nat → Nat → Prop := fun _ _ => True
  pDh : DY.DiffieHellman.Dh.SubF DY.Bytes → Prop := fun _ => True
  pKemPk : DY.Bytes → Prop → Prop := fun _ r => r
  pKemRej : DY.Bytes → Prop → Prop → Prop := fun _ r1 r2 => r1 ∧ r2
  pSign : DY.Bytes → Prop → Prop → Prop → Prop := fun _ r1 r2 r3 => r1 ∧ r2 ∧ r3
  pKemEncap : Prop := True
  pKemSS : Prop := True
  pVk : Prop := True
  pSpqr : Prop := True
  pTrWire : Prop := True

private abbrev TermPredSpec.toPred (s : TermPredSpec) : ComposedPredSpec where
  onRand x _ := s.pRand x.timestamp x.size
  onDh x rec := s.pDh x ∧ rec x.pk ∧ rec x.sk
  onKemPk x rec := s.pKemPk x.sk (rec x.sk)
  onKemEncap x rec := s.pKemEncap ∧ rec x.pk ∧ rec x.entropy
  onKemSS x rec := s.pKemSS ∧ rec x.pk ∧ rec x.entropy
  onKemRej x rec := s.pKemRej x.sk (rec x.sk) (rec x.cipher)
  onVk x rec := s.pVk ∧ rec x.sk
  onSign x rec := s.pSign x.nonce (rec x.sk) (rec x.nonce) (rec x.msg)
  onSpqrInit x rec := s.pSpqr ∧ rec x.authKey ∧ rec x.params
  onSpqrSendSt x rec := s.pSpqr ∧ rec x.st ∧ rec x.coins
  onSpqrSendKey x rec := s.pSpqr ∧ rec x.st ∧ rec x.coins
  onSpqrSendMsg x rec := s.pSpqr ∧ rec x.st ∧ rec x.coins
  onSpqrRecvSt x rec := s.pSpqr ∧ rec x.st ∧ rec x.msg
  onSpqrRecvKey x rec := s.pSpqr ∧ rec x.st ∧ rec x.msg
  onSpqrChainKey x rec := s.pSpqr ∧ rec x.authKey ∧ rec x.params ∧ rec x.idx
  onTrWire x rec := s.pTrWire ∧ rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

private def TermPred (s : TermPredSpec) (t : DY.Bytes) : Prop :=
  composedPred s.toPred t

local macro "def_tp2 " n:ident "(" ty:term ")" pf:ident a:ident b:ident cr:ident : command => `(
  private theorem $n (s : TermPredSpec) (x : $ty) :
      TermPred s x.pack ↔ s.$pf ∧ TermPred s x.$a ∧ TermPred s x.$b :=
    iff_of_eq ($cr s.toPred.toComposedRecSpec x))

private theorem termPred_rand (s : TermPredSpec) (x : DY.Random.Random DY.Bytes) :
    TermPred s x.pack ↔ s.pRand x.timestamp x.size :=
  iff_of_eq (composedRec_rand s.toPred.toComposedRecSpec x)
private theorem termPred_lit (s : TermPredSpec) (x : DY.Literal.Literal.SubF DY.Bytes) :
    TermPred s x.pack ↔ True := iff_of_eq (composedRec_lit s.toPred.toComposedRecSpec x)
private theorem termPred_concat (s : TermPredSpec) (l r : DY.Bytes) :
    TermPred s (DY.Concat.concat l r) ↔ TermPred s l ∧ TermPred s r :=
  iff_of_eq (composedRec_concat s.toPred.toComposedRecSpec l r)
private theorem termPred_dhPk (s : TermPredSpec) (k : DY.Bytes) :
    TermPred s (DY.DiffieHellman.dhPk k) ↔ TermPred s k :=
  iff_of_eq (composedRec_dhPk s.toPred.toComposedRecSpec k)
private theorem termPred_dh_pack (s : TermPredSpec) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pDh x ∧ TermPred s x.pk ∧ TermPred s x.sk :=
  iff_of_eq (composedRec_dh_pack s.toPred.toComposedRecSpec x)
private theorem termPred_kdf (s : TermPredSpec) (a b : DY.Bytes) :
    TermPred s (DY.KdfExtract.kdfExtract a b) ↔ TermPred s a ∧ TermPred s b :=
  iff_of_eq (composedRec_kdf s.toPred.toComposedRecSpec a b)
private theorem termPred_sym (s : TermPredSpec) (k i m : DY.Bytes) :
    TermPred s (DY.SymEnc.symEnc k i m) ↔ TermPred s k ∧ TermPred s i ∧ TermPred s m :=
  iff_of_eq (composedRec_sym s.toPred.toComposedRecSpec k i m)
private theorem termPred_trunc (s : TermPredSpec) (a : DY.Bytes) :
    TermPred s (DY.Trunc.trunc8 a) ↔ TermPred s a :=
  iff_of_eq (composedRec_trunc s.toPred.toComposedRecSpec a)
private theorem termPred_var (s : TermPredSpec) (x : DY.X25519.Variant.SubF DY.Bytes) :
    TermPred s x.pack ↔ TermPred s x.key := iff_of_eq (composedRec_var s.toPred.toComposedRecSpec x)
private theorem termPred_kemPk (s : TermPredSpec) (k : DY.Bytes) :
    TermPred s (DY.PQKem.kemPk k) ↔ s.pKemPk k (TermPred s k) :=
  iff_of_eq (composedRec_kemPk s.toPred.toComposedRecSpec k)
def_tp2 termPred_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pKemEncap pk entropy composedRec_kemEncap
def_tp2 termPred_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pKemSS pk entropy composedRec_kemSS
private theorem termPred_kemRej (s : TermPredSpec) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pKemRej x.sk (TermPred s x.sk) (TermPred s x.cipher) :=
  iff_of_eq (composedRec_kemRej s.toPred.toComposedRecSpec x)
private theorem termPred_vk (s : TermPredSpec) (k : DY.Bytes) :
    TermPred s (DY.Signature.vk k) ↔ s.pVk ∧ TermPred s k :=
  iff_of_eq (composedRec_vk s.toPred.toComposedRecSpec k)
private theorem termPred_sign (s : TermPredSpec) (x : DY.Signature.Sign.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSign x.nonce (TermPred s x.sk) (TermPred s x.nonce) (TermPred s x.msg) :=
  iff_of_eq (composedRec_sign s.toPred.toComposedRecSpec x)
def_tp2 termPred_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) pSpqr authKey params composedRec_spqrInit
def_tp2 termPred_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) pSpqr st coins composedRec_spqrSendSt
def_tp2 termPred_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) pSpqr st coins composedRec_spqrSendKey
def_tp2 termPred_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) pSpqr st coins composedRec_spqrSendMsg
def_tp2 termPred_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) pSpqr st msg composedRec_spqrRecvSt
def_tp2 termPred_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) pSpqr st msg composedRec_spqrRecvKey
private theorem termPred_spqrChainKey (s : TermPredSpec) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.authKey ∧ TermPred s x.params ∧ TermPred s x.idx :=
  iff_of_eq (composedRec_spqrChainKey s.toPred.toComposedRecSpec x)
private theorem termPred_trWire (s : TermPredSpec) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    TermPred s x.pack ↔
      s.pTrWire ∧ TermPred s x.senderRatchetKey ∧ TermPred s x.ciphertext ∧ TermPred s x.pqRatchet :=
  iff_of_eq (composedRec_trWire s.toPred.toComposedRecSpec x)

/-- Every `Dh.SubF` subterm of `t` satisfies the canonical `DY.DiffieHellman.dh` ordering
(`pk = dhPk s → sk ≤ s`). -/
def DhNormalized (t : DY.Bytes) : Prop :=
  TermPred { pDh := fun x => ∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s } t

/-- Purely algebraic transparent subterm (no opaque primitives or zero-length `Random`),
guaranteeing `(gamma' interp S g t).shape = t` for every `interp, S, g`. -/
def Transparent (t : DY.Bytes) : Prop :=
  TermPred {
    pRand := fun _ sz => sz ≠ 0
    pKemPk := fun _ _ => False
    pKemRej := fun _ _ _ => False
    pSign := fun _ _ _ _ => False
    pKemEncap := False
    pKemSS := False
    pVk := False
    pSpqr := False
    pTrWire := False
  } t

/-- Every `Dh.SubF` subterm `{ pk := dhPk a, sk := b }` of `t` has `Transparent a ∧ Transparent b`,
ensuring exact `gamma'` shape preservation even if `shiftTerm` reorders `dh`. -/
def NoOpaqueInDh (t : DY.Bytes) : Prop :=
  TermPred { pDh := fun x => ∀ a, x.pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent x.sk } t

/-- Legacy term safety invariant for `bridgeSem interp ks` → `realOpaqueSem interp` lifting:
`randTerm 16 64` appears only under `kemPk`/`kemRejKey`, `randTerm 11 64` and `randTerm 17 64`
appear only as `sign` nonces, and no other `kemPk`/`kemRejKey`/`sign` argument collides with
`fillFresh 11/16/17 64`. -/
def ShiftSafe (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost) (t : DY.Bytes) : Prop :=
  TermPred {
    pRand := fun ts sz => sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)
    pKemPk := fun sk rSk =>
      sk = randTerm 16 64 ∨ (rSk ∧ gamma interp (bridgeSem interp ks) g0 sk ≠ fillFresh 16 64)
    pKemRej := fun sk rSk rC =>
      (sk = randTerm 16 64 ∨ (rSk ∧ gamma interp (bridgeSem interp ks) g0 sk ≠ fillFresh 16 64)) ∧ rC
    pSign := fun nonce rSk rN rM =>
      rSk ∧
      (nonce = randTerm 11 64 ∨ nonce = randTerm 17 64 ∨
        (rN ∧ gamma interp (bridgeSem interp ks) g0 nonce ≠ fillFresh 11 64 ∧
              gamma interp (bridgeSem interp ks) g0 nonce ≠ fillFresh 17 64)) ∧
      rM
  } t

/-- `t` contains neither `randTerm 11 64` nor `randTerm 17 64` anywhere (holds for every term in
`prefixTerms` and `newTerms`, which contain no setup signatures). -/
def NoRand11_17 (t : DY.Bytes) : Prop :=
  TermPred { pRand := fun ts sz => ¬ ((ts = 11 ∨ ts = 17) ∧ sz = 64) } t

/-! ### Unfolding and Closure Lemmas for Structural Predicates -/

local macro "def_tpred_alg " P:term "| "
    nLit:ident nCat:ident nDhPk:ident nKdf:ident nSym:ident nTr:ident nVar:ident : command =>
  let x := Lean.mkIdent `x
  `(theorem $nLit (b : ByteArray) : $P (DY.Literal.literalToBytes b) :=
      (termPred_lit _ { lit := b }).mpr trivial
    theorem $nCat {l r : DY.Bytes} :
        $P (DY.Concat.concat l r) ↔ $P l ∧ $P r := termPred_concat _ l r
    theorem $nDhPk {s : DY.Bytes} :
        $P (DY.DiffieHellman.dhPk s) ↔ $P s := termPred_dhPk _ s
    theorem $nKdf {a b : DY.Bytes} :
        $P (DY.KdfExtract.kdfExtract a b) ↔ $P a ∧ $P b := termPred_kdf _ a b
    theorem $nSym {k i m : DY.Bytes} :
        $P (DY.SymEnc.symEnc k i m) ↔ $P k ∧ $P i ∧ $P m := termPred_sym _ k i m
    theorem $nTr {a : DY.Bytes} :
        $P (DY.Trunc.trunc8 a) ↔ $P a := termPred_trunc _ a
    theorem $nVar {$x : DY.X25519.Variant.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).key := termPred_var _ $x)

local macro "def_tpred_op " Pn:ident "| " P:term "| "
    nKE:ident nKS:ident nVk:ident nSI:ident nSS:ident nSK:ident nSM:ident
    nRS:ident nRK:ident nSC:ident nTW:ident : command =>
  let x := Lean.mkIdent `x
  `(theorem $nKE {$x : DY.PQKem.Encap.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).pk ∧ $P ($x).entropy := by
      unfold $Pn; rw [termPred_kemEncap]; simp
    theorem $nKS {$x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).pk ∧ $P ($x).entropy := by
      unfold $Pn; rw [termPred_kemSS]; simp
    theorem $nVk {s : DY.Bytes} : $P (DY.Signature.vk s) ↔ $P s := by
      unfold $Pn; rw [termPred_vk]; simp
    theorem $nSI {$x : DY.Spqr.InitState.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).authKey ∧ $P ($x).params := by
      unfold $Pn; rw [termPred_spqrInit]; simp
    theorem $nSS {$x : DY.Spqr.SendState.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).st ∧ $P ($x).coins := by
      unfold $Pn; rw [termPred_spqrSendSt]; simp
    theorem $nSK {$x : DY.Spqr.SendKey.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).st ∧ $P ($x).coins := by
      unfold $Pn; rw [termPred_spqrSendKey]; simp
    theorem $nSM {$x : DY.Spqr.SendMsg.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).st ∧ $P ($x).coins := by
      unfold $Pn; rw [termPred_spqrSendMsg]; simp
    theorem $nRS {$x : DY.Spqr.RecvState.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).st ∧ $P ($x).msg := by
      unfold $Pn; rw [termPred_spqrRecvSt]; simp
    theorem $nRK {$x : DY.Spqr.RecvKey.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).st ∧ $P ($x).msg := by
      unfold $Pn; rw [termPred_spqrRecvKey]; simp
    theorem $nSC {$x : DY.Spqr.ChainKey.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).authKey ∧ $P ($x).params ∧ $P ($x).idx := by
      unfold $Pn; rw [termPred_spqrChainKey]; simp
    theorem $nTW {$x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).senderRatchetKey ∧ $P ($x).ciphertext ∧ $P ($x).pqRatchet := by
      unfold $Pn; rw [termPred_trWire]; simp)

local macro "def_tpred_std " P:term "| " nKP:ident nKR:ident nSg:ident : command =>
  let x := Lean.mkIdent `x
  `(theorem $nKP {s : DY.Bytes} : $P (DY.PQKem.kemPk s) ↔ $P s := termPred_kemPk _ s
    theorem $nKR {$x : DY.PQKem.RejKey.SubF DY.Bytes} : $P ($x).pack ↔ $P ($x).sk ∧ $P ($x).cipher :=
      termPred_kemRej _ $x
    theorem $nSg {$x : DY.Signature.Sign.SubF DY.Bytes} :
        $P ($x).pack ↔ $P ($x).sk ∧ $P ($x).nonce ∧ $P ($x).msg := termPred_sign _ $x)

theorem dhNormalized_randTerm (ts sz : Nat) : DhNormalized (randTerm ts sz) :=
  (termPred_rand _ ⟨ts, sz⟩).mpr trivial
def_tpred_alg DhNormalized | dhNormalized_lit dhNormalized_concat dhNormalized_dhPk
  dhNormalized_kdf dhNormalized_sym dhNormalized_trunc dhNormalized_var
theorem dhNormalized_litOf (v : HwBytes) : DhNormalized (litOf v) := dhNormalized_lit _
theorem dhNormalized_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    DhNormalized x.pack ↔
      (∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) ∧ DhNormalized x.pk ∧ DhNormalized x.sk :=
  termPred_dh_pack _ x
def_tpred_std DhNormalized | dhNormalized_kemPk dhNormalized_kemRej dhNormalized_sign
def_tpred_op DhNormalized | DhNormalized |
  dhNormalized_kemEncap dhNormalized_kemSS dhNormalized_vk dhNormalized_spqrInit
  dhNormalized_spqrSendSt dhNormalized_spqrSendKey dhNormalized_spqrSendMsg dhNormalized_spqrRecvSt
  dhNormalized_spqrRecvKey dhNormalized_spqrChainKey dhNormalized_trWire

theorem dhNormalized_dh {a b : DY.Bytes} (ha : DhNormalized a) (hb : DhNormalized b) :
    DhNormalized (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [dhNormalized_dh_pack]
    refine ⟨fun s hs => ?_, ha, hb⟩
    dsimp only at hs; rw [hs] at hv
    change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
      DY.DiffieHellman.DhPk.SubF = none at hv
    rw [DY.BytesView.view_pack] at hv; cases hv
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    by_cases hle : b ≤ s.sk
    · simp only [hle, ↓reduceIte]; rw [dhNormalized_dh_pack]
      refine ⟨fun s' hs' => ?_,
        by change DhNormalized (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
      have hseq : s' = s.sk :=
        (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
      rw [hseq]; exact hle
    · simp only [hle, ↓reduceIte]
      have hle' : s.sk ≤ b := (Std.Total.total (r := (· ≤ ·)) b s.sk).resolve_left hle
      rw [dhNormalized_dh_pack]
      refine ⟨fun s' hs' => ?_, ?_, ?_⟩
      · have hseq : s' = b :=
          (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
        rw [hseq]; exact hle'
      · change DhNormalized (DY.DiffieHellman.dhPk b); rw [dhNormalized_dhPk]; exact hb
      · rw [ha_eq, dhNormalized_dhPk] at ha; exact ha

theorem dhNormalized_mapRandIdx (f : Nat → Nat) (t : DY.Bytes) :
    DhNormalized (mapRandIdx f t) := by
  refine composedBytes_ind (P := fun u => DhNormalized (mapRandIdx f u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk,
      mapRandIdx_rand, mapRandIdx_lit, mapRandIdx_concat, mapRandIdx_dhPk, mapRandIdx_dh_pack,
      mapRandIdx_kdf, mapRandIdx_sym, mapRandIdx_trunc, mapRandIdx_var, mapRandIdx_kemPk,
      mapRandIdx_kemEncap, mapRandIdx_kemSS, mapRandIdx_kemRej, mapRandIdx_vk, mapRandIdx_sign,
      mapRandIdx_spqrInit, mapRandIdx_spqrSendSt, mapRandIdx_spqrSendKey, mapRandIdx_spqrSendMsg,
      mapRandIdx_spqrRecvSt, mapRandIdx_spqrRecvKey, mapRandIdx_spqrChainKey, mapRandIdx_trWire,
      dhNormalized_randTerm, dhNormalized_concat, dhNormalized_dhPk, dhNormalized_kdf,
      dhNormalized_sym, dhNormalized_trunc, dhNormalized_var, dhNormalized_kemPk,
      dhNormalized_kemEncap, dhNormalized_kemSS, dhNormalized_kemRej, dhNormalized_vk,
      dhNormalized_spqrInit, dhNormalized_spqrSendSt, dhNormalized_spqrSendKey,
      dhNormalized_spqrSendMsg, dhNormalized_spqrRecvSt, dhNormalized_spqrRecvKey,
      dhNormalized_spqrChainKey, dhNormalized_trWire]
    try first
    | exact dhNormalized_lit _
    | exact dhNormalized_dh ‹_› ‹_›
    | exact dhNormalized_sign.mpr ⟨‹_›, ‹_›, ‹_›⟩
    | exact ⟨‹_›, ‹_›, ‹_›⟩
    | exact ⟨‹_›, ‹_›⟩
    | assumption
    | trivial

theorem mapRandIdx_comp_id {f g : Nat → Nat} (hfg : ∀ i, g (f i) = i) {t : DY.Bytes}
    (hd : DhNormalized t) :
    mapRandIdx g (mapRandIdx f t) = t := by
  refine composedBytes_ind (P := fun u => DhNormalized u → mapRandIdx g (mapRandIdx f u) = u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hd
  all_goals
    intro x
    first
    | intro ih1 ih2 ih3 h
    | intro ih1 ih2 h
    | intro ih1 h
    | intro h
    try simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk] at h ⊢
    try simp only [dhNormalized_concat, dhNormalized_dhPk, dhNormalized_dh_pack, dhNormalized_kdf,
      dhNormalized_sym, dhNormalized_trunc, dhNormalized_var, dhNormalized_kemPk,
      dhNormalized_kemEncap, dhNormalized_kemSS, dhNormalized_kemRej, dhNormalized_vk,
      dhNormalized_sign, dhNormalized_spqrInit, dhNormalized_spqrSendSt, dhNormalized_spqrSendKey,
      dhNormalized_spqrSendMsg, dhNormalized_spqrRecvSt, dhNormalized_spqrRecvKey,
      dhNormalized_spqrChainKey, dhNormalized_trWire] at h
    first
    | (rw [mapRandIdx_rand, mapRandIdx_randTerm, hfg]; rfl)
    | (rw [mapRandIdx_lit, mapRandIdx_lit])
    | (rw [mapRandIdx_dh_pack, mapRandIdx_dh, ih1 h.2.1, ih2 h.2.2]; exact dh_pack_of_ord x h.1)
    | (rw [mapRandIdx_sign]
       have hs : DY.Signature.sign (mapRandIdx f x.sk) (mapRandIdx f x.nonce) (mapRandIdx f x.msg) =
           ({ sk := mapRandIdx f x.sk, nonce := mapRandIdx f x.nonce,
              msg := mapRandIdx f x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack := rfl
       rw [hs, mapRandIdx_sign, ih1 h.1, ih2 h.2.1, ih3 h.2.2]; rfl)
    | (simp only [mapRandIdx_concat, mapRandIdx_dhPk, mapRandIdx_kdf, mapRandIdx_sym,
         mapRandIdx_trunc, mapRandIdx_var, mapRandIdx_kemPk, mapRandIdx_kemEncap, mapRandIdx_kemSS,
         mapRandIdx_kemRej, mapRandIdx_vk, mapRandIdx_spqrInit, mapRandIdx_spqrSendSt,
         mapRandIdx_spqrSendKey, mapRandIdx_spqrSendMsg, mapRandIdx_spqrRecvSt,
         mapRandIdx_spqrRecvKey, mapRandIdx_spqrChainKey, mapRandIdx_trWire]
       first
       | (rw [ih1 h.1, ih2 h.2.1, ih3 h.2.2]; try rfl)
       | (rw [ih1 h.1, ih2 h.2]; try rfl)
       | (rw [ih1 h]; try rfl))

theorem unshiftTerm_shiftTerm (L₀ Δ : Nat) {t : DY.Bytes} (hd : DhNormalized t) :
    unshiftTerm L₀ Δ (shiftTerm L₀ Δ t) = t :=
  mapRandIdx_comp_id (unshiftIdx_shiftIdx L₀ Δ) hd

theorem shiftTerm_inj_of_dhNormalized (L₀ Δ : Nat) {t₁ t₂ : DY.Bytes}
    (h₁ : DhNormalized t₁) (h₂ : DhNormalized t₂)
    (heq : shiftTerm L₀ Δ t₁ = shiftTerm L₀ Δ t₂) : t₁ = t₂ := by
  have h := congrArg (unshiftTerm L₀ Δ) heq
  rwa [unshiftTerm_shiftTerm L₀ Δ h₁, unshiftTerm_shiftTerm L₀ Δ h₂] at h

/-! ### `Transparent`, `NoOpaqueInDh`, `ShiftSafe`, `NoRand11_17` Helpers -/

theorem transparent_randTerm (ts sz : Nat) : Transparent (randTerm ts sz) ↔ sz ≠ 0 :=
  termPred_rand _ ⟨ts, sz⟩
def_tpred_alg Transparent | transparent_lit transparent_concat transparent_dhPk
  transparent_kdf transparent_sym transparent_trunc transparent_var
theorem transparent_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    Transparent x.pack ↔ Transparent x.pk ∧ Transparent x.sk := by
  unfold Transparent; rw [termPred_dh_pack]; simp

theorem transparent_dh {a b : DY.Bytes} (ha : Transparent a) (hb : Transparent b) :
    Transparent (DY.DiffieHellman.dh a b) :=
  pred_dh_of_dhPk_dhPack transparent_dhPk (fun h1 h2 => transparent_dh_pack.mpr ⟨h1, h2⟩) ha hb

local macro "tr_opaque_contra" : tactic => `(tactic| (
  intros; rename_i h
  try simp only [pack_kemPk, pack_vk] at h
  unfold Transparent at h
  simp only [termPred_kemPk, termPred_kemEncap, termPred_kemSS, termPred_kemRej,
    termPred_vk, termPred_sign, termPred_spqrInit, termPred_spqrSendSt, termPred_spqrSendKey,
    termPred_spqrSendMsg, termPred_spqrRecvSt, termPred_spqrRecvKey, termPred_spqrChainKey,
    termPred_trWire, false_and] at h))

theorem transparent_mapRandIdx (f : Nat → Nat) {t : DY.Bytes} (ht : Transparent t) :
    Transparent (mapRandIdx f t) := by
  refine composedBytes_ind (P := fun u => Transparent u → Transparent (mapRandIdx f u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · intro x h; rw [mapRandIdx_rand, transparent_randTerm]; exact (termPred_rand _ x).mp h
  · intro x _; rw [mapRandIdx_lit]; exact transparent_lit x.lit
  · intro x h1 h2 h; simp only [pack_concat, transparent_concat, mapRandIdx_concat] at h ⊢
    exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h; simp only [pack_dhPk, transparent_dhPk, mapRandIdx_dhPk] at h ⊢; exact h1 h
  · intro x h1 h2 h; rw [transparent_dh_pack] at h; rw [mapRandIdx_dh_pack]
    exact transparent_dh (h1 h.1) (h2 h.2)
  · intro x h1 h2 h; simp only [pack_kdf, transparent_kdf, mapRandIdx_kdf] at h ⊢
    exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h3 h; simp only [pack_sym, transparent_sym, mapRandIdx_sym] at h ⊢
    exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  · intro x h1 h; simp only [pack_trunc, transparent_trunc, mapRandIdx_trunc] at h ⊢; exact h1 h
  · intro x h1 h; rw [transparent_var] at h; rw [mapRandIdx_var, transparent_var]; exact h1 h
  all_goals tr_opaque_contra

section TransparentGamma
unseal DY.Bytes

theorem gamma'_shape_of_transparent (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t : DY.Bytes} (ht : Transparent t) :
    (gamma' interp S g t).shape = t := by
  refine composedBytes_ind (P := fun u => Transparent u → (gamma' interp S g u).shape = u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · intro x h
    have hne : x.size ≠ 0 := (termPred_rand _ x).mp h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeRandom g)]
    simp [DY.Libsignal.Composed.Refinement.concretizeRandom, hne, node]
  · intro x _
    unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit]; rfl
  · intro x h1 h2 h; simp only [pack_concat, transparent_concat] at h
    unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeConcat]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeConcat, node]
    change (⟨(gamma' interp S g x.lhs).shape, (gamma' interp S g x.rhs).shape⟩ :
      DY.Concat.Concat.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2]
  · intro x h1 h; simp only [pack_dhPk, transparent_dhPk] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk, node]
    change (⟨(gamma' interp S g x.sk).shape⟩ : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack = x.pack
    rw [h1 h]
  · intro x h1 h2 h; rw [transparent_dh_pack] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDh interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDh, node]
    change (⟨(gamma' interp S g x.pk).shape, (gamma' interp S g x.sk).shape⟩ :
      DY.DiffieHellman.Dh.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2]
  · intro x h1 h2 h; simp only [pack_kdf, transparent_kdf] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKdf interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKdf, node]
    change (⟨(gamma' interp S g x.salt).shape, (gamma' interp S g x.ikm).shape⟩ :
      DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2]
  · intro x h1 h2 h3 h; simp only [pack_sym, transparent_sym] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSym interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym, node]
    change (⟨(gamma' interp S g x.key).shape, (gamma' interp S g x.iv).shape,
      (gamma' interp S g x.msg).shape⟩ : DY.SymEnc.Enc.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2.1, h3 h.2.2]
  · intro x h1 h; simp only [pack_trunc, transparent_trunc] at h
    unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeTrunc]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrunc, node]
    change (⟨(gamma' interp S g x.input).shape⟩ : DY.Trunc.Trunc8.SubF DY.Bytes).pack = x.pack
    rw [h1 h]
  · intro x h1 h; rw [transparent_var] at h
    unfold gamma'
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVariant interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeVariant, node]
    change ({ x with key := (gamma' interp S g x.key).shape } :
      DY.X25519.Variant.SubF DY.Bytes).pack = x.pack
    rw [h1 h]
  all_goals tr_opaque_contra

end TransparentGamma

theorem noOpaqueInDh_randTerm (ts sz : Nat) : NoOpaqueInDh (randTerm ts sz) :=
  (termPred_rand _ ⟨ts, sz⟩).mpr trivial
def_tpred_alg NoOpaqueInDh | noOpaqueInDh_lit noOpaqueInDh_concat noOpaqueInDh_dhPk
  noOpaqueInDh_kdf noOpaqueInDh_sym noOpaqueInDh_trunc noOpaqueInDh_var
theorem noOpaqueInDh_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔
      (∀ a, x.pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent x.sk) ∧
      NoOpaqueInDh x.pk ∧ NoOpaqueInDh x.sk := termPred_dh_pack _ x
def_tpred_std NoOpaqueInDh | noOpaqueInDh_kemPk noOpaqueInDh_kemRej noOpaqueInDh_sign
def_tpred_op NoOpaqueInDh | NoOpaqueInDh |
  noOpaqueInDh_kemEncap noOpaqueInDh_kemSS noOpaqueInDh_vk noOpaqueInDh_spqrInit
  noOpaqueInDh_spqrSendSt noOpaqueInDh_spqrSendKey noOpaqueInDh_spqrSendMsg noOpaqueInDh_spqrRecvSt
  noOpaqueInDh_spqrRecvKey noOpaqueInDh_spqrChainKey noOpaqueInDh_trWire

theorem noOpaqueInDh_dh {a b : DY.Bytes}
    (ha : NoOpaqueInDh a) (hb : NoOpaqueInDh b)
    (htr : ∀ s, a = DY.DiffieHellman.dhPk s → Transparent s ∧ Transparent b) :
    NoOpaqueInDh (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [noOpaqueInDh_dh_pack]
    refine ⟨fun s hs => ?_, ha, hb⟩
    dsimp only at hs; rw [hs] at hv
    change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
      DY.DiffieHellman.DhPk.SubF = none at hv
    rw [DY.BytesView.view_pack] at hv; cases hv
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    obtain ⟨hts, htb⟩ := htr s.sk ha_eq
    dsimp only; split
    · rw [noOpaqueInDh_dh_pack]
      refine ⟨fun s' hs' => ?_,
        by change NoOpaqueInDh (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
      have hseq : s' = s.sk :=
        (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
      rw [hseq]; exact ⟨hts, htb⟩
    · rw [noOpaqueInDh_dh_pack]
      refine ⟨fun s' hs' => ?_, ?_, ?_⟩
      · have hseq : s' = b :=
          (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
        rw [hseq]; exact ⟨htb, hts⟩
      · change NoOpaqueInDh (DY.DiffieHellman.dhPk b); rw [noOpaqueInDh_dhPk]; exact hb
      · rw [ha_eq, noOpaqueInDh_dhPk] at ha; exact ha

theorem shiftSafe_randTerm (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    (ts sz : Nat) :
    ShiftSafe interp ks g0 (randTerm ts sz) ↔
      sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64) :=
  termPred_rand _ ⟨ts, sz⟩
section
variable (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
def_tpred_alg ShiftSafe interp ks g0 | shiftSafe_lit shiftSafe_concat shiftSafe_dhPk
  shiftSafe_kdf shiftSafe_sym shiftSafe_trunc shiftSafe_var
end
theorem shiftSafe_dh_pack (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔ ShiftSafe interp ks g0 x.pk ∧ ShiftSafe interp ks g0 x.sk := by
  unfold ShiftSafe; rw [termPred_dh_pack]; simp
theorem shiftSafe_kemPk (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {s : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.PQKem.kemPk s) ↔
      s = randTerm 16 64 ∨
      (ShiftSafe interp ks g0 s ∧ gamma interp (bridgeSem interp ks) g0 s ≠ fillFresh 16 64) :=
  termPred_kemPk _ s
theorem shiftSafe_kemRej (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      (x.sk = randTerm 16 64 ∨
        (ShiftSafe interp ks g0 x.sk ∧ gamma interp (bridgeSem interp ks) g0 x.sk ≠ fillFresh 16 64)) ∧
      ShiftSafe interp ks g0 x.cipher := termPred_kemRej _ x
theorem shiftSafe_sign (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Signature.Sign.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.sk ∧
      (x.nonce = randTerm 11 64 ∨ x.nonce = randTerm 17 64 ∨
        (ShiftSafe interp ks g0 x.nonce ∧
          gamma interp (bridgeSem interp ks) g0 x.nonce ≠ fillFresh 11 64 ∧
          gamma interp (bridgeSem interp ks) g0 x.nonce ≠ fillFresh 17 64)) ∧
      ShiftSafe interp ks g0 x.msg := termPred_sign _ x
section
variable (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
def_tpred_op ShiftSafe | ShiftSafe interp ks g0 |
  shiftSafe_kemEncap shiftSafe_kemSS shiftSafe_vk shiftSafe_spqrInit shiftSafe_spqrSendSt
  shiftSafe_spqrSendKey shiftSafe_spqrSendMsg shiftSafe_spqrRecvSt shiftSafe_spqrRecvKey
  shiftSafe_spqrChainKey shiftSafe_trWire
end

theorem shiftSafe_dh (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {a b : DY.Bytes} (ha : ShiftSafe interp ks g0 a) (hb : ShiftSafe interp ks g0 b) :
    ShiftSafe interp ks g0 (DY.DiffieHellman.dh a b) :=
  pred_dh_of_dhPk_dhPack (shiftSafe_dhPk interp ks g0)
    (fun h1 h2 => (shiftSafe_dh_pack interp ks g0).mpr ⟨h1, h2⟩) ha hb

theorem noRand11_17_randTerm (ts sz : Nat) :
    NoRand11_17 (randTerm ts sz) ↔ ¬ ((ts = 11 ∨ ts = 17) ∧ sz = 64) :=
  termPred_rand _ ⟨ts, sz⟩
def_tpred_alg NoRand11_17 | noRand11_17_lit noRand11_17_concat noRand11_17_dhPk
  noRand11_17_kdf noRand11_17_sym noRand11_17_trunc noRand11_17_var
theorem noRand11_17_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.pk ∧ NoRand11_17 x.sk := by
  unfold NoRand11_17; rw [termPred_dh_pack]; simp
def_tpred_std NoRand11_17 | noRand11_17_kemPk noRand11_17_kemRej noRand11_17_sign
def_tpred_op NoRand11_17 | NoRand11_17 |
  noRand11_17_kemEncap noRand11_17_kemSS noRand11_17_vk noRand11_17_spqrInit
  noRand11_17_spqrSendSt noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrRecvSt
  noRand11_17_spqrRecvKey noRand11_17_spqrChainKey noRand11_17_trWire

theorem noRand11_17_dh {a b : DY.Bytes} (ha : NoRand11_17 a) (hb : NoRand11_17 b) :
    NoRand11_17 (DY.DiffieHellman.dh a b) :=
  pred_dh_of_dhPk_dhPack noRand11_17_dhPk (fun h1 h2 => noRand11_17_dh_pack.mpr ⟨h1, h2⟩) ha hb

/-! ## 5. Collecting `Dh.SubF` Secret Keys (`dhSkSubterms`) -/

private def dhSkSpec : ComposedRecSpec (List DY.Bytes) where
  onRand _ _ := []
  onLit _ _ := []
  onConcat x rec := rec x.lhs ++ rec x.rhs
  onDhPk x rec := rec x.sk
  onDh x rec :=
    (match x.pk.view? DY.DiffieHellman.DhPk.SubF with | some _ => [x.sk] | none => []) ++
      rec x.pk ++ rec x.sk
  onKdf x rec := rec x.salt ++ rec x.ikm
  onSym x rec := rec x.key ++ rec x.iv ++ rec x.msg
  onTrunc x rec := rec x.input
  onVar x rec := rec x.key
  onKemPk x rec := rec x.sk
  onKemEncap x rec := rec x.pk ++ rec x.entropy
  onKemSS x rec := rec x.pk ++ rec x.entropy
  onKemRej x rec := rec x.sk ++ rec x.cipher
  onVk x rec := rec x.sk
  onSign x rec := rec x.sk ++ rec x.nonce ++ rec x.msg
  onSpqrInit x rec := rec x.authKey ++ rec x.params
  onSpqrSendSt x rec := rec x.st ++ rec x.coins
  onSpqrSendKey x rec := rec x.st ++ rec x.coins
  onSpqrSendMsg x rec := rec x.st ++ rec x.coins
  onSpqrRecvSt x rec := rec x.st ++ rec x.msg
  onSpqrRecvKey x rec := rec x.st ++ rec x.msg
  onSpqrChainKey x rec := rec x.authKey ++ rec x.params ++ rec x.idx
  onTrWire x rec := rec x.senderRatchetKey ++ rec x.ciphertext ++ rec x.pqRatchet

/-- Lists every `sk` appearing in a `Dh.SubF { pk := dhPk _, sk }` subterm of `t`. -/
def dhSkSubterms (t : DY.Bytes) : List DY.Bytes := composedRec dhSkSpec t

local macro "def_dsk2 " n:ident "(" ty:term ")" a:ident b:ident cr:ident : command => `(
  theorem $n (x : $ty) : dhSkSubterms x.pack = dhSkSubterms x.$a ++ dhSkSubterms x.$b :=
    $cr dhSkSpec x)
local macro "def_dsk3 " n:ident "(" ty:term ")" a:ident b:ident c:ident cr:ident : command => `(
  theorem $n (x : $ty) :
      dhSkSubterms x.pack = dhSkSubterms x.$a ++ dhSkSubterms x.$b ++ dhSkSubterms x.$c :=
    $cr dhSkSpec x)

theorem dhSkSubterms_rand (x : DY.Random.Random DY.Bytes) : dhSkSubterms x.pack = [] :=
  composedRec_rand dhSkSpec x
theorem dhSkSubterms_lit (x : DY.Literal.Literal.SubF DY.Bytes) : dhSkSubterms x.pack = [] :=
  composedRec_lit dhSkSpec x
theorem dhSkSubterms_concat (l r : DY.Bytes) :
    dhSkSubterms (DY.Concat.concat l r) = dhSkSubterms l ++ dhSkSubterms r :=
  composedRec_concat dhSkSpec l r
theorem dhSkSubterms_dhPk (s : DY.Bytes) :
    dhSkSubterms (DY.DiffieHellman.dhPk s) = dhSkSubterms s := composedRec_dhPk dhSkSpec s
theorem dhSkSubterms_dh_pack (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    dhSkSubterms x.pack =
      (match x.pk.view? DY.DiffieHellman.DhPk.SubF with | some _ => [x.sk] | none => []) ++
        dhSkSubterms x.pk ++ dhSkSubterms x.sk := composedRec_dh_pack dhSkSpec x
theorem dhSkSubterms_kdf (a b : DY.Bytes) :
    dhSkSubterms (DY.KdfExtract.kdfExtract a b) = dhSkSubterms a ++ dhSkSubterms b :=
  composedRec_kdf dhSkSpec a b
theorem dhSkSubterms_sym (k i m : DY.Bytes) :
    dhSkSubterms (DY.SymEnc.symEnc k i m) = dhSkSubterms k ++ dhSkSubterms i ++ dhSkSubterms m :=
  composedRec_sym dhSkSpec k i m
theorem dhSkSubterms_trunc (a : DY.Bytes) :
    dhSkSubterms (DY.Trunc.trunc8 a) = dhSkSubterms a := composedRec_trunc dhSkSpec a
theorem dhSkSubterms_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.key := composedRec_var dhSkSpec x
theorem dhSkSubterms_kemPk (s : DY.Bytes) :
    dhSkSubterms (DY.PQKem.kemPk s) = dhSkSubterms s := composedRec_kemPk dhSkSpec s
def_dsk2 dhSkSubterms_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pk entropy composedRec_kemEncap
def_dsk2 dhSkSubterms_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pk entropy composedRec_kemSS
def_dsk2 dhSkSubterms_kemRej (DY.PQKem.RejKey.SubF DY.Bytes) sk cipher composedRec_kemRej
theorem dhSkSubterms_vk (s : DY.Bytes) :
    dhSkSubterms (DY.Signature.vk s) = dhSkSubterms s := composedRec_vk dhSkSpec s
def_dsk3 dhSkSubterms_sign (DY.Signature.Sign.SubF DY.Bytes) sk nonce msg composedRec_sign
def_dsk2 dhSkSubterms_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) authKey params composedRec_spqrInit
def_dsk2 dhSkSubterms_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins composedRec_spqrSendSt
def_dsk2 dhSkSubterms_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins composedRec_spqrSendKey
def_dsk2 dhSkSubterms_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins composedRec_spqrSendMsg
def_dsk2 dhSkSubterms_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg composedRec_spqrRecvSt
def_dsk2 dhSkSubterms_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg composedRec_spqrRecvKey
def_dsk3 dhSkSubterms_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes)
  authKey params idx composedRec_spqrChainKey
def_dsk3 dhSkSubterms_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes)
  senderRatchetKey ciphertext pqRatchet composedRec_trWire

/-! ## 6. 12-Theory Commutation Lemmas for `shiftTerm` / `mapRandIdx` -/

theorem mapRandIdx_algHomCore (f : Nat → Nat) : AlgHomCore (mapRandIdx f) where
  lit := mapRandIdx_literalToBytes f
  concat := mapRandIdx_concat f
  kdf := mapRandIdx_kdf f
  trunc := mapRandIdx_trunc f

theorem mapRandIdx_bytesToLiteral (f : Nat → Nat) (t : DY.Bytes) :
    DY.Literal.bytesToLiteral (mapRandIdx f t) = DY.Literal.bytesToLiteral t := by
  simp only [DY.Literal.bytesToLiteral, mapRandIdx_view?_lit]

theorem mapRandIdx_normalizeX25519Key (f : Nat → Nat) (t : DY.Bytes) :
    mapRandIdx f (DY.X25519.normalizeX25519Key t) =
      DY.X25519.normalizeX25519Key (mapRandIdx f t) := by
  simp only [DY.X25519.normalizeX25519Key, mapRandIdx_view?_var]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem mapRandIdx_x25519LowOrder (f : Nat → Nat) (t : DY.Bytes) :
    DY.X25519.x25519LowOrder (mapRandIdx f t) = DY.X25519.x25519LowOrder t := by
  unfold DY.X25519.x25519LowOrder
  rw [← mapRandIdx_normalizeX25519Key, mapRandIdx_bytesToLiteral]

theorem mapRandIdx_isCanonicalKey (f : Nat → Nat) (t : DY.Bytes) :
    DY.X25519.isCanonicalKey (mapRandIdx f t) = DY.X25519.isCanonicalKey t := by
  unfold DY.X25519.isCanonicalKey
  rw [mapRandIdx_view?_var, mapRandIdx_x25519LowOrder]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem mapRandIdx_agree (f : Nat → Nat) (pk sk : DY.Bytes) :
    mapRandIdx f (agree pk sk) = agree (mapRandIdx f pk) (mapRandIdx f sk) := by
  unfold agree; rw [mapRandIdx_dh, mapRandIdx_normalizeX25519Key]

theorem mapRandIdx_lit_str (f : Nat → Nat) (s : String) : mapRandIdx f (lit s) = lit s :=
  (mapRandIdx_algHomCore f).lit_str s
theorem mapRandIdx_litByte (f : Nat → Nat) (b : UInt8) : mapRandIdx f (litByte b) = litByte b :=
  (mapRandIdx_algHomCore f).litByte_eq b
theorem mapRandIdx_encodeEC (f : Nat → Nat) (k : DY.Bytes) :
    mapRandIdx f (encodeEC k) = encodeEC (mapRandIdx f k) :=
  (mapRandIdx_algHomCore f).encodeEC_eq k
theorem mapRandIdx_encodeKEM (f : Nat → Nat) (k : DY.Bytes) :
    mapRandIdx f (encodeKEM k) = encodeKEM (mapRandIdx f k) :=
  (mapRandIdx_algHomCore f).encodeKEM_eq k
theorem mapRandIdx_serializedIk (f : Nat → Nat) (k : DY.Bytes) :
    mapRandIdx f (serializedIk k) = serializedIk (mapRandIdx f k) :=
  (mapRandIdx_algHomCore f).encodeEC_eq k
theorem mapRandIdx_hmac (f : Nat → Nat) (k m : DY.Bytes) :
    mapRandIdx f (hmac k m) = hmac (mapRandIdx f k) (mapRandIdx f m) :=
  (mapRandIdx_algHomCore f).hmac_eq k m
theorem mapRandIdx_hkdfBlock1 (f : Nat → Nat) (prk info : DY.Bytes) :
    mapRandIdx f (hkdfBlock1 prk info) = hkdfBlock1 (mapRandIdx f prk) (mapRandIdx f info) :=
  (mapRandIdx_algHomCore f).hkdfBlock1_eq prk info
theorem mapRandIdx_hkdfBlock2 (f : Nat → Nat) (prk info : DY.Bytes) :
    mapRandIdx f (hkdfBlock2 prk info) = hkdfBlock2 (mapRandIdx f prk) (mapRandIdx f info) :=
  (mapRandIdx_algHomCore f).hkdfBlock2_eq prk info
theorem mapRandIdx_hkdfBlock3 (f : Nat → Nat) (prk info : DY.Bytes) :
    mapRandIdx f (hkdfBlock3 prk info) = hkdfBlock3 (mapRandIdx f prk) (mapRandIdx f info) :=
  (mapRandIdx_algHomCore f).hkdfBlock3_eq prk info
theorem mapRandIdx_pqxdhIkm (f : Nat → Nat) (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes)
    (ss : DY.Bytes) :
    mapRandIdx f (pqxdhIkm dh1 dh2 dh3 dh4 ss) =
      pqxdhIkm (mapRandIdx f dh1) (mapRandIdx f dh2) (mapRandIdx f dh3)
        (dh4.map (mapRandIdx f)) (mapRandIdx f ss) :=
  (mapRandIdx_algHomCore f).pqxdhIkm_eq dh1 dh2 dh3 dh4 ss

@[expose] def shiftHandshakeKeys (L₀ Δ : Nat) (k : HandshakeKeys) : HandshakeKeys :=
  { rk := shiftTerm L₀ Δ k.rk, ck := shiftTerm L₀ Δ k.ck, pqr := shiftTerm L₀ Δ k.pqr }

@[expose] def shiftRecvChain (L₀ Δ : Nat) (c : RecvChain) : RecvChain :=
  { c with ratchetKey := shiftTerm L₀ Δ c.ratchetKey, chainKey := shiftTerm L₀ Δ c.chainKey }

@[expose] def shiftDRState (L₀ Δ : Nat) (st : DRState) : DRState :=
  { st with
    myIk := shiftTerm L₀ Δ st.myIk
    peerIk := shiftTerm L₀ Δ st.peerIk
    rk := shiftTerm L₀ Δ st.rk
    dhs := shiftTerm L₀ Δ st.dhs
    cks := shiftTerm L₀ Δ st.cks
    sid := shiftTerm L₀ Δ st.sid
    recv := st.recv.map (shiftRecvChain L₀ Δ) }

@[expose] def shiftTRState (L₀ Δ : Nat) (st : TRState) : TRState :=
  { toDRState := shiftDRState L₀ Δ st.toDRState
    spqr := shiftTerm L₀ Δ st.spqr }

@[expose] def shiftSessionInfo (L₀ Δ : Nat) (s : SessionInfo) : SessionInfo :=
  { s with sid := shiftTerm L₀ Δ s.sid }

@[expose] def shiftTRSignalMsg (L₀ Δ : Nat) (msg : TRSignalMsg) : TRSignalMsg :=
  { wire := shiftTerm L₀ Δ msg.wire
    mac := shiftTerm L₀ Δ msg.mac
    version := msg.version
    ratchetKey := shiftTerm L₀ Δ msg.ratchetKey
    counter := msg.counter
    ciphertext := shiftTerm L₀ Δ msg.ciphertext
    pqRatchet := shiftTerm L₀ Δ msg.pqRatchet }

theorem shiftTerm_pqxdhKdf (L₀ Δ : Nat) (ikm : DY.Bytes) :
    shiftHandshakeKeys L₀ Δ (pqxdhKdf ikm) = pqxdhKdf (shiftTerm L₀ Δ ikm) :=
  (mapRandIdx_algHomCore (shiftIdx L₀ Δ)).pqxdhKdf_eq ikm

theorem mapRandIdx_kdfRk (f : Nat → Nat) (rk dhOut : DY.Bytes) :
    (mapRandIdx f (kdfRk rk dhOut).1, mapRandIdx f (kdfRk rk dhOut).2) =
      kdfRk (mapRandIdx f rk) (mapRandIdx f dhOut) :=
  (mapRandIdx_algHomCore f).kdfRk_eq rk dhOut

theorem mapRandIdx_createChain (f : Nat → Nat) (rk theirPk ourSk : DY.Bytes) :
    (mapRandIdx f (createChain rk theirPk ourSk).1,
     mapRandIdx f (createChain rk theirPk ourSk).2) =
      createChain (mapRandIdx f rk) (mapRandIdx f theirPk) (mapRandIdx f ourSk) := by
  simp only [createChain, mapRandIdx_kdfRk, mapRandIdx_agree]

theorem mapRandIdx_kdfCk (f : Nat → Nat) (ck : DY.Bytes) :
    (mapRandIdx f (kdfCk ck).1, mapRandIdx f (kdfCk ck).2) = kdfCk (mapRandIdx f ck) :=
  (mapRandIdx_algHomCore f).kdfCk_eq ck

theorem mapRandIdx_chainKeyAt (f : Nat → Nat) (ck : DY.Bytes) (n : Nat) :
    mapRandIdx f (chainKeyAt ck n) = chainKeyAt (mapRandIdx f ck) n :=
  (mapRandIdx_algHomCore f).chainKeyAt_eq ck n

theorem mapRandIdx_trMsgKeys (f : Nat → Nat) (pqSalt seed : DY.Bytes) :
    ({ cipherKey := mapRandIdx f (trMsgKeys pqSalt seed).cipherKey
       macKey := mapRandIdx f (trMsgKeys pqSalt seed).macKey
       iv := mapRandIdx f (trMsgKeys pqSalt seed).iv } : MessageKeys) =
      trMsgKeys (mapRandIdx f pqSalt) (mapRandIdx f seed) :=
  (mapRandIdx_algHomCore f).trMsgKeys_eq pqSalt seed

theorem mapRandIdx_computeMac (f : Nat → Nat) (macKey senderIk receiverIk wire : DY.Bytes) :
    mapRandIdx f (computeMac macKey senderIk receiverIk wire) =
      computeMac (mapRandIdx f macKey) (mapRandIdx f senderIk) (mapRandIdx f receiverIk)
        (mapRandIdx f wire) :=
  (mapRandIdx_algHomCore f).computeMac_eq macKey senderIk receiverIk wire

theorem mapRandIdx_trHonestWireMsg (f : Nat → Nat) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) :
    mapRandIdx f (trHonestWireMsg rk c pc ct pq) =
      trHonestWireMsg (mapRandIdx f rk) c pc (mapRandIdx f ct) (mapRandIdx f pq) :=
  mapRandIdx_trWire f _

theorem mapRandIdx_spqrEmptyMsg (f : Nat → Nat) (t : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (mapRandIdx f t) = DY.Spqr.spqrEmptyMsg t := by
  unfold DY.Spqr.spqrEmptyMsg; rw [mapRandIdx_bytesToLiteral]

theorem mapRandIdx_spqrParamsDir? (f : Nat → Nat) (t : DY.Bytes) :
    DY.Spqr.spqrParamsDir? (mapRandIdx f t) = DY.Spqr.spqrParamsDir? t := by
  unfold DY.Spqr.spqrParamsDir?; rw [mapRandIdx_bytesToLiteral]

theorem mapRandIdx_spqrSend (f : Nat → Nat) (st coins : DY.Bytes) :
    (mapRandIdx f (DY.Spqr.spqrSend st coins).1,
     mapRandIdx f (DY.Spqr.spqrSend st coins).2.1,
     mapRandIdx f (DY.Spqr.spqrSend st coins).2.2) =
    DY.Spqr.spqrSend (mapRandIdx f st) (mapRandIdx f coins) :=
  hom_spqrSend (mapRandIdx_literalToBytes f) (mapRandIdx_view?_spqrInit f)
    (mapRandIdx_spqrSendSt f) (mapRandIdx_spqrSendKey f) (mapRandIdx_spqrSendMsg f)
    (mapRandIdx_spqrChainKey f) st coins

theorem mapRandIdx_spqrRecv (f : Nat → Nat) (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (mapRandIdx f r.1, mapRandIdx f r.2)) =
      DY.Spqr.spqrRecv (mapRandIdx f st) (mapRandIdx f msg) idx :=
  hom_spqrRecv (mapRandIdx_literalToBytes f) (mapRandIdx_view?_spqrInit f)
    (mapRandIdx_spqrRecvSt f) (mapRandIdx_spqrRecvKey f) (mapRandIdx_spqrChainKey f)
    (mapRandIdx_spqrEmptyMsg f) (mapRandIdx_spqrParamsDir? f) st msg idx

theorem shiftTerm_parseTrSignalMsg_of_mac_length8 (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hlen : (shiftTerm L₀ Δ msg.mac).length = 8) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) :=
  hom_parseTrSignalMsg_of_mac_length8 (mapRandIdx_concat (shiftIdx L₀ Δ))
    (mapRandIdx_view?_trWire (shiftIdx L₀ Δ)) hp hlen

theorem shiftTerm_parseTrSignalMsg_of_computeMac (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    {mk sIk rIk w : DY.Bytes}
    (hp : parseTrSignalMsg t = some msg)
    (hmac : msg.mac = computeMac mk sIk rIk w) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) :=
  shiftTerm_parseTrSignalMsg_of_mac_length8 L₀ Δ hp (by
    rw [hmac]; unfold shiftTerm; rw [mapRandIdx_computeMac, length_computeMac])

theorem shiftTerm_symDec (L₀ Δ : Nat) {k iv ct : DY.Bytes}
    (hk : DhNormalized k) (hiv : DhNormalized iv) (hct : DhNormalized ct) :
    (DY.SymEnc.symDec k iv ct).map (shiftTerm L₀ Δ) =
      DY.SymEnc.symDec (shiftTerm L₀ Δ k) (shiftTerm L₀ Δ iv) (shiftTerm L₀ Δ ct) := by
  simp only [DY.SymEnc.symDec, shiftTerm, mapRandIdx_view?_symEnc]
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    rw [hv] at hp; rw [← hp] at hct
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hct
    rw [dhNormalized_sym] at hct
    simp only [Option.map_some]
    by_cases h1 : k = x.key ∧ iv = x.iv
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, Option.map_some]; rfl
    · have h2 : ¬ (shiftTerm L₀ Δ k = shiftTerm L₀ Δ x.key ∧
                   shiftTerm L₀ Δ iv = shiftTerm L₀ Δ x.iv) := by
        rintro ⟨he1, he2⟩
        exact h1 ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hk hct.1 he1,
                  shiftTerm_inj_of_dhNormalized L₀ Δ hiv hct.2.1 he2⟩
      simp only [shiftTerm] at h2
      simp only [h1, h2, ↓reduceIte, Option.map_none]

theorem shiftTerm_kemDecap (L₀ Δ : Nat) {sk ct : DY.Bytes}
    (hsk : DhNormalized sk) (hct : DhNormalized ct) :
    (DY.PQKem.kemDecap sk ct : Option DY.Bytes).map (shiftTerm L₀ Δ) =
      DY.PQKem.kemDecap (shiftTerm L₀ Δ sk) (shiftTerm L₀ Δ ct) := by
  simp only [DY.PQKem.kemDecap, shiftTerm, mapRandIdx_view?_kemEncap]
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp, dhNormalized_kemEncap] at hct
    simp only [Option.map_some, mapRandIdx_view?_kemPk]
    cases hpk : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rfl
    | some p =>
      have hp2 := DY.Bytes.pack_view? DY.PQKem.Pk.SubF x.pk
      rw [hpk] at hp2
      have hpsk : DhNormalized p.sk := by
        have h1 := hct.1; rw [← hp2] at h1
        change DhNormalized (DY.PQKem.kemPk p.sk) at h1
        exact dhNormalized_kemPk.mp h1
      simp only [Option.map_some]
      by_cases h1 : sk = p.sk
      · simp only [h1, ↓reduceIte, Option.map_some]
        exact congrArg some (mapRandIdx_kemSS (shiftIdx L₀ Δ) { pk := x.pk, entropy := x.entropy })
      · have h2 : shiftTerm L₀ Δ sk ≠ shiftTerm L₀ Δ p.sk :=
          fun heq => h1 (shiftTerm_inj_of_dhNormalized L₀ Δ hsk hpsk heq)
        simp only [shiftTerm] at h2
        simp only [h1, h2, ↓reduceIte, Option.map_none]

theorem shiftTerm_verify (L₀ Δ : Nat) {vk msg sig : DY.Bytes}
    (hvk : DhNormalized vk) (hmsg : DhNormalized msg) (hsig : DhNormalized sig) :
    DY.Signature.verify (shiftTerm L₀ Δ vk) (shiftTerm L₀ Δ msg) (shiftTerm L₀ Δ sig) =
      DY.Signature.verify vk msg sig := by
  simp only [DY.Signature.verify]
  have hvs : (shiftTerm L₀ Δ sig).view? DY.Signature.Sign.SubF =
      (sig.view? DY.Signature.Sign.SubF).map (fun x =>
        { sk := shiftTerm L₀ Δ x.sk, nonce := shiftTerm L₀ Δ x.nonce, msg := shiftTerm L₀ Δ x.msg }) :=
    mapRandIdx_view?_sign (shiftIdx L₀ Δ) sig
  rw [hvs]
  cases hv : sig.view? DY.Signature.Sign.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Signature.Sign.SubF sig
    rw [hv] at hp; rw [← hp, dhNormalized_sign] at hsig
    simp only [Option.map_some]
    have hm : (shiftTerm L₀ Δ msg = shiftTerm L₀ Δ x.msg) ↔ (msg = x.msg) :=
      ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hmsg hsig.2.2, congrArg (shiftTerm L₀ Δ)⟩
    have hv' : (shiftTerm L₀ Δ vk = DY.Signature.vk (shiftTerm L₀ Δ x.sk)) ↔
        (vk = DY.Signature.vk x.sk) := by
      unfold shiftTerm; rw [← mapRandIdx_vk]
      exact ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hvk (dhNormalized_vk.mpr hsig.1),
             congrArg (shiftTerm L₀ Δ)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, hm]
    exact and_congr_right fun _ => hv'

/-! ## 7. `shiftGhost` -/

/-- Lifts a legacy ghost `g0` onto `setupTraceN ks` (`baseLen + extraDelta`). -/
@[expose] def shiftGhost (ks : KeygenSetup) (L₀ Δ : Nat) (g0 : Ghost) : Ghost where
  σ ts sz :=
    if ts < L₀ then
      if (ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64 then ks.fresh ts sz else g0.σ ts sz
    else if ts < L₀ + Δ then ks.fresh ts sz
    else g0.σ (ts - Δ) sz
  addr t := g0.addr (unshiftTerm L₀ Δ t)

theorem shiftGhost_sigma_shiftIdx (ks : KeygenSetup) {L₀ Δ ts sz : Nat} (g0 : Ghost)
    (hne : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    (shiftGhost ks L₀ Δ g0).σ (shiftIdx L₀ Δ ts) sz = g0.σ ts sz := by
  unfold shiftGhost shiftIdx
  dsimp only
  by_cases hlt : ts < L₀
  · simp only [hlt, ↓reduceIte, hne]
  · have h1 : ¬ (ts + Δ < L₀) := by omega
    have h2 : ¬ (ts + Δ < L₀ + Δ) := by omega
    simp only [hlt, h1, h2, ↓reduceIte, Nat.add_sub_cancel]

theorem shiftGhost_addr_shiftTerm (ks : KeygenSetup) (L₀ Δ : Nat) (g0 : Ghost)
    {t : DY.Bytes} (hd : DhNormalized t) :
    (shiftGhost ks L₀ Δ g0).addr (shiftTerm L₀ Δ t) = g0.addr t := by
  dsimp only [shiftGhost]
  rw [unshiftTerm_shiftTerm L₀ Δ hd]

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
