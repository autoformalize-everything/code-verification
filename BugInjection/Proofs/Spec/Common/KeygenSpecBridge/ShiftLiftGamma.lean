/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Exact `gamma'` Preservation Under `+Δ` Shift (`KeygenSpecBridge.ShiftLiftGamma`)

Proves that shifting a legacy term `t` via `shiftTerm L₀ Δ` under `shiftGhost ks L₀ Δ g0` and
`realOpaqueSem interp` preserves the concrete evaluation of `gamma' interp (bridgeSem interp ks) g0`:

1. `gamma_shiftTerm`: exact byte equality (`gamma`);
2. `dhNormalized_gamma'_shape` and `gamma'_shape_shiftTerm`: exact shape commutation, even when
   `DY.DiffieHellman.dh` canonical ordering flips under `+Δ`;
3. `gamma'_memo_shiftTerm`: every memo entry of `gamma' ... (shiftTerm L₀ Δ t)` is either
   - `(M1)` the `shiftTerm`-image of a legacy memo entry `(y.1, y.2.1, y.2.2)` with `DhNormalized`
     term & shape,
   - `(M2)` the Bob last-resort Kyber seed leaf `(randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)`, or
   - `(M3)` a flipped `dhPk (shiftTerm L₀ Δ b)` public-key entry for some `b ∈ dhSkSubterms t`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction torsionShift
   x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics clamp concretizeConcat concretizeDh concretizeDhPk
   concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemRej concretizeKemSS concretizeLit
   concretizeRandom concretizeSign concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvKey
   concretizeSpqrRecvState concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState
   concretizeSym concretizeTrWire concretizeTrunc concretizeVariant concretizeVk gamma gamma'
   litOf node ofByteArray opaqueNode pubBytes randTerm spqrKeyNode trWireBytes variantBytes)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup keygenLrKyberNonce keygenLrKyberSeed keygenSpkNonce realKemDecap realKemPk
   realOpaqueSem realXeddsaSignSym)
open Symbolic.BugInjection (fillFresh)
open DY.Concat (concat)
open DY.DiffieHellman (dh dhPk)
open DY.KdfExtract (kdfExtract)
open DY.PQKem (kemPk)
open DY.Signature (vk)
open DY.SymEnc (symEnc)
open DY.Trunc (trunc8)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem bridgeSem_spqr_eq_realOpaqueSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore

private theorem fillFresh_11_ne_17 : fillFresh 11 64 ≠ fillFresh 17 64 := by decide

private theorem shiftGhost_11 (ks : KeygenSetup) {L₀ Δ : Nat} (g0 : Ghost) (hL0 : 18 ≤ L₀) :
    (shiftGhost ks L₀ Δ g0).σ 11 64 = keygenSpkNonce ks.coinsB := by
  have hlt : 11 < L₀ := by omega
  simp [shiftGhost, hlt, KeygenSetup.fresh]

private theorem shiftGhost_16 (ks : KeygenSetup) {L₀ Δ : Nat} (g0 : Ghost) (hL0 : 18 ≤ L₀) :
    (shiftGhost ks L₀ Δ g0).σ 16 64 = keygenLrKyberSeed ks.coinsB := by
  have hlt : 16 < L₀ := by omega
  simp [shiftGhost, hlt, KeygenSetup.fresh]

private theorem shiftGhost_17 (ks : KeygenSetup) {L₀ Δ : Nat} (g0 : Ghost) (hL0 : 18 ≤ L₀) :
    (shiftGhost ks L₀ Δ g0).σ 17 64 = keygenLrKyberNonce ks.coinsB := by
  have hlt : 17 < L₀ := by omega
  simp [shiftGhost, hlt, KeygenSetup.fresh]

private theorem shiftTerm_rand64_lt {L₀ Δ ts : Nat} (h : ts < L₀) :
    shiftTerm L₀ Δ (randTerm ts 64) = randTerm ts 64 := by
  unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem eq_dhPk_of_view {u : DY.Bytes} {p : DY.DiffieHellman.DhPk.SubF DY.Bytes}
    (hv : u.view? DY.DiffieHellman.DhPk.SubF = some p) : u = dhPk p.sk := by
  have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF u
  rw [hv] at hp; exact hp.symm

private theorem not_dhPk {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {x : F DY.Bytes} {a : DY.Bytes} (ha : DY.BytesView.pack x = dhPk a)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.DiffieHellman.DhPk.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) : False :=
  DY.BytesView.pack_ne_pack_of_proj_none
    (y := ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes)) ha h

/-! ## 1. 23-Constructor Unfolding Equations for `gamma'` -/

section GammaUnfold
unseal DY.Bytes

variable (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

local macro "g'_eq" c:term : tactic =>
  `(tactic| (unfold gamma'; rw [rec_eq_concretizeAll $c _]; rfl))

private theorem gamma'_rand (x : DY.Random.Random DY.Bytes) :
    gamma' interp S g x.pack =
      if x.size = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ x.timestamp x.size) x.pack x.pack [] := by g'_eq (concretizeRandom g)

theorem gamma'_randTerm (ts sz : Nat) :
    gamma' interp S g (randTerm ts sz) =
      if sz = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] :=
  gamma'_rand interp S g ⟨ts, sz⟩

theorem gamma'_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma' interp S g x.pack = node (ofByteArray x.lit) x.pack x.pack [] := by g'_eq concretizeLit

theorem gamma'_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let l := gamma' interp S g x.lhs; let r := gamma' interp S g x.rhs
      node (l.bytes ++ r.bytes) x.pack ({ x with lhs := l.shape, rhs := r.shape }).pack [l, r] := by
  g'_eq concretizeConcat

private theorem gamma'_concat_eq (a b : DY.Bytes) :
    gamma' interp S g (concat a b) =
      let l := gamma' interp S g a; let r := gamma' interp S g b
      node (l.bytes ++ r.bytes) (concat a b) (concat l.shape r.shape) [l, r] :=
  gamma'_concat interp S g { lhs := a, rhs := b }

private theorem gamma'_dhPk (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      node ((interp x25519PublicKeySymbol [clamp s.bytes]).getD []) x.pack
        ({ x with sk := s.shape }).pack [s] := by g'_eq (concretizeDhPk interp)

theorem gamma'_dhPk_eq (sk : DY.Bytes) :
    gamma' interp S g (dhPk sk) =
      let s := gamma' interp S g sk
      node (pubBytes interp s.bytes) (dhPk sk) (dhPk s.shape) [s] :=
  gamma'_dhPk interp S g { sk }

private theorem gamma'_dh (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk; let s := gamma' interp S g x.sk
      node ((interp x25519AgreementSymbol [clamp s.bytes, p.bytes]).getD []) x.pack
        ({ x with pk := p.shape, sk := s.shape }).pack [p, s] := by g'_eq (concretizeDh interp)

private theorem gamma'_kdf (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.salt; let b := gamma' interp S g x.ikm
      node (ByteSpecs.hmacWith (sha256CompressFunction interp) a.bytes b.bytes) x.pack
        ({ x with salt := a.shape, ikm := b.shape }).pack [a, b] := by g'_eq (concretizeKdf interp)

private theorem gamma'_kdf_eq (s i : DY.Bytes) :
    gamma' interp S g (kdfExtract s i) =
      let a := gamma' interp S g s; let b := gamma' interp S g i
      node (ByteSpecs.hmacWith (sha256CompressFunction interp) a.bytes b.bytes) (kdfExtract s i)
        (kdfExtract a.shape b.shape) [a, b] := gamma'_kdf interp S g { salt := s, ikm := i }

private theorem gamma'_sym (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let k := gamma' interp S g x.key; let i := gamma' interp S g x.iv
      let m := gamma' interp S g x.msg
      node ((interp aesCbcEncryptSymbol [m.bytes, k.bytes, i.bytes.take 16]).getD []) x.pack
        ({ x with key := k.shape, iv := i.shape, msg := m.shape }).pack [k, i, m] := by
  g'_eq (concretizeSym interp)

private theorem gamma'_sym_eq (k i m : DY.Bytes) :
    gamma' interp S g (symEnc k i m) =
      let k' := gamma' interp S g k; let i' := gamma' interp S g i; let m' := gamma' interp S g m
      node ((interp aesCbcEncryptSymbol [m'.bytes, k'.bytes, i'.bytes.take 16]).getD [])
        (symEnc k i m) (symEnc k'.shape i'.shape m'.shape) [k', i', m'] :=
  gamma'_sym interp S g { key := k, iv := i, msg := m }

private theorem gamma'_trunc (x : DY.Trunc.Trunc8.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.input
      node (a.bytes.take 8) x.pack ({ x with input := a.shape }).pack [a] := by
  g'_eq concretizeTrunc

private theorem gamma'_trunc_eq (u : DY.Bytes) :
    gamma' interp S g (trunc8 u) =
      let a := gamma' interp S g u
      node (a.bytes.take 8) (trunc8 u) (trunc8 a.shape) [a] :=
  gamma'_trunc interp S g { input := u }

private theorem gamma'_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let k := gamma' interp S g x.key
      node (variantBytes (torsionShift interp k.bytes x.torsion) x.variation) x.pack
        ({ x with key := k.shape }).pack [k] := by g'_eq (concretizeVariant interp)

private theorem gamma'_kemPk (x : DY.PQKem.Pk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk; opaqueNode (S.kemPk s.bytes) [s] := by
  g'_eq (concretizeKemPk S)

private theorem gamma'_kemPk_eq (sk : DY.Bytes) :
    gamma' interp S g (kemPk sk) =
      let s := gamma' interp S g sk; opaqueNode (S.kemPk s.bytes) [s] :=
  gamma'_kemPk interp S g { sk }

private theorem gamma'_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk; let e := gamma' interp S g x.entropy
      if e.bytes.length = 32 then
        node (((interp kyberEncapsSymbol [p.bytes, e.bytes]).getD []).take 1568)
          x.pack ({ x with pk := p.shape, entropy := e.shape }).pack [p, e]
      else opaqueNode [] [p, e] := by g'_eq (concretizeKemEncap interp)

private theorem gamma'_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk; let e := gamma' interp S g x.entropy
      if e.bytes.length = 32 then
        node (((interp kyberEncapsSymbol [p.bytes, e.bytes]).getD []).drop 1568)
          x.pack ({ x with pk := p.shape, entropy := e.shape }).pack [p, e]
      else opaqueNode [] [p, e] := by g'_eq (concretizeKemSS interp S)

private theorem gamma'_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk; let c := gamma' interp S g x.cipher
      node (S.kemDecap s.bytes c.bytes) x.pack
        ({ x with sk := s.shape, cipher := c.shape }).pack [s, c] := by g'_eq (concretizeKemRej S)

private theorem gamma'_vk (x : DY.Signature.Vk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk; opaqueNode (S.vk s.bytes) [s] := by g'_eq (concretizeVk S)

private theorem gamma'_vk_eq (sk : DY.Bytes) :
    gamma' interp S g (vk sk) =
      let s := gamma' interp S g sk; opaqueNode (S.vk s.bytes) [s] :=
  gamma'_vk interp S g { sk }

private theorem gamma'_sign (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk; let n := gamma' interp S g x.nonce
      let m := gamma' interp S g x.msg
      opaqueNode (S.sign s.bytes n.bytes m.bytes) [s, n, m] := by g'_eq (concretizeSign S)

private theorem gamma'_sign_eq (sk n m : DY.Bytes) :
    gamma' interp S g (DY.Signature.sign sk n m) =
      let s' := gamma' interp S g sk; let n' := gamma' interp S g n; let m' := gamma' interp S g m
      opaqueNode (S.sign s'.bytes n'.bytes m'.bytes) [s', n', m'] :=
  gamma'_sign interp S g { sk, nonce := n, msg := m }

private theorem gamma'_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.authKey; let p := gamma' interp S g x.params
      opaqueNode (S.init a.bytes p.bytes) [a, p] := by g'_eq (concretizeSpqrInit S)

private theorem gamma'_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.coins
      opaqueNode (S.sendState a.bytes b.bytes) [a, b] := by g'_eq (concretizeSpqrSendState S)

private theorem gamma'_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.coins
      spqrKeyNode (S.sendKey a.bytes b.bytes) [a, b] := by g'_eq (concretizeSpqrSendKey S)

private theorem gamma'_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.coins
      opaqueNode (S.sendMsg a.bytes b.bytes) [a, b] := by g'_eq (concretizeSpqrSendMsg S)

private theorem gamma'_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.msg
      opaqueNode (S.recvState a.bytes b.bytes) [a, b] := by g'_eq (concretizeSpqrRecvState S)

private theorem gamma'_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.msg
      spqrKeyNode (S.recvKey a.bytes b.bytes) [a, b] := by g'_eq (concretizeSpqrRecvKey S)

private theorem gamma'_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.authKey; let p := gamma' interp S g x.params
      let i := gamma' interp S g x.idx
      spqrKeyNode (S.chainKey a.bytes p.bytes i.bytes) [a, p, i] := by
  g'_eq (concretizeSpqrChainKey S)

private theorem gamma'_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let rk := gamma' interp S g x.senderRatchetKey
      let ct := gamma' interp S g x.ciphertext
      let pq := gamma' interp S g x.pqRatchet
      let ev := { x.encodingVariation with
        fields := .extra 6 (.bytes (g.addr x.pack)) 0 0 :: x.encodingVariation.fields }
      node (trWireBytes (g.addr x.pack) x.encodingVariation
          { version := x.version.toNat, ratchetKey := rk.bytes, counter := x.counter.toNat,
            previousCounter := x.previousCounter.toNat, ciphertext := ct.bytes } pq.bytes)
        x.pack
        ({ x with senderRatchetKey := rk.shape, ciphertext := ct.shape, pqRatchet := pq.shape,
                  encodingVariation := ev }).pack
        [rk, ct, pq] := by g'_eq (concretizeTrWire g)

end GammaUnfold

private theorem gamma_rand64 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) : gamma interp S g (randTerm ts 64) = g.σ ts 64 := by
  unfold gamma; rw [gamma'_randTerm]
  simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node]

/-! ## 2. Exact `gamma` (`bytes`) Preservation -/

local macro "g_cong1" "(" x:term "," e:term "," mT:term "," dL:term "," sL:term "," gL1:term "," gL0:term "," ih:term ")" : tactic =>
  `(tactic| (
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    unfold gamma; rw [hp, $gL1:term, $gL0:term]
    dsimp only [node, opaqueNode, spqrKeyNode, realOpaqueSem, bridgeSem]
    have h1 := ($ih).1 hd hs; unfold gamma shiftTerm at h1; rw [h1]; try rfl))

local macro "g_cong2" "(" x:term "," e:term "," mT:term "," dL:term "," sL:term "," gL1:term "," gL0:term "," ih1:term "," ih2:term ")" : tactic =>
  `(tactic| (
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    unfold gamma; rw [hp, $gL1:term, $gL0:term]; dsimp only [node, opaqueNode, spqrKeyNode]
    have h1 := ($ih1).1 hd.1 hs.1; have h2 := ($ih2).1 hd.2 hs.2
    unfold gamma shiftTerm at h1 h2; rw [h1, h2]; try (split <;> rfl)))

private theorem gamma_shiftTerm_aux
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64) (t : DY.Bytes) :
    (DhNormalized t → ShiftSafe interp ks g0 t →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t) =
        gamma interp (bridgeSem interp ks) g0 t) ∧
    (∀ a, t = dhPk a → DhNormalized a → ShiftSafe interp ks g0 a →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a) =
        gamma interp (bridgeSem interp ks) g0 a) := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  have hspqr := bridgeSem_spqr_eq_realOpaqueSem interp ks
  have hkyb16 : ∀ {u : DY.Bytes},
      (u = randTerm 16 64 ∨
        ShiftSafe interp ks g0 u ∧ gamma interp S0 g0 u ≠ fillFresh 16 64) →
      (ShiftSafe interp ks g0 u → gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u) →
      gamma interp SN gN (shiftTerm L₀ Δ u) =
        if gamma interp S0 g0 u = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB
        else gamma interp S0 g0 u := by
    intro u hs ih
    rcases hs with rfl | ⟨hsu, hne16⟩
    · rw [shiftTerm_rand64_lt (by omega : 16 < L₀), gamma_rand64, gamma_rand64,
        shiftGhost_16 ks g0 hL0, h16]; simp only [↓reduceIte]
    · rw [ih hsu]; simp only [hne16, ↓reduceIte]
  refine composedBytes_ind
    (P := fun u =>
      (DhNormalized u → ShiftSafe interp ks g0 u →
        gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u) ∧
      (∀ a, u = dhPk a → DhNormalized a → ShiftSafe interp ks g0 a →
        gamma interp SN gN (shiftTerm L₀ Δ a) = gamma interp S0 g0 a))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1. Random
  · intro x
    refine ⟨fun _ hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [show x.pack = randTerm x.timestamp x.size from rfl, shiftSafe_randTerm] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_rand]; unfold gamma; rw [gamma'_randTerm, gamma'_rand]
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, node]
      exact shiftGhost_sigma_shiftIdx ks g0 (hs.resolve_left h0)
  -- 2. Literal
  · intro x
    refine ⟨fun _ _ => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_lit]; unfold gamma; rw [gamma'_lit, gamma'_lit]
  -- 3. Concat
  · intro x ih1 ih2
    g_cong2(x, concat x.lhs x.rhs, mapRandIdx_concat (shiftIdx L₀ Δ) x.lhs x.rhs,
      dhNormalized_concat, shiftSafe_concat, gamma'_concat_eq, gamma'_concat, ih1, ih2)
  -- 4. DhPk
  · intro x ih
    refine ⟨fun hd hs => ?_, fun a ha hda hsa => ?_⟩
    · rw [show x.pack = dhPk x.sk from rfl, dhNormalized_dhPk] at hd
      rw [show x.pack = dhPk x.sk from rfl, shiftSafe_dhPk] at hs
      have hp : shiftTerm L₀ Δ x.pack = dhPk (shiftTerm L₀ Δ x.sk) := mapRandIdx_dhPk _ _
      unfold gamma; rw [hp, gamma'_dhPk_eq, gamma'_dhPk]; dsimp only [node, pubBytes]
      exact congrArg (fun v => (interp x25519PublicKeySymbol [clamp v]).getD []) (ih.1 hd hs)
    · have heq : x.sk = a := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp ha)
      subst heq; exact ih.1 hda hsa
  -- 5. Dh
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_dh_pack] at hd; rw [shiftSafe_dh_pack] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_dh_pack]; simp only [dh, mapRandIdx_view?_dhPk]
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      dsimp only [Option.map_none]; unfold gamma; rw [gamma'_dh, gamma'_dh]; dsimp only [node]
      have h1 := ih1.1 hd.2.1 hs.1; have h2 := ih2.1 hd.2.2 hs.2
      unfold gamma shiftTerm at h1 h2; rw [h1, h2]
    | some p =>
      have hpk_eq := eq_dhPk_of_view hv
      have h_a := ih1.2 p.sk hpk_eq (dhNormalized_dhPk.mp (hpk_eq ▸ hd.2.1))
        (by have h1 := hs.1; rw [hpk_eq, shiftSafe_dhPk] at h1; exact h1)
      have h_b := ih2.1 hd.2.2 hs.2
      simp only [Option.map_some]; split <;>
      · unfold gamma; rw [gamma'_dh, gamma'_dh, hpk_eq, gamma'_dhPk, gamma'_dhPk_eq]
        dsimp only [node, pubBytes]; unfold gamma shiftTerm at h_a h_b; rw [h_a, h_b]
        try exact congrArg (·.getD []) (hLaws.x25519_agreement_commutes
          (clamp (gamma' interp S0 g0 p.sk).bytes) (clamp (gamma' interp S0 g0 x.sk).bytes))
  -- 6. KdfExtract
  · intro x ih1 ih2
    g_cong2(x, kdfExtract x.salt x.ikm, mapRandIdx_kdf (shiftIdx L₀ Δ) x.salt x.ikm,
      dhNormalized_kdf, shiftSafe_kdf, gamma'_kdf_eq, gamma'_kdf, ih1, ih2)
  -- 7. SymEnc
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, dhNormalized_sym] at hd
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, shiftSafe_sym] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_sym (shiftIdx L₀ Δ) x.key x.iv x.msg
    unfold gamma; rw [hp, gamma'_sym_eq, gamma'_sym]; dsimp only [node]
    have h1 := ih1.1 hd.1 hs.1; have h2 := ih2.1 hd.2.1 hs.2.1; have h3 := ih3.1 hd.2.2 hs.2.2
    unfold gamma shiftTerm at h1 h2 h3; rw [h1, h2, h3]
  -- 8-9. Trunc8 / X25519 Variant
  · intro x ih
    g_cong1(x, trunc8 x.input, mapRandIdx_trunc (shiftIdx L₀ Δ) x.input,
      dhNormalized_trunc, shiftSafe_trunc, gamma'_trunc_eq, gamma'_trunc, ih)
  · intro x ih
    g_cong1(x, x.pack, mapRandIdx_var (shiftIdx L₀ Δ) x, dhNormalized_var, shiftSafe_var, gamma'_var, gamma'_var, ih)
  -- 10. PQKem Pk
  · intro x ih
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [show x.pack = kemPk x.sk from rfl, dhNormalized_kemPk] at hd
    rw [show x.pack = kemPk x.sk from rfl, shiftSafe_kemPk] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_kemPk (shiftIdx L₀ Δ) x.sk
    unfold gamma; rw [hp, gamma'_kemPk_eq, gamma'_kemPk]; dsimp only [opaqueNode]
    exact congrArg realKemPk (hkyb16 hs (ih.1 hd))
  -- 11-12. PQKem Encap / SharedSecret
  · intro x ih1 ih2
    g_cong2(x, x.pack, mapRandIdx_kemEncap (shiftIdx L₀ Δ) x,
      dhNormalized_kemEncap, shiftSafe_kemEncap, gamma'_kemEncap, gamma'_kemEncap, ih1, ih2)
  · intro x ih1 ih2
    g_cong2(x, x.pack, mapRandIdx_kemSS (shiftIdx L₀ Δ) x,
      dhNormalized_kemSS, shiftSafe_kemSS, gamma'_kemSS, gamma'_kemSS, ih1, ih2)
  -- 13. PQKem RejKey
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_kemRej] at hd; rw [shiftSafe_kemRej] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_kemRej (shiftIdx L₀ Δ) x
    unfold gamma; rw [hp, gamma'_kemRej, gamma'_kemRej]; dsimp only [node]
    exact congrArg₂ realKemDecap (hkyb16 hs.1 (ih1.1 hd.1)) (ih2.1 hd.2 hs.2)
  -- 14. Signature Vk
  · intro x ih
    g_cong1(x, vk x.sk, mapRandIdx_vk (shiftIdx L₀ Δ) x.sk, dhNormalized_vk, shiftSafe_vk, gamma'_vk_eq, gamma'_vk, ih)
  -- 15. Signature Sign
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_sign] at hd; rw [shiftSafe_sign] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_sign (shiftIdx L₀ Δ) x
    unfold gamma; rw [hp, gamma'_sign_eq, gamma'_sign]; dsimp only [opaqueNode]
    have h1 := ih1.1 hd.1 hs.1; have h3 := ih3.1 hd.2.2 hs.2.2
    unfold gamma shiftTerm at h1 h3; rw [h1, h3]
    refine congrArg (fun mid => realXeddsaSignSym _ mid _) ?_
    change gamma interp SN gN (shiftTerm L₀ Δ x.nonce) =
      if gamma interp S0 g0 x.nonce = fillFresh 11 64 then keygenSpkNonce ks.coinsB
      else if gamma interp S0 g0 x.nonce = fillFresh 17 64 then keygenLrKyberNonce ks.coinsB
      else gamma interp S0 g0 x.nonce
    rcases hs.2.1 with h11x | h17x | ⟨hs_n, hne11, hne17⟩
    · rw [h11x, shiftTerm_rand64_lt (by omega : 11 < L₀), gamma_rand64, gamma_rand64,
        shiftGhost_11 ks g0 hL0, h11]; simp only [↓reduceIte]
    · rw [h17x, shiftTerm_rand64_lt (by omega : 17 < L₀), gamma_rand64, gamma_rand64,
        shiftGhost_17 ks g0 hL0, h17]; simp only [fillFresh_11_ne_17.symm, ↓reduceIte]
    · rw [ih2.1 hd.2.1 hs_n]; simp only [S0, hne11, hne17, ↓reduceIte]
  -- 16-23: 7 SPQR constructors + TrWire
  rotate_right 1
  -- 23. TrWire
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; rw [dhNormalized_trWire] at hd; rw [shiftSafe_trWire] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_trWire _ x
    unfold gamma; rw [hp, gamma'_trWire, gamma'_trWire]; dsimp only [node]
    rw [← hp, shiftGhost_addr_shiftTerm ks L₀ Δ g0 hd_all]
    have h1 := ih1.1 hd.1 hs.1; have h2 := ih2.1 hd.2.1 hs.2.1; have h3 := ih3.1 hd.2.2 hs.2.2
    unfold gamma shiftTerm at h1 h2 h3; rw [h1, h2, h3]
  -- 22. Spqr ChainKey
  rotate_right 1
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_spqrChainKey] at hd; rw [shiftSafe_spqrChainKey] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrChainKey _ x
    unfold gamma; rw [hp, gamma'_spqrChainKey, gamma'_spqrChainKey]
    dsimp only [spqrKeyNode, opaqueNode]; rw [hspqr.2.1]
    have h1 := ih1.1 hd.1 hs.1; have h2 := ih2.1 hd.2.1 hs.2.1; have h3 := ih3.1 hd.2.2 hs.2.2
    unfold gamma shiftTerm at h1 h2 h3; rw [h1, h2, h3]
  -- 16-21. Binary SPQR constructors
  all_goals
    intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    first | (rw [dhNormalized_spqrInit, shiftSafe_spqrInit] at *; have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrInit _ x; unfold gamma; rw [hp, gamma'_spqrInit, gamma'_spqrInit]; dsimp only [opaqueNode]; rw [hspqr.1])
          | (rw [dhNormalized_spqrSendSt, shiftSafe_spqrSendSt] at *; have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrSendSt _ x; unfold gamma; rw [hp, gamma'_spqrSendSt, gamma'_spqrSendSt]; dsimp only [opaqueNode]; rw [hspqr.2.2.1])
          | (rw [dhNormalized_spqrSendKey, shiftSafe_spqrSendKey] at *; have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrSendKey _ x; unfold gamma; rw [hp, gamma'_spqrSendKey, gamma'_spqrSendKey]; dsimp only [spqrKeyNode, opaqueNode]; rw [hspqr.2.2.2.1])
          | (rw [dhNormalized_spqrSendMsg, shiftSafe_spqrSendMsg] at *; have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrSendMsg _ x; unfold gamma; rw [hp, gamma'_spqrSendMsg, gamma'_spqrSendMsg]; dsimp only [opaqueNode]; rw [hspqr.2.2.2.2.1])
          | (rw [dhNormalized_spqrRecvSt, shiftSafe_spqrRecvSt] at *; have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrRecvSt _ x; unfold gamma; rw [hp, gamma'_spqrRecvSt, gamma'_spqrRecvSt]; dsimp only [opaqueNode]; rw [hspqr.2.2.2.2.2.1])
          | (rw [dhNormalized_spqrRecvKey, shiftSafe_spqrRecvKey] at *; have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrRecvKey _ x; unfold gamma; rw [hp, gamma'_spqrRecvKey, gamma'_spqrRecvKey]; dsimp only [spqrKeyNode, opaqueNode]; rw [hspqr.2.2.2.2.2.2.1])
    have h1 := ih1.1 hd.1 hs.1; have h2 := ih2.1 hd.2 hs.2
    unfold gamma shiftTerm at h1 h2; rw [h1, h2]

/-- Exact `gamma` (`bytes`) preservation under `shiftTerm L₀ Δ` and `shiftGhost ks L₀ Δ g0`. -/
theorem gamma_shiftTerm
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hs : ShiftSafe interp ks g0 t) :
    gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t) =
      gamma interp (bridgeSem interp ks) g0 t :=
  (gamma_shiftTerm_aux hLaws hL0 h11 h16 h17 t).1 hd hs

/-! ## 3. Exact `shape` Normalization and Commutation -/

theorem gamma'_shape_view?_dhPk_none (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t : DY.Bytes} (hv : t.view? DY.DiffieHellman.DhPk.SubF = none) :
    (gamma' interp S g t).shape.view? DY.DiffieHellman.DhPk.SubF = none := by
  refine composedBytes_ind
    (P := fun u => u.view? DY.DiffieHellman.DhPk.SubF = none →
      (gamma' interp S g u).shape.view? DY.DiffieHellman.DhPk.SubF = none)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hv
  rotate_left 3
  · intro x _ h; rw [DY.BytesView.view_pack] at h; cases h
  all_goals
    intros
    first | rw [gamma'_rand] | rw [gamma'_lit] | rw [gamma'_concat] | rw [gamma'_dh]
          | rw [gamma'_kdf] | rw [gamma'_sym] | rw [gamma'_trunc] | rw [gamma'_var]
          | rw [gamma'_kemPk] | rw [gamma'_kemEncap] | rw [gamma'_kemSS] | rw [gamma'_kemRej]
          | rw [gamma'_vk] | rw [gamma'_sign] | rw [gamma'_spqrInit] | rw [gamma'_spqrSendSt]
          | rw [gamma'_spqrSendKey] | rw [gamma'_spqrSendMsg] | rw [gamma'_spqrRecvSt]
          | rw [gamma'_spqrRecvKey] | rw [gamma'_spqrChainKey] | rw [gamma'_trWire]
    try dsimp only
    all_goals try split
    all_goals exact DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF _

theorem dhNormalized_gamma'_shape (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) :
    DhNormalized (gamma' interp S g t).shape := by
  refine composedBytes_ind
    (P := fun u => DhNormalized u → NoOpaqueInDh u → DhNormalized (gamma' interp S g u).shape)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hd hno
  · intro x _ _; rw [gamma'_rand]; split
    · exact dhNormalized_litOf []
    · exact dhNormalized_randTerm _ _
  · intro x _ _; rw [gamma'_lit]; exact dhNormalized_lit x.lit
  · intro x ih1 ih2 hd hno
    rw [show x.pack = concat x.lhs x.rhs from rfl, dhNormalized_concat] at hd
    rw [show x.pack = concat x.lhs x.rhs from rfl, noOpaqueInDh_concat] at hno
    rw [gamma'_concat]; exact dhNormalized_concat.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
  · intro x ih hd hno
    rw [show x.pack = dhPk x.sk from rfl, dhNormalized_dhPk] at hd
    rw [show x.pack = dhPk x.sk from rfl, noOpaqueInDh_dhPk] at hno
    rw [gamma'_dhPk]; exact dhNormalized_dhPk.mpr (ih hd hno)
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno
    rw [gamma'_dh]; dsimp only [node]; rw [dhNormalized_dh_pack]
    refine ⟨fun s hs => ?_, ih1 hd.2.1 hno.2.1, ih2 hd.2.2 hno.2.2⟩
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      have hnone := gamma'_shape_view?_dhPk_none interp S g hv
      dsimp only at hs; rw [hs] at hnone
      change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
        DY.DiffieHellman.DhPk.SubF = none at hnone
      rw [DY.BytesView.view_pack] at hnone; cases hnone
    | some p =>
      have hpk_eq := eq_dhPk_of_view hv
      obtain ⟨hta, htsk⟩ := hno.1 p.sk hpk_eq
      have hsh_pk : (gamma' interp S g x.pk).shape = dhPk p.sk := by
        rw [hpk_eq]; exact gamma'_shape_of_transparent interp S g (transparent_dhPk.mpr hta)
      rw [hsh_pk] at hs
      have hseq : p.sk = s := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)
      rw [gamma'_shape_of_transparent interp S g htsk, ← hseq]; exact hd.1 p.sk hpk_eq
  · intro x ih1 ih2 hd hno
    rw [show x.pack = kdfExtract x.salt x.ikm from rfl, dhNormalized_kdf] at hd
    rw [show x.pack = kdfExtract x.salt x.ikm from rfl, noOpaqueInDh_kdf] at hno
    rw [gamma'_kdf]; exact dhNormalized_kdf.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
  · intro x ih1 ih2 ih3 hd hno
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, dhNormalized_sym] at hd
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, noOpaqueInDh_sym] at hno
    rw [gamma'_sym]
    exact dhNormalized_sym.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2.1 hno.2.1, ih3 hd.2.2 hno.2.2⟩
  · intro x ih hd hno
    rw [show x.pack = trunc8 x.input from rfl, dhNormalized_trunc] at hd
    rw [show x.pack = trunc8 x.input from rfl, noOpaqueInDh_trunc] at hno
    rw [gamma'_trunc]; exact dhNormalized_trunc.mpr (ih hd hno)
  · intro x ih hd hno
    rw [dhNormalized_var] at hd; rw [noOpaqueInDh_var] at hno
    rw [gamma'_var]; exact dhNormalized_var.mpr (ih hd hno)
  · intro _ _ _ _; rw [gamma'_kemPk]; exact dhNormalized_litOf _
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_kemEncap] at hd; rw [noOpaqueInDh_kemEncap] at hno
    rw [gamma'_kemEncap]; dsimp only; split
    · exact dhNormalized_kemEncap.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
    · exact dhNormalized_litOf _
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_kemSS] at hd; rw [noOpaqueInDh_kemSS] at hno
    rw [gamma'_kemSS]; dsimp only; split
    · exact dhNormalized_kemSS.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
    · exact dhNormalized_litOf _
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_kemRej] at hd; rw [noOpaqueInDh_kemRej] at hno
    rw [gamma'_kemRej]; exact dhNormalized_kemRej.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
  rotate_right 1
  · intro x ih1 ih2 ih3 hd hno
    rw [dhNormalized_trWire] at hd; rw [noOpaqueInDh_trWire] at hno; rw [gamma'_trWire]
    exact dhNormalized_trWire.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2.1 hno.2.1, ih3 hd.2.2 hno.2.2⟩
  all_goals
    intros
    first | rw [gamma'_vk] | rw [gamma'_sign] | rw [gamma'_spqrInit] | rw [gamma'_spqrSendSt]
          | rw [gamma'_spqrSendKey] | rw [gamma'_spqrSendMsg] | rw [gamma'_spqrRecvSt]
          | rw [gamma'_spqrRecvKey] | rw [gamma'_spqrChainKey]
    exact dhNormalized_litOf _

private theorem shape_shift_of_opaque {interp : ExternInterpretation}
    {S0 SN : OpaqueSymbolSemantics} {L₀ Δ : Nat} {g0 gN : Ghost} {t : DY.Bytes}
    (h1 : (gamma' interp SN gN (shiftTerm L₀ Δ t)).shape =
      litOf (gamma interp SN gN (shiftTerm L₀ Δ t)))
    (h2 : (gamma' interp S0 g0 t).shape = litOf (gamma interp S0 g0 t))
    (hbyte : gamma interp SN gN (shiftTerm L₀ Δ t) = gamma interp S0 g0 t) :
    (gamma' interp SN gN (shiftTerm L₀ Δ t)).shape =
      shiftTerm L₀ Δ (gamma' interp S0 g0 t).shape := by
  rw [h1, h2, hbyte]; exact (mapRandIdx_litOf (shiftIdx L₀ Δ) _).symm

local macro "sh_cong1" "(" x:term "," e:term "," mT:term "," mL:term "," dL:term "," nL:term "," sL:term "," gL1:term "," gL0:term "," rhsT:term "," ih:term ")" : tactic =>
  `(tactic| (
    intro hd hno hs
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change NoOpaqueInDh $e at hno; rw [$nL:term] at hno
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    rw [hp, $gL1:term, $gL0:term]; dsimp only [node]
    change $rhsT = mapRandIdx _ $rhsT
    have h1 := $ih hd hno hs; unfold shiftTerm at h1; rw [$mL:term, h1]; try rfl))

local macro "sh_cong2" "(" x:term "," e:term "," mT:term "," mL:term "," dL:term "," nL:term "," sL:term "," gL1:term "," gL0:term "," rhsT:term "," ih1:term "," ih2:term ")" : tactic =>
  `(tactic| (
    intro hd hno hs
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change NoOpaqueInDh $e at hno; rw [$nL:term] at hno
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    rw [hp, $gL1:term, $gL0:term]; dsimp only [node]
    change $rhsT = mapRandIdx _ $rhsT
    have h1 := $ih1 hd.1 hno.1 hs.1; have h2 := $ih2 hd.2 hno.2 hs.2
    unfold shiftTerm at h1 h2; rw [$mL:term, h1, h2]; try rfl))

local macro "sh_kem2" "(" mL:term "," dL:term "," nL:term "," sL:term "," gL:term "," ty:term "," hgam:term ")" : tactic =>
  `(tactic| (
    intro x ih1 ih2 hd hno hs
    rw [$dL:term, $nL:term, $sL:term] at *
    have he : (gamma' _ _ _ (shiftTerm _ _ x.entropy)).bytes =
        (gamma' _ _ _ x.entropy).bytes := $hgam hd.2 hs.2
    unfold shiftTerm at he ih1 ih2 ⊢
    rw [$mL:term, $gL:term, $gL:term]; dsimp only; rw [he]; split
    · dsimp only [node]
      change ({ pk := _, entropy := _ } : $ty).pack = _
      rw [$mL:term, ih1 hd.1 hno.1 hs.1, ih2 hd.2 hno.2 hs.2]
    · exact (mapRandIdx_litOf _ []).symm))

/-- Exact `shape` commutation under `shiftTerm L₀ Δ` (holds identically even when `dh` flips). -/
theorem gamma'_shape_shiftTerm
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hs : ShiftSafe interp ks g0 t) :
    (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape =
      shiftTerm L₀ Δ (gamma' interp (bridgeSem interp ks) g0 t).shape := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  have hgam : ∀ {u}, DhNormalized u → ShiftSafe interp ks g0 u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u :=
    fun hdu hsu => gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu
  refine composedBytes_ind
    (P := fun u => DhNormalized u → NoOpaqueInDh u → ShiftSafe interp ks g0 u →
      (gamma' interp SN gN (shiftTerm L₀ Δ u)).shape =
        shiftTerm L₀ Δ (gamma' interp S0 g0 u).shape)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hd hno hs
  -- 1. Random
  · intro x _ _ _
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_rand, gamma'_randTerm, gamma'_rand]
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte]; exact (mapRandIdx_litOf (shiftIdx L₀ Δ) []).symm
    · simp only [h0, ↓reduceIte, node]; exact (mapRandIdx_rand (shiftIdx L₀ Δ) x).symm
  -- 2. Literal
  · intro x _ _ _
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_lit, gamma'_lit, gamma'_lit]; dsimp only [node]
    exact (mapRandIdx_lit (shiftIdx L₀ Δ) x).symm
  -- 3-4. Concat / DhPk
  · intro x ih1 ih2
    sh_cong2(x, concat x.lhs x.rhs, mapRandIdx_concat (shiftIdx L₀ Δ) x.lhs x.rhs, mapRandIdx_concat,
      dhNormalized_concat, noOpaqueInDh_concat, shiftSafe_concat, gamma'_concat_eq, gamma'_concat,
      concat _ _, ih1, ih2)
  · intro x ih
    sh_cong1(x, dhPk x.sk, mapRandIdx_dhPk (shiftIdx L₀ Δ) x.sk, mapRandIdx_dhPk,
      dhNormalized_dhPk, noOpaqueInDh_dhPk, shiftSafe_dhPk, gamma'_dhPk_eq, gamma'_dhPk, dhPk _, ih)
  -- 5. Dh
  · intro x ih1 ih2 hd hno hs
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno
    rw [shiftSafe_dh_pack] at hs
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      have hnone_sh := gamma'_shape_view?_dhPk_none interp S0 g0 hv
      have hnone_s : (mapRandIdx (shiftIdx L₀ Δ) x.pk).view? DY.DiffieHellman.DhPk.SubF = none := by
        rw [mapRandIdx_view?_dhPk, hv]; rfl
      have hnone_shs :
          (mapRandIdx (shiftIdx L₀ Δ) (gamma' interp S0 g0 x.pk).shape).view?
            DY.DiffieHellman.DhPk.SubF = none := by
        rw [mapRandIdx_view?_dhPk, hnone_sh]; rfl
      have hp : shiftTerm L₀ Δ x.pack =
          ({ pk := shiftTerm L₀ Δ x.pk, sk := shiftTerm L₀ Δ x.sk } :
            DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
        change mapRandIdx (shiftIdx L₀ Δ) x.pack = _
        rw [mapRandIdx_dh_pack]; simp only [dh, hnone_s]; rfl
      rw [hp, gamma'_dh, gamma'_dh]; dsimp only [node]
      change ({ pk := _, sk := _ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack =
        mapRandIdx (shiftIdx L₀ Δ) _
      rw [mapRandIdx_dh_pack]; simp only [dh, hnone_shs]
      have h1 := ih1 hd.2.1 hno.2.1 hs.1; have h2 := ih2 hd.2.2 hno.2.2 hs.2
      unfold shiftTerm at h1 h2 ⊢; rw [h1, h2]
    | some p =>
      have hpk_eq := eq_dhPk_of_view hv
      obtain ⟨hta, htsk⟩ := hno.1 p.sk hpk_eq
      have htx : Transparent x.pack :=
        transparent_dh_pack.mpr ⟨hpk_eq ▸ transparent_dhPk.mpr hta, htsk⟩
      have htx' : Transparent (shiftTerm L₀ Δ x.pack) := transparent_mapRandIdx (shiftIdx L₀ Δ) htx
      rw [gamma'_shape_of_transparent interp SN gN htx',
        gamma'_shape_of_transparent interp S0 g0 htx]
  -- 6. KdfExtract
  · intro x ih1 ih2
    sh_cong2(x, kdfExtract x.salt x.ikm, mapRandIdx_kdf (shiftIdx L₀ Δ) x.salt x.ikm, mapRandIdx_kdf,
      dhNormalized_kdf, noOpaqueInDh_kdf, shiftSafe_kdf, gamma'_kdf_eq, gamma'_kdf, kdfExtract _ _, ih1, ih2)
  -- 7. SymEnc
  · intro x ih1 ih2 ih3 hd hno hs
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, dhNormalized_sym] at hd
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, noOpaqueInDh_sym] at hno
    rw [show x.pack = symEnc x.key x.iv x.msg from rfl, shiftSafe_sym] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_sym (shiftIdx L₀ Δ) x.key x.iv x.msg
    rw [hp, gamma'_sym_eq, gamma'_sym]; dsimp only [node]
    change symEnc _ _ _ = mapRandIdx (shiftIdx L₀ Δ) (symEnc _ _ _)
    have h1 := ih1 hd.1 hno.1 hs.1; have h2 := ih2 hd.2.1 hno.2.1 hs.2.1
    have h3 := ih3 hd.2.2 hno.2.2 hs.2.2
    unfold shiftTerm at h1 h2 h3; rw [mapRandIdx_sym, h1, h2, h3]
  -- 8-9. Trunc8 / X25519 Variant
  · intro x ih
    sh_cong1(x, trunc8 x.input, mapRandIdx_trunc (shiftIdx L₀ Δ) x.input, mapRandIdx_trunc,
      dhNormalized_trunc, noOpaqueInDh_trunc, shiftSafe_trunc, gamma'_trunc_eq, gamma'_trunc, trunc8 _, ih)
  · intro x ih
    sh_cong1(x, x.pack, mapRandIdx_var (shiftIdx L₀ Δ) x, mapRandIdx_var,
      dhNormalized_var, noOpaqueInDh_var, shiftSafe_var, gamma'_var, gamma'_var,
      ({ x with key := _ } : DY.X25519.Variant.SubF DY.Bytes).pack, ih)
  -- 10. PQKem Pk
  · intro x _ hd _ hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_kemPk _ x.sk
    exact shape_shift_of_opaque (by unfold gamma; rw [hp, gamma'_kemPk_eq]; rfl)
      (by unfold gamma; rw [gamma'_kemPk]; rfl) (hgam hd hs)
  -- 11-12. PQKem Encap / SharedSecret
  · sh_kem2(mapRandIdx_kemEncap, dhNormalized_kemEncap, noOpaqueInDh_kemEncap, shiftSafe_kemEncap,
      gamma'_kemEncap, DY.PQKem.Encap.SubF DY.Bytes, hgam)
  · sh_kem2(mapRandIdx_kemSS, dhNormalized_kemSS, noOpaqueInDh_kemSS, shiftSafe_kemSS,
      gamma'_kemSS, DY.PQKem.SharedSecret.SubF DY.Bytes, hgam)
  -- 13. PQKem RejKey
  · intro x ih1 ih2 hd hno hs
    rw [dhNormalized_kemRej, noOpaqueInDh_kemRej, shiftSafe_kemRej] at *
    unfold shiftTerm at ih1 ih2 ⊢
    rw [mapRandIdx_kemRej, gamma'_kemRej, gamma'_kemRej]; dsimp only [node]
    change ({ sk := _, cipher := _ } : DY.PQKem.RejKey.SubF DY.Bytes).pack = _
    rw [mapRandIdx_kemRej, ih2 hd.2 hno.2 hs.2]
    rcases hs.1 with hxsk | ⟨hs_sk, _⟩
    · rw [hxsk, mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀),
        gamma'_randTerm, gamma'_randTerm]
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node]
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
    · rw [ih1 hd.1 hno.1 hs_sk]
  -- 14-23: Opaque (vk, sign, 7 spqr*) + TrWire
  rotate_right 1
  -- 23. TrWire
  · intro x ih1 ih2 ih3 hd hno hs
    have hd_all := hd
    rw [dhNormalized_trWire] at hd; rw [noOpaqueInDh_trWire] at hno; rw [shiftSafe_trWire] at hs
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_trWire _ x
    rw [hp, gamma'_trWire, gamma'_trWire]; dsimp only [node]
    rw [← hp, shiftGhost_addr_shiftTerm ks L₀ Δ g0 hd_all]
    change ({ x with senderRatchetKey := _, ciphertext := _, pqRatchet := _,
                     encodingVariation := _ } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack =
      mapRandIdx (shiftIdx L₀ Δ) _
    have h1 := ih1 hd.1 hno.1 hs.1; have h2 := ih2 hd.2.1 hno.2.1 hs.2.1
    have h3 := ih3 hd.2.2 hno.2.2 hs.2.2
    unfold shiftTerm at h1 h2 h3; rw [mapRandIdx_trWire, h1, h2, h3]
  -- 14-22: All remaining 9 opaque constructors (vk, sign, 7 spqr*)
  all_goals
    intro x; intros
    rename_i hd _ hs
    refine shape_shift_of_opaque ?_ ?_ (hgam hd hs)
    · unfold shiftTerm gamma
      first | (rw [show x.pack = vk x.sk from rfl, mapRandIdx_vk, gamma'_vk_eq]; rfl)
            | (rw [mapRandIdx_sign, gamma'_sign_eq]; rfl)
            | (rw [mapRandIdx_spqrInit, gamma'_spqrInit]; rfl)
            | (rw [mapRandIdx_spqrSendSt, gamma'_spqrSendSt]; rfl)
            | (rw [mapRandIdx_spqrSendKey, gamma'_spqrSendKey]; rfl)
            | (rw [mapRandIdx_spqrSendMsg, gamma'_spqrSendMsg]; rfl)
            | (rw [mapRandIdx_spqrRecvSt, gamma'_spqrRecvSt]; rfl)
            | (rw [mapRandIdx_spqrRecvKey, gamma'_spqrRecvKey]; rfl)
            | (rw [mapRandIdx_spqrChainKey, gamma'_spqrChainKey]; rfl)
    · unfold gamma
      first | rw [gamma'_vk] | rw [gamma'_sign] | rw [gamma'_spqrInit] | rw [gamma'_spqrSendSt]
            | rw [gamma'_spqrSendKey] | rw [gamma'_spqrSendMsg] | rw [gamma'_spqrRecvSt]
            | rw [gamma'_spqrRecvKey] | rw [gamma'_spqrChainKey]
      rfl

/-! ## 4. Exact `memo` Decomposition Under `+Δ` Shift -/

/-- Specification for `NoDhFlipCore`: no `Dh.SubF { pk := dhPk a, sk := b }` subterm flips its
canonical `≤` order under `shiftTerm L₀ Δ`. -/
@[expose] def noDhFlipSpec (L₀ Δ : Nat) : ComposedPredSpec where
  onDh x rec :=
    (∀ a, x.pk = dhPk a → shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ a) ∧
    rec x.pk ∧ rec x.sk

/-- No `Dh.SubF` subterm `{ pk := dhPk a, sk := b }` of `t` flips its canonical `≤` order under
`shiftTerm L₀ Δ`. -/
@[expose] def NoDhFlipCore (L₀ Δ : Nat) (t : DY.Bytes) : Prop :=
  composedPred (noDhFlipSpec L₀ Δ) t

/-- The 3-way decomposition predicate for a shifted memo entry `z` of `t`. -/
@[expose] def MemoShiftMem (interp : ExternInterpretation) (ks : KeygenSetup) (L₀ Δ : Nat)
    (g0 : Ghost) (t : DY.Bytes) (z : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
    z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
    DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
  z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
  (∃ b ∈ dhSkSubterms t,
    z = (dhPk (shiftTerm L₀ Δ b), dhPk (shiftTerm L₀ Δ b),
         pubBytes interp (gamma interp (bridgeSem interp ks) g0 b)) ∧
    DhNormalized b ∧ Transparent b ∧ ShiftSafe interp ks g0 b)

/-- Strengthened 3-way decomposition also certifying `¬ NoDhFlipCore L₀ Δ t` on the `(M3)` flip
branch, yielding both `gamma'_memo_shiftTerm` and the M3-free `NoDhFlip` variant from one proof. -/
@[expose] def MemoShiftMemStrict (interp : ExternInterpretation) (ks : KeygenSetup) (L₀ Δ : Nat)
    (g0 : Ghost) (t : DY.Bytes) (z : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
    z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
    DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
  z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
  (¬ NoDhFlipCore L₀ Δ t ∧
    ∃ b ∈ dhSkSubterms t,
      z = (dhPk (shiftTerm L₀ Δ b), dhPk (shiftTerm L₀ Δ b),
           pubBytes interp (gamma interp (bridgeSem interp ks) g0 b)) ∧
      DhNormalized b ∧ Transparent b ∧ ShiftSafe interp ks g0 b)

section MemoHelpers

variable {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}

private theorem gamma'_memo_rand16 (hL0 : 18 ≤ L₀) {z : DY.Bytes × DY.Bytes × HwBytes}
    (hz : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
      (shiftTerm L₀ Δ (randTerm 16 64))).memo) :
    z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) := by
  rw [shiftTerm_rand64_lt (by omega : 16 < L₀), gamma'_randTerm] at hz
  simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, List.flatMap_nil,
    List.mem_singleton] at hz
  rw [hz, shiftGhost_16 ks g0 hL0]

private theorem memoShiftMemStrict_mono {u t : DY.Bytes} {z : DY.Bytes × DY.Bytes × HwBytes}
    (hm : ∀ y ∈ (gamma' interp (bridgeSem interp ks) g0 u).memo,
      y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo)
    (hd : ∀ b ∈ dhSkSubterms u, b ∈ dhSkSubterms t)
    (hfl : NoDhFlipCore L₀ Δ t → NoDhFlipCore L₀ Δ u)
    (h : MemoShiftMemStrict interp ks L₀ Δ g0 u z) :
    MemoShiftMemStrict interp ks L₀ Δ g0 t z := by
  rcases h with ⟨y, hy, hzy, h1, h2⟩ | h16 | ⟨hnf, b, hb, h3⟩
  · exact Or.inl ⟨y, hm y hy, hzy, h1, h2⟩
  · exact Or.inr (Or.inl h16)
  · exact Or.inr (Or.inr ⟨mt hfl hnf, b, hd b hb, h3⟩)

private theorem memoShiftMemStrict_head {u : DY.Bytes}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64) (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hdu : DhNormalized u) (hnou : NoOpaqueInDh u) (hsu : ShiftSafe interp ks g0 u)
    (hmem : (u, (gamma' interp (bridgeSem interp ks) g0 u).shape,
      (gamma' interp (bridgeSem interp ks) g0 u).bytes) ∈
      (gamma' interp (bridgeSem interp ks) g0 u).memo) :
    MemoShiftMemStrict interp ks L₀ Δ g0 u
      (shiftTerm L₀ Δ u,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u)).shape,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u)).bytes) := by
  refine Or.inl ⟨(u, (gamma' interp (bridgeSem interp ks) g0 u).shape,
    (gamma' interp (bridgeSem interp ks) g0 u).bytes), hmem, ?_,
    hdu, dhNormalized_gamma'_shape interp (bridgeSem interp ks) g0 hdu hnou⟩
  rw [gamma'_shape_shiftTerm hLaws hL0 h11 h16 h17 hdu hnou hsu]
  exact Prod.ext rfl (Prod.ext rfl (gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu))

private theorem memoShiftMemStrict_list {t : DY.Bytes} {cs : List DY.Bytes}
    {z : DY.Bytes × DY.Bytes × HwBytes}
    (hz : z ∈ cs.flatMap fun c =>
      (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ c)).memo)
    (hm0 : ∀ c ∈ cs, ∀ y ∈ (gamma' interp (bridgeSem interp ks) g0 c).memo,
      y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo)
    (hdsk : ∀ c ∈ cs, ∀ b ∈ dhSkSubterms c, b ∈ dhSkSubterms t)
    (hfl : ∀ c ∈ cs, NoDhFlipCore L₀ Δ t → NoDhFlipCore L₀ Δ c)
    (hih : ∀ c ∈ cs, z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (shiftTerm L₀ Δ c)).memo →
      MemoShiftMemStrict interp ks L₀ Δ g0 c z) :
    MemoShiftMemStrict interp ks L₀ Δ g0 t z := by
  obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp hz
  exact memoShiftMemStrict_mono (hm0 c hc) (hdsk c hc) (hfl c hc) (hih c hc hzc)

private theorem memoShiftMemStrict_node {t : DY.Bytes} {cs : List DY.Bytes}
    {z : DY.Bytes × DY.Bytes × HwBytes}
    (hz : z = (shiftTerm L₀ Δ t,
               (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape,
               (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).bytes) ∨
          z ∈ cs.flatMap fun c =>
            (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ c)).memo)
    (hhead_mem : (t, (gamma' interp (bridgeSem interp ks) g0 t).shape,
                  (gamma' interp (bridgeSem interp ks) g0 t).bytes) ∈
      (gamma' interp (bridgeSem interp ks) g0 t).memo)
    (hh : (t, (gamma' interp (bridgeSem interp ks) g0 t).shape,
           (gamma' interp (bridgeSem interp ks) g0 t).bytes) ∈
        (gamma' interp (bridgeSem interp ks) g0 t).memo →
      MemoShiftMemStrict interp ks L₀ Δ g0 t (shiftTerm L₀ Δ t,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).bytes))
    (hm0 : ∀ c ∈ cs, ∀ y ∈ (gamma' interp (bridgeSem interp ks) g0 c).memo,
      y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo)
    (hdsk : ∀ c ∈ cs, ∀ b ∈ dhSkSubterms c, b ∈ dhSkSubterms t)
    (hfl : ∀ c ∈ cs, NoDhFlipCore L₀ Δ t → NoDhFlipCore L₀ Δ c)
    (hih : ∀ c ∈ cs, z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (shiftTerm L₀ Δ c)).memo →
      MemoShiftMemStrict interp ks L₀ Δ g0 c z) :
    MemoShiftMemStrict interp ks L₀ Δ g0 t z :=
  hz.elim (fun h => h ▸ hh hhead_mem) (fun h => memoShiftMemStrict_list h hm0 hdsk hfl hih)

end MemoHelpers

local macro "m_node1_core" "(" x:term "," e:term "," a:term "," mT:term "," gL1:term "," gL0:term "," dL:term "," nL:term ","
    sL:term "," rL:term "," dskT:term "," recT:term "," hhead:term "," ih:term ")" : tactic =>
  `(tactic| (
    intro hd hno hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change NoOpaqueInDh $e at hno; rw [$nL:term] at hno
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    change NoRand11_17 $e at hn11; rw [$rL:term] at hn11
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    exact memoShiftMemStrict_node (cs := [$a])
      (by rw [hp, $gL1:term] at hz ⊢; simpa [shiftTerm, node] using hz)
      (by rw [$gL0:term]; simp [node]) ($hhead hd_all hno_all hs_all)
      (fun c hc y hy => by rw [$gL0:term]; simp only [List.mem_singleton] at hc; subst hc; simp [node, hy])
      (fun c hc b hb => by have hk : dhSkSubterms ($x).pack = _ := $dskT; simp only [List.mem_singleton] at hc; subst hc; simp [hk, hb])
      (fun c hc h => by simp only [List.mem_singleton] at hc; subst hc; exact ($recT).mp h)
      (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact ($ih).1 hd hno hs hn11 z)))

local macro "m_node2_case" "(" x:term "," e:term "," a:term "," b:term "," mT:term "," gL1:term "," gL0:term "," dL:term ","
    nL:term "," sL:term "," rL:term "," dskT:term "," recT:term "," hhead:term "," ih1:term "," ih2:term ")" : tactic =>
  `(tactic| (
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change NoOpaqueInDh $e at hno; rw [$nL:term] at hno
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    change NoRand11_17 $e at hn11; rw [$rL:term] at hn11
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    exact memoShiftMemStrict_node (cs := [$a, $b])
      (by rw [hp, $gL1:term] at hz ⊢; simpa [shiftTerm, node] using hz)
      (by rw [$gL0:term]; simp [node]) ($hhead hd_all hno_all hs_all)
      (fun c hc y hy => by rw [$gL0:term]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c <;> (subst h_c; simp [node, hy]))
      (fun c hc b' hb => by have hk : dhSkSubterms ($x).pack = _ := $dskT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c <;> (subst h_c; simp [hk, hb]))
      (fun c hc h => by have hr := ($recT).mp h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c; (subst h_c; exact hr.1); (subst h_c; exact hr.2))
      (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c; (subst h_c; exact ($ih1).1 hd.1 hno.1 hs.1 hn11.1 z); (subst h_c; exact ($ih2).1 hd.2 hno.2 hs.2 hn11.2 z))))

local macro "m_node3_case" "(" x:term "," e:term "," a:term "," b:term "," c':term "," mT:term "," gL1:term "," gL0:term ","
    dL:term "," nL:term "," sL:term "," rL:term "," dskT:term "," recT:term "," hhead:term ","
    ih1:term "," ih2:term "," ih3:term ")" : tactic =>
  `(tactic| (
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized $e at hd; rw [$dL:term] at hd
    change NoOpaqueInDh $e at hno; rw [$nL:term] at hno
    change ShiftSafe _ _ _ $e at hs; rw [$sL:term] at hs
    change NoRand11_17 $e at hn11; rw [$rL:term] at hn11
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    exact memoShiftMemStrict_node (cs := [$a, $b, $c'])
      (by rw [hp, $gL1:term] at hz ⊢; simpa [shiftTerm, node] using hz)
      (by rw [$gL0:term]; simp [node]) ($hhead hd_all hno_all hs_all)
      (fun c hc y hy => by rw [$gL0:term]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c | h_c <;> (subst h_c; simp [node, hy]))
      (fun c hc b' hb => by have hk : dhSkSubterms ($x).pack = _ := $dskT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c | h_c <;> (subst h_c; simp [hk, hb]))
      (fun c hc h => by have hr := ($recT).mp h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c | h_c; (subst h_c; exact hr.1); (subst h_c; exact hr.2.1); (subst h_c; exact hr.2.2))
      (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c | h_c; (subst h_c; exact ($ih1).1 hd.1 hno.1 hs.1 hn11.1 z); (subst h_c; exact ($ih2).1 hd.2.1 hno.2.1 hs.2.1 hn11.2.1 z); (subst h_c; exact ($ih3).1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z))))

local macro "m_op2_case" "(" x:term "," a:term "," b:term "," mT:term "," gL:term "," dL:term "," nL:term ","
    sL:term "," rL:term "," dskT:term "," recT:term "," ih1:term "," ih2:term ")" : tactic =>
  `(tactic| (
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [$dL:term, $nL:term, $sL:term, $rL:term] at *
    have hp : shiftTerm _ _ ($x).pack = _ := $mT
    exact memoShiftMemStrict_list (cs := [$a, $b])
      (by rw [hp, $gL:term] at hz; simpa [shiftTerm, spqrKeyNode, opaqueNode] using hz)
      (fun c hc y hy => by rw [$gL:term]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c <;> (subst h_c; simp [spqrKeyNode, opaqueNode, hy]))
      (fun c hc b' hb => by have hk : dhSkSubterms ($x).pack = _ := $dskT; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c <;> (subst h_c; simp [hk, hb]))
      (fun c hc h => by have hr := ($recT).mp h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c; (subst h_c; exact hr.1); (subst h_c; exact hr.2))
      (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c; (subst h_c; exact ($ih1).1 hd.1 hno.1 hs.1 hn11.1 z); (subst h_c; exact ($ih2).1 hd.2 hno.2 hs.2 hn11.2 z))))

local macro "m_kem2_case" "(" x:term "," interp:term "," ks:term "," L0:term "," D:term "," g0:term ","
    SN:term "," gN:term "," mT:term "," gL:term "," dL:term "," nL:term "," sL:term ","
    rL:term "," dskL:term "," recL:term "," sfl:term "," hgam:term "," hhead:term "," ih1:term ","
    ih2:term ")" : tactic =>
  `(tactic| (
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [$dL:term] at hd; rw [$nL:term] at hno; rw [$sL:term] at hs; rw [$rL:term] at hn11
    have hp : shiftTerm $L0 $D ($x).pack = _ := $mT
    have he : (gamma' $interp $SN $gN (mapRandIdx (shiftIdx $L0 $D) ($x).entropy)).bytes =
        (gamma' $interp (bridgeSem $interp $ks) $g0 ($x).entropy).bytes := $hgam hd.2 hs.2
    have hih : ∀ c ∈ [($x).pk, ($x).entropy],
        z ∈ (gamma' $interp $SN $gN (shiftTerm $L0 $D c)).memo →
          MemoShiftMemStrict $interp $ks $L0 $D $g0 c z := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h_c | h_c
      · subst h_c; exact ($ih1).1 hd.1 hno.1 hs.1 hn11.1 z
      · subst h_c; exact ($ih2).1 hd.2 hno.2 hs.2 hn11.2 z
    have hdsk : ∀ c ∈ [($x).pk, ($x).entropy], ∀ b ∈ dhSkSubterms c, b ∈ dhSkSubterms ($x).pack := by
      intro c hc b hb; have hk := $dskL $x; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h_c | h_c <;> (subst h_c; simp [hk, hb])
    have hfl : ∀ c ∈ [($x).pk, ($x).entropy],
        NoDhFlipCore $L0 $D ($x).pack → NoDhFlipCore $L0 $D c := by
      intro c hc h; have hr := ($recL $sfl $x).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h_c | h_c
      · subst h_c; exact hr.1
      · subst h_c; exact hr.2
    by_cases hlen : (gamma' $interp (bridgeSem $interp $ks) $g0 ($x).entropy).bytes.length = 32
    · exact memoShiftMemStrict_node (cs := [($x).pk, ($x).entropy])
        (by rw [hp, $gL:term] at hz ⊢; dsimp only at hz ⊢; rw [he] at hz ⊢; simpa [shiftTerm, hlen, node] using hz)
        (by rw [$gL:term]; dsimp only; simp [hlen, node]) ($hhead hd_all hno_all hs_all)
        (fun c hc y hy => by rw [$gL:term]; dsimp only; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c <;> (subst h_c; simp [hlen, node, hy]))
        hdsk hfl hih
    · exact memoShiftMemStrict_list (cs := [($x).pk, ($x).entropy])
        (by rw [hp, $gL:term] at hz; dsimp only at hz; rw [he] at hz; simpa [shiftTerm, hlen, opaqueNode] using hz)
        (fun c hc y hy => by rw [$gL:term]; dsimp only; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h_c | h_c <;> (subst h_c; simp [hlen, opaqueNode, hy]))
        hdsk hfl hih))

private theorem gamma'_memo_shiftTerm_aux
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64) (t : DY.Bytes) :
    (DhNormalized t → NoOpaqueInDh t → ShiftSafe interp ks g0 t → NoRand11_17 t →
      ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
        MemoShiftMemStrict interp ks L₀ Δ g0 t z) ∧
    (∀ a, t = dhPk a →
      DhNormalized a → NoOpaqueInDh a → ShiftSafe interp ks g0 a → NoRand11_17 a →
      ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo,
        MemoShiftMemStrict interp ks L₀ Δ g0 a z) := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  let sfl := (noDhFlipSpec L₀ Δ).toComposedRecSpec
  have hgam : ∀ {u}, DhNormalized u → ShiftSafe interp ks g0 u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u :=
    fun hdu hsu => gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu
  have hhead := fun {u} hdu hnou hsu hmem =>
    memoShiftMemStrict_head (ks := ks) (Δ := Δ) (u := u) hLaws hL0 h11 h16 h17 hdu hnou hsu hmem
  refine composedBytes_ind
    (P := fun u =>
      (DhNormalized u → NoOpaqueInDh u → ShiftSafe interp ks g0 u → NoRand11_17 u →
        ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ u)).memo,
          MemoShiftMemStrict interp ks L₀ Δ g0 u z) ∧
      (∀ a, u = dhPk a →
        DhNormalized a → NoOpaqueInDh a → ShiftSafe interp ks g0 a → NoRand11_17 a →
        ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ a)).memo,
          MemoShiftMemStrict interp ks L₀ Δ g0 a z))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1. Random
  · intro x
    refine ⟨fun hd hno hs _ z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hp : shiftTerm L₀ Δ x.pack = randTerm (shiftIdx L₀ Δ x.timestamp) x.size :=
      mapRandIdx_rand _ x
    rw [hp, gamma'_randTerm] at hz
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte, List.not_mem_nil] at hz
    · simp only [h0, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hz; subst hz
      have h1 := hhead hd hno hs (by
        rw [gamma'_rand]; simp only [h0, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton])
      rw [hp, gamma'_randTerm] at h1; simp only [h0, ↓reduceIte, node] at h1; exact h1
  -- 2. Literal
  · intro x
    refine ⟨fun hd hno hs _ z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hp : shiftTerm L₀ Δ x.pack = x.pack := mapRandIdx_lit _ x
    rw [hp, gamma'_lit] at hz; simp only [node, List.flatMap_nil, List.mem_singleton] at hz
    subst hz
    have h1 := hhead hd hno hs (by
      rw [gamma'_lit]; simp only [node, List.flatMap_nil, List.mem_singleton])
    rw [hp, gamma'_lit] at h1; exact h1
  -- 3. Concat
  · intro x ih1 ih2
    m_node2_case(x, concat x.lhs x.rhs, x.lhs, x.rhs, mapRandIdx_concat (shiftIdx L₀ Δ) x.lhs x.rhs,
      gamma'_concat_eq, gamma'_concat, dhNormalized_concat, noOpaqueInDh_concat, shiftSafe_concat,
      noRand11_17_concat, dhSkSubterms_concat x.lhs x.rhs, composedRec_concat sfl x.lhs x.rhs,
      hhead, ih1, ih2)
  -- 4. DhPk
  · intro x ih
    refine ⟨?_, fun a ha hda hnoa hsa hn11a z hz => ?_⟩
    · m_node1_core(x, dhPk x.sk, x.sk, mapRandIdx_dhPk (shiftIdx L₀ Δ) x.sk,
        gamma'_dhPk_eq, gamma'_dhPk, dhNormalized_dhPk, noOpaqueInDh_dhPk, shiftSafe_dhPk,
        noRand11_17_dhPk, dhSkSubterms_dhPk x.sk, composedRec_dhPk sfl x.sk, hhead, ih)
    · have heq : x.sk = a := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp ha)
      subst heq; exact ih.1 hda hnoa hsa hn11a z hz
  -- 5. Dh
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno
    rw [shiftSafe_dh_pack] at hs; rw [noRand11_17_dh_pack] at hn11
    have hfl_pk : NoDhFlipCore L₀ Δ x.pack → NoDhFlipCore L₀ Δ x.pk :=
      fun h => ((composedRec_dh_pack sfl x).mp h).2.1
    have hfl_sk : NoDhFlipCore L₀ Δ x.pack → NoDhFlipCore L₀ Δ x.sk :=
      fun h => ((composedRec_dh_pack sfl x).mp h).2.2
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.sk).memo :=
      fun y => by rw [gamma'_dh]; simp [node]
    have hpack : shiftTerm L₀ Δ x.pack = dh (shiftTerm L₀ Δ x.pk) (shiftTerm L₀ Δ x.sk) :=
      mapRandIdx_dh_pack _ x
    have hdsk_eq := dhSkSubterms_dh_pack x
    have hnoflip : ∀ (hp : shiftTerm L₀ Δ x.pack =
        ({ pk := shiftTerm L₀ Δ x.pk, sk := shiftTerm L₀ Δ x.sk } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack),
        (∀ b ∈ dhSkSubterms x.pk, b ∈ dhSkSubterms x.pack) →
        (∀ b ∈ dhSkSubterms x.sk, b ∈ dhSkSubterms x.pack) →
        MemoShiftMemStrict interp ks L₀ Δ g0 x.pack z := by
      intro hp hpk_sub hsk_sub
      rw [hp, gamma'_dh] at hz
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.mem_append] at hz
      rcases hz with rfl | hz1 | hz2
      · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
        rw [hp, gamma'_dh] at h1; exact h1
      · exact memoShiftMemStrict_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
          hpk_sub hfl_pk (ih1.1 hd.2.1 hno.2.1 hs.1 hn11.1 z hz1)
      · exact memoShiftMemStrict_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
          hsk_sub hfl_sk (ih2.1 hd.2.2 hno.2.2 hs.2 hn11.2 z hz2)
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      have hnone_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF = none := by
        unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
      exact hnoflip (by rw [hpack]; simp only [dh, hnone_s])
        (fun b hb => by rw [hdsk_eq, hv]; simp [hb])
        (fun b hb => by rw [hdsk_eq, hv]; simp [hb])
    | some p =>
      have hpk_eq := eq_dhPk_of_view hv
      have hview_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF =
          some { sk := shiftTerm L₀ Δ p.sk } := by
        unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
      obtain ⟨_, htsk⟩ := hno.1 p.sk hpk_eq
      by_cases hle : shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ p.sk
      · refine hnoflip ?_ (fun b hb => by rw [hdsk_eq, hv]; simp [hb])
          (fun b hb => by rw [hdsk_eq, hv]; simp [hb])
        rw [hpack]; simp only [dh, hview_s, hle, ↓reduceIte]
        rw [hpk_eq, show shiftTerm L₀ Δ (dhPk p.sk) = dhPk (shiftTerm L₀ Δ p.sk) from
          mapRandIdx_dhPk _ _]; rfl
      · have hp : shiftTerm L₀ Δ x.pack =
            ({ pk := dhPk (shiftTerm L₀ Δ x.sk), sk := shiftTerm L₀ Δ p.sk } :
              DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
          rw [hpack]; simp only [dh, hview_s, hle, ↓reduceIte]; rfl
        rw [hp, gamma'_dh, gamma'_dhPk_eq] at hz
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
          List.mem_append] at hz
        rcases hz with rfl | (rfl | hz_sk) | hz_p
        · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
          rw [hp, gamma'_dh, gamma'_dhPk_eq] at h1; exact h1
        · refine Or.inr (Or.inr ⟨fun h => hle (((composedRec_dh_pack sfl x).mp h).1 p.sk hpk_eq),
            x.sk, by rw [hdsk_eq, hv]; simp, ?_, hd.2.2, htsk, hs.2⟩)
          have hsh_sk : (gamma' interp SN gN (shiftTerm L₀ Δ x.sk)).shape = shiftTerm L₀ Δ x.sk :=
            gamma'_shape_of_transparent interp SN gN (transparent_mapRandIdx (shiftIdx L₀ Δ) htsk)
          rw [hsh_sk,
            show (gamma' interp SN gN (shiftTerm L₀ Δ x.sk)).bytes = gamma interp S0 g0 x.sk from
              hgam hd.2.2 hs.2]
        · exact memoShiftMemStrict_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
            (fun b hb => by rw [hdsk_eq, hv]; simp [hb]) hfl_sk
            (ih2.1 hd.2.2 hno.2.2 hs.2 hn11.2 z hz_sk)
        · exact memoShiftMemStrict_mono
            (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl (by
              rw [hpk_eq, gamma'_dhPk_eq]; simp [S0, node, hy]))))
            (fun b hb => by rw [hdsk_eq, hv, hpk_eq, dhSkSubterms_dhPk]; simp [hb])
            (fun h => (composedRec_dhPk sfl p.sk).mp (hpk_eq ▸ hfl_pk h))
            (ih1.2 p.sk hpk_eq (dhNormalized_dhPk.mp (hpk_eq ▸ hd.2.1))
              (noOpaqueInDh_dhPk.mp (hpk_eq ▸ hno.2.1))
              (by have h1 := hs.1; rw [hpk_eq, shiftSafe_dhPk] at h1; exact h1)
              (noRand11_17_dhPk.mp (hpk_eq ▸ hn11.1)) z hz_p)
  -- 6-9. KdfExtract / SymEnc / Trunc8 / X25519 Variant
  · intro x ih1 ih2
    m_node2_case(x, kdfExtract x.salt x.ikm, x.salt, x.ikm, mapRandIdx_kdf (shiftIdx L₀ Δ) x.salt x.ikm,
      gamma'_kdf_eq, gamma'_kdf, dhNormalized_kdf, noOpaqueInDh_kdf, shiftSafe_kdf,
      noRand11_17_kdf, dhSkSubterms_kdf x.salt x.ikm, composedRec_kdf sfl x.salt x.ikm,
      hhead, ih1, ih2)
  · intro x ih1 ih2 ih3
    m_node3_case(x, symEnc x.key x.iv x.msg, x.key, x.iv, x.msg, mapRandIdx_sym (shiftIdx L₀ Δ) x.key x.iv x.msg,
      gamma'_sym_eq, gamma'_sym, dhNormalized_sym, noOpaqueInDh_sym, shiftSafe_sym,
      noRand11_17_sym, dhSkSubterms_sym x.key x.iv x.msg, composedRec_sym sfl x.key x.iv x.msg,
      hhead, ih1, ih2, ih3)
  · intro x ih
    refine ⟨?_, fun _ ha => False.elim (not_dhPk ha)⟩
    m_node1_core(x, trunc8 x.input, x.input, mapRandIdx_trunc (shiftIdx L₀ Δ) x.input,
      gamma'_trunc_eq, gamma'_trunc, dhNormalized_trunc, noOpaqueInDh_trunc, shiftSafe_trunc,
      noRand11_17_trunc, dhSkSubterms_trunc x.input, composedRec_trunc sfl x.input, hhead, ih)
  · intro x ih
    refine ⟨?_, fun _ ha => False.elim (not_dhPk ha)⟩
    m_node1_core(x, x.pack, x.key, mapRandIdx_var (shiftIdx L₀ Δ) x,
      gamma'_var, gamma'_var, dhNormalized_var, noOpaqueInDh_var, shiftSafe_var,
      noRand11_17_var, dhSkSubterms_var x, composedRec_var sfl x, hhead, ih)
  -- 10. PQKem Pk
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [show x.pack = kemPk x.sk from rfl, dhNormalized_kemPk] at hd
    rw [show x.pack = kemPk x.sk from rfl, noOpaqueInDh_kemPk] at hno
    rw [show x.pack = kemPk x.sk from rfl, shiftSafe_kemPk] at hs
    rw [show x.pack = kemPk x.sk from rfl, noRand11_17_kemPk] at hn11
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_kemPk _ x.sk
    rw [hp, gamma'_kemPk_eq] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
    rcases hs with hxsk | ⟨hs_sk, _⟩
    · exact Or.inr (Or.inl (gamma'_memo_rand16 hL0 (hxsk ▸ hz)))
    · exact memoShiftMemStrict_mono (fun y hy => by rw [gamma'_kemPk]; simp [opaqueNode, hy])
        (fun b hb => by rw [show x.pack = kemPk x.sk from rfl, dhSkSubterms_kemPk]; exact hb)
        (composedRec_kemPk sfl x.sk).mp (ih.1 hd hno hs_sk hn11 z hz)
  -- 11-12. PQKem Encap / SharedSecret
  · intro x ih1 ih2
    m_kem2_case(x, interp, ks, L₀, Δ, g0, SN, gN, mapRandIdx_kemEncap (shiftIdx L₀ Δ) x,
      gamma'_kemEncap, dhNormalized_kemEncap, noOpaqueInDh_kemEncap, shiftSafe_kemEncap,
      noRand11_17_kemEncap, dhSkSubterms_kemEncap, composedRec_kemEncap, sfl, hgam, hhead, ih1, ih2)
  · intro x ih1 ih2
    m_kem2_case(x, interp, ks, L₀, Δ, g0, SN, gN, mapRandIdx_kemSS (shiftIdx L₀ Δ) x,
      gamma'_kemSS, dhNormalized_kemSS, noOpaqueInDh_kemSS, shiftSafe_kemSS,
      noRand11_17_kemSS, dhSkSubterms_kemSS, composedRec_kemSS, sfl, hgam, hhead, ih1, ih2)
  -- 13. PQKem RejKey
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemRej] at hd; rw [noOpaqueInDh_kemRej] at hno
    rw [shiftSafe_kemRej] at hs; rw [noRand11_17_kemRej] at hn11
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_kemRej _ x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.sk).memo ∨ y ∈ (gamma' interp S0 g0 x.cipher).memo :=
      fun y => by rw [gamma'_kemRej]; simp [node]
    rw [hp, gamma'_kemRej] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hp, gamma'_kemRej] at h1; exact h1
    · rcases hs.1 with hxsk | ⟨hs_sk, _⟩
      · exact Or.inr (Or.inl (gamma'_memo_rand16 hL0 (hxsk ▸ hz1)))
      · exact memoShiftMemStrict_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
          (fun b hb => by rw [dhSkSubterms_kemRej x]; exact List.mem_append_left _ hb)
          (fun h => ((composedRec_kemRej sfl x).mp h).1) (ih1.1 hd.1 hno.1 hs_sk hn11.1 z hz1)
    · exact memoShiftMemStrict_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
        (fun b hb => by rw [dhSkSubterms_kemRej x]; exact List.mem_append_right _ hb)
        (fun h => ((composedRec_kemRej sfl x).mp h).2) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z hz2)
  -- 14. Signature Vk
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [show x.pack = vk x.sk from rfl, dhNormalized_vk] at hd
    rw [show x.pack = vk x.sk from rfl, noOpaqueInDh_vk] at hno
    rw [show x.pack = vk x.sk from rfl, shiftSafe_vk] at hs
    rw [show x.pack = vk x.sk from rfl, noRand11_17_vk] at hn11
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_vk _ x.sk
    rw [hp, gamma'_vk_eq] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
    exact memoShiftMemStrict_mono (fun y hy => by rw [gamma'_vk]; simp [opaqueNode, hy])
      (fun b hb => by rw [show x.pack = vk x.sk from rfl, dhSkSubterms_vk]; exact hb)
      (composedRec_vk sfl x.sk).mp (ih.1 hd hno hs hn11 z hz)
  -- 15. Signature Sign
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_sign, noOpaqueInDh_sign, shiftSafe_sign, noRand11_17_sign] at *
    have hs_n : ShiftSafe interp ks g0 x.nonce := by
      rcases hs.2.1 with h11x | h17x | ⟨hsn, _, _⟩
      · exfalso; rw [h11x, noRand11_17_randTerm] at hn11; exact hn11.2.1 ⟨Or.inl rfl, rfl⟩
      · exfalso; rw [h17x, noRand11_17_randTerm] at hn11; exact hn11.2.1 ⟨Or.inr rfl, rfl⟩
      · exact hsn
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_sign _ x
    exact memoShiftMemStrict_list (cs := [x.sk, x.nonce, x.msg])
      (by rw [hp, gamma'_sign_eq] at hz; simpa [shiftTerm, opaqueNode] using hz)
      (fun c hc y hy => by rw [gamma'_sign]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp [opaqueNode, hy])
      (fun c hc b hb => by rw [dhSkSubterms_sign x]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp [hb])
      (fun c hc h => by have hr := (composedRec_sign sfl x).mp h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl; exact hr.1; exact hr.2.1; exact hr.2.2)
      (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl; exact ih1.1 hd.1 hno.1 hs.1 hn11.1 z; exact ih2.1 hd.2.1 hno.2.1 hs_n hn11.2.1 z; exact ih3.1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z)
  -- 16-21: 6 binary SPQR constructors
  · intro x ih1 ih2
    m_op2_case(x, x.authKey, x.params, mapRandIdx_spqrInit (shiftIdx L₀ Δ) x, gamma'_spqrInit,
      dhNormalized_spqrInit, noOpaqueInDh_spqrInit, shiftSafe_spqrInit, noRand11_17_spqrInit,
      dhSkSubterms_spqrInit x, composedRec_spqrInit sfl x, ih1, ih2)
  · intro x ih1 ih2
    m_op2_case(x, x.st, x.coins, mapRandIdx_spqrSendSt (shiftIdx L₀ Δ) x, gamma'_spqrSendSt,
      dhNormalized_spqrSendSt, noOpaqueInDh_spqrSendSt, shiftSafe_spqrSendSt, noRand11_17_spqrSendSt,
      dhSkSubterms_spqrSendSt x, composedRec_spqrSendSt sfl x, ih1, ih2)
  · intro x ih1 ih2
    m_op2_case(x, x.st, x.coins, mapRandIdx_spqrSendKey (shiftIdx L₀ Δ) x, gamma'_spqrSendKey,
      dhNormalized_spqrSendKey, noOpaqueInDh_spqrSendKey, shiftSafe_spqrSendKey, noRand11_17_spqrSendKey,
      dhSkSubterms_spqrSendKey x, composedRec_spqrSendKey sfl x, ih1, ih2)
  · intro x ih1 ih2
    m_op2_case(x, x.st, x.coins, mapRandIdx_spqrSendMsg (shiftIdx L₀ Δ) x, gamma'_spqrSendMsg,
      dhNormalized_spqrSendMsg, noOpaqueInDh_spqrSendMsg, shiftSafe_spqrSendMsg, noRand11_17_spqrSendMsg,
      dhSkSubterms_spqrSendMsg x, composedRec_spqrSendMsg sfl x, ih1, ih2)
  · intro x ih1 ih2
    m_op2_case(x, x.st, x.msg, mapRandIdx_spqrRecvSt (shiftIdx L₀ Δ) x, gamma'_spqrRecvSt,
      dhNormalized_spqrRecvSt, noOpaqueInDh_spqrRecvSt, shiftSafe_spqrRecvSt, noRand11_17_spqrRecvSt,
      dhSkSubterms_spqrRecvSt x, composedRec_spqrRecvSt sfl x, ih1, ih2)
  · intro x ih1 ih2
    m_op2_case(x, x.st, x.msg, mapRandIdx_spqrRecvKey (shiftIdx L₀ Δ) x, gamma'_spqrRecvKey,
      dhNormalized_spqrRecvKey, noOpaqueInDh_spqrRecvKey, shiftSafe_spqrRecvKey, noRand11_17_spqrRecvKey,
      dhSkSubterms_spqrRecvKey x, composedRec_spqrRecvKey sfl x, ih1, ih2)
  -- 22. Spqr ChainKey
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_spqrChainKey, noOpaqueInDh_spqrChainKey, shiftSafe_spqrChainKey,
      noRand11_17_spqrChainKey] at *
    have hp : shiftTerm L₀ Δ x.pack = _ := mapRandIdx_spqrChainKey (shiftIdx L₀ Δ) x
    exact memoShiftMemStrict_list (cs := [x.authKey, x.params, x.idx])
      (by rw [hp, gamma'_spqrChainKey] at hz; simpa [shiftTerm, spqrKeyNode, opaqueNode] using hz)
      (fun c hc y hy => by rw [gamma'_spqrChainKey]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp [spqrKeyNode, opaqueNode, hy])
      (fun c hc b hb => by rw [dhSkSubterms_spqrChainKey x]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp [hb])
      (fun c hc h => by have hr := (composedRec_spqrChainKey sfl x).mp h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl; exact hr.1; exact hr.2.1; exact hr.2.2)
      (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl; exact ih1.1 hd.1 hno.1 hs.1 hn11.1 z; exact ih2.1 hd.2.1 hno.2.1 hs.2.1 hn11.2.1 z; exact ih3.1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z)
  -- 23. TrWire
  · intro x ih1 ih2 ih3
    m_node3_case(x, x.pack, x.senderRatchetKey, x.ciphertext, x.pqRatchet, mapRandIdx_trWire (shiftIdx L₀ Δ) x,
      gamma'_trWire, gamma'_trWire, dhNormalized_trWire, noOpaqueInDh_trWire, shiftSafe_trWire,
      noRand11_17_trWire, dhSkSubterms_trWire x, composedRec_trWire sfl x, hhead, ih1, ih2, ih3)

/-- Strengthened 3-way `memo` decomposition recording `¬ NoDhFlipCore L₀ Δ t` on the `(M3)` branch. -/
theorem gamma'_memo_shiftTerm_strict
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hs : ShiftSafe interp ks g0 t)
    (hn11 : NoRand11_17 t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      MemoShiftMemStrict interp ks L₀ Δ g0 t z :=
  (gamma'_memo_shiftTerm_aux hLaws hL0 h11 h16 h17 t).1 hd hno hs hn11

/-- Exact 3-way `memo` decomposition under `shiftTerm L₀ Δ` and `shiftGhost ks L₀ Δ g0`. -/
theorem gamma'_memo_shiftTerm
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hs : ShiftSafe interp ks g0 t)
    (hn11 : NoRand11_17 t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      MemoShiftMem interp ks L₀ Δ g0 t z :=
  fun z hz => (gamma'_memo_shiftTerm_strict hLaws hL0 h11 h16 h17 hd hno hs hn11 z hz).imp
    id (Or.imp id And.right)

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
