/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Core Properties of `projTerm`, `unprojTerm`, `projGhost`, and `gamma_projTerm`

Proves the fundamental properties of the `keygen → legacy` term projection:
1. Payload / tag-term length, `gamma`, and disjointness (`projTerm_ne_zeroPad`,
   `projTerm_concat_ne_tagTerm`);
2. Left-inverse recovery (`unprojTerm_projTerm` under `FillAllowed`) and global injectivity on safe
   depth-bounded terms (`projTerm_inj`);
3. Projected ghost address recovery (`projGhost_addr_projTerm`) and `GhostAndSemMatchSetup`;
4. Exact concretization preservation (`gamma_projTerm`) across all 23 constructors of the 12-theory
   composed term algebra.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup clamp clampByte ecKey gamma
   gamma' kyberKey litOf ofByteArray pubBytes randTerm)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup keygenCoinsLen keygenIkSec keygenLrKyberNonce
   keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenSpkNonce keygenSpkSec
   realKemDecap realKemPk realOpaqueSem realXeddsaSignSym setupRandomsAtN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (ExtractedBobPub KeygenCompatLegacy bridgeSem bridgeSem_spqr_eq_realOpaqueSem
   gamma'_patchInterpForKeygen kyber1024SkFromPkFast patchInterpForKeygen
   patchInterpForKeygen_pubBytes realKemPk_length setupRandomsAtN_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit (dh_pack_of_ord)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (ComposedPredSpec attackerKnows_concat attackerKnows_litOf composedBytes_ind composedPred
   composedRec_concat composedRec_dhPk composedRec_dh_pack composedRec_kdf composedRec_kemEncap
   composedRec_kemPk composedRec_kemRej composedRec_kemSS composedRec_lit composedRec_rand
   composedRec_sign composedRec_spqrChainKey composedRec_spqrInit composedRec_spqrRecvKey
   composedRec_spqrRecvSt composedRec_spqrSendKey composedRec_spqrSendMsg composedRec_spqrSendSt
   composedRec_sym composedRec_trWire composedRec_trunc composedRec_var composedRec_vk concat_inj
   gamma_concat gamma_litOf length_litOf litOf_ne_concat pack_concat pack_dhPk pack_kdf pack_kemPk
   pack_sym pack_trunc pack_vk rec_eq_concretizeAll tagTerm tagTerm_attackerKnows tagTerm_gamma
   tagTerm_length termDepth termDepth_concat termDepth_dhPk termDepth_dh_pack termDepth_kdf
   termDepth_kemEncap termDepth_kemPk termDepth_kemRej termDepth_kemSS termDepth_lit termDepth_pos
   termDepth_rand termDepth_sign termDepth_spqrChainKey termDepth_spqrInit termDepth_spqrRecvKey
   termDepth_spqrRecvSt termDepth_spqrSendKey termDepth_spqrSendMsg termDepth_spqrSendSt
   termDepth_sym termDepth_trWire termDepth_trunc termDepth_var termDepth_vk zeroPad
   zeroPad_attackerKnows zeroPad_gamma zeroPad_inj zeroPad_length zeroTree zeroTree_attackerKnows
   zeroTree_gamma zeroTree_inj zeroTree_length)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign isFillTerm projGhost projTerm projTerm_concat
   projTerm_dhPk projTerm_dh_pack projTerm_kdf projTerm_kemEncap projTerm_kemPk projTerm_kemRej
   projTerm_kemSS projTerm_lit projTerm_rand projTerm_sign projTerm_spqrChainKey projTerm_spqrInit
   projTerm_spqrRecvKey projTerm_spqrRecvSt projTerm_spqrSendKey projTerm_spqrSendMsg
   projTerm_spqrSendSt projTerm_sym projTerm_trWire projTerm_trunc projTerm_var projTerm_vk
   realXeddsaSignSym_length safeTerm_concat safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf
   safeTerm_kemEncap safeTerm_kemPk safeTerm_kemRej safeTerm_kemSS safeTerm_lit safeTerm_rand
   safeTerm_sign safeTerm_spqrChainKey safeTerm_spqrInit safeTerm_spqrRecvKey safeTerm_spqrRecvSt
   safeTerm_spqrSendKey safeTerm_spqrSendMsg safeTerm_spqrSendSt safeTerm_sym safeTerm_trWire
   safeTerm_trunc safeTerm_var safeTerm_vk unprojTerm unprojTerm_concat unprojTerm_dhPk
   unprojTerm_dh_pack unprojTerm_kdf unprojTerm_kemEncap unprojTerm_kemPk unprojTerm_kemRej
   unprojTerm_kemSS unprojTerm_lit unprojTerm_rand unprojTerm_sign unprojTerm_spqrChainKey
   unprojTerm_spqrInit unprojTerm_spqrRecvKey unprojTerm_spqrRecvSt unprojTerm_spqrSendKey
   unprojTerm_spqrSendMsg unprojTerm_spqrSendSt unprojTerm_sym unprojTerm_trWire unprojTerm_trunc
   unprojTerm_var unprojTerm_vk)

open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.ProjCfg

/-! ## 1. Payload, Tag-Term, and Disjointness Lemmas -/

theorem setupPayload_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k : Nat) : gamma interp S g (setupPayload k) = [] := by
  simp [setupPayload, gamma_concat, zeroPad_gamma]

theorem setupPayload_length (k : Nat) : (setupPayload k).length = 0 := by
  simp [setupPayload, DY.Concat.length_concat, length_litOf, zeroPad_length]

theorem setupPayload_attackerKnows (tr : ExecTrace) (k : Nat) :
    (setupPayload k).AttackerKnows tr :=
  attackerKnows_concat (attackerKnows_litOf tr []) (zeroPad_attackerKnows tr k)

theorem fillPayload_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) : gamma interp S g (fillPayload t) = [] := by
  simp [fillPayload, gamma_concat, zeroPad_gamma, zeroTree_gamma]

theorem fillPayload_length (t : DY.Bytes) : (fillPayload t).length = 0 := by
  simp [fillPayload, DY.Concat.length_concat, zeroPad_length, zeroTree_length]

theorem fillPayload_attackerKnows (tr : ExecTrace) (t : DY.Bytes) :
    (fillPayload t).AttackerKnows tr :=
  attackerKnows_concat (zeroPad_attackerKnows tr 1) (zeroTree_attackerKnows tr t)

theorem setupPayload_ne_fillPayload (k : Nat) (t : DY.Bytes) :
    setupPayload k ≠ fillPayload t := fun h =>
  litOf_ne_concat [] (zeroPad 0) (litOf []) (concat_inj h).1

theorem setupPayload_inj {k₁ k₂ : Nat} (h : setupPayload k₁ = setupPayload k₂) : k₁ = k₂ :=
  zeroPad_inj (concat_inj h).2

theorem tagTerm_inj {M : Nat} {p₁ p₂ : DY.Bytes} {v₁ v₂ : HwBytes}
    (h : tagTerm M p₁ v₁ = tagTerm M p₂ v₂) : p₁ = p₂ ∧ v₁ = v₂ := by
  obtain ⟨hl, hr⟩ := concat_inj h
  obtain ⟨_, hp⟩ := concat_inj hr
  refine ⟨hp, ?_⟩
  have hpack : ({ lit := ⟨(v₁.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack =
      ({ lit := ⟨(v₂.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack := hl
  have harr := congrArg (fun x : DY.Literal.Literal.SubF DY.Bytes => x.lit.data)
    (DY.BytesView.pack_inj.mp hpack)
  have hmap := congrArg (List.map UInt8.toBitVec) (by simpa using congrArg Array.toList harr)
  simpa [List.map_map, (funext UInt8.toBitVec_ofBitVec : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id)] using hmap

theorem tagTerm_ne_setup (M : Nat) {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (v₁ v₂ : HwBytes) :
    tagTerm M (setupPayload k₁) v₁ ≠ tagTerm M (setupPayload k₂) v₂ :=
  fun h => hne (setupPayload_inj (tagTerm_inj h).1)

theorem tagTerm_setup_ne_fill (M k : Nat) (t : DY.Bytes) (v₁ v₂ : HwBytes) :
    tagTerm M (setupPayload k) v₁ ≠ tagTerm M (fillPayload t) v₂ :=
  fun h => setupPayload_ne_fillPayload k t (tagTerm_inj h).1

private theorem pack_ne_concat {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (l r : DY.Bytes)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Concat.Concat.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    DY.BytesView.pack x ≠ DY.Concat.concat l r :=
  fun heq => DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := F) (F2 := DY.Concat.Concat.SubF) heq h

private theorem pack_ne_concat_false {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (l r : DY.Bytes) (heq : DY.BytesView.pack x = DY.Concat.concat l r)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Concat.Concat.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) : False :=
  pack_ne_concat x l r h heq

private theorem dh_ne_concat (a b l r : DY.Bytes) :
    DY.DiffieHellman.dh a b ≠ DY.Concat.concat l r := by
  simp only [DY.DiffieHellman.dh]
  split
  · split <;> exact pack_ne_concat _ l r
  · exact pack_ne_concat _ l r

private theorem tagTerm_ne_zeroPad_succ (M j : Nat) (p : DY.Bytes) (v : HwBytes) :
    tagTerm M p v ≠ zeroPad (j + 1) :=
  fun h => litOf_ne_concat [] (zeroPad M) p (concat_inj h).2.symm

private theorem tagTerm_ne_concat_zeroPad_succ (M : Nat) (hM : 1 ≤ M) (p q : DY.Bytes) (v : HwBytes) :
    tagTerm M p v ≠ DY.Concat.concat (zeroPad M) q := by
  intro h; obtain ⟨hl, _⟩ := concat_inj h
  rcases M with _ | m
  · omega
  · exact litOf_ne_concat v (zeroPad m) (litOf []) hl

local macro "proj_eq_ne_concat" heq:ident tagLem:term : tactic =>
  `(tactic| (
    try simp only [pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk] at $heq:ident
    simp only [projTerm_rand, projTerm_lit, projTerm_dhPk, projTerm_dh_pack, projTerm_kdf,
      projTerm_sym, projTerm_trunc, projTerm_var, projTerm_kemPk, projTerm_kemEncap,
      projTerm_kemSS, projTerm_kemRej, projTerm_vk, projTerm_sign, projTerm_spqrInit,
      projTerm_spqrSendSt, projTerm_spqrSendKey, projTerm_spqrSendMsg, projTerm_spqrRecvSt,
      projTerm_spqrRecvKey, projTerm_spqrChainKey, projTerm_trWire] at $heq:ident
    all_goals try split at $heq:ident
    all_goals try split at $heq:ident
    all_goals try split at $heq:ident
    all_goals try split at $heq:ident
    all_goals
      try dsimp only [DY.DiffieHellman.dhPk, DY.KdfExtract.kdfExtract, DY.SymEnc.symEnc,
        DY.Trunc.trunc8, DY.PQKem.kemPk, DY.Signature.vk, DY.Signature.sign] at $heq:ident
      first
        | exact absurd $heq:ident ($tagLem)
        | exact absurd $heq:ident (dh_ne_concat _ _ _ _)
        | exact absurd $heq:ident (pack_ne_concat _ _ _)))

/-- `projTerm` can only produce `zeroPad k` (`k ≤ cfg.M`) from a term of depth at least `k + 1`. -/
theorem projTerm_ne_zeroPad (cfg : ProjCfg) (t : DY.Bytes) :
    ∀ k, k ≤ cfg.M → projTerm cfg t = zeroPad k → k + 1 ≤ termDepth t := by
  refine composedBytes_ind
    (P := fun t => ∀ k, k ≤ cfg.M → projTerm cfg t = zeroPad k → k + 1 ≤ termDepth t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals intro x
  rotate_left 2
  · intro ihl _ k hk heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      rw [pack_concat, projTerm_concat] at heq
      have hjl := ihl j (by omega) (concat_inj heq).1
      rw [pack_concat, termDepth_concat]; omega
  all_goals
    intros; rename_i k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => proj_eq_ne_concat heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)

/-- No `Concat` term of depth `≤ cfg.M` projects to a `tagTerm cfg.M _ _`. -/
theorem projTerm_concat_ne_tagTerm (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {l r : DY.Bytes}
    (hd : termDepth (DY.Concat.concat l r) ≤ cfg.M) (pay : DY.Bytes) (v : HwBytes) :
    projTerm cfg (DY.Concat.concat l r) ≠ tagTerm cfg.M pay v := by
  intro h; rw [projTerm_concat] at h
  obtain ⟨_, hr⟩ := concat_inj h
  have hdr : termDepth r < cfg.M := by rw [termDepth_concat] at hd; omega
  have hcontra : ∀ t, termDepth t < cfg.M → projTerm cfg t ≠ DY.Concat.concat (zeroPad cfg.M) pay := by
    intro t
    refine composedBytes_ind
      (P := fun t => termDepth t < cfg.M → projTerm cfg t ≠ DY.Concat.concat (zeroPad cfg.M) pay)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    all_goals intro x
    rotate_left 2
    · intro _ _ hdt heq
      rw [pack_concat, projTerm_concat] at heq
      have hge := projTerm_ne_zeroPad cfg x.lhs cfg.M (Nat.le_refl _) (concat_inj heq).1
      rw [pack_concat, termDepth_concat] at hdt; omega
    all_goals
      intros; intro heq
      proj_eq_ne_concat heq (tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _)
  exact hcontra r hdr hr

/-! ## 2. `FillAllowed`, Left Inverse `unprojTerm_projTerm`, and Injectivity `projTerm_inj` -/

private noncomputable def fillAllowedSpec (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    ComposedPredSpec where
  onKemPk x r := (isFillKemPk cfg x.sk → af x.pack) ∧ r x.sk
  onKemRej x r := (isFillKemRej cfg x.sk → af x.pack) ∧ r x.sk ∧ r x.cipher
  onSign x r := (isFillSign cfg x.nonce → af x.pack) ∧ r x.sk ∧ r x.nonce ∧ r x.msg

/-- Every `isFillKemPk` / `isFillSign` subterm of `t` satisfies `af`. -/
noncomputable def FillAllowed (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) : Prop :=
  composedPred (fillAllowedSpec cfg af) t

local macro "def_fa0 " n:ident "(" ty:term ")" cr:ident : command => `(
  theorem $n (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : $ty) :
      FillAllowed cfg af x.pack ↔ True :=
    iff_of_eq ($cr (fillAllowedSpec cfg af).toComposedRecSpec x))
local macro "def_fa2 " n:ident "(" ty:term ")" a:ident b:ident cr:ident : command => `(
  theorem $n (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : $ty) :
      FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.$a ∧ FillAllowed cfg af x.$b :=
    iff_of_eq ($cr (fillAllowedSpec cfg af).toComposedRecSpec x))
local macro "def_fa3 " n:ident "(" ty:term ")" a:ident b:ident c:ident cr:ident : command => `(
  theorem $n (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : $ty) :
      FillAllowed cfg af x.pack ↔
        FillAllowed cfg af x.$a ∧ FillAllowed cfg af x.$b ∧ FillAllowed cfg af x.$c :=
    iff_of_eq ($cr (fillAllowedSpec cfg af).toComposedRecSpec x))

def_fa0 fillAllowed_rand (DY.Random.Random DY.Bytes) composedRec_rand
def_fa0 fillAllowed_lit (DY.Literal.Literal.SubF DY.Bytes) composedRec_lit
section
variable (cfg : ProjCfg) (af : DY.Bytes → Prop)
theorem fillAllowed_concat (l r : DY.Bytes) :
    FillAllowed cfg af (DY.Concat.concat l r) ↔ FillAllowed cfg af l ∧ FillAllowed cfg af r :=
  iff_of_eq (composedRec_concat (fillAllowedSpec cfg af).toComposedRecSpec l r)
theorem fillAllowed_dhPk (s : DY.Bytes) :
    FillAllowed cfg af (DY.DiffieHellman.dhPk s) ↔ FillAllowed cfg af s :=
  iff_of_eq (composedRec_dhPk (fillAllowedSpec cfg af).toComposedRecSpec s)
theorem fillAllowed_kdf (s i : DY.Bytes) :
    FillAllowed cfg af (DY.KdfExtract.kdfExtract s i) ↔
      FillAllowed cfg af s ∧ FillAllowed cfg af i :=
  iff_of_eq (composedRec_kdf (fillAllowedSpec cfg af).toComposedRecSpec s i)
theorem fillAllowed_sym (k i m : DY.Bytes) :
    FillAllowed cfg af (DY.SymEnc.symEnc k i m) ↔
      FillAllowed cfg af k ∧ FillAllowed cfg af i ∧ FillAllowed cfg af m :=
  iff_of_eq (composedRec_sym (fillAllowedSpec cfg af).toComposedRecSpec k i m)
theorem fillAllowed_trunc (a : DY.Bytes) :
    FillAllowed cfg af (DY.Trunc.trunc8 a) ↔ FillAllowed cfg af a :=
  iff_of_eq (composedRec_trunc (fillAllowedSpec cfg af).toComposedRecSpec a)
theorem fillAllowed_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.key :=
  iff_of_eq (composedRec_var (fillAllowedSpec cfg af).toComposedRecSpec x)
theorem fillAllowed_kemPk (s : DY.Bytes) :
    FillAllowed cfg af (DY.PQKem.kemPk s) ↔
      (isFillKemPk cfg s → af (DY.PQKem.kemPk s)) ∧ FillAllowed cfg af s :=
  iff_of_eq (composedRec_kemPk (fillAllowedSpec cfg af).toComposedRecSpec s)
theorem fillAllowed_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔
      (isFillKemRej cfg x.sk → af x.pack) ∧ FillAllowed cfg af x.sk ∧ FillAllowed cfg af x.cipher :=
  iff_of_eq (composedRec_kemRej (fillAllowedSpec cfg af).toComposedRecSpec x)
theorem fillAllowed_vk (s : DY.Bytes) :
    FillAllowed cfg af (DY.Signature.vk s) ↔ FillAllowed cfg af s :=
  iff_of_eq (composedRec_vk (fillAllowedSpec cfg af).toComposedRecSpec s)
theorem fillAllowed_sign (x : DY.Signature.Sign.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔
      (isFillSign cfg x.nonce → af x.pack) ∧
      FillAllowed cfg af x.sk ∧ FillAllowed cfg af x.nonce ∧ FillAllowed cfg af x.msg :=
  iff_of_eq (composedRec_sign (fillAllowedSpec cfg af).toComposedRecSpec x)
end
def_fa2 fillAllowed_dh_pack (DY.DiffieHellman.Dh.SubF DY.Bytes) pk sk composedRec_dh_pack
def_fa2 fillAllowed_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pk entropy composedRec_kemEncap
def_fa2 fillAllowed_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pk entropy composedRec_kemSS
def_fa2 fillAllowed_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) authKey params composedRec_spqrInit
def_fa2 fillAllowed_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins composedRec_spqrSendSt
def_fa2 fillAllowed_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins composedRec_spqrSendKey
def_fa2 fillAllowed_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins composedRec_spqrSendMsg
def_fa2 fillAllowed_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg composedRec_spqrRecvSt
def_fa2 fillAllowed_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg composedRec_spqrRecvKey
def_fa3 fillAllowed_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes)
  authKey params idx composedRec_spqrChainKey
def_fa3 fillAllowed_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes)
  senderRatchetKey ciphertext pqRatchet composedRec_trWire

theorem fillAllowed_true (cfg : ProjCfg) (t : DY.Bytes) : FillAllowed cfg (fun _ => True) t := by
  refine composedBytes_ind (P := fun t => FillAllowed cfg (fun _ => True) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk,
      fillAllowed_rand, fillAllowed_lit, fillAllowed_concat, fillAllowed_dhPk, fillAllowed_dh_pack,
      fillAllowed_kdf, fillAllowed_sym, fillAllowed_trunc, fillAllowed_var, fillAllowed_kemPk,
      fillAllowed_kemEncap, fillAllowed_kemSS, fillAllowed_kemRej, fillAllowed_vk, fillAllowed_sign,
      fillAllowed_spqrInit, fillAllowed_spqrSendSt, fillAllowed_spqrSendKey,
      fillAllowed_spqrSendMsg, fillAllowed_spqrRecvSt, fillAllowed_spqrRecvKey,
      fillAllowed_spqrChainKey, fillAllowed_trWire]
    repeat (first | constructor | intro _ | trivial)

theorem projTerm_randTerm (cfg : ProjCfg) (i n : Nat) :
    projTerm cfg (randTerm i n) = randTerm i n := projTerm_rand cfg ⟨i, n⟩

theorem unprojTerm_randTerm (cfg : ProjCfg) (af : DY.Bytes → Prop) (i n : Nat) :
    unprojTerm cfg af (randTerm i n) = randTerm i n := unprojTerm_rand cfg af ⟨i, n⟩

theorem projTerm_literalToBytes (cfg : ProjCfg) (b : ByteArray) :
    projTerm cfg (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  projTerm_lit cfg { lit := b }

theorem unprojTerm_literalToBytes (cfg : ProjCfg) (af : DY.Bytes → Prop) (b : ByteArray) :
    unprojTerm cfg af (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  unprojTerm_lit cfg af { lit := b }

theorem safeTerm_randTerm (cfg : ProjCfg) (i n : Nat) :
    SafeTerm cfg (randTerm i n) ↔
      randTerm i n ≠ randTerm 11 64 ∧ randTerm i n ≠ randTerm 16 64 ∧
      randTerm i n ≠ randTerm 17 64 ∧ randTerm i n ≠ randTerm cfg.baseA 32 ∧
      randTerm i n ≠ randTerm (cfg.baseA + 1) 64 ∧ randTerm i n ≠ randTerm (cfg.baseA + 6) 64 ∧
      randTerm i n ≠ randTerm (cfg.baseA + 7) 64 ∧
      (cfg.w.withOpk = true → randTerm i n ≠ randTerm 26 64 ∧ randTerm i n ≠ randTerm 27 64) :=
  safeTerm_rand cfg ⟨i, n⟩

private theorem concat_ne_tagTerm_setup (M : Nat) {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (v₁ v₂ : HwBytes) :
    DY.Concat.concat (litOf v₁) (DY.Concat.concat (zeroPad M) (setupPayload k₁)) ≠
      tagTerm M (setupPayload k₂) v₂ :=
  tagTerm_ne_setup M hne v₁ v₂

local macro "unproj_setup_tag" : tactic => `(tactic| (
  dsimp only [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, tagTerm]
  rw [unprojTerm_concat]
  simp [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, concat_ne_tagTerm_setup, *]
  exact fun h => absurd rfl h))

theorem unprojTerm_tSpkA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tSpkA = cfg.extraPubSpkA := by unproj_setup_tag
theorem unprojTerm_tSigSpkA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tSigSpkA = cfg.extraSigSpkA := by unproj_setup_tag
theorem unprojTerm_tPqA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tPqA = cfg.extraPubPqA := by unproj_setup_tag
theorem unprojTerm_tSigPqA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tSigPqA = cfg.extraSigPqA := by unproj_setup_tag
theorem unprojTerm_tOtB (cfg : ProjCfg) (af : DY.Bytes → Prop) (hw : cfg.w.withOpk = true) :
    unprojTerm cfg af cfg.tOtB = extraPubOtB := by unproj_setup_tag
theorem unprojTerm_tSigOtB (cfg : ProjCfg) (af : DY.Bytes → Prop) (hw : cfg.w.withOpk = true) :
    unprojTerm cfg af cfg.tSigOtB = extraSigOtB := by unproj_setup_tag

theorem unprojTerm_fillTag (cfg : ProjCfg) (af : DY.Bytes → Prop) (u : DY.Bytes) (v : HwBytes)
    (hft : isFillTerm u) (haf : af u) :
    unprojTerm cfg af (tagTerm cfg.M (fillPayload u) v) = u := by
  unfold tagTerm
  rw [unprojTerm_concat]
  have hne : ∀ k v', DY.Concat.concat (litOf v) (DY.Concat.concat (zeroPad cfg.M) (fillPayload u)) ≠
      tagTerm cfg.M (setupPayload k) v' := fun k v' => (tagTerm_setup_ne_fill cfg.M k u v' v).symm
  simp only [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, hne, and_false, ↓reduceIte]
  have hvl : (litOf v).view? DY.Literal.Literal.SubF =
      some { lit := ⟨(v.map UInt8.ofBitVec).toArray⟩ } := DY.BytesView.view_pack _
  have hvr : (DY.Concat.concat (zeroPad cfg.M) (fillPayload u)).view? DY.Concat.Concat.SubF =
      some { lhs := zeroPad cfg.M, rhs := fillPayload u } := DY.BytesView.view_pack _
  have hvp : (fillPayload u).view? DY.Concat.Concat.SubF =
      some { lhs := zeroPad 1, rhs := zeroTree u } := DY.BytesView.view_pack _
  rw [hvl, hvr]; dsimp only; simp only [↓reduceIte]; rw [hvp]; dsimp only; simp only [↓reduceIte]
  have hex : ∃ u', zeroTree u' = zeroTree u ∧ isFillTerm u' ∧ af u' := ⟨u, rfl, hft, haf⟩
  simp only [hex, ↓reduceDIte]
  exact zeroTree_inj (Classical.choose_spec hex).1

/-- `unprojTerm` is an unconditional homomorphism for `DY.DiffieHellman.dh`. -/
theorem unprojTerm_dh (cfg : ProjCfg) (af : DY.Bytes → Prop) (a b : DY.Bytes) :
    unprojTerm cfg af (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (unprojTerm cfg af a) (unprojTerm cfg af b) := by
  conv => lhs; simp only [DY.DiffieHellman.dh]
  cases ha : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [unprojTerm_dh_pack]
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a; rw [ha] at hp; exact hp.symm
    dsimp only; split
    · rw [unprojTerm_dh_pack]
      change DY.DiffieHellman.dh (unprojTerm cfg af (DY.DiffieHellman.dhPk s.sk)) _ = _; rw [← ha_eq]
    · rw [unprojTerm_dh_pack]
      change DY.DiffieHellman.dh (unprojTerm cfg af (DY.DiffieHellman.dhPk b)) (unprojTerm cfg af s.sk) = _
      rw [unprojTerm_dhPk, DY.DiffieHellman.dh_commutes, ← unprojTerm_dhPk, ← ha_eq]

private theorem unprojTerm_concat_nonTag (cfg : ProjCfg) (af : DY.Bytes → Prop) {b : ByteArray}
    (l r : DY.Bytes) (hl : l = DY.Literal.literalToBytes b)
    (hvr : r.view? DY.Concat.Concat.SubF = none)
    (hne : ∀ pay v, DY.Concat.concat l r ≠ tagTerm cfg.M pay v) :
    unprojTerm cfg af (DY.Concat.concat l r) =
      DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r) := by
  rw [unprojTerm_concat]
  simp only [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, hne, and_false, ↓reduceIte]
  have hvl : l.view? DY.Literal.Literal.SubF = some { lit := b } := by
    rw [hl]; exact DY.BytesView.view_pack _
  rw [hvl, hvr]

open Classical in
/-- `unprojTerm` is an unconditional left inverse of `projTerm` on all safe depth-bounded terms
satisfying `FillAllowed`. -/
theorem unprojTerm_projTerm (cfg : ProjCfg) (af : DY.Bytes → Prop) (hM : 1 ≤ cfg.M) (t : DY.Bytes) :
    SafeTerm cfg t → termDepth t ≤ cfg.M → FillAllowed cfg af t →
    unprojTerm cfg af (projTerm cfg t) = t := by
  refine composedBytes_ind
    (P := fun t => SafeTerm cfg t → termDepth t ≤ cfg.M → FillAllowed cfg af t →
      unprojTerm cfg af (projTerm cfg t) = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1-2: rand, lit
  · intro x _ _ _; rw [projTerm_rand, unprojTerm_rand]
  · intro x _ _ _; rw [projTerm_lit, unprojTerm_lit]
  -- 3: concat
  · intro x ihl ihr hs hd hf
    simp only [pack_concat, safeTerm_concat, fillAllowed_concat, termDepth_concat] at hs hd hf ⊢
    have hne := projTerm_concat_ne_tagTerm cfg hM (by rw [termDepth_concat]; exact hd)
    rw [projTerm_concat, unprojTerm_concat]
    have hne' : ∀ pay v, DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ tagTerm cfg.M pay v :=
      fun pay v => by rw [← projTerm_concat]; exact hne pay v
    simp only [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, hne', and_false, ↓reduceIte]
    cases h1 : (projTerm cfg x.lhs).view? DY.Literal.Literal.SubF with
    | none => dsimp only; rw [ihl hs.1 (by omega) hf.1, ihr hs.2 (by omega) hf.2]
    | some bl =>
      cases h2 : (projTerm cfg x.rhs).view? DY.Concat.Concat.SubF with
      | none => dsimp only; rw [ihl hs.1 (by omega) hf.1, ihr hs.2 (by omega) hf.2]
      | some cr =>
        dsimp only
        by_cases hzp : cr.lhs = zeroPad cfg.M
        · exfalso
          have hl_eq : projTerm cfg x.lhs = litOf (ofByteArray bl.lit) := by
            have hp := DY.Bytes.pack_view? DY.Literal.Literal.SubF (projTerm cfg x.lhs); rw [h1] at hp
            have hlit_eq : (⟨((ofByteArray bl.lit).map UInt8.ofBitVec).toArray⟩ : ByteArray) = bl.lit := by
              rcases bl with ⟨⟨arr⟩⟩
              simp [ofByteArray, List.map_map, (funext UInt8.ofBitVec_toBitVec : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id)]
            unfold litOf; rw [hlit_eq]; exact hp.symm
          have hr_eq : projTerm cfg x.rhs = DY.Concat.concat (zeroPad cfg.M) cr.rhs := by
            have hp := DY.Bytes.pack_view? DY.Concat.Concat.SubF (projTerm cfg x.rhs)
            rw [h2] at hp; rw [← hzp]; exact hp.symm
          exact hne cr.rhs (ofByteArray bl.lit) (by rw [projTerm_concat, hl_eq, hr_eq]; rfl)
        · simp only [hzp, ↓reduceIte]; rw [ihl hs.1 (by omega) hf.1, ihr hs.2 (by omega) hf.2]
  -- 4: dhPk
  · intro x ihs hs hd hf
    simp only [pack_dhPk, safeTerm_dhPk, fillAllowed_dhPk, termDepth_dhPk, projTerm_dhPk] at hs hd hf ⊢
    by_cases hbase : x.sk = randTerm cfg.baseA 32
    · simp only [hbase, ↓reduceIte, unprojTerm_tSpkA, extraPubSpkA]
    · simp only [hbase, ↓reduceIte, unprojTerm_dhPk, ihs (hs.resolve_left hbase) (by omega) hf]
  -- 5: dh
  · intro x ihp ihs hs hd hf
    rw [safeTerm_dh_pack] at hs; rw [fillAllowed_dh_pack] at hf; rw [termDepth_dh_pack] at hd
    obtain ⟨hord, hbase | hboth⟩ := hs
    · obtain ⟨hsk, s, hpk, hsp, hsne⟩ := hbase
      have hvp : x.pk.view? DY.DiffieHellman.DhPk.SubF = some { sk := s } := by
        rw [hpk]; exact DY.BytesView.view_pack _
      have hunp_pk := ihp hsp (by omega) hf.1
      rw [hpk, projTerm_dhPk] at hunp_pk
      simp only [hsne, ↓reduceIte, unprojTerm_dhPk] at hunp_pk
      have hunp_s : unprojTerm cfg af (projTerm cfg s) = s :=
        congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hunp_pk)
      rw [projTerm_dh_pack]
      simp only [hsk, ↓reduceIte, hvp, unprojTerm_dh, unprojTerm_tSpkA, hunp_s, extraPubSpkA]
      rw [DY.DiffieHellman.dh_commutes, ← hpk, ← hsk]
      exact dh_pack_of_ord x hord
    · have hne : x.sk ≠ randTerm cfg.baseA 32 := fun heq => by
        have hsr := hboth.2; rw [heq, safeTerm_randTerm] at hsr; exact hsr.2.2.2.1 rfl
      rw [projTerm_dh_pack]; simp only [hne, ↓reduceIte, unprojTerm_dh]
      rw [ihp hboth.1 (by omega) hf.1, ihs hboth.2 (by omega) hf.2]; exact dh_pack_of_ord x hord
  rotate_left 4 -- skip kdf, sym, trunc, var
  -- 10: kemPk
  · intro x ih1 hs hd hf
    simp only [pack_kemPk, safeTerm_kemPk, fillAllowed_kemPk, termDepth_kemPk, projTerm_kemPk] at hs hd hf ⊢
    by_cases h1 : x.sk = randTerm (cfg.baseA + 6) 64
    · simp only [h1, ↓reduceIte, unprojTerm_tPqA, extraPubPqA]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : cfg.w.withOpk = true ∧ x.sk = randTerm 26 64
      · simp only [h2, and_self, ↓reduceIte, unprojTerm_tOtB cfg af h2.1, extraPubOtB]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : isFillKemPk cfg x.sk
        · simp only [h3, ↓reduceIte]
          exact unprojTerm_fillTag cfg af _ _ (Or.inl (by
            change ((({ sk := x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).view? DY.PQKem.Pk.SubF).isSome
            rw [DY.BytesView.view_pack]; rfl)) (hf.1 h3)
        · simp only [h3, ↓reduceIte, unprojTerm_kemPk]
          by_cases h16 : x.sk = randTerm 16 64
          · rw [h16, projTerm_randTerm, unprojTerm_randTerm]
          · rcases hs with h16' | h1' | ⟨hw, h2'⟩ | hss
            · exact absurd h16' h16
            · exact absurd h1' h1
            · exact absurd ⟨hw, h2'⟩ h2
            · rw [ih1 hss (by omega) hf.2]
  rotate_left 2 -- skip kemEncap, kemSS
  -- 13: kemRej
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_kemRej] at hs; rw [fillAllowed_kemRej] at hf; rw [termDepth_kemRej] at hd
    rw [projTerm_kemRej]
    by_cases hfill : isFillKemRej cfg x.sk
    · simp only [hfill, ↓reduceIte]
      exact unprojTerm_fillTag cfg af _ _ (Or.inr (Or.inr (by rw [DY.BytesView.view_pack]; rfl))) (hf.1 hfill)
    · simp only [hfill, ↓reduceIte, unprojTerm_kemRej, ih2 hs.2 (by omega) hf.2.2]
      rcases x with ⟨sk, ci⟩; dsimp only at hs hd hf ih1 ⊢
      rcases hs.1 with h16 | hsk
      · rw [h16, projTerm_randTerm, unprojTerm_randTerm]
      · rw [ih1 hsk (by omega) hf.2.1]
  rotate_left 1 -- skip vk
  -- 15: sign
  · intro x ih1 ih2 ih3 hs hd hf
    rw [safeTerm_sign] at hs; rw [fillAllowed_sign] at hf; rw [projTerm_sign]
    by_cases h1 : x.pack = cfg.extraSigSpkA
    · simp only [h1, ↓reduceIte, unprojTerm_tSigSpkA]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.pack = cfg.extraSigPqA
      · simp only [h2, ↓reduceIte, unprojTerm_tSigPqA]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : cfg.w.withOpk = true ∧ x.pack = extraSigOtB
        · simp only [h3, and_self, ↓reduceIte, unprojTerm_tSigOtB cfg af h3.1]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : isFillSign cfg x.nonce
          · simp only [h4, ↓reduceIte]
            exact unprojTerm_fillTag cfg af _ _ (Or.inr (Or.inl (by rw [DY.BytesView.view_pack]; rfl))) (hf.1 h4)
          · simp only [h4, ↓reduceIte]
            change unprojTerm cfg af
              (({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce,
                  msg := projTerm cfg x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack) = x.pack
            rw [unprojTerm_sign]
            rcases hs with heq | heq | ⟨hw, heq⟩ | heq | heq | ⟨_, hs1, hs2, hs3⟩
            · exact absurd heq h1
            · exact absurd heq h2
            · exact absurd ⟨hw, heq⟩ h3
            · have hx_eq : x = {
                  sk := randTerm 5 32, nonce := randTerm 11 64,
                  msg := DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)) } :=
                DY.BytesView.pack_inj.mp heq
              subst hx_eq
              have hbase5 : randTerm 10 32 ≠ randTerm cfg.baseA 32 := fun he => by
                have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                dsimp only at hts; unfold baseA at hts; split at hts <;> omega
              dsimp only [DY.Libsignal.PQXDH.encodeEC, DY.Libsignal.TripleRatchet.litByte]
              rw [projTerm_randTerm, unprojTerm_randTerm, projTerm_randTerm, unprojTerm_randTerm,
                  projTerm_concat, projTerm_literalToBytes, projTerm_dhPk]
              simp only [hbase5, ↓reduceIte, projTerm_randTerm]
              rw [unprojTerm_concat_nonTag cfg af _ (DY.DiffieHellman.dhPk (randTerm 10 32)) rfl
                (DY.BytesView.view?_pack_eq_none DY.Concat.Concat.SubF ({ sk := randTerm 10 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes))
                (fun _ _ h => pack_ne_concat_false ({ sk := randTerm 10 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes) _ _ (concat_inj h).2)]
              rw [unprojTerm_literalToBytes, unprojTerm_dhPk, unprojTerm_randTerm]; rfl
            · have hx_eq : x = {
                  sk := randTerm 5 32, nonce := randTerm 17 64,
                  msg := DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)) } :=
                DY.BytesView.pack_inj.mp heq
              subst hx_eq
              have hneA : randTerm 16 64 ≠ randTerm (cfg.baseA + 6) 64 := fun he => by
                have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                dsimp only at hts; unfold baseA at hts; split at hts <;> omega
              have hne26 : randTerm 16 64 ≠ randTerm 26 64 := fun he => by
                have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he); dsimp only at hts; omega
              have hnf16 : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
              dsimp only [DY.Libsignal.PQXDH.encodeKEM, DY.Libsignal.TripleRatchet.litByte]
              rw [projTerm_randTerm, unprojTerm_randTerm, projTerm_randTerm, unprojTerm_randTerm,
                  projTerm_concat, projTerm_literalToBytes, projTerm_kemPk]
              simp only [hneA, hne26, hnf16, and_false, ↓reduceIte, projTerm_randTerm]
              rw [unprojTerm_concat_nonTag cfg af _ (DY.PQKem.kemPk (randTerm 16 64)) rfl
                (DY.BytesView.view?_pack_eq_none DY.Concat.Concat.SubF ({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes))
                (fun _ _ h => pack_ne_concat_false ({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes) _ _ (concat_inj h).2)]
              rw [unprojTerm_literalToBytes, unprojTerm_kemPk, unprojTerm_randTerm]; rfl
            · rw [termDepth_sign] at hd
              rw [ih1 hs1 (by omega) hf.2.1, ih2 hs2 (by omega) hf.2.2.1, ih3 hs3 (by omega) hf.2.2.2]; rfl
  -- All 15 pure-homomorphism constructors (kdf, sym, trunc, var, kemEncap, kemSS, vk, spqr*, trWire)
  all_goals
    intro x
    first | intro ih1 ih2 ih3 hs hd hf | intro ih1 ih2 hs hd hf | intro ih1 hs hd hf
    simp only [pack_kdf, pack_sym, pack_trunc, pack_vk,
      safeTerm_kdf, safeTerm_sym, safeTerm_trunc, safeTerm_var, safeTerm_kemEncap, safeTerm_kemSS,
      safeTerm_vk, safeTerm_spqrInit, safeTerm_spqrSendSt, safeTerm_spqrSendKey,
      safeTerm_spqrSendMsg, safeTerm_spqrRecvSt, safeTerm_spqrRecvKey, safeTerm_spqrChainKey,
      safeTerm_trWire,
      termDepth_kdf, termDepth_sym, termDepth_trunc, termDepth_var, termDepth_kemEncap,
      termDepth_kemSS, termDepth_vk, termDepth_spqrInit, termDepth_spqrSendSt,
      termDepth_spqrSendKey, termDepth_spqrSendMsg, termDepth_spqrRecvSt, termDepth_spqrRecvKey,
      termDepth_spqrChainKey, termDepth_trWire,
      fillAllowed_kdf, fillAllowed_sym, fillAllowed_trunc, fillAllowed_var, fillAllowed_kemEncap,
      fillAllowed_kemSS, fillAllowed_vk, fillAllowed_spqrInit, fillAllowed_spqrSendSt,
      fillAllowed_spqrSendKey, fillAllowed_spqrSendMsg, fillAllowed_spqrRecvSt,
      fillAllowed_spqrRecvKey, fillAllowed_spqrChainKey, fillAllowed_trWire,
      projTerm_kdf, projTerm_sym, projTerm_trunc, projTerm_var, projTerm_kemEncap, projTerm_kemSS,
      projTerm_vk, projTerm_spqrInit, projTerm_spqrSendSt, projTerm_spqrSendKey,
      projTerm_spqrSendMsg, projTerm_spqrRecvSt, projTerm_spqrRecvKey, projTerm_spqrChainKey,
      projTerm_trWire,
      unprojTerm_kdf, unprojTerm_sym, unprojTerm_trunc, unprojTerm_var, unprojTerm_kemEncap,
      unprojTerm_kemSS, unprojTerm_vk, unprojTerm_spqrInit, unprojTerm_spqrSendSt,
      unprojTerm_spqrSendKey, unprojTerm_spqrSendMsg, unprojTerm_spqrRecvSt,
      unprojTerm_spqrRecvKey, unprojTerm_spqrChainKey, unprojTerm_trWire] at hs hd hf ⊢
    first
    | rw [ih1 hs.1 (by omega) hf.1, ih2 hs.2.1 (by omega) hf.2.1, ih3 hs.2.2 (by omega) hf.2.2]
    | rw [ih1 hs.1 (by omega) hf.1, ih2 hs.2 (by omega) hf.2]
    | rw [ih1 hs (by omega) hf]

/-- `projTerm` is globally injective on safe terms of depth `≤ cfg.M`. -/
theorem projTerm_inj (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {t₁ t₂ : DY.Bytes}
    (hs₁ : SafeTerm cfg t₁) (hd₁ : termDepth t₁ ≤ cfg.M)
    (hs₂ : SafeTerm cfg t₂) (hd₂ : termDepth t₂ ≤ cfg.M)
    (heq : projTerm cfg t₁ = projTerm cfg t₂) : t₁ = t₂ := by
  have h1 := unprojTerm_projTerm cfg (fun _ => True) hM t₁ hs₁ hd₁ (fillAllowed_true cfg t₁)
  have h2 := unprojTerm_projTerm cfg (fun _ => True) hM t₂ hs₂ hd₂ (fillAllowed_true cfg t₂)
  rw [← h1, heq, h2]

/-! ## 4. Projected Ghost Address Recovery & Concretization Preservation (`gamma_projTerm`) -/

theorem projGhost_addr_projTerm (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {w : DY.Bytes}
    (hs : SafeTerm cfg w) (hd : termDepth w ≤ cfg.M) :
    (projGhost cfg).addr (projTerm cfg w) = cfg.gN.addr w := by
  unfold projGhost; dsimp only
  have hex : ∃ w₀, SafeTerm cfg w₀ ∧ termDepth w₀ ≤ cfg.M ∧ projTerm cfg w₀ = projTerm cfg w :=
    ⟨w, hs, hd, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  rw [projTerm_inj cfg hM hspec.1 hspec.2.1 hs hd hspec.2.2]

theorem clamp_idempotent (k : HwBytes) : clamp (clamp k) = clamp k := by
  have hbyte0 : ∀ b : BitVec 8, (b &&& 0xF8#8) &&& 0xF8#8 = b &&& 0xF8#8 := by decide
  have hbyte31 : ∀ b : BitVec 8, (((b &&& 0x7F#8) ||| 0x40#8) &&& 0x7F#8) ||| 0x40#8 = (b &&& 0x7F#8) ||| 0x40#8 := by decide
  unfold clamp; split
  · rename_i hlen
    have hlen' : (k.mapIdx clampByte).length = 32 := by simp [hlen]
    simp only [hlen', ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro i hi _; simp only [List.getElem_mapIdx]; unfold clampByte
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte]; exact hbyte0 _
    · by_cases h31 : i = 31
      · subst h31; simp only [h0, ↓reduceIte]; exact hbyte31 _
      · simp only [h0, h31, ↓reduceIte]
  · rfl

/-- Hypotheses needed for `gamma_projTerm` and `GhostAndSemMatchSetup`. -/
structure ProjHyps (cfg : ProjCfg) : Prop where
  hc : ExternContractsHoldKeygen cfg.interp
  hM : 1 ≤ cfg.M
  hNe : cfg.ks.alice ≠ cfg.ks.bob
  hnA : cfg.ks.nA = 0
  hnB : cfg.ks.nB = if cfg.w.withOpk then 1 else 0
  hcoinsA : cfg.ks.coinsA.length = keygenCoinsLen cfg.ks.nA
  hcoinsB : cfg.ks.coinsB.length = keygenCoinsLen cfg.ks.nB
  hikA : keygenIkSec cfg.ks.coinsA = cfg.w.aliceId
  hikB : keygenIkSec cfg.ks.coinsB = cfg.w.bobId
  hspkB : keygenSpkSec cfg.ks.coinsB = cfg.w.spk
  hopkB : cfg.w.withOpk = true → keygenOpkSec cfg.ks.coinsB 0 = cfg.w.opk
  hplaus : cfg.w.Plausible
  hbobPub : ExtractedBobPub cfg.interp cfg.ks cfg.w
  hgσ : ∀ p ∈ setupRandomsAtN cfg.ks, cfg.gN.σ p.1 p.2 = cfg.ks.fresh p.1 p.2

theorem projHyps_of_compat {cfg : ProjCfg} {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    (hc : ExternContractsHoldKeygen cfg.interp) (hM : 1 ≤ cfg.M)
    (hcompat : KeygenCompatLegacy cfg.ks cfg.w rawDirA rawDirB)
    (hbobPub : ExtractedBobPub cfg.interp cfg.ks cfg.w)
    (hgσ : ∀ p ∈ setupRandomsAtN cfg.ks, cfg.gN.σ p.1 p.2 = cfg.ks.fresh p.1 p.2) :
    ProjHyps cfg := by
  obtain ⟨hA, hB, _, _, hnA, hnB, hcoinsA, hcoinsB, hikA, _, hikB, _, hspkB, hopkB, hplaus, _⟩ := hcompat
  exact ⟨hc, hM, by rw [hA, hB]; decide, hnA, hnB, hcoinsA, hcoinsB, hikA, hikB, hspkB, hopkB, hplaus, hbobPub, hgσ⟩

section GammaHelpers
unseal DY.Bytes
variable (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

private theorem gamma_rand (x : DY.Random.Random DY.Bytes) :
    gamma interp S g x.pack = if x.size = 0 then [] else g.σ x.timestamp x.size := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeRandom g) x]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom]; split <;> rfl
private theorem gamma_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma interp S g x.pack = ofByteArray x.lit := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit x]; rfl
private theorem gamma_dhPk (s : DY.Bytes) :
    gamma interp S g (DY.DiffieHellman.dhPk s) =
      (interp x25519PublicKeySymbol [clamp (gamma interp S g s)]).getD [] := by
  unfold gamma gamma'; rw [← pack_dhPk ⟨s⟩]
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]; rfl
private theorem gamma_dh_pack (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma interp S g x.pack =
      (interp x25519AgreementSymbol [clamp (gamma interp S g x.sk), gamma interp S g x.pk]).getD [] := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDh interp) x]; rfl

private theorem gamma_dh (hc : ExternCryptoLawsHold interp) (a b : DY.Bytes) :
    gamma interp S g (DY.DiffieHellman.dh a b) =
      (interp x25519AgreementSymbol [clamp (gamma interp S g b), gamma interp S g a]).getD [] := by
  simp only [DY.DiffieHellman.dh]
  cases ha : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact gamma_dh_pack interp S g { pk := a, sk := b }
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a; rw [ha] at hp; exact hp.symm
    dsimp only; split
    · rw [gamma_dh_pack]; dsimp only
      change (interp x25519AgreementSymbol [clamp (gamma interp S g b),
        gamma interp S g (DY.DiffieHellman.dhPk s.sk)]).getD [] = _; rw [← ha_eq]
    · rw [gamma_dh_pack]; dsimp only
      change (interp x25519AgreementSymbol [clamp (gamma interp S g s.sk),
        gamma interp S g (DY.DiffieHellman.dhPk b)]).getD [] = _
      rw [gamma_dhPk, hc.x25519_agreement_commutes, ← gamma_dhPk, ← ha_eq]

private theorem gamma_kdf (s i : DY.Bytes) :
    gamma interp S g (DY.KdfExtract.kdfExtract s i) =
      ByteSpecs.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction interp)
        (gamma interp S g s) (gamma interp S g i) := by
  unfold gamma gamma'; rw [← pack_kdf ⟨s, i⟩]
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKdf interp)]; rfl
private theorem gamma_sym (k i m : DY.Bytes) :
    gamma interp S g (DY.SymEnc.symEnc k i m) =
      (interp DY.Libsignal.Refinement.aesCbcEncryptSymbol
        [gamma interp S g m, gamma interp S g k, (gamma interp S g i).take 16]).getD [] := by
  unfold gamma gamma'; rw [← pack_sym ⟨k, i, m⟩]
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSym interp)]; rfl
private theorem gamma_trunc (a : DY.Bytes) :
    gamma interp S g (DY.Trunc.trunc8 a) = (gamma interp S g a).take 8 := by
  unfold gamma gamma'; rw [← pack_trunc ⟨a⟩]
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeTrunc]; rfl
private theorem gamma_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.variantBytes
        (DY.Libsignal.Refinement.torsionShift interp (gamma interp S g x.key) x.torsion) x.variation := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVariant interp) x]; rfl
private theorem gamma_kemPk (s : DY.Bytes) :
    gamma interp S g (DY.PQKem.kemPk s) = S.kemPk (gamma interp S g s) := by
  unfold gamma gamma'; rw [← pack_kemPk ⟨s⟩]
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemPk S)]; rfl
private theorem gamma_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma interp S g x.pack =
      if (gamma interp S g x.entropy).length = 32 then
        ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
          [gamma interp S g x.pk, gamma interp S g x.entropy]).getD []).take 1568
      else [] := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp) x]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap]; split <;> rfl
private theorem gamma_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma interp S g x.pack =
      if (gamma interp S g x.entropy).length = 32 then
        ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
          [gamma interp S g x.pk, gamma interp S g x.entropy]).getD []).drop 1568
      else [] := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S) x]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS]; split <;> rfl
private theorem gamma_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma interp S g x.pack = S.kemDecap (gamma interp S g x.sk) (gamma interp S g x.cipher) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemRej S) x]; rfl
private theorem gamma_vk (s : DY.Bytes) :
    gamma interp S g (DY.Signature.vk s) = S.vk (gamma interp S g s) := by
  unfold gamma gamma'; rw [← pack_vk ⟨s⟩]
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVk S)]; rfl
private theorem gamma_sign (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma interp S g x.pack =
      S.sign (gamma interp S g x.sk) (gamma interp S g x.nonce) (gamma interp S g x.msg) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSign S) x]; rfl
private theorem gamma_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma interp S g x.pack = S.init (gamma interp S g x.authKey) (gamma interp S g x.params) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S) x]; rfl
private theorem gamma_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma interp S g x.pack = S.sendState (gamma interp S g x.st) (gamma interp S g x.coins) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S) x]; rfl
private theorem gamma_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes (S.sendKey (gamma interp S g x.st) (gamma interp S g x.coins)) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S) x]; rfl
private theorem gamma_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma interp S g x.pack = S.sendMsg (gamma interp S g x.st) (gamma interp S g x.coins) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S) x]; rfl
private theorem gamma_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma interp S g x.pack = S.recvState (gamma interp S g x.st) (gamma interp S g x.msg) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S) x]; rfl
private theorem gamma_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes (S.recvKey (gamma interp S g x.st) (gamma interp S g x.msg)) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey S) x]; rfl
private theorem gamma_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes
        (S.chainKey (gamma interp S g x.authKey) (gamma interp S g x.params) (gamma interp S g x.idx)) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S) x]; rfl
private theorem gamma_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.trWireBytes (g.addr x.pack) x.encodingVariation
        { version := x.version.toNat, ratchetKey := gamma interp S g x.senderRatchetKey,
          counter := x.counter.toNat, previousCounter := x.previousCounter.toNat,
          ciphertext := gamma interp S g x.ciphertext }
        (gamma interp S g x.pqRatchet) := by
  unfold gamma gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeTrWire g) x]; rfl
private theorem gamma_randTerm (i n : Nat) :
    gamma interp S g (randTerm i n) = if n = 0 then [] else g.σ i n := gamma_rand interp S g ⟨i, n⟩
private theorem gamma_literalToBytes (b : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes b) = ofByteArray b := gamma_lit interp S g ⟨b⟩
private theorem gamma_sign_eq (sk nonce msg : DY.Bytes) :
    gamma interp S g (DY.Signature.sign sk nonce msg) =
      S.sign (gamma interp S g sk) (gamma interp S g nonce) (gamma interp S g msg) :=
  gamma_sign interp S g { sk, nonce, msg }

end GammaHelpers

private theorem projHyps_sigma_base (cfg : ProjCfg) (h : ProjHyps cfg) :
    cfg.gN.σ 0 32 = keygenIkSec cfg.ks.coinsA ∧
    cfg.gN.σ 5 32 = keygenIkSec cfg.ks.coinsB ∧
    cfg.gN.σ 10 32 = keygenSpkSec cfg.ks.coinsB ∧
    cfg.gN.σ 11 64 = keygenSpkNonce cfg.ks.coinsB ∧
    cfg.gN.σ 16 64 = keygenLrKyberSeed cfg.ks.coinsB ∧
    cfg.gN.σ 17 64 = keygenLrKyberNonce cfg.ks.coinsB ∧
    cfg.gN.σ cfg.baseA 32 = keygenSpkSec cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 1) 64 = keygenSpkNonce cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 6) 64 = keygenLrKyberSeed cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 7) 64 = keygenLrKyberNonce cfg.ks.coinsA ∧
    (cfg.w.withOpk = true →
      cfg.gN.σ 22 32 = keygenOpkSec cfg.ks.coinsB 0 ∧
      cfg.gN.σ 26 64 = keygenOtKyberSeed cfg.ks.coinsB 0 ∧
      cfg.gN.σ 27 64 = keygenOtKyberNonce cfg.ks.coinsB 0) := by
  have hr := setupRandomsAtN_eq cfg.ks h.hNe h.hnA h.hnB
  have hg : ∀ a b, (a, b) ∈ setupRandomsAtN cfg.ks → cfg.gN.σ a b = cfg.ks.fresh a b :=
    fun a b hm => h.hgσ (a, b) hm
  cases hw : cfg.w.withOpk <;> simp [hw, baseA] at hr ⊢
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hg _ _ (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw])
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hg _ _ (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw])

/-- `projTerm` preserves `gamma` identically on every safe depth-bounded term! -/
theorem gamma_projTerm (cfg : ProjCfg) (h : ProjHyps cfg) (t : DY.Bytes) :
    SafeTerm cfg t → termDepth t ≤ cfg.M →
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg t) =
      gamma cfg.interp cfg.SN cfg.gN t := by
  have hsig := projHyps_sigma_base cfg h
  have hstep : ∀ t, SafeTerm cfg t → termDepth t ≤ cfg.M →
      gamma cfg.interp cfg.S0 (projGhost cfg) (projTerm cfg t) =
        gamma cfg.interp cfg.SN cfg.gN t := by
    intro t
    refine composedBytes_ind
      (P := fun t => SafeTerm cfg t → termDepth t ≤ cfg.M →
        gamma cfg.interp cfg.S0 (projGhost cfg) (projTerm cfg t) =
          gamma cfg.interp cfg.SN cfg.gN t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    -- 1-2: rand, lit
    · intro x hs _
      rw [safeTerm_rand] at hs; rw [projTerm_rand, gamma_rand, gamma_rand]
      split
      · rfl
      · unfold projGhost; dsimp only
        have hne : ∀ ts sz, x.pack ≠ randTerm ts sz → (x.timestamp, x.size) ≠ (ts, sz) := fun ts sz h h' => by
          rcases x with ⟨a, b⟩; simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact h rfl
        simp [hne 11 64 hs.1, hne 16 64 hs.2.1, hne 17 64 hs.2.2.1]
    · intro x _ _; rw [projTerm_lit, gamma_lit, gamma_lit]
    rotate_left 1 -- skip concat
    -- 4: dhPk
    · intro x ihs hs hd
      simp only [pack_dhPk, safeTerm_dhPk, termDepth_dhPk, projTerm_dhPk] at hs hd ⊢
      by_cases hbase : x.sk = randTerm cfg.baseA 32
      · simp only [hbase, ↓reduceIte, tSpkA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
        rw [gamma_dhPk, gamma_randTerm]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.2.2.2.2.2.1]
        unfold vSpkA pubBytes keygenSpkSec; rw [clamp_idempotent]
      · simp only [hbase, ↓reduceIte]; rw [gamma_dhPk, gamma_dhPk]
        rw [ihs (hs.resolve_left hbase) (by omega)]
    -- 5: dh
    · intro x ihp ihs hs hd
      rw [safeTerm_dh_pack] at hs; rw [termDepth_dh_pack] at hd
      obtain ⟨_, hbase | hboth⟩ := hs
      · obtain ⟨hsk, s, hpk, hsp, hsne⟩ := hbase
        have hvp : x.pk.view? DY.DiffieHellman.DhPk.SubF = some { sk := s } := by
          rw [hpk]; exact DY.BytesView.view_pack _
        have ih_pk := ihp hsp (by omega)
        rw [hpk, projTerm_dhPk] at ih_pk; simp only [hsne, ↓reduceIte] at ih_pk
        rw [gamma_dhPk, gamma_dhPk] at ih_pk
        rw [projTerm_dh_pack]; simp only [hsk, ↓reduceIte, hvp]
        rw [gamma_dh cfg.interp cfg.S0 (projGhost cfg) h.hc.1,
            tSpkA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _),
            vSpkA, pubBytes, h.hc.1.x25519_agreement_commutes, ih_pk,
            gamma_dh_pack, hsk, hpk, gamma_randTerm, gamma_dhPk]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.2.2.2.2.2.1]
      · have hne : x.sk ≠ randTerm cfg.baseA 32 := fun heq => by
          have := hboth.2; rw [heq, safeTerm_randTerm] at this; exact this.2.2.2.1 rfl
        rw [projTerm_dh_pack]; simp only [hne, ↓reduceIte]
        rw [gamma_dh cfg.interp cfg.S0 (projGhost cfg) h.hc.1, gamma_dh_pack,
            ihp hboth.1 (by omega), ihs hboth.2 (by omega)]
    rotate_left 4 -- skip kdf, sym, trunc, var
    -- 10: kemPk
    · intro x ih1 hs hd
      simp only [pack_kemPk, safeTerm_kemPk, termDepth_kemPk, projTerm_kemPk] at hs hd ⊢
      by_cases h1 : x.sk = randTerm (cfg.baseA + 6) 64
      · simp only [h1, ↓reduceIte, tPqA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
        rw [gamma_kemPk, gamma_randTerm]; dsimp only [SN, realOpaqueSem]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.2.2.2.2.2.2.2.1]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : cfg.w.withOpk = true ∧ x.sk = randTerm 26 64
        · simp only [h2, and_self, ↓reduceIte, tOtB, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
          rw [gamma_kemPk, gamma_randTerm]; dsimp only [SN, realOpaqueSem]
          simp only [Nat.reduceEqDiff, ↓reduceIte, (hsig.2.2.2.2.2.2.2.2.2.2 h2.1).2.1]; rfl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : isFillKemPk cfg x.sk
          · simp only [h3, ↓reduceIte, tagTerm_gamma _ _ _ _ (fillPayload_gamma _ _ _ _)]
            rw [gamma_kemPk]; have h3eq := h3.2.1; dsimp only [SN, realOpaqueSem] at h3eq ⊢; rw [h3eq]
          · simp only [h3, ↓reduceIte, gamma_kemPk]
            by_cases h16 : x.sk = randTerm 16 64
            · rw [h16, projTerm_randTerm, gamma_randTerm, gamma_randTerm]
              dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
              simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte, hsig.2.2.2.2.1]
            · rcases hs with h16' | h1' | ⟨hw, h2'⟩ | hss
              · exact absurd h16' h16
              · exact absurd h1' h1
              · exact absurd ⟨hw, h2'⟩ h2
              · rw [ih1 hss (by omega)]
                by_cases hff : gamma cfg.interp cfg.SN cfg.gN x.sk = fillFresh 16 64
                · dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hff ⊢; simp only [hff, ↓reduceIte]
                  have heq : realKemPk (fillFresh 16 64) = cfg.w.kyberPk := by
                    by_contra hne; exact h3 ⟨h16, hff, hne⟩
                  rw [heq, h.hbobPub.hkemPk]
                · dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hff ⊢; simp only [hff, ↓reduceIte]
    rotate_left 2 -- skip kemEncap, kemSS
    -- 13: kemRej
    · intro x ih1 ih2 hs hd
      rw [safeTerm_kemRej] at hs; rw [termDepth_kemRej] at hd; rw [projTerm_kemRej]
      by_cases hfill : isFillKemRej cfg x.sk
      · simp only [hfill, ↓reduceIte, tagTerm_gamma _ _ _ _ (fillPayload_gamma _ _ _ _), gamma_kemRej]
      · simp only [hfill, ↓reduceIte, gamma_kemRej, ih2 hs.2 (by omega)]
        rcases hs.1 with h16 | hsk
        · rw [h16, projTerm_randTerm, gamma_randTerm, gamma_randTerm]
          dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
          simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte, hsig.2.2.2.2.1]
        · have hne16 : x.sk ≠ randTerm 16 64 := fun heq => by
            rw [heq, safeTerm_randTerm] at hsk; exact hsk.2.1 rfl
          have hneff : gamma cfg.interp cfg.SN cfg.gN x.sk ≠ fillFresh 16 64 :=
            fun hff => hfill ⟨hne16, hff⟩
          rw [ih1 hsk (by omega)]
          dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hneff ⊢; simp only [hneff, ↓reduceIte]
    rotate_left 1 -- skip vk
    -- 15: sign
    · intro x ih1 ih2 ih3 hs hd
      rw [safeTerm_sign] at hs; rw [projTerm_sign]
      by_cases h1 : x.pack = cfg.extraSigSpkA
      · simp only [h1, ↓reduceIte, tSigSpkA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
        unfold extraSigSpkA extraPubSpkA DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
        rw [gamma_sign_eq]; dsimp only [SN, realOpaqueSem]
        rw [gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_dhPk, gamma_randTerm]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.1, hsig.2.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.1]
        unfold vSigSpkA vSpkA ecKey pubBytes keygenSpkSec; rw [clamp_idempotent]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : x.pack = cfg.extraSigPqA
        · simp only [h2, ↓reduceIte, tSigPqA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
          unfold extraSigPqA extraPubPqA DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
          rw [gamma_sign_eq]; dsimp only [SN, realOpaqueSem]
          rw [gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_kemPk, gamma_randTerm]
          simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.1, hsig.2.2.2.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.2.2.1]; rfl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : cfg.w.withOpk = true ∧ x.pack = extraSigOtB
          · simp only [h3, and_self, ↓reduceIte, tSigOtB, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
            unfold extraSigOtB extraPubOtB DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
            rw [gamma_sign_eq]; dsimp only [SN, realOpaqueSem]
            rw [gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_kemPk, gamma_randTerm]
            simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.1,
              (hsig.2.2.2.2.2.2.2.2.2.2 h3.1).2.2, (hsig.2.2.2.2.2.2.2.2.2.2 h3.1).2.1]; rfl
          · simp only [h3, ↓reduceIte]
            by_cases h4 : isFillSign cfg x.nonce
            · simp only [h4, ↓reduceIte, tagTerm_gamma _ _ _ _ (fillPayload_gamma _ _ _ _), gamma_sign]
            · simp only [h4, ↓reduceIte]
              change gamma _ _ _
                (({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce,
                    msg := projTerm cfg x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack) = _
              rw [gamma_sign, gamma_sign]
              rcases hs with heq | heq | ⟨hw, heq⟩ | heq | heq | ⟨_, hs1, hs2, hs3⟩
              · exact absurd heq h1
              · exact absurd heq h2
              · exact absurd ⟨hw, heq⟩ h3
              · have hx_eq : x = {
                    sk := randTerm 5 32, nonce := randTerm 11 64,
                    msg := DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)) } :=
                  DY.BytesView.pack_inj.mp heq
                subst hx_eq
                have hbase10 : randTerm 10 32 ≠ randTerm cfg.baseA 32 := fun he => by
                  have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                  dsimp only at hts; unfold baseA at hts; split at hts <;> omega
                dsimp only [DY.Libsignal.PQXDH.encodeEC, DY.Libsignal.TripleRatchet.litByte]
                rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes, projTerm_dhPk]
                simp only [hbase10, ↓reduceIte, projTerm_randTerm]
                rw [gamma_randTerm, gamma_randTerm, gamma_randTerm, gamma_randTerm,
                    gamma_concat, gamma_concat, gamma_literalToBytes, gamma_literalToBytes,
                    gamma_dhPk, gamma_dhPk, gamma_randTerm, gamma_randTerm]
                dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
                simp only [Nat.reduceEqDiff, Prod.mk.injEq, ↓reduceIte, and_self, hsig.2.1, hsig.2.2.1, hsig.2.2.2.1]
              · have hx_eq : x = {
                    sk := randTerm 5 32, nonce := randTerm 17 64,
                    msg := DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)) } :=
                  DY.BytesView.pack_inj.mp heq
                subst hx_eq
                have hneA : randTerm 16 64 ≠ randTerm (cfg.baseA + 6) 64 := fun he => by
                  have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                  dsimp only at hts; unfold baseA at hts; split at hts <;> omega
                have hne26 : randTerm 16 64 ≠ randTerm 26 64 := fun he => by
                  have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he); dsimp only at hts; omega
                have hnf16 : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
                dsimp only [DY.Libsignal.PQXDH.encodeKEM, DY.Libsignal.TripleRatchet.litByte]
                rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes, projTerm_kemPk]
                simp only [hneA, hne26, hnf16, and_false, ↓reduceIte, projTerm_randTerm]
                rw [gamma_randTerm, gamma_randTerm, gamma_randTerm, gamma_randTerm,
                    gamma_concat, gamma_concat, gamma_literalToBytes, gamma_literalToBytes,
                    gamma_kemPk, gamma_kemPk, gamma_randTerm, gamma_randTerm]
                dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
                have h17ne11 : fillFresh 17 64 ≠ fillFresh 11 64 := by decide
                simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte, and_self,
                  hsig.2.1, hsig.2.2.2.2.1, hsig.2.2.2.2.2.1, h17ne11]
              · rw [termDepth_sign] at hd
                rw [ih1 hs1 (by omega), ih2 hs2 (by omega), ih3 hs3 (by omega)]
                have hne11 : x.nonce ≠ randTerm 11 64 := fun heq => by rw [heq, safeTerm_randTerm] at hs2; exact hs2.1 rfl
                have hne17 : x.nonce ≠ randTerm 17 64 := fun heq => by rw [heq, safeTerm_randTerm] at hs2; exact hs2.2.2.1 rfl
                have hgn11 : gamma cfg.interp cfg.SN cfg.gN x.nonce ≠ fillFresh 11 64 := fun h11 => h4 ⟨hne11, hne17, Or.inl h11⟩
                have hgn17 : gamma cfg.interp cfg.SN cfg.gN x.nonce ≠ fillFresh 17 64 := fun h17 => h4 ⟨hne11, hne17, Or.inr h17⟩
                dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hgn11 hgn17 ⊢
                simp only [hgn11, hgn17, ↓reduceIte]
    rotate_left 7 -- skip spqrInit..spqrChainKey
    -- 23: trWire
    · intro x ih1 ih2 ih3 hs hd
      have haddr : (projGhost cfg).addr (projTerm cfg x.pack) = cfg.gN.addr x.pack :=
        projGhost_addr_projTerm cfg h.hM hs hd
      rw [safeTerm_trWire] at hs; rw [termDepth_trWire] at hd
      rw [projTerm_trWire] at haddr ⊢
      rw [gamma_trWire, gamma_trWire, haddr, ih1 hs.1 (by omega), ih2 hs.2.1 (by omega), ih3 hs.2.2 (by omega)]
    -- All 15 pure-homomorphism constructors (concat, kdf, sym, trunc, var, kemEncap, kemSS, vk, spqr*)
    all_goals
      intro x
      first | intro ih1 ih2 ih3 hs hd | intro ih1 ih2 hs hd | intro ih1 hs hd
      simp only [pack_concat, pack_kdf, pack_sym, pack_trunc, pack_vk,
        safeTerm_concat, safeTerm_kdf, safeTerm_sym, safeTerm_trunc, safeTerm_var,
        safeTerm_kemEncap, safeTerm_kemSS, safeTerm_vk, safeTerm_spqrInit, safeTerm_spqrSendSt,
        safeTerm_spqrSendKey, safeTerm_spqrSendMsg, safeTerm_spqrRecvSt, safeTerm_spqrRecvKey,
        safeTerm_spqrChainKey,
        termDepth_concat, termDepth_kdf, termDepth_sym, termDepth_trunc, termDepth_var,
        termDepth_kemEncap, termDepth_kemSS, termDepth_vk, termDepth_spqrInit,
        termDepth_spqrSendSt, termDepth_spqrSendKey, termDepth_spqrSendMsg, termDepth_spqrRecvSt,
        termDepth_spqrRecvKey, termDepth_spqrChainKey,
        projTerm_concat, projTerm_kdf, projTerm_sym, projTerm_trunc, projTerm_var,
        projTerm_kemEncap, projTerm_kemSS, projTerm_vk, projTerm_spqrInit, projTerm_spqrSendSt,
        projTerm_spqrSendKey, projTerm_spqrSendMsg, projTerm_spqrRecvSt, projTerm_spqrRecvKey,
        projTerm_spqrChainKey,
        gamma_concat, gamma_kdf, gamma_sym, gamma_trunc, gamma_var, gamma_kemEncap, gamma_kemSS,
        gamma_vk, gamma_spqrInit, gamma_spqrSendSt, gamma_spqrSendKey, gamma_spqrSendMsg,
        gamma_spqrRecvSt, gamma_spqrRecvKey, gamma_spqrChainKey] at hs hd ⊢
      first
      | (rw [ih1 hs.1 (by omega), ih2 hs.2.1 (by omega), ih3 hs.2.2 (by omega)]; try rfl)
      | (rw [ih1 hs.1 (by omega), ih2 hs.2 (by omega)]; try rfl)
      | (rw [ih1 hs (by omega)]; try rfl)
  intro hs hd
  unfold gamma interp'; rw [gamma'_patchInterpForKeygen]; exact hstep t hs hd

/-- `(cfg.S0, projGhost cfg)` satisfies legacy `GhostAndSemMatchSetup` for `compRecordsReal cfg.interp' cfg.w`. -/
theorem ghostAndSemMatchSetup_projGhost (cfg : ProjCfg) (h : ProjHyps cfg)
    (hreal : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg cfg.interp) :
    GhostAndSemMatchSetup cfg.interp'
      (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal cfg.interp' cfg.w)
      cfg.S0 (projGhost cfg) := by
  have hsig := projHyps_sigma_base cfg h
  have hdecap := SetupBridge.bridgeSem_kemDecap_eq_kyberDecapsBytes hreal h.hbobPub.hkyberSk
  have hR := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_randomsAt cfg.interp' cfg.w
  have hPub := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_public cfg.interp' cfg.w
  have hOp := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_opaque cfg.interp' cfg.w
  have h17ne11 : fillFresh 17 64 ≠ fillFresh 11 64 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; rw [hR] at hp
    cases hw : cfg.w.withOpk
    · rw [hw] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [projGhost, Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal,
          PQXDHSpqrSetup.fresh, hsig.1, hsig.2.1, hsig.2.2.1, h.hikA, h.hikB, h.hspkB]
    · rw [hw] at hp
      simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
        simp [projGhost, Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal,
          PQXDHSpqrSetup.fresh, hsig.1, hsig.2.1, hsig.2.2.1, h.hikA, h.hikB, h.hspkB,
          (hsig.2.2.2.2.2.2.2.2.2.2 hw).1, h.hopkB hw]
  · intro t ht
    have hgp : ∀ u, gamma cfg.interp' cfg.S0 (projGhost cfg) u = gamma cfg.interp cfg.S0 (projGhost cfg) u :=
      fun u => by unfold gamma interp'; rw [gamma'_patchInterpForKeygen]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    unfold ProtocolSetup.spkSigTerm ProtocolSetup.pqpkPubTerm ProtocolSetup.pqpkSigTerm at ht
    rcases ht with rfl | rfl | rfl
    · rw [hOp.1, hPub.1, hgp]
      unfold DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
      rw [gamma_sign_eq, gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_dhPk, gamma_randTerm]
      dsimp only [S0, bridgeSem, projGhost]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, ↓reduceIte, and_self, hsig.2.1, hsig.2.2.1, h.hikB, h.hspkB]
      have hcl : clamp cfg.w.spk = cfg.w.spk := by rw [← h.hspkB]; unfold keygenSpkSec; exact clamp_idempotent _
      rw [hcl, show ofByteArray ⟨#[DY.Libsignal.PQXDH.ecKeyType]⟩ ++
        (cfg.interp x25519PublicKeySymbol [cfg.w.spk]).getD [] = ecKey (pubBytes cfg.interp cfg.w.spk) by
        simp [ecKey, pubBytes, hcl, ofByteArray, DY.Libsignal.PQXDH.ecKeyType]]
      exact h.hbobPub.hspkSig
    · rw [hOp.2.1, hPub.2.1, hgp, gamma_kemPk, gamma_randTerm]
      dsimp only [S0, bridgeSem, projGhost]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte]; exact h.hbobPub.hkemPk
    · rw [hOp.2.2, hPub.2.2, hgp]
      unfold DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
      rw [gamma_sign_eq, gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_kemPk, gamma_randTerm]
      dsimp only [S0, bridgeSem, projGhost]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte, and_self, hsig.2.1, h.hikB, h17ne11, h.hbobPub.hkemPk]
      exact h.hbobPub.hkpkSig
  · intro ct
    have hsec4 : DY.Libsignal.Composed.Refinement.secretBytes
        (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal cfg.interp' cfg.w) 4 =
        fillFresh 16 64 := by
      rw [DY.Libsignal.Composed.Refinement.secretBytes, hR]
      cases cfg.w.withOpk <;>
        simp [Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal, PQXDHSpqrSetup.fresh]
    rw [hsec4]; exact hdecap ct

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
