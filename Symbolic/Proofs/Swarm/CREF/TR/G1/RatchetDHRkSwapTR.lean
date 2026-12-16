/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Ratchet-Key Replacement Witnesses for Non-`TermShapeId` Ratchet Keys

Defines `rkWrapVariant` and constructs replacement peer ratchet keys `theirPk_c` satisfying
`TermShapeId` and preserving concrete `gamma` semantics for DH and `createChain` seeds when a
received message carries a non-`TermShapeId` ratchet key (`seed_attackerKnows_or_termShapeId_of_authenticDecryptRep`,
`ratchetDH_rkSwap_seed_known_of_seed_attackerKnows`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.Libsignal.Refinement (x25519AgreementSymbol)

cref_open
abbrev SpqrSem := OpaqueSymbolSemantics

open DY DY.Comparse DY.DiffieHellman DY.Literal DY.X25519
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg trMsgKeys)
open DY.Libsignal.TripleRatchet (createChain consumeMessageKey computeMac findRecvChain chainKeyAt
  kdfRk hmac hkdfBlock1 hkdfBlock2 kdfCk lit litByte)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvRep

/-! ## `rkWrapVariant` and `gamma` preservation -/

private def rkWrapVariant (rk₀ k_c : DY.Bytes) : DY.Bytes :=
  match rk₀.view? DY.X25519.Variant.SubF with
  | none => k_c
  | some v => DY.X25519.x25519TorsionVariant k_c v.variation v.torsion

private theorem x25519Key_of_view_variant_none_rks {pk : DY.Bytes}
    (h : pk.view? DY.X25519.Variant.SubF = none) : DY.X25519.normalizeX25519Key pk = pk := by
  unfold DY.X25519.normalizeX25519Key; rw [h]

private theorem gamma_variant_pack_rks (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (v : DY.X25519.Variant.SubF DY.Bytes) :
    gamma i S g v.pack =
      variantBytes (DY.Libsignal.Refinement.torsionShift i (gamma i S g v.key) v.torsion)
        v.variation := by
  unfold gamma gamma'; rw [DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g)]; rfl

private theorem gamma_dhPk_raw_rks (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (sk : DY.Bytes) :
    gamma i S g (DY.DiffieHellman.dhPk sk) =
      (i DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (gamma i S g sk)]).getD [] := by
  unfold gamma gamma'
  rw [show DY.DiffieHellman.dhPk sk = ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)]
  rfl

private theorem gamma_dh_raw_rks (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (pk sk : DY.Bytes) :
    gamma i S g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) =
      (i x25519AgreementSymbol [clamp (gamma i S g sk), gamma i S g pk]).getD [] := by
  unfold gamma gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl

private theorem gamma_dh_eq_rks (i : ExternInterpretation) (hEq : ExternCryptoLawsHold i)
    (S : SpqrSem) (g : Ghost) (pk sk : DY.Bytes) :
    gamma i S g (DY.DiffieHellman.dh pk sk) =
      (i x25519AgreementSymbol [clamp (gamma i S g sk), gamma i S g pk]).getD [] := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq; rw [heq] at hv; simp only at hv; subst hv
    split
    · rw [gamma_dh_raw_rks]
    · rw [gamma_dh_raw_rks]
      show (i x25519AgreementSymbol [clamp (gamma i S g sk2),
          gamma i S g (DY.DiffieHellman.dhPk sk)]).getD [] =
        (i x25519AgreementSymbol [clamp (gamma i S g sk),
          gamma i S g (DY.DiffieHellman.dhPk sk2)]).getD []
      rw [gamma_dhPk_raw_rks, gamma_dhPk_raw_rks,
        hEq.x25519_agreement_commutes (clamp (gamma i S g sk2)) (clamp (gamma i S g sk))]
  · rw [gamma_dh_raw_rks]

private theorem gamma_chainKeyAt_congr_rks (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) :
    ∀ (n : Nat) {ck₁ ck₂ : DY.Bytes}, gamma i S g ck₁ = gamma i S g ck₂ →
      gamma i S g (chainKeyAt ck₁ n) = gamma i S g (chainKeyAt ck₂ n)
  | 0, _, _, hck => hck
  | n + 1, _, _, hck =>
    gamma_chainKeyAt_congr_rks i S g n (by unfold kdfCk; rw [gamma_hmac_tr, gamma_hmac_tr, hck])

private theorem rkSwap_seed_known_of_inner
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move)
    (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed k_c : DY.Bytes)
    (hfind : findRecvChain st₀.recv msg₀.ratchetKey = none) (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hvar : ∀ v : DY.X25519.Variant.SubF DY.Bytes,
      msg₀.ratchetKey.view? DY.X25519.Variant.SubF = some v → ¬(v.variation = 0 ∧ v.torsion = 0))
    (hrk_ak : st₀.rk.AttackerKnows (runTraceMoves r₀ ms))
    (hk_sid : TermShapeId k_c) (hk_ak : k_c.AttackerKnows (runTraceMoves r₀ ms))
    (hk_view : k_c.view? DY.X25519.Variant.SubF = none)
    (hk_gam : gamma interpretation S g k_c =
      gamma interpretation S g (DY.X25519.normalizeX25519Key msg₀.ratchetKey))
    (hdh_ak : (DiffieHellman.dh k_c st₀.dhs).AttackerKnows (runTraceMoves r₀ ms)) :
    let theirPk_c := rkWrapVariant msg₀.ratchetKey k_c
    let seed_c := (kdfCk (chainKeyAt (createChain st₀.rk theirPk_c st₀.dhs).2 msg₀.counter.toNat)).2
    TermShapeId theirPk_c ∧ theirPk_c.AttackerKnows (runTraceMoves r₀ ms) ∧
    gamma interpretation S g theirPk_c = gamma interpretation S g msg₀.ratchetKey ∧
    seed_c.AttackerKnows (runTraceMoves r₀ ms) ∧
    gamma interpretation S g seed_c = gamma interpretation S g mkSeed := by
  intro theirPk_c seed_c
  have hnorm_k := x25519Key_of_view_variant_none_rks hk_view
  have ⟨hxkey, hgam_rk, hsid_rk, hak_rk⟩ :
      DY.X25519.normalizeX25519Key theirPk_c = k_c ∧
      gamma interpretation S g theirPk_c = gamma interpretation S g msg₀.ratchetKey ∧
      TermShapeId theirPk_c ∧ theirPk_c.AttackerKnows (runTraceMoves r₀ ms) := by
    have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF msg₀.ratchetKey
    dsimp only [theirPk_c, rkWrapVariant]
    cases hview : msg₀.ratchetKey.view? DY.X25519.Variant.SubF with
    | none =>
      exact ⟨hnorm_k, by rwa [x25519Key_of_view_variant_none_rks hview] at hk_gam, hk_sid, hk_ak⟩
    | some v =>
      dsimp only; rw [hview] at hv; dsimp only at hv
      have hne := hvar v hview
      have hx0 : DY.X25519.normalizeX25519Key msg₀.ratchetKey = v.key := by
        unfold DY.X25519.normalizeX25519Key; rw [hview]
      refine ⟨?_, ?_, ?_,
        DY.Bytes.AttackerKnows.prove X25519.x25519Variant.attackerKnowledge _ _
          ⟨k_c, v.variation, v.torsion, rfl, hk_ak⟩⟩
      · unfold DY.X25519.x25519TorsionVariant; simp only [hne, ↓reduceIte]
        unfold DY.X25519.normalizeX25519Key
        rw [DY.BytesView.view_pack (SubF := DY.X25519.Variant.SubF)]; exact hnorm_k
      · unfold DY.X25519.x25519TorsionVariant; simp only [hne, ↓reduceIte]
        rw [← hv, gamma_variant_pack_rks, gamma_variant_pack_rks, hnorm_k, hk_gam, hx0]
      · unfold DY.X25519.x25519TorsionVariant; simp only [hne, ↓reduceIte]
        intro i S' g'; rw [shape_variant_pack_sid, termShapeId_x25519Key hk_sid i S' g']
  have hprk_ak := KdfExtract.attacker_knows_kdfExtract _ _ (runTraceMoves r₀ ms) hrk_ak (hxkey.symm ▸ hdh_ak)
  have hseed_ak := KdfExtract.attacker_knows_kdfExtract _ (litByte 0x01) (runTraceMoves r₀ ms)
    (attackerKnows_chainKeyAt_srk msg₀.counter.toNat (attackerKnows_createChain_of_prk hprk_ak).2)
    (Literal.attacker_knows_literalToBytes _ _)
  have hdh_gam : gamma interpretation S g (DiffieHellman.dh (DY.X25519.normalizeX25519Key theirPk_c) st₀.dhs) =
      gamma interpretation S g (DiffieHellman.dh (DY.X25519.normalizeX25519Key msg₀.ratchetKey) st₀.dhs) := by
    rw [gamma_dh_eq_rks interpretation hEq S g, gamma_dh_eq_rks interpretation hEq S g, hxkey, hk_gam]
  have hckr_gam : gamma interpretation S g (createChain st₀.rk theirPk_c st₀.dhs).2 =
      gamma interpretation S g (createChain st₀.rk msg₀.ratchetKey st₀.dhs).2 := by
    dsimp only [createChain, DY.X25519.agree, kdfRk]
    exact gamma_hkdfBlock2_eq interpretation S g _
      (by rw [gamma_hmac_tr, gamma_hmac_tr, hdh_gam])
  refine ⟨hsid_rk, hak_rk, hgam_rk, hseed_ak, ?_⟩
  rw [recvSeed_eq_of_findRecvChain_none hfind hseed]
  dsimp only [seed_c, kdfCk]
  rw [gamma_hmac_tr, gamma_hmac_tr,
    gamma_chainKeyAt_congr_rks interpretation S g msg₀.counter.toNat hckr_gam]

/-! ## Unified replacement witness from seed shape equality -/

theorem ratchetKey_attackerKnows_of_recvRepresentations (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (b : HwBytes)
    {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) :
    msg₀.ratchetKey.AttackerKnows (runTraceMoves r₀ ms) := by
  obtain ⟨x, hsplit, _, hpack, hrk_eq, _, _⟩ := parseTrSignalMsg_unpack hparse₀
  have hsp_ak := Concat.attacker_knows_split t₀ (t₀.length - Trunc.trunc8Length)
    (runTraceMoves r₀ ms) ht₀.1
  rw [hsplit] at hsp_ak
  exact hrk_eq ▸ DY.Bytes.AttackerKnows.prove TrWire.trWireMsgArg.attackerKnowledge
    x.senderRatchetKey (runTraceMoves r₀ ms) ⟨x, hpack ▸ hsp_ak.1, .inl rfl⟩

/-- From `AuthenticDecryptRep`, concludes either `mkSeed.AttackerKnows` or
`TermShapeId msg₀.ratchetKey`. -/
theorem seed_attackerKnows_or_termShapeId_of_authenticDecryptRep
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost)
    (ms : List Move) (b ptext : HwBytes) (msg₀ : TRSignalMsg) (st₀ : TRState)
    (mkSeed k_own : DY.Bytes) (hreach : ReachableTrace (runTraceMoves r₀ ms))
    (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hAuth : AuthenticDecryptRep interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed k_own) :
    mkSeed.AttackerKnows (runTraceMoves r₀ ms) ∨
    (TermShapeId msg₀.ratchetKey ∧
      AuthenticDecryptRep interpretation r₀ S g ms b ptext msg₀ st₀ mkSeed k_own) := by
  have ⟨t', msg', _, pqSalt, _, ht'_ak, _, _, _, hparse', _, hrk_eq, _, _, hmac_eq, _, _⟩ := hAuth
  obtain ⟨ck, hseed_kdf⟩ := recvSeed_eq_some_kdfExtract hseed
  rcases messageDecrypt_dhPk_or_seed_attackerKnows hreach ht'_ak hparse' hmac_eq hseed_kdf with
    ⟨t_a, hrk_dhPk⟩ | hmk_ak
  · exact .inr ⟨hrk_eq ▸ hrk_dhPk ▸ termShapeId_dhPk (termShapeId_randTerm32 t_a), hAuth⟩
  · exact .inl hmk_ak

/-! ## `TrStatesShapeId`-free replacement witnesses -/

private theorem dh_ne_pack_rks {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (pk sk : DY.Bytes) (x : SubF DY.Bytes)
    (hnone : (BytesView.pack x : DY.Bytes).view? DY.DiffieHellman.Dh.SubF = none) :
    DiffieHellman.dh pk sk ≠ BytesView.pack x := fun h => by
  have hdh : ∃ v : DY.DiffieHellman.Dh.SubF DY.Bytes,
      (DiffieHellman.dh pk sk).view? DY.DiffieHellman.Dh.SubF = some v := by
    unfold DiffieHellman.CanDH.dh instCanDHBytes; dsimp only
    rcases pk.view? DY.DiffieHellman.DhPk.SubF with _ | _
    · exact ⟨_, DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF) _⟩
    · dsimp only; split <;> exact ⟨_, DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF) _⟩
  obtain ⟨v, hv⟩ := hdh; rw [h, hnone] at hv; cases hv

unseal DY.Bytes in
private theorem kdfRkSafe_peel_litByte_exact {T : ExecTrace} {ck : DY.Bytes} {b : UInt8}
    (hu : KdfRkSafe T (KdfExtract.kdfExtract ck (litByte b))) : KdfRkSafe T ck := by
  generalize hx : KdfExtract.kdfExtract ck (litByte b) = x at hu
  have hview : DY.Bytes.view? x DY.KdfExtract.KdfExtract.SubF = some { salt := ck, ikm := litByte b } := by
    rw [← hx]; exact DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF) _
  cases hu with
  | atom _ _ _ hk _ _ _ _ _ _ _ => rw [hk] at hview; cases hview
  | kdfExtract_ak _ _ hs_safe _ => exact (kdfExtract_inj_rk hx).1 ▸ hs_safe
  | kdfExtract_01 hs_safe | kdfExtract_02 hs_safe => exact (kdfExtract_inj_rk hx).1 ▸ hs_safe
  | kdfExtract_rk hi _ => exact (literal_ne_concat _ _ _ ((kdfExtract_inj_rk hx).2.trans hi)).elim
  | kdfExtract_dhPk h | kdfExtract_step h =>
    rcases h with ⟨_, _, _, _, _, _, heq⟩
    exact (literal_ne_concat _ _ _ (kdfExtract_inj_rk (hx.trans heq)).2).elim
  | kdfExtract_pqxdh23 h =>
    rcases h with ⟨_, hi | hi⟩ <;> exact (literal_ne_concat _ _ _ ((kdfExtract_inj_rk hx).2.trans hi)).elim
  | kdfExtract_alice h =>
    rcases h with ⟨_, _, _, heq⟩
    exact (literal_ne_concat _ _ _ (kdfExtract_inj_rk (hx.trans heq)).2).elim
  | _ =>
    try dsimp only [dhPk, DY.PQKem.kemPk, Concat.concat, DY.SymEnc.symEnc] at hview
    rw [DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF _] at hview; cases hview

private theorem kdfRkSafe_peel_chainKeyAt_exact {T : ExecTrace} :
    ∀ (k : Nat) {ck : DY.Bytes}, KdfRkSafe T (chainKeyAt ck k) → KdfRkSafe T ck
  | 0, _, hu => hu
  | k + 1, _, hu => kdfRkSafe_peel_litByte_exact (kdfRkSafe_peel_chainKeyAt_exact k hu)

unseal DY.Bytes in
private theorem kdfRkSafe_peel_createChain_snd_exact (i : ExternInterpretation) (S : SpqrSem)
    (g : Ghost) {T : ExecTrace} {st₀ : TRState} {msg₀ : TRSignalMsg}
    (hu : KdfRkSafe T (createChain st₀.rk msg₀.ratchetKey st₀.dhs).2)
    (hst₀ : StRkDhsInv T T.length st₀) (hnrk : ¬TermShapeId msg₀.ratchetKey) :
    (hmac st₀.rk (DiffieHellman.dh (X25519.normalizeX25519Key msg₀.ratchetKey) st₀.dhs)).AttackerKnows T := by
  have hnr₀ : NotRandDhPkShape i S g (X25519.normalizeX25519Key msg₀.ratchetKey) :=
    notRandDhPkShape_of_not_termShapeId i S g fun h => hnrk (termShapeId_of_termShapeId_x25519Key h)
  let prk₀ := hmac st₀.rk (DiffieHellman.dh (X25519.normalizeX25519Key msg₀.ratchetKey) st₀.dhs)
  let info2 := Concat.concat (hkdfBlock1 prk₀ (lit "WhisperRatchet"))
    (Concat.concat (lit "WhisperRatchet") (litByte 2))
  change KdfRkSafe T (KdfExtract.kdfExtract prk₀ info2) at hu
  generalize hx : KdfExtract.kdfExtract prk₀ info2 = x at hu
  have hview : DY.Bytes.view? x DY.KdfExtract.KdfExtract.SubF = some { salt := prk₀, ikm := info2 } := by
    rw [← hx]; exact DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF) _
  cases hu with
  | atom _ _ _ hk _ _ _ _ _ _ _ => rw [hk] at hview; cases hview
  | kdfExtract_ak hs_ak _ _ _ => change prk₀.AttackerKnows T; rw [(kdfExtract_inj_rk hx).1]; exact hs_ak
  | kdfExtract_01 _ | kdfExtract_02 _ =>
    exact (literal_ne_concat _ _ _ (kdfExtract_inj_rk hx).2.symm).elim
  | kdfExtract_rk hi _ =>
    exact (literal_ne_concat _ _ _ (concat_injective ((kdfExtract_inj_rk hx).2.trans hi)).2.symm).elim
  | kdfExtract_dhPk h =>
    rcases h with ⟨_, _, _, t_a, _, _, heq⟩
    have hdh_eq := (kdfExtract_inj_rk (kdfExtract_inj_rk (hx.trans heq)).1).2
    rcases hst₀ with ⟨_, _, _, hdhs₀, _⟩; rw [hdhs₀] at hdh_eq
    have hnr_a := (dh_shape_eq_of_notRandDhPkShape i S g hnr₀
      (congrArg (fun u => (gamma' i S g u).shape) hdh_eq.symm)).1
    rw [x25519Key_of_view_variant_none_rks
      (show (dhPk (randTerm t_a 32)).view? DY.X25519.Variant.SubF = none from
        DY.BytesView.view?_pack_eq_none _ ({ sk := _ } : DY.DiffieHellman.DhPk.SubF _))] at hnr_a
    exact (not_notRandDhPkShape_dhPk_randTerm32 i S g t_a hnr_a).elim
  | kdfExtract_step h =>
    rcases h with ⟨_, _, _, _, hlt, _, heq⟩
    obtain ⟨hrk_eq, hdh_eq⟩ := kdfExtract_inj_rk (kdfExtract_inj_rk (hx.trans heq)).1
    rcases hst₀ with ⟨_, _, _, hdhs₀, ⟨_, hrk₀⟩ | ⟨_, _, hrk₀⟩⟩
    · rw [hrk₀] at hrk_eq
      exact (DY.BytesView.pack_ne_pack_of_proj_none (F1 := DY.KdfExtract.KdfExtract.SubF)
        (F2 := DY.Random.SubF) hrk_eq.symm).elim
    · rw [hdhs₀] at hdh_eq; rw [hrk₀] at hrk_eq
      obtain ⟨hpk_nr, ht_new⟩ := dh_shape_eq_of_notRandDhPkShape i S g hnr₀
        (congrArg (fun u => (gamma' i S g u).shape) hdh_eq.symm)
      have hdh_old_eq := (kdfExtract_inj_rk (kdfExtract_inj_rk hrk_eq).1).2
      have ht_old := (dh_shape_eq_of_notRandDhPkShape i S g hpk_nr
        (congrArg (fun u => (gamma' i S g u).shape) hdh_old_eq)).2
      omega
  | kdfExtract_pqxdh23 h =>
    rcases h with ⟨_, hi | hi⟩ <;>
      exact (pqxdhLabel_ne_whisperRatchet_rk
        (concat_injective (concat_injective ((kdfExtract_inj_rk hx).2.trans hi)).2).1.symm).elim
  | kdfExtract_alice h =>
    rcases h with ⟨_, _, _, heq⟩
    have hrk_eq := (kdfExtract_inj_rk (kdfExtract_inj_rk (hx.trans heq)).1).1
    rcases hst₀ with ⟨_, _, _, _, ⟨_, hrk₀⟩ | ⟨_, _, hrk₀⟩⟩
    · rw [hrk₀] at hrk_eq
      exact (DY.BytesView.pack_ne_pack_of_proj_none (F1 := DY.KdfExtract.KdfExtract.SubF)
        (F2 := DY.Random.SubF) hrk_eq.symm).elim
    · rw [hrk₀] at hrk_eq
      exact (pqxdhLabel_ne_whisperRatchet_rk
        (concat_injective (kdfExtract_inj_rk hrk_eq).2).1.symm).elim
  | _ =>
    try dsimp only [dhPk, DY.PQKem.kemPk, Concat.concat, DY.SymEnc.symEnc] at hview
    rw [DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF _] at hview; cases hview

/-- Produces the replacement witness `(theirPk_c, seed_c)` directly from
`mkSeed.AttackerKnows (runTraceMoves r₀ ms)` without assuming `TrStatesShapeId`. -/
theorem ratchetDH_rkSwap_seed_known_of_seed_attackerKnows
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move)
    (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed : DY.Bytes)
    (hreach : ReachableTrace (runTraceMoves r₀ ms))
    (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hfind : findRecvChain st₀.recv msg₀.ratchetKey = none)
    (hrkK : msg₀.ratchetKey.AttackerKnows (runTraceMoves r₀ ms))
    (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hmk_ak : mkSeed.AttackerKnows (runTraceMoves r₀ ms)) :
    ∃ theirPk_c : DY.Bytes,
      let seed_c := (kdfCk (chainKeyAt (createChain st₀.rk theirPk_c st₀.dhs).2 msg₀.counter.toNat)).2
      TermShapeId theirPk_c ∧ theirPk_c.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g theirPk_c = gamma interpretation S g msg₀.ratchetKey ∧
      seed_c.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g seed_c = gamma interpretation S g mkSeed := by
  by_cases hrk_sid : TermShapeId msg₀.ratchetKey
  · refine ⟨msg₀.ratchetKey, hrk_sid, hrkK, rfl, ?_, ?_⟩ <;>
      rw [← recvSeed_eq_of_findRecvChain_none hfind hseed]
    exact hmk_ak
  · let T := runTraceMoves r₀ ms
    obtain ⟨p₀, idx₀, hstored₀⟩ := trStateStoredAt_of_mem_availableStates hst₀
    have hst₀_safe : StSafeRk T T.length st₀ := (JRk_reachable hreach (Trace.le_refl T)).2.1 p₀ st₀ idx₀ hstored₀
    have hmk_safe := kdfRkSafe_of_attackerKnows_reachable hreach hmk_ak
    rw [recvSeed_eq_of_findRecvChain_none hfind hseed] at hmk_safe
    have hprk_ak := kdfRkSafe_peel_createChain_snd_exact interpretation S g
      (kdfRkSafe_peel_chainKeyAt_exact msg₀.counter.toNat (kdfRkSafe_peel_litByte_exact hmk_safe))
      hst₀_safe.1 hrk_sid
    have ⟨hrk_ak, hdh_ak⟩ : st₀.rk.AttackerKnows T ∧
        (DiffieHellman.dh (X25519.normalizeX25519Key msg₀.ratchetKey) st₀.dhs).AttackerKnows T := by
      rcases macKdfSafe_c_kdfExtract_inv r₀ ms st₀.rk _ hreach hprk_ak with
        h | h | h | h | ⟨_, h | h | h⟩
      · exact h
      · exact (dh_ne_pack_rks _ _ ({ lit := _ } : DY.Literal.Literal.SubF _)
          (DY.BytesView.view?_pack_eq_none _ _) h).elim
      · exact (dh_ne_pack_rks _ _ ({ lit := _ } : DY.Literal.Literal.SubF _)
          (DY.BytesView.view?_pack_eq_none _ _) h).elim
      all_goals exact (dh_ne_pack_rks _ _ ({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF _)
        (DY.BytesView.view?_pack_eq_none _ _) h).elim
    have hvar : ∀ v : DY.X25519.Variant.SubF DY.Bytes,
        msg₀.ratchetKey.view? DY.X25519.Variant.SubF = some v → ¬(v.variation = 0 ∧ v.torsion = 0) :=
      fun v hv => (variant_variation_ne_zero_of_attackerKnows_reachable_peel hreach hrkK v hv).1
    rcases hst₀_safe.1 with ⟨_, t₀, _, hdhs₀, _⟩; rw [hdhs₀] at hdh_ak
    rcases dh_not_termShapeId_attackerKnows_cases interpretation S g hreach hrkK hdh_ak rfl with
      hdhs_ak | ⟨hdhPk_dhs_ak, a₀, hk_eq, _⟩
    · let k_c := litOf (gamma interpretation S g (DY.X25519.normalizeX25519Key msg₀.ratchetKey))
      exact ⟨_, rkSwap_seed_known_of_inner interpretation hEq r₀ S g ms msg₀ st₀ mkSeed k_c
        hfind hseed hvar hrk_ak (termShapeId_litOf _) (knows_litOf _ T)
        (DY.BytesView.view?_pack_eq_none _ ({ lit := _ } : DY.Literal.Literal.SubF _))
        (DY.Libsignal.Composed.Refinement.gamma_litOf interpretation S g _)
        (DiffieHellman.attacker_knows_dh k_c st₀.dhs T (knows_litOf _ T) (hdhs₀ ▸ hdhs_ak))⟩
    · let a_c := litOf (gamma interpretation S g a₀)
      let k_c := dhPk a_c
      exact ⟨_, rkSwap_seed_known_of_inner interpretation hEq r₀ S g ms msg₀ st₀ mkSeed k_c
        hfind hseed hvar hrk_ak (termShapeId_dhPk (termShapeId_litOf _))
        (DiffieHellman.attacker_knows_dhPk a_c T (knows_litOf _ T))
        (DY.BytesView.view?_pack_eq_none _ ({ sk := a_c } : DY.DiffieHellman.DhPk.SubF _))
        (by rw [hk_eq, gamma_dhPk_raw_rks, gamma_dhPk_raw_rks,
              DY.Libsignal.Composed.Refinement.gamma_litOf])
        (by rw [show k_c = dhPk a_c from rfl, DiffieHellman.dh_commutes]
            exact DiffieHellman.attacker_knows_dh (dhPk st₀.dhs) a_c T
              (hdhs₀ ▸ hdhPk_dhs_ak) (knows_litOf _ T))⟩

end Symbolic.Swarm.CREF.TR.G1
