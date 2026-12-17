/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.X25519 -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.Trace.Basic
import DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.DyWP.ComposedWP

/-!
# `Pub` Constructor Inversions, Attacker-Knowledge Closure, and Bundle Origin

Proves constructor inversions and attacker-knowledge closure for `Pub` on `SpqrInv` traces,
establishes `CompExposure` domain separation and per-block `pqxdhKdf` inversion, and proves
honest identity-key secrecy (`pub_IK`) and prekey bundle signature origin (`bundleOK_of_verify`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion

/-! ## `HandshakeKeysAt` Shape and `CompExposure.exists_kdfExtract` -/

namespace CompPubInv

theorem handshakeKeysAt_eq_pqxdhKdf {tr : ExecTrace} (hinv : SpqrInv tr) {j : Nat}
    {keys : HandshakeKeys} (hkeys : HandshakeKeysAt tr j keys) :
    ∃ ikm, keys = pqxdhKdf ikm := by
  rcases hkeys with ⟨_, _, _, _, _, _, _, ⟨_, _, hA⟩ | ⟨_, _, hB⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, hagr, _⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hA
    exact ⟨_, congrArg Prod.snd hagr⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkeys_eq, _, _⟩ :=
      hinv.bobDone _ _ _ _ _ _ _ _ _ _ _ hB
    exact ⟨_, hkeys_eq⟩

theorem _root_.Symbolic.Swarm.COMPOSED.CompInv.CompExposure.exists_kdfExtract
    {tr : ExecTrace} (hinv : SpqrInv tr) {b : Bytes}
    (h : CompExposure tr b) : ∃ s m, b = KdfExtract.kdfExtract s m := by
  cases h with
  | pqr hexp | ck0 hexp =>
    obtain ⟨_, _, _, hk, _⟩ := hexp
    obtain ⟨_, rfl⟩ := handshakeKeysAt_eq_pqxdhKdf hinv hk; exact ⟨_, _, rfl⟩
  | ckStep _ _ => rw [chainKeyAt_succ_eq_kdfCk_fst]; exact ⟨_, _, rfl⟩
  | rkRatchet _ _ _ | seedCk _ _ | seedRatchet _ _ _ => exact ⟨_, _, rfl⟩
  | @chainRatchet _ _ n _ _ _ _ _ _ =>
    cases n with
    | zero => exact ⟨_, _, rfl⟩
    | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst]; exact ⟨_, _, rfl⟩

/-! ## `Pub` Constructor Inversions -/

section PubInversions
unseal Bytes

local macro "pub_contra" hq:ident : tactic =>
  `(tactic| (
    try dsimp [rnd, Literal.literalToBytes, Concat.concat, Concat.CanConcat.concat,
      KdfExtract.kdfExtract, KdfExtract.CanKdfExtract.kdfExtract,
      Trunc.trunc8, Trunc.CanTrunc8.trunc8, TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg,
      SymEnc.symEnc, SymEnc.CanSymEnc.symEnc, DiffieHellman.dhPk, DiffieHellman.CanDH.dhPk,
      PQKem.kemPk, PQKem.CanPQKem.kemPk, PQKem.kemEncap, PQKem.CanPQKem.kemEncap,
      Signature.vk, Signature.sign, Signature.CanSign.sign, Spqr.spqrInit, Spqr.spqrChainKey] at $hq:ident
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none $hq:ident)))

local macro "pub_exp_contra" hinv:ident hexp:ident hq:ident : tactic =>
  `(tactic| (obtain ⟨_, _, heq⟩ := ($hexp:ident).exists_kdfExtract $hinv:ident; rw [heq] at $hq:ident; pub_contra $hq:ident))

theorem Pub.inv_rand {tr : ExecTrace} (hinv : SpqrInv tr) {t n : Nat} (h : Pub tr (rnd t n)) :
    RandExposed tr (rnd t n) := by
  generalize hq : rnd t n = q at h
  cases h with
  | rand hr => obtain ⟨rfl, rfl⟩ := rnd_inj hq; exact hr
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_cat {tr : ExecTrace} (hinv : SpqrInv tr) {l r : Bytes}
    (h : Pub tr (Concat.concat l r)) : Pub tr l ∧ Pub tr r := by
  generalize hq : Concat.concat l r = q at h
  cases h with
  | cat hl hr => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hl, hr⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_kdf {tr : ExecTrace} {s m : Bytes} (h : Pub tr (KdfExtract.kdfExtract s m)) :
    CompExposure tr (KdfExtract.kdfExtract s m) ∨ (Pub tr s ∧ Pub tr m) := by
  generalize hq : KdfExtract.kdfExtract s m = q at h
  cases h with
  | exp hexp => subst hq; exact .inl hexp
  | kdf hs hm => obtain ⟨rfl, rfl⟩ := kdfExtract_inj hq; exact .inr ⟨hs, hm⟩
  | _ => pub_contra hq

theorem Pub.inv_trunc {tr : ExecTrace} (hinv : SpqrInv tr) {m : Bytes}
    (h : Pub tr (Trunc.trunc8 m)) : Pub tr m ∨ HonestMac tr m := by
  generalize hq : Trunc.trunc8 m = q at h
  cases h with
  | trunc hm => exact .inl (Trunc.trunc8_inj _ _ hq ▸ hm)
  | truncHonest hm => exact .inr (Trunc.trunc8_inj _ _ hq ▸ hm)
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_dhPk {tr : ExecTrace} (hinv : SpqrInv tr) {sk : Bytes}
    (h : Pub tr (dhPk sk)) : DhClass tr sk ∨ Pub tr sk := by
  generalize hq : dhPk sk = q at h
  cases h with
  | dhPub hdh => exact .inl (dhPk_inj hq ▸ hdh)
  | dhPubK hsk => exact .inr (dhPk_inj hq ▸ hsk)
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_dhPack {tr : ExecTrace} (hinv : SpqrInv tr) {sk pk : Bytes}
    (h : Pub tr ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)) :
    Pub tr sk ∨ ∃ s, pk = dhPk s ∧ Pub tr s := by
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack = q at h
  cases h with
  | dhSk _ _ hsk => cases DY.BytesView.pack_inj.mp hq; exact .inl hsk
  | dhPeer _ s hs => cases DY.BytesView.pack_inj.mp hq; exact .inr ⟨s, rfl, hs⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_kemPk {tr : ExecTrace} (hinv : SpqrInv tr) {sk : Bytes}
    (h : Pub tr (kemPk sk)) : PQClass tr sk ∨ Pub tr sk := by
  generalize hq : kemPk sk = q at h
  cases h with
  | kemPub hpq => exact .inl (kemPk_inj hq ▸ hpq)
  | kemPubK hsk => exact .inr (kemPk_inj hq ▸ hsk)
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

private theorem Pub.inv_sign {tr : ExecTrace} (hinv : SpqrInv tr) {sk nonce msg : Bytes}
    (h : Pub tr (Signature.sign sk nonce msg)) : Pub tr sk ∨ HonestSig tr sk msg := by
  generalize hq : Signature.sign sk nonce msg = q at h
  cases h with
  | sig _ _ hsk => obtain ⟨rfl, rfl, rfl⟩ := sign_inj hq; exact .inl hsk
  | sigHonest _ _ hsig => obtain ⟨rfl, rfl, rfl⟩ := sign_inj hq; exact .inr hsig
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_trWire {tr : ExecTrace} (hinv : SpqrInv tr)
    {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation}
    (h : Pub tr (TrWire.trWireMsg v rk c pc ct pq ev)) :
    Pub tr rk ∧ Pub tr ct ∧ Pub tr pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | trWire hrk hct hpq =>
    dsimp [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg] at hq
    cases DY.BytesView.pack_inj.mp hq; exact ⟨hrk, hct, hpq⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_enc {tr : ExecTrace} (hinv : SpqrInv tr) {k iv m : Bytes}
    (h : Pub tr (SymEnc.symEnc k iv m)) : Pub tr m := by
  generalize hq : SymEnc.symEnc k iv m = q at h
  cases h with
  | enc hm =>
    dsimp [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hq
    cases DY.BytesView.pack_inj.mp hq; exact hm
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_variant {tr : ExecTrace} (hinv : SpqrInv tr) {x : X25519.Variant.SubF Bytes}
    (h : Pub tr x.pack) : Pub tr x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | var _ hkey => cases x; cases DY.BytesView.pack_inj.mp hq; exact hkey
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_spqrInitPack {tr : ExecTrace} (hinv : SpqrInv tr) {x : Spqr.InitState.SubF Bytes}
    (h : Pub tr x.pack) : Pub tr x.authKey ∧ Pub tr x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrInit hk hp =>
    dsimp [Spqr.spqrInit] at hq; cases x; cases DY.BytesView.pack_inj.mp hq; exact ⟨hk, hp⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_spqrSendStatePack {tr : ExecTrace} (hinv : SpqrInv tr)
    {x : Spqr.SendState.SubF Bytes} (h : Pub tr x.pack) : Pub tr x.st ∧ Pub tr x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrSendState hst hc => cases x; cases DY.BytesView.pack_inj.mp hq; exact ⟨hst, hc⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem Pub.inv_spqrRecvStatePack {tr : ExecTrace} (hinv : SpqrInv tr)
    {x : Spqr.RecvState.SubF Bytes} (h : Pub tr x.pack) : Pub tr x.st ∧ Pub tr x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrRecvState hst hm => cases x; cases DY.BytesView.pack_inj.mp hq; exact ⟨hst, hm⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

theorem _root_.Symbolic.Swarm.COMPOSED.CompInv.Pub.inv_ss {tr : ExecTrace} (hinv : SpqrInv tr)
    {pk e : Bytes} (h : Pub tr (PQKem.kemEncap pk e).2) :
    (Pub tr pk ∧ Pub tr e) ∨ (∃ sk, pk = kemPk sk ∧ Pub tr sk) := by
  generalize hq : (PQKem.kemEncap pk e).2 = q at h
  cases h with
  | ss hpk he => obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hq; exact .inl ⟨hpk, he⟩
  | ssKey _ hsk => obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hq; exact .inr ⟨_, rfl, hsk⟩
  | exp hexp => pub_exp_contra hinv hexp hq
  | _ => pub_contra hq

end PubInversions

theorem SpqrStateFrom.pub_of_pub {tr : ExecTrace} {pqr spqr : Bytes}
    (h : SpqrStateFrom tr pqr spqr) (hpqr : Pub tr pqr) : Pub tr spqr := by
  induction h with
  | init hp => exact .spqrInit hpqr hp
  | send _ hc ih => exact .spqrSendState ih hc
  | recv _ hm ih => exact .spqrRecvState ih hm

theorem SpqrStateFrom.of_spqrSend {tr : ExecTrace} {pqr st coins : Bytes}
    (hst : SpqrStateFrom tr pqr st) (hcoins : Pub tr coins) :
    SpqrStateFrom tr pqr (Spqr.spqrSend st coins).1 := .send hst hcoins

theorem SpqrStateFrom.of_spqrRecv {tr : ExecTrace} {pqr st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : SpqrStateFrom tr pqr st) (hmsg : Pub tr msg) : SpqrStateFrom tr pqr r.1 :=
  Spqr.spqrRecv_state st msg idx r hrecv ▸ .recv hst hmsg

/-! ## Attacker-Knowledge Closure -/

theorem Pub.dh {tr : ExecTrace} {pk sk : Bytes} (hsk : Pub tr sk) :
    Pub tr (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]; split
  · split
    · exact .dhSk sk _ hsk
    · exact .dhPeer _ sk hsk
  · exact .dhSk sk pk hsk

theorem Pub.normalizeX25519Key {tr : ExecTrace} (hinv : SpqrInv tr) {pk : Bytes}
    (h : Pub tr pk) : Pub tr (X25519.normalizeX25519Key pk) :=
  (normalizeX25519Key_eq_or_variant pk).elim (·.symm ▸ h)
    fun ⟨_, hp, hn⟩ => hn.symm ▸ Pub.inv_variant hinv (hp ▸ h)

theorem Pub.x25519TorsionVariant {tr : ExecTrace} (hinv : SpqrInv tr) {key : Bytes}
    (v : Fin 4) (t : Fin 8) (h : Pub tr key) : Pub tr (X25519.x25519TorsionVariant key v t) := by
  dsimp [X25519.x25519TorsionVariant]; split
  · exact Pub.normalizeX25519Key hinv h
  · exact .var v (Pub.normalizeX25519Key hinv h)

theorem Pub.spqrSendKey_of {tr : ExecTrace} (st coins : Bytes) :
    Pub tr (Spqr.spqrSend st coins).2.1 :=
  (spqrSend_snd_fst_cases st coins).elim (· ▸ .spqrSendKey st coins)
    fun ⟨_, _, h⟩ => h ▸ .spqrChainKey _ _ _

theorem Pub.spqrRecvState_of {tr : ExecTrace} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : Pub tr st) (hm : Pub tr msg) : Pub tr r.1 :=
  Spqr.spqrRecv_state st msg idx r hrecv ▸ .spqrRecvState hst hm

theorem Pub.spqrRecvKey_of {tr : ExecTrace} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r) : Pub tr r.2 :=
  (spqrRecv_snd_cases hrecv).elim (· ▸ .spqrRecvKey st msg)
    (·.elim (· ▸ .literal _) fun ⟨_, _, h⟩ => h ▸ .spqrChainKey _ _ _)

theorem Pub.attackerKnowledge_implies {tr : ExecTrace} (hinv : SpqrInv tr) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (Pub tr) :=
  Symbolic.Proofs.DyWP.ComposedWP.attackerKnowledge_implies_of_ops
    { lit := fun bs _ => .literal bs
      concat := fun _ _ _ _ _ hl hr => .cat hl hr
      splitLeft := fun _ _ _ _ h => (Pub.inv_cat hinv h).1
      splitRight := fun _ _ _ _ h => (Pub.inv_cat hinv h).2
      dhPk := fun _ _ _ hsk => .dhPubK hsk
      dh := fun _ _ _ _ _ _ hsk => Pub.dh hsk
      kdf := fun _ _ _ _ _ hs hm => .kdf hs hm
      symEnc := fun _ _ _ _ _ _ _ _ _ hm => .enc hm
      symDec := fun _ _ _ _ hdec _ _ _ _ _ _ hct =>
        Pub.inv_enc hinv (symDec_eq_some_eq_symEnc hdec ▸ hct)
      trunc := fun _ _ _ hm => .trunc hm
      x25519Var := fun _ v t _ _ hk => Pub.x25519TorsionVariant hinv v t hk
      x25519Unvar := fun _ _ _ h => Pub.inv_variant hinv h
      kemPk := fun _ _ _ hsk => .kemPubK hsk
      kemEncapFst := fun pk e _ _ _ _ _ => .encap pk e
      kemEncapSnd := fun _ _ _ _ _ hpk he => .ss hpk he
      kemDecap := fun _ _ _ hdec _ _ _ hsk _ =>
        let ⟨e, _, h⟩ := kemDecap_eq_some_iff.mp hdec; h ▸ .ssKey e hsk
      kemRej := fun _ _ _ _ _ hsk hct => .rejKey hsk hct
      vk := fun _ _ _ hsk => .vkPubK hsk
      sign := fun _ n m _ _ _ _ hsk _ _ => .sig n m hsk
      spqrInit := fun _ _ _ _ _ hk hp => .spqrInit hk hp
      spqrChainKey := fun a p idx _ _ _ _ _ _ _ => .spqrChainKey a p idx
      spqrSendState := fun _ _ _ _ _ hst hc => .spqrSendState hst hc
      spqrSendKey := fun st c _ _ _ _ _ => Pub.spqrSendKey_of st c
      spqrSendMsg := fun st c _ _ _ _ _ => .spqrSendMsg st c
      spqrRecvState := fun _ _ _ _ hrecv _ _ _ hst hm => Pub.spqrRecvState_of hrecv hst hm
      spqrRecvKey := fun _ _ _ _ hrecv _ _ _ _ _ => Pub.spqrRecvKey_of hrecv
      spqrInitProj := fun _ _ h => Pub.inv_spqrInitPack hinv h
      spqrSendProj := fun _ _ h => Pub.inv_spqrSendStatePack hinv h
      spqrRecvProj := fun _ _ h => Pub.inv_spqrRecvStatePack hinv h
      trWire := fun _ _ _ _ _ hrk hct hpq => .trWire hrk hct hpq
      trWireProj := fun _ _ h => Pub.inv_trWire hinv h }

/-- Under `SpqrInv tr`, every attacker-derivable term satisfies `Pub tr`. -/
theorem Pub.of_attackerKnows {tr : ExecTrace} (hinv : SpqrInv tr)
    {x : Bytes} (hk : x.AttackerKnows tr) : Pub tr x := by
  refine Bytes.AttackerKnows.is_least_fixpoint (Pub tr) x tr
    (Pub.attackerKnowledge_implies hinv) (fun y hy => ?_) hk
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hy
  exact hinv.netPub y hy

/-! ## `CompExposure` Domain Separation and Handshake-Block Inversion -/

section ExposureDomainSeparation
unseal Bytes

private theorem CompExposure.not_hmac_zeroSalt_pqxdhIkm {tr : ExecTrace} (hinv : SpqrInv tr)
    {d1 d2 d3 : Bytes} {d4 : Option Bytes} {ss : Bytes} :
    ¬ CompExposure tr (hmac zeroSalt (pqxdhIkm d1 d2 d3 d4 ss)) := by
  intro hexp
  have hsalt_ne : ∀ {s m : Bytes}, zeroSalt ≠ hmac s m := fun h => by
    dsimp [zeroSalt, hmac, Literal.literalToBytes, Literal.CanMkLiteral.literalToBytes,
      KdfExtract.kdfExtract, KdfExtract.CanKdfExtract.kdfExtract] at h
    exact DY.BytesView.pack_ne_pack_of_proj_none h
  have hmsg_ne : ∀ {bs : ByteArray}, pqxdhIkm d1 d2 d3 d4 ss ≠ Literal.literalToBytes bs := fun h => by
    dsimp [pqxdhIkm, Literal.literalToBytes, Literal.CanMkLiteral.literalToBytes,
      Concat.concat, Concat.CanConcat.concat] at h
    exact DY.BytesView.pack_ne_pack_of_proj_none h
  generalize hq : hmac zeroSalt (pqxdhIkm d1 d2 d3 d4 ss) = q at hexp
  cases hexp with
  | pqr hsse | ck0 hsse =>
    obtain ⟨_, _, _, hk, _⟩ := hsse; obtain ⟨_, rfl⟩ := handshakeKeysAt_eq_pqxdhKdf hinv hk
    exact hsalt_ne (hmac_inj hq).1
  | ckStep _ _ => rw [chainKeyAt_succ_eq_kdfCk_fst] at hq; exact hmsg_ne (hmac_inj hq).2
  | rkRatchet _ _ _ => exact hsalt_ne (hmac_inj hq).1
  | @chainRatchet _ _ n _ _ _ _ _ _ =>
    cases n with
    | zero => exact hsalt_ne (hmac_inj hq).1
    | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst] at hq; exact hmsg_ne (hmac_inj hq).2
  | seedCk _ _ | seedRatchet _ _ _ => exact hmsg_ne (hmac_inj hq).2

private theorem CompExposure.sessionStateExposed_of_isHandshakeBlock {tr : ExecTrace}
    (hinv : SpqrInv tr) {ikm : Bytes} {keys : HandshakeKeys} {k : Bytes}
    (hkeys : keys = pqxdhKdf ikm) (hblk : IsHandshakeBlock keys k) (hexp : CompExposure tr k) :
    SessionStateExposed tr keys k := by
  subst hkeys
  have hnot_fst : ∀ ck : Bytes, k ≠ (kdfCk ck).1 := fun ck hk => by
    rcases hblk with rfl | rfl | rfl
    · exact hkdfBlock1_ne_kdfCk_fst _ _ _ hk
    · exact hkdfBlock2_ne_kdfCk_fst _ _ _ hk
    · exact hkdfBlock3_ne_kdfCk_fst _ _ _ hk
  have hnot_snd : ∀ ck : Bytes, k ≠ (kdfCk ck).2 := fun ck hk => by
    rcases hblk with rfl | rfl | rfl
    · exact hkdfBlock1_ne_kdfCk_snd _ _ _ hk
    · exact hkdfBlock2_ne_kdfCk_snd _ _ _ hk
    · exact hkdfBlock3_ne_kdfCk_snd _ _ _ hk
  generalize hq : k = q at hexp
  cases hexp with
  | pqr hsse | ck0 hsse =>
    have ⟨_, _, _, hk', _⟩ := hsse
    obtain ⟨ikm', rfl⟩ := handshakeKeysAt_eq_pqxdhKdf hinv hk'
    have hprk : hmac zeroSalt ikm = hmac zeroSalt ikm' := by
      rcases hblk with rfl | rfl | rfl <;> exact (hmac_inj hq).1
    obtain rfl := (hmac_inj hprk).2; subst hq; exact hsse
  | ckStep _ _ => rw [chainKeyAt_succ_eq_kdfCk_fst] at hq; exact (hnot_fst _ hq).elim
  | rkRatchet _ _ _ =>
    rcases hblk with rfl | rfl | rfl
    · exact (pqxdhKdf_rk_ne_createChain_fst _ _ _ _ hq).elim
    · exact (hkdfBlock1_ne_hkdfBlock2 _ _ _ _ hq.symm).elim
    · exact (hkdfBlock1_ne_hkdfBlock3 _ _ _ _ hq.symm).elim
  | @chainRatchet _ _ n _ _ _ _ _ _ =>
    cases n with
    | zero =>
      rcases hblk with rfl | rfl | rfl
      · exact (hkdfBlock1_ne_hkdfBlock2 _ _ _ _ hq).elim
      · exact (pqxdhKdf_ck_ne_createChain_snd _ _ _ _ hq).elim
      · exact (hkdfBlock2_ne_hkdfBlock3 _ _ _ _ hq.symm).elim
    | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst] at hq; exact (hnot_fst _ hq).elim
  | seedCk _ _ | seedRatchet _ _ _ => exact (hnot_snd _ hq).elim

end ExposureDomainSeparation

end CompPubInv

open CompPubInv

theorem pub_of_knows {tr : ExecTrace} (hinv : SpqrInv tr) {x : Bytes}
    (hk : x.AttackerKnows tr) : Pub tr x := Pub.of_attackerKnows hinv hk

/-- Per-block `pqxdhKdf` and `pqxdhIkm` inversion over `Pub tr` on a `SpqrInv tr` trace. -/
theorem pub_handshakeBlock_inv {tr : ExecTrace} (hinv : SpqrInv tr)
    {d1 d2 d3 : Bytes} {d4 : Option Bytes} {ss : Bytes}
    {keys : HandshakeKeys} {k : Bytes} (hkeys : keys = pqxdhKdf (pqxdhIkm d1 d2 d3 d4 ss))
    (hblk : IsHandshakeBlock keys k) (hpub : Pub tr k) :
    (Pub tr d1 ∧ Pub tr d2 ∧ Pub tr d3 ∧ (∀ d, d4 = some d → Pub tr d) ∧ Pub tr ss) ∨
      SessionStateExposed tr keys k := by
  subst hkeys
  have hblk_inv : Pub tr (pqxdhIkm d1 d2 d3 d4 ss) ∨ CompExposure tr k := by
    rcases hblk with rfl | rfl | rfl <;>
      exact (Pub.inv_kdf hpub).elim .inr fun ⟨hprk, _⟩ =>
        (Pub.inv_kdf hprk).elim (fun hE => (CompExposure.not_hmac_zeroSalt_pqxdhIkm hinv hE).elim)
          (.inl ·.2)
  exact hblk_inv.elim (fun hikm => .inl (pqxdhIkm_inv_generic (Pub.inv_cat hinv) hikm))
    fun hE => .inr (CompExposure.sessionStateExposed_of_isHandshakeBlock hinv rfl hblk hE)

/-! ## Identity-Key Secrecy and Bundle Signature Origin -/

theorem IKAt.owner_unique {tr : ExecTrace} {p p' : Participant} {r : Bytes}
    (h : IKAt tr p r) (h' : IKAt tr p' r) : p = p' := ikAt_owner_unique h h'

namespace BundleVerifyHelpers

theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e :=
  CompTrace.proj_inj_eq e

theorem at?_disjoint {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {i : Nat} {e1 : E1} {e2 : E2}
    (h1 : (tr.at? i : Option E1) = some e1) (h2 : (tr.at? i : Option E2) = some e2)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e1 : ExecTrace.Entry) : Option E2) = none) :
    False := CompTrace.at?_disjoint hnone h1 h2

theorem evAt_unique {tr : ExecTrace} {ev ev' : PQXDHEvent} {i : Nat}
    (h : tr.EventLoggedAt ev i) (h' : tr.EventLoggedAt ev' i) : ev = ev' := by
  rw [DY.Trace.EventLoggedAt_eq_1] at h h'; rw [h] at h'; cases h'; rfl

theorem randAt_not_evAt {tr : ExecTrace} {t n : Nat} {ev : PQXDHEvent} (h : RandAt tr t n)
    (h' : tr.EventLoggedAt ev t) : False :=
  at?_disjoint h ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp h') rfl

theorem netAt_not_evAt {tr : ExecTrace} {t : Nat} {msg : Bytes} {ev : PQXDHEvent}
    (h : NetAt tr msg t) (h' : tr.EventLoggedAt ev t) : False :=
  at?_disjoint h ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp h') rfl

theorem pqAt_ne_rnd32 {tr : ExecTrace} {b : Participant} {t : Nat}
    (hq : PQAt tr b (rnd t 32)) : False :=
  let ⟨_, hr, _⟩ := hq; by have := (rnd_inj hr).2; omega

theorem loggedBefore_of_eventLogged {tr : ExecTrace} {ev : PQXDHEvent} {i : Nat}
    (hev : tr.EventLogged ev) (hi : tr.length ≤ i) : LoggedBefore ev i tr :=
  let ⟨j, hj⟩ := hev; ⟨j, hj, Nat.lt_of_lt_of_le (Trace.EventLoggedAt_implies_i_le_length _ j tr hj) hi⟩

/-- If `tr` has a `PQXDHEvent` at `t + 1`, then `rnd t 32` is not `SPKAt`, `RatchetAt`,
`TRRatchetAt`, or `MsgEncRandAt`. -/
theorem evAt_succ_contra {tr : ExecTrace} {t : Nat} {ev : PQXDHEvent}
    (hev : tr.EventLoggedAt ev (t + 1)) :
    (∀ b, ¬ SPKAt tr b (rnd t 32)) ∧ ¬ RatchetAt tr (rnd t 32) ∧
    ¬ TRRatchetAt tr (rnd t 32) ∧ ¬ MsgEncRandAt tr (rnd t 32) := by
  refine ⟨fun _ ⟨_, ht, _, hr64, _⟩ => ?_,
    fun ⟨t', ht, _, _, _, _, _, _, _, _, _, _, _, _, _, hn3, _, _⟩ => ?_,
    fun ⟨_, _, ht, _, hn⟩ => ?_, fun hmsg => ?_⟩
  · cases (rnd_inj ht).1; exact randAt_not_evAt hr64 hev
  · have h1 := (rnd_inj ht).1
    exact netAt_not_evAt (by rw [show t' + 3 = t + 1 by omega] at hn3; exact hn3) hev
  · cases (rnd_inj ht).1; exact netAt_not_evAt hn hev
  · rcases hmsg with ⟨_, _, _, ht, _, hr1, _, _⟩ | ⟨t', _, _, ht, _, _, hn2, _⟩
    · cases (rnd_inj ht).1; exact randAt_not_evAt hr1 hev
    · have h1 := (rnd_inj ht).1
      exact netAt_not_evAt (by rw [show t' + 2 = t + 1 by omega] at hn2; exact hn2) hev

end BundleVerifyHelpers

/-- An honest identity secret is in `Pub tr` only after its compromise or `BrokenDH`. -/
theorem pub_IK {tr : ExecTrace} (hinv : SpqrInv tr) {p : Participant} {r : Bytes}
    (hik : IKAt tr p r) (hpub : Pub tr r) :
    (∃ j, tr.EventLoggedAt (PQXDHEvent.CompromisedIK p (dhPk r)) j) ∨
    (∃ j, tr.EventLoggedAt PQXDHEvent.BrokenDH j) := by
  have hik₀ := hik; obtain ⟨t, rfl, _, hev⟩ := hik
  obtain ⟨hnoSPK, hnoRat, hnoTR, hnoMsg⟩ := BundleVerifyHelpers.evAt_succ_contra hev
  rcases Pub.inv_rand hinv hpub with
    ⟨_, hik', he⟩ | ⟨_, hspk, _⟩ | ⟨_, hpq, _⟩ | ⟨_, ⟨_, ht', _, hev'⟩, _⟩ |
    ⟨_, hbdh⟩ | ⟨⟨_, hpq⟩, _⟩ | ⟨hrat | htr, _⟩ | hmsg
  · cases IKAt.owner_unique hik₀ hik'; exact .inl he
  · exact (hnoSPK _ hspk).elim
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · cases (rnd_inj ht').1; cases BundleVerifyHelpers.evAt_unique hev hev'
  · exact .inr hbdh
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · exact (hnoRat hrat).elim
  · exact (hnoTR htr).elim
  · exact (hnoMsg hmsg).elim

/-- Verified prekey signatures under Bob's registered verification key yield `BundleOK`. -/
theorem bundleOK_of_verify {tr : ExecTrace} (hinv : SpqrInv tr) {b : Participant}
    {ikB vkB : Bytes} {hon : Bool} {r : Nat}
    (hreg : tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB hon) r)
    {spk spkSig pqpk pqpkSig : Bytes}
    (hspkSig : spkSig.AttackerKnows tr) (hpqSig : pqpkSig.AttackerKnows tr)
    (hv1 : Signature.verify vkB (encodeEC spk) spkSig = true)
    (hv2 : Signature.verify vkB (encodeKEM pqpk) pqpkSig = true)
    {i : Nat} (hi : tr.length ≤ i) : BundleOK tr b ikB spk pqpk i := by
  cases hon with
  | false =>
    have hcomp := hinv.irCorrupt b ikB vkB r hreg
    exact .inr (.inl ⟨r + 1, hcomp,
      Nat.lt_of_lt_of_le (Trace.EventLoggedAt_implies_i_le_length _ _ tr hcomp) hi⟩)
  | true =>
    obtain ⟨sB, hsB, rfl, rfl⟩ := hinv.irHonest b ikB vkB r hreg
    obtain ⟨_, _, hvk1, rfl⟩ := verify_eq_true_iff.mp hv1
    obtain ⟨_, _, hvk2, rfl⟩ := verify_eq_true_iff.mp hv2
    cases vk_inj hvk1.symm; cases vk_inj hvk2.symm
    have hleak : Pub tr sB → BundleOK tr b (dhPk sB) spk pqpk i := fun h =>
      (pub_IK hinv hsB h).elim
        (fun hc => .inr (.inl (BundleVerifyHelpers.loggedBefore_of_eventLogged hc hi)))
        (fun hd => .inr (.inr (BundleVerifyHelpers.loggedBefore_of_eventLogged hd hi)))
    rcases Pub.inv_sign hinv (Pub.of_attackerKnows hinv hspkSig) with
      hpub_sB | ⟨_, hb1, ⟨sS, hsS, heq1⟩ | ⟨_, _, heq1⟩⟩
    · exact hleak hpub_sB
    · cases IKAt.owner_unique hsB hb1
      rcases Pub.inv_sign hinv (Pub.of_attackerKnows hinv hpqSig) with
        hpub_sB | ⟨_, hb2, ⟨_, _, heq2⟩ | ⟨sQ, hsQ, heq2⟩⟩
      · exact hleak hpub_sB
      · exact (encodeEC_ne_encodeKEM _ pqpk heq2.symm).elim
      · cases IKAt.owner_unique hsB hb2
        exact .inl ⟨sB, sS, sQ, hsB, rfl, hsS, encodeEC_inj heq1, hsQ, encodeKEM_inj heq2⟩
    · exact (encodeEC_ne_encodeKEM spk _ heq1).elim

end Symbolic.Swarm.COMPOSED.CompInv
