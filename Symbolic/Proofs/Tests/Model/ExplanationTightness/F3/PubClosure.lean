/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.Instance
import DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
import Symbolic.Proofs.DyWP.ComposedWP

/-!
# Trace-Independent Attacker-Knowledge Closure

Defines `Pub L`, the set of terms built from public constants and random draws with timestamps in
`L`, proves closure under all 13 attacker theories of `DY.Libsignal.Composed.attackerKnowledge`, and
establishes inversion and secrecy-propagation lemmas for keys derived from `DH2 = DH(EK_A, IK_B)`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure

open Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
  (concat_inj dhPk_inj kdfExtract_inj kemDecap_eq_some_iff x25519Key_dhPk)
open DY DY.Comparse DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed

abbrev rndTerm (t n : Nat) : Bytes := ({ timestamp := t, size := n } : Random.Random Bytes).pack

theorem rndTerm_inj {t t' n n' : Nat} (h : rndTerm t n = rndTerm t' n') : t = t' ∧ n = n' := by
  have hv := congrArg (fun b : Bytes => b.view? Random.Random) h
  simpa only [rndTerm, BytesView.view_pack, Option.some.injEq, Random.Random.mk.injEq] using hv

/-- Terms derivable from the random values with timestamps in `L` (and from public constants). -/
inductive Pub (L : Nat → Prop) : Bytes → Prop where
  | rand {t n : Nat} (h : L t) : Pub L (rndTerm t n)
  | literal (bs : ByteArray) : Pub L (Literal.literalToBytes bs)
  | cat {l r : Bytes} (hl : Pub L l) (hr : Pub L r) : Pub L (Concat.concat l r)
  | kdf {s m : Bytes} (hs : Pub L s) (hm : Pub L m) : Pub L (KdfExtract.kdfExtract s m)
  | trunc (m : Bytes) : Pub L (Trunc.trunc8 m)
  | trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation}
      (hrk : Pub L rk) (hct : Pub L ct) (hpq : Pub L pq) :
      Pub L (TrWire.trWireMsg v rk c pc ct pq ev)
  | enc {k iv m : Bytes} (hm : Pub L m) : Pub L (SymEnc.symEnc k iv m)
  | var {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : Pub L key) :
      Pub L ((({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes)).pack)
  | dhPub (sk : Bytes) : Pub L (DiffieHellman.dhPk sk)
  | dhSk (sk pk : Bytes) (h : Pub L sk) : Pub L ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)
  | dhPeer (sk s : Bytes) (h : Pub L s) :
      Pub L ((({ sk := sk, pk := DiffieHellman.dhPk s } : DiffieHellman.Dh.SubF Bytes)).pack)
  | kemPub (sk : Bytes) : Pub L (PQKem.kemPk sk)
  | encap (pk e : Bytes) : Pub L (PQKem.kemEncap pk e).1
  | ss {pk e : Bytes} (hpk : Pub L pk) (he : Pub L e) : Pub L (PQKem.kemEncap pk e).2
  | ssKey {sk : Bytes} (e : Bytes) (h : Pub L sk) : Pub L (PQKem.kemEncap (PQKem.kemPk sk) e).2
  | rejKey {sk ct : Bytes} (hsk : Pub L sk) (hct : Pub L ct) :
      Pub L ((({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes)).pack)
  | vkPub (sk : Bytes) : Pub L (Signature.vk sk)
  | sig (sk nonce msg : Bytes) : Pub L (Signature.sign sk nonce msg)
  | spqrInit {authKey params : Bytes} (hk : Pub L authKey) (hp : Pub L params) : Pub L (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) : Pub L (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : Pub L st) (hc : Pub L coins) :
      Pub L ((({ st := st, coins := coins } : Spqr.SendState.SubF Bytes)).pack)
  | spqrSendKey (st coins : Bytes) : Pub L ((({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes)).pack)
  | spqrSendMsg (st coins : Bytes) : Pub L ((({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes)).pack)
  | spqrRecvState {st msg : Bytes} (hst : Pub L st) (hm : Pub L msg) :
      Pub L ((({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes)).pack)
  | spqrRecvKey (st msg : Bytes) : Pub L ((({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes)).pack)

/-! ## Inversions -/

section PubInversions
unseal Bytes

variable {L : Nat → Prop}

local macro "pub_contra" hq:ident : tactic =>
  `(tactic| (
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, TrWire.trWireMsg, SymEnc.symEnc, DiffieHellman.dhPk, PQKem.kemPk,
      PQKem.kemEncap, Signature.vk, Signature.sign, Spqr.spqrInit, Spqr.spqrChainKey] at $hq:ident
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none $hq:ident)))

private theorem Pub.inv_rand {t n : Nat} (h : Pub L (rndTerm t n)) : L t := by
  generalize hq : rndTerm t n = q at h
  cases h with
  | rand hr => obtain ⟨rfl, rfl⟩ := rndTerm_inj hq; exact hr
  | _ => pub_contra hq

private theorem Pub.inv_cat {l r : Bytes} (h : Pub L (Concat.concat l r)) : Pub L l ∧ Pub L r := by
  generalize hq : Concat.concat l r = q at h
  cases h with
  | cat hl hr => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hl, hr⟩
  | _ => pub_contra hq

private theorem Pub.inv_kdf {s m : Bytes} (h : Pub L (KdfExtract.kdfExtract s m)) : Pub L s ∧ Pub L m := by
  generalize hq : KdfExtract.kdfExtract s m = q at h
  cases h with
  | kdf hs hm => obtain ⟨rfl, rfl⟩ := kdfExtract_inj hq; exact ⟨hs, hm⟩
  | _ => pub_contra hq

private theorem Pub.inv_dhPack {sk pk : Bytes} (h : Pub L ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)) :
    Pub L sk ∨ ∃ s, pk = DiffieHellman.dhPk s ∧ Pub L s := by
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack = q at h
  cases h with
  | dhSk _ _ hsk => cases DY.BytesView.pack_inj.mp hq; exact .inl hsk
  | dhPeer _ s hs => cases DY.BytesView.pack_inj.mp hq; exact .inr ⟨s, rfl, hs⟩
  | _ => pub_contra hq

private theorem Pub.inv_trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
    {ev : TrWire.EncodingVariation} (h : Pub L (TrWire.trWireMsg v rk c pc ct pq ev)) :
    Pub L rk ∧ Pub L ct ∧ Pub L pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | trWire hrk hct hpq =>
    dsimp [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg] at hq
    cases DY.BytesView.pack_inj.mp hq; exact ⟨hrk, hct, hpq⟩
  | _ => pub_contra hq

private theorem Pub.inv_enc {k iv m : Bytes} (h : Pub L (SymEnc.symEnc k iv m)) : Pub L m := by
  generalize hq : SymEnc.symEnc k iv m = q at h
  cases h with
  | enc hm => dsimp [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hq; cases DY.BytesView.pack_inj.mp hq; exact hm
  | _ => pub_contra hq

private theorem Pub.inv_variant {x : X25519.Variant.SubF Bytes} (h : Pub L x.pack) : Pub L x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | var _ hkey => cases x; cases DY.BytesView.pack_inj.mp hq; exact hkey
  | _ => pub_contra hq

private theorem Pub.inv_spqrInitPack {x : Spqr.InitState.SubF Bytes} (h : Pub L x.pack) :
    Pub L x.authKey ∧ Pub L x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrInit hk hp => dsimp [Spqr.spqrInit] at hq; cases x; cases DY.BytesView.pack_inj.mp hq; exact ⟨hk, hp⟩
  | _ => pub_contra hq

private theorem Pub.inv_spqrSendStatePack {x : Spqr.SendState.SubF Bytes} (h : Pub L x.pack) :
    Pub L x.st ∧ Pub L x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrSendState hst hc => cases x; cases DY.BytesView.pack_inj.mp hq; exact ⟨hst, hc⟩
  | _ => pub_contra hq

private theorem Pub.inv_spqrRecvStatePack {x : Spqr.RecvState.SubF Bytes} (h : Pub L x.pack) :
    Pub L x.st ∧ Pub L x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrRecvState hst hm => cases x; cases DY.BytesView.pack_inj.mp hq; exact ⟨hst, hm⟩
  | _ => pub_contra hq

end PubInversions

/-! ## Derived Constructors and Closure Under Attacker Knowledge -/

private theorem Pub.dh {L : Nat → Prop} {pk sk : Bytes} (hsk : Pub L sk) : Pub L (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 _; split
    · exact .dhSk sk (DiffieHellman.dhPk sk2) hsk
    · exact .dhPeer sk2 sk hsk
  · exact .dhSk sk pk hsk

private theorem Pub.inv_dh {L : Nat → Prop} {pk sk : Bytes} (h : Pub L (DiffieHellman.dh pk sk)) :
    Pub L sk ∨ ∃ s, pk = DiffieHellman.dhPk s ∧ Pub L s := by
  revert h; dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  have hp := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
  cases hv : pk.view? DiffieHellman.DhPk.SubF with
  | none => exact Pub.inv_dhPack
  | some x =>
    rw [hv] at hp; rcases x with ⟨sk2⟩; dsimp only; intro h; split at h
    · rcases Pub.inv_dhPack h with h1 | ⟨s, hs, h2⟩
      · exact .inl h1
      · exact .inr ⟨s, hp ▸ hs, h2⟩
    · rcases Pub.inv_dhPack h with h1 | ⟨s, hs, h2⟩
      · exact .inr ⟨sk2, hp.symm, h1⟩
      · obtain rfl := dhPk_inj hs; exact .inl h2

private theorem Pub.normalizeX25519Key {L : Nat → Prop} {pk : Bytes} (h : Pub L pk) :
    Pub L (X25519.normalizeX25519Key pk) := by
  unfold X25519.normalizeX25519Key
  have hp := Bytes.pack_view? X25519.Variant.SubF pk
  cases hv : pk.view? X25519.Variant.SubF with
  | none => exact h
  | some _ => rw [hv] at hp; dsimp only at hp; rw [← hp] at h; exact Pub.inv_variant h

theorem Pub.spqrSendKey_of {L : Nat → Prop} (st coins : Bytes) : Pub L (Spqr.spqrSend st coins).2.1 := by
  unfold Spqr.spqrSend; dsimp only
  cases st.view? Spqr.InitState.SubF with
  | none => exact .spqrSendKey st coins
  | some x => exact .spqrChainKey x.authKey x.params (Spqr.encodeSpqrIndexTerm 1)

private theorem Pub.spqrRecvKey_of {L : Nat → Prop} {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) : Pub L r.2 := by
  unfold Spqr.spqrRecv at hrecv; split at hrecv; · cases hrecv
  · cases hv : st.view? Spqr.InitState.SubF with
    | none => rw [hv] at hrecv; injection hrecv with h'; subst h'; exact .spqrRecvKey st msg
    | some x =>
      rw [hv] at hrecv; rcases x with ⟨authKey, params⟩; dsimp only at hrecv
      cases hd : Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some _ =>
        rw [hd] at hrecv; injection hrecv with h'; subst h'; dsimp only
        split
        · exact .literal _
        · exact .spqrChainKey authKey _ (Spqr.encodeSpqrIndexTerm idx)

theorem Pub.attackerKnowledge_implies (L : Nat → Prop) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (Pub L) :=
  Symbolic.Proofs.DyWP.ComposedWP.attackerKnowledge_implies_of_ops
    { lit := fun bs _ => .literal bs
      concat := fun _ _ _ _ _ hl hr => .cat hl hr
      splitLeft := fun _ _ _ _ h => (Pub.inv_cat h).1
      splitRight := fun _ _ _ _ h => (Pub.inv_cat h).2
      dhPk := fun sk _ _ _ => .dhPub sk
      dh := fun _ _ _ _ _ _ hsk => Pub.dh hsk
      kdf := fun _ _ _ _ _ hs hm => .kdf hs hm
      symEnc := fun _ _ _ _ _ _ _ _ _ hm => .enc hm
      symDec := fun _ _ ct _ hdec _ _ _ _ _ _ hct => by
        dsimp [SymEnc.symDec, SymEnc.CanSymEnc.symDec] at hdec
        have hp := Bytes.pack_view? SymEnc.Enc.SubF ct
        cases hv : ct.view? SymEnc.Enc.SubF with
        | none => rw [hv] at hdec; cases hdec
        | some x =>
          rw [hv] at hdec hp; rcases x with ⟨_, _, _⟩; dsimp only at hdec hp; split at hdec
          · injection hdec with h'; subst h'; exact Pub.inv_enc (hp ▸ hct)
          · cases hdec
      trunc := fun m _ _ _ => .trunc m
      x25519Var := fun _ v _ _ _ hk => by
        dsimp [X25519.x25519TorsionVariant]; split
        · exact Pub.normalizeX25519Key hk
        · exact .var v (Pub.normalizeX25519Key hk)
      x25519Unvar := fun _ _ _ h => Pub.inv_variant h
      kemPk := fun sk _ _ _ => .kemPub sk
      kemEncapFst := fun pk e _ _ _ _ _ => .encap pk e
      kemEncapSnd := fun _ _ _ _ _ hpk he => .ss hpk he
      kemDecap := fun _ _ _ hdec _ _ _ hsk _ => by
        obtain ⟨e, _, rfl⟩ := kemDecap_eq_some_iff.mp hdec; exact .ssKey e hsk
      kemRej := fun _ _ _ _ _ hsk hct => .rejKey hsk hct
      vk := fun sk _ _ _ => .vkPub sk
      sign := fun sk n m _ _ _ _ _ _ _ => .sig sk n m
      spqrInit := fun _ _ _ _ _ hk hp => .spqrInit hk hp
      spqrChainKey := fun a p idx _ _ _ _ _ _ _ => .spqrChainKey a p idx
      spqrSendState := fun _ _ _ _ _ hst hc => .spqrSendState hst hc
      spqrSendKey := fun st c _ _ _ _ _ => Pub.spqrSendKey_of st c
      spqrSendMsg := fun st c _ _ _ _ _ => .spqrSendMsg st c
      spqrRecvState := fun _ _ _ _ hrecv _ _ _ hst hm => by
        rw [Spqr.spqrRecv_state _ _ _ _ hrecv]; exact .spqrRecvState hst hm
      spqrRecvKey := fun _ _ _ _ hrecv _ _ _ _ _ => Pub.spqrRecvKey_of hrecv
      spqrInitProj := fun _ _ h => Pub.inv_spqrInitPack h
      spqrSendProj := fun _ _ h => Pub.inv_spqrSendStatePack h
      spqrRecvProj := fun _ _ h => Pub.inv_spqrRecvStatePack h
      trWire := fun _ _ _ _ _ hrk hct hpq => .trWire hrk hct hpq
      trWireProj := fun _ _ h => Pub.inv_trWire h }

/-- If every network message of `tr` belongs to `Pub L`, then every attacker-known term on `tr`
belongs to `Pub L`. -/
theorem Pub.of_attackerKnows {L : Nat → Prop} {tr : ExecTrace}
    (hnet : ∀ y, tr.BaseAttackerKnows y → Pub L y) {x : Bytes} (hk : x.AttackerKnows tr) : Pub L x :=
  Bytes.AttackerKnows.is_least_fixpoint (Pub L) x tr (Pub.attackerKnowledge_implies L) (fun y hy => by
    simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hy
    exact hnet y hy) hk

/-! ## Keys Derived from `DH2 = DH(EK_A, IK_B)` Are Not Public -/

section KeyChain
variable {L : Nat → Prop}

theorem Pub.not_rand {t n : Nat} (h : ¬ L t) : ¬ Pub L (rndTerm t n) := fun hp => h (Pub.inv_rand hp)

theorem Pub.not_agree {ikB ek : Bytes} (hek : ¬ Pub L ek) (hikB : ¬ Pub L ikB) :
    ¬ Pub L (agree (DiffieHellman.dhPk ikB) ek) := fun h => by
  unfold agree at h; rw [x25519Key_dhPk] at h
  rcases Pub.inv_dh h with h1 | ⟨_, hs, h2⟩
  · exact hek h1
  · obtain rfl := dhPk_inj hs; exact hikB h2

theorem Pub.not_pqxdhIkm {d1 d2 d3 : Bytes} {d4 : Option Bytes} {ss : Bytes} (h2 : ¬ Pub L d2) :
    ¬ Pub L (pqxdhIkm d1 d2 d3 d4 ss) := fun h => by
  unfold pqxdhIkm at h; exact h2 (Pub.inv_cat (Pub.inv_cat (Pub.inv_cat h).2).2).1

theorem Pub.not_pqxdhKdf_rk {ikm : Bytes} (h : ¬ Pub L ikm) : ¬ Pub L (pqxdhKdf ikm).rk :=
  fun hp => h (Pub.inv_kdf (Pub.inv_kdf (hp : Pub L (KdfExtract.kdfExtract (KdfExtract.kdfExtract _ ikm) _))).1).2

theorem Pub.not_createChain_snd {rk : Bytes} (theirPk ourSk : Bytes) (h : ¬ Pub L rk) :
    ¬ Pub L (DY.Libsignal.TripleRatchet.createChain rk theirPk ourSk).2 :=
  fun hp => h (Pub.inv_kdf (Pub.inv_kdf (hp : Pub L (KdfExtract.kdfExtract (KdfExtract.kdfExtract rk _) _))).1).1

theorem Pub.not_kdfCk_snd {ck : Bytes} (h : ¬ Pub L ck) : ¬ Pub L (kdfCk ck).2 :=
  fun hp => h (Pub.inv_kdf (hp : Pub L (KdfExtract.kdfExtract ck _))).1

theorem Pub.not_trMsgKeys_cipherKey {seed : Bytes} (pqSalt : Bytes) (h : ¬ Pub L seed) :
    ¬ Pub L (trMsgKeys pqSalt seed).cipherKey :=
  fun hp => h (Pub.inv_kdf (Pub.inv_kdf (hp : Pub L (KdfExtract.kdfExtract (KdfExtract.kdfExtract pqSalt seed) _))).1).2

end KeyChain

/-! ## Base Knowledge of Appended Entries -/

@[simp] theorem baseAttackerKnows_append_net (tr : ExecTrace) (msg b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (Network.ExecEntryT.mk msg)) b ↔ b = msg ∨ Trace.BaseAttackerKnows tr b :=
  Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_net tr msg b

@[simp] theorem baseAttackerKnows_append_rnd (tr : ExecTrace) (n : Nat) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (Random.ExecEntryT.mk n)) b ↔ Trace.BaseAttackerKnows tr b :=
  Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_rnd tr n b

@[simp] theorem baseAttackerKnows_append_trEv (tr : ExecTrace) (ev : TREvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (ProtocolEvent.ExecEntryT.mk ev)) b ↔ Trace.BaseAttackerKnows tr b :=
  Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_trEv tr ev b

@[simp] theorem baseAttackerKnows_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (ProtocolEvent.ExecEntryT.mk ev)) b ↔ Trace.BaseAttackerKnows tr b :=
  Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_pqEv tr ev b

@[simp] theorem baseAttackerKnows_append_cEv (tr : ExecTrace) (ev : ComposedEvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (ProtocolEvent.ExecEntryT.mk ev)) b ↔ Trace.BaseAttackerKnows tr b :=
  Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_cEv tr ev b

end Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure
