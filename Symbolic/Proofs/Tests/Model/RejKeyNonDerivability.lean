/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.Instance
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.ALaCarte.Basic
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr

/-!
# Non-Derivability of Kyber Implicit-Rejection Keys

Proves that on an arbitrary trace, attacker knowledge of `PQKem.kemRejKey sk ct` implies either
attacker knowledge of both `sk` and `ct` or base exposure in a projecting subterm position
(`rejKey_attackerKnows_or_baseExposed_proof`). On reachable composed traces, delegates to
`kemRejKey_attackerKnows_iff_of_reachable` (`rejKey_attackerKnows_iff_of_reachable_proof`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.RejKeyNonDerivability

open DY
open DY.Libsignal.Composed
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase (pack_inj dh_eq_pack spqrSend_snd_fst_eq
  spqrRecv_snd_eq attackerKnows_imp_of_safeAGOps)

/-- Terms from which the projecting Dolev-Yao destructor rules (`Concat`, `SymEnc`, `X25519`,
`Spqr`, `TrWire`) can extract `target` without reconstructing it. -/
inductive ExposesSubterm (target : Bytes) : Bytes → Prop
  | refl : ExposesSubterm target target
  | concatL {l r} : ExposesSubterm target l → ExposesSubterm target (Concat.concat l r)
  | concatR {l r} : ExposesSubterm target r → ExposesSubterm target (Concat.concat l r)
  | symEnc {k iv m} : ExposesSubterm target m → ExposesSubterm target (SymEnc.symEnc k iv m)
  | variant (x : X25519.Variant.SubF Bytes) :
      ExposesSubterm target x.key → ExposesSubterm target x.pack
  | spqrInit (x : Spqr.InitState.SubF Bytes) {u : Bytes} :
      (u = x.authKey ∨ u = x.params) → ExposesSubterm target u → ExposesSubterm target x.pack
  | spqrSend (x : Spqr.SendState.SubF Bytes) {u : Bytes} :
      (u = x.st ∨ u = x.coins) → ExposesSubterm target u → ExposesSubterm target x.pack
  | spqrRecv (x : Spqr.RecvState.SubF Bytes) {u : Bytes} :
      (u = x.st ∨ u = x.msg) → ExposesSubterm target u → ExposesSubterm target x.pack
  | trWire (x : TrWire.TrWireMsg.SubF Bytes) {u : Bytes} :
      (u = x.senderRatchetKey ∨ u = x.ciphertext ∨ u = x.pqRatchet) →
      ExposesSubterm target u → ExposesSubterm target x.pack

section Unsealed
unseal DY.Bytes

private theorem not_exposes_rejKey_of_views_none {sk ct b : Bytes}
    (h1 : b.view? PQKem.RejKey.SubF = none) (h2 : b.view? Concat.Concat.SubF = none)
    (h3 : b.view? SymEnc.Enc.SubF = none) (h5 : b.view? X25519.Variant.SubF = none)
    (h6 : b.view? Spqr.InitState.SubF = none) (h7 : b.view? Spqr.SendState.SubF = none)
    (h8 : b.view? Spqr.RecvState.SubF = none) (h9 : b.view? TrWire.TrWireMsg.SubF = none) :
    ¬ ExposesSubterm (PQKem.kemRejKey sk ct) b := by
  intro hexp
  cases hexp <;>
    (try dsimp [PQKem.kemRejKey, PQKem.CanPQKem.kemRejKey, Concat.concat, Concat.CanConcat.concat,
      SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at *) <;>
    simp_all [BytesView.view_pack]

local macro "not_exp%" : term =>
  `(not_exposes_rejKey_of_views_none
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _))

local macro "ne1%" : term => `(fun _ h => (not_exp% h).elim)
local macro "ne2%" : term => `(fun _ _ h => (not_exp% h).elim)
local macro "ne3%" : term => `(fun _ _ _ h => (not_exp% h).elim)
local macro "ne4%" : term => `(fun _ _ _ _ h => (not_exp% h).elim)

local macro "peel_exp" subf:term:max val:term:max : tactic =>
  `(tactic| (
    intro hexp
    change ExposesSubterm _ (($val : $subf Bytes).pack) at hexp
    generalize hy : ($val : $subf Bytes).pack = y at hexp
    have hv : y.view? $subf = some $val := hy ▸ BytesView.view_pack (SubF := $subf) $val
    cases hexp
    all_goals first
      | (try dsimp [PQKem.kemRejKey, PQKem.CanPQKem.kemRejKey, Concat.concat, Concat.CanConcat.concat,
          SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hv
         erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv)
      | (have hinj := pack_inj (SubF := $subf) hy; cases hinj; clear hv hy)))

private theorem exposes_normalizeX25519Key {target pk : Bytes}
    (h : ExposesSubterm target (X25519.normalizeX25519Key pk)) : ExposesSubterm target pk := by
  unfold X25519.normalizeX25519Key at h
  have hpack := Bytes.pack_view? X25519.Variant.SubF pk
  rcases hv : pk.view? X25519.Variant.SubF with _ | x <;> rw [hv] at h hpack
  · exact h
  · dsimp only at hpack; rw [← hpack]; exact .variant x h

private theorem exposes_x25519TorsionVariant {sk ct key : Bytes} {v : Fin 4} {t : Fin 8}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) (X25519.x25519TorsionVariant key v t)) :
    ExposesSubterm (PQKem.kemRejKey sk ct) key := by
  change ExposesSubterm _ (if v = 0 ∧ t = 0 then X25519.normalizeX25519Key key else
    ({ key := X25519.normalizeX25519Key key, variation := v, torsion := t } :
      X25519.Variant.SubF Bytes).pack) at h
  split at h
  · exact exposes_normalizeX25519Key h
  · apply exposes_normalizeX25519Key
    revert h
    peel_exp X25519.Variant.SubF { key := X25519.normalizeX25519Key key, variation := v, torsion := t }
    assumption

/-- On any trace, attacker knowledge of `kemRejKey sk ct` comes either from knowing both `sk` and
`ct` or from a base-known term that exposes `kemRejKey sk ct` as a projecting subterm. -/
theorem rejKey_attackerKnows_or_baseExposed_proof (tr : ExecTrace) (sk ct : Bytes)
    (hak : (PQKem.kemRejKey sk ct).AttackerKnows tr) :
    (sk.AttackerKnows tr ∧ ct.AttackerKnows tr) ∨
      ∃ m, tr.BaseAttackerKnows m ∧ ExposesSubterm (PQKem.kemRejKey sk ct) m :=
  attackerKnows_imp_of_safeAGOps
    (P := fun x => ExposesSubterm (PQKem.kemRejKey sk ct) x →
      (sk.AttackerKnows tr ∧ ct.AttackerKnows tr) ∨
        ∃ m, tr.BaseAttackerKnows m ∧ ExposesSubterm (PQKem.kemRejKey sk ct) m)
    { lit := ne1%
      concat := fun {l r} hl hr => by
        peel_exp Concat.Concat.SubF { lhs := l, rhs := r }
        · exact hl ‹_›
        · exact hr ‹_›
      concat_inv := fun h => ⟨fun hl => h (.concatL hl), fun hr => h (.concatR hr)⟩
      dhPk := ne2%
      dh := fun {pk s} _ _ hexp => by
        obtain ⟨_, _, heq⟩ := dh_eq_pack pk s; rw [heq] at hexp; exact (not_exp% hexp).elim
      kdfExtract := ne4%
      symEnc := fun {k iv m} hm => by
        peel_exp SymEnc.Enc.SubF { key := k, iv := iv, msg := m }
        exact hm ‹_›
      symEnc_inv := fun h hm => h (.symEnc hm)
      trunc8 := ne1%
      x25519Variant := fun _ _ hk hexp => hk (exposes_x25519TorsionVariant hexp)
      variant_inv := fun v hv hk => hv (.variant v hk)
      kemPk := ne1%
      kemEncap_fst := ne4%
      kemEncap_snd := ne4%
      kemDecap := fun _ _ _ _ _ _ _ hdec hexp => by
        obtain ⟨_, _, rfl⟩ :=
          Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff.mp hdec
        exact (not_exp% hexp).elim
      kemRejKey := fun sk' ct' hsk hct => by
        peel_exp PQKem.RejKey.SubF { sk := sk', cipher := ct' }
        exact .inl ⟨hsk, hct⟩
      vk := ne1%
      sign := ne3%
      spqrInit := fun x hk hp => by
        peel_exp Spqr.InitState.SubF x
        rcases ‹_ ∨ _› with rfl | rfl; exacts [hk ‹_›, hp ‹_›]
      spqrChainKey := ne3%
      spqrSend_state := fun {st coins} hst hc => by
        peel_exp Spqr.SendState.SubF { st := st, coins := coins }
        rcases ‹_ ∨ _› with rfl | rfl; exacts [hst ‹_›, hc ‹_›]
      spqrSend_key := fun st coins hexp => by
        rcases spqrSend_snd_fst_eq st coins with ⟨_, _, _, heq⟩ | ⟨_, heq⟩ <;>
          rw [heq] at hexp <;> exact (not_exp% hexp).elim
      spqrSend_msg := ne2%
      spqrRecv_state := fun {st msg s' k'} hrecv hst hm hexp => by
        rw [Spqr.spqrRecv_state _ _ _ _ hrecv] at hexp; revert hexp
        peel_exp Spqr.RecvState.SubF { st := st, msg := msg }
        rcases ‹_ ∨ _› with rfl | rfl; exacts [hst ‹_›, hm ‹_›]
      spqrRecv_key := fun hrecv hexp => by
        rcases spqrRecv_snd_eq hrecv with heq | ⟨_, _, _, heq⟩ | ⟨_, heq⟩ <;>
          rw [heq] at hexp <;> exact (not_exp% hexp).elim
      spqrInit_inv := fun s hs =>
        ⟨fun h => hs (.spqrInit s (.inl rfl) h), fun h => hs (.spqrInit s (.inr rfl) h)⟩
      spqrSendState_inv := fun s hs =>
        ⟨fun h => hs (.spqrSend s (.inl rfl) h), fun h => hs (.spqrSend s (.inr rfl) h)⟩
      spqrRecvState_inv := fun s hs =>
        ⟨fun h => hs (.spqrRecv s (.inl rfl) h), fun h => hs (.spqrRecv s (.inr rfl) h)⟩
      trWireMsg := fun w h1 h2 h3 => by
        peel_exp TrWire.TrWireMsg.SubF w
        rcases ‹_ ∨ _ ∨ _› with rfl | rfl | rfl; exacts [h1 ‹_›, h2 ‹_›, h3 ‹_›]
      trWireMsg_inv := fun w hw => ⟨fun h => hw (.trWire w (.inl rfl) h),
        fun h => hw (.trWire w (.inr (.inl rfl)) h),
        fun h => hw (.trWire w (.inr (.inr rfl)) h)⟩ }
    (fun m hm hexp => .inr ⟨m, hm, hexp⟩) hak .refl

end Unsealed

/-- On any reachable trace of the composed protocol, the attacker knows `kemRejKey sk ct` if and
only if the attacker knows both `sk` and `ct`. -/
theorem rejKey_attackerKnows_iff_of_reachable_proof (tr : ExecTrace)
    (hreach : tr.Reachable reachability) (sk ct : Bytes) :
    (PQKem.kemRejKey sk ct).AttackerKnows tr ↔
      sk.AttackerKnows tr ∧ ct.AttackerKnows tr :=
  Symbolic.Swarm.CREF.TR.G1.Spine.kemRejKey_attackerKnows_iff_of_reachable hreach sk ct

end Symbolic.Proofs.Tests.Model.RejKeyNonDerivability
