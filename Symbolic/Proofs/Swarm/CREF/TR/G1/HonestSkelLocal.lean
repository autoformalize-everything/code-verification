/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# KEM Canonicity and Seed Uniqueness from Peel-Local Hole Injectivity

Proves `seed_eq_of_holes`, `kemCanonPeel_of_aliceKemLen32`, and `aliceKemLen32_of_matchedPrefix`,
establishing KEM shared-secret agreement on opposite-role PQXDH base pairs and seed uniqueness from
peel-local `DhHole` injectivity.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

/-- Every `AliceDone` event logged at `t + 5` on `T` has a 32-byte `gamma` image for its KEM coin
`randTerm (t + 1) 32`. -/
@[expose] def AliceKemLen32 (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) : Prop :=
  ∀ t a b ikA ikB spk pqpk opk ek ct keys,
    T.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) →
    (gamma i S g (randTerm (t + 1) 32)).length = 32

end Symbolic.Swarm.CREF.TR.G1.Spine

namespace Symbolic.Swarm.CREF.TR.G1.SkelLocal

cref_open
open DY.Libsignal.TripleRatchet (kdfCk TRState TRSignalMsg)
open DY.Libsignal.PQXDH (pqxdhIkm)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.G1.SpineIkm (Peel PeelKdf DhHole)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (shape_concat_inj shape_kemLeaf_ne_concat)
open Symbolic.Swarm.CREF.TR.G1.Spine (LoggedIkmR ikmH_of_loggedIkmR seed_eq_of_shape_eq_peel)

/-! ## KEM canonicity and seed uniqueness on peel-reached pairs -/

/-- KEM canonicity on opposite-role logged base pairs reached by the peel from `(u₀, v₀)`: two
logged IKMs of opposite roles with the same DH tuple and equal-shape KEM leaves have equal leaves. -/
def KemCanonPeel (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (B : Bool → DY.Bytes → Prop) (u₀ v₀ : DY.Bytes) : Prop :=
  ∀ (c c' : Bool) (a b e : DY.Bytes) (d : Option DY.Bytes) (ss₁ ss₂ : DY.Bytes),
    PeelKdf u₀ v₀ (pqxdhIkm a b e d ss₁) (pqxdhIkm a b e d ss₂) →
    B c (pqxdhIkm a b e d ss₁) → B c' (pqxdhIkm a b e d ss₂) → (c ^^ c') = true →
    (gamma' i S g ss₁).shape = (gamma' i S g ss₂).shape →
    ShapeModKem.KemLeaf ss₁ → ShapeModKem.KemLeaf ss₂ → ss₁ = ss₂

/-- Shape-equal sending and receiving seeds of available states are equal, given injectivity of the
peel-reached `DhHole` pairs and `KemCanonPeel` on the logged IKMs. -/
theorem seed_eq_of_holes (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) {st_s st₀ : TRState}
    (hst_s : st_s ∈ availableStates r (runTraceMoves r ms))
    (hst₀ : st₀ ∈ availableStates r (runTraceMoves r ms)) {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hhole : ∀ d₁ d₂ : DY.Bytes, Peel (kdfCk st_s.cks).2 mkSeed d₁ d₂ → DhHole d₁ → DhHole d₂ →
      (gamma' interpretation S g d₁).shape = (gamma' interpretation S g d₂).shape → d₁ = d₂)
    (hkem : KemCanonPeel interpretation S g (LoggedIkmR (runTraceMoves r ms)) (kdfCk st_s.cks).2 mkSeed)
    (hshape : (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
      (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed := by
  refine seed_eq_of_shape_eq_peel interpretation r S g ms hst_s hst₀ hseed hhole (fun c c' m₁ m₂ hP hm₁ hm₂ hp h => ?_) hshape
  obtain ⟨a₁, b₁, e₁, d₁, ss₁, rfl, ha₁, hb₁, he₁, hd₁, hk₁⟩ := ikmH_of_loggedIkmR hm₁
  obtain ⟨a₂, b₂, e₂, d₂, ss₂, rfl, ha₂, hb₂, he₂, hd₂, hk₂⟩ := ikmH_of_loggedIkmR hm₂
  unfold pqxdhIkm at h
  obtain ⟨_, h1⟩ := shape_concat_inj interpretation S g h
  obtain ⟨sha, h2⟩ := shape_concat_inj interpretation S g h1
  obtain ⟨shb, h3⟩ := shape_concat_inj interpretation S g h2
  obtain ⟨she, h4⟩ := shape_concat_inj interpretation S g h3
  have ha := hhole _ _ (.ikmDh1 hP.peel) ha₁ ha₂ sha
  have hb := hhole _ _ (.ikmDh2 hP.peel) hb₁ hb₂ shb
  have he := hhole _ _ (.ikmDh3 hP.peel) he₁ he₂ she
  subst ha hb he
  cases d₁ with
  | none =>
    cases d₂ with
    | none => rw [hkem c c' _ _ _ none ss₁ ss₂ hP hm₁ hm₂ hp h4 hk₁ hk₂]
    | some _ => exact (shape_kemLeaf_ne_concat interpretation S g hk₁ h4).elim
  | some v₁ =>
    cases d₂ with
    | none => exact (shape_kemLeaf_ne_concat interpretation S g hk₂ h4.symm).elim
    | some v₂ =>
      obtain ⟨shd, hss⟩ := shape_concat_inj interpretation S g h4
      have hd := hhole _ _ (.ikmDh4 hP.peel) (hd₁ v₁ rfl) (hd₂ v₂ rfl) shd; subst hd
      rw [hkem c c' _ _ _ (some v₁) ss₁ ss₂ hP hm₁ hm₂ hp hss hk₁ hk₂]

end Symbolic.Swarm.CREF.TR.G1.SkelLocal

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhIkm pqxdhKdf BundleHandles)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompPresPQXDH

/-- On any reachable trace `T`, the fresh KEM encapsulation coin `randTerm (t + 1) 32` of an
`AliceDone` event logged at `t + 5` is never attacker-known. -/
theorem aliceDone_kemCoin_not_attackerKnows {T : ExecTrace} (hT : ReachableTrace T)
    {t : Nat} {a b : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : HandshakeKeys}
    (hev : T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5)) :
    ¬ (randTerm (t + 1) 32).AttackerKnows T := fun hk => by
  have hinv := spqrInv_of_reachable _ hT
  obtain ⟨t', _, htEq, hslot, _⟩ := hinv.aliceDone a b ikA ikB spk pqpk opk ek ct keys (t + 5) hev
  have ht : t' = t := by omega
  subst ht; exact not_pub_coins hinv hslot (pub_of_knows hinv hk)

theorem pqxdhIkm_kemLeaf_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {a₁ b₁ e₁ a₂ b₂ e₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes} {ss₁ ss₂ : DY.Bytes}
    (hk₁ : ShapeModKem.KemLeaf ss₁) (hk₂ : ShapeModKem.KemLeaf ss₂)
    (h : pqxdhIkm a₁ b₁ e₁ d₁ ss₁ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂) : ss₁ = ss₂ := by
  unfold pqxdhIkm at h
  have h4 := (Symbolic.Swarm.CREF.TR.G1.concat_injective
    (Symbolic.Swarm.CREF.TR.G1.concat_injective
      (Symbolic.Swarm.CREF.TR.G1.concat_injective
        (Symbolic.Swarm.CREF.TR.G1.concat_injective h).2).2).2).2
  cases d₁ with
  | none =>
    cases d₂ with
    | none => exact h4
    | some _ => exact (ShapeModKem.shape_kemLeaf_ne_concat i S g hk₁ (congrArg (fun z => (gamma' i S g z).shape) h4)).elim
  | some _ =>
    cases d₂ with
    | none => exact (ShapeModKem.shape_kemLeaf_ne_concat i S g hk₂ (congrArg (fun z => (gamma' i S g z).shape) h4.symm)).elim
    | some _ => exact (Symbolic.Swarm.CREF.TR.G1.concat_injective h4).2

theorem loggedPQEv_iff_eventLogged {T : ExecTrace} {ev : PQXDHEvent} :
    LoggedPQEv T ev ↔ ∃ j, T.EventLoggedAt ev j := by
  simp only [DY.Trace.EventLoggedAt_eq_1]
  exact ⟨fun ⟨j, ⟨_⟩, hj, rfl⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, ⟨ev⟩, hj, rfl⟩⟩

private theorem aliceBob_kemCanon_step (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {T : ExecTrace} (hT : ReachableTrace T) (hKem32 : AliceKemLen32 i S g T)
    {j₁ j₂ : Nat} {a₁ b₁ : Participant} {ikA₁ ikB₁ spk₁ pq₁ : DY.Bytes} {opk₁ : Option DY.Bytes}
    {ek₁ ct₁ : DY.Bytes} {keys₁ : HandshakeKeys}
    {b₂ a₂ : Participant} {ikB₂ ikA₂ spk₂ pq₂ : DY.Bytes} {opk₂ : Option DY.Bytes}
    {ek₂ ct₂ : DY.Bytes} {keys₂ : HandshakeKeys}
    {a b e : DY.Bytes} {d : Option DY.Bytes} {ssA ssB : DY.Bytes}
    (hevA : T.EventLoggedAt (PQXDHEvent.AliceDone a₁ b₁ ikA₁ ikB₁ spk₁ pq₁ opk₁ ek₁ ct₁ keys₁) j₁)
    (hevB : T.EventLoggedAt (PQXDHEvent.BobDone b₂ a₂ ikB₂ ikA₂ spk₂ pq₂ opk₂ ek₂ ct₂ keys₂) j₂)
    (hdA : CtKeysIkm ct₁ keys₁ (pqxdhIkm a b e d ssA))
    (hdB : CtKeysIkm ct₂ keys₂ (pqxdhIkm a b e d ssB))
    (hkA : ShapeModKem.KemLeaf ssA) (hkB : ShapeModKem.KemLeaf ssB)
    (hsh : (gamma' i S g ssA).shape = (gamma' i S g ssB).shape) : ssA = ssB := by
  obtain ⟨u, sA, rfl, _, _, _, _, hag, _⟩ :=
    (spqrInv_of_reachable _ hT).aliceDone a₁ b₁ ikA₁ ikB₁ spk₁ pq₁ opk₁ ek₁ ct₁ keys₁ j₁ hevA
  have hkeysA' : ∃ (a₂ b₂ e₂ : DY.Bytes) (d₂ : Option DY.Bytes),
      keys₁ = pqxdhKdf (pqxdhIkm a₂ b₂ e₂ d₂ (DY.PQKem.kemEncap pq₁ (randTerm (u + 1) 32)).2) := by
    change (ct₁, keys₁) = DY.Libsignal.PQXDH.aliceAgreement sA (randTerm u 32) ikB₁ spk₁ pq₁ opk₁
      (randTerm (u + 1) 32) at hag
    rcases hk : DY.PQKem.kemEncap pq₁ (randTerm (u + 1) 32) with ⟨_, _⟩
    unfold DY.Libsignal.PQXDH.aliceAgreement at hag; rw [hk] at hag
    simp only [Prod.mk.injEq] at hag; exact ⟨_, _, _, _, hag.2⟩
  obtain ⟨_, _, _, _, hkeysA'⟩ := hkeysA'
  obtain ⟨_, _, _, _, _, _, _, hkeysA, _⟩ := hdA
  have hssA : ssA = (DY.PQKem.kemEncap pq₁ (randTerm (u + 1) 32)).2 :=
    pqxdhIkm_kemLeaf_eq i S g hkA (.inl ⟨_, _, rfl⟩)
      ((Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective
        (Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective
          (congrArg HandshakeKeys.rk (hkeysA.symm.trans hkeysA'))).1).2)
  obtain ⟨_, _, _, _, _, hkemB, hikmB, _, _⟩ := hdB
  have hlen := hKem32 u a₁ b₁ ikA₁ ikB₁ spk₁ pq₁ opk₁ ek₁ ct₁ keys₁ hevA
  rcases hkemB with ⟨pk₂, e₂', hct₂, rfl⟩ | ⟨sk₂, rfl⟩
  · have hssB := pqxdhIkm_kemLeaf_eq i S g hkB (.inl ⟨pk₂, e₂', rfl⟩) hikmB
    rw [hssA, hssB] at hsh ⊢
    obtain ⟨_, _, hencEq, _, _, heSh⟩ := Stage1Kyber.eq_kemSS_of_shape_eq_kemSS_len32 i S g hlen hsh.symm
    obtain ⟨_, rfl⟩ := Stage1Kyber.kemEncap_snd_inj hencEq
    have heEq := (eq_randTerm32_of_shape_eq i S g (u + 1) heSh.symm).symm; subst heEq
    rcases kemEncap_fst_attackerKnows_inv hT
        (hct₂ ▸ (bobDone_ct_pqpk_attackerKnows_of_reachable hT hevB).1) with
      hkCoin | ⟨t', _, _, _, _, _, _, _, _, _, _, hev', hpqEq, hrndEq⟩
    · exact absurd hkCoin (aliceDone_kemCoin_not_attackerKnows hT hevA)
    · have hu : u = t' := by have := (Stage1Kyber.randTerm_inj hrndEq).1; omega
      subst hu; rw [DY.Trace.EventLoggedAt_eq_1] at hevA hev'
      have h2 := hevA.symm.trans hev'; injection h2 with h2; injection h2 with h2
      cases h2; subst hpqEq; rfl
  · have hssB := pqxdhIkm_kemLeaf_eq i S g hkB (.inr ⟨sk₂, ct₂, rfl⟩) hikmB
    rw [hssA, hssB] at hsh
    obtain ⟨_, _, heq, _⟩ := Stage1Kyber.eq_kemSS_of_shape_eq_kemSS_len32 i S g hlen hsh.symm
    have hnone := (Stage1Kyber.view?_kemRejKey_disjoint sk₂ ct₂).2.2.2.2.2.2.2.2.2.1
    rw [heq, Stage1Kyber.kemEncap_snd_eq_pack, Stage1Kyber.view_kemSS_pack] at hnone; cases hnone

/-- `KemCanonPeel` holds on `LoggedIkmR T` for any reachable trace `T` satisfying
`AliceKemLen32 i S g T`. -/
theorem kemCanonPeel_of_aliceKemLen32 (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {T : ExecTrace} (hT : ReachableTrace T) (hKem32 : AliceKemLen32 i S g T)
    (u₀ v₀ : DY.Bytes) : SkelLocal.KemCanonPeel i S g (LoggedIkmR T) u₀ v₀ := by
  intro c c' _ _ _ _ _ _ _ hB₁ hB₂ hxor hsh hk₁ hk₂
  obtain ⟨ev₁, hlog₁, hd₁⟩ := hB₁; obtain ⟨ev₂, hlog₂, hd₂⟩ := hB₂
  obtain ⟨_, hev₁⟩ := loggedPQEv_iff_eventLogged.mp hlog₁
  obtain ⟨_, hev₂⟩ := loggedPQEv_iff_eventLogged.mp hlog₂
  cases c <;> cases c'
  · cases hxor
  · cases ev₁ <;> simp only [DoneIkmR] at hd₁
    cases ev₂ <;> simp only [DoneIkmR] at hd₂
    exact aliceBob_kemCanon_step i S g hT hKem32 hev₁ hev₂ hd₁ hd₂ hk₁ hk₂ hsh
  · cases ev₁ <;> simp only [DoneIkmR] at hd₁
    cases ev₂ <;> simp only [DoneIkmR] at hd₂
    exact (aliceBob_kemCanon_step i S g hT hKem32 hev₂ hev₁ hd₂ hd₁ hk₂ hk₁ hsh.symm).symm
  · cases hxor

/-! ## `AliceKemLen32` from `MatchedPrefix` -/

section AliceKemLen32Proof

open DY.Libsignal.TripleRatchet (spqrA2B TREvent TRState)
open DY.Libsignal.PQXDH (serializedIk)
open Symbolic.Proofs.DyWP.CompStepWP
open Symbolic.Swarm.COMPOSED.CompTrace (Preserves)

private def NoNewAliceDone (tr₀ tr : ExecTrace) : Prop :=
  ∀ ev idx, isAliceDone ev = true → tr.EventLoggedAt ev idx → tr₀.EventLoggedAt ev idx

private theorem noNewAD_other {E : Type} [ExecTraceTypes.Has E] {tr₀ tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by rfl)
    (h : NoNewAliceDone tr₀ tr) : NoNewAliceDone tr₀ (tr.append e) :=
  fun ev idx had hev => h ev idx had (eventLoggedAt_append_other hev hnone)

private theorem noNewAD_pq {tr₀ tr : ExecTrace} {e : PQXDHEvent} (he : isAliceDone e = false)
    (h : NoNewAliceDone tr₀ tr) : NoNewAliceDone tr₀ (tr.append (EvE e)) := fun ev idx had hev => by
  rcases eventLoggedAt_append_ev_iff.mp hev with ⟨_, h'⟩ | ⟨_, rfl⟩
  · exact h ev idx had h'
  · rw [he] at had; cases had

private def aliceStartTr9 (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : ExecTrace :=
  let tr1 := tr.append (RndE 32); let tr2 := tr1.append (RndE 32)
  let dhsA := randTerm tr2.length 32
  let stA : TRState :=
    { peer := b, myIk := serializedIk o.ikA, peerIk := serializedIk o.ikB,
      rk := (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA).1, dhs := dhsA,
      cks := (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA).2, ns := 0, pn := 0,
      sid := Concat.concat (dhPk dhsA) o.keys.rk, initiator := true, rIdx := 1,
      recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
      spqr := DY.Spqr.spqrInit o.keys.pqr spqrA2B }
  let tr5 := ((tr2.append (RndE 32)).append (NetE o.ek)).append (NetE o.ct)
  let tr6 := tr5.append (EvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))
  ((tr6.append (TREvE (.InitSession a b (dhPk dhsA) o.spk))).append
    (CEvE (.HandshakeSession (stA.sessionInfo a) tr5.length))).append (TRStE a stA)

@[simp] private theorem length_append_entry_asl {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (x : E) : (tr.append x).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem at?_append_self_asl {E A : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has A]
    (tr : ExecTrace) (x : E) {k : Nat} (hk : k = tr.length) :
    ((tr.append x).at? k : Option A) = TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) := by
  subst hk
  have hlt : tr.length < (tr.append x).length := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  simp only [DY.Trace.at?, hlt, ↓reduceDIte]
  simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2, ↓reduceDIte]

local macro "asl_at?_tr9_tac" : tactic =>
  `(tactic| (dsimp only [aliceStartTr9]
             repeat (rw [_root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_append_of_lt _ _
               (by simp only [length_append_entry_asl]; omega)])
             rw [at?_append_self_asl _ _ (by simp [length_append_entry_asl])]
             try simp only [length_append_entry_asl, Nat.add_assoc]
             rfl))

private theorem newIndices_aliceStartTr9 (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newIndices tr (aliceStartTr9 tr a b o) = [tr.length, tr.length + 1, tr.length + 2, tr.length + 3,
      tr.length + 4, tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8] := by
  have hlen : (aliceStartTr9 tr a b o).length = tr.length + 9 := by
    dsimp only [aliceStartTr9]; simp only [length_append_entry_asl]
  unfold newIndices; rw [hlen, Nat.add_sub_cancel_left]; simp [List.range', Nat.add_assoc]

private theorem aliceStartTr9_vis_facts (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newRandoms tr (aliceStartTr9 tr a b o) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32),
       (randTerm (tr.length + 2) 32, 32)] ∧
    eventIdx isAliceDone tr (aliceStartTr9 tr a b o) = some (tr.length + 5) ∧
    exposures tr (aliceStartTr9 tr a b o) = [] := by
  have hr : ∀ k < 9, ((aliceStartTr9 tr a b o).at? (tr.length + k) : Option DY.Random.ExecEntryT) =
      if k < 3 then some (RndE 32) else none := fun k hk => by interval_cases k <;> asl_at?_tr9_tac
  have hpq : ∀ k < 9, (aliceStartTr9 tr a b o).getEventAt PQXDHEvent (tr.length + k) =
      if k = 5 then some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)
      else none := fun k hk => by
    simp only [DY.Trace.getEventAt_eq_1]
    have h : ((aliceStartTr9 tr a b o).at? (tr.length + k) : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) =
        if k = 5 then some (EvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))
        else none := by interval_cases k <;> asl_at?_tr9_tac
    split_ifs at h ⊢ <;> simp [h, EvE]
  have htr : ∀ k < 9, (aliceStartTr9 tr a b o).getEventAt TREvent (tr.length + k) =
      if k = 6 then some (.InitSession a b (dhPk (randTerm (tr.length + 2) 32)) o.spk)
      else none := fun k hk => by
    simp only [DY.Trace.getEventAt_eq_1]
    have h : ((aliceStartTr9 tr a b o).at? (tr.length + k) : Option (ProtocolEvent.ExecEntryT TREvent)) =
        if k = 6 then some (TREvE (.InitSession a b (dhPk (randTerm (tr.length + 2) 32)) o.spk))
        else none := by interval_cases k <;> asl_at?_tr9_tac
    split_ifs at h ⊢ <;> simp [h, TREvE]
  have hr0 := hr 0 (by omega); have hp0 := hpq 0 (by omega); have ht0 := htr 0 (by omega)
  simp only [Nat.add_zero] at hr0 hp0 ht0
  refine ⟨?_, ?_, ?_⟩
  · unfold newRandoms; rw [newIndices_aliceStartTr9]
    simp [hr0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), hr 4 (by omega),
      hr 5 (by omega), hr 6 (by omega), hr 7 (by omega), hr 8 (by omega), RndE]
  · unfold eventIdx; rw [newIndices_aliceStartTr9]
    simp [hp0, hpq 1 (by omega), hpq 2 (by omega), hpq 3 (by omega), hpq 4 (by omega),
      hpq 5 (by omega), isAliceDone]
  · unfold exposures pqExposureAt trExposureAt; rw [newIndices_aliceStartTr9]
    simp [hp0, hpq 1 (by omega), hpq 2 (by omega), hpq 3 (by omega), hpq 4 (by omega),
      hpq 5 (by omega), hpq 6 (by omega), hpq 7 (by omega), hpq 8 (by omega),
      ht0, htr 1 (by omega), htr 2 (by omega), htr 3 (by omega), htr 4 (by omega),
      htr 5 (by omega), htr 6 (by omega), htr 7 (by omega), htr 8 (by omega)]

private theorem run_discard_snd {α : Type} (f : Traceful α) (tr : ExecTrace) :
    ((f >>= fun _ => Pure.pure ()).run tr).2.val = (f.run tr).2.val := by
  rw [run_bind_snd]; cases (f.run tr).1
  · rfl
  · dsimp only; rw [DY.Traceful.run_eq_1 (Pure.pure ())]; rfl

private theorem aliceStart_kyberCoin_mem_vis (a0 b0 : Participant) (id0 reg0 : Nat)
    (bh : BundleHandles) (shown : Nat) {tr : ExecTrace} {ev : PQXDHEvent} {t : Nat}
    (hanc : (Move.aliceStart a0 b0 id0 reg0 bh shown).LogsSessionCompletion tr)
    (hnot : ¬ tr.EventLoggedAt ev (t + 5))
    (hev : ((Move.aliceStart a0 b0 id0 reg0 bh shown).next tr).EventLoggedAt ev (t + 5)) :
    (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈
      (Move.aliceStart a0 b0 id0 reg0 bh shown).vis tr := by
  let m := Move.aliceStart a0 b0 id0 reg0 bh shown
  have hmnext : m.next tr = ((DY.Libsignal.Composed.aliceStart a0 b0 id0 reg0 bh).run tr).2.val :=
    run_discard_snd _ tr
  let P : ExecTrace → Prop := fun tr' =>
    tr' = tr ∨ tr' = tr.append (RndE 32) ∨ ∃ o, tr' = aliceStartTr9 tr a0 b0 o
  have hInv : P ((DY.Libsignal.Composed.aliceStart a0 b0 id0 reg0 bh).run tr).2.val := by
    sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
    refine bind_aliceHandshake_at (Inv := P) a0 b0 id0 reg0 bh tr (.inl rfl) (.inr (.inl rfl))
      fun ikA ikBPk _ spkPk _ pqPk _ opk _ _ _ _ _ _ _ =>
        .inr (.inr ⟨aliceOut tr ikA ikBPk spkPk pqPk opk, by
          simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1,
            DY.Network.sendMessage_eq_1, DY.ProtocolEvent.logEvent_eq_1,
            DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
            DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]; rfl⟩)
  rcases hInv with hm | hm | ⟨o, hm⟩
  · rw [← hmnext] at hm; exact absurd (hm ▸ hev) hnot
  · rw [← hmnext] at hm; exact absurd (eventLoggedAt_append_other (hm ▸ hev) rfl) hnot
  · rw [← hmnext] at hm; have hev' := hm ▸ hev
    have ht : t = tr.length := by
      dsimp only [aliceStartTr9] at hev'
      have h6 := eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other hev' rfl) rfl) rfl
      rcases eventLoggedAt_append_ev_iff.mp h6 with ⟨_, h5⟩ | ⟨hidx, _⟩
      · exact absurd (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other
          (eventLoggedAt_append_other (eventLoggedAt_append_other h5 rfl) rfl) rfl) rfl) rfl) hnot
      · simp only [length_append_entry_asl] at hidx; omega
    subst ht
    obtain ⟨hnr, hevIdx, hexp⟩ := aliceStartTr9_vis_facts tr a0 b0 o
    have hex := hanc.2 (tr.length + 5) (hm.symm ▸ hevIdx)
    have hvisEq : m.vis tr =
        (((⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ : VisEntry) ::
          rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32)) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]).take shown := by
      dsimp only [m, Move.vis]; rw [hm, hexp, List.append_nil]; unfold aliceVis; rw [hnr, hevIdx]; rfl
    rw [hvisEq] at hex ⊢
    by_cases hle : shown ≤ (⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ ::
        rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32)).length
    · rw [List.take_append_of_le_length hle] at hex
      obtain ⟨v, hvMem, hvAnc⟩ := hex
      rcases List.mem_cons.mp (List.mem_of_mem_take hvMem) with rfl | hw
      · cases hvAnc
      · rcases List.mem_cons.mp hw with rfl | hw
        · cases hvAnc
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases hvAnc
    · rw [List.take_append, List.take_of_length_le (by omega)]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨0, by simp [List.mem_range], rfl⟩)))

private theorem move_not_aliceDone_of_nonAliceStart (m : Move)
    (hnotAs : ∀ a b i r h s, m ≠ .aliceStart a b i r h s) :
    ∀ tr ev idx, isAliceDone ev = true → (m.next tr).EventLoggedAt ev idx → tr.EventLoggedAt ev idx := by
  intro tr ev idx had hev
  have hP : NoNewAliceDone tr (m.next tr) :=
    Symbolic.Proofs.Swarm.Compress.CompPres.preserves_move_inertTR (P := NoNewAliceDone tr) m
      (fun _ => noNewAD_other) (fun _ => noNewAD_other) (fun _ => noNewAD_other) (fun _ _ => noNewAD_other)
      (fun ev h => noNewAD_pq (by cases ev <;> first | rfl | exact h.elim))
      (fun a b w _ => Symbolic.Proofs.Swarm.Compress.CompPres.preserves_setupAct a b w
        (fun _ => noNewAD_other) (fun _ => noNewAD_other) (fun _ _ _ => noNewAD_pq rfl)
        (fun _ => noNewAD_pq rfl) (fun _ => noNewAD_pq rfl) (fun _ => noNewAD_pq rfl)
        (fun _ _ => noNewAD_other))
      (fun a b i r h s hm => absurd hm (hnotAs a b i r h s))
      (fun b a kh r mh pq sp _ _ => preserves_bobStart (fun _ _ => noNewAD_other)
        (fun _ _ => noNewAD_other) (fun _ _ _ => noNewAD_pq rfl)
        (fun _ _ _ _ _ _ _ _ _ _ _ => noNewAD_pq rfl)
        (fun _ _ => noNewAD_other) (fun _ _ => noNewAD_other) (fun _ _ _ => noNewAD_other)
        b a kh r mh pq sp)
      tr (fun _ _ _ h => h)
  exact hP ev idx had hev

private theorem runMoves_kyberCoin_mem_vis : ∀ (ms : List Move) (tr : ExecTrace),
    MovesAnchored ms tr → ∀ {ev : PQXDHEvent} {t : Nat}, isAliceDone ev = true →
    ¬ tr.EventLoggedAt ev (t + 5) → (runMoves ms tr).1.EventLoggedAt ev (t + 5) →
    (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ (runMoves ms tr).2
  | [], _, _, _, _, _, hnot, hev => absurd hev hnot
  | m :: ms, tr, ⟨hanc, hancs⟩, ev, t, had, hnot, hev => by
    rw [runMoves_cons_fst] at hev; rw [runMoves_cons_snd]
    by_cases hm : (m.next tr).EventLoggedAt ev (t + 5)
    · cases m with
      | aliceStart a0 b0 id0 reg0 bh shown =>
        exact List.mem_append_left _ (aliceStart_kyberCoin_mem_vis a0 b0 id0 reg0 bh shown hanc hnot hm)
      | _ =>
        exact absurd (move_not_aliceDone_of_nonAliceStart _ (by intros; rintro ⟨⟩) tr ev (t + 5) had hm) hnot
    · exact List.mem_append_right _ (runMoves_kyberCoin_mem_vis ms (m.next tr) hancs had hm hev)

/-- Under `MatchedPrefix`, every `AliceDone` event on `runTraceMoves r ms` is matched by a
`.kyberCoin 0` visible entry forcing `(gamma i S g (randTerm (t + 1) 32)).length = 32`. -/
theorem aliceKemLen32_of_matchedPrefix {i : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} (hmp : MatchedPrefix i r S who g ms τ) :
    AliceKemLen32 i S g (runTraceMoves r ms) := by
  intro t a b ikA ikB spk pqpk opk ek ct keys hev
  have hNotSetup : ¬ (setupTrace r).EventLoggedAt
      (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) := fun hs => by
    have h0 := move_not_aliceDone_of_nonAliceStart r.setupMove (by intros; rintro ⟨⟩) Trace.nil _ (t + 5) rfl hs
    simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte] at h0
    cases h0
  have hMemVis : (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ runVis r ms := by
    unfold runVis; rw [runMoves_cons_snd]
    exact List.mem_append_right _ (runMoves_kyberCoin_mem_vis ms (setupTrace r) hmp.2.1.2.2.1.2.1 rfl hNotSetup hev)
  have hfor := hmp.2.2.2.2.2
  have hex : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y := by
    intro _ _ _ xs ys h; induction h with
    | nil => intro _ hy; cases hy
    | cons hr _ ih =>
      intro _ hy; rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨x, hx, hrx⟩ := ih hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩
  obtain ⟨_, _, _, _, _, htEq, hlen, _⟩ := hex hfor hMemVis
  injection htEq with htEq'; subst htEq'; exact hlen

end AliceKemLen32Proof

end Symbolic.Swarm.CREF.TR.G1.Spine
