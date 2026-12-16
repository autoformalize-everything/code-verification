/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.DyWP.ComposedWP
public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Composed Key-Schedule Invariant and Session Uniqueness

Defines the step-1 anchored root-key and chain-root schedule relations (`CompRkSteps`,
`CompChainRootFrom1`), the session-origin predicate `CompSessionAt`, and the composed key-schedule
invariant `CompScheduleInv`, proving its preservation on all reachable composed traces.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse DY.DiffieHellman DY.KdfExtract DY.Concat DY.Literal DY.SymEnc DY.Trunc
open DY.X25519 DY.Spqr DY.TrWire DY.PQKem DY.Signature
open DY.Libsignal.TripleRatchet DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED.CompTermAlgebra Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.Swarm.Compress.CompPres (NonDonePQPres)

/-! ## Role Parity and Diffie-Hellman Injectivity -/

/-- Parity of `rIdx` for a given role: `1` for initiator (`aliceStart`), `0` for responder (`bobStart`). -/
@[expose] def roleParity (initiator : Bool) : Nat := if initiator then 1 else 0

theorem dh_right_inj {p₁ p₂ sk : Bytes} (h : dh p₁ sk = dh p₂ sk) : p₁ = p₂ := by
  have hpack₂ := Bytes.pack_view? DiffieHellman.DhPk.SubF p₂
  rcases hp₂ : p₂.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨a⟩⟩
  · have hpack₁ := Bytes.pack_view? DiffieHellman.DhPk.SubF p₁
    rcases hp₁ : p₁.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨b⟩⟩
    · have hview := congrArg (fun x : Bytes => x.view? DiffieHellman.Dh.SubF) h
      dsimp only [dh, CanDH.dh] at hview; rw [hp₁, hp₂] at hview
      simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hview
      exact hview.1
    · rw [hp₁] at hpack₁; have hp₁_eq : p₁ = dhPk b := hpack₁.symm; subst hp₁_eq
      rcases dh_eq_dh_dhPk_cases h.symm with ⟨hp₂_eq, _⟩ | ⟨hp₂_eq, _⟩ <;>
        (rw [hp₂_eq] at hp₂; simp only [dhPk, CanDH.dhPk, BytesView.view_pack] at hp₂; cases hp₂)
  · rw [hp₂] at hpack₂; have hp₂_eq : p₂ = dhPk a := hpack₂.symm; subst hp₂_eq
    rcases dh_eq_dh_dhPk_cases h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem dh_left_inj {p sk₁ sk₂ : Bytes} (h : dh p sk₁ = dh p sk₂) : sk₁ = sk₂ :=
  Classical.byContradiction fun hne =>
    let ⟨hp₁, hp₂⟩ := dh_eq_of_sk_ne hne h; hne (dhPk_inj (hp₂.symm.trans hp₁))

/-! ## Step-1 Anchored Schedule Relations -/

/-- Step-1 anchored root-key derivation relation. -/
inductive CompRkSteps (dh₁ : Bytes) : Nat → Bytes → Bytes → Prop
  | zero (rk₀ : Bytes) : CompRkSteps dh₁ 0 rk₀ rk₀
  | step_one (rk₀ : Bytes) : CompRkSteps dh₁ 1 rk₀ (kdfRk rk₀ dh₁).1
  | step_succ {k : Nat} {rk₀ rk₁ pk sk : Bytes} :
      CompRkSteps dh₁ (k + 1) rk₀ rk₁ → CompRkSteps dh₁ (k + 2) rk₀ (createChain rk₁ pk sk).1

theorem CompRkSteps.saltDepth_eq {dh₁ : Bytes} {d : Nat} {rk₀ rk : Bytes}
    (h : CompRkSteps dh₁ d rk₀ rk) : saltDepth rk = saltDepth rk₀ + 2 * d := by
  induction h with
  | zero => simp
  | step_one => simp [kdfRk, hkdfBlock1, hmac, saltDepth_kdfExtract]
  | step_succ _ ih => simp only [saltDepth_createChain_fst, ih]; omega

private theorem CompRkSteps.pos_inj_aux {dh₁ dh₂ rk₀₁ rk₀₂ rk : Bytes} {d : Nat}
    (hd : 1 ≤ d) (h₁ : CompRkSteps dh₁ d rk₀₁ rk) (h₂ : CompRkSteps dh₂ d rk₀₂ rk) :
    rk₀₁ = rk₀₂ ∧ dh₁ = dh₂ := by
  induction h₁ generalizing dh₂ rk₀₂ with
  | zero => omega
  | step_one => generalize hrk : (kdfRk _ _).1 = rk' at h₂; cases h₂ with | step_one => exact kdfRk_fst_inj hrk
  | @step_succ k _ rk₁ pk sk h₁_prev ih =>
    generalize hrk : (createChain rk₁ pk sk).1 = rk' at h₂
    cases h₂ with | step_succ h₂_prev => obtain ⟨hrk₁, _⟩ := createChain_fst_inj hrk; exact ih (by omega) (hrk₁ ▸ h₂_prev)

theorem CompRkSteps.pos_inj {dh₁ dh₂ ikm₁ ikm₂ rk : Bytes} {d₁ d₂ : Nat}
    (hd₁ : 1 ≤ d₁) (h₁ : CompRkSteps dh₁ d₁ (pqxdhKdf ikm₁).rk rk)
    (h₂ : CompRkSteps dh₂ d₂ (pqxdhKdf ikm₂).rk rk) : d₁ = d₂ ∧ ikm₁ = ikm₂ ∧ dh₁ = dh₂ := by
  have hd_eq : d₁ = d₂ := by
    have hs₁ := h₁.saltDepth_eq; have hs₂ := h₂.saltDepth_eq; simp only [saltDepth_pqxdhKdf_rk] at hs₁ hs₂; omega
  subst hd_eq; obtain ⟨hrk₀, hdh⟩ := h₁.pos_inj_aux hd₁ h₂; exact ⟨rfl, pqxdhKdf_rk_inj hrk₀, hdh⟩

theorem CompRkSteps.step_pos {dh₁ rk₀ rk : Bytes} {d : Nat} (hpos : 1 ≤ d)
    (hrk : CompRkSteps dh₁ d rk₀ rk) (pk sk : Bytes) :
    CompRkSteps dh₁ (d + 1) rk₀ (createChain rk pk sk).1 := by
  rcases d with _ | _; · omega
  exact .step_succ hrk

theorem isChainRoot_kdfRk_snd (rk dhOut : Bytes) : IsChainRoot (kdfRk rk dhOut).2 :=
  fun x h => hkdfBlock2_ne_kdfCk_fst _ _ x h

/-- Step-1 anchored chain-root derivation relation. -/
@[expose] def CompChainRootFrom1 (dh₁ ikm : Bytes) (m : Nat) (ck₀ : Bytes) : Prop :=
  match m with
  | 0 => ck₀ = (pqxdhKdf ikm).ck
  | 1 => ck₀ = (kdfRk (pqxdhKdf ikm).rk dh₁).2
  | k + 2 => ∃ rk pk sk, CompRkSteps dh₁ (k + 1) (pqxdhKdf ikm).rk rk ∧ ck₀ = (createChain rk pk sk).2

theorem CompChainRootFrom1.isChainRoot {dh₁ ikm : Bytes} {m : Nat} {ck₀ : Bytes}
    (h : CompChainRootFrom1 dh₁ ikm m ck₀) : IsChainRoot ck₀ := by
  rcases m with _ | _ | _
  · subst h; exact isChainRoot_pqxdhKdf_ck ikm
  · subst h; exact isChainRoot_kdfRk_snd _ _
  · obtain ⟨rk, pk, sk, _, rfl⟩ := h; exact isChainRoot_createChain_snd rk pk sk

theorem CompChainRootFrom1.saltDepth_eq {dh₁ ikm : Bytes} {m : Nat} {ck₀ : Bytes}
    (h : CompChainRootFrom1 dh₁ ikm m ck₀) : saltDepth ck₀ = 2 + 2 * m := by
  rcases m with _ | _ | _
  · subst h; simp
  · subst h; simp [kdfRk, hkdfBlock2, hmac, saltDepth_kdfExtract]
  · obtain ⟨_, _, _, hrk, rfl⟩ := h; rw [saltDepth_createChain_snd, hrk.saltDepth_eq, saltDepth_pqxdhKdf_rk]; omega

theorem CompChainRootFrom1.eq_iff {dh₁ dh₂ ikm₁ ikm₂ ck₀ : Bytes} {m₁ m₂ : Nat}
    (h₁ : CompChainRootFrom1 dh₁ ikm₁ m₁ ck₀) (h₂ : CompChainRootFrom1 dh₂ ikm₂ m₂ ck₀) :
    m₁ = m₂ ∧ ikm₁ = ikm₂ ∧ (1 ≤ m₁ → dh₁ = dh₂) := by
  have hm : m₁ = m₂ := by have hd₁ := h₁.saltDepth_eq; have hd₂ := h₂.saltDepth_eq; omega
  subst hm; refine ⟨rfl, ?_⟩; rcases m₁ with _ | _ | k
  · exact ⟨pqxdhKdf_ck_inj (h₁.symm.trans h₂), fun h => by omega⟩
  · obtain ⟨hrk, hdh⟩ := kdfRk_snd_inj (h₁.symm.trans h₂); exact ⟨pqxdhKdf_rk_inj hrk, fun _ => hdh⟩
  · obtain ⟨_, _, _, hrk₁, hck₁⟩ := h₁; obtain ⟨_, _, _, hrk₂, hck₂⟩ := h₂
    obtain ⟨hrk_eq, _⟩ := createChain_snd_inj (hck₁.symm.trans hck₂)
    obtain ⟨_, hikm, hdh⟩ := hrk₁.pos_inj (Nat.succ_le_succ (Nat.zero_le k)) (hrk_eq ▸ hrk₂)
    exact ⟨hikm, fun _ => hdh⟩

theorem CompChainRootFrom1.of_step_pos {dh₁ ikm rk : Bytes} {d : Nat} (hpos : 1 ≤ d)
    (hrk : CompRkSteps dh₁ d (pqxdhKdf ikm).rk rk) (pk sk : Bytes) :
    CompChainRootFrom1 dh₁ ikm (d + 1) (createChain rk pk sk).2 := by
  rcases d with _ | _; · omega
  exact ⟨rk, pk, sk, hrk, rfl⟩

/-! ## Session-Origin Predicate and Schedule Invariant -/

/-- Concrete session-origin invariant `CompSessionAt tr s doneIdx ikm dh1`. -/
@[expose] def CompSessionAt (tr : ExecTrace) (s : SessionInfo) (doneIdx : Nat) (ikm dh₁ : Bytes) : Prop :=
  tr.EventLogged (ComposedEvent.HandshakeSession s doneIdx) ∧ HandshakeKeysAt tr doneIdx (pqxdhKdf ikm) ∧
  if s.initiator then
    ∃ a b t₀ ikA ikB spk pqpk opk ct dh1 dh2 dh4,
      RandAt tr t₀ 32 ∧ RandAt tr (t₀ + 1) 32 ∧ RandAt tr (t₀ + 2) 32 ∧ doneIdx = t₀ + 5 ∧
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk
        (DiffieHellman.dhPk (mkRand t₀ 32)) ct (pqxdhKdf ikm)) doneIdx ∧
      s = { sid := Concat.concat (DiffieHellman.dhPk (mkRand (t₀ + 2) 32)) (pqxdhKdf ikm).rk,
            initiator := true, me := a, peer := b } ∧
      ikm = pqxdhIkm dh1 dh2 (DiffieHellman.dh (DY.X25519.normalizeX25519Key spk) (mkRand t₀ 32)) dh4
        (PQKem.kemEncap pqpk (mkRand (t₀ + 1) 32)).2 ∧
      dh₁ = DiffieHellman.dh (DY.X25519.normalizeX25519Key spk) (mkRand (t₀ + 2) 32)
  else
    ∃ b a t_spk ikB ikA spkSk pqsk opk ek ct dh4 e, spkSk = mkRand t_spk 32 ∧ RandAt tr (t_spk + 1) 64 ∧ ikB ≠ spkSk ∧
      tr.EventLoggedAt (PQXDHEvent.BobDone b a (DiffieHellman.dhPk ikB) ikA
        (DiffieHellman.dhPk spkSk) (PQKem.kemPk pqsk) opk ek ct (pqxdhKdf ikm)) doneIdx ∧
      s.me = b ∧ s.peer = a ∧
      ikm = pqxdhIkm (DiffieHellman.dh (DY.X25519.normalizeX25519Key ikA) spkSk)
        (DiffieHellman.dh (DY.X25519.normalizeX25519Key ek) ikB)
        (DiffieHellman.dh (DY.X25519.normalizeX25519Key ek) spkSk) dh4 e ∧
      ∃ pk, s.sid = Concat.concat (DY.X25519.normalizeX25519Key pk) (pqxdhKdf ikm).rk ∧
        dh₁ = DiffieHellman.dh (DY.X25519.normalizeX25519Key pk) spkSk

theorem CompSessionAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {s : SessionInfo} {doneIdx : Nat} {ikm dh₁ : Bytes}
    (h : CompSessionAt tr s doneIdx ikm dh₁) : CompSessionAt tr' s doneIdx ikm dh₁ := by
  obtain ⟨hlog, hhk, hrole⟩ := h; refine ⟨eventLogged_mono hle hlog, handshakeKeysAt_mono hle hhk, ?_⟩
  split at hrole <;> rename_i hinit
  · simp only [hinit, ↓reduceIte]
    obtain ⟨a, b, t₀, ikA, ikB, spk, pqpk, opk, ct, dh1, dh2, dh4, hr0, hr1, hr2, hd, hev, hs, hikm, hdh⟩ := hrole
    exact ⟨a, b, t₀, ikA, ikB, spk, pqpk, opk, ct, dh1, dh2, dh4, randAt_mono hle hr0, randAt_mono hle hr1,
      randAt_mono hle hr2, hd, eventLoggedAt_mono hle hev, hs, hikm, hdh⟩
  · simp only [hinit, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, a, ts, ikB, ikA, spk, pq, opk, ek, ct, dh4, e, hspk, hr64, hne, hev, hme, hp, hikm, hsid⟩ := hrole
    exact ⟨b, a, ts, ikB, ikA, spk, pq, opk, ek, ct, dh4, e, hspk, randAt_mono hle hr64, hne,
      eventLoggedAt_mono hle hev, hme, hp, hikm, hsid⟩

theorem CompSessionAt.exists_dh {tr : ExecTrace} {s : SessionInfo} {doneIdx : Nat} {ikm dh₁ : Bytes}
    (h : CompSessionAt tr s doneIdx ikm dh₁) : ∃ p sk, dh₁ = DiffieHellman.dh (DY.X25519.normalizeX25519Key p) sk := by
  obtain ⟨_, _, hrole⟩ := h; split at hrole
  · obtain ⟨_, _, t₀, _, _, spk, _, _, _, _, _, _, _, _, _, _, _, _, _, hdh⟩ := hrole; exact ⟨spk, mkRand (t₀ + 2) 32, hdh⟩
  · obtain ⟨_, _, _, _, _, spkSk, _, _, _, _, _, _, _, _, _, _, _, _, _, pk, _, hdh⟩ := hrole; exact ⟨pk, spkSk, hdh⟩

theorem CompSessionAt.eq_of_initiator_ikm_eq {tr : ExecTrace} {s₁ s₂ : SessionInfo} {d₁ d₂ : Nat} {ikm dh₁ dh₂ : Bytes}
    (hs₁ : CompSessionAt tr s₁ d₁ ikm dh₁) (hs₂ : CompSessionAt tr s₂ d₂ ikm dh₂)
    (hinit₁ : s₁.initiator = true) (hinit₂ : s₂.initiator = true) : s₁ = s₂ ∧ d₁ = d₂ ∧ dh₁ = dh₂ := by
  obtain ⟨_, _, hrole₁⟩ := hs₁; obtain ⟨_, _, hrole₂⟩ := hs₂
  simp only [hinit₁, ↓reduceIte] at hrole₁; simp only [hinit₂, ↓reduceIte] at hrole₂
  obtain ⟨a₁, b₁, t₀₁, _, _, spk₁, _, _, _, _, _, _, _, _, _, hd₁, hevA₁, hs₁_eq, hikm₁, hdh₁⟩ := hrole₁
  obtain ⟨a₂, b₂, t₀₂, _, _, spk₂, _, _, _, _, _, _, _, _, _, hd₂, hevA₂, hs₂_eq, hikm₂, hdh₂⟩ := hrole₂
  obtain ⟨_, _, _, _, _, he_eq⟩ := pqxdhIkm_inj_kem (hikm₁.symm.trans hikm₂)
  obtain ⟨ht_eq, _⟩ := mkRand_inj he_eq; have ht₀_eq : t₀₁ = t₀₂ := by omega
  subst ht₀_eq; have hd_eq : d₁ = d₂ := hd₁.trans hd₂.symm; subst hd_eq
  rw [DY.Trace.EventLoggedAt_eq_1] at hevA₁ hevA₂
  have hsome := hevA₁.symm.trans hevA₂
  injection hsome with h1; injection h1 with hev_eq
  injection hev_eq with ha hb _ _ hspk; subst ha hb hspk
  exact ⟨hs₁_eq.trans hs₂_eq.symm, rfl, hdh₁.trans hdh₂.symm⟩

/-- Per-PQXDH-stored-key invariant distinguishing `.identity` from `.signedPrekey` keys. -/
def CompPQXDHStateOK (tr : ExecTrace) (st : PQXDHState) : Prop :=
  match st.kind with
  | .identity => ∃ t_id, st.sk = mkRand t_id 32 ∧ ∃ ev : PQXDHEvent, tr.EventLoggedAt ev (t_id + 1)
  | .signedPrekey => ∃ t_spk, st.sk = mkRand t_spk 32 ∧ RandAt tr (t_spk + 1) 64
  | _ => True

theorem CompPQXDHStateOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {st : PQXDHState}
    (h : CompPQXDHStateOK tr st) : CompPQXDHStateOK tr' st := by
  unfold CompPQXDHStateOK at h ⊢; split at h
  · obtain ⟨t_id, hsk, ev, hev⟩ := h; exact ⟨t_id, hsk, ev, eventLoggedAt_mono hle hev⟩
  · obtain ⟨t_spk, hsk, hr⟩ := h; exact ⟨t_spk, hsk, randAt_mono hle hr⟩
  · trivial

theorem CompPQXDHStateOK.ik_ne_spk {tr : ExecTrace} {ikB spkSk : Bytes}
    (hik : CompPQXDHStateOK tr { kind := .identity, sk := ikB })
    (hspk : CompPQXDHStateOK tr { kind := .signedPrekey, sk := spkSk }) : ikB ≠ spkSk := by
  obtain ⟨t_id, rfl, ev, hev⟩ := hik; obtain ⟨t_spk, rfl, hr64⟩ := hspk
  intro heq; obtain ⟨ht, _⟩ := mkRand_inj heq; subst ht
  exact at?_disjoint rfl hr64 ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hev)

/-- Per-receiver-chain schedule invariant inside a stored `TRState` snapshot. -/
@[expose] def CompRecvChainScheduleOK (dh₁ ikm : Bytes) (initiator : Bool) (stRIdx : Nat) (c : RecvChain) : Prop :=
  1 ≤ c.rIdx ∧ c.rIdx ≤ stRIdx ∧ c.rIdx % 2 = roleParity initiator ∧
  ∃ ck₀, CompChainRootFrom1 dh₁ ikm (c.rIdx - 1) ck₀ ∧ c.chainKey = chainKeyAt ck₀ c.index.toNat

theorem CompRecvChainScheduleOK.mono_rIdx {dh₁ ikm : Bytes} {initiator : Bool} {r₁ r₂ : Nat}
    {c : RecvChain} (h : CompRecvChainScheduleOK dh₁ ikm initiator r₁ c) (hle : r₁ ≤ r₂) :
    CompRecvChainScheduleOK dh₁ ikm initiator r₂ c :=
  ⟨h.1, Nat.le_trans h.2.1 hle, h.2.2.1, h.2.2.2⟩

/-- Per-snapshot schedule invariant on `TRState` on trace `tr`. -/
@[expose] def CompStateScheduleOK (tr : ExecTrace) (me : Participant) (st : TRState) : Prop :=
  1 ≤ st.rIdx ∧ st.rIdx % 2 = roleParity st.initiator ∧ (∃ r p sk, st.rk = (createChain r p sk).1) ∧
  (∃ doneIdx ikm dh₁, CompSessionAt tr (st.sessionInfo me) doneIdx ikm dh₁ ∧
    CompRkSteps dh₁ st.rIdx (pqxdhKdf ikm).rk st.rk ∧
    (∃ ck₀, CompChainRootFrom1 dh₁ ikm st.rIdx ck₀ ∧ st.cks = chainKeyAt ck₀ st.ns.toNat) ∧
    (∀ c ∈ st.recv, CompRecvChainScheduleOK dh₁ ikm st.initiator st.rIdx c)) ∧
  (∃ ts, ts < tr.length ∧ RandAt tr ts 32 ∧ st.dhs = mkRand ts 32)

private theorem randAt_lt_length {tr : ExecTrace} {ts sz : Nat} (h : RandAt tr ts sz) : ts < tr.length := by
  have h1 := Trace.at?_eq_some_implies_length_le (EntryT := RndEntry) tr ts
  unfold RandAt at h; rw [h] at h1; exact h1

theorem CompStateScheduleOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {me : Participant} {st : TRState} (h : CompStateScheduleOK tr me st) :
    CompStateScheduleOK tr' me st := by
  obtain ⟨hpos, hpar, hrk_shape, ⟨doneIdx, ikm, dh₁, hs, hrk, hcks, hrecv⟩, ⟨ts, _, hr, hdhs⟩⟩ := h
  have hr' := randAt_mono hle hr
  exact ⟨hpos, hpar, hrk_shape, ⟨doneIdx, ikm, dh₁, hs.mono hle, hrk, hcks, hrecv⟩,
    ⟨ts, randAt_lt_length hr', hr', hdhs⟩⟩

/-- Helper abbreviation for chain-key / message-seed schedule obligations on `TREvent`. -/
abbrev CompCkAt (tr : ExecTrace) (s : SessionInfo) (rIdx m : Nat) (P : Bytes → Prop) : Prop :=
  1 ≤ rIdx ∧ rIdx % 2 = roleParity s.initiator ∧
  ∃ doneIdx ikm dh₁ ck₀, CompSessionAt tr s doneIdx ikm dh₁ ∧
    CompChainRootFrom1 dh₁ ikm m ck₀ ∧ P ck₀

/-- Per-event schedule invariant on `TREvent` on trace `tr`. -/
@[expose] def CompEventScheduleOK (tr : ExecTrace) : TREvent → Prop
  | .SkippedKeyStored s _ n seed rIdx _ => CompCkAt tr s rIdx (rIdx - 1) fun ck₀ => seed = (kdfCk (chainKeyAt ck₀ n.toNat)).2
  | .MessageKey s .receiver seed _ n rIdx _ => CompCkAt tr s rIdx (rIdx - 1) fun ck₀ => seed = (kdfCk (chainKeyAt ck₀ n.toNat)).2
  | .MessageKey s .sender seed _ n rIdx _ => CompCkAt tr s rIdx rIdx fun ck₀ => seed = (kdfCk (chainKeyAt ck₀ n.toNat)).2
  | .Sent _ _ _ _ m => ∃ ts, ts < tr.length ∧ RandAt tr ts 32 ∧ m = mkRand ts 32
  | .ExposedRK s rk rIdx =>
    1 ≤ rIdx ∧ rIdx % 2 = roleParity s.initiator ∧ (∃ r p sk, rk = (createChain r p sk).1) ∧
    ∃ doneIdx ikm dh₁, CompSessionAt tr s doneIdx ikm dh₁ ∧ CompRkSteps dh₁ rIdx (pqxdhKdf ikm).rk rk
  | .ExposedDHs _ dhs _ => ∃ ts, ts < tr.length ∧ RandAt tr ts 32 ∧ dhs = mkRand ts 32
  | .ExposedCKs s ck ns rIdx => CompCkAt tr s rIdx rIdx fun ck₀ => ck = chainKeyAt ck₀ ns.toNat
  | .ExposedCKr s ck nr rIdx => CompCkAt tr s rIdx (rIdx - 1) fun ck₀ => ck = chainKeyAt ck₀ nr.toNat
  | .ExposedMK s seed n rIdx => CompCkAt tr s rIdx (rIdx - 1) fun ck₀ => seed = (kdfCk (chainKeyAt ck₀ n.toNat)).2
  | _ => True

theorem CompEventScheduleOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {ev : TREvent}
    (h : CompEventScheduleOK tr ev) : CompEventScheduleOK tr' ev := by
  cases ev with
  | MessageKey _ dir _ _ _ _ _ =>
    cases dir <;> { obtain ⟨h1, h2, d, i, dh, c, hs, hr, hm⟩ := h; exact ⟨h1, h2, d, i, dh, c, hs.mono hle, hr, hm⟩ }
  | SkippedKeyStored _ _ _ _ _ _ | ExposedCKs _ _ _ _ | ExposedCKr _ _ _ _ | ExposedMK _ _ _ _ =>
    obtain ⟨h1, h2, d, i, dh, c, hs, hr, hk⟩ := h; exact ⟨h1, h2, d, i, dh, c, hs.mono hle, hr, hk⟩
  | Sent _ _ _ _ _ | ExposedDHs _ _ _ =>
    obtain ⟨ts, _, hr, hm⟩ := h; have hr' := randAt_mono hle hr; exact ⟨ts, randAt_lt_length hr', hr', hm⟩
  | ExposedRK _ _ _ =>
    obtain ⟨h1, h2, h3, d, i, dh, hs, hrk⟩ := h; exact ⟨h1, h2, h3, d, i, dh, hs.mono hle, hrk⟩
  | _ => trivial

/-- Bundled composed schedule invariant on `tr`. -/
structure CompScheduleInv (tr : ExecTrace) : Prop where
  pqxStOK : ∀ p st j, PQXDHStoredAt tr p st j → CompPQXDHStateOK tr st
  stateOK : ∀ p st j, StateStoredAt p st j tr → CompStateScheduleOK tr p st
  eventOK : ∀ ev, tr.EventLogged ev → CompEventScheduleOK tr ev

theorem CompScheduleInv.nil : CompScheduleInv Trace.nil where
  pqxStOK _ _ j h := absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) j _).mp h).1 (DY.Trace.nil_length_not_lt j)
  stateOK _ _ j h := absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) j _).mp h).1 (DY.Trace.nil_length_not_lt j)
  eventOK _ h := by rcases h with ⟨j, h⟩; exact absurd (Trace.EventLoggedAt_implies_i_le_length _ j _ h) (DY.Trace.nil_length_not_lt j)

theorem CompScheduleInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone_pqSt : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none := by rfl)
    (hnone_trSt : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl)
    (hnone_trEv : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (h : CompScheduleInv tr) : CompScheduleInv (tr.append e) :=
  ⟨fun p st j hst => (h.pqxStOK p st j (pqxdhStoredAt_append_other hnone_pqSt hst)).mono (by dy_le),
   fun p st j hst => (h.stateOK p st j (trStateStoredAt_append_other hnone_trSt hst)).mono (by dy_le),
   fun ev hev => (h.eventOK ev ((eventLogged_append_other_iff hnone_trEv).mp hev)).mono (by dy_le)⟩

theorem CompScheduleInv.append_pqxSt {tr : ExecTrace} {p₀ : Participant} {st₀ : PQXDHState}
    (hst₀ : CompPQXDHStateOK (tr.append (PQStE p₀ st₀)) st₀)
    (h : CompScheduleInv tr) : CompScheduleInv (tr.append (PQStE p₀ st₀)) :=
  ⟨fun p st j hst => (pqxdhStoredAt_append_same hst).elim (fun ⟨_, h0⟩ => (h.pqxStOK p st j h0).mono (by dy_le))
     fun ⟨_, h1, h2⟩ => by subst h1 h2; exact hst₀,
   fun p st j hst => (h.stateOK p st j (trStateStoredAt_append_other rfl hst)).mono (by dy_le),
   fun ev hev => (h.eventOK ev ((eventLogged_append_other_iff rfl).mp hev)).mono (by dy_le)⟩

theorem CompScheduleInv.append_trEv {tr : ExecTrace} {ev : TREvent}
    (hev : CompEventScheduleOK (tr.append (TREvE ev)) ev)
    (h : CompScheduleInv tr) : CompScheduleInv (tr.append (TREvE ev)) :=
  ⟨fun p st j hst => (h.pqxStOK p st j (pqxdhStoredAt_append_other rfl hst)).mono (by dy_le),
   fun p st j hst => (h.stateOK p st j (trStateStoredAt_append_other rfl hst)).mono (by dy_le),
   fun ev' hev' => ((eventLogged_append_same_iff (tr := tr)).mp hev').elim
     (fun h0 => (h.eventOK ev' h0).mono (by dy_le)) fun hEq => hEq ▸ hev⟩

theorem CompScheduleInv.append_trSt {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : CompStateScheduleOK (tr.append (TRStE p₀ st₀)) p₀ st₀)
    (h : CompScheduleInv tr) : CompScheduleInv (tr.append (TRStE p₀ st₀)) :=
  ⟨fun p st j hst => (h.pqxStOK p st j (pqxdhStoredAt_append_other rfl hst)).mono (by dy_le),
   fun p st j hst => (trStateStoredAt_append_same hst).elim (fun ⟨_, h0⟩ => (h.stateOK p st j h0).mono (by dy_le))
     fun ⟨_, h1, h2⟩ => by subst h1 h2; exact hst₀,
   fun ev hev => (h.eventOK ev ((eventLogged_append_other_iff rfl).mp hev)).mono (by dy_le)⟩

/-! ## Chain-Step Helpers and Transition Preservation -/

private theorem uint32_lt_size_of_ne_u32Max {n : UInt32} (h : n ≠ u32Max) : n.toNat + 1 < UInt32.size := by
  have hlt : n.toNat < UInt32.size := n.toBitVec.isLt
  have hne : n.toNat ≠ 4294967295 := fun heq => h (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
  have hsize : UInt32.size = 4294967296 := rfl; omega

private theorem uint32_toNat_add_one_of_ne_u32Max {n : UInt32} (h : n ≠ u32Max) : (n + 1).toNat = n.toNat + 1 := by
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (uint32_lt_size_of_ne_u32Max h)

theorem consumeMessageKey_compSchedule {dh₁ ikm : Bytes} {initiator : Bool} {stRIdx : Nat}
    {c c' : RecvChain} {counter : UInt32} {seed : Bytes}
    (hc : CompRecvChainScheduleOK dh₁ ikm initiator stRIdx c)
    (hcons : consumeMessageKey c counter = some (seed, c')) :
    c'.ratchetKey = c.ratchetKey ∧ c'.rIdx = c.rIdx ∧ c.index.toNat ≤ counter.toNat ∧
    counter.toNat + 1 < UInt32.size ∧ CompRecvChainScheduleOK dh₁ ikm initiator stRIdx c' ∧
    ∃ ck₀, CompChainRootFrom1 dh₁ ikm (c.rIdx - 1) ck₀ ∧ c.chainKey = chainKeyAt ck₀ c.index.toNat ∧
      seed = (kdfCk (chainKeyAt ck₀ counter.toNat)).2 ∧ c'.chainKey = chainKeyAt ck₀ c'.index.toNat := by
  obtain ⟨hpos, hle_st, hpar, ck₀, hroot, hck₀⟩ := hc
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  next hnot_lt =>
    split at hcons; · cases hcons
    split at hcons; · cases hcons
    next hnot_max =>
      cases hcons
      have hidx_le : c.index.toNat ≤ counter.toNat := Nat.le_of_not_lt hnot_lt
      have hne_max : counter ≠ u32Max := fun h => by subst h; exact hnot_max rfl
      have hadv : chainKeyAt c.chainKey (counter.toNat - c.index.toNat) = chainKeyAt ck₀ counter.toNat := by
        rw [hck₀, ← chainKeyAt_add]; congr 1; omega
      have hnext : (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1 =
          chainKeyAt ck₀ (counter + 1).toNat := by
        rw [hadv, uint32_toNat_add_one_of_ne_u32Max hne_max, chainKeyAt_succ_eq_kdfCk_fst]
      exact ⟨rfl, rfl, hidx_le, uint32_lt_size_of_ne_u32Max hne_max,
        ⟨hpos, hle_st, hpar, ck₀, hroot, hnext⟩, ck₀, hroot, hck₀, by rw [hadv], hnext⟩

theorem setRecvChain_compSchedule {dh₁ ikm : Bytes} {initiator : Bool} {stRIdx : Nat}
    {recv : List RecvChain} {c' : RecvChain}
    (hrecv : ∀ x ∈ recv, CompRecvChainScheduleOK dh₁ ikm initiator stRIdx x)
    (hc' : CompRecvChainScheduleOK dh₁ ikm initiator stRIdx c') :
    ∀ x ∈ setRecvChain recv c', CompRecvChainScheduleOK dh₁ ikm initiator stRIdx x := fun x hx => by
  unfold setRecvChain at hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; split; exact hc'; exact hrecv c hc

private theorem schedule_decryptTail (me : Participant) (srcIdx doneIdx : Nat)
    (ikm dh₁ : Bytes) (st : TRState) (msg : TRSignalMsg) (c c' : RecvChain)
    (seed pqSalt m spqr' : Bytes) (tr : ExecTrace) (hInv : CompScheduleInv tr)
    (hpos_st : 1 ≤ st.rIdx) (hpar : st.rIdx % 2 = roleParity st.initiator)
    (hrk_shape : ∃ r p sk, st.rk = (createChain r p sk).1)
    (hs : CompSessionAt tr (st.sessionInfo me) doneIdx ikm dh₁)
    (hrk : CompRkSteps dh₁ st.rIdx (pqxdhKdf ikm).rk st.rk)
    (hcks : ∃ ck₀, CompChainRootFrom1 dh₁ ikm st.rIdx ck₀ ∧ st.cks = chainKeyAt ck₀ st.ns.toNat)
    (hrecv : ∀ x ∈ st.recv, CompRecvChainScheduleOK dh₁ ikm st.initiator st.rIdx x)
    (hdhs : ∃ ts, ts < tr.length ∧ RandAt tr ts 32 ∧ st.dhs = mkRand ts 32)
    (hc : CompRecvChainScheduleOK dh₁ ikm st.initiator st.rIdx c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c')) :
    CompScheduleInv ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val := by
  obtain ⟨_, _, _, _, hc', ck₀, hroot, hck_c, hseed, _⟩ := consumeMessageKey_compSchedule hc hcons
  refine step_decryptTail (P := CompScheduleInv) me srcIdx st msg c c' seed pqSalt m spqr'
    hcons hInv
    (fun t' k n _ hn hle hI' =>
      hI'.append_trEv (ev := .SkippedKeyStored (st.sessionInfo me) msg.ratchetKey n
        (kdfCk (chainKeyAt c.chainKey k)).2 c.rIdx srcIdx)
        ⟨hc.1, hc.2.2.1, doneIdx, ikm, dh₁, ck₀, hs.mono (Trace.le_trans _ _ _ hle (by dy_le)),
          hroot, by rw [hck_c, ← chainKeyAt_add, hn]⟩)
    fun tSkip hle_sk _ hI_sk => by
      let stOut : TRState := { st with recv := setRecvChain st.recv c', spqr := spqr' }
      let tMK := (tSkip.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))).append
        (TREvE (.MessageKey (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx))
      have hle_mk : tr ≤ tMK := Trace.le_trans _ _ _ hle_sk (by dy_le)
      have hle_st : tr ≤ tMK.append (TRStE me stOut) := Trace.le_trans _ _ _ hle_mk (by dy_le)
      obtain ⟨ts, _, hr, hdhs_eq⟩ := hdhs
      have hr_st := randAt_mono hle_st hr
      exact ((hI_sk.append_trEv (ev := .Received me st.peer msg.ratchetKey msg.counter m) trivial).append_trEv
        (ev := .MessageKey (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx)
        ⟨hc.1, hc.2.2.1, doneIdx, ikm, dh₁, ck₀, hs.mono hle_mk, hroot, hseed⟩).append_trSt
        ⟨hpos_st, hpar, hrk_shape,
          ⟨doneIdx, ikm, dh₁, hs.mono hle_st, hrk, hcks, setRecvChain_compSchedule hrecv hc'⟩,
          ⟨ts, randAt_lt_length hr_st, hr_st, hdhs_eq⟩⟩

/-! ## All 22 Transition Preservation Theorems -/

open Symbolic.Proofs.DyWP

private theorem CompScheduleInv.preserves_registerIdentity (p : Participant) :
    Preserves CompScheduleInv (registerIdentity p) := fun tr₀ hInv₀ =>
  step_registerIdentity p hInv₀ <| by
    let ik := mkRand tr₀.length 32
    let ev := PQXDHEvent.IdentityRegistered p (dhPk ik) (vk ik) true
    refine hInv₀.append_other.append_other.append_other.append_other.append_pqxSt ⟨tr₀.length, rfl, ev, ?_⟩
    have hlen : (tr₀.append (RndE 32)).length = tr₀.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    exact hlen ▸ eventLoggedAt_mono (by dy_le) (eventLoggedAt_here (tr₀.append (RndE 32)) ev)

private theorem CompScheduleInv.preserves_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    Preserves CompScheduleInv (genSignedPrekey b idStateIdx) := fun tr₀ hInv₀ =>
  step_genSignedPrekey b idStateIdx hInv₀ fun _ _ => by
    refine CompScheduleInv.append_other (h := CompScheduleInv.append_other (h :=
      hInv₀.append_other.append_other.append_other.append_pqxSt ⟨tr₀.length, rfl, ?_⟩))
    have hlen : (tr₀.append (RndE 32)).length = tr₀.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    exact hlen ▸ randAt_mono (by dy_le) (randAt_here (tr₀.append (RndE 32)) 64)

private theorem CompScheduleInv.preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) : Preserves CompScheduleInv (aliceStart a b idStateIdx regIdxB bh) :=
  fun tr hInv =>
  step_aliceStart a b idStateIdx regIdxB bh hInv hInv.append_other
    fun ikA ikB _ spk _ pqpk _ opk _ _ _ _ _ _ _ _ _ _ _ _ => by
      let t₀ := tr.length; let o := aliceOut tr ikA ikB spk pqpk opk
      let tr1 := tr.append (RndE 32); let tr2 := tr1.append (RndE 32)
      let dhsA := mkRand tr2.length 32; let tr3 := tr2.append (RndE 32)
      let tr5 := (tr3.append (NetE o.ek)).append (NetE o.ct)
      let evDone := PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys
      let stA := aliceInitSt b o dhsA
      let tr7 := (tr5.append (PQEvE evDone)).append (TREvE (.InitSession a b (dhPk dhsA) o.spk))
      let tr8 := tr7.append (CEvE (.HandshakeSession (stA.sessionInfo a) tr5.length))
      let tr9 := tr8.append (TRStE a stA)
      have hlen1 : tr1.length = t₀ + 1 := by simp [tr1, t₀, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hlen2 : tr2.length = t₀ + 2 := by simp [tr2, hlen1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hlen5 : tr5.length = t₀ + 5 := by simp [tr5, tr3, hlen2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hInv8 : CompScheduleInv tr8 :=
        (hInv.append_other.append_other.append_other.append_other.append_other.append_other.append_trEv
          (ev := .InitSession a b (dhPk dhsA) o.spk) trivial).append_other
      have hr0 : RandAt tr9 t₀ 32 := randAt_mono (by dy_le) (randAt_here tr 32)
      have hr1 : RandAt tr9 (t₀ + 1) 32 := hlen1 ▸ randAt_mono (by dy_le) (randAt_here tr1 32)
      have hr2 : RandAt tr9 (t₀ + 2) 32 := hlen2 ▸ randAt_mono (by dy_le) (randAt_here tr2 32)
      have hevA9 : tr9.EventLoggedAt evDone tr5.length :=
        eventLoggedAt_mono (by dy_le) (eventLoggedAt_here tr5 evDone)
      have hhs9 : tr9.EventLogged (ComposedEvent.HandshakeSession (stA.sessionInfo a) tr5.length) :=
        eventLogged_mono (by dy_le) (eventLogged_here tr7 _)
      let ikm := pqxdhIkm (agree o.spk ikA) (agree o.ikB (mkRand t₀ 32)) (agree o.spk (mkRand t₀ 32))
        (o.opk.map (agree · (mkRand t₀ 32))) (PQKem.kemEncap o.pqpk (mkRand (t₀ + 1) 32)).2
      let dh₁ := dh (X25519.normalizeX25519Key o.spk) dhsA
      have hs9 : CompSessionAt tr9 (stA.sessionInfo a) tr5.length ikm dh₁ := by
        refine ⟨hhs9, ⟨a, b, o.ikA, o.ikB, o.spk, o.pqpk, o.opk, .inl ⟨o.ek, o.ct, hevA9⟩⟩, ?_⟩
        change if true = true then _ else _; simp only [↓reduceIte]
        exact ⟨a, b, t₀, o.ikA, o.ikB, o.spk, o.pqpk, o.opk, o.ct, agree o.spk ikA,
          agree o.ikB (mkRand t₀ 32), o.opk.map (agree · (mkRand t₀ 32)), hr0, hr1, hr2, hlen5, hevA9,
          by dsimp [stA, aliceInitSt, dhsA, o, aliceOut, aliceAgreement, ikm, DRState.sessionInfo]
             rw [hlen2],
          by dsimp [ikm, o, aliceOut, aliceAgreement]; rfl,
          by dsimp [dh₁, dhsA]; rw [hlen2]⟩
      refine hInv8.append_trSt ⟨Nat.le_refl 1, rfl, ⟨_, _, _, rfl⟩,
        ⟨tr5.length, ikm, dh₁, hs9, .step_one (pqxdhKdf ikm).rk, ⟨stA.cks, rfl, rfl⟩, ?_⟩,
        ⟨t₀ + 2, randAt_lt_length hr2, hr2, by dsimp [stA, aliceInitSt, dhsA]; rw [hlen2]⟩⟩
      intro c hc; rw [List.mem_singleton] at hc; subst hc
      exact ⟨Nat.le_refl 1, Nat.le_refl 1, rfl, (pqxdhKdf ikm).ck, rfl, rfl⟩

private theorem CompScheduleInv.preserves_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves CompScheduleInv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := fun tr hInv =>
  step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hInv hInv.append_other
    (fun _ _ _ _ _ => hInv.append_other.append_other)
    (fun _ _ _ _ _ _ _ => hInv.append_other.append_other.append_other)
    fun ikB spkSk pqsk opkSk ikA _ ek ct _ keys msg _ seed c' spqr' _ pqSalt m t4
      hikB_st hspk_st _ _ _ _ _ _ hagree _ _ _ _ hcons _ _ _ _ hle34 hInv4 _ => by
      have hne_ik_spk := CompPQXDHStateOK.ik_ne_spk (hInv.pqxStOK b _ kh.ik hikB_st)
        (hInv.pqxStOK b _ kh.spk hspk_st)
      obtain ⟨t_spk, hspk_eq, hr64_tr⟩ := hInv.pqxStOK b _ kh.spk hspk_st
      have hkeys := bobAgreement_eq_some_iff.mp hagree; subst hkeys
      let e := (DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap pqsk ct)).getD (PQKem.kemRejKey pqsk ct)
      let ikm := pqxdhIkm (agree ikA spkSk) (agree ek ikB) (agree ek spkSk) (opkSk.map (agree ek ·)) e
      let dhs' := mkRand tr.length 32
      let dh₁ := dh (X25519.normalizeX25519Key msg.ratchetKey) spkSk
      let rk1 := (createChain (pqxdhKdf ikm).rk msg.ratchetKey spkSk).1
      let ckr := (createChain (pqxdhKdf ikm).rk msg.ratchetKey spkSk).2
      let rk2 := (createChain rk1 msg.ratchetKey dhs').1
      let cks := (createChain rk1 msg.ratchetKey dhs').2
      let c := bobRecvChain (pqxdhKdf ikm) msg.ratchetKey spkSk
      let st := bobRatchetSt a ikB ikA (pqxdhKdf ikm) spkSk msg.ratchetKey dhs'
      have hrk1 : CompRkSteps dh₁ 1 (pqxdhKdf ikm).rk rk1 := .step_one _
      have hrk2 : CompRkSteps dh₁ 2 (pqxdhKdf ikm).rk rk2 := .step_succ hrk1
      have hc : CompRecvChainScheduleOK dh₁ ikm st.initiator st.rIdx c :=
        ⟨Nat.le_succ 1, Nat.le_refl 2, by dsimp [c, st, bobRecvChain, bobRatchetSt, roleParity], ckr, rfl, rfl⟩
      let evDone := PQXDHEvent.BobDone b a (dhPk ikB) ikA (dhPk spkSk) (PQKem.kemPk pqsk)
        (opkSk.map dhPk) ek ct (pqxdhKdf ikm)
      let t7 := ((t4.append (PQEvE evDone)).append
        (TREvE (.DHRatchet b a msg.ratchetKey (dhPk dhs')))).append
        (TREvE (.HonestDH (st.sessionInfo b) dhs' 0))
      let t8 := t7.append (CEvE (.HandshakeSession (st.sessionInfo b) t4.length))
      have hle28 : tr.append (RndE 32) ≤ t8 :=
        Trace.le_trans _ _ _ (by dy_le) (Trace.le_trans _ _ _ hle34 (by dy_le))
      have hle08 : tr ≤ t8 := Trace.le_trans _ _ _ (by dy_le) hle28
      have hevB8 : t8.EventLoggedAt evDone t4.length :=
        eventLoggedAt_mono (by dy_le) (eventLoggedAt_here t4 evDone)
      have hs8 : CompSessionAt t8 (st.sessionInfo b) t4.length ikm dh₁ := by
        refine ⟨eventLogged_here t7 _, ⟨a, b, ikA, dhPk ikB, dhPk spkSk, PQKem.kemPk pqsk,
          opkSk.map dhPk, .inr ⟨ek, ct, hevB8⟩⟩, ?_⟩
        change if false = true then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨b, a, t_spk, ikB, ikA, spkSk, pqsk, opkSk.map dhPk, ek, ct, opkSk.map (agree ek ·), e,
          hspk_eq, randAt_mono hle08 hr64_tr, hne_ik_spk, hevB8, rfl, rfl, rfl, msg.ratchetKey, rfl, rfl⟩
      have hr_dhs8 : RandAt t8 tr.length 32 := randAt_mono hle28 (randAt_here tr 32)
      exact schedule_decryptTail b _ t4.length ikm dh₁ st msg c c' seed pqSalt m spqr' t8
        (((hInv4.append_other.append_trEv (ev := .DHRatchet b a msg.ratchetKey (dhPk dhs'))
          trivial).append_trEv (ev := .HonestDH (st.sessionInfo b) dhs' 0) trivial).append_other)
        (Nat.le_succ 1) (by dsimp [st, bobRatchetSt, roleParity]) ⟨_, _, _, rfl⟩ hs8 hrk2
        ⟨cks, ⟨rk1, msg.ratchetKey, dhs', hrk1, rfl⟩, rfl⟩
        (fun _ hx => by rw [List.mem_singleton] at hx; subst hx; exact hc)
        ⟨tr.length, randAt_lt_length hr_dhs8, hr_dhs8, rfl⟩ hc hcons

private theorem CompScheduleInv.preserves_messageEncrypt (me : Participant) (stH coinsLen pqIdx : Nat) :
    Preserves CompScheduleInv (messageEncrypt me stH coinsLen pqIdx) := fun tr₀ hInv₀ =>
  step_messageEncrypt me stH coinsLen pqIdx hInv₀
    (fun _ _ _ => hInv₀.append_other.append_other.append_other)
    fun st pqSalt hst₀ hns _ _ => by
      let m := mkRand tr₀.length 32
      let coins := mkRand (tr₀.append (RndE 32)).length coinsLen
      let tr₃ := ((tr₀.append (RndE 32)).append (RndE coinsLen)).append
        (NetE (Spqr.spqrSend st.spqr coins).2.1)
      let tr₄ := tr₃.append (TREvE (.Sent me st.peer (dhPk st.dhs) st.ns m))
      have hr_m₄ : RandAt tr₄ tr₀.length 32 := randAt_mono (by dy_le) (randAt_here tr₀ 32)
      have hInv₄ : CompScheduleInv tr₄ :=
        (hInv₀.append_other.append_other.append_other).append_trEv ⟨tr₀.length, randAt_lt_length hr_m₄, hr_m₄, rfl⟩
      obtain ⟨hpos, hpar, hrk_shape, ⟨doneIdx, ikm, dh₁, hs, hrk, ⟨ck₀, hroot, hck₀⟩, hrecv⟩, hdhs⟩ :=
        (hInv₀.stateOK me st stH hst₀).mono (by dy_le : tr₀ ≤ tr₄)
      have hcks' : (kdfCk st.cks).1 = chainKeyAt ck₀ (st.ns + 1).toNat := by
        rw [hck₀, uint32_toNat_add_one_of_ne_u32Max hns, chainKeyAt_succ_eq_kdfCk_fst]
      refine CompScheduleInv.append_other (h := CompScheduleInv.append_trSt (CompStateScheduleOK.mono (by dy_le)
        ⟨hpos, hpar, hrk_shape, ⟨doneIdx, ikm, dh₁, hs, hrk, ⟨ck₀, hroot, hcks'⟩, hrecv⟩, hdhs⟩)
        (hInv₄.append_trEv (ev := .MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt
          st.ns st.rIdx stH) ⟨hpos, hpar, doneIdx, ikm, dh₁, ck₀, hs.mono (by dy_le), hroot, by rw [hck₀]⟩))

private theorem CompScheduleInv.preserves_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat)
    (spqrMsgIdx : UInt32) : Preserves CompScheduleInv (messageDecrypt me stH msgH pqIdx spqrMsgIdx) :=
  fun tr₀ hInv₀ =>
  step_messageDecrypt me stH msgH pqIdx spqrMsgIdx hInv₀ hInv₀.append_other
    (fun t _ _ _ _ ht _ => by
      rcases ht with rfl | rfl
      · exact hInv₀.append_other
      · exact hInv₀.append_other.append_other)
    (fun st₀ msg _ c c' seed spqr' key pqSalt m hst₀ _ _ _ hfind hcons _ _ _ _ => by
      obtain ⟨hpos, hpar, hrk_shape, ⟨doneIdx, ikm, dh₁, hs₀, hrk, hcks, hrecv⟩, ⟨ts, _, hr_dhs, hdhs_eq⟩⟩ :=
        hInv₀.stateOK me st₀ stH hst₀
      have hr' : RandAt (tr₀.append (NetE key)) ts 32 := randAt_mono (by dy_le) hr_dhs
      exact schedule_decryptTail me stH doneIdx ikm dh₁ st₀ msg c c' seed pqSalt m spqr' _
        hInv₀.append_other hpos hpar hrk_shape (hs₀.mono (by dy_le)) hrk hcks hrecv
        ⟨ts, randAt_lt_length hr', hr', hdhs_eq⟩ (hrecv c (List.mem_of_find?_eq_some hfind)) hcons)
    (fun st₀ msg _ c' seed spqr' key pqSalt m hst₀ _ _ _ _ _ hcons _ _ _ _ => by
      obtain ⟨hpos₀, hpar₀, _, ⟨doneIdx, ikm, dh₁, hs₀, hrk₀, _, hrecv₀⟩, _⟩ :=
        hInv₀.stateOK me st₀ stH hst₀
      let dhs' := mkRand tr₀.length 32
      let rk1 := (createChain st₀.rk msg.ratchetKey st₀.dhs).1
      let c := nextRecvChain st₀ msg.ratchetKey
      let st := ratchetNextSt st₀ msg.ratchetKey dhs'
      let tr₄ := (((tr₀.append (RndE 32)).append (NetE key)).append
        (TREvE (.DHRatchet me st.peer msg.ratchetKey (dhPk dhs')))).append
        (TREvE (.HonestDH (st.sessionInfo me) dhs' (st.rIdx - 2)))
      have hrk1 := hrk₀.step_pos hpos₀ msg.ratchetKey st₀.dhs
      have hcNew : CompRecvChainScheduleOK dh₁ ikm st₀.initiator (st₀.rIdx + 2) c :=
        ⟨by dsimp [c, nextRecvChain]; omega, by dsimp [c, nextRecvChain]; omega,
          by dsimp [c, nextRecvChain]; omega, c.chainKey,
          CompChainRootFrom1.of_step_pos hpos₀ hrk₀ msg.ratchetKey st₀.dhs, rfl⟩
      have hInv₄ : CompScheduleInv tr₄ := (hInv₀.append_other.append_other.append_trEv
        (ev := .DHRatchet me st.peer msg.ratchetKey (dhPk dhs')) trivial).append_trEv
        (ev := .HonestDH (st.sessionInfo me) dhs' (st.rIdx - 2)) trivial
      have hr' : RandAt tr₄ tr₀.length 32 := randAt_mono (by dy_le) (randAt_here tr₀ 32)
      exact schedule_decryptTail me stH doneIdx ikm dh₁ st msg c c' seed pqSalt m spqr' tr₄
        hInv₄ (by dsimp [st, ratchetNextSt]; omega) (by dsimp [st, ratchetNextSt]; omega)
        ⟨rk1, msg.ratchetKey, dhs', rfl⟩ (hs₀.mono (by dy_le))
        (hrk1.step_pos (by omega) msg.ratchetKey dhs')
        ⟨st.cks, CompChainRootFrom1.of_step_pos (by omega) hrk1 msg.ratchetKey dhs', rfl⟩
        (fun x hx => by
          dsimp [st, ratchetNextSt] at hx ⊢
          rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hx' | hx'
          · exact (hrecv₀ x hx').mono_rIdx (by omega)
          · rw [List.mem_singleton] at hx'; subst hx'; exact hcNew)
        ⟨tr₀.length, randAt_lt_length hr', hr', rfl⟩ hcNew hcons)

private theorem CompScheduleInv.preserves_messageDecryptSkipped (me : Participant) (stH msgH evH pqIdx : Nat)
    (spqrMsgIdx : UInt32) :
    Preserves CompScheduleInv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) :=
  fun tr₀ hInv₀ =>
  step_messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx hInv₀ (fun _ _ _ _ _ => hInv₀.append_other)
    fun st _ _ s pk n seed rIdx _ spqr' key pqSalt m hst₀ _ _ _ hev _ _ _ _ _ _ _ _ => by
      obtain ⟨hpos_ev, hpar_ev, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ := hInv₀.eventOK _ ⟨evH, hev⟩
      let tr₃ := ((tr₀.append (NetE key)).append (TREvE (.SkippedKeyUsed s evH))).append
        (TREvE (.Received me st.peer pk n m))
      have hInv₃ : CompScheduleInv tr₃ :=
        (hInv₀.append_other.append_trEv (ev := .SkippedKeyUsed s evH) trivial).append_trEv
          (ev := .Received me st.peer pk n m) trivial
      obtain ⟨hpos_st, hpar_st, hrk_shape, hsched_st, hdhs_st⟩ :=
        (hInv₀.stateOK me st stH hst₀).mono (by dy_le : tr₀ ≤ tr₃)
      exact (hInv₃.append_trEv (ev := .MessageKey s .receiver seed pqSalt n rIdx stH)
        ⟨hpos_ev, hpar_ev, doneIdx, ikm, dh₁, ck₀, hs.mono (by dy_le), hroot, hseed⟩).append_trSt
        (CompStateScheduleOK.mono (by dy_le) ⟨hpos_st, hpar_st, hrk_shape, hsched_st, hdhs_st⟩)

private theorem CompScheduleInv.preserves_exposeKey (me : Participant) (stH : Nat) (kc : KeyComponent) :
    Preserves CompScheduleInv (exposeKey me stH kc) := fun tr hInv =>
  step_exposeKey me stH kc hInv
    (fun st hst => by
      obtain ⟨hpos, hpar, hrk_shape, ⟨doneIdx, ikm, dh₁, hs, hrk, _, _⟩, _⟩ := hInv.stateOK me st stH hst
      exact (hInv.append_trEv (ev := .ExposedRK (st.sessionInfo me) st.rk st.rIdx)
        ⟨hpos, hpar, hrk_shape, doneIdx, ikm, dh₁, hs.mono (by dy_le), hrk⟩).append_other)
    (fun st hst => by
      obtain ⟨_, _, _, _, ⟨ts, _, hr_dhs, hdhs⟩⟩ := hInv.stateOK me st stH hst
      have hr' : RandAt (tr.append (TREvE (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx))) ts 32 :=
        randAt_mono (by dy_le) hr_dhs
      exact (hInv.append_trEv (ev := .ExposedDHs (st.sessionInfo me) st.dhs st.rIdx)
        ⟨ts, randAt_lt_length hr', hr', hdhs⟩).append_other)
    (fun st hst => by
      obtain ⟨hpos, hpar, _, ⟨doneIdx, ikm, dh₁, hs, _, ⟨ck₀, hroot, hcks⟩, _⟩, _⟩ :=
        hInv.stateOK me st stH hst
      exact (hInv.append_trEv (ev := .ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx)
        ⟨hpos, hpar, doneIdx, ikm, dh₁, ck₀, hs.mono (by dy_le), hroot, hcks⟩).append_other)
    (fun st _ c hst hfind => by
      obtain ⟨_, _, _, ⟨doneIdx, ikm, dh₁, hs, _, _, hrecv⟩, _⟩ := hInv.stateOK me st stH hst
      obtain ⟨hc_pos, _, hc_par, ck_r, hroot_r, hck_r⟩ := hrecv c (List.mem_of_find?_eq_some hfind)
      exact (hInv.append_trEv (ev := .ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx)
        ⟨hc_pos, hc_par, doneIdx, ikm, dh₁, ck_r, hs.mono (by dy_le), hroot_r, hck_r⟩).append_other)

/-- Every trace reachable under `Composed.reachability` satisfies `CompScheduleInv`. -/
theorem compScheduleInv_reachable {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) : CompScheduleInv tr :=
  let hND : NonDonePQPres CompScheduleInv :=
    { net := fun _ h => h.append_other, rnd := fun _ h => h.append_other
      pqEv := fun _ _ h => h.append_other }
  hND.reachable_induction CompScheduleInv.nil
    CompScheduleInv.preserves_registerIdentity CompScheduleInv.preserves_genSignedPrekey
    (hND.genPQPrekey fun _ _ h => h.append_pqxSt trivial)
    (hND.genOneTimePrekey fun _ _ h => h.append_pqxSt trivial)
    CompScheduleInv.preserves_aliceStart CompScheduleInv.preserves_bobStart
    CompScheduleInv.preserves_messageEncrypt
    CompScheduleInv.preserves_messageDecrypt CompScheduleInv.preserves_messageDecryptSkipped
    CompScheduleInv.preserves_exposeKey
    (fun me stH _ hInv => step_exposeSpqr me stH hInv fun st _ =>
      (hInv.append_trEv (ev := .ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx) trivial).append_other)
    (fun evH _ hInv => step_exposeSkipped evH hInv fun s _ n seed rIdx _ hev => by
      obtain ⟨hpos, hpar, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ := hInv.eventOK _ ⟨evH, hev⟩
      exact (hInv.append_trEv (ev := .ExposedMK s seed n rIdx)
        ⟨hpos, hpar, doneIdx, ikm, dh₁, ck₀, hs.mono (by dy_le), hroot, hseed⟩).append_other)
    hreach

end Symbolic.Swarm.COMPOSED.CompRatchet
