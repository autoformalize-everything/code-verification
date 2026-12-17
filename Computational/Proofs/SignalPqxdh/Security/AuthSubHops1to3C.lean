/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.CollisionsC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHopA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SigHop

/-!
# PQXDH authentication post-handshake sub-hops 1–3: `PrimBaseSpec` liftings and `ValidAuthHybrid`

Defines `PrimBaseSpec` step liftings, `cacheAuthAdvKeysFixed` commutation lemmas, and the
`ValidAuthHybrid` state-size invariant for `pqxdh_auth` sub-hops 1–3.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open _root_.Proofs.SignalPqxdh.Security

namespace AuthSubHops1to3

/-! ## `PrimBaseSpec` combinators and `cacheAuthAdvKeys` -/

@[expose] def cacheAuthAdvKeys {S : Setup} (P : Primitives) (hst : AuthHybridState S) : AuthHybridState S :=
  { hst with
    base := { hst.base with
      advKeys := hst.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }

@[expose] def cacheAuthAdvKeysFixed {S : Setup} (P : Primitives) (hst : AuthHybridStateFixed S) :
    AuthHybridStateFixed S :=
  { hst with toAuthHybridState := cacheAuthAdvKeys P hst.toAuthHybridState }

@[simp] theorem cacheAuthAdvKeys_empty (S : Setup) (P : Primitives) (secb : Bool) :
    cacheAuthAdvKeys P (AuthHybridState.empty S secb) = AuthHybridState.empty S secb := rfl

@[simp] theorem cacheAuthAdvKeysFixed_empty (S : Setup) (P : Primitives) (secb : Bool) :
    cacheAuthAdvKeysFixed P (AuthHybridStateFixed.empty S secb) =
      AuthHybridStateFixed.empty S secb := rfl

@[simp] theorem finalizeAuthFixed_cacheAuthAdvKeys {S : Setup}
    (P : Primitives) (secb b' : Bool) (hst : AuthHybridState S) :
    finalizeAuthFixed P secb b' (cacheAuthAdvKeys P hst) =
      finalizeAuthFixed P secb b' hst := rfl

theorem validAdvKeysPow8_cacheAuthAdvKeys {S : Setup} (P : Primitives) (hst : AuthHybridState S) :
    ValidAdvKeysPow8 P (cacheAuthAdvKeys P hst).base.advKeys := by
  intro p hp
  simp only [cacheAuthAdvKeys, List.mem_map] at hp
  rcases hp with ⟨⟨_, pk⟩, _, rfl⟩
  rfl

@[simp] theorem isAdvRegistered_cacheAuthAdvKeys (P : Primitives)
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    isAdvRegistered P (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) pk =
      isAdvRegistered P advKeys pk := by
  unfold isAdvRegistered
  simp [List.any_map, Function.comp_def]

@[simp] theorem koskBundleOk_cacheAuthAdvKeys (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    koskBundleOk P principals spkBundles opkEntries
      (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) bundle =
      koskBundleOk P principals spkBundles opkEntries advKeys bundle := by
  unfold koskBundleOk
  rw [isAdvRegistered_cacheAuthAdvKeys, isAdvRegistered_cacheAuthAdvKeys]
  cases bundle.opkB? <;> simp

@[simp] theorem koskSenderOk_cacheAuthAdvKeys (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) :
    koskSenderOk P principals (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) ikAPk =
      koskSenderOk P principals advKeys ikAPk := by
  unfold koskSenderOk
  rw [isAdvRegistered_cacheAuthAdvKeys]

@[simp] theorem simulateQ_primQ_spqrInitSend (P : Primitives) (k coins : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.spqrInitSend k coins)) =
      pure (P.spqrInitSend k coins) := rfl

@[simp] theorem simulateQ_primQ_spqrInitRecv (P : Primitives) (k msg : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.spqrInitRecv k msg)) =
      pure (P.spqrInitRecv k msg) := rfl

@[simp] theorem simulateQ_primQ_rootCreateChain (P : Primitives) (rk dh : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.rootCreateChain rk dh)) =
      pure (P.rootCreateChain rk dh) := rfl

@[simp] theorem simulateQ_primQ_chainKdfSeed (P : Primitives) (ck : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.chainKdfSeed ck)) =
      pure (P.chainKdfSeed ck) := rfl

@[simp] theorem simulateQ_primQ_chainKdfNext (P : Primitives) (ck : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.chainKdfNext ck)) =
      pure (P.chainKdfNext ck) := rfl

@[simp] theorem simulateQ_primQ_deriveMsgKeys (P : Primitives) (mkSeed : Bytes)
    (salt? : Option Bytes) :
    simulateQ (primBaseImpl P) (primQ (.deriveMsgKeys mkSeed salt?)) =
      pure (P.deriveMsgKeys mkSeed salt?) := rfl

@[simp] theorem simulateQ_primQ_aeadEnc (P : Primitives) (mk : MessageKeys) (ad pt : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.aeadEnc mk ad pt)) =
      pure (P.aeadEnc mk ad pt) := rfl

@[simp] theorem simulateQ_primQ_aeadDec (P : Primitives) (mk : MessageKeys) (ad ct : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.aeadDec mk ad ct)) =
      pure (P.aeadDec mk ad ct) := rfl

@[simp] theorem evalHkdfOrRo_true_eq_pure (P : Primitives)
    (roCache : List (Bytes × DRKey)) (secrets : Bytes) :
    evalHkdfOrRo true P roCache secrets = evalHkdfRoPure roCache secrets := rfl

@[simp] theorem evalRootKdfOrRo_true_eq_pure (P : Primitives)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    evalRootKdfOrRo true P rootRoCache rk dh = evalRootKdfRoPure rootRoCache rk dh := rfl

theorem primBounded_mapMPrim {α β : Type} (f : α → OracleComp PrimBaseSpec β) (k : Nat)
    (hf : ∀ a, PrimBounded (f a) k) :
    ∀ (xs : List α), PrimBounded (mapMPrim f xs) (xs.length * k)
  | [] => by simp [mapMPrim]
  | x :: xs => by
    simp only [mapMPrim, List.length_cons, Nat.succ_mul]
    refine primBounded_bind_le (xs.length * k) (hf x) (fun y => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_mapMPrim f k hf xs) (fun ys => primBounded_pure')

@[expose] def ValidRecvKemRecords (P : Primitives) (recvRecs : List RecvKemRecord) : Prop :=
  ∀ r ∈ recvRecs, P.kemDecaps r.pqspkSk r.kemCt = some r.kemSs

/-! ## `ValidAuthHybrid` invariant and step liftings -/

/-- State-size and KEM-record invariant on `AuthHybridStateFixed S` for `PrimBaseSpec` simulation. -/
structure ValidAuthHybrid (S : Setup) (P : Primitives) (hst : AuthHybridStateFixed S) : Prop where
  validEc      : ValidEcLists S hst.toAuthHybridState.base.principals
                   hst.toAuthHybridState.base.spkBundles
                   hst.toAuthHybridState.base.opkEntries
                   hst.toAuthHybridState.base.usedSendSessions
  sess_le      : hst.toAuthHybridState.base.sessions.length ≤
                   hst.toAuthHybridState.base.usedSendSessions.length
  ideal_le     : hst.toAuthHybridState.idealSessions.length ≤
                   hst.toAuthHybridState.base.usedSendSessions.length
  sentOPK_le   : hst.toAuthHybridState.base.sentOPKEvents.length ≤
                   hst.toAuthHybridState.base.usedSendSessions.length
  sentNoOPK_le : hst.toAuthHybridState.base.sentNoOPKEvents.length ≤
                   hst.toAuthHybridState.base.usedSendSessions.length
  validKem     : ValidRecvKemRecords P hst.toAuthHybridState.recvKemRecs

theorem ValidAuthHybrid.sum_lengths_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.principals.length +
    hst.toAuthHybridState.base.spkBundles.length +
    hst.toAuthHybridState.base.opkEntries.length +
    hst.toAuthHybridState.base.usedSendSessions.length ≤ S.N_dh := by
  let st := hst.toAuthHybridState.base
  let sessPks : List (SessionId S × Bytes) := st.usedSendSessions.map (fun sid => (sid, []))
  have hMap : sessPks.map Prod.fst = st.usedSendSessions := by
    simp [sessPks, List.map_map, Function.comp_def]
  have hV : ValidEcLists S st.principals st.spkBundles st.opkEntries (sessPks.map Prod.fst) := by
    rw [hMap]; exact h.validEc
  have hTag :=
    validTaggedPks_ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries sessPks hV
  have hLen := validTaggedPks_length_le hTag
  unfold ecTaggedFromLists at hLen
  simp only [sessPks, List.length_append, List.length_map] at hLen
  exact hLen

theorem ValidAuthHybrid.principals_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.principals.length ≤ S.N_dh := by
  have := h.sum_lengths_le; omega

theorem ValidAuthHybrid.spkBundles_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.spkBundles.length ≤ S.N_dh := by
  have := h.sum_lengths_le; omega

theorem ValidAuthHybrid.opkEntries_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.opkEntries.length ≤ S.N_dh := by
  have := h.sum_lengths_le; omega

theorem ValidAuthHybrid.usedSend_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.usedSendSessions.length ≤ S.N_dh := by
  have := h.sum_lengths_le; omega

theorem ValidAuthHybrid.sessions_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.sessions.length ≤ S.N_dh :=
  le_trans h.sess_le h.usedSend_le

theorem ValidAuthHybrid.idealSessions_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.idealSessions.length ≤ S.N_dh :=
  le_trans h.ideal_le h.usedSend_le

theorem ValidAuthHybrid.sentOPKEvents_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.sentOPKEvents.length ≤ S.N_dh :=
  le_trans h.sentOPK_le h.usedSend_le

theorem ValidAuthHybrid.sentNoOPKEvents_le {S : Setup} {P : Primitives}
    {hst : AuthHybridStateFixed S} (h : ValidAuthHybrid S P hst) :
    hst.toAuthHybridState.base.sentNoOPKEvents.length ≤ S.N_dh :=
  le_trans h.sentNoOPK_le h.usedSend_le

@[simp] theorem consumeMatchingSentOPK_length (P : Primitives) (r : RecvdOPKEvent) :
    ∀ (xs : List SentOPKEvent), (consumeMatchingSentOPK P r xs).2.length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [consumeMatchingSentOPK]
    split
    · rfl
    · simp [consumeMatchingSentOPK_length P r xs]

@[simp] theorem consumeMatchingSentNoOPK_length (P : Primitives) (r : RecvdNoOPKEvent) :
    ∀ (xs : List SentNoOPKEvent), (consumeMatchingSentNoOPK P r xs).2.length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [consumeMatchingSentNoOPK]
    split
    · rfl
    · simp [consumeMatchingSentNoOPK_length P r xs]

end AuthSubHops1to3
end SignalPqxdh.Security
