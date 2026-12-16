/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhC -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuthHandshake -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.RoKemHopA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA

/-!
# Fiedler–Günther `GapDH` reduction and bad events for `Auth`

Unfolds the `GdhSimSpec` Fiedler–Günther reduction `fgAuthGapDhAdv4` into pure candidate search,
proves its 2D index-guessing identity over `DH1` and `DH3`, and defines the sticky `G3 → G3.5`
cutoff bad events (`badAuthFgDh1LatchedAt`, `badAuthFgDh3At`, `badAuthFgAnyLatched`).
-/

public section
open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open scoped ENNReal
open Proofs.SignalPqxdh.Security.FgGapDh
namespace Proofs.SignalPqxdh.Security

@[simp] theorem fgGapDh_extractDh1_eq : FgGapDh.extractDh1 = extractDh1 := rfl
@[simp] theorem fgGapDh_extractDh3_eq : FgGapDh.extractDh3 = extractDh3 := rfl
@[simp] theorem fgGapDh_spkBundleFlatIdx_eq : FgGapDh.spkBundleFlatIdx = spkBundleFlatIdx := rfl

export _root_.SignalPqxdh.Security (FgRootEntry fgRootEntryMatches fgRootPatch AuthRespRecord FgAuthSimState fgRoQueryAuthGdh fgRoRootQueryAuthGdh fgRunSendAuthGdh fgFinishRecvStep2AuthGdh fgFinishRecvAuthGdh fgRunRecvOPKAuthGdh fgRunRecvNoOPKAuthGdh fgAuthStep isTargetPrinCorrupted fgAuthStepHalt sessionSenderIdx lookupSenderIkPk lookupAuthSpkSkFromPows initAuthDh1CandWithPowsGdh respAuthCandGdh respAuthDh1CandGdh respAuthDh3CandGdh initAuthDh3CandGdh extractCdhFromAuthSimState fgAuthGapDhRunAt fgAuthGapDhAdvAt fgAuthGapDhAdv4)

/-! ## Lazy root-KDF patching -/
@[expose] def fgRootEntryMatchesPure (ddh : Bytes → Bytes → Bytes → Bool)
    (rk : Bytes) (dhPos : FgPoS) (e : FgRootEntry) : Bool :=
  if rk != e.rk then false else ddhEqPure ddh dhPos e.dhPos
@[simp]
theorem simulateQ_gapDhFullImpl_fgRootEntryMatches (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (rk : Bytes) (dhPos : FgPoS) (e : FgRootEntry) :
    simulateQ (gapDhFullImpl P ddh) (fgRootEntryMatches rk dhPos e) =
      pure (fgRootEntryMatchesPure ddh rk dhPos e) := by
  unfold fgRootEntryMatches fgRootEntryMatchesPure
  split_ifs
  · rfl
  · exact simulateQ_gapDhFullImpl_ddhEqGdh P ddh dhPos e.dhPos
@[expose] def fgRootPatchPure (ddh : Bytes → Bytes → Bytes → Bool)
    (maxLen : ℕ) (rk : Bytes) (dhPos : FgPoS) (L : List FgRootEntry) :
    ProbComp ((Bytes × Bytes) × List FgRootEntry) := do
  match (L.take maxLen).find? (fgRootEntryMatchesPure ddh rk dhPos) with
  | some e => return ((e.rk1, e.ck1_0), L)
  | none =>
    let rk1 ← sampleBytes32
    let ck1_0 ← sampleBytes32
    return ((rk1, ck1_0), { rk := rk, dhPos := dhPos, rk1 := rk1, ck1_0 := ck1_0 } :: L)
@[simp]
theorem simulateQ_gapDhFullImpl_fgRootPatch (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (maxLen : ℕ) (rk : Bytes) (dhPos : FgPoS) (L : List FgRootEntry) :
    simulateQ (gapDhFullImpl P ddh) (fgRootPatch maxLen rk dhPos L) =
      fgRootPatchPure ddh maxLen rk dhPos L := by
  unfold fgRootPatch fgRootPatchPure
  rw [simulateQ_bind,
      simulateQ_gapDhFullImpl_findMGdh P ddh (fgRootEntryMatches rk dhPos)
        (fgRootEntryMatchesPure ddh rk dhPos)
        (simulateQ_gapDhFullImpl_fgRootEntryMatches P ddh rk dhPos) (L.take maxLen),
      pure_bind]
  cases (L.take maxLen).find? (fgRootEntryMatchesPure ddh rk dhPos) <;> simp

/-! ## Pure CDH candidate extraction and 2D index decomposition -/

@[simp]
theorem fgAuthStepHalt_false (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthSimState S) :
    fgAuthStepHalt false targetIdx targetSpkIdx S maxLen U V q st =
      fgAuthStep false targetIdx targetSpkIdx S maxLen U V q st := rfl

@[expose] def initAuthDh3Cand {S : Setup} (P : Primitives) (s' : AuthInitiatorEntry S) : Bytes :=
  if s'.ekASk.isEmpty then List.replicate 32 0
  else P.x25519 s'.ekASk s'.peerSpkPk

/-- Looks up a non-erased SPK secret scalar matching `wSpk` in the first `S.N_dh` bundles, falling back to `advKeyPows`. -/
@[expose] def lookupAuthSpkSkTake (S : Setup) (P : Primitives)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (spkPk : Bytes) : Bytes :=
  let wSpk := P.pow8 spkPk
  match (spkBundles.take S.N_dh).find?
      (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == wSpk) with
  | some (_, b) => b.spkSk
  | none =>
    match advKeyPows.find? (fun (_, wPk) => wPk == wSpk) with
    | some (sk, _) => sk
    | none => []
theorem lookupAuthSpkSkFromPows_map_eq (P : Primitives)
    (advKeyPows : List (Bytes × Bytes)) (wSpk : Bytes) :
    ∀ (L : List ((Nat × Nat) × SpkBundleEntry)),
      lookupAuthSpkSkFromPows (spkPowsPure P L) advKeyPows wSpk =
        match L.find? (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == wSpk) with
        | some (_, b) => b.spkSk
        | none =>
          match advKeyPows.find? (fun (_, wPk) => wPk == wSpk) with
          | some (sk, _) => sk
          | none => []
  | [] => rfl
  | (_, b) :: tl => by
    unfold spkPowsPure lookupAuthSpkSkFromPows
    simp only [List.map_cons, List.find?_cons]
    cases (!b.spkSk.isEmpty && P.pow8 b.spkPk == wSpk)
    · exact lookupAuthSpkSkFromPows_map_eq P advKeyPows wSpk tl
    · rfl
@[expose] def initAuthDh1Cand (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (s : AuthInitiatorEntry S) : Bytes :=
  let spkSk := lookupAuthSpkSkTake S P spkBundles advKeyPows s.peerSpkPk
  let ikAPk := lookupSenderIkPk principals (sessionSenderIdx s.sid)
  P.x25519 spkSk ikAPk
@[simp]
theorem simulateQ_gapDhFullImpl_initAuthDh1CandWithPowsGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (s : AuthInitiatorEntry S) :
    simulateQ (gapDhFullImpl P ddh)
      (initAuthDh1CandWithPowsGdh principals
        (spkPowsPure P (spkBundles.take S.N_dh)) advKeyPows s) =
      pure (initAuthDh1Cand S P principals spkBundles advKeyPows s) := by
  unfold initAuthDh1CandWithPowsGdh initAuthDh1Cand lookupAuthSpkSkTake
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8,
    simulateQ_gapDhFullImpl_primGdhQ_x25519, pure_bind]
  rw [lookupAuthSpkSkFromPows_map_eq P advKeyPows (P.pow8 s.peerSpkPk) (spkBundles.take S.N_dh)]
@[expose] def respAuthCand (S : Setup) (P : Primitives)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bKey : Nat × Nat) (pk : Bytes) : Bytes :=
  let spkSk := match (spkBundles.take S.N_dh).find? (fun (idx, _) => idx == bKey) with
    | some (_, b) => b.spkSk
    | none => []
  P.x25519 spkSk pk
@[simp]
theorem simulateQ_gapDhFullImpl_respAuthCandGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bKey : Nat × Nat) (pk : Bytes) :
    simulateQ (gapDhFullImpl P ddh) (respAuthCandGdh S spkBundles bKey pk) =
      pure (respAuthCand S P spkBundles bKey pk) := by
  unfold respAuthCandGdh respAuthCand; simp
  rcases List.find? (fun x => x.1 == bKey) (List.take S.N_dh spkBundles) with _ | ⟨_, _⟩ <;> rfl
abbrev respAuthDh1Cand (S : Setup) (P : Primitives)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (r : AuthRespRecord) : Bytes :=
  respAuthCand S P spkBundles r.bKey r.ikAPk
abbrev respAuthDh3Cand (S : Setup) (P : Primitives)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (r : AuthRespRecord) : Bytes :=
  respAuthCand S P spkBundles r.bKey r.ekAPk
@[simp]
theorem simulateQ_gapDhFullImpl_initAuthDh3CandGdh {S : Setup} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (s' : AuthInitiatorEntry S) :
    simulateQ (gapDhFullImpl P ddh) (initAuthDh3CandGdh s') = pure (initAuthDh3Cand P s') := by
  unfold initAuthDh3CandGdh initAuthDh3Cand; split_ifs <;> simp
@[expose] def pureExtractCdhFromAuthSimState (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (maxLen : ℕ) (U V : Bytes) (st : FgAuthSimState S) : Bytes :=
  if useDh1 then
    match ((st.advRoLog.take maxLen).map extractDh1).find? (fun z => ddh U V z) with
    | some z => z
    | none =>
      match ((st.base.sessions.take S.N_dh).map
          (initAuthDh1Cand S P st.base.principals st.base.spkBundles st.advKeyPows)).find?
          (fun z => ddh U V z) with
      | some z => z
      | none =>
        match ((st.respRecs.take S.N_sess_tot).map
            (respAuthDh1Cand S P st.base.spkBundles)).find? (fun z => ddh U V z) with
        | some z => z
        | none   => List.replicate 32 0
  else
    match ((st.advRoLog.take maxLen).map extractDh3).find? (fun z => ddh U V z) with
    | some z => z
    | none =>
      match ((st.base.sessions.take S.N_dh).map (initAuthDh3Cand P)).find? (fun z => ddh U V z) with
      | some z => z
      | none =>
        match ((st.respRecs.take S.N_sess_tot).map
            (respAuthDh3Cand S P st.base.spkBundles)).find? (fun z => ddh U V z) with
        | some z => z
        | none   => List.replicate 32 0
@[simp]
theorem simulateQ_gapDhFullImpl_extractCdhFromAuthSimState (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (maxLen : ℕ) (U V : Bytes) (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (extractCdhFromAuthSimState S useDh1 maxLen U V st) =
      pure (pureExtractCdhFromAuthSimState S P ddh useDh1 maxLen U V st) := by
  unfold extractCdhFromAuthSimState pureExtractCdhFromAuthSimState
  rw [fgGapDh_extractDh1_eq, fgGapDh_extractDh3_eq]
  split_ifs with hDh1
  · rw [simulateQ_bind,
        simulateQ_gapDhFullImpl_findMGdh P ddh (fun z => ddhGdhQ U V z) (fun z => ddh U V z)
          (fun z => simulateQ_gapDhFullImpl_ddhGdhQ P ddh U V z)
          ((st.advRoLog.take maxLen).map extractDh1),
        pure_bind]
    cases ((st.advRoLog.take maxLen).map extractDh1).find? (fun z => ddh U V z) with
    | some z => rfl
    | none =>
      rw [simulateQ_bind,
          simulateQ_gapDhFullImpl_spkPowsGdh P ddh (st.base.spkBundles.take S.N_dh),
          pure_bind, simulateQ_bind,
          simulateQ_gapDhFullImpl_findMapMGdh P ddh
            (initAuthDh1CandWithPowsGdh (S := S) st.base.principals
              (spkPowsPure P (st.base.spkBundles.take S.N_dh)) st.advKeyPows)
            (initAuthDh1Cand S P st.base.principals st.base.spkBundles st.advKeyPows) U V
            (fun s => simulateQ_gapDhFullImpl_initAuthDh1CandWithPowsGdh S P ddh
              st.base.principals st.base.spkBundles st.advKeyPows s)
            (st.base.sessions.take S.N_dh),
          pure_bind]
      cases ((st.base.sessions.take S.N_dh).map
          (initAuthDh1Cand S P st.base.principals st.base.spkBundles st.advKeyPows)).find?
          (fun z => ddh U V z) with
      | some z => rfl
      | none =>
        rw [simulateQ_bind,
            simulateQ_gapDhFullImpl_findMapMGdh P ddh
              (respAuthDh1CandGdh S st.base.spkBundles)
              (respAuthDh1Cand S P st.base.spkBundles) U V
              (fun r =>
                simulateQ_gapDhFullImpl_respAuthCandGdh S P ddh st.base.spkBundles r.bKey r.ikAPk)
              (st.respRecs.take S.N_sess_tot),
            pure_bind]
        cases ((st.respRecs.take S.N_sess_tot).map
            (respAuthDh1Cand S P st.base.spkBundles)).find? (fun z => ddh U V z) <;> rfl
  · rw [simulateQ_bind,
        simulateQ_gapDhFullImpl_findMGdh P ddh (fun z => ddhGdhQ U V z) (fun z => ddh U V z)
          (fun z => simulateQ_gapDhFullImpl_ddhGdhQ P ddh U V z)
          ((st.advRoLog.take maxLen).map extractDh3),
        pure_bind]
    cases ((st.advRoLog.take maxLen).map extractDh3).find? (fun z => ddh U V z) with
    | some z => rfl
    | none =>
      rw [simulateQ_bind,
          simulateQ_gapDhFullImpl_findMapMGdh P ddh
            initAuthDh3CandGdh (initAuthDh3Cand P) U V
            (fun s' => simulateQ_gapDhFullImpl_initAuthDh3CandGdh P ddh s')
            (st.base.sessions.take S.N_dh),
          pure_bind]
      cases ((st.base.sessions.take S.N_dh).map (initAuthDh3Cand P)).find? (fun z => ddh U V z) with
      | some z => rfl
      | none =>
        rw [simulateQ_bind,
            simulateQ_gapDhFullImpl_findMapMGdh P ddh
              (respAuthDh3CandGdh S st.base.spkBundles)
              (respAuthDh3Cand S P st.base.spkBundles) U V
              (fun r =>
                simulateQ_gapDhFullImpl_respAuthCandGdh S P ddh st.base.spkBundles r.bKey r.ekAPk)
              (st.respRecs.take S.N_sess_tot),
            pure_bind]
        cases ((st.respRecs.take S.N_sess_tot).map
            (respAuthDh3Cand S P st.base.spkBundles)).find? (fun z => ddh U V z) <;> rfl
@[expose] def fgAuthSimImpl (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (authSpec S) (StateT (FgAuthSimState S) ProbComp) :=
  fun gq => StateT.mk (fun st =>
    simulateQ (gapDhFullImpl P ddh)
      (fgAuthStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V gq st))
/-! ## Cutoff bad events and union bound -/

/-- `Auth` state augmented with the adversary RO log, responder handshake records, and latched `DH1` pairs. -/
structure AuthFgCutoffState (S : Setup) where
  base       : AuthState S
  advRoLog   : List Bytes := []
  respRecs   : List AuthRespRecord := []
  latchedDh1 : List (Nat × Nat) := []
@[expose] def AuthFgCutoffState.empty (S : Setup) (secb : Bool) : AuthFgCutoffState S :=
  { base := AuthState.empty S secb }
/-- Per-index `DH1 = CDH(ik_U*, spk_V*)` bad event at `(uIdx, bIdx)`. -/
@[expose] def badAuthFgDh1At {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes) (respRecs : List AuthRespRecord) : Bool :=
  match st.principals.find? (fun (u, _) => u == uIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some (_, uEntry), some (_, bEntry) =>
    let zTarget := P.x25519 uEntry.secIKA0 bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    let advKeyPows := st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
    !uEntry.corrupted &&
    ((advRoLog.take maxLen).any (fun sec => extractDh1 sec == zTarget) ||
     (st.sessions.take S.N_dh).any (fun s =>
       initAuthDh1Cand S P st.principals spkErased advKeyPows s == zTarget) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthDh1Cand S P spkErased r == zTarget))
  | _, _ => false
/-- Per-index `DH3 = CDH(ek_U*, spk_V*)` bad event at `(sIdx, bIdx)`. -/
@[expose] def badAuthFgDh3At {S : Setup} (P : Primitives) (maxLen sIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes) (respRecs : List AuthRespRecord) : Bool :=
  match st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some s, some (_, bEntry) =>
    let zTarget := P.x25519 s.ekASk bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    (P.pow8 s.peerSpkPk == P.pow8 bEntry.spkPk) &&
    ((advRoLog.take maxLen).any (fun sec => extractDh3 sec == zTarget) ||
     (st.sessions.take S.N_dh).any (fun s' =>
       initSessionSlotIdx s'.sid != sIdx && P.x25519 s'.ekASk s'.peerSpkPk == zTarget) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthDh3Cand S P spkErased r == zTarget))
  | _, _ => false
@[expose] def latchDh1ForPrincipal (S : Setup) (P : Primitives) (uVal : ℕ)
    (st : AuthState S) (advRoLog : List Bytes) (respRecs : List AuthRespRecord)
    (latched : List (Nat × Nat)) : List (Nat × Nat) :=
  ((List.range S.N_spk_tot).filter (fun bIdx =>
    badAuthFgDh1At P advRoLog.length uVal bIdx st advRoLog respRecs)).map
      (fun bIdx => (uVal, bIdx)) ++ latched

/-- Sticky `DH1` bad event at `(uIdx, bIdx)`, latching before `.corruptIK` marks `uIdx` corrupted. -/
@[expose] def badAuthFgDh1LatchedAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (hst : AuthFgCutoffState S) : Bool :=
  hst.latchedDh1.contains (uIdx, bIdx) ||
    badAuthFgDh1At P maxLen uIdx bIdx hst.base hst.advRoLog hst.respRecs

/-- Disjunction of `badAuthFgDh1LatchedAt` and `badAuthFgDh3At` over all target index pairs. -/
@[expose] def badAuthFgAnyLatched {S : Setup} (P : Primitives) (maxLen : ℕ)
    (hst : AuthFgCutoffState S) : Bool :=
  ((List.range S.N_id).any (fun uIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthFgDh1LatchedAt P maxLen uIdx bIdx hst))) ||
  ((List.range S.N_send_tot).any (fun sIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthFgDh3At P maxLen sIdx bIdx hst.base hst.advRoLog hst.respRecs)))

end Proofs.SignalPqxdh.Security
