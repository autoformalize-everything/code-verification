/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhE -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhF -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SignalPqxdh.Security.SigHop

/-!
# `Auth` hop `G3 → G3.5`: Unified `GapDH` step coupling for `DH3` and `DH1`

Provides pure unfoldings of `fgAuthStep`, unified `useDh1`-parameterized step-coupling proofs covering
both `DH3 = CDH(ek_U*, spk_V*)` (`FgAuthSimInvDh3`, `fgAuthStepCoupling_dh3`) and sticky-latched
`DH1 = CDH(ik_U*, spk_V*)` (`FgAuthSimInvDh1`, `fgAuthStepCoupling_dh1_of_bind_unlatched`).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory OracleSpec OracleComp SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-- Sticky abort flag for `DH1`, set once target principal `uIdx` is corrupted. -/
@[expose] def deadAuthDh1 {S : Setup} (uIdx : ℕ) (hst : AuthFgCutoffState S) : Bool :=
  match hst.base.principals.find? (fun (u, _) => u == uIdx) with
  | some (_, uEntry) => uEntry.corrupted
  | none => false

private theorem deadAuthDh1_eq_of_principals {S : Setup} (uIdx : ℕ)
    {hst1 hst2 : AuthFgCutoffState S} (hPrin : hst2.base.principals = hst1.base.principals) :
    deadAuthDh1 uIdx hst2 = deadAuthDh1 uIdx hst1 := by
  unfold deadAuthDh1; rw [hPrin]

private theorem find?_map_corrupted (uIdx u : ℕ) (ps : List (Nat × PrincipalEntry)) :
    (ps.map (fun (idx, e) =>
      if idx == u then (idx, { e with corrupted := true }) else (idx, e))).find?
        (fun (idx, _) => idx == uIdx) =
      (ps.find? (fun (idx, _) => idx == uIdx)).map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) := by
  have hPred : (fun (x : Nat × PrincipalEntry) => x.1 == uIdx) ∘
      (fun ((idx, e) : Nat × PrincipalEntry) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) =
      (fun (x : Nat × PrincipalEntry) => x.1 == uIdx) := by
    funext ⟨idx, e⟩; dsimp; split_ifs <;> rfl
  rw [List.find?_map, hPred]

private theorem deadAuthDh1_map_corrupted_of_ne {S : Setup} (uIdx u : ℕ)
    (hNe : (u == uIdx) = false) (hst : AuthFgCutoffState S) :
    deadAuthDh1 uIdx { hst with
      base := { hst.base with
        principals := hst.base.principals.map (fun (idx, e) =>
          if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } =
      deadAuthDh1 uIdx hst := by
  unfold deadAuthDh1; dsimp only; rw [find?_map_corrupted]
  cases hF : hst.base.principals.find? (fun (idx, _) => idx == uIdx) with
  | none => rfl
  | some p =>
    rcases p with ⟨u0, uEntry⟩
    have hu0 : u0 = uIdx :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hF)
    subst hu0
    have hNeSymm : (u0 == u) = false := by
      rw [beq_eq_false_iff_ne] at hNe ⊢; exact Ne.symm hNe
    dsimp only [Option.map]; rw [hNeSymm]; rfl

private theorem deadAuthDh1_map_corrupted_eq_true_of_eq {S : Setup} (uIdx u : ℕ)
    (hEq : (u == uIdx) = true) (hst : AuthFgCutoffState S) (u0 : ℕ) (uEntry : PrincipalEntry)
    (hF : hst.base.principals.find? (fun (idx, _) => idx == u) = some (u0, uEntry)) :
    deadAuthDh1 uIdx { hst with
      base := { hst.base with
        principals := hst.base.principals.map (fun (idx, e) =>
          if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } = true := by
  have huEq : u = uIdx := beq_iff_eq.mp hEq; subst huEq
  unfold deadAuthDh1; dsimp only; rw [find?_map_corrupted, hF]
  have hu0 : (u0 == u) = true :=
    List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u) hF
  dsimp only [Option.map]; rw [hu0]; rfl

namespace AuthDh3

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (ck : Bytes) :
    simulateQ (α := Bytes) (gapDhFullImpl P ddh) (primGdhQ (.chainKdfSeed ck)) =
      pure (P.chainKdfSeed ck) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (ck : Bytes) :
    simulateQ (α := Bytes) (gapDhFullImpl P ddh) (primGdhQ (.chainKdfNext ck)) =
      pure (P.chainKdfNext ck) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_spqrInitSend (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (k r : Bytes) :
    simulateQ (α := Option (Bytes × Option Bytes × Bytes)) (gapDhFullImpl P ddh)
      (primGdhQ (.spqrInitSend k r)) = pure (P.spqrInitSend k r) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_spqrInitRecv (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (k m : Bytes) :
    simulateQ (α := Option (Bytes × Option Bytes)) (gapDhFullImpl P ddh)
      (primGdhQ (.spqrInitRecv k m)) = pure (P.spqrInitRecv k m) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_deriveMsgKeys (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (seed : Bytes) (salt? : Option Bytes) :
    simulateQ (α := MessageKeys) (gapDhFullImpl P ddh)
      (primGdhQ (.deriveMsgKeys seed salt?)) = pure (P.deriveMsgKeys seed salt?) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_aeadEnc (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (mk : MessageKeys) (ad pt : Bytes) :
    simulateQ (α := Bytes) (gapDhFullImpl P ddh) (primGdhQ (.aeadEnc mk ad pt)) =
      pure (P.aeadEnc mk ad pt) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_primGdhQ_aeadDec (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (mk : MessageKeys) (ad ct : Bytes) :
    simulateQ (α := Option Bytes) (gapDhFullImpl P ddh) (primGdhQ (.aeadDec mk ad ct)) =
      pure (P.aeadDec mk ad ct) := by
  rw [simulateQ_gapDhFullImpl_primGdhQ]; rfl

@[simp]
theorem simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (FgGapDh.findHonestPrincipalPrim S principals ikB)) =
      pure (findHonestPrincipal P (principals.take S.N_dh) ikB) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim, FgGapDh.simulateQ_primBaseImpl_findHonestPrincipalPrim]

@[simp]
theorem simulateQ_gapDhFullImpl_embedPrim_resolveSigPkPrim (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec) (FgGapDh.resolveSigPkPrim S principals ikB)) =
      pure (resolveSigPk P (principals.take S.N_dh) ikB) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim, FgGapDh.simulateQ_primBaseImpl_resolveSigPkPrim]

@[simp]
theorem simulateQ_gapDhFullImpl_embedPrim_koskSenderOkPrim (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (principals : List (Nat × PrincipalEntry))
    (advKeyPows : List (Bytes × Bytes)) (ikAPk : Bytes) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (FgGapDh.koskSenderOkPrim S principals advKeyPows ikAPk)) =
      pure (koskSenderOkTake S P principals advKeyPows ikAPk) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim, FgGapDh.simulateQ_primBaseImpl_koskSenderOkPrim]

@[simp]
theorem simulateQ_gapDhFullImpl_embedPrim_koskBundleOkPrim (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeyPows : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (FgGapDh.koskBundleOkPrim S principals spkBundles opkEntries advKeyPows bundle)) =
      pure (koskBundleOkTake S P principals spkBundles opkEntries advKeyPows bundle) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim, FgGapDh.simulateQ_primBaseImpl_koskBundleOkPrim]

@[simp]
theorem simulateQ_gapDhFullImpl_embedPrim_lookupSpkSkPrim (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes)) (spkB : Bytes) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (FgGapDh.lookupSpkSkPrim S spkBundles advKeyPows spkB)) =
      pure (lookupSpkSkTake S P spkBundles advKeyPows spkB) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim, FgGapDh.simulateQ_primBaseImpl_lookupSpkSkPrim]

/-! ## Pure unfolding of `fgAuthStep` and CDH extraction -/

@[expose] def fgFinishRecvStep2AuthPure (S : Setup) (P : Primitives) (msg : PreKeyMsg)
    (kEntry : PrincipalEntry) (drKey : DRKey) (fgL' : List FgPatchEntry) (rk1 : Bytes)
    (ck1_1 : Bytes) (fgRootL' : List FgRootEntry) (mkSeed : Bytes) (spqrSalt? : Option Bytes)
    (updBase : AuthState S → AuthState S) (st : FgAuthSimState S) :
    ProbComp (AuthResponse × FgAuthSimState S) :=
  let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
  match P.aeadDec deriveMessageKeys
    (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
  | none => pure (.noneResp, { st with fgL := fgL', fgRootL := fgRootL' })
  | some pt =>
    let st' : FgAuthSimState S :=
      { st with base := updBase st.base, fgL := fgL', fgRootL := fgRootL' }
    match findHonestPrincipal P (st.base.principals.take S.N_dh) msg.hdr.ikAPk with
    | some _ => pure (.recvHonestResp, st')
    | none => pure (.recvUnfreshResp drKey rk1 ck1_1 pt, st')

@[simp]
theorem simulateQ_gapDhFullImpl_fgFinishRecvStep2AuthGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg)
    (kEntry : PrincipalEntry) (drKey : DRKey) (fgL' : List FgPatchEntry) (rk1 : Bytes)
    (ck1_1 : Bytes) (fgRootL' : List FgRootEntry) (mkSeed : Bytes) (spqrSalt? : Option Bytes)
    (updBase : AuthState S → AuthState S) (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgFinishRecvStep2AuthGdh S k j msg kEntry drKey fgL' rk1 ck1_1
      fgRootL' mkSeed spqrSalt? updBase st) =
      fgFinishRecvStep2AuthPure S P msg kEntry drKey fgL' rk1 ck1_1 fgRootL' mkSeed spqrSalt?
        updBase st := by
  unfold fgFinishRecvStep2AuthGdh fgFinishRecvStep2AuthPure
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_deriveMsgKeys,
    simulateQ_gapDhFullImpl_primGdhQ_aeadDec, pure_bind]
  cases P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?)
    (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
  | none => rfl
  | some pt =>
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
    cases findHonestPrincipal P (st.base.principals.take S.N_dh) msg.hdr.ikAPk <;> rfl

@[expose] def fgFinishRecvAuthPure (S : Setup) (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (maxLen : ℕ) (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (ss : Bytes)
    (pos4? : Option FgPoS) (updBase : AuthState S → AuthState S) (st : FgAuthSimState S) :
    ProbComp (AuthResponse × FgAuthSimState S) := do
  let pos1 := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.hdr.ikAPk bEntry.spkPk
  let pos2 := computeTwoSideOrPairPosPure P [] kEntry.secIKA0 msg.hdr.ekAPk kEntry.ikAPk
  let pos3 := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.hdr.ekAPk bEntry.spkPk
  let dkL ← fgPatchPure ddh maxLen pos1 pos2 pos3 pos4? ss st.fgL
  let posRatchet := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.ephAPk bEntry.spkPk
  let rkOut ← fgRootPatchPure ddh maxLen dkL.1.rootKey posRatchet st.fgRootL
  let mkSeed := P.chainKdfSeed rkOut.1.2
  let ck1_1 := P.chainKdfNext rkOut.1.2
  match P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
  | none => pure (.noneResp, { st with fgL := dkL.2, fgRootL := rkOut.2 })
  | some spqr =>
    fgFinishRecvStep2AuthPure S P msg kEntry dkL.1 dkL.2 rkOut.1.1 ck1_1 rkOut.2 mkSeed spqr.2
      updBase st

@[simp]
theorem simulateQ_gapDhFullImpl_fgFinishRecvAuthGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (ss : Bytes)
    (pos4? : Option FgPoS) (updBase : AuthState S → AuthState S) (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgFinishRecvAuthGdh S maxLen k j msg kEntry bEntry ss pos4?
      updBase st) =
      fgFinishRecvAuthPure S P ddh maxLen msg kEntry bEntry ss pos4? updBase st := by
  unfold fgFinishRecvAuthGdh fgFinishRecvAuthPure
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_computeTwoSideOrPairPos,
    simulateQ_gapDhFullImpl_fgPatch, simulateQ_gapDhFullImpl_fgRootPatch,
    simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed, simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext,
    simulateQ_gapDhFullImpl_primGdhQ_spqrInitRecv, pure_bind]
  apply bind_congr; intro dkL; apply bind_congr; intro rkOut
  cases P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
  | none => rfl
  | some spqr =>
    exact simulateQ_gapDhFullImpl_fgFinishRecvStep2AuthGdh S P ddh k j msg kEntry dkL.1 dkL.2
      rkOut.1.1 _ rkOut.2 _ spqr.2 updBase st

@[expose] def fgRunRecvOPKAuthPure (S : Setup) (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthSimState S) : ProbComp (AuthResponse × FgAuthSimState S) := do
  if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
    msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if st.base.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, st)
  if !koskSenderOkTake S P st.base.principals st.advKeyPows msg.hdr.ikAPk then
    return (.noneResp, st)
  let some (_, kEntry) := st.base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let some (_, oEntry) := st.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return (.noneResp, st)
  if oEntry.consumed then return (.noneResp, st)
  let (replayOk, usedTriples') := checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val
      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
  if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
    return (.noneResp, st)
  let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, st)
  let pos4 := computeTwoSideOrPairPosPure P [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk
  let opks' := st.base.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  fgFinishRecvAuthPure S P ddh maxLen msg kEntry bEntry ss (some pos4) (fun base => { base with
      opkEntries := opks', usedRecvOPK := (k.val, j.val, o.val) :: base.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }) st

@[simp]
theorem simulateQ_gapDhFullImpl_fgRunRecvOPKAuthGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (msg : PreKeyMsg) (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgRunRecvOPKAuthGdh S maxLen k j o msg st) =
      fgRunRecvOPKAuthPure S P ddh maxLen k j o msg st := by
  unfold fgRunRecvOPKAuthGdh fgRunRecvOPKAuthPure
  by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
    msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [hHdr, ↓reduceIte, simulateQ_pure]
  simp only [hHdr, Bool.false_eq_true, ↓reduceIte]
  by_cases hUsed : st.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · simp only [hUsed, ↓reduceIte, simulateQ_pure]
  simp only [hUsed, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
    simulateQ_gapDhFullImpl_embedPrim_koskSenderOkPrim, pure_bind]
  by_cases hKosk : (!koskSenderOkTake S P st.base.principals st.advKeyPows msg.hdr.ikAPk) = true
  · simp only [hKosk, ↓reduceIte, simulateQ_pure]
  simp only [hKosk, Bool.false_eq_true, ↓reduceIte]
  cases st.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kp =>
    rcases kp with ⟨_, kEntry⟩
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bp =>
      rcases bp with ⟨_, bEntry⟩
      cases st.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some op =>
        rcases op with ⟨_, oEntry⟩; dsimp only
        by_cases hCons : oEntry.consumed = true
        · simp only [hCons, ↓reduceIte, simulateQ_pure]
        simp only [hCons, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
          simulateQ_gapDhFullImpl_primGdhQ_isCanonical, pure_bind]
        by_cases hRep : (!(checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val
          msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 || !P.isCanonical msg.hdr.ekAPk ||
          !P.isCanonical msg.ephAPk) = true
        · simp only [hRep, ↓reduceIte, simulateQ_pure]
        simp only [hRep, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
          simulateQ_gapDhFullImpl_primGdhQ_kemDecaps, pure_bind]
        cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => rfl
        | some ss => simp

@[expose] def fgRunRecvNoOPKAuthPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (msg : PreKeyMsg) (st : FgAuthSimState S) :
    ProbComp (AuthResponse × FgAuthSimState S) := do
  if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 &&
    msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if st.base.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, st)
  if !koskSenderOkTake S P st.base.principals st.advKeyPows msg.hdr.ikAPk then
    return (.noneResp, st)
  let some (_, kEntry) := st.base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let (replayOk, usedTriples') := checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val
      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
  if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
    return (.noneResp, st)
  let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, st)
  fgFinishRecvAuthPure S P ddh maxLen msg kEntry bEntry ss none (fun base => { base with
      usedRecvNoOPK := (k.val, j.val, l.val) :: base.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }) st

@[simp]
theorem simulateQ_gapDhFullImpl_fgRunRecvNoOPKAuthGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (msg : PreKeyMsg) (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgRunRecvNoOPKAuthGdh S maxLen k j l msg st) =
      fgRunRecvNoOPKAuthPure S P ddh maxLen k j l msg st := by
  unfold fgRunRecvNoOPKAuthGdh fgRunRecvNoOPKAuthPure
  by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 &&
    msg.ephAPk.length == 32)) = true
  · simp only [hHdr, ↓reduceIte, simulateQ_pure]
  simp only [hHdr, Bool.false_eq_true, ↓reduceIte]
  by_cases hUsed : st.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · simp only [hUsed, ↓reduceIte, simulateQ_pure]
  simp only [hUsed, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
    simulateQ_gapDhFullImpl_embedPrim_koskSenderOkPrim, pure_bind]
  by_cases hKosk : (!koskSenderOkTake S P st.base.principals st.advKeyPows msg.hdr.ikAPk) = true
  · simp only [hKosk, ↓reduceIte, simulateQ_pure]
  simp only [hKosk, Bool.false_eq_true, ↓reduceIte]
  cases st.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kp =>
    rcases kp with ⟨_, kEntry⟩
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bp =>
      rcases bp with ⟨_, bEntry⟩; dsimp only
      simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_isCanonical, pure_bind]
      by_cases hRep : (!(checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val
        msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 || !P.isCanonical msg.hdr.ekAPk ||
        !P.isCanonical msg.ephAPk) = true
      · simp only [hRep, ↓reduceIte, simulateQ_pure]
      simp only [hRep, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_gapDhFullImpl_primGdhQ_kemDecaps, pure_bind]
      cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none => rfl
      | some ss => simp

@[expose] def fgRunSendAuthPure (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (targetIdx : ℕ) (S : Setup) (maxLen : ℕ) (U : Bytes) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (st : FgAuthSimState S) :
    ProbComp (AuthResponse × FgAuthSimState S) := do
  if m0.length != m1.length then return (.noneResp, st)
  if st.base.usedSendSessions.contains sid then return (.noneResp, st)
  let some (_, uEntry) := st.base.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, st)
  let peerPrincipal? := findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB
  let isFreshPeer : Bool := match peerPrincipal? with
    | some (_, pEntry) => !PrincipalEntry.corrupted pEntry
    | none => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, st)
  if !koskBundleOkTake S P st.base.principals st.base.spkBundles st.base.opkEntries st.advKeyPows
    bundle then
    return (.noneResp, st)
  let isTargetEph : Bool := !useDh1 && (initSessionSlotIdx sid == targetIdx)
  let ekASkRaw ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P (st.base.principals.take S.N_dh) bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig && P.sigVerify sigPkB (encodeKEM
    bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, st)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return (.noneResp, st)
  let ekASk := if isTargetEph then [] else ekASkRaw
  let ekAPk := if isTargetEph then U else P.x25519Base ekASkRaw
  let spkSk := lookupSpkSkTake S P st.base.spkBundles st.advKeyPows bundle.spkB
  let pos1 := computeTwoSideOrPairPosPure P uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
  let pos2 := computeTwoSideOrPairPosPure P ekASk [] ekAPk bundle.ikB
  let pos3 := computeTwoSideOrPairPosPure P ekASk [] ekAPk bundle.spkB
  let pos4? := computeOptPosPure P ekASk ekAPk (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk)))
  let (drKey, fgL') ← fgPatchPure ddh maxLen pos1 pos2 pos3 pos4? ss st.fgL
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let posRatchet := mkSecretPosPure P dhRatchet
  let ((rk1, ck1_0), fgRootL') ← fgRootPatchPure ddh maxLen drKey.rootKey posRatchet st.fgRootL
  let mkSeed := P.chainKdfSeed ck1_0
  let ck1_1 := P.chainKdfNext ck1_0
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp, { st with fgL := fgL', fgRootL := fgRootL' })
  let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let msgPlain := if isFreshPeer then (if st.base.secb then m1 else m0) else m0
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let wireMsg : PreKeyMsg := {
    hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
  let (spkHon, opkHon, pqspkHon) :=
    match peerPrincipal? with
    | none => (false, false, false)
    | some (k, _) =>
      (st.base.spkBundles.any (fun ((u, _), b) => u == k && b.spkPk == bundle.spkB), false,
        st.base.spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB))
  let sessEntry : AuthInitiatorEntry S := {
    sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon
    ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
    challenged := isFreshPeer && (m0 != m1) }
  let base' : AuthState S := { st.base with
    sessions := sessEntry :: st.base.sessions
    usedSendSessions := sid :: st.base.usedSendSessions }
  let st' : FgAuthSimState S := { st with base := base', fgL := fgL', fgRootL := fgRootL' }
  if peerPrincipal?.isSome then
    return (.sendFreshResp wireMsg, st')
  else
    return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')

@[simp]
theorem simulateQ_gapDhFullImpl_fgRunSendAuthGdh (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U : Bytes) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgRunSendAuthGdh useDh1 targetIdx S maxLen U sid u bundle
      m0 m1 st) = fgRunSendAuthPure P ddh useDh1 targetIdx S maxLen U sid u bundle m0 m1 st := by
  unfold fgRunSendAuthGdh fgRunSendAuthPure
  by_cases hLen : (m0.length != m1.length) = true
  · simp only [hLen, ↓reduceIte, simulateQ_pure]
  simp only [hLen, Bool.false_eq_true, ↓reduceIte]
  by_cases hSid : st.base.usedSendSessions.contains sid = true
  · simp only [hSid, ↓reduceIte, simulateQ_pure]
  simp only [hSid, Bool.false_eq_true, ↓reduceIte]
  cases st.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rfl
  | some pu =>
    rcases pu with ⟨_, uEntry⟩; dsimp only
    rw [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
    by_cases hUnf : (!(match findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB with
        | some (_, pEntry) => !PrincipalEntry.corrupted pEntry | none => false) && (m0 != m1)) = true
    · cases hFP : findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB <;>
        simp_all only [↓reduceIte, simulateQ_pure]
    cases hFP : findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB <;> (
      simp_all only [Bool.false_eq_true, ↓reduceIte]
      simp only [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim_koskBundleOkPrim, pure_bind]
      by_cases hKosk : (!koskBundleOkTake S P st.base.principals st.base.spkBundles
        st.base.opkEntries st.advKeyPows bundle) = true
      · simp only [hKosk, ↓reduceIte, simulateQ_pure]
      simp only [hKosk, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_gapDhFullImpl_unifGdh]
      congr 1; ext ekASkRaw; congr 1; ext kemCoins; congr 1; ext ephASk; congr 1; ext spqrCoins
      simp only [simulateQ_gapDhFullImpl_embedPrim_resolveSigPkPrim,
        simulateQ_gapDhFullImpl_primGdhQ_sigVerify, pure_bind]
      by_cases hSig : (!(P.sigVerify (resolveSigPk P (st.base.principals.take S.N_dh) bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig && P.sigVerify (resolveSigPk P
        (st.base.principals.take S.N_dh) bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [hSig, ↓reduceIte, simulateQ_pure]
      simp only [hSig, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_gapDhFullImpl_primGdhQ_kemEncaps, pure_bind]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => rfl
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩; dsimp only
        simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_x25519Base,
          simulateQ_gapDhFullImpl_embedPrim_lookupSpkSkPrim,
          simulateQ_gapDhFullImpl_computeTwoSideOrPairPos,
          simulateQ_gapDhFullImpl_computeOptPos, simulateQ_gapDhFullImpl_fgPatch, pure_bind]
        congr 1; ext ⟨drKey, fgL'⟩; dsimp only
        simp only [simulateQ_gapDhFullImpl_primGdhQ_x25519, simulateQ_gapDhFullImpl_mkSecretPos,
          simulateQ_gapDhFullImpl_fgRootPatch, pure_bind]
        congr 1; ext ⟨⟨rk1, ck1_0⟩, fgRootL'⟩; dsimp only
        simp only [simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed,
          simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext,
          simulateQ_gapDhFullImpl_primGdhQ_spqrInitSend, pure_bind]
        cases P.spqrInitSend drKey.pqrKey spqrCoins with
        | none => rfl
        | some spqr => rcases spqr with ⟨_, _, _⟩; dsimp only; simp)

@[expose] def fgAuthStepPure (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : AuthQuery S)
    (st : FgAuthSimState S) : ProbComp (AuthResponse × FgAuthSimState S) := do
  match q with
  | .initPrin u =>
    if st.base.principals.any (fun (idx, _) => idx == u.val) then return (.noneResp, st)
    let isTargetPrin : Bool := useDh1 && (u.val == targetIdx)
    let secIKA0Raw ← sampleScalar32
    let secIKAsign ← sampleScalar32
    let entry : PrincipalEntry := {
      secIKA0 := if isTargetPrin then [] else secIKA0Raw
      ikAPk := if isTargetPrin then U else P.x25519Base secIKA0Raw
      secIKAsign := secIKAsign
      ikSignPk := P.sigPkGen secIKAsign
      corrupted := false }
    let base' := { st.base with principals := (u.val, entry) :: st.base.principals }
    return (.initPrinResp entry.ikAPk entry.ikSignPk, { st with base := base' })
  | .corruptIK u =>
    match st.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => return (.noneResp, st)
    | some (_, entry) =>
      let principals' := st.base.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      let base' := { st.base with principals := principals' }
      return (.corrResp entry.secIKA0 entry.secIKAsign, { st with base := base' })
  | .genSPK u j =>
    if st.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return (.noneResp, st)
    let some (_, uEntry) := st.base.principals.find? (fun (idx, _) => idx == u.val)
      | return (.noneResp, st)
    let isTargetSpk : Bool := spkBundleFlatIdx S u j == targetSpkIdx
    let spkSkRaw ← sampleScalar32
    let spkSk := if isTargetSpk then [] else spkSkRaw
    let spkPk := if isTargetSpk then V else P.x25519Base spkSkRaw
    let rSpk ← sampleRandom64
    let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
    let (pqspkPk, pqspkSk) ← sampleKemKeyGen P
    let rPq ← sampleRandom64
    let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
    let bEntry : SpkBundleEntry := {
      spkSk := spkSk, spkPk := spkPk, spkSig := spkSig
      pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
    let base' := { st.base with spkBundles := ((u.val, j.val), bEntry) :: st.base.spkBundles }
    let bundleOut : PreKeyBundleInput := {
      ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig
      opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
    return (.bundleResp bundleOut, { st with base := base' })
  | .genOPK u j o =>
    if st.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return (.noneResp, st)
    let opkSk ← sampleScalar32
    let opkPk := P.x25519Base opkSk
    let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
    let base' := { st.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.base.opkEntries }
    return (.pkResp opkPk, { st with base := base' })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, st)
    fgRunSendAuthPure P ddh useDh1 targetIdx S maxLen U (.sendOPK u i) u bundle m0 m1 st
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, st)
    fgRunSendAuthPure P ddh useDh1 targetIdx S maxLen U (.sendNoOPK u i) u bundle m0 m1 st
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: st.respRecs else st.respRecs
    fgRunRecvOPKAuthPure S P ddh maxLen k j o msg { st with respRecs := respRecs' }
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: st.respRecs else st.respRecs
    fgRunRecvNoOPKAuthPure S P ddh maxLen k j l msg { st with respRecs := respRecs' }
  | .roQuery secrets => fgRoQueryAuthPure P ddh maxLen secrets st
  | .roRootQuery rk dh => fgRoRootQueryAuthPure P ddh maxLen rk dh st
  | .revealDhSecrets => return (.noneResp, st)
  | .registerKey sk =>
    if sk.length != 32 then return (.noneResp, st)
    let pk := P.x25519Base sk
    let powPk := P.pow8 pk
    let base' := { st.base with advKeys := (powPk, pk) :: st.base.advKeys }
    return (.pkResp pk, { st with base := base', advKeyPows := (sk, powPk) :: st.advKeyPows })

@[simp]
theorem simulateQ_gapDhFullImpl_fgAuthStep (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgAuthStep useDh1 targetIdx targetSpkIdx S maxLen U V q st) =
      fgAuthStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st := by
  cases q with
  | initPrin _ | genOPK _ _ _ | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | registerKey _ =>
    unfold fgAuthStep fgAuthStepPure; dsimp only; split_ifs <;> simp
  | corruptIK u =>
    unfold fgAuthStep fgAuthStepPure; dsimp only
    cases st.base.principals.find? (fun (idx, _) => idx == u.val) <;> simp
  | genSPK u j =>
    unfold fgAuthStep fgAuthStepPure sampleKemKeyGen; dsimp only
    by_cases hAny : (st.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp [hAny]
    simp only [hAny, Bool.false_eq_true, ↓reduceIte]
    cases st.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rfl
    | some p => rcases p with ⟨_, _⟩; simp
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold fgAuthStep fgAuthStepPure; simp

theorem find?_ddh_3way_wins_of_mem (P : Primitives) (hWF : WellFormedPrimitivesδ P) (u v : Bytes)
    (L1 L2 L3 : List Bytes)
    (h_mem : P.x25519 u (P.x25519Base v) ∈ L1 ∨ P.x25519 u (P.x25519Base v) ∈ L2 ∨
      P.x25519 u (P.x25519Base v) ∈ L3) :
    (P.pow8 (match L1.find? (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z) with
      | some z => z
      | none =>
        match L2.find? (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z) with
        | some z => z
        | none =>
          match L3.find? (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z) with
          | some z => z
          | none => List.replicate 32 0) ==
      P.pow8 (P.x25519 u (P.x25519Base v))) = true := by
  cases h1 : L1.find? (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z) with
  | some z1 => exact ddh_eq_pow8_of_find?_some P hWF u v z1 _ h1
  | none =>
    cases h2 : L2.find? (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z) with
    | some z2 => exact ddh_eq_pow8_of_find?_some P hWF u v z2 _ h2
    | none =>
      cases h3 : L3.find? (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z) with
      | some z3 => exact ddh_eq_pow8_of_find?_some P hWF u v z3 _ h3
      | none =>
        exfalso; rcases h_mem with hm | hm | hm
        · have hs := find?_ddh_isSome_of_mem P hWF u v _ hm; rw [h1] at hs; cases hs
        · have hs := find?_ddh_isSome_of_mem P hWF u v _ hm; rw [h2] at hs; cases hs
        · have hs := find?_ddh_isSome_of_mem P hWF u v _ hm; rw [h3] at hs; cases hs

private theorem pureExtractCdhFromAuthSimState_dh3_wins_of_mem (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (maxLen : ℕ) (u v : Bytes) (st : FgAuthSimState S)
    (h_mem : P.x25519 u (P.x25519Base v) ∈ (st.advRoLog.take maxLen).map extractDh3 ∨
      P.x25519 u (P.x25519Base v) ∈ (st.base.sessions.take S.N_dh).map (initAuthDh3Cand P) ∨
      P.x25519 u (P.x25519Base v) ∈
        (st.respRecs.take S.N_sess_tot).map (respAuthDh3Cand S P st.base.spkBundles)) :
    (P.pow8 (pureExtractCdhFromAuthSimState S P P.isValidDhTriple false maxLen
      (P.x25519Base u) (P.x25519Base v) st) == P.pow8 (P.x25519 u (P.x25519Base v))) = true := by
  unfold pureExtractCdhFromAuthSimState; simp only [Bool.false_eq_true, ↓reduceIte]
  exact find?_ddh_3way_wins_of_mem P hWF u v _ _ _ h_mem

/-! ## Shared coupling helpers and `FgAuthSimInvDh3` -/

/-- Step-coupling invariant for `DH3 = CDH(ek_U*, spk_V*)` (`useDh1 = false`). -/
@[expose] def FgAuthSimInvDh3 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuthSimState S) : Prop :=
  FgAuthBaseRel false sIdx bIdx st.base hst.base ∧
  st.respRecs = hst.respRecs ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk) b.q_total st.fgL st.rawRoCache
    hst.base.roCache ∧
  FgRootCacheRel P vSk b.q_total st.fgRootL hst.base.rootRoCache ∧
  st.fgL.length + rem ≤ b.q_total ∧
  st.fgRootL.length + rem ≤ b.q_total ∧
  hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidAuthEcFg S P hst.base ∧
  spkTargetIsVAuth bIdx (P.x25519Base vSk) hst = true ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ s ∈ hst.base.sessions, s.ekASk.length = 32 ∧ s.ephASk.length = 32 ∧ ((initSessionSlotIdx s.sid
    == sIdx) = true → s.ekASk = uSk))

theorem fgAuthSimInvDh3_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk b.q_total
      (AuthFgCutoffState.empty S secb) (FgAuthSimState.empty S secb) := by
  refine ⟨fgAuthBaseRel_empty S false sIdx bIdx secb, rfl,
    ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩,
    ⟨by simp [FgAuthSimState.empty], rfl, List.Forall₂.nil⟩,
    ⟨by simp [FgAuthSimState.empty], List.Forall₂.nil⟩,
    by simp [FgAuthSimState.empty], by simp [FgAuthSimState.empty],
    by simp [AuthFgCutoffState.empty], validAuthEcFg_empty S P secb, rfl,
    fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

theorem fgAuthSimInvDh3_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen sIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (_a : Bool) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (_hDead : deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst st) :
    𝒟[(pure (badAuthFgDh3AtCore P maxLen sIdx bIdx hst.base hst.advRoLog hst.respRecs) :
      ProbComp Bool)] {true} ≤
    𝒟[(pure (P.pow8 (pureExtractCdhFromAuthSimState S P P.isValidDhTriple false b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk) st) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))) :
      ProbComp Bool)] {true} := by
  by_cases hBad : badAuthFgDh3AtCore P maxLen sIdx bIdx hst.base hst.advRoLog hst.respRecs = true
  · rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, _, _, _, _, hAdvLen, _, _, _, hSpks, _, hSess⟩
    have hBad' := hBad; unfold badAuthFgDh3AtCore at hBad'
    cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
    | none => rw [hFS] at hBad'; cases hBad'
    | some s =>
      rw [hFS] at hBad'
      cases hFB : hst.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
      | none => rw [hFB] at hBad'; cases hBad'
      | some kb =>
        rcases kb with ⟨k, bEntry⟩; rw [hFB] at hBad'; dsimp only at hBad'
        rcases Bool.and_eq_true_iff.mp hBad' with ⟨_, hAny⟩
        have hsIdx : (initSessionSlotIdx s.sid == sIdx) = true :=
          List.find?_some (p := fun s : AuthInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS
        have hbIdx : (spkBundleFlatIdxVal S k == bIdx) = true :=
          List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
            spkBundleFlatIdxVal S x.1 == bIdx) hFB
        have hsEq : s.ekASk = uSk := (hSess s (List.mem_of_find?_eq_some hFS)).2.2 hsIdx
        have hb := hSpks (k, bEntry) (List.mem_of_find?_eq_some hFB)
        have hbPkEq : bEntry.spkPk = P.x25519Base vSk := by rw [hb.2.1, hb.2.2 hbIdx]
        rw [hsEq, hbPkEq] at hAny
        have hMemDisj : P.x25519 uSk (P.x25519Base vSk) ∈ (st.advRoLog.take b.q_total).map extractDh3 ∨
            P.x25519 uSk (P.x25519Base vSk) ∈ (st.base.sessions.take S.N_dh).map (initAuthDh3Cand P) ∨
            P.x25519 uSk (P.x25519Base vSk) ∈
              (st.respRecs.take S.N_sess_tot).map (respAuthDh3Cand S P st.base.spkBundles) := by
          rcases Bool.or_eq_true_iff.mp hAny with hAny12 | hAny3
          · rcases Bool.or_eq_true_iff.mp hAny12 with hAny1 | hAny2
            · rcases List.any_eq_true.mp hAny1 with ⟨sec, hSecTake, hSecEq⟩
              have hSecMemTake : sec ∈ st.advRoLog.take b.q_total := by
                rw [hAdvEq.1, List.take_of_length_le (by omega)]; exact List.mem_of_mem_take hSecTake
              exact Or.inl (by rw [← beq_iff_eq.mp hSecEq]; exact List.mem_map_of_mem hSecMemTake)
            · rcases List.any_eq_true.mp hAny2 with ⟨s', hs'Take, hs'And⟩
              rcases Bool.and_eq_true_iff.mp hs'And with ⟨hs'Ne, hs'Eq⟩
              have hs'Len : s'.ekASk.length = 32 := (hSess s' (List.mem_of_mem_take hs'Take)).1
              have hs'IdxF : (initSessionSlotIdx s'.sid == sIdx) = false := by simpa [bne] using hs'Ne
              refine Or.inr (Or.inl ?_); rw [hBaseRel.sessions_eq]
              unfold eraseAuthSessionsOptFg; rw [← List.map_take]
              have hCandEq : initAuthDh3Cand P (eraseAuthSessionEntryOptFg false sIdx s') =
                  P.x25519 uSk (P.x25519Base vSk) := by
                unfold initAuthDh3Cand eraseAuthSessionEntryOptFg
                simp [hs'IdxF, isEmpty_false_of_length_eq_32 hs'Len, beq_iff_eq.mp hs'Eq]
              rw [← hCandEq]; exact List.mem_map_of_mem (List.mem_map_of_mem hs'Take)
          · rcases List.any_eq_true.mp hAny3 with ⟨r, hrTake, hrEq⟩
            refine Or.inr (Or.inr ?_)
            rw [hRespEq, hBaseRel.spkBundles_eq, ← beq_iff_eq.mp hrEq]
            exact List.mem_map_of_mem hrTake
        rw [hBad, pureExtractCdhFromAuthSimState_dh3_wins_of_mem S P hP.toWellFormedPrimitivesδ
          b.q_total uSk vSk st hMemDisj]
  · rw [Bool.eq_false_iff.mpr hBad]; simp

theorem deadAuthDh3_eq_of_spk_sess {S : Setup} (P : Primitives) (sIdx bIdx : ℕ) (V : Bytes)
    {hst1 hst2 : AuthFgCutoffState S} (hSpk : hst2.base.spkBundles = hst1.base.spkBundles)
    (hUsed : hst2.base.usedSendSessions = hst1.base.usedSendSessions)
    (hSess : hst2.base.sessions = hst1.base.sessions) :
    deadAuthDh3 P sIdx bIdx V hst2 = deadAuthDh3 P sIdx bIdx V hst1 := by
  unfold deadAuthDh3 spkTargetIsVAuth; rw [hSpk, hUsed, hSess]

theorem fgAuthStepCoupling_dh3_unchanged (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDead : deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (r : AuthResponse) (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true}) :
    𝒟[k1 (r, hst)] {true} ≤ 𝒟[k2 (r, st)] {true} := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact hCont r hst st hDead ⟨h1, h2, h3, h4, h5, by omega, by omega, by omega, h9, h10, h11, h12,
    h13, h14⟩

theorem couple_fgPatch_and_fgRootPatch (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (R : FgSlotReps P) {vSk : Bytes} (hvSk : vSk.length = 32) {maxLen : ℕ}
    {fgL : List FgPatchEntry} {rawRoCache roCache : List (Bytes × DRKey)}
    {fgRootL : List FgRootEntry} {rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))}
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes}
    {ss : Bytes} {posRatchet : FgPoS} {dhRatchet : Bytes}
    (hCache : FgCacheRel R maxLen fgL rawRoCache roCache)
    (hRootCache : FgRootCacheRel P vSk maxLen fgRootL rootRoCache)
    (hFgLt : fgL.length < maxLen) (hRootLt : fgRootL.length < maxLen)
    (hTup : FgTupleRel R pos1 pos2 pos3 pos4? dh1 dh2 dh3 dh4? ss)
    (hPosR : FgRootPosRep P vSk posRatchet dhRatchet)
    (f1 : (DRKey × List (Bytes × DRKey)) →
      ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) → ProbComp Bool)
    (f2 : (DRKey × List FgPatchEntry) → ((Bytes × Bytes) × List FgRootEntry) → ProbComp Bool)
    (hf : ∀ drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL',
      FgCacheRel R maxLen fgL' rawRoCache roCache' →
      FgRootCacheRel P vSk maxLen fgRootL' rootRoCache' →
      fgL'.length ≤ fgL.length + 1 → fgRootL'.length ≤ fgRootL.length + 1 →
      𝒟[f1 (drKey, roCache') ((rk1, ck1_0), rootRoCache')] {true} ≤
        𝒟[f2 (drKey, fgL') ((rk1, ck1_0), fgRootL')] {true}) :
    𝒟[evalHkdfOrRo true P roCache (buildSecrets dh1 dh2 dh3 dh4? ss) >>= fun dk =>
        evalRootKdfOrRo true P rootRoCache dk.1.rootKey dhRatchet >>= fun rkc => f1 dk rkc] {true} ≤
    𝒟[fgPatchPure P.isValidDhTriple maxLen pos1 pos2 pos3 pos4? ss fgL >>= fun dkL =>
        fgRootPatchPure P.isValidDhTriple maxLen dkL.1.rootKey posRatchet fgRootL >>= fun rkcL =>
          f2 dkL rkcL] {true} := by
  have hRootStep : ∀ drKey roCache' fgL', FgCacheRel R maxLen fgL' rawRoCache roCache' →
      fgL'.length ≤ fgL.length + 1 →
      𝒟[evalRootKdfOrRo true P rootRoCache drKey.rootKey dhRatchet >>= fun rkc =>
          f1 (drKey, roCache') rkc] {true} ≤
      𝒟[fgRootPatchPure P.isValidDhTriple maxLen drKey.rootKey posRatchet fgRootL >>= fun rkcL =>
          f2 (drKey, fgL') rkcL] {true} := by
    intro drKey roCache' fgL' hC' hLen'
    rcases fgRootPatchPure_eq_or_sample P hP hvSk hRootCache hPosR with
      ⟨rk1, ck1_0, hREval, hRFg⟩ | ⟨hREval, hRFg, hRStep⟩
    · rw [hREval, hRFg]; simp only [pure_bind]
      exact hf drKey rk1 ck1_0 roCache' rootRoCache fgL' fgRootL hC' hRootCache hLen' (by omega)
    · rw [hREval, hRFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun rk1 _ => ?_)
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun ck1_0 _ => ?_)
      exact hf drKey rk1 ck1_0 roCache' _ fgL' _ hC' (hRStep rk1 ck1_0 hRootLt) hLen' (by simp)
  rcases fgPatchPure_eq_or_sample R hCache hTup with
    ⟨drKey, hEval, hFg⟩ | ⟨hEval, hFg, hStepCache⟩
  · rw [hEval, hFg]; simp only [pure_bind]; exact hRootStep drKey roCache fgL hCache (by omega)
  · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ (fun drKey _ => ?_)
    exact hRootStep drKey _ _ (hStepCache drKey hFgLt) (by simp)

theorem hdr_lengths_of_guard_false {b1 b2 b3 : Bool} {ik ek eph : Bytes}
    (h : (!(b1 && b2 && b3 && (ik.length == 32) && (ek.length == 32) && (eph.length == 32))) = false) :
    ik.length = 32 ∧ ek.length = 32 ∧ eph.length = 32 := by
  simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem canon_ek_eph_of_guard_false {P : Primitives} {repOk : Bool} {ek eph : Bytes}
    (h : (!repOk || !P.isCanonical ek || !P.isCanonical eph) = false) :
    onCurveKeyLocal P ek ∧ onCurveKeyLocal P eph := by
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h; exact ⟨Or.inl h.1.2, Or.inl h.2⟩

@[simp]
theorem evalAuthHybridRecvSchedule_g3_true {S : Setup} (P : Primitives) (hst : AuthHybridState S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthHybridRecvSchedule .g3 true P hst kEntry bEntry opkPk? secrets msg = (do
      let (drKey, roCache') ← evalHkdfOrRo true P hst.base.roCache secrets
      let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
      let ((rk1, ck1_0), rootRoCache') ←
        evalRootKdfOrRo true P hst.base.rootRoCache drKey.rootKey dhRatchet
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => return (none, roCache', rootRoCache')
      | some (_pqrStB, spqrSalt?) =>
        let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
        let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
        match P.aeadDec deriveMessageKeys ad msg.aeadCt with
        | none => return (none, roCache', rootRoCache')
        | some pt => return (some (drKey, rk1, ck1_1, pt), roCache', rootRoCache')) := by
  unfold evalAuthHybridRecvSchedule
  dsimp only [AuthHybridStage.idealDrKey, AuthHybridStage.idealRk, AuthHybridStage.idealCk,
    AuthHybridStage.idealMsgKeys, AuthHybridStage.idealFreshAead,
    AuthHybridStage.idealUnmatchedRecvAead]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
  apply bind_congr; rintro ⟨drKey, roCache'⟩; apply bind_congr; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
  cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => rfl
  | some spqrPair => rcases spqrPair with ⟨_, _⟩; rfl

theorem validAuthEcFg_cons_session {S : Setup} {P : Primitives} {st st' : AuthState S}
    {sid : SessionId S} {sessEntry : AuthInitiatorEntry S}
    (hV : ValidAuthEcFg S P st) (hSend : IsSendSessionId S sid)
    (hFresh : st.usedSendSessions.contains sid = false) (hSid : sessEntry.sid = sid)
    (hP : st'.principals = st.principals) (hS : st'.spkBundles = st.spkBundles)
    (hO : st'.opkEntries = st.opkEntries) (hSess : st'.sessions = sessEntry :: st.sessions)
    (hUsed : st'.usedSendSessions = sid :: st.usedSendSessions) :
    ValidAuthEcFg S P st' := by
  rcases hV with ⟨hVP, hVS, hVO, hVSess, hUsed1⟩
  have hFresh' : ((sessPksAuth S P st).map Prod.fst).any (fun s => s == sid) = false := by
    rw [← hUsed1]; revert hFresh; simp; rintro h x hx rfl; exact h hx
  have hCons := (validSessionIds_cons S sid ((sessPksAuth S P st).map Prod.fst) hSend hVSess hFresh').1
  refine ⟨by rw [hP]; exact hVP, by rw [hS]; exact hVS, by rw [hO]; exact hVO, ?_, ?_⟩
  · unfold sessPksAuth; rw [hSess, List.map_cons, List.map_cons, hSid]; exact hCons
  · unfold sessPksAuth; rw [hUsed, hSess, List.map_cons, List.map_cons, hSid, hUsed1]; rfl

/-! ## Unified `useDh1`-parameterized step coupling (`DH3` and `DH1`) -/

private def deadAuth {S : Setup} (useDh1 : Bool) (P : Primitives) (tIdx bIdx : ℕ) (V : Bytes)
    (hst : AuthFgCutoffState S) : Bool :=
  if useDh1 then deadAuthDh1 tIdx hst else deadAuthDh3 P tIdx bIdx V hst

private def slotReps (useDh1 : Bool) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) : FgSlotReps P :=
  if useDh1 then FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  else FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk

private def FgAuthSimInv (useDh1 : Bool) (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (tIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuthSimState S) : Prop :=
  FgAuthBaseRel useDh1 tIdx bIdx st.base hst.base ∧
  st.respRecs = hst.respRecs ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel (slotReps useDh1 P hP uSk vSk huSk hvSk) b.q_total st.fgL st.rawRoCache
    hst.base.roCache ∧
  FgRootCacheRel P vSk b.q_total st.fgRootL hst.base.rootRoCache ∧
  st.fgL.length + rem ≤ b.q_total ∧
  st.fgRootL.length + rem ≤ b.q_total ∧
  hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidAuthEcFg S P hst.base ∧
  (useDh1 = false → spkTargetIsVAuth bIdx (P.x25519Base vSk) hst = true) ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
    (useDh1 = true → (kv.1 == tIdx) = true → kv.2.secIKA0 = uSk)) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ s ∈ hst.base.sessions, s.ekASk.length = 32 ∧ s.ephASk.length = 32 ∧
    (useDh1 = false → (initSessionSlotIdx s.sid == tIdx) = true → s.ekASk = uSk))

private theorem deadAuth_eq_of_fields {S : Setup} (useDh1 : Bool) (P : Primitives) (tIdx bIdx : ℕ)
    (V : Bytes) {hst1 hst2 : AuthFgCutoffState S}
    (hP : hst2.base.principals = hst1.base.principals)
    (hS : hst2.base.spkBundles = hst1.base.spkBundles)
    (hU : hst2.base.usedSendSessions = hst1.base.usedSendSessions)
    (hSe : hst2.base.sessions = hst1.base.sessions) :
    deadAuth useDh1 P tIdx bIdx V hst2 = deadAuth useDh1 P tIdx bIdx V hst1 := by
  cases useDh1
  · exact deadAuthDh3_eq_of_spk_sess P tIdx bIdx V hS hU hSe
  · exact deadAuthDh1_eq_of_principals tIdx hP

private def erasePrinOpt (useDh1 : Bool) (tIdx idx : ℕ) (e : PrincipalEntry) : PrincipalEntry :=
  if useDh1 then erasePrincipalEntryFg tIdx idx e else e

private theorem erasePrinOpt_ikAPk (useDh1 : Bool) (tIdx idx : ℕ) (e : PrincipalEntry) :
    (erasePrinOpt useDh1 tIdx idx e).ikAPk = e.ikAPk := by
  cases useDh1 <;> simp [erasePrinOpt]

private theorem erasePrinOpt_secIKAsign (useDh1 : Bool) (tIdx idx : ℕ) (e : PrincipalEntry) :
    (erasePrinOpt useDh1 tIdx idx e).secIKAsign = e.secIKAsign := by
  cases useDh1 <;> simp [erasePrinOpt]

private theorem erasePrinOpt_corrupted (useDh1 : Bool) (tIdx idx : ℕ) (e : PrincipalEntry) :
    (erasePrinOpt useDh1 tIdx idx e).corrupted = e.corrupted := by
  cases useDh1 <;> simp [erasePrinOpt]

private theorem find?_idx_erasePrincipalsOptFg (useDh1 : Bool) (tIdx u : ℕ)
    (ps : List (Nat × PrincipalEntry)) :
    (erasePrincipalsOptFg useDh1 tIdx ps).find? (fun (idx, _) => idx == u) =
      (ps.find? (fun (idx, _) => idx == u)).map (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
  cases useDh1
  · simp only [erasePrincipalsOptFg, erasePrinOpt, Bool.false_eq_true, ↓reduceIte]
    cases ps.find? (fun (idx, _) => idx == u) <;> rfl
  · exact find?_idx_erasePrincipalsFg tIdx u ps

private theorem any_idx_erasePrincipalsOptFg (useDh1 : Bool) (tIdx u : ℕ)
    (ps : List (Nat × PrincipalEntry)) :
    (erasePrincipalsOptFg useDh1 tIdx ps).any (fun (idx, _) => idx == u) =
      ps.any (fun (idx, _) => idx == u) := by
  cases useDh1
  · rfl
  · exact any_idx_erasePrincipalsFg tIdx u ps

private theorem take_erasePrincipalsOptFg (S : Setup) (useDh1 : Bool) (tIdx : ℕ)
    (ps : List (Nat × PrincipalEntry)) (hLen : ps.length ≤ S.N_dh) :
    (erasePrincipalsOptFg useDh1 tIdx ps).take S.N_dh = erasePrincipalsOptFg useDh1 tIdx ps := by
  cases useDh1
  · exact List.take_of_length_le hLen
  · exact List.take_of_length_le (by simpa [erasePrincipalsOptFg, erasePrincipalsFg] using hLen)

private theorem findHonestPrincipal_erasePrincipalsOptFg (P : Primitives) (useDh1 : Bool) (tIdx : ℕ)
    (ps : List (Nat × PrincipalEntry)) (pk : Bytes) :
    findHonestPrincipal P (erasePrincipalsOptFg useDh1 tIdx ps) pk =
      (findHonestPrincipal P ps pk).map (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
  cases useDh1
  · simp only [erasePrincipalsOptFg, erasePrinOpt, Bool.false_eq_true, ↓reduceIte]
    cases findHonestPrincipal P ps pk <;> rfl
  · exact findHonestPrincipal_erasePrincipalsFg P tIdx ps pk

private theorem resolveSigPk_erasePrincipalsOptFg (P : Primitives) (useDh1 : Bool) (tIdx : ℕ)
    (ps : List (Nat × PrincipalEntry)) (pk : Bytes) :
    resolveSigPk P (erasePrincipalsOptFg useDh1 tIdx ps) pk = resolveSigPk P ps pk := by
  cases useDh1
  · rfl
  · exact resolveSigPk_erasePrincipalsFg P tIdx ps pk

private theorem koskSenderOkTake_erasePrincipalsOptFg (S : Setup) (P : Primitives) (useDh1 : Bool)
    (tIdx : ℕ) (ps : List (Nat × PrincipalEntry)) (advPows advKeys : List (Bytes × Bytes))
    (ikAPk : Bytes) (hLen : ps.length ≤ S.N_dh)
    (hAdv : advPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskSenderOkTake S P (erasePrincipalsOptFg useDh1 tIdx ps) advPows ikAPk =
      koskSenderOk P ps advKeys ikAPk := by
  cases useDh1
  · exact koskSenderOkTake_eq_koskSenderOk S P ps advPows advKeys ikAPk hLen hAdv
  · exact koskSenderOkTake_erasePrincipalsFg_eq S P tIdx ps advPows advKeys ikAPk hLen hAdv

private theorem koskBundleOkTake_erasePrincipalsOptFg (S : Setup) (P : Primitives) (useDh1 : Bool)
    (tIdx bIdx : ℕ) (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advPows advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (hP : ps.length ≤ S.N_dh) (hS : spks.length ≤ S.N_dh)
    (hO : opks.length ≤ S.N_dh) (hAdv : advPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskBundleOkTake S P (erasePrincipalsOptFg useDh1 tIdx ps) (eraseSpkBundlesFg S bIdx spks)
      opks advPows bundle = koskBundleOk P ps spks opks advKeys bundle := by
  cases useDh1
  · exact koskBundleOkTake_eraseSpk_eq S P bIdx ps spks opks advPows advKeys bundle hP hS hO hAdv
  · exact koskBundleOkTake_erasePrin_eraseSpk_eq S P tIdx bIdx ps spks opks advPows advKeys bundle
      hP hS hO hAdv

private theorem fgAuth_unchanged {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {useDh1 : Bool} {tIdx bIdx rem : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32}
    {hst : AuthFgCutoffState S} {st : FgAuthSimState S}
    (hDead : deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (r : AuthResponse) (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true}) :
    𝒟[k1 (r, hst)] {true} ≤ 𝒟[k2 (r, st)] {true} := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact hCont r hst st hDead ⟨h1, h2, h3, h4, h5, by omega, by omega, by omega, h9, h10, h11, h12,
    h13, h14⟩

private theorem fgAuth_unchanged_resp {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {useDh1 : Bool} {tIdx bIdx rem : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32}
    {hst : AuthFgCutoffState S} {st : FgAuthSimState S} (rRec : AuthRespRecord)
    (hDead : deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (r : AuthResponse) (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true}) :
    𝒟[k1 (r, { hst with respRecs := rRec :: hst.respRecs })] {true} ≤
      𝒟[k2 (r, { st with respRecs := rRec :: st.respRecs })] {true} := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact hCont r _ _ (by rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
    ⟨h1, by dsimp; rw [h2], h3, h4, h5, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      h9, h10, h11, h12, h13, h14⟩

private theorem fgAuth_recvNoneInv {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {useDh1 : Bool} {tIdx bIdx rem : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32}
    {hst : AuthFgCutoffState S} {st : FgAuthSimState S}
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    {roCache' : List (Bytes × DRKey)} {rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    {fgL' : List FgPatchEntry} {fgRootL' : List FgRootEntry} (rRec : AuthRespRecord)
    (hC' : FgCacheRel (slotReps useDh1 P hP uSk vSk huSk hvSk) b.q_total fgL' st.rawRoCache roCache')
    (hR' : FgRootCacheRel P vSk b.q_total fgRootL' rootRoCache')
    (hFL' : fgL'.length ≤ st.fgL.length + 1) (hRL' : fgRootL'.length ≤ st.fgRootL.length + 1) :
    FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem
      { hst with
        base := { hst.base with roCache := roCache', rootRoCache := rootRoCache' },
        respRecs := rRec :: hst.respRecs }
      { st with respRecs := rRec :: st.respRecs, fgL := fgL', fgRootL := fgRootL' } := by
  rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, _, _, hFgLen, hRootLen, hAdvLen,
    hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  exact ⟨⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq, hBaseRel.opkEntries_eq,
    hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
    hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
    by dsimp; rw [hRespEq], hAdvEq, hC', hR', by dsimp; omega, by dsimp; omega,
    by dsimp; omega, validAuthEcFg_of_fields_eq hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩

private theorem fgAuth_recvPos {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (useDh1 : Bool) {tIdx bIdx : ℕ} {uSk vSk : Bytes} (huSk : uSk.length = 32)
    (hvSk : vSk.length = 32) {hst : AuthFgCutoffState S} {st : FgAuthSimState S}
    (hAdv : FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys)
    (hPrins : ∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧
      kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
      (useDh1 = true → (kv.1 == tIdx) = true → kv.2.secIKA0 = uSk))
    (hSpks : ∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧
      kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk))
    {k0 : ℕ} {kEntry : PrincipalEntry} (hkMem : (k0, kEntry) ∈ hst.base.principals)
    {kb0 : ℕ × ℕ} {bEntry : SpkBundleEntry} (hbMem : (kb0, bEntry) ∈ hst.base.spkBundles)
    {msg : PreKeyMsg}
    (hKosk : (!koskSenderOk P hst.base.principals hst.base.advKeys msg.hdr.ikAPk) ≠ true)
    (hEkOnCurve : onCurveKeyLocal P msg.hdr.ekAPk) (hEphOnCurve : onCurveKeyLocal P msg.ephAPk)
    {pos4? : Option FgPoS} {dh4? : Option Bytes}
    (hPos4 : match pos4?, dh4? with
      | none, none => True
      | some p4, some d4 =>
        ∃ oSk, oSk.length = 32 ∧
          p4 = computeTwoSideOrPairPosPure P [] oSk msg.hdr.ekAPk (P.x25519Base oSk) ∧
          d4 = P.x25519 oSk msg.hdr.ekAPk
      | _, _ => False)
    {ss : Bytes} (hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt = some ss) :
    FgTupleRel (slotReps useDh1 P hP uSk vSk huSk hvSk)
      (computeTwoSideOrPairPosPure P [] (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ikAPk bEntry.spkPk)
      (computeTwoSideOrPairPosPure P [] (erasePrinOpt useDh1 tIdx k0 kEntry).secIKA0 msg.hdr.ekAPk kEntry.ikAPk)
      (computeTwoSideOrPairPosPure P [] (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ekAPk bEntry.spkPk)
      pos4? (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
      (P.x25519 bEntry.spkSk msg.hdr.ekAPk) dh4? ss ∧
    FgRootPosRep P vSk (computeTwoSideOrPairPosPure P []
        (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.ephAPk bEntry.spkPk)
      (P.x25519 bEntry.spkSk msg.ephAPk) := by
  have hk := hPrins (k0, kEntry) hkMem
  have hb := hSpks (kb0, bEntry) hbMem
  have hIkOnCurve := onCurveKeyLocal_of_koskSenderOk P hst.base.principals hst.base.advKeys
    msg.hdr.ikAPk (fun kv hkv => ⟨(hPrins kv hkv).1, (hPrins kv hkv).2.1⟩) hAdv.2.2 hKosk
  have h1 := computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry
    msg.hdr.ikAPk hb hIkOnCurve
  have h3 := computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry
    msg.hdr.ekAPk hb hEkOnCurve
  have hR := fgRootPosRep_of_fgPosRightRep (computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep
    P hP S bIdx vSk kb0 bEntry msg.ephAPk hb hEphOnCurve)
  have hSs := hP.toWellFormedPrimitivesδ.kemDecaps_len _ _ _ hDec
  cases useDh1 with
  | false =>
    simp only [slotReps, erasePrinOpt, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨h1, ?_, h3, ?_, hSs⟩, hR⟩
    · rw [computeTwoSideOrPairPosPure_nil_right_len32 P kEntry.secIKA0 msg.hdr.ekAPk kEntry.ikAPk hk.1]
      exact (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk).sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _)
    · cases pos4? <;> cases dh4? <;> try exact hPos4
      rcases hPos4 with ⟨oSk, hLen, rfl, rfl⟩
      simp only [FgSlotReps.ofDh3, FgOptLeftRep]
      rw [computeTwoSideOrPairPosPure_nil_right_len32 P oSk msg.hdr.ekAPk _ hLen]
      exact ⟨hP.toWellFormedPrimitivesδ.x25519_len _ _, Or.inl rfl⟩
  | true =>
    simp only [slotReps, erasePrinOpt, ↓reduceIte]
    refine ⟨⟨h1, computeTwoSideOrPairPosPure_erasePrin_fgPosRightRep P hP tIdx uSk k0 kEntry
      msg.hdr.ekAPk ⟨hk.1, hk.2.1, hk.2.2 rfl⟩ hEkOnCurve, h3, ?_, hSs⟩, hR⟩
    cases pos4? <;> cases dh4? <;> try exact hPos4
    rcases hPos4 with ⟨oSk, hLen, rfl, rfl⟩
    simp only [FgSlotReps.ofDh1, FgOptRightRep]
    rw [computeTwoSideOrPairPosPure_nil_right_len32 P oSk msg.hdr.ekAPk _ hLen]
    exact ⟨hP.toWellFormedPrimitivesδ.x25519_len _ _, Or.inl rfl⟩

private theorem fgAuthStepCoupling_gen_recvNoOPK (useDh1 : Bool) (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (tIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (msg : PreKeyMsg) (rem : ℕ) (hst : AuthFgCutoffState S)
    (st : FgAuthSimState S) (hDead : deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true}) :
    𝒟[(pqxdhAuthFgPreImpl useDh1 tIdx bIdx (some uSk) (some vSk) S P (.recvNoOPK k j l msg)).run hst
      >>= k1] {true} ≤
    𝒟[fgAuthStepPure P P.isValidDhTriple useDh1 tIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) (.recvNoOPK k j l msg) st >>= k2] {true} := by
  have hInv0 := hInv
  rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache, hFgLen, hRootLen, hAdvLen,
    hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  have hLengths := validAuthEc_lengths_le_fg S P hst.base hValidEc
  have hPrinEq : st.base.principals = erasePrincipalsOptFg useDh1 tIdx hst.base.principals :=
    hBaseRel.principals_eq
  have hPrinFind : st.base.principals.find? (fun (idx, _) => idx == k.val) =
      (hst.base.principals.find? (fun (idx, _) => idx == k.val)).map
        (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
    rw [hPrinEq]; exact find?_idx_erasePrincipalsOptFg useDh1 tIdx k.val hst.base.principals
  have hSpkFind : st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) =
      (hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map
        (fun (idx, b) => (idx, eraseSpkBundleEntryFg S bIdx idx b)) := by
    rw [hBaseRel.spkBundles_eq]; exact find?_idx_eraseSpkBundlesFg S bIdx (k.val, j.val) hst.base.spkBundles
  have hUsedEq : st.base.usedRecvNoOPK = hst.base.usedRecvNoOPK := hBaseRel.usedRecvNoOPK_eq
  have hKybEq : st.base.seenKyberBaseKeys = hst.base.seenKyberBaseKeys := hBaseRel.usedKyberTriples_eq
  have hTakePrin := take_erasePrincipalsOptFg S useDh1 tIdx hst.base.principals hLengths.1
  have hKoskEq : koskSenderOkTake S P st.base.principals st.advKeyPows msg.hdr.ikAPk =
      koskSenderOk P hst.base.principals hst.base.advKeys msg.hdr.ikAPk := by
    rw [hPrinEq]
    exact koskSenderOkTake_erasePrincipalsOptFg S P useDh1 tIdx hst.base.principals st.advKeyPows
      hst.base.advKeys msg.hdr.ikAPk hLengths.1 hAdvEq.2.1
  let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  have hUnchResp := fgAuth_unchanged_resp rRec hDead hInv0 .noneResp k1 k2 hCont
  unfold pqxdhAuthFgPreImpl pqxdhAuthFgImpl liftAuthFgHybrid pqxdhAuthHybridKoskImpl mkG3Hybrid
    fgAuthStepPure fgRunRecvNoOPKAuthPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT_run_mk, StateT.run_bind,
    StateT.run_get, hPrinFind, hSpkFind, hUsedEq, hKybEq, hKoskEq, bind_assoc, pure_bind]
  by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 &&
    msg.ephAPk.length == 32)) = true
  · simp only [hHdr, ↓reduceIte, StateT.run_pure, pure_bind]
    cases msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32
    · exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
    · exact hUnchResp
  have hHdrF := Bool.eq_false_iff.mpr hHdr
  rcases hdr_lengths_of_guard_false hHdrF with ⟨hIkLen, hEkLen, _⟩
  simp only [hHdrF, Bool.false_eq_true, ↓reduceIte]
  simp only [hIkLen, hEkLen, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  by_cases hUsed : hst.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · simp only [hUsed, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
  have hUsedF := Bool.eq_false_iff.mpr hUsed
  simp only [hUsedF, Bool.false_eq_true, ↓reduceIte]
  by_cases hKosk : (!koskSenderOk P hst.base.principals hst.base.advKeys msg.hdr.ikAPk) = true
  · simp only [hKosk, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
  have hKoskF := Bool.eq_false_iff.mpr hKosk
  simp only [hKoskF, Bool.false_eq_true, ↓reduceIte]
  cases hFK : hst.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnchResp
  | some pk =>
    rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
    cases hFB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnchResp
    | some pb =>
      rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]; simp only [eraseSpkBundleEntryFg_pqspkSk]
      by_cases hRep : (!(checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
        msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 || !P.isCanonical msg.hdr.ekAPk ||
        !P.isCanonical msg.ephAPk) = true
      · simp only [hRep, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
      have hRepF := Bool.eq_false_iff.mpr hRep
      rcases canon_ek_eph_of_guard_false hRepF with ⟨hEkOnCurve, hEphOnCurve⟩
      simp only [hRepF, Bool.false_eq_true, ↓reduceIte]
      cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none => simp only [StateT.run_pure, pure_bind]; exact hUnchResp
      | some ss =>
        rcases fgAuth_recvPos hP useDh1 huSk hvSk hAdvEq hPrins hSpks
          (List.mem_of_find?_eq_some hFK) (List.mem_of_find?_eq_some hFB) hKosk hEkOnCurve
          hEphOnCurve (pos4? := none) (dh4? := none) trivial hDec with ⟨hTup, hPosR⟩
        unfold fgFinishRecvAuthPure fgFinishRecvStep2AuthPure
        simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
          evalAuthHybridRecvSchedule_g3_true, erasePrinOpt_ikAPk, eraseSpkBundleEntryFg_spkPk,
          hPrinEq, hTakePrin, findHonestPrincipal_erasePrincipalsOptFg, bind_assoc, pure_bind]
        refine couple_fgPatch_and_fgRootPatch P hP (slotReps useDh1 P hP uSk vSk huSk hvSk) hvSk
          hCache hRootCache (by omega) (by omega) hTup hPosR _ _
          (fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL' => ?_)
        dsimp only
        have hNone := hCont .noneResp _ _
          (by rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
          (fgAuth_recvNoneInv hInv0 rRec hC' hR' hFL' hRL')
        cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => simp only [StateT.run_pure, pure_bind]; exact hNone
        | some spqr =>
          rcases spqr with ⟨_, spqrSalt?⟩; dsimp only
          cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none => simp only [StateT.run_pure, pure_bind]; exact hNone
          | some pt =>
            dsimp only; simp only [pure_bind]
            have hAcc (r : AuthResponse) (sentNo : List SentNoOPKEvent) (recvdNo : List RecvdNoOPKEvent) :
                𝒟[k1 (r, { hst with
                  base := { hst.base with
                    usedRecvNoOPK := (k.val, j.val, l.val) :: hst.base.usedRecvNoOPK,
                    seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
                      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2,
                    sentNoOPKEvents := sentNo, recvdNoOPKEvents := recvdNo,
                    roCache := roCache', rootRoCache := rootRoCache' },
                  respRecs := rRec :: hst.respRecs })] {true} ≤
                𝒟[k2 (r, { st with
                  base := { st.base with
                    principals := erasePrincipalsOptFg useDh1 tIdx hst.base.principals,
                    usedRecvNoOPK := (k.val, j.val, l.val) :: st.base.usedRecvNoOPK,
                    seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
                      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 },
                  respRecs := rRec :: st.respRecs, fgL := fgL', fgRootL := fgRootL' })] {true} :=
              hCont r _ _ (by rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
                ⟨⟨hBaseRel.secb_eq, rfl, hBaseRel.spkBundles_eq, hBaseRel.opkEntries_eq,
                  hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
                  by dsimp; rw [hUsedEq], rfl⟩,
                 by dsimp; rw [hRespEq], hAdvEq, hC', hR', by dsimp; omega, by dsimp; omega,
                 by dsimp; omega, validAuthEcFg_of_fields_eq hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
            cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
            | some sp =>
              rcases sp with ⟨_, se⟩; dsimp only [Option.map]
              cases se.corrupted
              · simp only [Bool.not_false, ↓reduceIte, Bool.or_false, StateT.run_bind, StateT.run_set,
                  StateT.run_pure, pure_bind]
                exact hAcc .recvHonestResp _ _
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                  StateT.run_set, StateT.run_pure, pure_bind]
                exact hAcc .recvHonestResp _ _
            | none =>
              dsimp only [Option.map]
              simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              exact hAcc (.recvUnfreshResp drKey rk1 (P.chainKdfNext ck1_0) pt) _ _

private theorem fgAuthStepCoupling_gen_recvOPK (useDh1 : Bool) (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (tIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (msg : PreKeyMsg) (rem : ℕ) (hst : AuthFgCutoffState S)
    (st : FgAuthSimState S) (hDead : deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true}) :
    𝒟[(pqxdhAuthFgPreImpl useDh1 tIdx bIdx (some uSk) (some vSk) S P (.recvOPK k j o msg)).run hst
      >>= k1] {true} ≤
    𝒟[fgAuthStepPure P P.isValidDhTriple useDh1 tIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) (.recvOPK k j o msg) st >>= k2] {true} := by
  have hInv0 := hInv
  rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, _, _, hFgLen, hRootLen, hAdvLen,
    hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  have hLengths := validAuthEc_lengths_le_fg S P hst.base hValidEc
  have hPrinFind : st.base.principals.find? (fun (idx, _) => idx == k.val) =
      (hst.base.principals.find? (fun (idx, _) => idx == k.val)).map
        (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
    rw [hBaseRel.principals_eq]; exact find?_idx_erasePrincipalsOptFg useDh1 tIdx k.val hst.base.principals
  have hSpkFind : st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) =
      (hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map
        (fun (idx, b) => (idx, eraseSpkBundleEntryFg S bIdx idx b)) := by
    rw [hBaseRel.spkBundles_eq]; exact find?_idx_eraseSpkBundlesFg S bIdx (k.val, j.val) hst.base.spkBundles
  have hOpkEq : st.base.opkEntries = hst.base.opkEntries := hBaseRel.opkEntries_eq
  have hUsedEq : st.base.usedRecvOPK = hst.base.usedRecvOPK := hBaseRel.usedRecvOPK_eq
  have hKybEq : st.base.seenKyberBaseKeys = hst.base.seenKyberBaseKeys := hBaseRel.usedKyberTriples_eq
  have hKoskEq : koskSenderOkTake S P st.base.principals st.advKeyPows msg.hdr.ikAPk =
      koskSenderOk P hst.base.principals hst.base.advKeys msg.hdr.ikAPk := by
    rw [hBaseRel.principals_eq]
    exact koskSenderOkTake_erasePrincipalsOptFg S P useDh1 tIdx hst.base.principals st.advKeyPows
      hst.base.advKeys msg.hdr.ikAPk hLengths.1 hAdvEq.2.1
  let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  have hUnchResp := fgAuth_unchanged_resp rRec hDead hInv0 .noneResp k1 k2 hCont
  unfold pqxdhAuthFgPreImpl pqxdhAuthFgImpl liftAuthFgHybrid pqxdhAuthHybridKoskImpl mkG3Hybrid
    fgAuthStepPure fgRunRecvOPKAuthPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT_run_mk, StateT.run_bind,
    StateT.run_get, hPrinFind, hSpkFind, hOpkEq, hUsedEq, hKybEq, hKoskEq, bind_assoc, pure_bind]
  by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
    msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
    msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [hHdr, ↓reduceIte, StateT.run_pure, pure_bind]
    cases msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32
    · exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
    · exact hUnchResp
  have hHdrF := Bool.eq_false_iff.mpr hHdr
  rcases hdr_lengths_of_guard_false hHdrF with ⟨hIkLen, hEkLen, _⟩
  simp only [hHdrF, Bool.false_eq_true, ↓reduceIte]
  simp only [hIkLen, hEkLen, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  by_cases hUsed : hst.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · simp only [hUsed, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
  have hUsedF := Bool.eq_false_iff.mpr hUsed
  simp only [hUsedF, Bool.false_eq_true, ↓reduceIte]
  by_cases hKosk : (!koskSenderOk P hst.base.principals hst.base.advKeys msg.hdr.ikAPk) = true
  · simp only [hKosk, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
  have hKoskF := Bool.eq_false_iff.mpr hKosk
  simp only [hKoskF, Bool.false_eq_true, ↓reduceIte]
  cases hFK : hst.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnchResp
  | some pk =>
    rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
    cases hFB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnchResp
    | some pb =>
      rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]
      cases hFO : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => simp only [StateT.run_pure, pure_bind]; exact hUnchResp
      | some po =>
        rcases po with ⟨ko0, oEntry⟩; dsimp only
        rcases hOpks (ko0, oEntry) (List.mem_of_find?_eq_some hFO) with ⟨hoSkLen, hoPk⟩
        by_cases hCons : oEntry.consumed = true
        · simp only [hCons, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
        have hConsF := Bool.eq_false_iff.mpr hCons
        simp only [hConsF, Bool.false_eq_true, ↓reduceIte, eraseSpkBundleEntryFg_pqspkSk]
        by_cases hRep : (!(checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
          msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 || !P.isCanonical msg.hdr.ekAPk ||
          !P.isCanonical msg.ephAPk) = true
        · simp only [hRep, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnchResp
        have hRepF := Bool.eq_false_iff.mpr hRep
        rcases canon_ek_eph_of_guard_false hRepF with ⟨hEkOnCurve, hEphOnCurve⟩
        simp only [hRepF, Bool.false_eq_true, ↓reduceIte]
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => simp only [StateT.run_pure, pure_bind]; exact hUnchResp
        | some ss =>
          let opks' := hst.base.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
          have hValidOpk' :=
            (validOpkEntries_map_consumed S P (k.val, j.val, o.val) hst.base.opkEntries hValidEc.2.2.1).1
          have hOpks' : ∀ kv ∈ opks', kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk := by
            intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
            by_cases hIdx : idx == (k.val, j.val, o.val) <;>
              simp only [hIdx, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact hOpks (idx, e) heMem)
          have hTakePrin := take_erasePrincipalsOptFg S useDh1 tIdx hst.base.principals hLengths.1
          rcases fgAuth_recvPos hP useDh1 huSk hvSk hAdvEq hPrins hSpks
            (List.mem_of_find?_eq_some hFK) (List.mem_of_find?_eq_some hFB) hKosk hEkOnCurve
            hEphOnCurve
            (pos4? := some (computeTwoSideOrPairPosPure P [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk))
            (dh4? := some (P.x25519 oEntry.opkSk msg.hdr.ekAPk))
            ⟨oEntry.opkSk, hoSkLen, by rw [← hoPk], rfl⟩ hDec with ⟨hTup, hPosR⟩
          unfold fgFinishRecvAuthPure fgFinishRecvStep2AuthPure
          simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
            evalAuthHybridRecvSchedule_g3_true, erasePrinOpt_ikAPk, eraseSpkBundleEntryFg_spkPk,
            hBaseRel.principals_eq, hTakePrin, findHonestPrincipal_erasePrincipalsOptFg, bind_assoc,
            pure_bind]
          refine couple_fgPatch_and_fgRootPatch P hP (slotReps useDh1 P hP uSk vSk huSk hvSk) hvSk
            hInv0.2.2.2.1 hInv0.2.2.2.2.1 (by omega) (by omega) hTup hPosR _ _
            (fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL' => ?_)
          dsimp only
          have hNone := hCont .noneResp _ _
            (by rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
            (fgAuth_recvNoneInv hInv0 rRec hC' hR' hFL' hRL')
          cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none => simp only [StateT.run_pure, pure_bind]; exact hNone
          | some spqr =>
            rcases spqr with ⟨_, spqrSalt?⟩; dsimp only
            cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
              (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
            | none => simp only [StateT.run_pure, pure_bind]; exact hNone
            | some pt =>
              dsimp only; simp only [pure_bind]
              have hAcc (r : AuthResponse) (sentO : List SentOPKEvent) (recvdO : List RecvdOPKEvent) :
                  𝒟[k1 (r, { hst with
                    base := { hst.base with
                      opkEntries := opks',
                      usedRecvOPK := (k.val, j.val, o.val) :: hst.base.usedRecvOPK,
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
                        msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2,
                      sentOPKEvents := sentO, recvdOPKEvents := recvdO,
                      roCache := roCache', rootRoCache := rootRoCache' },
                    respRecs := rRec :: hst.respRecs })] {true} ≤
                  𝒟[k2 (r, { st with
                    base := { st.base with
                      principals := erasePrincipalsOptFg useDh1 tIdx hst.base.principals,
                      opkEntries := opks',
                      usedRecvOPK := (k.val, j.val, o.val) :: st.base.usedRecvOPK,
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val
                        msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 },
                    respRecs := rRec :: st.respRecs, fgL := fgL', fgRootL := fgRootL' })] {true} :=
                hCont r _ _ (by rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
                  ⟨⟨hBaseRel.secb_eq, rfl, hBaseRel.spkBundles_eq, rfl,
                    hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, by dsimp; rw [hUsedEq],
                    hBaseRel.usedRecvNoOPK_eq, rfl⟩,
                   by dsimp; rw [hRespEq], hAdvEq, hC', hR', by dsimp; omega, by dsimp; omega,
                   by dsimp; omega, ⟨hValidEc.1, hValidEc.2.1, hValidOpk', hValidEc.2.2.2⟩,
                   hSpkV, hPrins, hSpks, hOpks', hSess⟩
              cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
              | some sp =>
                rcases sp with ⟨_, se⟩; dsimp only [Option.map]
                cases se.corrupted
                · simp only [Bool.not_false, ↓reduceIte, Bool.or_false, StateT.run_bind, StateT.run_set,
                    StateT.run_pure, pure_bind]
                  exact hAcc .recvHonestResp _ _
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                    StateT.run_set, StateT.run_pure, pure_bind]
                  exact hAcc .recvHonestResp _ _
              | none =>
                dsimp only [Option.map]
                simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                exact hAcc (.recvUnfreshResp drKey rk1 (P.chainKdfNext ck1_0) pt) _ _

private theorem fgAuthStepCoupling_gen_send (useDh1 : Bool) (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (tIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (sid : SessionId S)
    (hSend : IsSendSessionId S sid) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDead : deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(liftAuthFgHybrid (fgPreAuthSendHybrid .g3 true useDh1 tIdx (some uSk) S P sid u bundle
      m0 m1)).run hst >>= k1] {true} ≤
    𝒟[fgRunSendAuthPure P P.isValidDhTriple useDh1 tIdx S b.q_total
        (P.x25519Base uSk) sid u bundle m0 m1 st >>= k2] {true} := by
  have hInv0 := hInv
  rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache, hFgLen, hRootLen, hAdvLen,
    hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  have hLengths := validAuthEc_lengths_le_fg S P hst.base hValidEc
  have hSecbEq : st.base.secb = hst.base.secb := hBaseRel.secb_eq
  have hPrinEq : st.base.principals = erasePrincipalsOptFg useDh1 tIdx hst.base.principals :=
    hBaseRel.principals_eq
  have hPrinFind : st.base.principals.find? (fun (idx, _) => idx == u.val) =
      (hst.base.principals.find? (fun (idx, _) => idx == u.val)).map
        (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
    rw [hPrinEq]; exact find?_idx_erasePrincipalsOptFg useDh1 tIdx u.val hst.base.principals
  have hSpkEq : st.base.spkBundles = eraseSpkBundlesFg S bIdx hst.base.spkBundles :=
    hBaseRel.spkBundles_eq
  have hOpkEq : st.base.opkEntries = hst.base.opkEntries := hBaseRel.opkEntries_eq
  have hUsedEq : st.base.usedSendSessions = hst.base.usedSendSessions := hBaseRel.usedSendSessions_eq
  have hTakePrin := take_erasePrincipalsOptFg S useDh1 tIdx hst.base.principals hLengths.1
  have hKoskEq := koskBundleOkTake_erasePrincipalsOptFg S P useDh1 tIdx bIdx hst.base.principals
    hst.base.spkBundles hst.base.opkEntries st.advKeyPows hst.base.advKeys bundle
    hLengths.1 hLengths.2.1 hLengths.2.2.1 hAdvEq.2.1
  have hUnch := fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  by_cases hLen : (m0.length != m1.length) = true
  · unfold liftAuthFgHybrid fgPreAuthSendHybrid fgRunSendAuthPure mkG3Hybrid
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hLen, ↓reduceIte, StateT.run_pure,
      pure_bind]; exact hUnch
  have hLenF := Bool.eq_false_iff.mpr hLen
  by_cases hUsed : hst.base.usedSendSessions.contains sid = true
  · unfold liftAuthFgHybrid fgPreAuthSendHybrid fgRunSendAuthPure mkG3Hybrid
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hLenF, hUsedEq, hUsed,
      Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
  have hUsedF := Bool.eq_false_iff.mpr hUsed
  cases hFU : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none =>
    unfold liftAuthFgHybrid fgPreAuthSendHybrid fgRunSendAuthPure mkG3Hybrid
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hLenF, hUsedEq, hUsedF, hPrinFind,
      hFU, Option.map_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
    exact hUnch
  | some pu =>
    rcases pu with ⟨u0, uEntry⟩
    rcases hPrins (u0, uEntry) (List.mem_of_find?_eq_some hFU) with ⟨huSkLen, huPk, huTgt⟩
    by_cases hUnf : (!(match findHonestPrincipal P hst.base.principals bundle.ikB with
        | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
    · unfold liftAuthFgHybrid fgPreAuthSendHybrid fgRunSendAuthPure mkG3Hybrid
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hLenF, hUsedEq, hUsedF, hPrinFind,
        hFU, Option.map_some, hPrinEq, hTakePrin, findHonestPrincipal_erasePrincipalsOptFg,
        Bool.false_eq_true, ↓reduceIte, pure_bind]
      cases hFP : findHonestPrincipal P hst.base.principals bundle.ikB with
      | none =>
        simp only [hFP] at hUnf
        simp only [Option.map_none, hUnf, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
      | some fp =>
        rcases fp with ⟨_, pEntry⟩; simp only [hFP] at hUnf
        simp only [Option.map_some, erasePrinOpt_corrupted, hUnf, ↓reduceIte, StateT.run_pure,
          pure_bind]; exact hUnch
    have hUnfF := Bool.eq_false_iff.mpr hUnf
    by_cases hKosk : (!koskBundleOk P hst.base.principals hst.base.spkBundles
      hst.base.opkEntries hst.base.advKeys bundle) = true
    · unfold liftAuthFgHybrid fgPreAuthSendHybrid fgRunSendAuthPure mkG3Hybrid
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hLenF, hUsedEq, hUsedF, hPrinFind,
        hFU, Option.map_some, hPrinEq, hTakePrin, findHonestPrincipal_erasePrincipalsOptFg,
        hSpkEq, hOpkEq, hKoskEq, hKosk, Bool.false_eq_true, ↓reduceIte, pure_bind]
      cases hFP : findHonestPrincipal P hst.base.principals bundle.ikB with
      | none =>
        simp only [hFP] at hUnfF
        simp only [Option.map_none, hUnfF, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
        exact hUnch
      | some fp =>
        rcases fp with ⟨_, pEntry⟩; simp only [hFP] at hUnfF
        simp only [Option.map_some, erasePrinOpt_corrupted, hUnfF, Bool.false_eq_true, ↓reduceIte,
          StateT.run_pure, pure_bind]; exact hUnch
    have hKoskF := Bool.eq_false_iff.mpr hKosk
    have hKoskT : koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries
        hst.base.advKeys bundle = true := by simpa using hKoskF
    have hFreshEq : (match (findHonestPrincipal P hst.base.principals bundle.ikB).map
          (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) with
        | some (_, pEntry) => !pEntry.corrupted | none => false) =
        (match findHonestPrincipal P hst.base.principals bundle.ikB with
        | some (_, pEntry) => !pEntry.corrupted | none => false) := by
      cases findHonestPrincipal P hst.base.principals bundle.ikB with
      | none => rfl
      | some p => rcases p with ⟨_, _⟩; simp [erasePrinOpt_corrupted]
    rw [fgPreAuthSendHybrid_run_eq_afterCoins useDh1 tIdx (some uSk) P sid u bundle m0 m1 hst
      hLenF hUsedF uEntry ⟨u0, hFU⟩ hUnfF hKoskT]
    unfold fgRunSendAuthPure sampleAuthSendCoins
    simp only [hLenF, hUsedEq, hUsedF, hPrinFind, hFU, Option.map_some, hPrinEq, hTakePrin,
      findHonestPrincipal_erasePrincipalsOptFg, hFreshEq, hUnfF, hSpkEq, hOpkEq, hKoskEq, hKoskF,
      hSecbEq, erasePrinOpt_ikAPk, resolveSigPk_erasePrincipalsOptFg, Option.isSome_map,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    let spkSk := lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx hst.base.spkBundles) st.advKeyPows bundle.spkB
    have hSendNoneInv : ∀ roCache' rootRoCache' fgL' fgRootL',
        FgCacheRel (slotReps useDh1 P hP uSk vSk huSk hvSk) b.q_total fgL' st.rawRoCache roCache' →
        FgRootCacheRel P vSk b.q_total fgRootL' rootRoCache' →
        fgL'.length ≤ st.fgL.length + 1 → fgRootL'.length ≤ st.fgRootL.length + 1 →
        FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem
          { hst with base := { hst.base with roCache := roCache', rootRoCache := rootRoCache' } }
          { st with fgL := fgL', fgRootL := fgRootL' } := fun rc rrc fgL' fgRootL' hC' hR' hFL' hRL' =>
      ⟨⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq, hBaseRel.opkEntries_eq,
        hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
        hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩, hRespEq, hAdvEq, hC', hR',
        by dsimp; omega, by dsimp; omega, by dsimp; omega, validAuthEcFg_of_fields_eq hValidEc,
        hSpkV, hPrins, hSpks, hOpks, hSess⟩
    have hSendSomeInv : ∀ (ekASk simEkASk ephASk : Bytes) (hEkL : ekASk.length = 32)
        (hEphL : ephASk.length = 32)
        (hEkTgt : useDh1 = false → (initSessionSlotIdx sid == tIdx) = true → ekASk = uSk)
        (hSimEk : simEkASk = if (!useDh1 && (initSessionSlotIdx sid == tIdx)) then [] else ekASk)
        roCache' rootRoCache' fgL' fgRootL',
        FgCacheRel (slotReps useDh1 P hP uSk vSk huSk hvSk) b.q_total fgL' st.rawRoCache roCache' →
        FgRootCacheRel P vSk b.q_total fgRootL' rootRoCache' →
        fgL'.length ≤ st.fgL.length + 1 → fgRootL'.length ≤ st.fgRootL.length + 1 →
        ∀ (sH1 oH1 pH1 sH2 oH2 pH2 : Bool),
        (sH1, oH1, pH1) = checkBundleProvenanceExact P hst.base.principals hst.base.spkBundles hst.base.opkEntries bundle →
        (sH2, oH2, pH2) = (match (findHonestPrincipal P hst.base.principals bundle.ikB).map
            (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) with
          | none => (false, false, false)
          | some (k, _) => ((eraseSpkBundlesFg S bIdx hst.base.spkBundles).any (fun ((u, _), b) => u == k && b.spkPk == bundle.spkB),
              false, (eraseSpkBundlesFg S bIdx hst.base.spkBundles).any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB))) →
        ∀ (fr ch : Bool) sentO sentN,
        FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem
          { hst with
            base := { hst.base with
              sessions := {
                sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                spkHonest := sH1, opkHonest := oH1, pqspkHonest := pH1,
                ekASk := ekASk, ephASk := ephASk, fresh := fr, challenged := ch } :: hst.base.sessions,
              usedSendSessions := sid :: hst.base.usedSendSessions,
              sentOPKEvents := sentO, sentNoOPKEvents := sentN,
              roCache := roCache', rootRoCache := rootRoCache' } }
          { st with
            base := { st.base with
              secb := hst.base.secb, principals := erasePrincipalsOptFg useDh1 tIdx hst.base.principals,
              spkBundles := eraseSpkBundlesFg S bIdx hst.base.spkBundles, opkEntries := hst.base.opkEntries,
              sessions := {
                sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                spkHonest := sH2, opkHonest := oH2, pqspkHonest := pH2,
                ekASk := simEkASk, ephASk := ephASk, fresh := fr, challenged := ch } :: st.base.sessions,
              usedSendSessions := sid :: hst.base.usedSendSessions },
            fgL := fgL', fgRootL := fgRootL' } := by
      intro ekASk simEkASk ephASk hEkL hEphL hEkTgt hSimEk rc rrc fgL' fgRootL' hC' hR' hFL' hRL'
        sH1 oH1 pH1 sH2 oH2 pH2 hs1 hs2 fr ch sentO sentN
      refine ⟨⟨rfl, rfl, rfl, rfl, ?_, rfl, hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq,
          hBaseRel.usedKyberTriples_eq⟩, hRespEq, hAdvEq, hC', hR', by dsimp; omega, by dsimp; omega,
          by dsimp; omega, validAuthEcFg_cons_session hValidEc hSend hUsedF rfl rfl rfl rfl rfl rfl,
          hSpkV, hPrins, hSpks, hOpks, ?_⟩
      · dsimp only; rw [hBaseRel.sessions_eq, hSimEk]
        have hProv : sH2 = sH1 ∧ oH2 = false ∧ pH2 = pH1 := by
          have h1 := congrArg Prod.fst hs1; have h2 := congrArg (Prod.snd ∘ Prod.snd) hs1
          have g1 := congrArg Prod.fst hs2; have g2 := congrArg (Prod.fst ∘ Prod.snd) hs2
          have g3 := congrArg (Prod.snd ∘ Prod.snd) hs2
          unfold checkBundleProvenanceExact at h1 h2
          cases hFP : findHonestPrincipal P hst.base.principals bundle.ikB <;>
            simp [hFP, eraseSpkBundlesFg] at h1 h2 g1 g2 g3 ⊢ <;> simp_all
        unfold eraseAuthSessionsOptFg eraseAuthSessionEntryOptFg
        cases useDh1
        · by_cases hI : (initSessionSlotIdx sid == tIdx) = true
          · simp [beq_iff_eq.mp hI, hProv]
          · simp [Bool.eq_false_iff.mpr hI, beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hI), hProv]
        · simp [hProv]
      · intro s hs; rcases List.mem_cons.mp hs with rfl | hMem
        · exact ⟨hEkL, hEphL, hEkTgt⟩
        · exact hSess s hMem
    by_cases hTgtEph : (!useDh1 && (initSessionSlotIdx sid == tIdx)) = true
    · rcases Bool.and_eq_true_iff.mp hTgtEph with ⟨hUseF0, hTgt⟩
      have hUseF : useDh1 = false := by cases useDh1; rfl; cases hUseF0
      subst hUseF
      simp only [Bool.not_false, Bool.true_and, hTgt, ↓reduceIte, pure_bind,
        evalDist_sampleScalar32_const]
      refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ (fun kemCoins _ => ?_)
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun ephASk hEph => ?_)
      have hEphLen := length_of_mem_support_sampleScalar32 hEph
      refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ (fun spqrCoins _ => ?_)
      unfold fgPreAuthSendAfterCoins; dsimp only
      by_cases hSig : (!(P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig && P.sigVerify (resolveSigPk P
        hst.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [hSig, ↓reduceIte, pure_bind]; exact hUnch
      simp only [hSig, Bool.false_eq_true, ↓reduceIte]
      cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp only [pure_bind]; exact hUnch
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩; dsimp only
        by_cases hPowV : (P.pow8 bundle.spkB == P.pow8 (P.x25519Base vSk)) = true
        · have hPowEq := beq_iff_eq.mp hPowV
          have hBundleOnCurve := onCurveKeyLocal_of_koskBundleOk P hst.base.principals
            hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle
            (fun kv hkv => ⟨(hPrins kv hkv).1, (hPrins kv hkv).2.1⟩) hOpks hAdvEq.2.2 hKosk
          have hTup : FgTupleRel (slotReps false P hP uSk vSk huSk hvSk)
              (computeTwoSideOrPairPosPure P (erasePrinOpt false tIdx u0 uEntry).secIKA0 spkSk uEntry.ikAPk bundle.spkB)
              (computeTwoSideOrPairPosPure P [] [] (P.x25519Base uSk) bundle.ikB)
              (computeTwoSideOrPairPosPure P [] [] (P.x25519Base uSk) bundle.spkB)
              (computeOptPosPure P [] (P.x25519Base uSk) (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
              (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 uSk bundle.ikB)
              (P.x25519 uSk bundle.spkB) (bundle.opkB?.map (fun (_, opkPk) => P.x25519 uSk opkPk)) ss :=
            ⟨by simp only [erasePrinOpt, Bool.false_eq_true, ↓reduceIte]
                rw [computeTwoSideOrPairPosPure_left_len32 P uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB huSkLen]
                exact (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk).sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
             by rw [computeTwoSideOrPairPosPure_nil_nil]
                exact fgPosLeftRep_mkPair_left P hP.toWellFormedPrimitivesδ uSk bundle.ikB hBundleOnCurve.1,
             by rw [computeTwoSideOrPairPosPure_nil_nil]
                exact fgPosRightRep_mkPair_left_of_pow8 P hP.toWellFormedPrimitivesδ uSk vSk
                  bundle.spkB huSk hvSk (hP.pow8_base_len bundle.spkB vSk hPowEq) hPowEq,
             computeOptPosPure_nil_uSk_fgOptLeftRep P hP.toWellFormedPrimitivesδ uSk bundle.opkB? hBundleOnCurve.2,
             (hP.toWellFormedPrimitivesδ.kemEncaps_len _ _ _ _ hEnc).1⟩
          simp only [bind_assoc]
          refine couple_fgPatch_and_fgRootPatch P hP (slotReps false P hP uSk vSk huSk hvSk)
            hvSk hCache hRootCache (by omega) (by omega) hTup (fgRootPosRep_mkSecret P vSk _) _ _
            (fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL' => ?_); dsimp only
          cases P.spqrInitSend drKey.pqrKey spqrCoins with
          | none =>
            simp only [pure_bind]
            exact hCont .noneResp _ _ (by rw [deadAuth_eq_of_fields false P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
              (hSendNoneInv roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL')
          | some spqr =>
            rcases spqr with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [pure_bind]
            cases (findHonestPrincipal P hst.base.principals bundle.ikB).isSome <;> (
              simp only [Bool.false_eq_true, ↓reduceIte]; apply hCont _
              · have hSV := hSpkV rfl
                unfold deadAuth deadAuthDh3; unfold spkTargetIsVAuth at hSV ⊢; simp [hTgt, hPowEq]
              · exact hSendSomeInv uSk [] ephASk huSk hEphLen (fun _ _ => rfl) (by simp [hTgt])
                  roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL' _ _ _ _ _ _ rfl rfl _ _ _ _)
        · have hPowNe : (P.pow8 bundle.spkB != P.pow8 (P.x25519Base vSk)) = true := by simpa [bne] using hPowV
          simp only [bind_assoc]; refine le_trans (le_of_eq ?_) zero_le
          refine evalDist_bind_true_eq_zero_of_support _ _ (fun ⟨drKey, _⟩ _ => ?_)
          refine evalDist_bind_true_eq_zero_of_support _ _ (fun ⟨⟨_, _⟩, _⟩ _ => ?_)
          rcases Option.isSome_iff_exists.mp (hP.toWellFormedPrimitivesδ.spqrInitSend_some
            drKey.pqrKey spqrCoins) with ⟨⟨_, _, _⟩, hSpqr⟩
          rw [hSpqr]; dsimp only; simp only [pure_bind]; apply hDeadCont
          have hSV := hSpkV rfl
          unfold deadAuth deadAuthDh3; unfold spkTargetIsVAuth at hSV ⊢; simp [hSV, hTgt, hPowNe]
    · have hTgtEphF := Bool.eq_false_iff.mpr hTgtEph
      simp only [hTgtEphF, Bool.false_eq_true, ↓reduceIte]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun ekASk hEk => ?_)
      have hEkLen := length_of_mem_support_sampleScalar32 hEk
      refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ (fun kemCoins _ => ?_)
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun ephASk hEph => ?_)
      have hEphLen := length_of_mem_support_sampleScalar32 hEph
      refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ (fun spqrCoins _ => ?_)
      unfold fgPreAuthSendAfterCoins; dsimp only
      by_cases hSig : (!(P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig && P.sigVerify (resolveSigPk P
        hst.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [hSig, ↓reduceIte, pure_bind]; exact hUnch
      simp only [hSig, Bool.false_eq_true, ↓reduceIte]
      cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp only [pure_bind]; exact hUnch
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩; dsimp only
        have hTup : FgTupleRel (slotReps useDh1 P hP uSk vSk huSk hvSk)
            (computeTwoSideOrPairPosPure P (erasePrinOpt useDh1 tIdx u0 uEntry).secIKA0 spkSk uEntry.ikAPk bundle.spkB)
            (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.ikB)
            (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.spkB)
            (computeOptPosPure P ekASk (P.x25519Base ekASk) (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
            (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
            (P.x25519 ekASk bundle.spkB) (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss := by
          cases useDh1 with
          | true =>
            have hSpkReg : (isGameSpk P hst.base.spkBundles bundle.spkB ||
                isAdvRegistered P hst.base.advKeys bundle.spkB) = true := by
              unfold koskBundleOk at hKoskT
              exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKoskT).1).2
            exact ⟨computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_fgPosRightRep S P hP tIdx bIdx
                uSk vSk hst.base.spkBundles st.advKeyPows hst.base.advKeys u0 uEntry bundle.spkB
                ⟨huSkLen, huPk, huTgt rfl⟩ hSpks hLengths.2.1 hAdvEq.2.1 hAdvEq.2.2 hSpkReg,
              by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] _ _ hEkLen]
                 exact (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk).sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
              by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] _ _ hEkLen]
                 exact (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk).sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
              computeOptPosPure_left_len32_fgOptRightRep P hP.toWellFormedPrimitivesδ vSk ekASk
                (P.x25519Base ekASk) hEkLen bundle.opkB?,
              (hP.toWellFormedPrimitivesδ.kemEncaps_len _ _ _ _ hEnc).1⟩
          | false =>
            exact ⟨by
                simp only [erasePrinOpt, Bool.false_eq_true, ↓reduceIte]
                rw [computeTwoSideOrPairPosPure_left_len32 P uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB huSkLen]
                exact (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk).sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
              by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] _ _ hEkLen]
                 exact (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk).sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
              by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] _ _ hEkLen]
                 exact (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk).sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
              computeOptPosPure_left_len32_fgOptLeftRep P hP.toWellFormedPrimitivesδ uSk ekASk
                (P.x25519Base ekASk) hEkLen bundle.opkB?,
              (hP.toWellFormedPrimitivesδ.kemEncaps_len _ _ _ _ hEnc).1⟩
        simp only [bind_assoc]
        refine couple_fgPatch_and_fgRootPatch P hP (slotReps useDh1 P hP uSk vSk huSk hvSk)
          hvSk hCache hRootCache (by omega) (by omega) hTup (fgRootPosRep_mkSecret P vSk _) _ _
          (fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL' => ?_); dsimp only
        cases P.spqrInitSend drKey.pqrKey spqrCoins with
        | none =>
          simp only [pure_bind]
          exact hCont .noneResp _ _ (by rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead)
            (hSendNoneInv roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL')
        | some spqr =>
          rcases spqr with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [pure_bind]
          cases (findHonestPrincipal P hst.base.principals bundle.ikB).isSome <;> (
            simp only [Bool.false_eq_true, ↓reduceIte]; apply hCont _
            · cases useDh1
              · simp only [Bool.not_false, Bool.true_and] at hTgtEphF
                unfold deadAuth deadAuthDh3 at hDead ⊢; unfold spkTargetIsVAuth at hDead ⊢
                simp only [List.any_cons, List.find?_cons, hTgtEphF, Bool.false_or]; exact hDead
              · rw [deadAuth_eq_of_fields true P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
            · exact hSendSomeInv ekASk ekASk ephASk hEkLen hEphLen
                (fun hU hI => by simp [hU, hI] at hTgtEphF) (by simp [hTgtEphF])
                roCache' rootRoCache' fgL' fgRootL' hC' hR' hFL' hRL' _ _ _ _ _ _ rfl rfl _ _ _ _)

private theorem fgAuthStepCoupling_gen (useDh1 : Bool) (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (tIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : AuthQuery S) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDead : deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgPreImpl useDh1 tIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
    𝒟[(fgAuthSimImpl P P.isValidDhTriple useDh1 tIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  have hInv0 := hInv
  have hRhs : (fgAuthSimImpl P P.isValidDhTriple useDh1 tIdx bIdx S b.q_total (P.x25519Base uSk)
      (P.x25519Base vSk) q).run st =
      fgAuthStepPure P P.isValidDhTriple useDh1 tIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q st := by
    cases useDh1 with
    | false => unfold fgAuthSimImpl; simp
    | true =>
      have hCorrF : isTargetPrinCorrupted tIdx st = false := by
        unfold isTargetPrinCorrupted; unfold deadAuth deadAuthDh1 at hDead
        rw [hInv.1.principals_eq, find?_idx_erasePrincipalsOptFg]
        cases hF : hst.base.principals.find? (fun (u, _) => u == tIdx) with
        | none => rfl
        | some p =>
          rcases p with ⟨_, _⟩; rw [hF] at hDead
          simpa [erasePrinOpt_corrupted] using hDead
      unfold fgAuthSimImpl fgAuthStepHalt; simp [hCorrF]
  rw [hRhs]
  rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache, hFgLen, hRootLen, hAdvLen,
    hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  cases q with
  | recvOPK k j o msg =>
    exact fgAuthStepCoupling_gen_recvOPK useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk k j o msg
      rem hst st hDead hInv0 k1 k2 hCont
  | recvNoOPK k j l msg =>
    exact fgAuthStepCoupling_gen_recvNoOPK useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk k j l msg
      rem hst st hDead hInv0 k1 k2 hCont
  | sendOPK u i bundle m0 m1 =>
    unfold pqxdhAuthFgPreImpl fgAuthStepPure
    cases hOpt : bundle.opkB?.isNone
    · rw [show (liftAuthFgHybrid (do
            let hst ← get; let _ := hst.base; if bundle.opkB?.isNone then return .noneResp
            fgPreAuthSendHybrid .g3 true useDh1 tIdx (some uSk) S P (.sendOPK u i) u bundle m0 m1)).run hst =
          (liftAuthFgHybrid (fgPreAuthSendHybrid .g3 true useDh1 tIdx (some uSk) S P
            (.sendOPK u i) u bundle m0 m1)).run hst by unfold liftAuthFgHybrid; simp [hOpt]]
      simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact fgAuthStepCoupling_gen_send useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (.sendOPK u i)
        trivial u bundle m0 m1 rem hst st hDead hInv0 k1 k2 hCont hDeadCont
    · unfold liftAuthFgHybrid mkG3Hybrid
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hOpt, ↓reduceIte, StateT.run_pure,
        pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  | sendNoOPK u i bundle m0 m1 =>
    unfold pqxdhAuthFgPreImpl fgAuthStepPure
    cases hOpt : bundle.opkB?.isSome
    · rw [show (liftAuthFgHybrid (do
            let hst ← get; let _ := hst.base; if bundle.opkB?.isSome then return .noneResp
            fgPreAuthSendHybrid .g3 true useDh1 tIdx (some uSk) S P (.sendNoOPK u i) u bundle m0 m1)).run hst =
          (liftAuthFgHybrid (fgPreAuthSendHybrid .g3 true useDh1 tIdx (some uSk) S P
            (.sendNoOPK u i) u bundle m0 m1)).run hst by unfold liftAuthFgHybrid; simp [hOpt]]
      simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact fgAuthStepCoupling_gen_send useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk (.sendNoOPK u i)
        trivial u bundle m0 m1 rem hst st hDead hInv0 k1 k2 hCont hDeadCont
    · unfold liftAuthFgHybrid mkG3Hybrid
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hOpt, ↓reduceIte, StateT.run_pure,
        pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  | initPrin u =>
    have hPrinAnyEq : st.base.principals.any (fun (idx, _) => idx == u.val) =
        hst.base.principals.any (fun (idx, _) => idx == u.val) := by
      rw [hBaseRel.principals_eq]; exact any_idx_erasePrincipalsOptFg useDh1 tIdx u.val hst.base.principals
    unfold pqxdhAuthFgPreImpl; dsimp only; rw [liftAuthFgHybrid_liftAuthBase_eq]
    unfold liftAuthFgBase fgPreAuthInitPrin fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hPrinAnyEq, bind_assoc, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hPrinInv : ∀ (sec0 simSec0 secSign : Bytes), sec0.length = 32 →
          (useDh1 = true → (u.val == tIdx) = true → sec0 = uSk) →
          simSec0 = (if (useDh1 && (u.val == tIdx)) then [] else sec0) →
          let mkP (s0 : Bytes) : PrincipalEntry := {
            secIKA0 := s0, ikAPk := P.x25519Base sec0,
            secIKAsign := secSign, ikSignPk := P.sigPkGen secSign, corrupted := false }
          FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem
            { hst with base := { hst.base with principals := (u.val, mkP sec0) :: hst.base.principals } }
            { st with base := { st.base with principals := (u.val, mkP simSec0) :: st.base.principals } } := by
        intro sec0 simSec0 secSign hLen hTgtSk hSimSk mkP
        refine ⟨⟨hBaseRel.secb_eq, ?_, hBaseRel.spkBundles_eq, hBaseRel.opkEntries_eq,
          hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
          hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩, hRespEq, hAdvEq, hCache,
          hRootCache, by dsimp; omega, by dsimp; omega, by dsimp; omega,
          ⟨(validPrincipals_cons S u _ hst.base.principals hValidEc.1 hAny).1, hValidEc.2.1,
            hValidEc.2.2.1, hValidEc.2.2.2⟩, hSpkV, ?_, hSpks, hOpks, hSess⟩
        · dsimp only; rw [hBaseRel.principals_eq, hSimSk]; unfold erasePrincipalsOptFg
          cases useDh1
          · simp
          · by_cases hT : (u.val == tIdx) = true
            · simp [mkP, erasePrincipalsFg, erasePrincipalEntryFg, beq_iff_eq.mp hT]
            · simp [mkP, erasePrincipalsFg, erasePrincipalEntryFg,
                beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hT)]
        · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
          · exact ⟨hLen, rfl, hTgtSk⟩
          · exact hPrins kv hMem
      by_cases hTgt : (useDh1 && (u.val == tIdx)) = true
      · rcases Bool.and_eq_true_iff.mp hTgt with ⟨rfl, hU⟩
        simp only [hTgt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, evalDist_sampleScalar32_const]
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun secSign _ => ?_)
        exact hCont (.initPrinResp _ _) _ _ (by unfold deadAuth deadAuthDh1; simp [hU])
          (hPrinInv uSk [] secSign huSk (fun _ _ => rfl) (by simp [hU]))
      · have hTgtF := Bool.eq_false_iff.mpr hTgt
        simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun sec0 hSec0 => ?_)
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun secSign _ => ?_)
        exact hCont (.initPrinResp _ _) _ _ (by
            cases useDh1
            · rw [deadAuth_eq_of_fields false P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
            · simp only [Bool.true_and] at hTgtF
              unfold deadAuth deadAuthDh1 at hDead ⊢; dsimp only [List.find?]; rw [hTgtF]; exact hDead)
          (hPrinInv sec0 sec0 secSign (length_of_mem_support_sampleScalar32 hSec0)
            (fun h1 h2 => by simp [h1, h2] at hTgtF) (by simp [hTgtF]))
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  | corruptIK u =>
    have hPrinFind : st.base.principals.find? (fun (idx, _) => idx == u.val) =
        (hst.base.principals.find? (fun (idx, _) => idx == u.val)).map
          (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
      rw [hBaseRel.principals_eq]; exact find?_idx_erasePrincipalsOptFg useDh1 tIdx u.val hst.base.principals
    change 𝒟[(liftAuthFgHybrid (do
        let h ← get; let _ := h.base
        liftAuthBase (pqxdhAuthImpl true true S P (.corruptIK u)))).run hst >>= k1] {true} ≤ _
    rw [liftAuthFgHybrid_liftAuthBase_eq]; unfold liftAuthFgBase pqxdhAuthImpl fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hPrinFind, bind_assoc, pure_bind]
    cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
    | some p =>
      rcases p with ⟨u0, entry⟩; dsimp only [Option.map]
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      have hu0 : u0 = u.val :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
      by_cases hTgt : (useDh1 && (u.val == tIdx)) = true
      · rcases Bool.and_eq_true_iff.mp hTgt with ⟨rfl, hU⟩
        rw [hDeadCont _ _ (deadAuthDh1_map_corrupted_eq_true_of_eq tIdx u.val hU hst u0 entry hF)]
        exact zero_le
      · have hEraseEq : erasePrinOpt useDh1 tIdx u0 entry = entry := by
          cases useDh1
          · rfl
          · simp only [Bool.true_and, Bool.not_eq_true] at hTgt
            unfold erasePrinOpt erasePrincipalEntryFg; simp [hu0, hTgt]
        rw [hEraseEq]; apply hCont (.corrResp entry.secIKA0 entry.secIKAsign)
        · cases useDh1
          · rw [deadAuth_eq_of_fields false P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
          · simp only [Bool.true_and, Bool.not_eq_true] at hTgt
            exact (deadAuthDh1_map_corrupted_of_ne tIdx u.val hTgt hst).trans hDead
        · refine ⟨⟨hBaseRel.secb_eq, ?_, hBaseRel.spkBundles_eq, hBaseRel.opkEntries_eq,
            hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
            hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩, hRespEq, hAdvEq, hCache,
            hRootCache, by dsimp; omega, by dsimp; omega, by dsimp; omega,
            ⟨(validPrincipals_map_corrupted S P u.val hst.base.principals hValidEc.1).1,
              hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩, hSpkV, ?_, hSpks, hOpks, hSess⟩
          · dsimp only; rw [hBaseRel.principals_eq]; unfold erasePrincipalsOptFg
            cases useDh1
            · rfl
            · exact corrupt_map_erasePrincipalsFg tIdx u.val hst.base.principals
          · intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
            by_cases hIdx : idx == u.val <;>
              simp only [hIdx, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact hPrins (idx, e) heMem)
  | genSPK u j =>
    have hPrinFind : st.base.principals.find? (fun (idx, _) => idx == u.val) =
        (hst.base.principals.find? (fun (idx, _) => idx == u.val)).map
          (fun (idx, e) => (idx, erasePrinOpt useDh1 tIdx idx e)) := by
      rw [hBaseRel.principals_eq]; exact find?_idx_erasePrincipalsOptFg useDh1 tIdx u.val hst.base.principals
    have hSpkAnyEq : st.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) =
        hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
      rw [hBaseRel.spkBundles_eq]; exact any_idx_eraseSpkBundlesFg S bIdx (u.val, j.val) hst.base.spkBundles
    unfold pqxdhAuthFgPreImpl; dsimp only; rw [liftAuthFgHybrid_liftAuthBase_eq]
    unfold liftAuthFgBase fgPreAuthGenSPK fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hSpkAnyEq, hPrinFind, bind_assoc,
      pure_bind]
    cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]
        exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
      | some p =>
        rcases p with ⟨_, uEntry⟩; dsimp only [Option.map]
        simp only [erasePrinOpt_secIKAsign, erasePrinOpt_ikAPk]
        have hSpkStep : ∀ (spkSk simSk rSpk pqspkPk pqspkSk rPq : Bytes),
            spkSk.length = 32 →
            ((spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true → spkSk = vSk) →
            simSk = (if (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) then [] else spkSk) →
            let bE (sk : Bytes) : SpkBundleEntry := {
              spkSk := sk, spkPk := P.x25519Base spkSk,
              spkSig := P.sigSign uEntry.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
              pqspkSk := pqspkSk, pqspkPk := pqspkPk,
              pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq }
            deadAuth useDh1 P tIdx bIdx (P.x25519Base vSk)
              { hst with base := { hst.base with spkBundles := ((u.val, j.val), bE spkSk) :: hst.base.spkBundles } } = false ∧
            FgAuthSimInv useDh1 S b P hP tIdx bIdx uSk vSk huSk hvSk rem
              { hst with base := { hst.base with spkBundles := ((u.val, j.val), bE spkSk) :: hst.base.spkBundles } }
              { st with base := { st.base with spkBundles := ((u.val, j.val), bE simSk) :: st.base.spkBundles } } := by
          intro spkSk simSk rSpk pqspkPk pqspkSk rPq hLen hTgtSk hSimSk bE
          have hSpkV' : useDh1 = false → spkTargetIsVAuth bIdx (P.x25519Base vSk)
              { hst with base := { hst.base with spkBundles := ((u.val, j.val), bE spkSk) :: hst.base.spkBundles } } = true := by
            intro hF0; have h0 := hSpkV hF0; unfold spkTargetIsVAuth at h0 ⊢
            by_cases hB : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true
            · simp [beq_iff_eq.mp hB, h0, bE, hTgtSk hB]
            · simp [Bool.eq_false_iff.mpr hB, h0]
          refine ⟨?_, ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, ?_, hBaseRel.opkEntries_eq,
              hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
              hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩, hRespEq, hAdvEq, hCache,
              hRootCache, by dsimp; omega, by dsimp; omega, by dsimp; omega,
              ⟨hValidEc.1, (validSpkBundles_cons S u j (bE spkSk) hst.base.spkBundles hValidEc.2.1 hAny).1,
                hValidEc.2.2⟩, hSpkV', hPrins, ?_, hOpks, hSess⟩
          · cases useDh1
            · unfold deadAuth deadAuthDh3 at hDead ⊢; rw [hSpkV' rfl]; rw [hSpkV rfl] at hDead; exact hDead
            · exact hDead
          · dsimp only [eraseSpkBundlesFg, List.map]; rw [hBaseRel.spkBundles_eq, hSimSk]
            unfold eraseSpkBundlesFg eraseSpkBundleEntryFg
            by_cases hB : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true
            · dsimp only [spkBundleFlatIdxVal, FgGapDh.spkBundleFlatIdxVal] at hB ⊢; simp [hB, bE]
            · dsimp only [spkBundleFlatIdxVal, FgGapDh.spkBundleFlatIdxVal] at hB ⊢
              simp [Bool.eq_false_iff.mpr hB, bE]
          · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
            · exact ⟨hLen, rfl, hTgtSk⟩
            · exact hSpks kv hMem
        by_cases hTgt : (spkBundleFlatIdx S u j == bIdx) = true
        · simp only [hTgt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, evalDist_sampleScalar32_const]
          have hBVal : spkBundleFlatIdxVal S (u.val, j.val) = bIdx := by
            simpa [spkBundleFlatIdxVal, spkBundleFlatIdx] using beq_iff_eq.mp hTgt
          refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun rSpk _ => ?_)
          refine evalDist_bind_true_mono_of_support (sampleKemKeyGen P) _ _ (fun ⟨pqPk, pqSk⟩ _ => ?_)
          refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun rPq _ => ?_)
          have hS := hSpkStep vSk [] rSpk pqPk pqSk rPq hvSk (fun _ => rfl) (by simp [hBVal])
          exact hCont (.bundleResp _) _ _ hS.1 hS.2
        · have hTgtF := Bool.eq_false_iff.mpr hTgt
          have hTgtValNe : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := by
            simpa [spkBundleFlatIdxVal, spkBundleFlatIdx] using hTgtF
          simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun spkSk hSpk => ?_)
          refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun rSpk _ => ?_)
          refine evalDist_bind_true_mono_of_support (sampleKemKeyGen P) _ _ (fun ⟨pqPk, pqSk⟩ _ => ?_)
          refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun rPq _ => ?_)
          have hS := hSpkStep spkSk spkSk rSpk pqPk pqSk rPq (length_of_mem_support_sampleScalar32 hSpk)
            (fun h => by rw [hTgtValNe] at h; cases h) (by simp [hTgtValNe])
          exact hCont (.bundleResp _) _ _ hS.1 hS.2
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  | genOPK u j o =>
    have hOpkEq : st.base.opkEntries = hst.base.opkEntries := hBaseRel.opkEntries_eq
    change 𝒟[(liftAuthFgHybrid (do
        let h ← get; let _ := h.base
        liftAuthBase (pqxdhAuthImpl true true S P (.genOPK u j o)))).run hst >>= k1] {true} ≤ _
    rw [liftAuthFgHybrid_liftAuthBase_eq]; unfold liftAuthFgBase pqxdhAuthImpl fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hOpkEq, bind_assoc, pure_bind]
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun opkSk hOpk => ?_)
      have hLen := length_of_mem_support_sampleScalar32 hOpk
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }
      apply hCont (.pkResp (P.x25519Base opkSk))
      · rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
      · refine ⟨⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq, by dsimp,
          hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
          hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩, hRespEq, hAdvEq, hCache,
          hRootCache, by dsimp; omega, by dsimp; omega, by dsimp; omega,
          ⟨hValidEc.1, hValidEc.2.1,
            (validOpkEntries_cons S u j o oEntry hst.base.opkEntries hValidEc.2.2.1 hAny).1,
            hValidEc.2.2.2⟩, hSpkV, hPrins, hSpks, ?_, hSess⟩
        intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
        · exact ⟨hLen, rfl⟩
        · exact hOpks kv hMem
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  | roQuery secrets =>
    unfold pqxdhAuthFgPreImpl pqxdhAuthFgImpl pqxdhAuthHybridKoskImpl liftAuthBase pqxdhAuthImpl
      mkG3Hybrid fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      bind_assoc, pure_bind]
    rcases fgRoQueryAuthPure_eq_or_sample (slotReps useDh1 P hP uSk vSk huSk hvSk) hCache with
      ⟨dk, hEval, hFg⟩ | ⟨newRaw, newFgL, hEval, hFg, hStep⟩
    · rw [hEval, hFg]; simp only [pure_bind]; apply hCont (.drKeyResp dk)
      · rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
      · exact ⟨hBaseRel, hRespEq, ⟨by dsimp; rw [hAdvEq.1], hAdvEq.2⟩, hCache, hRootCache,
          by dsimp; omega, by dsimp; omega, by dsimp [List.length_cons]; omega,
          hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
    · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ (fun dk _ => ?_)
      rcases hStep dk (by omega) with ⟨hLenNew, hCacheNew⟩; apply hCont (.drKeyResp dk)
      · rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
      · exact ⟨⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hRespEq, ⟨by dsimp; rw [hAdvEq.1], hAdvEq.2⟩, hCacheNew, hRootCache, by dsimp; omega,
          by dsimp; omega, by dsimp [List.length_cons]; omega,
          validAuthEcFg_of_fields_eq hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  | roRootQuery rk dh =>
    change 𝒟[(liftAuthFgHybrid (do
        let h ← get; let _ := h.base
        liftAuthBase (pqxdhAuthImpl true true S P (.roRootQuery rk dh)))).run hst >>= k1] {true} ≤ _
    rw [liftAuthFgHybrid_liftAuthBase_eq]; unfold liftAuthFgBase pqxdhAuthImpl fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc,
      pure_bind]
    rcases fgRoRootQueryAuthPure_eq_or_sample hP hvSk hRootCache (rk := rk) (dh := dh) with
      ⟨rk1, ck1_0, hEval, hFg⟩ | ⟨hEval, hFg, hStep⟩
    · rw [hEval, hFg]; simp only [pure_bind]; apply hCont (.rootKdfResp rk1 ck1_0)
      · rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
      · exact ⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache, by omega, by omega, by dsimp; omega,
          validAuthEcFg_of_fields_eq hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
    · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun rk1 _ => ?_)
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun ck1_0 _ => ?_)
      have hRootNew := hStep rk1 ck1_0 (by omega); apply hCont (.rootKdfResp rk1 ck1_0)
      · rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
      · exact ⟨⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hRespEq, hAdvEq, hCache, hRootNew, by dsimp; omega, by dsimp [List.length_cons]; omega,
          by dsimp; omega, validAuthEcFg_of_fields_eq hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
  | revealDhSecrets =>
    change 𝒟[(liftAuthFgHybrid (do
        let h ← get; let _ := h.base
        liftAuthBase (pqxdhAuthImpl true true S P .revealDhSecrets))).run hst >>= k1] {true} ≤ _
    rw [liftAuthFgHybrid_liftAuthBase_eq]; unfold liftAuthFgBase pqxdhAuthImpl fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
  | registerKey sk =>
    change 𝒟[(liftAuthFgHybrid (do
        let h ← get; let _ := h.base
        liftAuthBase (pqxdhAuthImpl true true S P (.registerKey sk)))).run hst >>= k1] {true} ≤ _
    rw [liftAuthFgHybrid_liftAuthBase_eq]
    unfold liftAuthFgBase pqxdhAuthImpl registerAdvKey fgAuthStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    by_cases hLen : (sk.length != 32) = true
    · simp only [hLen, ↓reduceIte, StateT.run_pure, pure_bind]
      exact fgAuth_unchanged hDead hInv0 .noneResp k1 k2 hCont
    · have hSkLen32 : sk.length = 32 := by
        cases hEq : (sk.length == 32)
        · simp [bne, hEq] at hLen
        · exact beq_iff_eq.mp hEq
      simp only [hLen, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind]
      apply hCont (.pkResp (P.x25519Base sk))
      · rw [deadAuth_eq_of_fields useDh1 P tIdx bIdx _ rfl rfl rfl rfl]; exact hDead
      · refine ⟨⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hRespEq, ⟨hAdvEq.1, by dsimp; rw [hAdvEq.2.1]; rfl, ?_⟩, hCache, hRootCache,
          by dsimp; omega, by dsimp; omega, by dsimp; omega,
          validAuthEcFg_of_fields_eq hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
        intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
        · exact ⟨hSkLen32, rfl⟩
        · exact hAdvEq.2.2 kv hMem

theorem fgAuthStepCoupling_dh3 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : AuthQuery S) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDead : deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst' = false →
      FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgPreImpl false sIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
    𝒟[(fgAuthSimImpl P P.isValidDhTriple false sIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  have toGen : ∀ {r' hst' st'}, FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk r' hst' st' →
      FgAuthSimInv false S b P hP sIdx bIdx uSk vSk huSk hvSk r' hst' st' := by
    intro _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun _ => h10,
      fun kv hkv => ⟨(h11 kv hkv).1, (h11 kv hkv).2, fun h => by cases h⟩, h12, h13,
      fun s hs => ⟨(h14 s hs).1, (h14 s hs).2.1, fun _ => (h14 s hs).2.2⟩⟩
  have ofGen : ∀ {r' hst' st'}, FgAuthSimInv false S b P hP sIdx bIdx uSk vSk huSk hvSk r' hst' st' →
      FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk r' hst' st' := by
    intro _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10 rfl,
      fun kv hkv => ⟨(h11 kv hkv).1, (h11 kv hkv).2.1⟩, h12, h13,
      fun s hs => ⟨(h14 s hs).1, (h14 s hs).2.1, (h14 s hs).2.2 rfl⟩⟩
  exact fgAuthStepCoupling_gen false S b P hP sIdx bIdx uSk vSk huSk hvSk q rem hst st
    hDead (toGen hInv) k1 k2 (fun r hst' st' hD hI => hCont r hst' st' hD (ofGen hI)) hDeadCont

end AuthDh3

open AuthDh3

/-! ## `DH1` invariant and sticky-latched step coupling -/

@[expose] def FgAuthSimInvDh1 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuthSimState S) : Prop :=
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  FgAuthBaseRel true uIdx bIdx st.base hst.base ∧
  st.respRecs = hst.respRecs ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel R b.q_total st.fgL st.rawRoCache hst.base.roCache ∧
  FgRootCacheRel P vSk b.q_total st.fgRootL hst.base.rootRoCache ∧
  st.fgL.length + rem ≤ b.q_total ∧
  st.fgRootL.length + rem ≤ b.q_total ∧
  hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidAuthEcFg S P hst.base ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
    ((kv.1 == uIdx) = true → kv.2.secIKA0 = uSk)) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ s ∈ hst.base.sessions, s.ekASk.length = 32 ∧ s.ephASk.length = 32)

theorem fgAuthSimInvDh1_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk b.q_total
      (AuthFgCutoffState.empty S secb) (FgAuthSimState.empty S secb) := by
  refine ⟨fgAuthBaseRel_empty S true uIdx bIdx secb, rfl,
    ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩,
    ⟨by simp [FgAuthSimState.empty], rfl, List.Forall₂.nil⟩,
    ⟨by simp [FgAuthSimState.empty], List.Forall₂.nil⟩,
    by simp [FgAuthSimState.empty], by simp [FgAuthSimState.empty],
    by simp [AuthFgCutoffState.empty], validAuthEcFg_empty S P secb,
    fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem fgAuthStepCoupling_dh1 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : AuthQuery S) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDead : deadAuthDh1 uIdx hst = false)
    (hInv : FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuthDh1 uIdx hst' = false →
      FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAuthDh1 uIdx hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgPreImpl true uIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
    𝒟[(fgAuthSimImpl P P.isValidDhTriple true uIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  have toGen : ∀ {r' hst' st'}, FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk r' hst' st' →
      AuthDh3.FgAuthSimInv true S b P hP uIdx bIdx uSk vSk huSk hvSk r' hst' st' := by
    intro _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (fun h => by cases h),
      fun kv hkv => ⟨(h10 kv hkv).1, (h10 kv hkv).2.1, fun _ => (h10 kv hkv).2.2⟩, h11, h12,
      fun s hs => ⟨(h13 s hs).1, (h13 s hs).2, (fun h => by cases h)⟩⟩
  have ofGen : ∀ {r' hst' st'}, AuthDh3.FgAuthSimInv true S b P hP uIdx bIdx uSk vSk huSk hvSk r' hst' st' →
      FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk r' hst' st' := by
    intro _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
      fun kv hkv => ⟨(h11 kv hkv).1, (h11 kv hkv).2.1, (h11 kv hkv).2.2 rfl⟩, h12, h13,
      fun s hs => ⟨(h14 s hs).1, (h14 s hs).2.1⟩⟩
  exact AuthDh3.fgAuthStepCoupling_gen true S b P hP uIdx bIdx uSk vSk huSk hvSk q rem hst st
    hDead (toGen hInv) k1 k2 (fun r hst' st' hD hI => hCont r hst' st' hD (ofGen hI)) hDeadCont

theorem isTargetPrinCorrupted_map_corrupted_eq_true_of_eq {S : Setup} (uIdx u : ℕ)
    (hEq : (u == uIdx) = true) (st : FgAuthSimState S) (u0 : ℕ) (entry : PrincipalEntry)
    (hF : st.base.principals.find? (fun (idx, _) => idx == u) = some (u0, entry)) :
    isTargetPrinCorrupted uIdx { st with
      base := { st.base with
        principals := st.base.principals.map (fun (idx, e) =>
          if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } = true :=
  deadAuthDh1_map_corrupted_eq_true_of_eq uIdx u hEq
    { base := st.base, advRoLog := [], respRecs := [] } u0 entry hF

theorem evalDist_bind_true_const_of_support {α : Type} (mx : ProbComp α)
    (k : α → ProbComp Bool) (c : ℝ≥0∞) (h : ∀ x ∈ support mx, 𝒟[k x] {true} = c) :
    𝒟[mx >>= k] {true} = c := by
  rw [evalDist_bind_true_eq_probExpect_comp]; refine le_antisymm ?_ ?_
  · refine le_trans (probExpect_mono_of_support _ _ (fun _ => c) (fun x hx => le_of_eq (h x hx))) ?_
    simp [probExpect_const]
  · refine le_trans ?_ (probExpect_mono_of_support _ (fun _ => c) _ (fun x hx => le_of_eq (h x hx).symm))
    simp [probExpect_const]

@[expose] def deadAndUnlatchedDh1 {S : Setup} (uIdx bIdx : ℕ) (hst : AuthFgCutoffState S) : Bool :=
  deadAuthDh1 uIdx hst && !hst.latchedDh1.contains (uIdx, bIdx)

@[expose] def FgAuthSimInvDh1Latched (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S) : Prop :=
  FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk rem hst st ∧
  hst.latchedDh1.contains (uIdx, bIdx) = false

theorem pqxdhAuthFgPreImpl_preserves_latchedDh1 {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives) (q : AuthQuery S)
    (hst : AuthFgCutoffState S) (x : AuthResponse × AuthFgCutoffState S)
    (hx : x ∈ support ((pqxdhAuthFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    x.2.latchedDh1 = hst.latchedDh1 := by
  cases q <;> (
    unfold pqxdhAuthFgPreImpl pqxdhAuthFgImpl liftAuthFgHybrid at hx
    simp only [StateT_run_mk, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl)

theorem fgAuthStepCoupling_dh1_of_bind_unlatched (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : AuthQuery S) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S) (latched' : List (Nat × Nat))
    (hUnl' : latched'.contains (uIdx, bIdx) = false)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hBind : 𝒟[(pqxdhAuthFgLatchedPreImpl true uIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1]
        {true} ≤
      𝒟[(pqxdhAuthFgPreImpl true uIdx bIdx (some uSk) (some vSk) S P q).run hst >>=
          fun p => k1 (p.1, { p.2 with latchedDh1 := latched' })] {true})
    (hDead : deadAuthDh1 uIdx hst = false)
    (hInv : FgAuthSimInvDh1 S b P hP uIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (hCont : ∀ r hst' st', deadAndUnlatchedDh1 uIdx bIdx hst' = false →
      FgAuthSimInvDh1Latched S b P hP uIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAndUnlatchedDh1 uIdx bIdx hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgLatchedPreImpl true uIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
    𝒟[(fgAuthSimImpl P P.isValidDhTriple true uIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  refine le_trans hBind (fgAuthStepCoupling_dh1 S b P hP uIdx bIdx uSk vSk huSk hvSk
    q rem hst st hDead hInv (fun p => k1 (p.1, { p.2 with latchedDh1 := latched' })) k2 ?_ ?_)
  · intro r hst' st' hDF hI; refine hCont r { hst' with latchedDh1 := latched' } st' ?_ ⟨hI, hUnl'⟩
    unfold deadAndUnlatchedDh1; dsimp only
    rw [show deadAuthDh1 uIdx { hst' with latchedDh1 := latched' } = deadAuthDh1 uIdx hst' from rfl,
      hDF, Bool.false_and]
  · intro r hst' hDT; refine hDeadCont r { hst' with latchedDh1 := latched' } ?_
    unfold deadAndUnlatchedDh1; dsimp only
    rw [show deadAuthDh1 uIdx { hst' with latchedDh1 := latched' } = deadAuthDh1 uIdx hst' from rfl,
      hDT, hUnl']; rfl

end Proofs.SignalPqxdh.Security
