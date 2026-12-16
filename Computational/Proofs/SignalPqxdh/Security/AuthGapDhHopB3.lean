/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB1 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA -- shake: keep

/-!
# `Auth` hop `G0 → G3`: KEM split-key hash collision bridge and assembly

Couples the `G3` hybrid game to `runAuthShCrSim` and combines the EC/KEM collision, EUF-CMA, and
`KemShCr` bounds via freeze-on-win hybrids to prove `auth_hop_G0_G3_le`.
-/

public section
set_option autoImplicit false
open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
namespace Proofs.SignalPqxdh.Security
/-! ## Freeze-on-win provenance hybrids -/
@[expose] def CommutesProj {St1 St2 R : Type} (proj : St2 → St1) (st : St2)
    (m1 : StateT St1 ProbComp R) (m2 : StateT St2 ProbComp R) : Prop :=
  (m1.run (proj st)) = Prod.map id proj <$> (m2.run st)
theorem CommutesProj.get_bind {St1 St2 R : Type} (proj : St2 → St1) (st : St2)
    {f1 : St1 → StateT St1 ProbComp R} {f2 : St2 → StateT St2 ProbComp R}
    (hf : CommutesProj proj st (f1 (proj st)) (f2 st)) :
    CommutesProj proj st (get >>= f1) (get >>= f2) := hf
theorem CommutesProj.get_right {St1 St2 R : Type} (proj : St2 → St1) (st : St2)
    {m1 : StateT St1 ProbComp R} {f2 : St2 → StateT St2 ProbComp R}
    (hf : CommutesProj proj st m1 (f2 st)) : CommutesProj proj st m1 (get >>= f2) := hf
theorem CommutesProj.pure {St1 St2 R : Type} (proj : St2 → St1) (st : St2) (x : R) :
    CommutesProj proj st (Pure.pure x) (Pure.pure x) := by
  simp [CommutesProj, Prod.map]
theorem CommutesProj.liftM_bind {St1 St2 R1 R2 : Type} (proj : St2 → St1) (st : St2)
    (mx : ProbComp R1) {f1 : R1 → StateT St1 ProbComp R2} {f2 : R1 → StateT St2 ProbComp R2}
    (hf : ∀ a, CommutesProj proj st (f1 a) (f2 a)) :
    CommutesProj proj st ((liftM mx : StateT St1 ProbComp R1) >>= f1)
      ((liftM mx : StateT St2 ProbComp R1) >>= f2) := by
  unfold CommutesProj at *; simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind, map_bind, hf]
theorem CommutesProj.set_bind {St1 St2 R : Type} (proj : St2 → St1) (st st2 : St2) (st1 : St1)
    {f1 : PUnit → StateT St1 ProbComp R} {f2 : PUnit → StateT St2 ProbComp R} (h : st1 = proj st2)
    (hf : CommutesProj proj st2 (f1 PUnit.unit) (f2 PUnit.unit)) :
    CommutesProj proj st (set st1 >>= f1) (set st2 >>= f2) := by
  unfold CommutesProj at *; simp only [StateT.run_bind, StateT.run_set, pure_bind, h, hf]
theorem CommutesProj.ite {St1 St2 R : Type} (proj : St2 → St1) (st : St2)
    (c : Prop) [Decidable c] {t1 e1 : StateT St1 ProbComp R} {t2 e2 : StateT St2 ProbComp R}
    (ht : CommutesProj proj st t1 t2) (he : CommutesProj proj st e1 e2) :
    CommutesProj proj st (if c then t1 else e1) (if c then t2 else e2) := by
  by_cases hc : c <;> simp [hc, ht, he]
theorem evalAuthHybridRecvSchedule_g3 {S : Setup} (useRo : Bool) (P : Primitives)
    (hst : AuthHybridState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthHybridRecvSchedule .g3 useRo P hst kEntry bEntry opkPk? secrets msg = (do
      let (drKey, roCache') ← evalHkdfOrRo useRo P hst.base.roCache secrets
      let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
      let ((rk1, ck1_0), rootRoCache') ←
        evalRootKdfOrRo useRo P hst.base.rootRoCache drKey.rootKey dhRatchet
      let (mkSeed, ck1_1) := (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => return (none, roCache', rootRoCache')
      | some (_pqrStB, spqrSalt?) =>
        let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
        let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
        match P.aeadDec deriveMessageKeys ad msg.aeadCt with
        | none => return (none, roCache', rootRoCache')
        | some pt => return (some (drKey, rk1, ck1_1, pt), roCache', rootRoCache')) := by
  unfold evalAuthHybridRecvSchedule
  dsimp only [AuthHybridStage.idealDrKey, AuthHybridStage.idealRk,
    AuthHybridStage.idealCk, AuthHybridStage.idealMsgKeys, AuthHybridStage.idealFreshAead,
    AuthHybridStage.idealUnmatchedRecvAead]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
  apply bind_congr; rintro ⟨drKey, roCache'⟩; apply bind_congr; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
  cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => rfl
  | some spqrPair =>
    rcases spqrPair with ⟨_pqrStB, spqrSalt?⟩; rfl
theorem runAuthHybridSendKosk_g3_commutes_base (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridState S) : CommutesProj AuthHybridState.base hst
      (runAuthSendWithProv S P (checkBundleProvenanceExact P) sid u bundle m0 m1)
      (runAuthHybridSendKosk .g3 true S P sid u bundle m0 m1) := by
  unfold runAuthSendWithProv runAuthHybridSendKosk
  dsimp only [AuthHybridStage.idealFreshAead, AuthHybridStage.idealDrKey,
    AuthHybridStage.idealRk, AuthHybridStage.idealCk, AuthHybridStage.idealMsgKeys]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  apply CommutesProj.get_bind
  refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
  refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
  cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact CommutesProj.pure _ hst _
  | some uPair =>
    rcases uPair with ⟨_, uEntry⟩; dsimp only
    refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
    refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
    apply CommutesProj.liftM_bind; intro ekASk; apply CommutesProj.liftM_bind; intro kemCoins
    apply CommutesProj.liftM_bind; intro ephASk; apply CommutesProj.liftM_bind; intro spqrCoins
    refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => exact CommutesProj.pure _ hst _
    | some kemPair =>
      rcases kemPair with ⟨ss, kemCt⟩; dsimp only
      apply CommutesProj.liftM_bind; rintro ⟨drKey, roCache'⟩
      apply CommutesProj.liftM_bind; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
      apply CommutesProj.set_bind; · rfl
      cases P.spqrInitSend drKey.pqrKey spqrCoins with
      | none => exact CommutesProj.pure _ _ _
      | some spqrTriple =>
        rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩; dsimp only
        cases (findHonestPrincipal P hst.base.principals bundle.ikB).isSome <;>
          exact CommutesProj.set_bind _ _ _ _ rfl (CommutesProj.pure _ _ _)
@[expose] def freezeImpl {ι : Type} {spec : OracleSpec.{0, 0} ι} {St : Type}
    (hasWon : St → Bool) (defResp : ∀ q : ι, spec.Range q)
    (impl : QueryImpl spec (StateT St ProbComp)) :
    QueryImpl spec (StateT St ProbComp) := fun q => do
  let st ← get
  if hasWon st then return defResp q else impl q
@[expose] def pqxdhAuthWithProvFrozenImpl (S : Setup) (P : Primitives) (provFn : ProvFnType) :
    QueryImpl (authSpec S) (StateT (AuthState S) ProbComp) :=
  freezeImpl AuthState.hasWonAuth (fun _ => .noneResp) (pqxdhAuthWithProvImpl S P provFn)
theorem pqxdhAuthHybridKoskImpl_g3_commutes_base (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : AuthQuery S) (hst : AuthHybridState S) : CommutesProj AuthHybridState.base hst
      (pqxdhAuthWithProvFrozenImpl S P (checkBundleProvenanceExact P) q)
      (pqxdhAuthHybridKoskImpl .g3 true true S P q) := by
  by_cases hWonT : hst.base.hasWonAuth = true
  · cases q <;>
      simp [CommutesProj, pqxdhAuthWithProvFrozenImpl, freezeImpl, pqxdhAuthHybridKoskImpl,
        StateT.run_bind, StateT.run_get, pure_bind, hWonT, Prod.map]
  · have hWon : hst.base.hasWonAuth = false := Bool.eq_false_iff.mpr hWonT
    have hL : ((pqxdhAuthWithProvFrozenImpl S P (checkBundleProvenanceExact P) q).run hst.base) =
        (pqxdhAuthWithProvImpl S P (checkBundleProvenanceExact P) q).run hst.base := by
      simp [pqxdhAuthWithProvFrozenImpl, freezeImpl, StateT.run_bind, StateT.run_get,
        pure_bind, hWon]
    unfold CommutesProj; rw [hL]; change CommutesProj AuthHybridState.base hst
      (pqxdhAuthWithProvImpl S P (checkBundleProvenanceExact P) q)
      (pqxdhAuthHybridKoskImpl .g3 true true S P q)
    cases q with
    | sendOPK u i bundle m0 m1 =>
      unfold pqxdhAuthWithProvImpl pqxdhAuthHybridKoskImpl; dsimp only; apply CommutesProj.get_right
      simp only [hWon, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _)
        (runAuthHybridSendKosk_g3_commutes_base S P (.sendOPK u i) u bundle m0 m1 hst)
    | sendNoOPK u i bundle m0 m1 =>
      unfold pqxdhAuthWithProvImpl pqxdhAuthHybridKoskImpl; dsimp only; apply CommutesProj.get_right
      simp only [hWon, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _)
        (runAuthHybridSendKosk_g3_commutes_base S P (.sendNoOPK u i) u bundle m0 m1 hst)
    | recvOPK k j o msg =>
      unfold pqxdhAuthWithProvImpl pqxdhAuthImpl pqxdhAuthHybridKoskImpl
      apply CommutesProj.get_bind; dsimp only; simp only [hWon, Bool.and_false]
      refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
      refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
      refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
      cases hst.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => exact CommutesProj.pure _ hst _
      | some kp =>
        rcases kp with ⟨_, kEntry⟩; dsimp only
        cases hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => exact CommutesProj.pure _ hst _
        | some bp =>
          rcases bp with ⟨_, bEntry⟩; dsimp only
          cases hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => exact CommutesProj.pure _ hst _
          | some op =>
            rcases op with ⟨_, oEntry⟩; dsimp only
            refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
            refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
            by_cases hct : msg.hdr.kemCt.length = kyberCtLen
            · have hctb : (msg.hdr.kemCt.length != kyberCtLen) = false := by simp [hct]
              simp only [hctb, Bool.false_eq_true, ↓reduceIte]
              cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
              | none => exact CommutesProj.pure _ hst _
              | some ss =>
                unfold CommutesProj; simp only [StateT.run_bind, StateT.run_set, pure_bind]
                rw [evalAuthHybridRecvSchedule_g3]; dsimp only
                simp only [StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
                apply bind_congr; rintro ⟨drKey, roCache'⟩
                apply bind_congr; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
                cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
                | none => simp [StateT.run_pure, Prod.map]
                | some spqrPair =>
                  rcases spqrPair with ⟨_pqrStB, spqrSalt?⟩; dsimp only
                  cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
                    (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg)
                    msg.aeadCt with
                  | none => simp [StateT.run_pure, Prod.map]
                  | some pt =>
                    dsimp only; simp only [pure_bind]
                    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
                    | none => simp [StateT.run_set, Prod.map]
                    | some sp =>
                      rcases sp with ⟨_, senderEntry⟩; dsimp only
                      cases (!senderEntry.corrupted) <;> simp [StateT.run_set, Prod.map]
            · have hctb : (msg.hdr.kemCt.length != kyberCtLen) = true := by simp [hct]
              rw [hP.kemDecaps_len_reject _ _ hct]
              simp only [hctb, ↓reduceIte]
              exact CommutesProj.pure _ hst _
    | recvNoOPK k j l msg =>
      unfold pqxdhAuthWithProvImpl pqxdhAuthImpl pqxdhAuthHybridKoskImpl
      apply CommutesProj.get_bind; dsimp only; simp only [hWon, Bool.and_false]
      refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
      refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
      refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
      cases hst.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => exact CommutesProj.pure _ hst _
      | some kp =>
        rcases kp with ⟨_, kEntry⟩; dsimp only
        cases hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => exact CommutesProj.pure _ hst _
        | some bp =>
          rcases bp with ⟨_, bEntry⟩; dsimp only
          refine CommutesProj.ite _ _ _ (CommutesProj.pure _ hst _) ?_
          by_cases hct : msg.hdr.kemCt.length = kyberCtLen
          · have hctb : (msg.hdr.kemCt.length != kyberCtLen) = false := by simp [hct]
            simp only [hctb, Bool.false_eq_true, ↓reduceIte]
            cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
            | none => exact CommutesProj.pure _ hst _
            | some ss =>
              dsimp only; unfold CommutesProj; simp only [StateT.run_bind, StateT.run_set, pure_bind]
              rw [evalAuthHybridRecvSchedule_g3]; dsimp only
              simp only [StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
              apply bind_congr; rintro ⟨drKey, roCache'⟩
              apply bind_congr; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
              cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
              | none => simp [StateT.run_pure, Prod.map]
              | some spqrPair =>
                rcases spqrPair with ⟨_pqrStB, spqrSalt?⟩; dsimp only
                cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
                | none => simp [StateT.run_pure, Prod.map]
                | some pt =>
                  dsimp only; simp only [pure_bind]
                  cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
                  | none => simp [StateT.run_set, Prod.map]
                  | some sp =>
                    rcases sp with ⟨_, senderEntry⟩; dsimp only
                    cases (!senderEntry.corrupted) <;> simp [StateT.run_set, Prod.map]
          · have hctb : (msg.hdr.kemCt.length != kyberCtLen) = true := by simp [hct]
            rw [hP.kemDecaps_len_reject _ _ hct]
            simp only [hctb, ↓reduceIte]
            exact CommutesProj.pure _ hst _
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ =>
      unfold pqxdhAuthWithProvImpl pqxdhAuthHybridKoskImpl liftAuthBase CommutesProj
      simp [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, hWon, Prod.map]
theorem map_base_pqxdhAuthHybridKoskImpl_g3 (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : AuthQuery S) (hst : AuthHybridState S) : Prod.map id AuthHybridState.base <$>
      (pqxdhAuthHybridKoskImpl .g3 true true S P q).run hst =
    (pqxdhAuthWithProvFrozenImpl S P (checkBundleProvenanceExact P) q).run hst.base :=
  (pqxdhAuthHybridKoskImpl_g3_commutes_base S P hP q hst).symm
/-! ## Bridge to `runAuthShCrSim` -/
abbrev AuthHybridShCrState (S : Setup) := ShCrState S (AuthHybridState S)
@[expose] def mapShCrBase {S : Setup} {B1 B2 : Type} (f : B1 → B2) (hst : ShCrState S B1) : ShCrState S B2 :=
  { base := f hst.base, targetBIdx? := hst.targetBIdx?, targetPk := hst.targetPk,
    targetSk := hst.targetSk, sendCount := hst.sendCount, initKemRecs := hst.initKemRecs,
    recvKemRecs := hst.recvKemRecs }
theorem mapShCrBase_liftShCrBase {S : Setup} {B1 B2 R : Type} (f : B1 → B2)
    (m1 : StateT B1 ProbComp R) (m2 : StateT B2 ProbComp R) (hst : ShCrState S B1)
    (hm : Prod.map id f <$> m1.run hst.base = m2.run (f hst.base)) :
    Prod.map id (mapShCrBase f) <$> (liftShCrBase m1).run hst =
      (liftShCrBase m2).run (mapShCrBase f hst) := by
  unfold liftShCrBase mapShCrBase StateT.run; dsimp only; rw [← hm]; simp [Prod.map]
theorem mapShCrBase_recordAcceptKemGeneric {S : Setup} {B1 B2 R : Type} (P : Primitives)
    (f : B1 → B2) (getBundles1 : B1 → List ((Nat × Nat) × SpkBundleEntry))
    (getBundles2 : B2 → List ((Nat × Nat) × SpkBundleEntry)) (isNoneResp : R → Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) (out : R) (hst : ShCrState S B1)
    (hb : getBundles2 (f hst.base) = getBundles1 hst.base) : Prod.map id (mapShCrBase f) <$>
      (recordAcceptKemGeneric P getBundles1 isNoneResp k j hdr out).run hst =
      (recordAcceptKemGeneric P getBundles2 isNoneResp k j hdr out).run (mapShCrBase f hst) := by
  unfold recordAcceptKemGeneric mapShCrBase StateT.run; dsimp only; rw [hb]
  cases isNoneResp out
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (getBundles1 hst.base).find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [Prod.map]
    | some bp =>
      rcases bp with ⟨_, bEntry⟩; dsimp only
      cases P.kemDecaps bEntry.pqspkSk hdr.kemCt <;> simp [Prod.map]
  · simp [Prod.map]
theorem mapShCrBase_runShCrAcceptGeneric {S : Setup} {B1 B2 R : Type} (P : Primitives)
    (f : B1 → B2) (getBundles1 : B1 → List ((Nat × Nat) × SpkBundleEntry))
    (getBundles2 : B2 → List ((Nat × Nat) × SpkBundleEntry)) (isNoneResp : R → Bool)
    (m1 : StateT B1 ProbComp R) (m2 : StateT B2 ProbComp R)
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr) (hst : ShCrState S B1)
    (hm : Prod.map id f <$> m1.run hst.base = m2.run (f hst.base))
    (hb : ∀ b, getBundles2 (f b) = getBundles1 b) : Prod.map id (mapShCrBase f) <$>
      (runShCrAcceptGeneric P getBundles1 isNoneResp m1 k j hdr).run hst =
      (runShCrAcceptGeneric P getBundles2 isNoneResp m2 k j hdr).run (mapShCrBase f hst) := by
  unfold runShCrAcceptGeneric; simp only [StateT.run_bind, map_bind]
  rw [← mapShCrBase_liftShCrBase f m1 m2 hst hm, bind_map_left]
  refine bind_congr (fun x => ?_)
  exact mapShCrBase_recordAcceptKemGeneric P f getBundles1 getBundles2
    isNoneResp k j hdr x.1 x.2 (hb x.2.base)
theorem mapShCrBase_applyShCrFinish {S : Setup} {B1 B2 R : Type} (f : B1 → B2)
    (sid : SessionId S) (pqspkPk ss kemCt : Bytes) (hst : ShCrState S B1) (out : R × Option B1) :
    Prod.map id (mapShCrBase f) (applyShCrFinish sid pqspkPk ss kemCt hst out) =
    applyShCrFinish sid pqspkPk ss kemCt (mapShCrBase f hst) (Prod.map id (Option.map f) out) := by
  rcases out with ⟨resp, none | b'⟩ <;> rfl
theorem mapShCrBase_runShCrInitiate4 {S : Setup} {B1 B2 R U : Type} (P : Primitives)
    (f : B1 → B2) (getPrincipals1 : B1 → List (Nat × PrincipalEntry))
    (getPrincipals2 : B2 → List (Nat × PrincipalEntry)) (noneResp : R)
    (preCheck1 : B1 → Option U) (preCheck2 : B2 → Option U)
    (sid : SessionId S) (bundle : PreKeyBundleInput)
    (finish1 : U → Bytes → Bytes → Bytes → Bytes → Bytes → B1 → ProbComp (R × Option B1))
    (finish2 : U → Bytes → Bytes → Bytes → Bytes → Bytes → B2 → ProbComp (R × Option B2))
    (hst : ShCrState S B1) (hPrin : getPrincipals2 (f hst.base) = getPrincipals1 hst.base)
    (hPre : preCheck2 (f hst.base) = preCheck1 hst.base)
    (hFin : ∀ uInfo, preCheck1 hst.base = some uInfo → ∀ ekASk ephASk spqrCoins ss kemCt,
        Prod.map id (Option.map f) <$> finish1 uInfo ekASk ephASk spqrCoins ss kemCt hst.base =
          finish2 uInfo ekASk ephASk spqrCoins ss kemCt (f hst.base)) :
    Prod.map id (mapShCrBase f) <$>
      (runShCrInitiate4 P getPrincipals1 noneResp preCheck1 sid bundle finish1).run hst =
      (runShCrInitiate4 P getPrincipals2 noneResp preCheck2 sid bundle finish2).run
        (mapShCrBase f hst) := by
  unfold runShCrInitiate4 StateT.run; dsimp only [mapShCrBase]; rw [hPrin, hPre]
  cases hpc : preCheck1 hst.base with
  | none => simp [Prod.map, mapShCrBase]
  | some uInfo =>
    dsimp only; simp only [map_bind]; apply bind_congr; intro ekASk
    apply bind_congr; intro kemCoins; apply bind_congr; intro ephASk
    apply bind_congr; intro spqrCoins
    cases !checkBundleSigs P (getPrincipals1 hst.base) bundle
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp [Prod.map, mapShCrBase]
      | some kemPair =>
        rcases kemPair with ⟨ss, kemCt⟩
        dsimp only; rw [← hFin uInfo hpc ekASk ephASk spqrCoins ss kemCt]
        simp only [Functor.map_map]; congr 1; funext out
        exact mapShCrBase_applyShCrFinish f sid bundle.pqspkB ss kemCt hst out
    · simp [Prod.map, mapShCrBase]
@[expose] def finishAuthHybridG3Base (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (hst : AuthHybridState S) : ProbComp (AuthResponse × Option (AuthHybridState S)) := do
  let st := hst.base; let (uEntry, peerPrincipal?, msgPlain) := uInfo; let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  let ekAPk := P.x25519Base ekASk; let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB; let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets; let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let mkSeed := P.chainKdfSeed ck1_0; let ck1_1 := P.chainKdfNext ck1_0
  match P.spqrInitSend drKey.pqrKey spqrCoins with
  | none => return (.noneResp, none)
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
    let (resp, hst') := finishAuthHybridSend P sid uEntry peerPrincipal? isFreshPeer
      bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' rootRoCache' hst
    return (resp, some hst')
@[expose] def clearHybridWon {S : Setup} (h : AuthHybridState S) : AuthHybridState S :=
  { h with base := { h.base with hasWonAuth := false } }
@[simp]
theorem clearHybridWon_eq_self {S : Setup} (h : AuthHybridState S)
    (hWon : h.base.hasWonAuth = false) : clearHybridWon h = h := by
  cases h; rename_i base _ _ _; cases base; simp [clearHybridWon] at hWon ⊢; exact hWon
@[expose] def pqxdhAuthHybridKoskUnfrozenImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthHybridState S) ProbComp)
  | .sendOPK u i bundle m0 m1 => do
    if bundle.opkB?.isNone then return .noneResp
    runAuthHybridSendKosk .g3 true S P (.sendOPK u i) u bundle m0 m1
  | .sendNoOPK u i bundle m0 m1 => do
    if bundle.opkB?.isSome then return .noneResp
    runAuthHybridSendKosk .g3 true S P (.sendNoOPK u i) u bundle m0 m1
  | q_other =>
    StateT.mk (fun h =>
      (pqxdhAuthHybridKoskImpl .g3 true true S P q_other).run (clearHybridWon h))
theorem map_base_runAuthHybridShCrSend (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridShCrState S) : Prod.map id ShCrState.base <$>
      (runShCrInitiate4 P (fun h : AuthHybridState S => h.base.principals) AuthResponse.noneResp
        (fun h => preCheckAuthSim S P sid u bundle m0 m1 h.base) sid bundle
        (finishAuthHybridG3Base S P sid bundle m0 m1)).run hst =
    (runAuthHybridSendKosk .g3 true S P sid u bundle m0 m1).run hst.base := by
  rw [show (runShCrInitiate4 P (fun h : AuthHybridState S => h.base.principals)
        AuthResponse.noneResp (fun h => preCheckAuthSim S P sid u bundle m0 m1 h.base) sid bundle
        (finishAuthHybridG3Base S P sid bundle m0 m1)).run hst =
      runShCrInitiate4 P (fun h : AuthHybridState S => h.base.principals) AuthResponse.noneResp
        (fun h => preCheckAuthSim S P sid u bundle m0 m1 h.base) sid bundle
        (finishAuthHybridG3Base S P sid bundle m0 m1) hst from rfl]
  unfold runShCrInitiate4 preCheckAuthSim checkBundleSigs finishAuthHybridG3Base
    finishAuthHybridSend applyShCrFinish runAuthHybridSendKosk
  dsimp only [AuthHybridStage.idealFreshAead, AuthHybridStage.idealDrKey,
    AuthHybridStage.idealRk, AuthHybridStage.idealCk, AuthHybridStage.idealMsgKeys]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, pure_bind]
  cases m0.length != m1.length; case true => simp [StateT.run_pure, Prod.map]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hst.base.base.usedSendSessions.contains sid; case true => simp [StateT.run_pure, Prod.map]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hst.base.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [StateT.run_pure, Prod.map]
  | some p =>
    rcases p with ⟨_, uEntry⟩; dsimp only
    cases (!match findHonestPrincipal P hst.base.base.principals bundle.ikB with
           | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)
    case true => simp [StateT.run_pure, Prod.map]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (!koskBundleOk P hst.base.base.principals hst.base.base.spkBundles
      hst.base.base.opkEntries hst.base.base.advKeys bundle)
    case true => simp [StateT.run_pure, Prod.map]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, map_bind, bind_assoc, pure_bind]
    apply bind_congr; intro ekASk; apply bind_congr; intro kemCoins
    apply bind_congr; intro ephASk; apply bind_congr; intro spqrCoins
    cases !(P.sigVerify (resolveSigPk P hst.base.base.principals bundle.ikB)
              (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P hst.base.base.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig)
    case true => simp [StateT.run_pure, Prod.map]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => simp [StateT.run_pure, Prod.map]
    | some kemPair =>
      rcases kemPair with ⟨ss, kemCt⟩; dsimp only
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
        bind_assoc, pure_bind]
      apply bind_congr; rintro ⟨drKey, roCache'⟩
      apply bind_congr; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
      cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
      | none =>
        have hSome := hP.spqrInitSend_some drKey.pqrKey spqrCoins
        rw [hSpqr] at hSome; cases hSome
      | some spqrTriple =>
        rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩; dsimp only
        cases (findHonestPrincipal P hst.base.base.principals bundle.ikB).isSome <;>
          (simp only [StateT.run_bind, StateT.run_set, Prod.map, map_pure, pure_bind]; rfl)
@[expose] def eraseOpkAuthSessions {S : Setup} : AuthState S → AuthState S := mapAuthSessions (fun s =>
    let (s', o', p') := eraseOpkTriples (s.spkHonest, s.opkHonest, s.pqspkHonest)
    { s with spkHonest := s', opkHonest := o', pqspkHonest := p' })
@[expose] def projHybridToSim (S : Setup) (P : Primitives) (h : AuthHybridState S) : AuthState S :=
  projAuthSim S P (eraseOpkAuthSessions h.base)
theorem preCheckAuthSim_peerPrincipal (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (h : preCheckAuthSim S P sid u bundle m0 m1 st = some uInfo) :
    uInfo.2.1 = findHonestPrincipal P st.principals bundle.ikB := by
  unfold preCheckAuthSim at h; revert h
  cases m0.length != m1.length; case true => intro h; cases h
  cases st.usedSendSessions.contains sid; case true => intro h; cases h
  cases st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => intro h; cases h
  | some p =>
    dsimp only
    cases (!match findHonestPrincipal P st.principals bundle.ikB with
           | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)
    case true => intro h; cases h
    cases !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
    case true => intro h; cases h
    simp only [Bool.false_eq_true, ↓reduceIte]; intro h; injection h with h'; subst h'; rfl
theorem map_projHybridToSim_finishAuthHybridG3Base (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes) (h : AuthHybridState S)
    (hPeer : uInfo.2.1 = findHonestPrincipal P h.base.principals bundle.ikB) :
    Prod.map id (Option.map (projHybridToSim S P)) <$>
      finishAuthHybridG3Base S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss kemCt h =
    finishAuthSimBase S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss kemCt
      (projHybridToSim S P h) := by
  rcases uInfo with ⟨uEntry, peerPrincipal?, msgPlain⟩; dsimp only at hPeer; subst hPeer
  unfold finishAuthHybridG3Base finishAuthSimBase finishAuthHybridSend
    projHybridToSim projAuthSim eraseOpkAuthSessions mapAuthSessions eraseOpkTriples
    checkBundleProvenanceExact
  dsimp only; simp only [map_bind]; apply bind_congr; rintro ⟨drKey, roCache'⟩
  apply bind_congr; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
  cases P.spqrInitSend drKey.pqrKey spqrCoins with
  | none => simp [Prod.map]
  | some spqrTriple =>
    rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
    dsimp only; rw [map_pure]; congr 1; dsimp only [Prod.map, Option.map]; congr 1; congr 1
    cases findHonestPrincipal P h.base.principals bundle.ikB <;> rfl
/-! ## KEM record synchronization invariant -/
@[expose] def dropSendIdx {S : Setup} (r : _root_.Proofs.SignalPqxdh.Security.InitKemRecord S) :
    _root_.SignalPqxdh.Security.InitKemRecord S :=
  { sid := r.sid, pqspkPk := r.pqspkPk, kemCt := r.kemCt, kemSs := r.kemSs }
@[expose] def dropBIdx (r : _root_.Proofs.SignalPqxdh.Security.RecvKemRecord) :
    _root_.SignalPqxdh.Security.RecvKemRecord :=
  { k := r.k, j := r.j, pqspkPk := r.pqspkPk, pqspkSk := r.pqspkSk,
    kemCt := r.kemCt, kemSs := r.kemSs }
theorem isKemShCrPair_eq_of_drop {S : Setup} (P : Primitives)
    (i' : _root_.Proofs.SignalPqxdh.Security.InitKemRecord S)
    (r' : _root_.Proofs.SignalPqxdh.Security.RecvKemRecord) :
    (P.kemDecaps (dropBIdx r').pqspkSk (dropBIdx r').kemCt == some (dropSendIdx i').kemSs &&
     ((dropBIdx r').kemCt != (dropSendIdx i').kemCt ||
      (dropSendIdx i').pqspkPk != (dropBIdx r').pqspkPk)) =
    isKemShCrPair P i' r' := by
  unfold dropSendIdx dropBIdx isKemShCrPair; dsimp only; rw [Bool.eq_iff_iff]; simp
@[expose] def ValidHybridShCr (S : Setup) (hst : AuthHybridShCrState S) : Prop := (∀ i ∈ hst.base.initKemRecs,
    ∃ i' ∈ hst.initKemRecs, dropSendIdx i' = i ∧ i'.sendIdx < hst.sendCount) ∧
  (∀ r ∈ hst.base.recvKemRecs, ∃ r' ∈ hst.recvKemRecs, dropBIdx r' = r ∧ r'.bIdx < S.N_spk_tot)
theorem mem_support_finishAuthHybridG3Base (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes) (h : AuthHybridState S)
    (out : AuthResponse × Option (AuthHybridState S))
    (hout : out ∈ support
      (finishAuthHybridG3Base S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss kemCt h)) :
    out.2 = none ∨ ∃ base', out.2 = some base' ∧
      base'.initKemRecs =
        { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss } :: h.initKemRecs ∧
      base'.recvKemRecs = h.recvKemRecs := by
  rcases uInfo with ⟨uEntry, peerPrincipal?, msgPlain⟩
  unfold finishAuthHybridG3Base finishAuthHybridSend at hout; dsimp only at hout
  simp only [MonadAttach.mem_support_bind] at hout
  rcases hout with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hout⟩
  dsimp only at hout; revert hout
  cases P.spqrInitSend drKey.pqrKey spqrCoins
  · intro hout
    simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact Or.inl rfl
  · rename_i spqrTriple; rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
    intro hout; simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact Or.inr ⟨_, rfl, rfl, rfl⟩
@[expose] def RecvHybridStep {S : Setup} (P : Primitives) (k : Fin S.N_id) (j : Fin S.N_recv)
    (hdr : HandshakeHdr) (h base' : AuthHybridState S) : Prop :=
  base'.initKemRecs = h.initKemRecs ∧ base'.base.spkBundles = h.base.spkBundles ∧
  (base'.recvKemRecs = h.recvKemRecs ∨ ∃ idxPair bEntry ss,
      h.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) = some (idxPair, bEntry) ∧
      P.kemDecaps bEntry.pqspkSk hdr.kemCt = some ss ∧
      base'.recvKemRecs =
        { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
          pqspkSk := bEntry.pqspkSk, kemCt := hdr.kemCt, kemSs := ss } :: h.recvKemRecs)
theorem SatisfiesAt.set_bind {St R : Type} (Q : St → Prop) (st st' : St)
    {f : PUnit → StateT St ProbComp R} (hf : SatisfiesAt Q st' (f PUnit.unit)) :
    SatisfiesAt Q st (set st' >>= f) := by
  intro x hx; simp only [StateT.run_bind, StateT.run_set, pure_bind] at hx; exact hf x hx
theorem runShCrAcceptGeneric_validHybridShCr {S : Setup} (P : Primitives)
    (baseAccept : StateT (AuthHybridState S) ProbComp AuthResponse)
    (k : Fin S.N_id) (j : Fin S.N_recv) (hdr : HandshakeHdr)
    (hst : AuthHybridShCrState S) (hV : ValidHybridShCr S hst)
    (hBase : SatisfiesAt (RecvHybridStep P k j hdr hst.base) hst.base baseAccept)
    (x : AuthResponse × AuthHybridShCrState S)
    (hx : x ∈ support ((runShCrAcceptGeneric P (fun h : AuthHybridState S => h.base.spkBundles)
      isNoneAuthShCrResp baseAccept k j hdr).run hst)) :
    ValidHybridShCr S x.2 ∧ x.2.sendCount = hst.sendCount := by
  unfold runShCrAcceptGeneric at hx; simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩
  simp only [liftShCrBase, StateT.run, MonadAttach.mem_support_bind] at hy
  rcases hy with ⟨z, hz, hy⟩; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
  rcases hBase z hz with ⟨hInitEq, hBundlesEq, hRecvCases⟩
  rcases hRecvCases with hRecvEq | ⟨idxPair, bEntry, ss, hfind, hdec, hRecvCons⟩
  · rcases mem_support_recordAcceptKemGeneric P (fun h : AuthHybridState S => h.base.spkBundles)
        isNoneAuthShCrResp k j hdr z.1 { hst with base := z.2 } x hx with
      rfl | ⟨_, _, _, _, _, rfl⟩
    · refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro i hi; rw [hInitEq] at hi; exact hV.1 i hi
      · intro r hr; rw [hRecvEq] at hr; exact hV.2 r hr
    · refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro i hi; dsimp only at hi; rw [hInitEq] at hi; exact hV.1 i hi
      · intro r hr; dsimp only at hr; rw [hRecvEq] at hr
        rcases hV.2 r hr with ⟨r', hr', hdrop, hlt⟩
        exact ⟨r', List.mem_cons_of_mem _ hr', hdrop, hlt⟩
  · unfold recordAcceptKemGeneric isNoneAuthShCrResp StateT.run at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx; rw [hBundlesEq, hfind] at hx; dsimp only at hx
    rw [hdec] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro i hi; dsimp only at hi; rw [hInitEq] at hi; exact hV.1 i hi
    · intro r hr; dsimp only at hr; rw [hRecvCons] at hr; simp only [List.mem_cons] at hr
      rcases hr with rfl | hr_old
      · exact ⟨{ bIdx := spkBundleFlatIdx S k j, k := k.val, j := j.val,
                 pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
                 kemCt := hdr.kemCt, kemSs := ss },
               List.mem_cons_self, rfl, bundleSlotIndex_lt S k j⟩
      · rcases hV.2 r hr_old with ⟨r', hr', hdrop, hlt⟩
        exact ⟨r', List.mem_cons_of_mem _ hr', hdrop, hlt⟩
theorem runShCrInitiate4_validHybridShCr {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridShCrState S) (hV : ValidHybridShCr S hst)
    (x : AuthResponse × AuthHybridShCrState S)
    (hx : x ∈ support ((runShCrInitiate4 P (fun h : AuthHybridState S => h.base.principals)
      AuthResponse.noneResp (fun h => preCheckAuthSim S P sid u bundle m0 m1 h.base)
      sid bundle (finishAuthHybridG3Base S P sid bundle m0 m1)).run hst)) :
    ValidHybridShCr S x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := by
  rcases mem_support_runShCrInitiate4 P (fun h : AuthHybridState S => h.base.principals)
      AuthResponse.noneResp (fun h => preCheckAuthSim S P sid u bundle m0 m1 h.base)
      sid bundle (finishAuthHybridG3Base S P sid bundle m0 m1) hst x hx with
    ⟨rfl, _⟩ | ⟨uInfo, _, _, rfl | ⟨ekASk, ephASk, spqrCoins, ss, kemCt, out, hout, rfl⟩⟩
  · exact ⟨hV, Nat.le_succ _⟩
  · refine ⟨⟨?_, hV.2⟩, le_rfl⟩
    intro i hi; rcases hV.1 i hi with ⟨i', hi', hdrop, hlt⟩
    exact ⟨i', hi', hdrop, Nat.lt_succ_of_lt hlt⟩
  · rcases mem_support_finishAuthHybridG3Base S P sid bundle m0 m1 uInfo
        ekASk ephASk spqrCoins ss kemCt hst.base out hout with
      hnone | ⟨base', hsome, hInitCons, hRecvEq⟩
    · unfold applyShCrFinish; rw [hnone]; dsimp only; refine ⟨⟨?_, hV.2⟩, le_rfl⟩
      intro i hi; rcases hV.1 i hi with ⟨i', hi', hdrop, hlt⟩
      exact ⟨i', hi', hdrop, Nat.lt_succ_of_lt hlt⟩
    · unfold applyShCrFinish; rw [hsome]; dsimp only; refine ⟨⟨?_, ?_⟩, le_rfl⟩
      · intro i hi; dsimp only at hi; rw [hInitCons] at hi; simp only [List.mem_cons] at hi
        rcases hi with rfl | hi_old
        · exact ⟨{ sendIdx := hst.sendCount, sid := sid, pqspkPk := bundle.pqspkB,
                   kemCt := kemCt, kemSs := ss },
                 List.mem_cons_self, rfl, Nat.lt_succ_self _⟩
        · rcases hV.1 i hi_old with ⟨i', hi', hdrop, hlt⟩
          exact ⟨i', List.mem_cons_of_mem _ hi', hdrop, Nat.lt_succ_of_lt hlt⟩
      · intro r hr; dsimp only at hr; rw [hRecvEq] at hr; exact hV.2 r hr
theorem liftShCrBase_liftAuthBase_validHybridShCr {S : Setup}
    (m : StateT (AuthState S) ProbComp AuthResponse) (hst : AuthHybridShCrState S)
    (hV : ValidHybridShCr S hst) (x : AuthResponse × AuthHybridShCrState S)
    (hx : x ∈ support ((liftShCrBase (StateT.mk (fun h : AuthHybridState S =>
      (do
        let hst ← get; let st := hst.base
        if true && st.hasWonAuth then return AuthResponse.noneResp
        liftAuthBase m : StateT (AuthHybridState S) ProbComp AuthResponse).run
          (clearHybridWon h)))).run hst)) :
    ValidHybridShCr S x.2 ∧ x.2.sendCount = hst.sendCount := by
  dsimp only [liftShCrBase, StateT.run, StateT.mk] at hx
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
  rcases hx with ⟨y, hy, rfl⟩; change y ∈ support ((do
    let hst ← get; let st := hst.base
    if true && st.hasWonAuth then return AuthResponse.noneResp
    liftAuthBase m : StateT (AuthHybridState S) ProbComp AuthResponse).run
      (clearHybridWon hst.base)) at hy
  simp only [clearHybridWon, StateT.run_bind, StateT.run_get, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind] at hy
  unfold liftAuthBase at hy
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
  rcases hy with ⟨z, _, rfl⟩; exact ⟨hV, rfl⟩
theorem hasBadKemShCrAuth_imp_hasBadKemShCrRecords {S : Setup} (P : Primitives)
    (hst : AuthHybridShCrState S)
    (hV : ValidHybridShCr S hst) (hSend : hst.sendCount ≤ S.N_send_tot)
    (hBad : _root_.SignalPqxdh.Security.hasBadKemShCrAuth P hst.base = true) :
    _root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecords S P
      hst.initKemRecs hst.recvKemRecs = true := by
  unfold _root_.SignalPqxdh.Security.hasBadKemShCrAuth
    _root_.SignalPqxdh.Security.hasBadKemShCrRecords at hBad
  change hst.base.initKemRecs.any (fun i =>
    hst.base.recvKemRecs.any (fun r =>
      P.kemDecaps r.pqspkSk r.kemCt == some i.kemSs &&
      (r.kemCt != i.kemCt || i.pqspkPk != r.pqspkPk))) = true at hBad
  rw [List.any_eq_true] at hBad; rcases hBad with ⟨i, hi, hBadR⟩; rw [List.any_eq_true] at hBadR
  rcases hBadR with ⟨r, hr, hPred⟩; rcases hV.1 i hi with ⟨i', hi', rfl, hiLt⟩
  rcases hV.2 r hr with ⟨r', hr', rfl, hrLt⟩
  have hiTot : i'.sendIdx < S.N_send_tot := Nat.lt_of_lt_of_le hiLt hSend
  have hPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero (by omega)
  let idx := r'.bIdx * S.N_send_tot + i'.sendIdx
  have hIdxLt : idx < S.N_spk_tot * S.N_send_tot := by
    dsimp [idx]
    calc r'.bIdx * S.N_send_tot + i'.sendIdx
        < r'.bIdx * S.N_send_tot + S.N_send_tot := Nat.add_lt_add_left hiTot _
      _ = (r'.bIdx + 1) * S.N_send_tot := by ring
      _ ≤ S.N_spk_tot * S.N_send_tot := Nat.mul_le_mul_right _ hrLt
  have hDiv : idx / S.N_send_tot = r'.bIdx := by
    dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt hiTot, Nat.add_zero]
  have hMod : idx % S.N_send_tot = i'.sendIdx := by
    dsimp [idx]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiTot]
  rw [isKemShCrPair_eq_of_drop P i' r'] at hPred
  unfold _root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecords; rw [List.any_eq_true]
  refine ⟨idx, List.mem_range.mpr hIdxLt, ?_⟩
  unfold _root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecordsAt
  rw [hDiv, hMod, List.any_eq_true]; refine ⟨i', hi', ?_⟩
  simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true]; exact ⟨r', hr', by simp [hPred]⟩
/-! ## Hop `G0 → G3` assembly -/
theorem simulateQ_freezeImpl_mem_support_of_true
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {St α : Type}
    (hasWon : St → Bool) (defResp : ∀ q : ι, spec.Range q)
    (impl : QueryImpl spec (StateT St ProbComp))
    (oa : OracleComp (unifSpec + spec) α) (st : St) (hWon : hasWon st = true) :
    ∀ x ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
        freezeImpl hasWon defResp impl) oa).run st),
      x.2 = st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro x hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  | query_bind q k ih =>
    intro x hx
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      exact ih u st hWon x hx
    | inr gq =>
      rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
      simp only [freezeImpl, StateT.run_bind, StateT.run_get, pure_bind, hWon, ↓reduceIte,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ih (defResp gq) st hWon x hx
theorem simulateQ_mem_support_of_sticky {ι : Type} {spec : OracleSpec.{0, 0} ι} {St α : Type}
    (hasWon : St → Bool) (impl : QueryImpl spec (StateT St ProbComp))
    (hSticky : ∀ (q : ι) (st : St), hasWon st = true →
      ∀ x ∈ support ((impl q).run st), hasWon x.2 = true)
    (oa : OracleComp (unifSpec + spec) α) (st : St) (hWon : hasWon st = true) :
    ∀ x ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl) oa).run st),
      hasWon x.2 = true := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro x hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hWon
  | query_bind q k ih =>
    intro x hx
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      exact ih u st hWon x hx
    | inr gq =>
      rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
      exact ih y.1 y.2 (hSticky gq st hWon y hy) x hx
theorem evalDist_bind_eq_const_of_support {α : Type} (mx : ProbComp α)
    (f : α → ProbComp Bool) (c : ProbComp Bool) (h : ∀ x ∈ support mx, f x = c) :
    𝒟[mx >>= f] = 𝒟[c] := by
  have h_congr : 𝒟[mx >>= f] = 𝒟[mx >>= fun _ => c] :=
    OracleComp.evalDist_bind_congr_of_support mx f (fun _ => c) (fun x hx => by rw [h x hx])
  rw [h_congr, OracleComp.evalDist_bind_const]
theorem evalDist_simulateQ_freeze_hasWonAuth {ι : Type} {spec : OracleSpec.{0, 0} ι} {St α : Type}
    (hasWon : St → Bool) (defResp : ∀ q : ι, spec.Range q)
    (impl : QueryImpl spec (StateT St ProbComp)) (hSticky : ∀ (q : ι) (st : St), hasWon st = true →
      ∀ x ∈ support ((impl q).run st), hasWon x.2 = true)
    (post : α × St → ProbComp Bool) (c : ProbComp Bool)
    (hPost : ∀ x : α × St, hasWon x.2 = true → post x = c)
    (oa : OracleComp (unifSpec + spec) α) (st : St) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      impl) oa).run st >>= post] =
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      freezeImpl hasWon defResp impl) oa).run st >>= post] := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => rfl
  | query_bind q k ih =>
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st)
    | inr gq =>
      cases hWon : hasWon st
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
        have hEq : ((freezeImpl hasWon defResp impl gq).run st) = (impl gq).run st := by
          simp [freezeImpl, StateT.run_bind, StateT.run_get, pure_bind, hWon]
        rw [hEq]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun y _ => ih y.1 y.2)
      · refine (evalDist_bind_eq_const_of_support _ post c (fun x hx => ?_)).trans
          (evalDist_bind_eq_const_of_support _ post c (fun x hx => ?_)).symm
        · exact hPost x (simulateQ_mem_support_of_sticky hasWon impl hSticky _ st hWon x hx)
        · exact hPost x
            (simulateQ_freezeImpl_mem_support_of_true hasWon defResp impl _ st hWon x hx ▸ hWon)
theorem evalDist_simulateQ_bad_freeze_proj_le_unfrozen
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {St1 St2 α : Type}
    (proj : St1 → St2) (hasWon : St1 → Bool) (defResp : ∀ q : ι, spec.Range q)
    (impl1 : QueryImpl spec (StateT St1 ProbComp)) (impl2 : QueryImpl spec (StateT St2 ProbComp))
    (hComm : ∀ (q : ι) (st : St1), hasWon st = false →
      Prod.map id proj <$> (impl1 q).run st = (impl2 q).run (proj st))
    (bad : St2 → Bool) (hMono : ∀ (q : ι) (st2 : St2) (x : spec.Range q × St2),
      x ∈ support ((impl2 q).run st2) → bad st2 = true → bad x.2 = true)
    (oa : OracleComp (unifSpec + spec) α) (st : St1) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) +
      freezeImpl hasWon defResp impl1) oa).run st >>= fun (_, s1) => pure (bad (proj s1))] {true} ≤
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) +
      impl2) oa).run (proj st) >>= fun (_, s2) => pure (bad s2)] {true} := by
  have hMonoSim : ∀ (oa' : OracleComp (unifSpec + spec) α) (st2 : St2) (x : α × St2),
      x ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) +
        impl2) oa').run st2) → bad st2 = true → bad x.2 = true := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure a =>
      intro st2 x hx hB
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact hB
    | query_bind q k ih =>
      intro st2 x hx hB
      cases q with
      | inl uq =>
        rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
        exact ih u st2 x hx hB
      | inr gq =>
        rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
        exact ih y.1 y.2 x hx (hMono gq st2 y hy hB)
  rw [evalDist_bind_true_eq_probExpect_ite, evalDist_bind_true_eq_probExpect_ite]
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [simulateQ_pure, probExpect_pure]
  | query_bind q k ih =>
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl, probExpect_bind, probExpect_bind]
      exact probExpect_mono_of_support _ _ _ (fun u _ => ih u st)
    | inr gq =>
      cases hWon : hasWon st
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, probExpect_bind, probExpect_bind]
        have hFr : ((freezeImpl hasWon defResp impl1 gq).run st) = (impl1 gq).run st := by
          simp [freezeImpl, StateT.run_bind, StateT.run_get, pure_bind, hWon]
        rw [hFr, ← hComm gq st hWon, probExpect_map]
        exact probExpect_mono_of_support ((impl1 gq).run st) _ _ (fun ⟨out, st'⟩ _ => ih out st')
      · cases hBad : bad (proj st)
        · refine le_of_eq_of_le (probExpect_eq_zero_of_support _ _ (fun x hx => ?_)) zero_le
          have hst := simulateQ_freezeImpl_mem_support_of_true hasWon defResp impl1 _ st hWon x hx
          simp [hst, hBad]
        · refine (probExpect_const_le_of_support _ _ 1 (fun x _ => by split_ifs <;> simp)).trans
            (le_probExpect_const_of_support _ _ 1 (fun x hx => ?_))
          have hBad' := hMonoSim _ (proj st) x hx hBad; simp [hBad']
theorem evalDist_simulateQ_bad_freeze_le_unfrozen
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {St α : Type}
    (hasWon : St → Bool) (defResp : ∀ q : ι, spec.Range q)
    (impl : QueryImpl spec (StateT St ProbComp)) (bad : St → Bool)
    (hMono : ∀ (q : ι) (st : St) (x : spec.Range q × St),
      x ∈ support ((impl q).run st) → bad st = true → bad x.2 = true)
    (oa : OracleComp (unifSpec + spec) α) (st : St) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      freezeImpl hasWon defResp impl) oa).run st >>= fun (_, s1) => pure (bad s1)] {true} ≤
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      impl) oa).run st >>= fun (_, s2) => pure (bad s2)] {true} :=
  evalDist_simulateQ_bad_freeze_proj_le_unfrozen id hasWon defResp impl impl
    (fun q s _ => by simp [Prod.map_id]) bad hMono oa st
theorem runAuthSendWithProv_pres_hasWonAuth (S : Setup) (P : Primitives) (provFn : ProvFnType)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) :
    PreservesAt AuthState.hasWonAuth st (runAuthSendWithProv S P provFn sid u bundle m0 m1) := by
  unfold runAuthSendWithProv; dsimp only; prove_preserves_at
theorem pqxdhAuthImpl_recvOPK_pres_hasWonAuth (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : AuthState S) (hWon : st.hasWonAuth = true) :
    PreservesAt AuthState.hasWonAuth st (pqxdhAuthImpl true true S P (.recvOPK k j o msg)) := by
  unfold pqxdhAuthImpl; dsimp only
  repeat (first
    | with_reducible apply PreservesAt.pure
    | (rw [pure_bind])
    | with_reducible apply PreservesAt.get_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | ((with_reducible apply PreservesAt.set_bind); simp [hWon])
    | (split; try dsimp only))
theorem pqxdhAuthImpl_recvNoOPK_pres_hasWonAuth (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : AuthState S) (hWon : st.hasWonAuth = true) :
    PreservesAt AuthState.hasWonAuth st (pqxdhAuthImpl true true S P (.recvNoOPK k j l msg)) := by
  unfold pqxdhAuthImpl; dsimp only
  repeat (first
    | with_reducible apply PreservesAt.pure
    | (rw [pure_bind])
    | with_reducible apply PreservesAt.get_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | ((with_reducible apply PreservesAt.set_bind); simp [hWon])
    | (split; try dsimp only))
theorem pqxdhAuthWithProvImpl_hasWonAuth_sticky (S : Setup) (P : Primitives) (provFn : ProvFnType)
    (q : AuthQuery S) (st : AuthState S) (hWon : st.hasWonAuth = true) :
    ∀ x ∈ support ((pqxdhAuthWithProvImpl S P provFn q).run st), x.2.hasWonAuth = true := by
  have hPres : PreservesAt AuthState.hasWonAuth st (pqxdhAuthWithProvImpl S P provFn q) := by
    cases q with
    | sendOPK u i bundle m0 m1 =>
      unfold pqxdhAuthWithProvImpl; dsimp only
      split
      · exact PreservesAt.pure _ _ _
      · exact runAuthSendWithProv_pres_hasWonAuth S P provFn (.sendOPK u i) u bundle m0 m1 st
    | sendNoOPK u i bundle m0 m1 =>
      unfold pqxdhAuthWithProvImpl; dsimp only
      split
      · exact PreservesAt.pure _ _ _
      · exact runAuthSendWithProv_pres_hasWonAuth S P provFn (.sendNoOPK u i) u bundle m0 m1 st
    | recvOPK k j o msg => exact pqxdhAuthImpl_recvOPK_pres_hasWonAuth S P k j o msg st hWon
    | recvNoOPK k j l msg => exact pqxdhAuthImpl_recvNoOPK_pres_hasWonAuth S P k j l msg st hWon
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ =>
      unfold pqxdhAuthWithProvImpl pqxdhAuthImpl; dsimp only; prove_preserves_at
  intro x hx; rw [hPres x hx, hWon]
@[expose] def HybridRecsSub {S : Setup} (h h' : AuthHybridState S) : Prop :=
  (∀ i ∈ h.initKemRecs, i ∈ h'.initKemRecs) ∧ (∀ r ∈ h.recvKemRecs, r ∈ h'.recvKemRecs)
theorem runAuthHybridSendKosk_g3_sub (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (h : AuthHybridState S) : SatisfiesAt (HybridRecsSub h) h
      (runAuthHybridSendKosk .g3 true S P sid u bundle m0 m1) := by
  have h0 : HybridRecsSub h h := ⟨fun _ hi => hi, fun _ hr => hr⟩
  unfold runAuthHybridSendKosk; dsimp only [AuthHybridStage.idealFreshAead,
    AuthHybridStage.idealDrKey, AuthHybridStage.idealRk, AuthHybridStage.idealCk,
    AuthHybridStage.idealMsgKeys]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; apply SatisfiesAt.get_bind
  apply SatisfiesAt.ite_return _ _ _ _ h0; intro _; apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
  cases h.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact SatisfiesAt.pure _ _ _ h0
  | some p =>
    rcases p with ⟨_, uEntry⟩; dsimp only; apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
    apply SatisfiesAt.ite_return _ _ _ _ h0; intro _; apply SatisfiesAt.liftM_bind; intro ekASk
    apply SatisfiesAt.liftM_bind; intro kemCoins; apply SatisfiesAt.liftM_bind; intro ephASk
    apply SatisfiesAt.liftM_bind; intro spqrCoins; apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => exact SatisfiesAt.pure _ _ _ h0
    | some kp =>
      rcases kp with ⟨ss, kemCt⟩; dsimp only; apply SatisfiesAt.liftM_bind; rintro ⟨drKey, roCache'⟩
      apply SatisfiesAt.liftM_bind; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
      apply SatisfiesAt.set_bind
      cases P.spqrInitSend drKey.pqrKey spqrCoins with
      | none => exact SatisfiesAt.pure _ _ _ h0
      | some spqrTriple =>
        rcases spqrTriple with ⟨_, _, _⟩; dsimp only
        refine SatisfiesAt.set_of_pres (HybridRecsSub h) _ _
          ⟨fun _ hi => List.mem_cons_of_mem _ hi, fun _ hr => hr⟩ ?_
        intro x hx; split at hx <;>
          (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; rw [hx])
end Proofs.SignalPqxdh.Security
