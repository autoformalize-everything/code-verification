/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.RoKemHop -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Hop 4 (`G3 → G3.5`): `G3` with an Adversary `advRoLog`
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory OracleSpec OracleComp SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk

namespace Proofs.SignalPqxdh.Security

export _root_.SignalPqxdh.Security.RoKem (extractDh1 extractDh3 spkBundleFlatIdx)

@[expose] def badKeyIndFgAny4 {S : Setup} (P : Primitives) (maxLen : ℕ)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  badKeyIndFgAny P maxLen st advRoLog ||
  ((List.range S.N_send_tot).any fun sIdx =>
    (List.range S.N_id).any fun kIdx => badKeyIndFgDh2At P maxLen sIdx kIdx st advRoLog) ||
  ((List.range S.N_send_opk_tot).any fun sIdx =>
    (List.range S.N_opk_tot).any fun oIdx => badKeyIndFgDh4At P maxLen sIdx oIdx st advRoLog)

theorem probExpect_add_le_fg {α : Type} (mx : ProbComp α) (f g h : α → ℝ≥0∞)
    (hle : ∀ x, f x ≤ g x + h x) :
    probExpect mx f ≤ probExpect mx g + probExpect mx h := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  exact (MeasureTheory.lintegral_mono hle).trans_eq
    (MeasureTheory.lintegral_add_left Measurable.of_discrete _)

/-! ## Shared commutation and `find?_map` helpers -/

abbrev IsSimpleKeyIndQuery {S : Setup} (q : KeyIndQuery S) : Prop :=
  (∃ u, q = .initPrin u) ∨ (∃ u, q = .corruptIK u) ∨
  (∃ u j, q = .genSPK u j) ∨ (∃ u j o, q = .genOPK u j o) ∨
  q = .revealDhSecrets ∨ (∃ sk, q = .registerKey sk) ∨
  (∃ u j, q = .revealSpkSk u j)

theorem find?_map_of_pred_eq {α : Type} (f : α → α) (p : α → Bool)
    (hf : ∀ a, p (f a) = p a) : ∀ xs : List α, (xs.map f).find? p = (xs.find? p).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.find?_cons, hf]
    cases p x <;> [exact find?_map_of_pred_eq f p hf xs; rfl]

theorem pqxdhKeyIndImpl_commutes_simple {S : Setup} (P : Primitives)
    (f : KeyIndState S → KeyIndState S)
    (hPrin : ∀ st, (f st).principals = st.principals)
    (hSpk : ∀ st, (f st).spkBundles = st.spkBundles)
    (hOpk : ∀ st, (f st).opkEntries = st.opkEntries)
    (hAdv : ∀ st, (f st).advKeys = st.advKeys)
    (hSetPrin : ∀ st ps, { f st with principals := ps } = f { st with principals := ps })
    (hSetSpk : ∀ st bs, { f st with spkBundles := bs } = f { st with spkBundles := bs })
    (hSetOpk : ∀ st os, { f st with opkEntries := os } = f { st with opkEntries := os })
    (hSetAdv : ∀ st ks, { f st with advKeys := ks } = f { st with advKeys := ks })
    (q : KeyIndQuery S) (hSimple : IsSimpleKeyIndQuery q) (st : KeyIndState S) :
    (pqxdhKeyIndImpl true S P q).run (f st) = Prod.map id f <$> (pqxdhKeyIndImpl true S P q).run st := by
  rcases hSimple with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, o, rfl⟩ | rfl | ⟨sk, rfl⟩ | ⟨u, j, rfl⟩
  · unfold pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind, hPrin]
    split_ifs <;> simp [StateT.run_pure, StateT.run_set, StateT.run_monadLift,
      Prod.map, map_eq_bind_pure_comp, bind_assoc, hSetPrin]
  · unfold pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind, hPrin]
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;>
      simp [StateT.run_pure, StateT.run_set, Prod.map, hSetPrin]
  · unfold pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind, hSpk]
    split_ifs
    · simp [StateT.run_pure, Prod.map]
    · rw [hPrin]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure, Prod.map]
      | some _ =>
        have hP := hPrin st
        simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure,
          Prod.map, map_eq_bind_pure_comp, bind_assoc, ← hP, hSetSpk]
  · unfold pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind, hOpk]
    split_ifs
    · simp [StateT.run_pure, Prod.map]
    · simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure,
        Prod.map, map_eq_bind_pure_comp, bind_assoc, hSetOpk]
  · unfold pqxdhKeyIndImpl; simp [StateT.run_pure, Prod.map]
  · unfold pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind, hAdv]
    cases registerAdvKey P st.advKeys sk <;> simp [StateT.run_pure, StateT.run_set, Prod.map, hSetAdv]
  · unfold pqxdhKeyIndImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind, hSpk]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;>
      simp [StateT.run_pure, StateT.run_set, Prod.map, hSetSpk]

theorem liftShCrBase_commutes {S : Setup} {α : Type}
    (f : KeyIndState S → KeyIndState S) (m : StateT (KeyIndState S) ProbComp α)
    (hst : KeyIndShCrState S) (hm : m.run (f hst.base) = Prod.map id f <$> m.run hst.base) :
    (liftShCrBase m).run { hst with base := f hst.base } =
      Prod.map id (fun s : KeyIndShCrState S => { s with base := f s.base }) <$>
        (liftShCrBase m).run hst := by
  simp only [liftShCrBase, StateT.run] at hm ⊢
  rw [hm]
  simp [Prod.map, map_eq_bind_pure_comp, bind_assoc]

/-! ## Extended `G3` simulation with `advRoLog` -/

/-- Extended `KeyInd` state pairing `KeyIndShCrState S` with the adversary RO log `advRoLog`. -/
structure KeyIndAdvCutoffState (S : Setup) where
  shCr     : KeyIndShCrState S
  advRoLog : List Bytes := []

@[expose] def KeyIndAdvCutoffState.toFg {S : Setup} (hst : KeyIndAdvCutoffState S) :
    KeyIndFgCutoffState S :=
  { base := hst.shCr.base, advRoLog := hst.advRoLog }

@[expose] def liftKeyIndAdvShCr {S : Setup} {α : Type}
    (m : StateT (KeyIndShCrState S) ProbComp α) :
    StateT (KeyIndAdvCutoffState S) ProbComp α :=
  StateT.mk fun hst => do
    let (r, shCr') ← m.run hst.shCr
    return (r, { hst with shCr := shCr' })

theorem liftKeyIndAdvShCr_commutes {S : Setup} {α : Type}
    (f : KeyIndShCrState S → KeyIndShCrState S) (m : StateT (KeyIndShCrState S) ProbComp α)
    (hst : KeyIndAdvCutoffState S) (hm : m.run (f hst.shCr) = Prod.map id f <$> m.run hst.shCr) :
    (liftKeyIndAdvShCr m).run { hst with shCr := f hst.shCr } =
      Prod.map id (fun a : KeyIndAdvCutoffState S => { a with shCr := f a.shCr }) <$>
        (liftKeyIndAdvShCr m).run hst := by
  simp [liftKeyIndAdvShCr, StateT.run_mk, hm, Prod.map, map_eq_bind_pure_comp, bind_assoc]

/-- `G3` oracle implementation appending adversary `.roQuery` inputs to `advRoLog`. -/
@[expose] def pqxdhKeyIndAdvG3Impl (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndAdvCutoffState S) ProbComp)
  | .roQuery sec =>
    StateT.mk fun hst => do
      let (r, shCr') ← (pqxdhKeyIndShCrImpl false S P (.roQuery sec)).run hst.shCr
      return (r, { shCr := shCr', advRoLog := sec :: hst.advRoLog })
  | q => liftKeyIndAdvShCr (pqxdhKeyIndShCrImpl false S P q)

theorem liftKeyIndAdvShCr_shCr {S : Setup} {α : Type}
    (m : StateT (KeyIndShCrState S) ProbComp α) (hst : KeyIndAdvCutoffState S) :
    Prod.map id KeyIndAdvCutoffState.shCr <$> ((liftKeyIndAdvShCr m).run hst) = m.run hst.shCr := by
  simp [liftKeyIndAdvShCr, StateT.run_mk, Prod.map]

theorem pqxdhKeyIndAdvG3Impl_shCr {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndAdvCutoffState S) :
    Prod.map id KeyIndAdvCutoffState.shCr <$> ((pqxdhKeyIndAdvG3Impl S P q).run hst) =
      (pqxdhKeyIndShCrImpl false S P q).run hst.shCr := by
  cases q with
  | roQuery _ => simp [pqxdhKeyIndAdvG3Impl, StateT.run_mk, Prod.map]
  | _ => exact liftKeyIndAdvShCr_shCr _ hst

@[expose] def isKeyIndG3Abort {S : Setup} (P : Primitives) (finalHst : KeyIndShCrState S) : Bool :=
  let finalSt := finalHst.base
  let allTestedClean :=
    finalSt.sessions.all (fun s =>
      !s.tested || isKeyIndInitStillFresh P true finalSt.principals finalSt.spkBundles
        finalSt.respSessions s) &&
    finalSt.respSessions.all (fun r =>
      !r.tested || isKeyIndRespStillFresh P true finalSt.principals finalSt.spkBundles
        finalSt.sessions r)
  (((!allTestedClean || hasEcPkCollisionKeyInd P finalSt) || hasBadSigKeyInd finalSt) ||
    hasKemPkCollisionKeyInd finalSt) ||
   hasBadKemShCrRecords S P finalHst.initKemRecs finalHst.recvKemRecs

@[expose] def finalizeKeyIndG3 (S : Setup) (P : Primitives)
    (secb b' : Bool) (finalHst : KeyIndShCrState S) : ProbComp Bool :=
  if isKeyIndG3Abort P finalHst then $ᵗ Bool else pure (b' == secb)

@[expose] def finalizeKeyIndG3Post (S : Setup) (P : Primitives)
    (b' : Bool) (finalHst : KeyIndShCrState S) : ProbComp Bool :=
  if isKeyIndG3Abort P finalHst then $ᵗ Bool else pure b'

theorem evalDist_finalizeKeyIndG3_eq_post_beq (S : Setup) (P : Primitives)
    (secb b' : Bool) (finalHst : KeyIndShCrState S) :
    𝒟[finalizeKeyIndG3 S P secb b' finalHst] =
    𝒟[finalizeKeyIndG3Post S P b' finalHst >>= fun z => pure (secb == z)] := by
  unfold finalizeKeyIndG3 finalizeKeyIndG3Post
  split_ifs
  · cases secb
    · symm; simpa using ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))
    · simp
  · simp [Bool.beq_comm]

/-! ## Projection to `runKeyIndFgSim` -/

theorem pqxdhKeyIndAdvG3Impl_toFg {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndAdvCutoffState S) :
    Prod.map id KeyIndAdvCutoffState.toFg <$> ((pqxdhKeyIndAdvG3Impl S P q).run hst) =
      (pqxdhKeyIndFgImpl S P q).run hst.toFg := by
  cases q with
  | roQuery sec =>
    dsimp only [pqxdhKeyIndAdvG3Impl, pqxdhKeyIndFgImpl, KeyIndAdvCutoffState.toFg]
    rw [StateT.run_mk, StateT.run_mk, ← map_base_pqxdhKeyIndShCrImpl_false S P (.roQuery sec) hst.shCr]
    simp [Prod.map, KeyIndAdvCutoffState.toFg, map_eq_bind_pure_comp, bind_assoc]
  | _ =>
    dsimp only [pqxdhKeyIndAdvG3Impl, pqxdhKeyIndFgImpl, liftKeyIndAdvShCr, KeyIndAdvCutoffState.toFg]
    rw [StateT.run_mk, StateT.run_mk, ← map_base_pqxdhKeyIndShCrImpl_false S P _ hst.shCr]
    simp [Prod.map, KeyIndAdvCutoffState.toFg, map_eq_bind_pure_comp, bind_assoc]

/-! ## Branch runs and test-session implementation -/

@[expose] def withSecbBase {S : Setup} (b : Bool) (st : KeyIndState S) : KeyIndState S :=
  { st with secb := b }

@[expose] def withSecbShCr {S : Setup} (b : Bool) (hst : KeyIndShCrState S) : KeyIndShCrState S :=
  { hst with base := withSecbBase b hst.base }

@[expose] def withSecbAdv {S : Setup} (b : Bool) (hst : KeyIndAdvCutoffState S) : KeyIndAdvCutoffState S :=
  { hst with shCr := withSecbShCr b hst.shCr }

@[expose] def runKeyIndTestSession (testReal : Bool) (S : Setup) (sid : SessionId S) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if !isKeyIndSessionTestable st sid then return .noneResp
  match st.sessions.find? (fun e => e.sid == sid) with
  | some e =>
    set { st with sessions := st.sessions.map (fun s : KeyIndInitiatorEntry S =>
      if s.sid == sid then { s with tested := true } else s) }
    return .drKeyResp (if testReal then e.drKeyReal else e.drKeyRand)
  | none =>
    match st.respSessions.find? (fun r => r.sid == sid) with
    | none => return .noneResp
    | some r =>
      set { st with respSessions := st.respSessions.map (fun x : KeyIndRespEntry S =>
        if x.sid == sid then { x with tested := true } else x) }
      return .drKeyResp (if testReal then r.drKeyReal else r.drKeyRand)

@[expose] def pqxdhKeyIndAdvTestImpl (testReal : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndAdvCutoffState S) ProbComp)
  | .testSession sid => liftKeyIndAdvShCr (liftKeyIndShCrBase (runKeyIndTestSession testReal S sid))
  | q => pqxdhKeyIndAdvG3Impl S P q

private theorem runKeyIndTestSession_withSecbBase (testReal b : Bool) (S : Setup)
    (sid : SessionId S) (st : KeyIndState S) :
    (runKeyIndTestSession testReal S sid).run (withSecbBase b st) =
      Prod.map id (withSecbBase b) <$> (runKeyIndTestSession testReal S sid).run st := by
  unfold runKeyIndTestSession withSecbBase
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [show isKeyIndSessionTestable { st with secb := b } sid = isKeyIndSessionTestable st sid from rfl]
  rcases Bool.eq_false_or_eq_true (isKeyIndSessionTestable st sid) with hT | hT <;>
    simp only [hT, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · cases st.sessions.find? (fun e => e.sid == sid) with
    | some _ => simp [StateT.run_set, Prod.map]
    | none =>
      cases st.respSessions.find? (fun r => r.sid == sid) <;>
        simp [StateT.run_pure, StateT.run_set, Prod.map]
  · simp [StateT.run_pure, Prod.map]

private theorem recordKeyIndResp_withSecbBase {S : Setup} (b : Bool) (P : Primitives)
    (base : KeyIndRespEntry S) {st1 st2 : KeyIndState S} (hSt : st1 = withSecbBase b st2)
    (resp : KeyIndResponse) :
    ((recordKeyIndResp S P base).run st1 >>= fun p =>
        (pure resp : StateT (KeyIndState S) ProbComp KeyIndResponse).run p.2) =
      ((recordKeyIndResp S P base).run st2 >>= fun a =>
        Prod.map id (withSecbBase b) <$>
          (pure resp : StateT (KeyIndState S) ProbComp KeyIndResponse).run a.2) := by
  subst hSt; unfold recordKeyIndResp withSecbBase
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
  cases st2.sessions.find? (fun s => keyIndPartner P s base) <;>
    simp [StateT.run_bind, StateT.run_set, StateT.run_monadLift,
      Prod.map, map_eq_bind_pure_comp, bind_assoc]

private theorem pqxdhKeyIndImpl_withSecbBase_of_ne_testSession (b : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hNe : ∀ sid, q ≠ .testSession sid)
    (hNeInit1 : ∀ u i bundle, q ≠ .initiateOPK u i bundle)
    (hNeInit2 : ∀ u i bundle, q ≠ .initiateNoOPK u i bundle) (st : KeyIndState S) :
    (pqxdhKeyIndImpl true S P q).run (withSecbBase b st) =
      Prod.map id (withSecbBase b) <$> (pqxdhKeyIndImpl true S P q).run st := by
  have hSimple : IsSimpleKeyIndQuery q → _ :=
    fun hs => pqxdhKeyIndImpl_commutes_simple P (withSecbBase b)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q hs st
  have hRej : (pure KeyIndResponse.noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run
      { st with secb := b } =
      Prod.map id (withSecbBase b) <$>
        (pure KeyIndResponse.noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st := by
    simp [StateT.run_pure, Prod.map, withSecbBase]
  cases q with
  | testSession sid => exact False.elim (hNe sid rfl)
  | initiateOPK u i bundle => exact False.elim (hNeInit1 u i bundle rfl)
  | initiateNoOPK u i bundle => exact False.elim (hNeInit2 u i bundle rfl)
  | initPrin u => exact hSimple (Or.inl ⟨u, rfl⟩)
  | corruptIK u => exact hSimple (Or.inr (Or.inl ⟨u, rfl⟩))
  | genSPK u j => exact hSimple (Or.inr (Or.inr (Or.inl ⟨u, j, rfl⟩)))
  | genOPK u j o => exact hSimple (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, j, o, rfl⟩))))
  | revealDhSecrets => exact hSimple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | registerKey sk => exact hSimple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sk, rfl⟩))))))
  | revealSpkSk u j => exact hSimple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, j, rfl⟩))))))
  | acceptOPK k j o hdr =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only [withSecbBase]
    rcases Bool.eq_false_or_eq_true (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) with h1 | h1 <;>
      simp only [h1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    swap; · exact hRej
    rcases Bool.eq_false_or_eq_true (st.usedRecvOPK.contains (k.val, j.val, o.val)) with h2 | h2 <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · exact hRej
    rcases Bool.eq_false_or_eq_true (koskSenderOk P st.principals st.advKeys hdr.ikAPk) with h3 | h3 <;>
      simp only [h3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    swap; · exact hRej
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact hRej
    | some _ =>
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact hRej
      | some bp =>
        cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => exact hRej
        | some op =>
          dsimp only
          rcases Bool.eq_false_or_eq_true op.2.consumed with h4 | h4 <;> simp only [h4, Bool.false_eq_true, ↓reduceIte]
          · exact hRej
          cases Model.acceptKeys P _ with
          | none => exact hRej
          | some _ =>
            cases P.kemDecaps bp.2.pqspkSk hdr.kemCt with
            | none => exact hRej
            | some _ =>
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind, map_bind]
              refine bind_congr fun ⟨_, _⟩ => ?_
              cases findHonestPrincipal P st.principals hdr.ikAPk <;>
                (dsimp only; refine recordKeyIndResp_withSecbBase b P _ ?_ _; rfl)
  | acceptNoOPK k j l hdr =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only [withSecbBase]
    rcases Bool.eq_false_or_eq_true (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) with h1 | h1 <;>
      simp only [h1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    swap; · exact hRej
    rcases Bool.eq_false_or_eq_true (st.usedRecvNoOPK.contains (k.val, j.val, l.val)) with h2 | h2 <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · exact hRej
    rcases Bool.eq_false_or_eq_true (koskSenderOk P st.principals st.advKeys hdr.ikAPk) with h3 | h3 <;>
      simp only [h3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    swap; · exact hRej
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact hRej
    | some _ =>
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact hRej
      | some bp =>
        dsimp only
        cases Model.acceptKeys P _ with
        | none => exact hRej
        | some _ =>
          cases P.kemDecaps bp.2.pqspkSk hdr.kemCt with
          | none => exact hRej
          | some _ =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind, map_bind]
            refine bind_congr fun ⟨_, _⟩ => ?_
            cases findHonestPrincipal P st.principals hdr.ikAPk <;>
              (dsimp only; refine recordKeyIndResp_withSecbBase b P _ ?_ _; rfl)
  | revealSessionKey sid =>
    unfold pqxdhKeyIndImpl withSecbBase; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some _ => dsimp only; split_ifs <;> simp [StateT.run_pure, StateT.run_set, Prod.map]
    | none =>
      cases st.respSessions.find? (fun r => r.sid == sid) with
      | none => simp [StateT.run_pure, Prod.map]
      | some _ => dsimp only; split_ifs <;> simp [StateT.run_pure, StateT.run_set, Prod.map]
  | roQuery _ =>
    unfold pqxdhKeyIndImpl withSecbBase
    simp [StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
      StateT.run_pure, Prod.map, map_eq_bind_pure_comp, bind_assoc]

theorem liftShCrBase_withSecbShCr {S : Setup} {α : Type} (b : Bool)
    (m : StateT (KeyIndState S) ProbComp α) (hst : KeyIndShCrState S)
    (hm : m.run (withSecbBase b hst.base) = Prod.map id (withSecbBase b) <$> m.run hst.base) :
    (liftShCrBase m).run (withSecbShCr b hst) =
      Prod.map id (withSecbShCr b) <$> (liftShCrBase m).run hst :=
  liftShCrBase_commutes (withSecbBase b) m hst hm

private theorem runKeyIndShCrInitiate_false_withSecbShCr (b : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (hst : KeyIndShCrState S) :
    (runKeyIndShCrInitiate false S P sid u bundle).run (withSecbShCr b hst) =
      Prod.map id (withSecbShCr b) <$> (runKeyIndShCrInitiate false S P sid u bundle).run hst := by
  unfold runKeyIndShCrInitiate runShCrInitiate2; simp only [StateT.run]
  rw [show preCheckKeyInd S P sid u bundle (withSecbShCr b hst).base =
    preCheckKeyInd S P sid u bundle hst.base from rfl]
  cases preCheckKeyInd S P sid u bundle hst.base with
  | none => simp [Prod.map]
  | some uEntry =>
    dsimp only [withSecbShCr, withSecbBase]; simp only [map_bind]
    refine bind_congr fun ekASk => bind_congr fun kemCoins => ?_
    rcases Bool.eq_false_or_eq_true (checkBundleSigs P hst.base.principals bundle) with hSig | hSig <;>
      simp only [hSig, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp [Prod.map, withSecbShCr, withSecbBase]
      | some kp =>
        have hFin : finishKeyIndBase S P sid bundle uEntry ekASk kp.1 kp.2 (withSecbBase b hst.base) =
            Prod.map id (Option.map (withSecbBase b)) <$>
              finishKeyIndBase S P sid bundle uEntry ekASk kp.1 kp.2 hst.base := by
          unfold finishKeyIndBase withSecbBase; dsimp only; simp only [map_bind]
          refine bind_congr fun ⟨_, _⟩ => ?_
          cases keyIndPartnerRandKey? P hst.base.respSessions _ <;>
            simp [Prod.map, map_eq_bind_pure_comp, bind_assoc]
        change applyShCrFinish sid bundle.pqspkB kp.1 kp.2 (withSecbShCr b hst) <$>
          finishKeyIndBase S P sid bundle uEntry ekASk kp.1 kp.2 (withSecbBase b hst.base) = _
        rw [hFin, Functor.map_map, Functor.map_map]
        exact congrArg (· <$> _) (funext fun ⟨_, o⟩ => by cases o <;> rfl)
    · simp [Prod.map, withSecbShCr, withSecbBase]

private theorem pqxdhKeyIndShCrImpl_false_withSecbShCr_of_ne_testSession (b : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hNe : ∀ sid, q ≠ .testSession sid) (hst : KeyIndShCrState S) :
    (pqxdhKeyIndShCrImpl false S P q).run (withSecbShCr b hst) =
      Prod.map id (withSecbShCr b) <$> (pqxdhKeyIndShCrImpl false S P q).run hst := by
  cases q with
  | testSession sid => exact False.elim (hNe sid rfl)
  | initiateOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrImpl]; split_ifs
    · simp [StateT.run_pure, Prod.map]
    · exact runKeyIndShCrInitiate_false_withSecbShCr b S P (.sendOPK u i) u bundle hst
  | initiateNoOPK u i bundle =>
    dsimp only [pqxdhKeyIndShCrImpl]; split_ifs
    · simp [StateT.run_pure, Prod.map]
    · exact runKeyIndShCrInitiate_false_withSecbShCr b S P (.sendNoOPK u i) u bundle hst
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    unfold pqxdhKeyIndShCrImpl runShCrAcceptGeneric; simp only [StateT.run_bind, map_bind]
    rw [liftShCrBase_withSecbShCr b _ hst
      (pqxdhKeyIndImpl_withSecbBase_of_ne_testSession b S P _ (by simp) (by simp) (by simp) hst.base),
      bind_map_left]
    refine bind_congr fun ⟨out, h⟩ => ?_
    unfold recordAcceptKemGeneric; dsimp only [Prod.map, id]; simp only [StateT.run]
    split_ifs
    · simp [Prod.map]
    · rw [show (withSecbShCr b h).base.spkBundles = h.base.spkBundles from rfl]
      cases h.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp [Prod.map]
      | some bp => cases hDec : P.kemDecaps bp.2.pqspkSk hdr.kemCt <;> simp [hDec, Prod.map, withSecbShCr, withSecbBase]
  | genSPK u j =>
    unfold pqxdhKeyIndShCrImpl runKeyIndShCrGenSPK runShCrGenSPKGeneric
    exact liftShCrBase_withSecbShCr b _ hst
      (pqxdhKeyIndImpl_withSecbBase_of_ne_testSession b S P (.genSPK u j) (by simp) (by simp) (by simp) hst.base)
  | _ =>
    exact liftShCrBase_withSecbShCr b _ hst
      (pqxdhKeyIndImpl_withSecbBase_of_ne_testSession b S P _ (by simp) (by simp) (by simp) hst.base)

theorem liftKeyIndAdvShCr_withSecbAdv {S : Setup} (b : Bool)
    (m : StateT (KeyIndShCrState S) ProbComp KeyIndResponse) (hst : KeyIndAdvCutoffState S)
    (hm : m.run (withSecbShCr b hst.shCr) = Prod.map id (withSecbShCr b) <$> m.run hst.shCr) :
    (liftKeyIndAdvShCr m).run (withSecbAdv b hst) =
      Prod.map id (withSecbAdv b) <$> (liftKeyIndAdvShCr m).run hst :=
  liftKeyIndAdvShCr_commutes (withSecbShCr b) m hst hm

theorem pqxdhKeyIndAdvG3Impl_withSecbAdv_eq_testImpl (b : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndAdvCutoffState S) :
    (pqxdhKeyIndAdvG3Impl S P q).run (withSecbAdv b hst) =
      Prod.map id (withSecbAdv b) <$> (pqxdhKeyIndAdvTestImpl b S P q).run hst := by
  cases q with
  | testSession sid =>
    have hBase : (pqxdhKeyIndImpl true S P (.testSession sid)).run (withSecbBase b hst.shCr.base) =
        Prod.map id (withSecbBase b) <$> (runKeyIndTestSession b S sid).run hst.shCr.base := by
      rw [← runKeyIndTestSession_withSecbBase b b S sid hst.shCr.base]
      unfold pqxdhKeyIndImpl runKeyIndTestSession withSecbBase
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; rfl
    have hTest : (pqxdhKeyIndShCrImpl false S P (.testSession sid)).run (withSecbShCr b hst.shCr) =
        Prod.map id (withSecbShCr b) <$> (liftKeyIndShCrBase (runKeyIndTestSession b S sid)).run hst.shCr := by
      change (liftShCrBase (pqxdhKeyIndImpl true S P (.testSession sid))).run (withSecbShCr b hst.shCr) = _
      simp only [liftKeyIndShCrBase, liftShCrBase, StateT.run, withSecbShCr] at hBase ⊢
      rw [hBase]; simp [Prod.map, map_eq_bind_pure_comp, bind_assoc, withSecbShCr]
    dsimp only [pqxdhKeyIndAdvG3Impl, pqxdhKeyIndAdvTestImpl, liftKeyIndAdvShCr]
    simp [StateT.run_mk, withSecbAdv, hTest, Prod.map, map_eq_bind_pure_comp, bind_assoc]
  | roQuery sec =>
    dsimp only [pqxdhKeyIndAdvG3Impl, pqxdhKeyIndAdvTestImpl]
    have hShCr := pqxdhKeyIndShCrImpl_false_withSecbShCr_of_ne_testSession b S P (.roQuery sec) (by simp) hst.shCr
    simp [StateT.run_mk, withSecbAdv, hShCr, Prod.map, map_eq_bind_pure_comp, bind_assoc]
  | _ =>
    exact liftKeyIndAdvShCr_withSecbAdv b _ hst
      (pqxdhKeyIndShCrImpl_false_withSecbShCr_of_ne_testSession b S P _ (by simp) hst.shCr)

/-! ## Key/cache erasure invariance -/

@[expose] def eraseSessionKeys {S : Setup} (s : KeyIndInitiatorEntry S) : KeyIndInitiatorEntry S :=
  { s with drKeyReal := default, drKeyRand := default }

@[expose] def eraseRespKeys {S : Setup} (r : KeyIndRespEntry S) : KeyIndRespEntry S :=
  { r with drKeyReal := default, drKeyRand := default }

@[expose] def eraseStateKeysAndCache {S : Setup} (st : KeyIndState S) : KeyIndState S :=
  { st with
    secb         := true
    sessions     := st.sessions.map eraseSessionKeys
    respSessions := st.respSessions.map eraseRespKeys
    roCache      := [] }

@[expose] def eraseShCrKeysAndCache {S : Setup} (hst : KeyIndShCrState S) : KeyIndShCrState S :=
  { hst with base := eraseStateKeysAndCache hst.base }

theorem finalizeKeyIndG3_of_isKeyIndG3Abort (S : Setup) (P : Primitives)
    (secb b' : Bool) (finalHst : KeyIndShCrState S) (hAbort : isKeyIndG3Abort P finalHst = true) :
    finalizeKeyIndG3 S P secb b' finalHst = $ᵗ Bool := by
  simp [finalizeKeyIndG3, hAbort]

@[simp] theorem isKeyIndInitStillFresh_erase {S : Setup} (P : Primitives) (useRo : Bool)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    isKeyIndInitStillFresh P useRo principals spkBundles (respSessions.map eraseRespKeys)
      (eraseSessionKeys s) = isKeyIndInitStillFresh P useRo principals spkBundles respSessions s := by
  unfold isKeyIndInitStillFresh; rw [List.all_map]; rfl

@[simp] theorem isKeyIndRespStillFresh_erase {S : Setup} (P : Primitives) (useRo : Bool)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (sessions : List (KeyIndInitiatorEntry S)) (r : KeyIndRespEntry S) :
    isKeyIndRespStillFresh P useRo principals spkBundles (sessions.map eraseSessionKeys)
      (eraseRespKeys r) = isKeyIndRespStillFresh P useRo principals spkBundles sessions r := by
  unfold isKeyIndRespStillFresh; rw [List.any_map, List.all_map]; rfl

@[simp] theorem finalizeKeyIndG3_eraseShCrKeysAndCache (S : Setup) (P : Primitives)
    (secb b' : Bool) (finalHst : KeyIndShCrState S) :
    finalizeKeyIndG3 S P secb b' (eraseShCrKeysAndCache finalHst) = finalizeKeyIndG3 S P secb b' finalHst := by
  have hAbort : isKeyIndG3Abort P (eraseShCrKeysAndCache finalHst) = isKeyIndG3Abort P finalHst := by
    unfold isKeyIndG3Abort eraseShCrKeysAndCache hasEcPkCollisionKeyInd allHonestEcPksKeyInd
      allInitDh2sKeyInd hasBadSigKeyInd hasKemPkCollisionKeyInd HasKeyIndState.toKeyIndState
      instHasKeyIndStateKeyIndState eraseStateKeysAndCache
    dsimp only
    simp only [List.all_map, List.map_map, List.any_map, Function.comp_def,
      isKeyIndInitStillFresh_erase, isKeyIndRespStillFresh_erase]; rfl
  simp [finalizeKeyIndG3, hAbort]

@[simp] theorem badKeyIndFgAny4_eraseStateKeysAndCache {S : Setup} (P : Primitives)
    (maxLen : ℕ) (st : KeyIndState S) (advRoLog : List Bytes) :
    badKeyIndFgAny4 P maxLen (eraseStateKeysAndCache st) advRoLog = badKeyIndFgAny4 P maxLen st advRoLog := by
  have hFind : ∀ sIdx, (st.sessions.map eraseSessionKeys).find? (fun s => initSessionSlotIdx s.sid == sIdx) =
      (st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map eraseSessionKeys :=
    fun sIdx => find?_map_of_pred_eq eraseSessionKeys _ (fun _ => rfl) st.sessions
  have hDh1 : ∀ u b, badKeyIndFgDh1At P maxLen u b (eraseStateKeysAndCache st) advRoLog =
      badKeyIndFgDh1At P maxLen u b st advRoLog := fun _ _ => by
    unfold badKeyIndFgDh1At eraseStateKeysAndCache; dsimp only; simp only [← List.map_take, List.any_map]; rfl
  have hDh3 : ∀ s b, badKeyIndFgDh3At P maxLen s b (eraseStateKeysAndCache st) advRoLog =
      badKeyIndFgDh3At P maxLen s b st advRoLog := fun s b => by
    unfold badKeyIndFgDh3At eraseStateKeysAndCache; dsimp only; rw [hFind s]
    cases st.sessions.find? _ with
    | none => rfl
    | some _ => cases st.spkBundles.find? _ <;> rfl
  have hDh2 : ∀ s k, badKeyIndFgDh2At P maxLen s k (eraseStateKeysAndCache st) advRoLog =
      badKeyIndFgDh2At P maxLen s k st advRoLog := fun s k => by
    unfold badKeyIndFgDh2At eraseStateKeysAndCache; dsimp only; rw [hFind s]
    cases st.sessions.find? _ with
    | none => rfl
    | some _ => cases st.principals.find? _ <;> rfl
  have hDh4 : ∀ s o, badKeyIndFgDh4At P maxLen s o (eraseStateKeysAndCache st) advRoLog =
      badKeyIndFgDh4At P maxLen s o st advRoLog := fun s o => by
    unfold badKeyIndFgDh4At eraseStateKeysAndCache; dsimp only; rw [hFind s]
    cases st.sessions.find? _ with
    | none => rfl
    | some _ => cases st.opkEntries.find? _ <;> rfl
  simp only [badKeyIndFgAny4, badKeyIndFgAny, hDh1, hDh3, hDh2, hDh4]

end Proofs.SignalPqxdh.Security
