/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Session.AutoSessRestRam

/-!
# Input-Prepending Word-RAM Transducer Adapters (`PrependConstIds`)

**Not trusted.** Provides `(idA, idB)`-prepending black-box word-RAM adapters (`prependConstIds` on
`OracleRAMTransducer` and `prependConstIds2` on `TwoStageRAMTransducer`) with **0** `ReductionDsl`
imports:
1. Frozen constants & `IdentityKey × IdentityKey` bit-length (§1).
2. Unified `touched`-irrelevance & `shiftPC` relocation (§2).
3. Straight-line branch-free bit+word shift prelude (`prependBitsPrelude`) (§3).
4. Exact `OracleComp` `=` transfers for `runAdv`/`runCoin`/`runAdv2`/`runCoin2` (§4).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E.RAM (SessPrimArgs advWire advWire2 coinWire coinWire2 runAdv runAdv2
  runCoin runCoin2)
open MainSecurity (BitCodec Fits GameWireCodec OracleRAMTransducer RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep RAMTransducerMid TargetWireBridge
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec bitsToNat evalRAMPhase
  natFieldBits natToBits packBits ramInstrPreCost ramLoad ramRunPhase ramRunWithin ramStep
  ramStepWithin runRAMHandleLoop runRAMStage1Loop stepFuel wordsFor writeWords)
open MainSecurity.RAMBound (nativeWire)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow encode_bitVec_length)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_getElem packBits_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Session.AutoSessRestRam (ramRunWithin_straight runStraightData
  runStraightSafe runStraightTouched stepData stepSafe stepTouched)

namespace Computational.Proofs.WordRAM.Session.PrependConstIds

/-! ## §1. Frozen Constants & `IdentityKey` Bit-Lengths -/

/-- Exact encoded bit-length of `(idA, idB) : IdentityKey × IdentityKey` (`256 + 256 = 512`). -/
@[expose] def dynIdsBitLen : ℕ := 512
@[expose] def prependMaxXWords : ℕ := 64
@[expose] def prependMaxTouched : ℕ := 512
@[expose] def prependStepsCap : ℕ := 4096
@[expose] def prependDescBitsCap : ℕ := 65536

private theorem flatMap_encode_bv8_length :
    ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.length_append, encode_bitVec_length,
        flatMap_encode_bv8_length bs, List.length_cons]
      omega

@[simp] theorem encode_publicKey_length (pk : PublicKey) :
    (BitCodec.encode pk).length = 256 := by
  change (pk.bytes.toList.flatMap BitCodec.encode).length = 256
  rw [flatMap_encode_bv8_length, pk.bytes.toList_length]

@[simp] theorem encode_idKey_length (k : IdentityKey) :
    (BitCodec.encode k).length = 256 :=
  encode_publicKey_length k.publicKey

@[simp] theorem encode_idKeyPair_length (ids : IdentityKey × IdentityKey) :
    (BitCodec.encode ids).length = dynIdsBitLen := by
  change (BitCodec.encode ids.1 ++ BitCodec.encode ids.2).length = 512
  rw [List.length_append, encode_idKey_length, encode_idKey_length]

@[simp] theorem encode_pair_length {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length = (BitCodec.encode a).length + (BitCodec.encode b).length :=
  List.length_append

/-! ## §2. Unified `touched`-Irrelevance & `shiftPC` Program Relocation -/

section TouchedAndShift

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Shift jump and branch targets in a single instruction by `+ d`. -/
@[expose] def shiftInstr {r : ℕ} (d : ℕ) : RAMInstr r → RAMInstr r
  | .jump t => .jump (d + t)
  | .branch cnd t => .branch cnd (d + t)
  | i => i

/-- Relocate a `RAMProgram r` to start at PC `d`. -/
@[expose] def shiftPC {r : ℕ} (d : ℕ) (q : RAMProgram r) : RAMProgram r :=
  q.map (shiftInstr d)

@[simp] theorem shiftPC_length {r : ℕ} (d : ℕ) (q : RAMProgram r) :
    (shiftPC d q).length = q.length :=
  List.length_map _

@[simp] theorem ramInstrPreCost_shiftInstr {r : ℕ} (w : ℕ) (M : RAMMacros) (d : ℕ)
    (i : RAMInstr r) (regs : Fin r → ℕ) :
    ramInstrPreCost w M (shiftInstr d i) regs = ramInstrPreCost w M i regs := by
  cases i <;> rfl

/-- Shift `pc` by `+ d` and `time` by `+ t₀` in a `RAMStep`. -/
@[expose] def RAMStep.shift {r : ℕ} (d t₀ : ℕ) : RAMStep r → RAMStep r
  | .next c => .next { c with pc := d + c.pc, time := t₀ + c.time }
  | .halt out c => .halt out { c with pc := d + c.pc, time := t₀ + c.time }
  | .fault => .fault

private def shiftTouchCfg {r : ℕ} (d t₀ : ℕ) (T : Finset ℕ) (c : RAMCfg r) : RAMCfg r :=
  { c with pc := d + c.pc, time := t₀ + c.time, touched := T ∪ c.touched }

private def shiftTouchStep {r : ℕ} (d t₀ : ℕ) (T : Finset ℕ) : RAMStep r → RAMStep r
  | .next c => .next (shiftTouchCfg d t₀ T c)
  | .halt out c => .halt out (shiftTouchCfg d t₀ T c)
  | .fault => .fault

private theorem shiftPC_zero {r : ℕ} (q : RAMProgram r) : shiftPC 0 q = q := by
  unfold shiftPC
  have h : shiftInstr (r := r) 0 = id := funext fun i => by cases i <;> simp [shiftInstr]
  rw [h, List.map_id]

private theorem getElem?_shiftPC_append {r : ℕ} (p₁ q : RAMProgram r) (pc : ℕ) :
    (p₁ ++ shiftPC p₁.length q)[p₁.length + pc]? = Option.map (shiftInstr p₁.length) q[pc]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    shiftPC, List.getElem?_map]

private theorem ramStep_shiftTouch {r : ℕ} (w : ℕ) (M : RAMMacros)
    (p₁ q : RAMProgram r) (t₀ : ℕ) (T : Finset ℕ) (c : RAMCfg r) :
    ramStep (spec := spec) w M (p₁ ++ shiftPC p₁.length q) (shiftTouchCfg p₁.length t₀ T c) =
      shiftTouchStep p₁.length t₀ T <$> ramStep (spec := spec) w M q c := by
  unfold ramStep
  dsimp only [shiftTouchCfg]
  rw [getElem?_shiftPC_append]
  cases q[c.pc]? with
  | none => simp [shiftTouchStep]
  | some instr =>
      simp only [Option.map_some]
      cases instr with
      | const _ _ | bin _ _ _ _ =>
          dsimp only [shiftInstr]
          split_ifs <;> simp [shiftTouchStep, shiftTouchCfg, Nat.add_assoc]
      | copy _ _ | load _ _ | store _ _ | jump _ =>
          simp [shiftInstr, shiftTouchStep, shiftTouchCfg, Nat.add_assoc]
      | branch _ _ =>
          dsimp only [shiftInstr]
          split_ifs <;> first | contradiction | simp [shiftTouchStep, shiftTouchCfg, Nat.add_assoc]
      | rand _ _ =>
          dsimp only [shiftInstr]; simp only [map_bind]
          refine bind_congr fun _ => ?_
          split_ifs <;> simp [shiftTouchStep, shiftTouchCfg, Nat.add_assoc]
      | query _ _ _ _ =>
          dsimp only [shiftInstr]
          split_ifs
          · cases BitCodec.decode (α := spec.Domain) _ with
            | none => simp [shiftTouchStep]
            | some _ =>
                simp only [map_bind]
                refine bind_congr fun _ => ?_
                split_ifs <;> simp [shiftTouchStep, shiftTouchCfg, Nat.add_assoc, Finset.union_assoc]
          · simp [shiftTouchStep]
      | «macro» _ _ _ _ _ =>
          dsimp only [shiftInstr]
          split_ifs
          · simp only [map_bind]
            refine bind_congr fun opt => ?_
            cases opt with
            | none => simp [shiftTouchStep]
            | some _ =>
                dsimp only
                split_ifs <;> simp [shiftTouchStep, shiftTouchCfg, Nat.add_assoc, Finset.union_assoc]
          · simp [shiftTouchStep]
      | halt _ _ =>
          dsimp only [shiftInstr]
          split_ifs <;> simp [shiftTouchStep, shiftTouchCfg, Nat.add_assoc, Finset.union_assoc]

private theorem ramStepWithin_shiftTouch {r : ℕ} (w : ℕ) (M : RAMMacros)
    (p₁ q : RAMProgram r) (maxTime t₀ : ℕ) (T : Finset ℕ) (c : RAMCfg r) :
    ramStepWithin (spec := spec) w M (t₀ + maxTime) (p₁ ++ shiftPC p₁.length q)
        (shiftTouchCfg p₁.length t₀ T c) =
      shiftTouchStep p₁.length t₀ T <$> ramStepWithin (spec := spec) w M maxTime q c := by
  unfold ramStepWithin
  have hpc : (shiftTouchCfg p₁.length t₀ T c).pc = p₁.length + c.pc := rfl
  have htm : (shiftTouchCfg p₁.length t₀ T c).time = t₀ + c.time := rfl
  have hrg : (shiftTouchCfg p₁.length t₀ T c).data.regs = c.data.regs := rfl
  rw [hpc, htm, hrg, getElem?_shiftPC_append]
  cases q[c.pc]? with
  | none => simp [shiftTouchStep]
  | some instr =>
      simp only [Option.map_some, ramInstrPreCost_shiftInstr, Nat.add_assoc,
        Nat.add_le_add_iff_left]
      split_ifs
      · rw [ramStep_shiftTouch, bind_map_left, map_bind]
        refine bind_congr fun st => ?_
        cases st with
        | next _ | halt _ _ =>
            dsimp only [shiftTouchStep, shiftTouchCfg]
            simp only [Nat.add_le_add_iff_left]
            split_ifs <;> simp [shiftTouchStep, shiftTouchCfg]
        | fault => simp [shiftTouchStep]
      · simp [shiftTouchStep]

private theorem ramRunWithin_shiftTouch {r : ℕ} (w : ℕ) (M : RAMMacros)
    (p₁ q : RAMProgram r) (maxTime t₀ : ℕ) (T : Finset ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunWithin (spec := spec) w M (p₁ ++ shiftPC p₁.length q) (t₀ + maxTime) fuel
          (shiftTouchCfg p₁.length t₀ T c) =
        (Option.map fun (out, c') => (out, shiftTouchCfg p₁.length t₀ T c')) <$>
          ramRunWithin (spec := spec) w M q maxTime fuel c
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin, ramStepWithin_shiftTouch, bind_map_left, map_bind]
      refine bind_congr fun st => ?_
      cases st with
      | next c' => exact ramRunWithin_shiftTouch w M p₁ q maxTime t₀ T fuel c'
      | halt _ _ | fault => simp [shiftTouchStep]

private theorem ramRunWithin_unionTouched {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (maxTime fuel : ℕ) (c : RAMCfg r) (T : Finset ℕ) :
    ramRunWithin (spec := spec) w M p maxTime fuel { c with touched := T ∪ c.touched } =
      (Option.map fun (out, c') => (out, { c' with touched := T ∪ c'.touched })) <$>
        ramRunWithin (spec := spec) w M p maxTime fuel c := by
  simpa [shiftPC_zero, shiftTouchCfg] using
    ramRunWithin_shiftTouch (spec := spec) w M [] p maxTime 0 T fuel c

private theorem ramRunPhase_unionTouched {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) (snap : RAMSnapshot r) (T : Finset ℕ) (bs : List Bool) :
    ramRunPhase (spec := spec) w M p fuel ⟨snap.data, T ∪ snap.touched⟩ bs =
      (Option.map fun (out, c') => (out, { c' with touched := T ∪ c'.touched })) <$>
        ramRunPhase (spec := spec) w M p fuel snap bs := by
  unfold ramRunPhase ramLoad; dsimp only
  split_ifs
  · simpa only [Finset.union_assoc] using ramRunWithin_unionTouched (spec := spec) w M p fuel fuel
      ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
        0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩ T
  · simp

private theorem evalRAMPhase_data_eq_empty {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool) :
    ((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel snap bs) =
      ((fun res => (res.1, res.2.data)) <$>
        evalRAMPhase (spec := spec) w M p fuel ⟨snap.data, ∅⟩ bs) := by
  have h := ramRunPhase_unionTouched (spec := spec) w M p fuel ⟨snap.data, ∅⟩ snap.touched bs
  have hsnap : (⟨snap.data, snap.touched ∪ ∅⟩ : RAMSnapshot r) = snap := by cases snap; simp
  rw [hsnap] at h
  unfold evalRAMPhase
  rw [h, bind_map_left, map_bind, map_bind]
  exact bind_congr fun opt => by cases opt <;> simp

theorem evalRAMPhase_data_congr {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r} (hdata : snap₁.data = snap₂.data) (bs : List Bool) :
    ((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel snap₁ bs) =
      ((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel snap₂ bs) := by
  rw [evalRAMPhase_data_eq_empty, evalRAMPhase_data_eq_empty (snap := snap₂), hdata]

private theorem evalRAMPhase_fst_congr {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r} (hdata : snap₁.data = snap₂.data) (bs : List Bool) :
    (Prod.fst <$> evalRAMPhase (spec := spec) w M p fuel snap₁ bs) =
      (Prod.fst <$> evalRAMPhase (spec := spec) w M p fuel snap₂ bs) := by
  simpa [Functor.map_map] using
    congrArg (Functor.map Prod.fst) (evalRAMPhase_data_congr (spec := spec) w M p fuel hdata bs)

private theorem evalPhase_bind_data_congr {r : ℕ} {α : Type}
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ) (bs : List Bool)
    {snap₁ snap₂ : RAMSnapshot r} (hdata : snap₁.data = snap₂.data)
    (K : List Bool × RAMSnapshot r → OracleComp (unifSpec + spec) α)
    (hK : ∀ b s, K (b, s) = K (b, ⟨s.data, ∅⟩)) :
    (evalRAMPhase (spec := spec) w M p fuel snap₁ bs >>= K) =
      (evalRAMPhase (spec := spec) w M p fuel snap₂ bs >>= K) := by
  let F : List Bool × RAMData r → OracleComp (unifSpec + spec) α := fun q => K (q.1, ⟨q.2, ∅⟩)
  have hS : ∀ s, (evalRAMPhase (spec := spec) w M p fuel s bs >>= K) =
      (((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel s bs) >>= F) :=
    fun s => by rw [bind_map_left]; exact bind_congr fun q => hK q.1 q.2
  rw [hS snap₁, hS snap₂, evalRAMPhase_data_congr w M p fuel hdata bs]

end TouchedAndShift

section LoopDataCongr

private theorem runRAMHandleLoop_data_congr {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r}, snap₁.data = snap₂.data →
      ((fun res => (res.1, res.2.data)) <$>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap₁) =
      ((fun res => (res.1, res.2.data)) <$>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap₂) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ hdata; simp [runRAMHandleLoop, hdata]
  | query_bind q cont ih =>
      intro fuel snap₁ snap₂ hdata
      cases q with
      | inl _ =>
          simp only [runRAMHandleLoop, OracleComp.construct_query_bind, map_bind]
          exact bind_congr fun coin => ih coin fuel hdata
      | inr t =>
          cases fuel with
          | zero => simp [runRAMHandleLoop, hdata]
          | succ fuel' =>
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, map_bind]
              exact evalPhase_bind_data_congr w M handleP (tStep t) (game.encQ t) hdata
                (fun p => (fun res => (res.1, res.2.data)) <$>
                  runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                    (cont (game.decR t p.1)) fuel' p.2)
                (fun b s => ih (game.decR t b) fuel' (snap₁ := s) (snap₂ := ⟨s.data, ∅⟩) rfl)

private def clearMidTouched {ιG : Type} {G : OracleSpec ιG} {aOut : Type} {r : ℕ} :
    RAMTransducerMid G aOut r → RAMTransducerMid G aOut r
  | .done b snap => .done b ⟨snap.data, ∅⟩
  | .paused t snap cont => .paused t ⟨snap.data, ∅⟩ cont

private theorem eval2Kernel_clearMidTouched {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : ℕ) :
    R.eval2Kernel wd M w mid x₂ qFuel₂ =
      R.eval2Kernel wd M w (clearMidTouched mid) x₂ qFuel₂ := by
  have hFin : ∀ b (s : RAMSnapshot R.r),
      (evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin s (w.cAOut.encode b ++ w.cIn₂.encode x₂) >>=
        fun p => pure (w.cOut.decodeOut p.1)) =
      (evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin ⟨s.data, ∅⟩
        (w.cAOut.encode b ++ w.cIn₂.encode x₂) >>= fun p => pure (w.cOut.decodeOut p.1)) := fun b s => by
    simpa only [Functor.map_map, bind_pure_comp] using congrArg (Functor.map w.cOut.decodeOut)
      (evalRAMPhase_fst_congr (spec := W_chal₂) wd M R.finishP R.tFin (snap₁ := s)
        (snap₂ := ⟨s.data, ∅⟩) rfl (w.cAOut.encode b ++ w.cIn₂.encode x₂))
  cases mid with
  | done b snap => exact hFin b snap
  | paused t snap cont =>
      unfold TwoStageRAMTransducer.eval2Kernel clearMidTouched; dsimp only
      refine evalPhase_bind_data_congr (spec := W_chal₂) wd M R.resumeP R.tRes (w.cIn₂.encode x₂)
        (snap₁ := snap) (snap₂ := ⟨snap.data, ∅⟩) rfl _ fun respBits s => ?_
      let K : aOut × RAMData R.r → OracleComp (unifSpec + W_chal₂) Out := fun bd =>
        evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin ⟨bd.2, ∅⟩
          (w.cAOut.encode bd.1 ++ w.cIn₂.encode x₂) >>= fun p => pure (w.cOut.decodeOut p.1)
      have hL : ∀ s₀ : RAMSnapshot R.r,
          (runRAMHandleLoop (W_chal := W_chal₂) wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game)
            w.game w.cAOut (cont (w.game.decR t respBits)) qFuel₂ s₀ >>= fun bs =>
              evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin bs.2
                (w.cAOut.encode bs.1 ++ w.cIn₂.encode x₂) >>= fun p => pure (w.cOut.decodeOut p.1)) =
          (((fun res => (res.1, res.2.data)) <$>
            runRAMHandleLoop (W_chal := W_chal₂) wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game)
              w.game w.cAOut (cont (w.game.decR t respBits)) qFuel₂ s₀) >>= K) := fun s₀ => by
        rw [bind_map_left]; exact bind_congr fun bs => hFin bs.1 bs.2
      rw [hL s, hL ⟨s.data, ∅⟩,
        runRAMHandleLoop_data_congr wd M R.handlePostP _ w.game w.cAOut _ qFuel₂
          (snap₁ := s) (snap₂ := ⟨s.data, ∅⟩) rfl]

private theorem runRAMStage1Loop_clearMid_congr {ιG ιW₁ : Type} {G : OracleSpec ιG}
    {W_chal₁ : OracleSpec ιW₁} {Ch aOut : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r}, snap₁.data = snap₂.data →
      ((fun res => (res.1, clearMidTouched res.2)) <$>
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
          oa fuel snap₁) =
      ((fun res => (res.1, clearMidTouched res.2)) <$>
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
          oa fuel snap₂) := by
  have hDone : ∀ (b : aOut) {s₁ s₂ : RAMSnapshot r}, s₁.data = s₂.data →
      ((fun res => (res.1, clearMidTouched res.2)) <$>
        (evalRAMPhase (spec := W_chal₁) w M chDoneP tCD s₁ (cAOut.encode b) >>=
          fun p => pure (cCh.decodeOut p.1, (RAMTransducerMid.done b p.2 : RAMTransducerMid G aOut r)))) =
      ((fun res => (res.1, clearMidTouched res.2)) <$>
        (evalRAMPhase (spec := W_chal₁) w M chDoneP tCD s₂ (cAOut.encode b) >>=
          fun p => pure (cCh.decodeOut p.1, (RAMTransducerMid.done b p.2 : RAMTransducerMid G aOut r)))) := by
    intro b s₁ s₂ hd
    simp only [map_bind, map_pure, clearMidTouched]
    exact evalPhase_bind_data_congr (spec := W_chal₁) w M chDoneP tCD (cAOut.encode b) hd _ fun _ _ => rfl
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ _ _ hd; exact hDone b hd
  | query_bind q cont ih =>
      intro fuel snap₁ snap₂ hdata
      cases q with
      | inl _ =>
          simp only [runRAMStage1Loop, OracleComp.construct_query_bind, map_bind]
          exact bind_congr fun coin => ih coin fuel hdata
      | inr t =>
          cases fuel with
          | zero => exact hDone cAOut.defaultVal hdata
          | succ fuel' =>
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, map_bind]
              refine evalPhase_bind_data_congr (spec := W_chal₁) w M handlePreP (tPre t) (game.encQ t)
                hdata _ fun outBits s => ?_
              cases outBits with
              | nil => exact ih (game.decR t []) fuel' rfl
              | cons b rest =>
                  cases b with
                  | true => simp [clearMidTouched]
                  | false => exact ih (game.decR t rest) fuel' rfl

end LoopDataCongr

/-! ## §3. Bit-Packing Algebra & Straight-Line `prependBitsPrelude` -/

section BitPackAlgebra

theorem bitsToNat_append : ∀ (a b : List Bool),
    bitsToNat (a ++ b) = bitsToNat a + 2 ^ a.length * bitsToNat b
  | [], _ => by simp [bitsToNat]
  | _ :: xs, b => by
      simp only [List.cons_append, bitsToNat, bitsToNat_append xs b, List.length_cons, Nat.pow_succ]
      ring

private theorem bitsToNat_take_and (s : List Bool) (r : ℕ) :
    bitsToNat (s.take r) = (bitsToNat s) &&& (2 ^ r - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : r ≤ s.length
  · have hlen : (s.take r).length = r := List.length_take_of_le h
    have hlt : bitsToNat (s.take r) < 2 ^ r := by
      have := bitsToNat_lt_two_pow (s.take r); rwa [hlen] at this
    conv_rhs => rw [← List.take_append_drop r s, bitsToNat_append, hlen, Nat.mul_comm (2 ^ r)]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [List.take_of_length_le (by omega)]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (bitsToNat_lt_two_pow s)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem bitsToNat_drop_shr (s : List Bool) (r : ℕ) :
    bitsToNat (s.drop r) = (bitsToNat s) >>> r := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : r ≤ s.length
  · have hlen : (s.take r).length = r := List.length_take_of_le h
    have hlt : bitsToNat (s.take r) < 2 ^ r := by
      have := bitsToNat_lt_two_pow (s.take r); rwa [hlen] at this
    conv_rhs => rw [← List.take_append_drop r s, bitsToNat_append, hlen, Nat.mul_comm (2 ^ r)]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [List.drop_of_length_le (by omega), bitsToNat]
    exact (Nat.div_eq_of_lt (lt_of_lt_of_le (bitsToNat_lt_two_pow s)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem bitsToNat_or_shl (a b : List Bool) {rB : ℕ} (hcase : a.length = rB ∨ b = []) :
    bitsToNat (a ++ b) = bitsToNat a ||| ((bitsToNat b) <<< rB) := by
  rcases hcase with hlen | rfl
  · rw [bitsToNat_append, hlen]
    have hor := Nat.shiftLeft_add_eq_or_of_lt (a := bitsToNat b) (hlen ▸ bitsToNat_lt_two_pow a)
    rw [Nat.shiftLeft_eq] at hor
    rw [Nat.mul_comm, Nat.add_comm, hor, Nat.shiftLeft_eq, Nat.or_comm]
  · simp [bitsToNat]

private def packedMem (w : ℕ) (bs : List Bool) : ℕ → ℕ
  | 0 => bs.length
  | i + 1 => bitsToNat ((bs.drop (i * w)).take w)

private theorem len_le_mul_of_wordsFor_le {w n k : ℕ} (hw : 0 < w) (h : wordsFor w n ≤ k) :
    n ≤ k * w := by
  by_contra hlt
  have h2 : k + 1 ≤ wordsFor w n := by
    simp only [wordsFor, Nat.ne_of_gt hw, ↓reduceIte]
    have := Nat.div_le_div_right (c := w) (show w + k * w ≤ n + w - 1 by omega)
    rwa [Nat.add_mul_div_right _ _ hw, Nat.div_self hw, Nat.add_comm] at this
  omega

private theorem writeWords_zero_packBits_eq {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    writeWords (fun _ => 0) 0 (bs.length :: packBits w bs) = packedMem w bs := by
  funext addr
  cases addr with
  | zero => simp [writeWords, packedMem]
  | succ i =>
      by_cases hi : i < (packBits w bs).length
      · have hin : 0 ≤ i + 1 ∧ i + 1 < 0 + (bs.length :: packBits w bs).length := by simp; omega
        simp only [writeWords, hin, and_self, ↓reduceIte, Nat.sub_zero, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          packBits_getElem bs i hi]
        rfl
      · have hout : ¬(0 ≤ i + 1 ∧ i + 1 < 0 + (bs.length :: packBits w bs).length) := by simp; omega
        simp only [writeWords, hout, ↓reduceIte]
        have hlen : bs.length ≤ i * w :=
          len_le_mul_of_wordsFor_le hw (by rw [packBits_length hw] at hi; omega)
        simp [packedMem, List.drop_of_length_le hlen, bitsToNat]

private theorem packedMem_lt_two_pow {w : ℕ} (bs : List Bool) (i : ℕ) :
    packedMem w bs (i + 1) < 2 ^ w :=
  lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

private theorem packedMem_full_prefix {w : ℕ} (idsBits xBits : List Bool) {m : ℕ}
    (hm : (m + 1) * w ≤ idsBits.length) :
    packedMem w (idsBits ++ xBits) (m + 1) = bitsToNat ((idsBits.drop (m * w)).take w) := by
  dsimp only [packedMem]
  have h1 : m * w + w ≤ idsBits.length := by rwa [Nat.succ_mul] at hm
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem packedMem_aligned_shift {w : ℕ} (idsBits xBits : List Bool) {qW : ℕ}
    (hL : idsBits.length = qW * w) (k : ℕ) :
    packedMem w (idsBits ++ xBits) (qW + k + 1) = packedMem w xBits (k + 1) := by
  dsimp only [packedMem]
  rw [show (qW + k) * w = idsBits.length + k * w by rw [Nat.add_mul, hL], List.drop_append,
    List.drop_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.nil_append]

private theorem packedMem_unaligned_zero {w : ℕ} (idsBits xBits : List Bool) {qW rB : ℕ}
    (hL : idsBits.length = qW * w + rB) (hrB : rB < w) :
    packedMem w (idsBits ++ xBits) (qW + 1) =
      bitsToNat (idsBits.drop (qW * w)) |||
        (((packedMem w xBits 1) &&& (2 ^ (w - rB) - 1)) <<< rB) := by
  dsimp only [packedMem]
  rw [Nat.zero_mul, List.drop_zero,
    List.drop_append_of_le_length (by omega : qW * w ≤ idsBits.length)]
  have htail : (idsBits.drop (qW * w)).length = rB := by simp [hL]
  have htake : (idsBits.drop (qW * w) ++ xBits).take w =
      idsBits.drop (qW * w) ++ (xBits.take w).take (w - rB) := by
    rw [List.take_append, htail, List.take_of_length_le (by omega),
      List.take_take, Nat.min_eq_left (by omega)]
  rw [htake, bitsToNat_or_shl _ _ (Or.inl htail), bitsToNat_take_and]

private theorem packedMem_unaligned_succ {w : ℕ} (idsBits xBits : List Bool) {qW rB : ℕ}
    (hL : idsBits.length = qW * w + rB) (hrB : rB < w) (k : ℕ) :
    packedMem w (idsBits ++ xBits) (qW + (k + 1) + 1) =
      ((packedMem w xBits (k + 1)) >>> (w - rB)) |||
        (((packedMem w xBits (k + 2)) &&& (2 ^ (w - rB) - 1)) <<< rB) := by
  dsimp only [packedMem]
  have hoff : (qW + (k + 1)) * w = idsBits.length + (k * w + (w - rB)) := by
    rw [Nat.add_mul, Nat.succ_mul, hL]; omega
  rw [hoff, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.nil_append]
  let s := xBits.drop (k * w)
  have hs1 : (xBits.drop ((k + 1) * w)).take w = (s.drop w).take w := by
    simp only [s, List.drop_drop, Nat.succ_mul]
  have hdrop : xBits.drop (k * w + (w - rB)) = s.drop (w - rB) := by simp only [s, List.drop_drop]
  rw [show (xBits.drop (k * w)).take w = s.take w from rfl, hs1, hdrop]
  by_cases hlen : w ≤ s.length
  · have hsplit : s.drop (w - rB) = (s.take w).drop (w - rB) ++ s.drop w := by
      conv_lhs => rw [← List.take_append_drop w s]
      rw [List.drop_append_of_le_length (by simp; omega)]
    have hl1 : ((s.take w).drop (w - rB)).length = rB := by simp [hlen]; omega
    have htake : (s.drop (w - rB)).take w =
        (s.take w).drop (w - rB) ++ ((s.drop w).take w).take (w - rB) := by
      rw [hsplit, List.take_append, hl1, List.take_of_length_le (by omega),
        List.take_take, Nat.min_eq_left (by omega)]
    rw [htake, bitsToNat_or_shl _ _ (Or.inl hl1), bitsToNat_drop_shr,
      bitsToNat_take_and ((s.drop w).take w) (w - rB)]
  · have hle : s.length ≤ w := by omega
    have hdEmpty : s.drop w = [] := List.drop_of_length_le hle
    have htake : (s.drop (w - rB)).take w =
        (s.take w).drop (w - rB) ++ ((s.drop w).take w).take (w - rB) := by
      rw [hdEmpty, List.take_of_length_le (by simp; omega : (s.drop (w - rB)).length ≤ w),
        List.take_of_length_le hle]; simp
    rw [htake, bitsToNat_or_shl (rB := rB) _ _ (Or.inr (by simp [hdEmpty])),
      bitsToNat_drop_shr, bitsToNat_take_and ((s.drop w).take w) (w - rB)]

end BitPackAlgebra

section PreludeProg

@[expose] def rg0 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨0, by omega⟩
@[expose] def rg1 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨1, by omega⟩
@[expose] def rg2 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨2, by omega⟩
@[expose] def rg3 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨3, by omega⟩
@[expose] def rg4 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨4, by omega⟩
@[expose] def rg5 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨5, by omega⟩

@[expose] def copyWordsDesc {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) : ℕ → RAMProgram r
  | 0 => []
  | k + 1 =>
      [ .const (rg0 hr) (1 + k), .load (rg1 hr) (rg0 hr),
        .const (rg0 hr) (1 + qW + k), .store (rg0 hr) (rg1 hr) ] ++ copyWordsDesc hr qW k

@[expose] def shiftWordsDesc {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) : ℕ → RAMProgram r
  | 0 => []
  | k' + 1 =>
      [ .const (rg0 hr) (1 + (k' + 1)), .load (rg1 hr) (rg0 hr),
        .bin .and (rg1 hr) (rg1 hr) (rg3 hr), .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
        .const (rg0 hr) (1 + k'), .load (rg2 hr) (rg0 hr),
        .bin .shiftRight (rg2 hr) (rg2 hr) (rg5 hr), .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
        .const (rg0 hr) (1 + qW + (k' + 1)), .store (rg0 hr) (rg1 hr) ] ++
      shiftWordsDesc hr qW k'

@[expose] def shiftWordZero {r : ℕ} (hr : 6 ≤ r) (qW tailWord : ℕ) : RAMProgram r :=
  [ .const (rg0 hr) 1, .load (rg1 hr) (rg0 hr),
    .bin .and (rg1 hr) (rg1 hr) (rg3 hr), .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
    .const (rg2 hr) tailWord, .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
    .const (rg0 hr) (1 + qW), .store (rg0 hr) (rg1 hr) ]

@[expose] def writeIdsFullWords {r : ℕ} (hr : 6 ≤ r) (w : ℕ) (idsBits : List Bool) :
    ℕ → RAMProgram r
  | 0 => []
  | m + 1 =>
      [ .const (rg0 hr) (1 + m),
        .const (rg1 hr) (bitsToNat ((idsBits.drop (m * w)).take w)),
        .store (rg0 hr) (rg1 hr) ] ++ writeIdsFullWords hr w idsBits m

@[expose] def finalizePrelude {r : ℕ} (hr : 6 ≤ r) (L : ℕ) : RAMProgram r :=
  [ .const (rg0 hr) 0, .load (rg1 hr) (rg0 hr), .const (rg2 hr) L,
    .bin .add (rg1 hr) (rg2 hr) (rg1 hr), .store (rg0 hr) (rg1 hr),
    .const (rg0 hr) 0, .const (rg1 hr) 0, .const (rg2 hr) 0,
    .const (rg3 hr) 0, .const (rg4 hr) 0, .const (rg5 hr) 0 ]

/-- Straight-line branch-free prelude prepending `idsBits` to `xBits` (`wordsFor w |xBits| ≤ maxXWords`)
in `mem[0..]` and resetting all registers to `0`. -/
@[expose] def prependBitsPrelude {r : ℕ} (hr : 6 ≤ r) (w : ℕ) (idsBits : List Bool)
    (maxXWords : ℕ := prependMaxXWords) : RAMProgram r :=
  let L := idsBits.length
  let qW := L / w
  let rB := L % w
  let body : RAMProgram r :=
    if rB = 0 then copyWordsDesc hr qW maxXWords
    else
      [ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ] ++
      shiftWordsDesc hr qW maxXWords ++
      shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))
  body ++ writeIdsFullWords hr w idsBits qW ++ finalizePrelude hr L

@[simp] theorem copyWordsDesc_length {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) :
    ∀ n, (copyWordsDesc hr qW n).length = 4 * n
  | 0 => rfl
  | k + 1 => by simp [copyWordsDesc, copyWordsDesc_length hr qW k]; omega

@[simp] theorem shiftWordsDesc_length {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) :
    ∀ n, (shiftWordsDesc hr qW n).length = 10 * n
  | 0 => rfl
  | k + 1 => by simp [shiftWordsDesc, shiftWordsDesc_length hr qW k]; omega

@[simp] theorem writeIdsFullWords_length {r : ℕ} (hr : 6 ≤ r) (w : ℕ) (idsBits : List Bool) :
    ∀ m, (writeIdsFullWords hr w idsBits m).length = 3 * m
  | 0 => rfl
  | m + 1 => by simp [writeIdsFullWords, writeIdsFullWords_length hr w idsBits m]; omega

section DetSteps

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem fits_mono' {w a b : ℕ} (hb : Fits w b) (hab : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt hab hb

private theorem subAt_root {r : ℕ} (sub rest : RAMProgram r) : ProgAt (sub ++ rest) 0 sub := by
  intro i hi
  rw [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem exec_descLoop {r w maxTime s : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (P : ℕ → RAMProgram r) (blk : ℕ → RAMProgram r) (Inv : ℕ → RAMCfg r → Prop)
    (hCons : ∀ k, P (k + 1) = blk k ++ P k) (hLen : ∀ k, (blk k).length = s)
    (hStep : ∀ k c, Inv (k + 1) c → runStraightSafe w (blk k) c.data ∧
      Inv k { c with pc := c.pc + s, data := runStraightData (blk k) c.data,
                     time := c.time + s, touched := runStraightTouched (blk k) c.data c.touched }) :
    ∀ n off fuel c, ProgAt p off (P n) → c.pc = off → c.time + s * n ≤ maxTime → Inv n c →
      ∃ c', ramRunWithin (spec := spec) w M p maxTime (fuel + s * n) c =
          ramRunWithin (spec := spec) w M p maxTime fuel c' ∧
        c'.pc = off + s * n ∧ c'.time = c.time + s * n ∧ c'.queries = c.queries ∧ Inv 0 c'
  | 0, off, _, c, _, hpc, _, hInv => ⟨c, by simp, by omega, by omega, rfl, hInv⟩
  | k + 1, off, fuel, c, hSub, hpc, hTime, hInv => by
      have hMul : s * (k + 1) = s * k + s := Nat.mul_succ s k
      rw [hCons k] at hSub
      obtain ⟨hHead, hTail⟩ := ProgAt.split_append hSub
      obtain ⟨hSafe, hInv1⟩ := hStep k c hInv
      have hExec := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
        (p := p) (blk k) (fuel + s * k) c (hpc ▸ hHead) hSafe (by rw [hLen k]; omega)
      let c1 : RAMCfg r :=
        { c with pc := c.pc + s, data := runStraightData (blk k) c.data,
                 time := c.time + s, touched := runStraightTouched (blk k) c.data c.touched }
      rw [hLen k] at hExec hTail
      obtain ⟨c', hc', hpc', htm', hq', hInv0⟩ :=
        exec_descLoop (maxTime := maxTime) (s := s) P blk Inv hCons hLen hStep k (off + s) fuel c1 hTail
          (by dsimp [c1]; omega) (by dsimp [c1]; omega) hInv1
      refine ⟨c', ?_, by omega, by dsimp [c1] at htm'; omega, hq', hInv0⟩
      rw [show fuel + s * (k + 1) = fuel + s * k + s by omega]
      exact hExec.trans hc'

private theorem or_shl_fits {w rB a vHi : ℕ} (hrB : rB < w) (ha : a < 2 ^ rB) :
    let m := vHi &&& (2 ^ (w - rB) - 1)
    Fits w m ∧ Fits w (m <<< rB) ∧ Fits w (a ||| (m <<< rB)) := by
  intro m
  have hm : m < 2 ^ (w - rB) := by
    dsimp [m]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 2 ^ (w - rB) * 2 ^ rB = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrB)]
  have hshl : m <<< rB < 2 ^ w := by
    rw [Nat.shiftLeft_eq, ← hpow]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos rB)
  have hor : a ||| (m <<< rB) < 2 ^ w := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, ← hpow]
    calc m * 2 ^ rB + a < m * 2 ^ rB + 2 ^ rB := by omega
      _ = (m + 1) * 2 ^ rB := by ring
      _ ≤ 2 ^ (w - rB) * 2 ^ rB := Nat.mul_le_mul_right _ hm
  exact ⟨lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)), hshl, hor⟩

private theorem shr_lt_two_pow {w rB v : ℕ} (hrB : rB < w) (hv : v < 2 ^ w) :
    v >>> (w - rB) < 2 ^ rB := by
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (w - rB) * 2 ^ rB = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrB)]
  exact Nat.div_lt_of_lt_mul (by rwa [hpow])

private theorem rg_ne {r : ℕ} (rg : Fin r) {i : ℕ} (hi : i < r) (h : i < rg.val) :
    rg ≠ ⟨i, hi⟩ := fun heq => by subst heq; exact Nat.ne_of_gt h rfl

private theorem exec_straight_step {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (blk : RAMProgram r) (off fuel : ℕ) (c : RAMCfg r)
    (hSub : ProgAt p off blk) (hpc : c.pc = off) (hSafe : runStraightSafe w blk c.data)
    (hTime : c.time + blk.length ≤ maxTime) :
    let c' : RAMCfg r :=
      { c with pc := off + blk.length, data := runStraightData blk c.data,
               time := c.time + blk.length, touched := runStraightTouched blk c.data c.touched }
    ramRunWithin (spec := spec) w M p maxTime (fuel + blk.length) c =
      ramRunWithin (spec := spec) w M p maxTime fuel c' := by
  simpa [hpc] using ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
    (p := p) blk fuel c (hpc ▸ hSub) hSafe hTime

private theorem prependBitsPrelude_exec_empty {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w) (M : RAMMacros)
    (idsBits xBits : List Bool) (maxXWords : ℕ) (q : RAMProgram r) (tInit : ℕ)
    (hxWords : wordsFor w xBits.length ≤ maxXWords)
    (hFitTot : Fits w (idsBits.length + xBits.length))
    (hFitAddr : Fits w (2 + idsBits.length / w + maxXWords)) :
    let pre := prependBitsPrelude hr w idsBits maxXWords
    let d := pre.length
    let c_tgt0 : RAMCfg r :=
      ⟨0, ⟨(RAMData.zero r).regs,
        writeWords (fun _ => 0) 0 ((idsBits ++ xBits).length :: packBits w (idsBits ++ xBits))⟩,
        0, 0, ∅⟩
    ramLoad w (RAMSnapshot.empty r) (idsBits ++ xBits) =
      some { c_tgt0 with touched := ∅ ∪ Finset.range ((packBits w (idsBits ++ xBits)).length + 1) } ∧
    ∃ T_pre : Finset ℕ,
      ramRunPhase (spec := spec) w M (pre ++ shiftPC d q) (d + tInit) (RAMSnapshot.empty r) xBits =
        (Option.map fun (out, c') =>
          (out, shiftTouchCfg d d T_pre c')) <$>
          ramRunWithin (spec := spec) w M q tInit tInit c_tgt0 := by
  intro pre d c_tgt0
  have hw0 : 0 < w := by omega
  let L := idsBits.length; let qW := L / w; let rB := L % w
  have hL : idsBits.length = qW * w + rB := by
    dsimp [qW, rB, L]; rw [Nat.mul_comm]; exact (Nat.div_add_mod idsBits.length w).symm
  have hrB_lt : rB < w := Nat.mod_lt L hw0
  have hFitA : Fits w (2 + qW + maxXWords) := hFitAddr
  have hFitXLen : Fits w xBits.length := lt_of_le_of_lt (Nat.le_add_left _ _) hFitTot
  have hFitXPack : Fits w ((packBits w xBits).length + 1) := by
    rw [packBits_length hw0]; exact fits_mono' hFitA (by linarith [hxWords, Nat.zero_le qW])
  have hxlen : xBits.length ≤ maxXWords * w := len_le_mul_of_wordsFor_le hw0 hxWords
  have hFitAllPack : Fits w ((packBits w (idsBits ++ xBits)).length + 1) := by
    rw [packBits_length hw0, List.length_append]
    have hwf : wordsFor w (idsBits.length + xBits.length) ≤ qW + maxXWords + 1 := by
      simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte]
      have hnum : idsBits.length + xBits.length + w - 1 ≤ (qW + maxXWords + 1) * w + (w - 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact le_trans (Nat.div_le_div_right hnum) (by
        rw [Nat.add_comm _ (w - 1), Nat.add_mul_div_right _ _ hw0,
          Nat.div_eq_of_lt (by omega), Nat.zero_add])
    exact fits_mono' hFitA (by omega)
  have hLoadAll : ramLoad w (RAMSnapshot.empty r) (idsBits ++ xBits) =
      some { c_tgt0 with touched := ∅ ∪ Finset.range ((packBits w (idsBits ++ xBits)).length + 1) } := by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, hFitTot, hFitAllPack, c_tgt0]
  refine ⟨hLoadAll, ?_⟩
  let bodyProg : RAMProgram r :=
    if rB = 0 then copyWordsDesc hr qW maxXWords
    else
      [ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ] ++
      shiftWordsDesc hr qW maxXWords ++
      shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))
  have hSubPre : ProgAt (pre ++ shiftPC d q) 0
      ((bodyProg ++ writeIdsFullWords hr w idsBits qW) ++ finalizePrelude hr L) :=
    subAt_root pre (shiftPC d q)
  obtain ⟨hSub12, hSubFin⟩ := ProgAt.split_append hSubPre
  obtain ⟨hSubBody, hSubFull⟩ := ProgAt.split_append hSub12
  let c0 : RAMCfg r :=
    ⟨0, ⟨(RAMData.zero r).regs, writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)⟩,
      0, 0, ∅ ∪ Finset.range ((packBits w xBits).length + 1)⟩
  have hLoadX : ramLoad w (RAMSnapshot.empty r) xBits = some c0 := by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, hFitXLen, hFitXPack, c0]
  have hc0_mem : c0.data.mem = packedMem w xBits := writeWords_zero_packBits_eq hw0 xBits
  have hd_split : d = bodyProg.length + 3 * qW + 11 := by
    simp [d, pre, prependBitsPrelude, bodyProg, rB, qW, L, finalizePrelude]; omega
  have hZeroHi : ∀ (off : ℕ) (a : ℕ), idsBits.length ≤ (qW + off) * w →
      1 + qW + maxXWords + off ≤ a → packedMem w xBits a = packedMem w (idsBits ++ xBits) a := by
    intro off a hIdsLe ha
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    have hi1 : xBits.length ≤ i * w := le_trans hxlen (Nat.mul_le_mul_right w (by omega))
    have hi2 : (idsBits ++ xBits).length ≤ i * w := by
      rw [List.length_append]
      have := Nat.mul_le_mul_right w (by omega : qW + off + maxXWords ≤ i)
      rw [Nat.add_mul] at this; omega
    simp [packedMem, List.drop_of_length_le hi1, List.drop_of_length_le hi2, bitsToNat]
  -- 1. Execute `bodyProg`
  have hBodyExec : ∃ cB : RAMCfg r,
      ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit)
          ((tInit + 11 + 3 * qW) + bodyProg.length) c0 =
        ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit)
          (tInit + 11 + 3 * qW) cB ∧
      cB.pc = bodyProg.length ∧ cB.time = bodyProg.length ∧ cB.queries = 0 ∧
      (∀ rg : Fin r, rg.val ≥ 6 → cB.data.regs rg = 0) ∧
      cB.data.mem 0 = xBits.length ∧
      (∀ addr, 1 + qW ≤ addr → cB.data.mem addr = packedMem w (idsBits ++ xBits) addr) := by
    by_cases hrB0 : rB = 0
    · have hbLen : bodyProg.length = 4 * maxXWords := by simp [bodyProg, hrB0]
      have hL0 : idsBits.length = qW * w := by change L = _; omega
      rw [hbLen]
      let InvC : ℕ → RAMCfg r → Prop := fun k c =>
        k ≤ maxXWords ∧ (∀ rg : Fin r, rg.val ≥ 6 → c.data.regs rg = 0) ∧
        (∀ a < 1 + k, c.data.mem a = packedMem w xBits a) ∧
        (∀ a, 1 + qW + k ≤ a → c.data.mem a = packedMem w (idsBits ++ xBits) a)
      obtain ⟨cB, hcB, hpcB, htmB, hqB, _, hrgB, hLoB, hHiB⟩ :=
        exec_descLoop (spec := spec) (w := w) (maxTime := d + tInit) (s := 4) (M := M)
          (p := pre ++ shiftPC d q) (copyWordsDesc hr qW)
          (fun k => [.const (rg0 hr) (1 + k), .load (rg1 hr) (rg0 hr),
                     .const (rg0 hr) (1 + qW + k), .store (rg0 hr) (rg1 hr)])
          InvC (fun _ => rfl) (fun _ => rfl)
          (fun k c ⟨hk, hrg, hLo, hHi⟩ =>
            ⟨⟨fits_mono' hFitA (by omega), trivial, fits_mono' hFitA (by omega), trivial, trivial⟩,
             by omega,
             fun rg h6 => by
               simp [runStraightData, stepData, RAMData.set, rg0, rg1,
                 rg_ne rg (by omega : 0 < r) (by omega), rg_ne rg (by omega : 1 < r) (by omega), hrg rg h6],
             fun a ha => by
               simp [runStraightData, stepData, RAMData.set, rg0, rg1, Function.update,
                 show a ≠ 1 + qW + k by omega, hLo a (by omega)],
             fun a ha => by
               simp only [runStraightData, stepData, RAMData.set, rg0, rg1, Function.update,
                 Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte]
               by_cases heq : a = 1 + qW + k
               · subst heq; simp only [↓reduceDIte]
                 rw [hLo (1 + k) (by omega), Nat.add_comm 1 k, show 1 + qW + k = qW + k + 1 by omega]
                 exact (packedMem_aligned_shift idsBits xBits hL0 k).symm
               · simp [heq, hHi a (by omega)]⟩)
          maxXWords 0 (tInit + 11 + 3 * qW) c0 (by simpa [bodyProg, hrB0] using hSubBody) rfl
          (by dsimp [c0]; omega)
          ⟨le_rfl, fun _ _ => rfl, fun a _ => by rw [hc0_mem],
           fun a ha => by rw [hc0_mem]; exact hZeroHi 0 a (by simpa using hL0.le) (by omega)⟩
      exact ⟨cB, hcB, by omega, by dsimp [c0] at htmB; omega, hqB, hrgB,
        by rw [hLoB 0 (by omega)]; rfl, fun a ha => hHiB a (by omega)⟩
    · have hbLen : bodyProg.length = 3 + 10 * maxXWords + 8 := by
        simp [bodyProg, hrB0, shiftWordZero]; omega
      rw [hbLen]
      have hSubU : ProgAt (pre ++ shiftPC d q) 0
          (([ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ] ++
            shiftWordsDesc hr qW maxXWords) ++
            shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))) := by
        simpa [bodyProg, hrB0, List.append_assoc] using hSubBody
      obtain ⟨hSub12U, hSubZ⟩ := ProgAt.split_append hSubU
      obtain ⟨hSubSet, hSubSW⟩ := ProgAt.split_append hSub12U
      have hfMask : Fits w (2 ^ (w - rB) - 1) := by
        have h1 : 2 ^ (w - rB) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 0 < 2 ^ (w - rB) := Nat.two_pow_pos _; unfold Fits; omega
      let F0 := (tInit + 11 + 3 * qW) + 8 + 10 * maxXWords
      let blkSet : RAMProgram r :=
        [ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ]
      have hExecSet := exec_straight_step (spec := spec) (w := w) (maxTime := d + tInit) (M := M)
        blkSet 0 F0 c0 hSubSet rfl
        ⟨hfMask, lt_trans hrB_lt Nat.lt_two_pow_self,
         lt_of_le_of_lt (by omega) Nat.lt_two_pow_self, trivial⟩ (by dsimp [c0, blkSet]; omega)
      let cs3 : RAMCfg r :=
        { c0 with pc := 0 + blkSet.length, data := runStraightData blkSet c0.data,
                  time := c0.time + blkSet.length, touched := runStraightTouched blkSet c0.data c0.touched }
      have hcs3_r : cs3.data.regs (rg3 hr) = 2 ^ (w - rB) - 1 ∧ cs3.data.regs (rg4 hr) = rB ∧
          cs3.data.regs (rg5 hr) = w - rB := by
        refine ⟨?_, ?_, ?_⟩ <;> simp [cs3, blkSet, runStraightData, stepData, RAMData.set, rg3, rg4, rg5, Function.update]
      let InvS : ℕ → RAMCfg r → Prop := fun k c =>
        k ≤ maxXWords ∧ (∀ rg : Fin r, rg.val ≥ 6 → c.data.regs rg = 0) ∧
        c.data.regs (rg3 hr) = 2 ^ (w - rB) - 1 ∧ c.data.regs (rg4 hr) = rB ∧
        c.data.regs (rg5 hr) = w - rB ∧
        (∀ a ≤ 1 + k, c.data.mem a = packedMem w xBits a) ∧
        (∀ a, 2 + qW + k ≤ a → c.data.mem a = packedMem w (idsBits ++ xBits) a)
      obtain ⟨cS, hcS, hpcS, htmS, hqS, _, hrgS, hr3S, hr4S, hr5S, hLoS, hHiS⟩ :=
        exec_descLoop (spec := spec) (w := w) (maxTime := d + tInit) (s := 10) (M := M)
          (p := pre ++ shiftPC d q) (shiftWordsDesc hr qW)
          (fun k' => [.const (rg0 hr) (1 + (k' + 1)), .load (rg1 hr) (rg0 hr),
                      .bin .and (rg1 hr) (rg1 hr) (rg3 hr), .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
                      .const (rg0 hr) (1 + k'), .load (rg2 hr) (rg0 hr),
                      .bin .shiftRight (rg2 hr) (rg2 hr) (rg5 hr), .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
                      .const (rg0 hr) (1 + qW + (k' + 1)), .store (rg0 hr) (rg1 hr)])
          InvS (fun _ => rfl) (fun _ => rfl)
          (fun k' c ⟨hk, hrg, hr3, hr4, hr5, hLo, hHi⟩ => by
            have hLoK : c.data.mem (1 + k') = packedMem w xBits (k' + 1) := by
              rw [hLo _ (by omega), Nat.add_comm]
            have hShrLt : c.data.mem (1 + k') >>> (w - rB) < 2 ^ rB :=
              shr_lt_two_pow hrB_lt (hLoK ▸ packedMem_lt_two_pow xBits k')
            obtain ⟨hfAnd, hfShl, hfOr⟩ :=
              or_shl_fits (vHi := c.data.mem (1 + (k' + 1))) hrB_lt hShrLt
            have hfShr : Fits w (c.data.mem (1 + k') >>> (w - rB)) :=
              lt_of_lt_of_le hShrLt (Nat.pow_le_pow_right (by decide) (by omega))
            let blkS : RAMProgram r :=
              [.const (rg0 hr) (1 + (k' + 1)), .load (rg1 hr) (rg0 hr),
               .bin .and (rg1 hr) (rg1 hr) (rg3 hr), .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
               .const (rg0 hr) (1 + k'), .load (rg2 hr) (rg0 hr),
               .bin .shiftRight (rg2 hr) (rg2 hr) (rg5 hr), .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
               .const (rg0 hr) (1 + qW + (k' + 1)), .store (rg0 hr) (rg1 hr)]
            have hPres3 : ∀ rg : Fin r, rg.val ≥ 3 →
                (runStraightData blkS c.data).regs rg = c.data.regs rg := fun rg h3 => by
              simp [blkS, runStraightData, stepData, RAMData.set, rg0, rg1, rg2,
                rg_ne rg (by omega : 0 < r) (by omega), rg_ne rg (by omega : 1 < r) (by omega),
                rg_ne rg (by omega : 2 < r) (by omega)]
            dsimp only [rg3] at hr3; dsimp only [rg4] at hr4; dsimp only [rg5] at hr5
            refine ⟨?_, by omega, fun rg h6 => (hPres3 rg (by omega)).trans (hrg rg h6),
              (hPres3 (rg3 hr) (by simp [rg3])).trans hr3,
              (hPres3 (rg4 hr) (by simp [rg4])).trans hr4,
              (hPres3 (rg5 hr) (by simp [rg5])).trans hr5, ?_, ?_⟩
            · simp only [runStraightSafe, stepSafe, stepData, RAMData.set, RAMBinOp.eval,
                rg0, rg1, rg2, rg3, rg4, rg5, Function.update, hr3, hr4, hr5,
                Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and]
              exact ⟨fits_mono' hFitA (by omega), hfAnd, hfShl, fits_mono' hFitA (by omega),
                hfShr, hfOr, fits_mono' hFitA (by omega)⟩
            · intro a ha
              simp [runStraightData, stepData, RAMData.set, RAMBinOp.eval, rg0, rg1, rg2, rg3, rg4,
                rg5, Function.update, show a ≠ 1 + qW + (k' + 1) by omega, hLo a (by omega)]
            · intro a ha
              simp only [runStraightData, stepData, RAMData.set, RAMBinOp.eval, rg0, rg1, rg2, rg3,
                rg4, rg5, Function.update, hr3, hr4, hr5, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte]
              by_cases heq : a = 1 + qW + (k' + 1)
              · subst heq; simp only [↓reduceDIte, hLo (1 + k') (by omega), hLo (1 + (k' + 1)) (by omega)]
                rw [show 1 + k' = k' + 1 by omega, show 1 + (k' + 1) = k' + 2 by omega,
                    show 1 + qW + (k' + 1) = qW + (k' + 1) + 1 by omega]
                exact (packedMem_unaligned_succ idsBits xBits hL hrB_lt k').symm
              · simp [heq, hHi a (by omega)])
          maxXWords 3 ((tInit + 11 + 3 * qW) + 8) cs3 (by simpa [blkSet] using hSubSW)
          (by dsimp [cs3, c0, blkSet]) (by dsimp [cs3, c0, blkSet]; omega)
          ⟨le_rfl, fun rg h6 => by
            simp [cs3, blkSet, runStraightData, stepData, RAMData.set, c0, RAMData.zero,
              rg3, rg4, rg5, rg_ne rg (by omega : 3 < r) (by omega),
              rg_ne rg (by omega : 4 < r) (by omega), rg_ne rg (by omega : 5 < r) (by omega)],
           hcs3_r.1, hcs3_r.2.1, hcs3_r.2.2,
           fun a _ => by dsimp [cs3, blkSet, runStraightData, stepData, RAMData.set]; rw [hc0_mem],
           fun a ha => by
            dsimp [cs3, blkSet, runStraightData, stepData, RAMData.set]; rw [hc0_mem]
            exact hZeroHi 1 a (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)⟩
      let tailWord := bitsToNat (idsBits.drop (qW * w))
      have hTailLt : tailWord < 2 ^ rB :=
        (show (idsBits.drop (qW * w)).length = rB by simp [hL]) ▸ bitsToNat_lt_two_pow _
      obtain ⟨hfAndZ, hfShlZ, hfOrZ⟩ := or_shl_fits (vHi := cS.data.mem 1) hrB_lt hTailLt
      have hSubZ' : ProgAt (pre ++ shiftPC d q) (3 + 10 * maxXWords) (shiftWordZero hr qW tailWord) := by
        simpa [shiftWordsDesc_length, Nat.add_comm 3 (10 * maxXWords)] using hSubZ
      have hSafeZ : runStraightSafe w (shiftWordZero hr qW tailWord) cS.data := by
        dsimp only [rg3] at hr3S; dsimp only [rg4] at hr4S
        simp only [shiftWordZero, runStraightSafe, stepSafe, stepData, RAMData.set, RAMBinOp.eval,
          rg0, rg1, rg2, rg3, rg4, Function.update, hr3S, hr4S,
          Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and]
        exact ⟨fits_mono' hFitA (by omega), hfAndZ, hfShlZ,
          lt_of_lt_of_le hTailLt (Nat.pow_le_pow_right (by decide) (by omega)), hfOrZ,
          fits_mono' hFitA (by omega)⟩
      have hExecZ := exec_straight_step (spec := spec) (w := w) (maxTime := d + tInit) (M := M)
        (shiftWordZero hr qW tailWord) (3 + 10 * maxXWords) (tInit + 11 + 3 * qW) cS
        hSubZ' hpcS hSafeZ (by dsimp [shiftWordZero, cs3, c0, blkSet] at htmS ⊢; omega)
      let cZ : RAMCfg r :=
        { cS with pc := 3 + 10 * maxXWords + (shiftWordZero hr qW tailWord).length,
                  data := runStraightData (shiftWordZero hr qW tailWord) cS.data,
                  time := cS.time + (shiftWordZero hr qW tailWord).length,
                  touched := runStraightTouched (shiftWordZero hr qW tailWord) cS.data cS.touched }
      refine ⟨cZ, ?_, by simp [cZ, shiftWordZero],
        by simp [cZ, shiftWordZero, cs3, c0, blkSet] at htmS ⊢; omega, hqS, ?_, ?_, ?_⟩
      · rw [show (tInit + 11 + 3 * qW) + (3 + 10 * maxXWords + 8) = F0 + blkSet.length by
          dsimp [F0, blkSet]; omega]
        exact hExecSet.trans (hcS.trans hExecZ)
      · intro rg h6
        simp [cZ, shiftWordZero, runStraightData, stepData, RAMData.set, rg0, rg1, rg2,
          rg_ne rg (by omega : 0 < r) (by omega), rg_ne rg (by omega : 1 < r) (by omega),
          rg_ne rg (by omega : 2 < r) (by omega), hrgS rg h6]
      · dsimp only [rg3] at hr3S; dsimp only [rg4] at hr4S
        simp [cZ, shiftWordZero, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
          rg0, rg1, rg2, rg3, rg4, Function.update, show (0 : ℕ) ≠ 1 + qW by omega,
          hLoS 0 (by omega), packedMem]
      · intro addr ha
        dsimp only [rg3] at hr3S; dsimp only [rg4] at hr4S
        simp only [cZ, shiftWordZero, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
          rg0, rg1, rg2, rg3, rg4, Function.update, hr3S, hr4S,
          Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte]
        by_cases heq : addr = 1 + qW
        · subst heq; simp only [↓reduceDIte, hLoS 1 (by omega)]
          rw [Nat.add_comm 1 qW]
          exact (packedMem_unaligned_zero idsBits xBits hL hrB_lt).symm
        · simp [heq, hHiS addr (by omega)]
  obtain ⟨cB, hcB, hpcB, htmB, hqB, hrgB, hmemB0, hmemBHi⟩ := hBodyExec
  -- 2. Execute `writeIdsFullWords`
  let InvW : ℕ → RAMCfg r → Prop := fun m c =>
    m ≤ qW ∧ (∀ rg : Fin r, rg.val ≥ 6 → c.data.regs rg = 0) ∧ c.data.mem 0 = xBits.length ∧
    (∀ a, 1 + m ≤ a → c.data.mem a = packedMem w (idsBits ++ xBits) a)
  obtain ⟨cW, hcW, hpcW, htmW, hqW, _, hrgW, hmemW0, hmemW⟩ :=
    exec_descLoop (spec := spec) (w := w) (maxTime := d + tInit) (s := 3) (M := M)
      (p := pre ++ shiftPC d q) (writeIdsFullWords hr w idsBits)
      (fun m => [.const (rg0 hr) (1 + m),
                 .const (rg1 hr) (bitsToNat ((idsBits.drop (m * w)).take w)),
                 .store (rg0 hr) (rg1 hr)])
      InvW (fun _ => rfl) (fun _ => rfl)
      (fun m c ⟨hm, hrg, hm0, hHi⟩ =>
        ⟨⟨fits_mono' hFitA (by omega),
          lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)),
          trivial, trivial⟩,
         by omega,
         fun rg h6 => by
           simp [runStraightData, stepData, RAMData.set, rg0, rg1,
             rg_ne rg (by omega : 0 < r) (by omega), rg_ne rg (by omega : 1 < r) (by omega), hrg rg h6],
         by simp [runStraightData, stepData, RAMData.set, rg0, rg1, Function.update,
             show (0 : ℕ) ≠ 1 + m by omega, hm0],
         fun a ha => by
           simp only [runStraightData, stepData, RAMData.set, rg0, rg1, Function.update,
             Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte]
           by_cases heq : a = 1 + m
           · subst heq; simp only [↓reduceDIte, Nat.add_comm 1 m]
             exact (packedMem_full_prefix (m := m) idsBits xBits (by
               have : (m + 1) * w ≤ qW * w := Nat.mul_le_mul_right w (by omega); omega)).symm
           · simp [heq, hHi a (by omega)]⟩)
      qW bodyProg.length (tInit + 11) cB (by simpa using hSubFull) hpcB (by omega)
      ⟨le_rfl, hrgB, hmemB0, hmemBHi⟩
  -- 3. Execute `finalizePrelude`
  have hSafeF : runStraightSafe w (finalizePrelude hr L) cW.data := by
    simp [finalizePrelude, runStraightSafe, stepSafe, stepData, RAMData.set, RAMBinOp.eval,
      rg0, rg1, rg2, rg3, rg4, rg5, Function.update, hmemW0]
    exact ⟨Nat.two_pow_pos w, lt_of_le_of_lt (Nat.le_add_right _ _) hFitTot, hFitTot, Nat.two_pow_pos w⟩
  have hExecF := exec_straight_step (spec := spec) (w := w) (maxTime := d + tInit) (M := M)
    (finalizePrelude hr L) (bodyProg.length + 3 * qW) tInit cW
    (by simpa [writeIdsFullWords_length] using hSubFin) hpcW hSafeF
    (by simp [finalizePrelude]; omega)
  let cF : RAMCfg r :=
    { cW with pc := bodyProg.length + 3 * qW + (finalizePrelude hr L).length,
              data := runStraightData (finalizePrelude hr L) cW.data,
              time := cW.time + (finalizePrelude hr L).length,
              touched := runStraightTouched (finalizePrelude hr L) cW.data cW.touched }
  have hcF_data : cF.data = c_tgt0.data := by
    have hregsF : cF.data.regs = (fun _ => 0) := by
      funext ⟨v, hv⟩
      match v with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
          simp [cF, finalizePrelude, runStraightData, stepData, RAMData.set,
            rg0, rg1, rg2, rg3, rg4, rg5, Function.update]
      | n + 6 =>
          simp [cF, finalizePrelude, runStraightData, stepData, RAMData.set,
            rg0, rg1, rg2, rg3, rg4, rg5,
            rg_ne ⟨n + 6, hv⟩ (by omega : 0 < r) (by simp),
            rg_ne ⟨n + 6, hv⟩ (by omega : 1 < r) (by simp),
            rg_ne ⟨n + 6, hv⟩ (by omega : 2 < r) (by simp),
            rg_ne ⟨n + 6, hv⟩ (by omega : 3 < r) (by simp),
            rg_ne ⟨n + 6, hv⟩ (by omega : 4 < r) (by simp),
            rg_ne ⟨n + 6, hv⟩ (by omega : 5 < r) (by simp),
            hrgW ⟨n + 6, hv⟩ (by simp)]
    have hmemF : cF.data.mem = c_tgt0.data.mem := by
      dsimp only [c_tgt0]; rw [writeWords_zero_packBits_eq hw0 (idsBits ++ xBits)]
      funext addr
      cases addr with
      | zero =>
          simp [cF, finalizePrelude, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
            rg0, rg1, rg2, Function.update, hmemW0, packedMem, L]
      | succ i =>
          simp [cF, finalizePrelude, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
            rg0, rg1, rg2, Function.update, hmemW (i + 1) (by omega)]
    cases hc : cF.data; dsimp only [c_tgt0, RAMData.zero] at hmemF ⊢
    exact congrArg₂ RAMData.mk (by rw [← hregsF, hc]) (by rw [← hmemF, hc])
  -- 4. Combine with `ramRunWithin_shiftTouch`
  obtain ⟨T, hT⟩ : ∃ T, cF.touched = T := ⟨cF.touched, rfl⟩
  refine ⟨T, ?_⟩
  unfold ramRunPhase; rw [hLoadX]; dsimp only
  have hRunPre : ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit) (d + tInit) c0 =
      ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit) tInit cF := by
    have hF : d + tInit = (tInit + 11 + 3 * qW) + bodyProg.length := by omega
    rw [← hF] at hcB
    exact hcB.trans (hcW.trans hExecF)
  rw [hRunPre]
  have hcF_eq : cF = shiftTouchCfg pre.length pre.length T c_tgt0 := by
    have hpcF : cF.pc = pre.length + 0 := by dsimp [cF, finalizePrelude]; omega
    have htmF : cF.time = pre.length + 0 := by dsimp [cF, finalizePrelude]; omega
    have hqF : cF.queries = 0 := hqW.trans hqB
    rcases cF with ⟨pcF, dataF, timeF, queriesF, touchedF⟩
    dsimp only at hpcF htmF hqF hT hcF_data; subst hcF_data hpcF htmF hqF hT
    simp [shiftTouchCfg, c_tgt0]
  rw [hcF_eq]
  exact ramRunWithin_shiftTouch (spec := spec) w M pre q tInit pre.length T tInit c_tgt0

theorem evalRAMPhase_prependBitsPrelude_data_eq {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w)
    (M : RAMMacros) (idsBits xBits : List Bool) (maxXWords : ℕ) (q : RAMProgram r) (tInit : ℕ)
    (hxWords : wordsFor w xBits.length ≤ maxXWords)
    (hFitTot : Fits w (idsBits.length + xBits.length))
    (hFitAddr : Fits w (2 + idsBits.length / w + maxXWords)) :
    let pre := prependBitsPrelude hr w idsBits maxXWords
    let d := pre.length
    ((fun res => (res.1, res.2.data)) <$>
      evalRAMPhase (spec := spec) w M (pre ++ shiftPC d q) (d + tInit)
        (RAMSnapshot.empty r) xBits) =
    ((fun res => (res.1, res.2.data)) <$>
      evalRAMPhase (spec := spec) w M q tInit (RAMSnapshot.empty r) (idsBits ++ xBits)) := by
  intro pre d
  obtain ⟨hLoadAll, T_pre, hPhase⟩ :=
    prependBitsPrelude_exec_empty (spec := spec) hr hw M idsBits xBits maxXWords q tInit
      hxWords hFitTot hFitAddr
  let c_tgt0 : RAMCfg r :=
    ⟨0, ⟨(RAMData.zero r).regs,
      writeWords (fun _ => 0) 0 ((idsBits ++ xBits).length :: packBits w (idsBits ++ xBits))⟩,
      0, 0, ∅⟩
  have hRhs : ramRunPhase (spec := spec) w M q tInit (RAMSnapshot.empty r) (idsBits ++ xBits) =
      (Option.map fun (out, c') =>
        (out, { c' with touched := Finset.range ((packBits w (idsBits ++ xBits)).length + 1) ∪ c'.touched })) <$>
        ramRunWithin (spec := spec) w M q tInit tInit c_tgt0 := by
    unfold ramRunPhase; rw [hLoadAll]; dsimp only
    simpa [c_tgt0] using ramRunWithin_unionTouched (spec := spec) w M q tInit tInit c_tgt0
      (Finset.range ((packBits w (idsBits ++ xBits)).length + 1))
  unfold evalRAMPhase
  rw [hPhase, hRhs, bind_map_left, bind_map_left, map_bind, map_bind]
  exact bind_congr fun opt => by cases opt <;> simp [shiftTouchCfg]

end DetSteps

section DescBounds

private theorem lt_two_pow_natToBits_length : ∀ n : ℕ, n < 2 ^ (natToBits n).length
  | 0 => by simp [natToBits]
  | n + 1 => by
      rw [natToBits]; simp only [List.length_cons, Nat.pow_succ]
      have := lt_two_pow_natToBits_length ((n + 1) / 2); omega

theorem natFieldBits_add_le {d : ℕ} (hd : d ≤ prependStepsCap) (t : ℕ) :
    natFieldBits (d + t) ≤ natFieldBits t + 28 := by
  unfold prependStepsCap at hd
  have hd_bits : natFieldBits d ≤ 28 := natFieldBits_le_of_lt_pow (k := 13) (by omega)
  have ha := lt_two_pow_natToBits_length d
  have hb := lt_two_pow_natToBits_length t
  have h1 : 2 ^ (natToBits d).length ≤ 2 ^ ((natToBits d).length + (natToBits t).length) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h2 : 2 ^ (natToBits t).length ≤ 2 ^ ((natToBits d).length + (natToBits t).length) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hle := natFieldBits_le_of_lt_pow (k := (natToBits d).length + (natToBits t).length + 1)
    (by rw [Nat.pow_succ]; omega : d + t < _)
  unfold natFieldBits at hd_bits hle ⊢; omega

end DescBounds

end PreludeProg

/-! ## §4. `prependConstIds` & `prependConstIds2`: Exact `=` Transfers -/

/-- Wrap a 1-stage `T_dyn : OracleRAMTransducer` (`6 ≤ T_dyn.r`) so `initP` prepends `idsBits`. -/
@[expose] def prependConstIds (w : ℕ) (idsBits : List Bool)
    (T_dyn : OracleRAMTransducer) : OracleRAMTransducer :=
  if hr : 6 ≤ T_dyn.r then
    let pre := prependBitsPrelude hr w idsBits prependMaxXWords
    { T_dyn with initP := pre ++ shiftPC pre.length T_dyn.initP, tInit := pre.length + T_dyn.tInit }
  else T_dyn

/-- Wrap a 2-stage `T_dyn : TwoStageRAMTransducer` (`6 ≤ T_dyn.r`) so Stage-1 `initP` prepends
`idsBits` to `x₁`. -/
@[expose] def prependConstIds2 (w : ℕ) (idsBits : List Bool)
    (T_dyn : TwoStageRAMTransducer) : TwoStageRAMTransducer :=
  if hr : 6 ≤ T_dyn.r then
    let pre := prependBitsPrelude hr w idsBits prependMaxXWords
    { T_dyn with initP := pre ++ shiftPC pre.length T_dyn.initP, tInit := pre.length + T_dyn.tInit }
  else T_dyn

private theorem prepend_fits_bundle {w : ℕ} (hw : 64 ≤ w) {idsBits xBits : List Bool}
    (hIds : idsBits.length ≤ dynIdsBitLen) (hX : xBits.length ≤ 4096) :
    wordsFor w xBits.length ≤ prependMaxXWords ∧
    Fits w (idsBits.length + xBits.length) ∧
    Fits w (2 + idsBits.length / w + prependMaxXWords) := by
  have hw0 : 0 < w := by omega
  have hqW : idsBits.length / w ≤ 8 := Nat.div_le_of_le_mul (by unfold dynIdsBitLen at hIds; omega)
  refine ⟨?_, ?_, ?_⟩
  · simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte, prependMaxXWords]
    exact le_trans (Nat.div_le_div_right (show xBits.length + w - 1 ≤ 64 * w + (w - 1) by omega))
      (by rw [Nat.add_comm _ (w - 1), Nat.add_mul_div_right _ _ hw0,
              Nat.div_eq_of_lt (by omega), Nat.zero_add])
  · unfold Fits dynIdsBitLen at *
    exact lt_of_lt_of_le (by omega : idsBits.length + xBits.length < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw)
  · unfold Fits prependMaxXWords
    exact lt_of_lt_of_le (by omega : 2 + idsBits.length / w + 64 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw)

private theorem evalKernel_prependConstIds_eq {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {Ids In aIn aOut Out : Type} [BitCodec Ids] [BitCodec In]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : ℕ) (hw : 64 ≤ w) (M : RAMMacros)
    (T_dyn : OracleRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (ids : Ids) (hIds : (BitCodec.encode ids).length ≤ dynIdsBitLen)
    (dIdsIn : Ids × In) (dIn : In)
    (cAIn : WireCodec aIn) (cAOut : WireCodec aOut) (cOut : WireCodec Out)
    (game : GameWireCodec G) (bridge : TargetWireBridge W_chal T)
    (A : aIn → OracleComp (unifSpec + G) aOut)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) (qFuel : ℕ) :
    (prependConstIds w (BitCodec.encode ids) T_dyn).evalKernel w M
        ⟨nativeWire dIn, cAIn, cAOut, cOut, game, bridge⟩ A x qFuel =
      T_dyn.evalKernel w M ⟨nativeWire dIdsIn, cAIn, cAOut, cOut, game, bridge⟩ A (ids, x) qFuel := by
  simp only [prependConstIds, hr, ↓reduceDIte]
  unfold OracleRAMTransducer.evalKernel; dsimp only [nativeWire]
  let K : List Bool × RAMData T_dyn.r → OracleComp (unifSpec + W_chal) Out := fun p => do
    let bd ← (fun res => (res.1, res.2.data)) <$>
      runRAMHandleLoop (W_chal := W_chal) w M T_dyn.handleP
        (stepFuel w T_dyn.tStep T_dyn.tStepK game) game cAOut (A (cAIn.decodeOut p.1))
        qFuel ⟨p.2, ∅⟩
    let outBits ← Prod.fst <$>
      evalRAMPhase (spec := W_chal) w M T_dyn.finishP T_dyn.tFin ⟨bd.2, ∅⟩ (cAOut.encode bd.1)
    pure (cOut.decodeOut outBits)
  have hRewrite : ∀ {rP : RAMProgram T_dyn.r} {tI : ℕ} (bs : List Bool),
      (evalRAMPhase (spec := W_chal) w M rP tI (RAMSnapshot.empty T_dyn.r) bs >>= fun (aBits, snap₀) =>
        runRAMHandleLoop (W_chal := W_chal) w M T_dyn.handleP
          (stepFuel w T_dyn.tStep T_dyn.tStepK game) game cAOut (A (cAIn.decodeOut aBits)) qFuel snap₀ >>=
        fun (b, snap₁) =>
          evalRAMPhase (spec := W_chal) w M T_dyn.finishP T_dyn.tFin snap₁ (cAOut.encode b) >>=
          fun (outBits, _) => pure (cOut.decodeOut outBits)) =
      (((fun res => (res.1, res.2.data)) <$>
        evalRAMPhase (spec := W_chal) w M rP tI (RAMSnapshot.empty T_dyn.r) bs) >>= K) := fun bs => by
    rw [bind_map_left]; refine bind_congr fun p => ?_; dsimp only [K]
    rw [← runRAMHandleLoop_data_congr w M T_dyn.handleP _ game cAOut _ qFuel
          (snap₁ := p.2) (snap₂ := ⟨p.2.data, ∅⟩) rfl, bind_map_left]
    refine bind_congr fun bs2 => ?_
    simpa only [Functor.map_map, bind_pure_comp] using congrArg (Functor.map cOut.decodeOut)
      (evalRAMPhase_fst_congr (spec := W_chal) w M T_dyn.finishP T_dyn.tFin
        (snap₁ := bs2.2) (snap₂ := ⟨bs2.2.data, ∅⟩) rfl (cAOut.encode bs2.1))
  obtain ⟨h1, h2, h3⟩ := prepend_fits_bundle hw hIds hX
  rw [hRewrite (BitCodec.encode x), hRewrite (BitCodec.encode (ids, x))]
  change ((_ <$> _) >>= K) = ((_ <$> evalRAMPhase _ _ _ _ _ (BitCodec.encode ids ++ BitCodec.encode x)) >>= K)
  rw [evalRAMPhase_prependBitsPrelude_data_eq hr hw M (BitCodec.encode ids) (BitCodec.encode x)
    prependMaxXWords T_dyn.initP T_dyn.tInit h1 h2 h3]

theorem runAdv_prependConstIds_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι ιW : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF qOut c : ℕ)
    (T_dyn : OracleRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey) (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runAdv P W g dIn dA w qF qOut c (prependConstIds w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runAdv P W g dIdsIn dA w qF qOut c T_dyn A ((idA, idB), x) := by
  unfold runAdv OracleRAMTransducer.eval advWire
  rw [evalKernel_prependConstIds_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ g _ A x hX qF]

theorem runCoin_prependConstIds_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF c : ℕ)
    (T_dyn : OracleRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey) (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runCoin P g dIn dA w qF c (prependConstIds w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runCoin P g dIdsIn dA w qF c T_dyn A ((idA, idB), x) := by
  unfold runCoin OracleRAMTransducer.eval coinWire
  rw [evalKernel_prependConstIds_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ g _ A x hX qF]

private theorem evalTwoStage_prependConstIds2_eq {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {Ids In₁ Ch In₂ aIn aOut Out : Type} [BitCodec Ids] [BitCodec In₁]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : ℕ) (hw : 64 ≤ w) (M : RAMMacros)
    (T_dyn : TwoStageRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (ids : Ids) (hIds : (BitCodec.encode ids).length ≤ dynIdsBitLen)
    (dIdsIn : Ids × In₁) (dIn₁ : In₁) (cCh : WireCodec Ch) (cIn₂ : WireCodec In₂)
    (cAIn : WireCodec aIn) (cAOut : WireCodec aOut) (cOut : WireCodec Out)
    (game : GameWireCodec G)
    (bridge₁ : TargetWireBridge W_chal₁ T) (bridge₂ : TargetWireBridge W_chal₂ T)
    (A : aIn → OracleComp (unifSpec + G) aOut)
    (x₁ : In₁) (hX : (BitCodec.encode x₁).length ≤ 4096) (x₂ : In₂) (qFuel₁ qFuel₂ : ℕ) :
    let R' := prependConstIds2 w (BitCodec.encode ids) T_dyn
    let w_fixed : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out :=
      ⟨nativeWire dIn₁, cCh, cIn₂, cAIn, cAOut, cOut, game, bridge₁, bridge₂⟩
    let w_dyn : TwoStageWireSpec G W_chal₁ W_chal₂ T (Ids × In₁) Ch In₂ aIn aOut Out :=
      ⟨nativeWire dIdsIn, cCh, cIn₂, cAIn, cAOut, cOut, game, bridge₁, bridge₂⟩
    (R'.eval1 w M w_fixed A x₁ qFuel₁ >>= fun r => R'.eval2 w M w_fixed r.2 x₂ qFuel₂) =
    (T_dyn.eval1 w M w_dyn A (ids, x₁) qFuel₁ >>= fun r => T_dyn.eval2 w M w_dyn r.2 x₂ qFuel₂) := by
  intro R' w_fixed w_dyn
  let pre := prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords
  let R_exp : TwoStageRAMTransducer :=
    { T_dyn with initP := pre ++ shiftPC pre.length T_dyn.initP, tInit := pre.length + T_dyn.tInit }
  have hUnfold := congrArg (fun X : TwoStageRAMTransducer =>
    X.eval1 w M w_fixed A x₁ qFuel₁ >>= fun r => X.eval2 w M w_fixed r.2 x₂ qFuel₂)
    (show R' = R_exp from dite_eq_left_of_eq_true (eq_true hr))
  rw [hUnfold]
  dsimp only [TwoStageRAMTransducer.eval1, TwoStageRAMTransducer.eval2,
    TwoStageRAMTransducer.eval1Kernel, R_exp, w_fixed, w_dyn, nativeWire]
  let K2 : RAMTransducerMid G aOut T_dyn.r → OracleComp T Out := fun m =>
    simulateQ bridge₂.toQueryImpl (T_dyn.eval2Kernel w M w_dyn m x₂ qFuel₂)
  have hEval2 : ∀ mid, simulateQ bridge₂.toQueryImpl (R_exp.eval2Kernel w M w_fixed mid x₂ qFuel₂) =
      K2 (clearMidTouched mid) := fun mid => by
    have hSame : R_exp.eval2Kernel w M w_fixed mid x₂ qFuel₂ =
        T_dyn.eval2Kernel w M w_dyn mid x₂ qFuel₂ := by cases mid <;> rfl
    rw [hSame, eval2Kernel_clearMidTouched]
  suffices hKern :
      ((fun res => clearMidTouched res.2) <$>
        (evalRAMPhase (spec := W_chal₁) w M (pre ++ shiftPC pre.length T_dyn.initP)
            (pre.length + T_dyn.tInit) (RAMSnapshot.empty T_dyn.r) (BitCodec.encode x₁) >>=
          fun (aBits, snap₀) => runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
            (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
            (A (cAIn.decodeOut aBits)) qFuel₁ snap₀)) =
      ((fun res => clearMidTouched res.2) <$>
        (evalRAMPhase (spec := W_chal₁) w M T_dyn.initP T_dyn.tInit
            (RAMSnapshot.empty T_dyn.r) (BitCodec.encode (ids, x₁)) >>=
          fun (aBits, snap₀) => runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
            (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
            (A (cAIn.decodeOut aBits)) qFuel₁ snap₀)) by
    have hSim := congrArg (fun oc => simulateQ bridge₁.toQueryImpl oc >>= K2) hKern
    simp only [simulateQ_map, bind_map_left] at hSim
    exact Eq.trans (bind_congr fun r => hEval2 r.2)
      (hSim.trans (bind_congr fun r => by dsimp only [K2]; rw [← eval2Kernel_clearMidTouched]; rfl))
  let K1 : List Bool × RAMData T_dyn.r →
      OracleComp (unifSpec + W_chal₁) (RAMTransducerMid G aOut T_dyn.r) := fun p =>
    Prod.snd <$> ((fun res => (res.1, clearMidTouched res.2)) <$>
      runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
        (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
        (A (cAIn.decodeOut p.1)) qFuel₁ ⟨p.2, ∅⟩)
  have hS1 : ∀ {rP : RAMProgram T_dyn.r} {tI : ℕ} (bs : List Bool),
      ((fun res => clearMidTouched res.2) <$>
        (evalRAMPhase (spec := W_chal₁) w M rP tI (RAMSnapshot.empty T_dyn.r) bs >>=
          fun (aBits, snap₀) => runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
            (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
            (A (cAIn.decodeOut aBits)) qFuel₁ snap₀)) =
      (((fun res => (res.1, res.2.data)) <$>
        evalRAMPhase (spec := W_chal₁) w M rP tI (RAMSnapshot.empty T_dyn.r) bs) >>= K1) := fun bs => by
    rw [map_bind, bind_map_left]; refine bind_congr fun p => ?_; dsimp only [K1]
    rw [← runRAMStage1Loop_clearMid_congr w M T_dyn.handlePreP _ T_dyn.chDoneP T_dyn.tCD
          game cCh cAOut _ qFuel₁ (snap₁ := p.2) (snap₂ := ⟨p.2.data, ∅⟩) rfl, Functor.map_map]
  obtain ⟨h1, h2, h3⟩ := prepend_fits_bundle hw hIds hX
  rw [hS1 (BitCodec.encode x₁), hS1 (BitCodec.encode (ids, x₁))]
  change ((_ <$> _) >>= K1) = ((_ <$> evalRAMPhase _ _ _ _ _ (BitCodec.encode ids ++ BitCodec.encode x₁)) >>= K1)
  rw [evalRAMPhase_prependBitsPrelude_data_eq hr hw M (BitCodec.encode ids) (BitCodec.encode x₁)
    prependMaxXWords T_dyn.initP T_dyn.tInit h1 h2 h3]

theorem runAdv2_prependConstIds2_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι ιW : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF qOut c : ℕ)
    (T_dyn : TwoStageRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey) (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runAdv2 P W g dIn dA w qF qOut c (prependConstIds2 w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runAdv2 P W g dIdsIn dA w qF qOut c T_dyn A ((idA, idB), x) := by
  unfold runAdv2 advWire2
  rw [evalTwoStage_prependConstIds2_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ _ _ g _ _ A x hX () qF qF]

theorem runCoin2_prependConstIds2_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF c : ℕ)
    (T_dyn : TwoStageRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey) (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runCoin2 P g dIn dA w qF c (prependConstIds2 w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runCoin2 P g dIdsIn dA w qF c T_dyn A ((idA, idB), x) := by
  unfold runCoin2 coinWire2
  rw [evalTwoStage_prependConstIds2_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ _ _ g _ _ A x hX () qF qF]

end Computational.Proofs.WordRAM.Session.PrependConstIds
