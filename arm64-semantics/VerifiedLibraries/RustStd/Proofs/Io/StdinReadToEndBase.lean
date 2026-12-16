/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEnd
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdinBufReaderV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinBufReaderWpV4

/-!
# `<BufReader<StdinRaw> as Read>::read_to_end` (`StdinReadToEndBase`)

Verifies `<BufReader<StdinRaw> as Read>::read_to_end` (`bufReaderStdinReadToEndAtom`, 340 B):
observes an empty `BufReader` buffer (`pos = 0, filled = 0`), delegates to
`default_read_to_end::<Stdin>`, and returns `Ok(origStdin.length)`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

abbrev bufReaderStdinReadToEndAtom : CodeAtom :=
  rNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBbAtom

abbrev bufReaderStdinReadToEndSym : String :=
  "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBb_"

theorem readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

theorem readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

theorem sepExists4_intro_sr {α β γ δ : Type} (Φ : α → β → γ → δ → SepProp)
    (a : α) (b : β) (c : γ) (d : δ) :
    Φ a b c d ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w :=
  Entails.trans (sepExists_intro (fun w => Φ a b c w) d)
    (Entails.trans (sepExists_intro (fun z => ∃ₛ w, Φ a b z w) c)
      (Entails.trans (sepExists_intro (fun y => ∃ₛ z, ∃ₛ w, Φ a y z w) b)
        (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w) a)))

/-- Contract for `<BufReader<StdinRaw> as Read>::read_to_end` when the `BufReader` buffer is
    initially empty (`pos = 0, filled = 0`) and `buf` is an empty `Vec<u8>` (`(0, oldPtr, 0)`). -/
def bufreaderStdinReadToEndSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 272 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = brPtr ∧
      rb.x1 = vecPtr ∧
      brPtr.toNat + 32 ≤ 2 ^ 64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 brPtr dqBr bufPtr ∗
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗
    ptsToU64 (brPtr + 24#64) .full 0#64 ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        StdinVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      m.Heap physFinal slotsFinal

#derive_abi_frames bufreaderStdinReadToEndSpec

theorem bufreader_stdin_read_to_end_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hven_br_dr : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr bufReaderStdinReadToEndAtom.id) ctx
      (bufreaderStdinReadToEndSpec pl m brPtr bufPtr vecPtr oldPtr dqBr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  let drStack := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  let drAbi := defaultReadToEndStdinSpec pl m vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed
  let drPostBody : SepProp :=
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜StdinVecResultProps oldPtr finalPtr origStdin
        physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      m.Heap physFinal slotsFinal
  let drV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 2
    pre := fun args =>
      ⌜args = [.int .w64 vecPtr, .int .w64 0#64] ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
        Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
        Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      stdinStream origStdin ∗
      m.Heap physAvail slotsAvail
    post := fun _ rv =>
      ⌜rv = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗
      drPostBody
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 2 2 ∧ spec = drV4
    callsInd := fun _ _ _ => False
  }
  have hdr := default_read_to_end_stdin_atom_ok m vecPtr oldPtr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed deps
  have hLower := bufReaderStdinReadToEnd_lower_l2 (envCtx := envCtx) drStack hcode_br hven_br_dr
    (fun spec ⟨_, _, hsp⟩ => by
      subst hsp
      refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_2) (stackNeed := drStack)
        (flavor := .sysv) rfl (Nat.le_refl _)
        (fun rb => by
          change (⌜([.int .w64 rb.x0, .int .w64 rb.x1] : List Val) = [.int .w64 vecPtr, .int .w64 0#64] ∧ _⌝ ∗ _) ⊢ _
          refine pure_sepConj_elim_left fun ⟨hargs, hv24, hlen, hp, hs⟩ => ?_
          have h0 : rb.x0 = vecPtr := by have h := congrArg (fun l => l[0]?) hargs; simpa using h
          have h1 : rb.x1 = 0#64 := by have h := congrArg (fun l => l[1]?) hargs; simpa using h
          dsimp only [defaultReadToEndStdinSpec]
          refine pure_sepConj_intro_left ⟨h0, h1, hv24, hlen, hp, hs⟩ Entails.rfl)
        (fun rb rb' => by
          change drAbi.post rb rb' ⊢
            ⌜([.int .w64 rb'.x0, .int .w64 rb'.x1] : List Val) =
              [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ drPostBody
          dsimp only [drAbi, defaultReadToEndStdinSpec, drPostBody]
          refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
            sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
          refine pure_sepConj_elim_left fun ⟨hr0, hr1, hprops⟩ => ?_
          refine pure_sepConj_intro_left (by rw [hr0, hr1]) ?_
          refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
          exact pure_sepConj_intro_left hprops Entails.rfl) hdr⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 2 2
    pre := fun args =>
      ⌜args = [.int .w64 brPtr, .int .w64 vecPtr] ∧
        brPtr.toNat + 32 ≤ 2 ^ 64 ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
        Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
        Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      stdinStream origStdin ∗
      m.Heap physAvail slotsAvail
    post := fun _ rets =>
      ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗
      ptsToU64 brPtr dqBr bufPtr ∗
      ptsToU64 (brPtr + 16#64) .full 0#64 ∗
      ptsToU64 (brPtr + 24#64) .full 0#64 ∗
      drPostBody
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec)
    (show 128 + drStack ≤ 272 + defaultReadToEndStackRest allocStackNeed reallocStackNeed by
      dsimp only [drStack]; omega)
    (fun rb => by
      change (bufreaderStdinReadToEndSpec pl m brPtr bufPtr vecPtr oldPtr dqBr origStdin
          physAvail slotsAvail allocStackNeed reallocStackNeed).pre rb ⊢
        v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1]
      dsimp only [bufreaderStdinReadToEndSpec, v4Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hb32, hv24, hlen, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨by rw [hx0, hx1], hb32, hv24, hlen, hp, hs⟩ Entails.rfl)
    (fun rb rb' => by
      change (⌜([.int .w64 rb'.x0, .int .w64 rb'.x1] : List Val) =
        [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ _) ⊢ _
      refine pure_sepConj_elim_left fun hr => ?_
      have hr0 : rb'.x0 = 0#64 := by have h := congrArg (fun l => l[0]?) hr; simpa using h
      have hr1 : rb'.x1 = BitVec.ofNat 64 origStdin.length := by
        have h := congrArg (fun l => l[1]?) hr; simpa using h
      dsimp only [bufreaderStdinReadToEndSpec, drPostBody]
      simp only [sepExists_sepConj_right]
      refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
        sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
      refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
      refine Entails.trans (by sep_cancel :
        (ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
         ptsToU64 (brPtr + 24#64) .full 0#64 ∗
         (⌜StdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
          ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo finalPtr .full origStdin ∗
          ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
          (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
          stdinStream [] ∗ m.Heap physFinal slotsFinal)) ⊢
        ⌜StdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
        (ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
         ptsToU64 (brPtr + 24#64) .full 0#64 ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
         ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
         ptsTo finalPtr .full origStdin ∗
         ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
         (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
         stdinStream [] ∗ m.Heap physFinal slotsFinal)) ?_
      refine pure_sepConj_elim_left fun hprops => ?_
      exact pure_sepConj_intro_left ⟨hr0, hr1, hprops⟩ Entails.rfl)
    hLower
    (fun args ab => by
      change (v4Spec.pre args ∗ allocaRes bufReaderStdinReadToEnd_l2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } bufReaderStdinReadToEnd_l2 ab
          (fun rets => |==> (allocaRes bufReaderStdinReadToEnd_l2.allocas ab ∗ v4Spec.post args rets))
          _ _ args
      dsimp only [v4Spec]
      refine Entails.trans (by sep_cancel :
        ((⌜args = [.int .w64 brPtr, .int .w64 vecPtr] ∧ brPtr.toNat + 32 ≤ 2 ^ 64 ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
            Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
            Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
          ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
          ptsToU64 (brPtr + 24#64) .full 0#64 ∗ ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          stdinStream origStdin ∗ m.Heap physAvail slotsAvail) ∗
         allocaRes bufReaderStdinReadToEnd_l2.allocas ab) ⊢
        ⌜args = [.int .w64 brPtr, .int .w64 vecPtr] ∧ brPtr.toNat + 32 ≤ 2 ^ 64 ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
          Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
          Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
        (ptsToU64 brPtr dqBr bufPtr ∗ ptsToU64 (brPtr + 16#64) .full 0#64 ∗
         ptsToU64 (brPtr + 24#64) .full 0#64 ∗ ptsToU64 vecPtr .full 0#64 ∗
         ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
         (ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ stdinStream origStdin ∗ m.Heap physAvail slotsAvail) ∗
         allocaRes bufReaderStdinReadToEnd_l2.allocas ab)) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, _, hvec24, horig_max, hphys_bud, hslots_bud⟩ => ?_
      subst hargs
      exact bufReaderStdinReadToEnd_wp envCtx { tlsBase := 0#64 } ab _
        brPtr bufPtr vecPtr dqBr (BitVec.ofNat 64 origStdin.length)
        drV4 _ drPostBody (allocaRes bufReaderStdinReadToEnd_l2.allocas ab) _ _
        ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [drV4]
          refine pure_sepConj_intro_left ⟨rfl, hvec24, horig_max, hphys_bud, hslots_bud⟩ ?_
          sep_cancel)
        (fun _ => Entails.rfl)
        (by
          refine Entails.trans ?_ (bupd_intro _)
          sep_cancel))

@[fn_spec "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBb_"]
theorem bufreader_stdin_read_to_end_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (brPtr bufPtr vecPtr oldPtr : BitVec 64)
    (dqBr : Dfrac) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr bufReaderStdinReadToEndSym = pl.atomAddr bufReaderStdinReadToEndAtom.id)
    (hcode_br : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl)
    (hven_br_dr : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none)
    (deps : DefaultReadToEndDeps pl ctx m origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr bufReaderStdinReadToEndSym) ctx
      (bufreaderStdinReadToEndSpec pl m brPtr bufPtr vecPtr oldPtr dqBr origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact bufreader_stdin_read_to_end_atom_ok m brPtr bufPtr vecPtr oldPtr dqBr origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed hcode_br hven_br_dr deps

end VerifiedLibraries.RustStd

end
