/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndBase
import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndWpV4

/-!
# `<Stdin as Read>::read_to_end` (`StdinReadToEnd`)

Re-exports `<BufReader<StdinRaw> as Read>::read_to_end` from `StdinReadToEndBase` and verifies
`<Stdin as Read>::read_to_end` (`stdinReadToEndAtom`, 272 B): acquires the uncontended `Stdin`
futex `Mutex` via `__aarch64_cas4_acq`, checks `GLOBAL_PANIC_COUNT == 0`, invokes
`<BufReader<StdinRaw> as Read>::read_to_end`, unlocks via `__aarch64_swp4_rel`, and restores
`StdinInstanceReady pl m`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

abbrev stdinReadToEndAtom : CodeAtom :=
  rNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_endAtom

abbrev stdinReadToEndSym : String :=
  "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"

abbrev stdinGlobalPanicCountSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

/-- Persistent code, GOT, veneer, and leaf call obligations for `<Stdin as Read>::read_to_end`. -/
structure StdinReadToEndDeps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : Prop where
  hcode_sr    : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl
  hcode_br    : ctx ⊢ CodeAtomLoaded bufReaderStdinReadToEndAtom pl
  hgot_panic  : ctx ⊢ GotSlotFrozen pl (.sym stdinGlobalPanicCountSym false)
  hven_cas4   : pl.veneerAt stdinReadToEndAtom.id 0x28 = none
  hven_br     : pl.veneerAt stdinReadToEndAtom.id 0x58 = none
  hven_swp4   : pl.veneerAt stdinReadToEndAtom.id 0x7c = none
  hven_br_dr  : pl.veneerAt bufReaderStdinReadToEndAtom.id 0xe8 = none
  hcas4       : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
                  (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32)
  hswp4       : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
                  (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32)
  drDeps      : DefaultReadToEndDeps pl ctx m origStdin
                  physAvail slotsAvail allocStackNeed reallocStackNeed

/-- Contract for `<std::io::Stdin as std::io::Read>::read_to_end(&mut self, buf)` on an
    initialized `StdinInstanceReady pl m` and an empty `Vec<u8>` (`(0, oldPtr, 0)`). -/
def stdinReadToEndSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 336 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    StdinInstanceReady pl m ∗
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
      ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      StdinInstanceReady pl m ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      stdinStream [] ∗
      m.Heap physFinal slotsFinal

#derive_abi_frames stdinReadToEndSpec

theorem stdin_read_to_end_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (deps : StdinReadToEndDeps pl ctx m dqLse lseFlag origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.atomAddr stdinReadToEndAtom.id) ctx
      (stdinReadToEndSpec pl m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rcases deps with ⟨hcode_sr, hcode_br, hgot_panic,
    hven_cas4, hven_br, hven_swp4, hven_br_dr, hcas4, hswp4, drDeps⟩
  let drRest := defaultReadToEndStackRest allocStackNeed reallocStackNeed
  let extraPre : SepProp :=
    ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
      Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    m.Heap physAvail slotsAvail
  let extraPost : SepProp :=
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
  have hCore := stdinReadToEnd_v4_abi m selfPtr vecPtr dqSelf dqLse dqPanic lseFlag
    (272 + drRest) (BitVec.ofNat 64 origStdin.length) extraPre extraPost
    hcode_sr hgot_panic hven_cas4 hven_br hven_swp4 hcas4 hswp4
    (fun bufPtr => by
      have hbr_ok := bufreader_stdin_read_to_end_atom_ok m (stdinInstanceAddr pl + 8#64)
        bufPtr vecPtr oldPtr .full origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed
        hcode_br hven_br_dr drDeps
      refine AbiCallOk.conseq
        (spec := bufreaderStdinReadToEndSpec pl m (stdinInstanceAddr pl + 8#64) bufPtr vecPtr oldPtr
          .full origStdin physAvail slotsAvail allocStackNeed reallocStackNeed)
        (Nat.le_refl _)
        (fun rb => by
          dsimp only [bufreaderStdinReadToEndSpec, extraPre]
          have hpull :
              (⌜rb.x0 = stdinInstanceAddr pl + 8#64 ∧ rb.x1 = vecPtr ∧
                  (stdinInstanceAddr pl + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
                ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
                ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
                ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
                (⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
                    Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
                    Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
                  ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                  ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
                  m.Heap physAvail slotsAvail)) ⊢
              ⌜rb.x0 = stdinInstanceAddr pl + 8#64 ∧ rb.x1 = vecPtr ∧
                (stdinInstanceAddr pl + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
              ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
                Pure.stdinReadPhysBudget origStdin.length ≤ physAvail ∧
                Pure.stdinReadSlotsBudget ≤ slotsAvail⌝ ∗
              (ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
               ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
               ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
               ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
               ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
               m.Heap physAvail slotsAvail) := by sep_cancel
          refine Entails.trans hpull (pure_sepConj_elim_left fun ⟨h0, h1, h32⟩ =>
            pure_sepConj_elim_left fun ⟨hv24, hlen, hphys, hslots⟩ => ?_)
          have ha24 : (stdinInstanceAddr pl + 8#64) + 16#64 = stdinInstanceAddr pl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha32 : (stdinInstanceAddr pl + 8#64) + 24#64 = stdinInstanceAddr pl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha24, ha32]
          exact pure_sepConj_intro_left ⟨h0, h1, h32, hv24, hlen, hphys, hslots⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [bufreaderStdinReadToEndSpec, extraPost]
          refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
            sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
          refine pure_sepConj_elim_left fun ⟨hr0, hr1, hprops⟩ => ?_
          have ha24 : (stdinInstanceAddr pl + 8#64) + 16#64 = stdinInstanceAddr pl + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha32 : (stdinInstanceAddr pl + 8#64) + 24#64 = stdinInstanceAddr pl + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha24, ha32]
          refine pure_sepConj_intro_left ⟨hr0, hr1⟩ ?_
          simp only [sepExists_sepConj_right]
          refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
          sep_cancel)
        hbr_ok)
  refine AbiCallOk.conseq (show 64 + (272 + drRest) ≤ 336 + drRest by omega)
    (fun rb => by
      dsimp only [stdinReadToEndSpec, extraPre]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hv24, hlen, hphys, hslots⟩ => ?_
      refine pure_sepConj_intro_left ⟨hx0, hx1⟩ ?_
      sep_cancel)
    (fun _ rb' => by
      dsimp only [stdinReadToEndSpec, extraPost]
      refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
      simp only [sepExists_sepConj_right]
      refine sepExists_elim fun finalCap => sepExists_elim fun finalPtr =>
        sepExists_elim fun physFinal => sepExists_elim fun slotsFinal => ?_
      refine Entails.trans ?_ (sepExists4_intro_sr _ finalCap finalPtr physFinal slotsFinal)
      refine Entails.trans (by sep_cancel :
        (ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
         ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
         StdinInstanceReady pl m ∗
         (⌜StdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
          ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
          ptsTo finalPtr .full origStdin ∗
          ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
          (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
          stdinStream [] ∗ m.Heap physFinal slotsFinal)) ⊢
        ⌜StdinVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail finalCap physFinal slotsFinal⌝ ∗
        (ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
         ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
         StdinInstanceReady pl m ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
         ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
         ptsTo finalPtr .full origStdin ∗
         ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
         (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
         stdinStream [] ∗ m.Heap physFinal slotsFinal)) ?_
      refine pure_sepConj_elim_left fun hprops => ?_
      exact pure_sepConj_intro_left ⟨hr0, hr1, hprops⟩ Entails.rfl)
    hCore

@[fn_spec "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"]
theorem stdin_read_to_end_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr vecPtr oldPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr stdinReadToEndSym = pl.atomAddr stdinReadToEndAtom.id)
    (deps : StdinReadToEndDeps pl ctx m dqLse lseFlag origStdin
      physAvail slotsAvail allocStackNeed reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr stdinReadToEndSym) ctx
      (stdinReadToEndSpec pl m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact stdin_read_to_end_atom_ok m selfPtr vecPtr oldPtr dqSelf dqLse dqPanic lseFlag origStdin
    physAvail slotsAvail allocStackNeed reallocStackNeed deps

end VerifiedLibraries.RustStd

end
