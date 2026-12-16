/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPoolProbe
public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndRead
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdinDefaultReadToEndV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinDefaultReadToEndWpV4

/-!
# ProofLib V4 Staged-Heap `default_read_to_end::<Stdin>` Bridge (`StdinPoolLoop`)

Connects the ProofLib V4 lowered certificate (`stdinDefaultReadToEnd_lower_l2`) and erased WP
proof (`stdinDefaultReadToEnd_wp`) for `default_read_to_end::<Stdin>` over staged initialization
heaps (`initHeap 1 → initHeap 2`) and arbitrary `block : BitVec 64 → Nat → SepProp`, enabling
`StdinPool.default_read_to_end_pool_init_atom_ok` with zero low-level V1 symbolic execution.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-- Generic staged-heap postcondition properties for `default_read_to_end::<Stdin>` under
    arbitrary physical/slot slack floors `(physSlack, slotsSlack)`. -/
def StdinPoolVecResultProps (oldPtr finalPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail physSlack slotsSlack finalCap physFinal slotsFinal : Nat) : Prop :=
  origStdin.length ≤ finalCap ∧
  finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  finalPtr.toNat + finalCap ≤ 2 ^ 64 ∧
  (finalCap = 0 →
    origStdin = [] ∧ finalPtr = oldPtr ∧ physFinal = physAvail ∧ slotsFinal = slotsAvail) ∧
  (finalCap ≠ 0 →
    8 ≤ finalCap ∧ finalPtr ≠ 0#64 ∧ finalPtr.toNat % 16 = 0 ∧
    finalPtr.toNat + finalCap ≤ USER_VA_LIMIT) ∧
  physSlack ≤ physFinal ∧
  physFinal ≤ physAvail ∧
  slotsSlack ≤ slotsFinal ∧
  slotsFinal ≤ slotsAvail

/-- Generic staged-heap `AbiSpec` for `default_read_to_end::<Stdin>` stepping `initHeap 1` to
    `initHeap 2` with slack floors `(physSlack, slotsSlack)`. -/
def defaultReadToEndPoolV4Spec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      rb.x1 = 0#64 ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
      (origStdin ≠ [] →
        let n0 := (origStdin.take 32).length
        let cap0 := Pure.rawVecGrowCap 0 n0
        Mallocng.Pure.mallocPhysCost cap0 +
          Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + physSlack ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost cap0 +
          Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + slotsSlack ≤ slotsAvail) ∧
      (origStdin = [] → physSlack ≤ physAvail ∧ slotsSlack ≤ slotsAvail)⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap 1 physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 origStdin.length ∧
        StdinPoolVecResultProps oldPtr finalPtr origStdin
          physAvail slotsAvail physSlack slotsSlack finalCap physFinal slotsFinal⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else block finalPtr finalCap) ∗
      stdinStream [] ∗
      initHeap 2 physFinal slotsFinal

#derive_abi_frames defaultReadToEndPoolV4Spec

private theorem abiCallOk_frame_r_pool {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s : AbiSpec} (F : SepProp)
    (hok : AbiCallOk onExit entry ctx s) :
    AbiCallOk onExit entry ctx
      { stackNeed := s.stackNeed
        pre := fun rb => s.pre rb ∗ F
        post := fun rb rb' => s.post rb rb' ∗ F } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have h1 := Reaches.frame F (hok rb s.stackNeed hsp (Nat.le_refl _))
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (by dsimp only; sep_cancel) h1)
  rw [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun rb' => ?_
  dsimp only; sep_cancel

private theorem abiCallOk_bupd_pre_pool {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec}
    (hstack : s1.stackNeed ≤ s2.stackNeed)
    (hpre : ∀ rb, s2.pre rb ⊢ |==> s1.pre rb)
    (hpost : ∀ rb rb', s1.post rb rb' ⊢ s2.post rb rb')
    (hok : AbiCallOk onExit entry ctx s1) :
    AbiCallOk onExit entry ctx s2 := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.bupd_left
    (Entails.trans (by sep_cancel : _ ⊢ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp s2.stackNeed) ∗ s2.pre rb)
      (Entails.trans (sepConj_mono_right (ctx ∗ regsOwn rb ∗ StackBelow rb.sp s2.stackNeed) (hpre rb))
        (bupd_frame_l _ _))) ?_
  have h1 := hok rb s2.stackNeed hsp hstack
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (by sep_cancel) h1)
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Entails.trans (by sep_cancel) (hpost rb rb')

private theorem sepExists4_intro_pool {α β γ δ : Type} (Φ : α → β → γ → δ → SepProp)
    (a : α) (b : β) (c : γ) (d : δ) :
    Φ a b c d ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w :=
  Entails.trans (sepExists_intro (fun w => Φ a b c w) d)
    (Entails.trans (sepExists_intro (fun z => ∃ₛ w, Φ a b z w) c)
      (Entails.trans (sepExists_intro (fun y => ∃ₛ z, ∃ₛ w, Φ a y z w) b)
        (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ∃ₛ w, Φ x y z w) a)))

private theorem max_malloc_req_lt_err_pool {n : Nat}
    (hle : n ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    BitVec.ofNat 64 n < syscallErrThreshold := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hthr : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hthr]
  omega

/-- ProofLib V4 staged-heap theorem for `default_read_to_end::<Stdin>` (`initHeap 1 → initHeap 2`). -/
theorem default_read_to_end_pool_v4_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed : Nat)
    (hcode_dr : ctx ⊢ CodeAtomLoaded defaultReadToEndAtom pl)
    (hcode_probe : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_dr_probe : pl.veneerAt defaultReadToEndAtom.id 0x90 = none)
    (hven_dr_read : pl.veneerAt defaultReadToEndAtom.id 0x150 = none)
    (hven_dr_fg : pl.veneerAt defaultReadToEndAtom.id 0x220 = none)
    (hven_probe_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_probe_mc : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_probe_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_res_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_fg_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_fg_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hven_fg_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none)
    (hmono12 : ∀ pa sa : Nat, initHeap 1 pa sa ⊢ initHeap 2 pa sa)
    (hread : ∀ rem', AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem'))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block 1 physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (bs : List (BitVec 8)) (oldReq pAvail sAvail : Nat),
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec (initHeap 2) block oldP bs oldReq pAvail sAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr defaultReadToEndAtom.id) ctx
      (defaultReadToEndPoolV4Spec initHeap block vecPtr oldPtr origStdin
        physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed) := by
  let chunk0 := origStdin.take 32
  let cap0 := Pure.rawVecGrowCap 0 chunk0.length
  let phys1 := physAvail - Mallocng.Pure.mallocPhysCost cap0
  let slots1 := slotsAvail - Mallocng.Pure.mallocSlotsCost cap0
  let probeV4 : V4CallSpec SepProp :=
    if origStdin = [] then
      { cc := ccId_gpr 1 2
        pre := fun args =>
          ⌜args = [.int .w64 vecPtr] ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          stdinStream [] ∗
          initHeap 1 physAvail slotsAvail
        post := fun _ rv =>
          ⌜rv = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          stdinStream [] ∗
          initHeap 1 physAvail slotsAvail }
    else
      { cc := ccId_gpr 1 2
        pre := fun args =>
          ⌜args = [.int .w64 vecPtr] ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
            Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          stdinStream origStdin ∗
          initHeap 1 physAvail slotsAvail
        post := fun _ rv =>
          ∃ₛ ptr0 : BitVec 64,
            ⌜rv = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk0.length)] ∧
              ptr0 ≠ 0#64 ∧ ptr0.toNat % 16 = 0 ∧
              ptr0.toNat + cap0 ≤ USER_VA_LIMIT ∧ ptr0.toNat + cap0 ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
            ptsToU64 (vecPtr + 8#64) .full ptr0 ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 chunk0.length) ∗
            ptsTo ptr0 .full chunk0 ∗
            ptsToUninit (ptr0 + BitVec.ofNat 64 chunk0.length) (cap0 - chunk0.length) ∗
            block ptr0 cap0 ∗
            stdinStream (origStdin.drop 32) ∗
            initHeap 2 phys1 slots1 }
  let readV4 (rem' : List (BitVec 8)) : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args => match args with
      | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
        ⌜fd = 0#64 ∧ 1 ≤ cnt.toNat ∧ cnt.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        ptsToUninit buf cnt.toNat ∗
        stdinStream rem'
      | _ => ⌜False⌝
    post := fun args rv => match args with
      | [.int .w64 _, .int .w64 buf, .int .w64 cnt] =>
        let m := min cnt.toNat MAX_RW_COUNT
        let chunk := rem'.take m
        ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        ptsTo buf .full chunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
        stdinStream (rem'.drop m)
      | _ => ⌜False⌝
  }
  let fgV4 (outPtr ptr' : BitVec 64) (bs' : List (BitVec 8)) (p' s' : Nat) : V4CallSpec SepProp := {
    cc := ccId_gpr 6 0
    pre := fun args => match args with
      | [.int .w64 outP, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] =>
        let oldReq := x5.toNat * x1.toNat
        let newReq := x5.toNat * x3.toNat
        let align := x4.toNat
        ⌜outP = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ x1 ≠ 0#64 ∧ x2 = ptr' ∧ ptr' ≠ 0#64 ∧
          bs'.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧
          newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ newReq ∧
          Mallocng.Pure.reallocPhysCost newReq ≤ p' ∧
          Mallocng.Pure.reallocSlotsCost newReq ≤ s'⌝ ∗
        drOut24Slot outPtr ∗
        ptsTo ptr' .full bs' ∗
        ptsToUninit (ptr' + BitVec.ofNat 64 bs'.length) (oldReq - bs'.length) ∗
        block ptr' oldReq ∗
        initHeap 2 p' s'
      | _ => ⌜False⌝
    post := fun args rv => match args with
      | [.int .w64 _, .int .w64 x1, .int .w64 _, .int .w64 x3, .int .w64 _, .int .w64 x5] =>
        let oldReq := x5.toNat * x1.toNat
        let newReq := x5.toNat * x3.toNat
        ∃ₛ newPtr : BitVec 64,
          ⌜rv = [] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsToU64 outPtr .full 0#64 ∗
          ptsToU64 (outPtr + 8#64) .full newPtr ∗
          ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
          ptsTo newPtr .full bs' ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs'.length) (newReq - bs'.length) ∗
          block newPtr newReq ∗
          initHeap 2
            (p' - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
            (s' - Mallocng.Pure.reallocSlotsCost newReq)
      | _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 1 2 ∧ spec = probeV4) ∨
      (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ ∃ rem', spec = readV4 rem') ∨
      (sym = 2 ∧ cc = ccId_gpr 6 0 ∧ ∃ outPtr ptr' bs' p' s', spec = fgV4 outPtr ptr' bs' p' s')
    callsInd := fun _ _ _ => False
  }
  have hLower := stdinDefaultReadToEnd_lower_l2 (onExit := onExit) (envCtx := envCtx)
    (256 + allocStackNeed) (48 + reallocStackNeed)
    hcode_dr hven_dr_probe hven_dr_read hven_dr_fg rfl
    (fun spec hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · refine ⟨rfl, ?_⟩
        by_cases hempty : origStdin = []
        · have hprobe_eof := abiCallOk_frame_r_pool (initHeap 1 physAvail slotsAvail)
            (small_probe_read_eof_atom_ok vecPtr oldPtr hcode_probe hven_probe_read (hread []))
          refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_2) (stackNeed := 256 + allocStackNeed)
            (flavor := .sysv) rfl (by dsimp only [smallProbeReadEofSpec]; omega)
            (fun rb => by
              change probeV4.pre [.int .w64 rb.x0] ⊢
                (smallProbeReadEofSpec vecPtr oldPtr).pre rb ∗ initHeap 1 physAvail slotsAvail
              dsimp only [probeV4, smallProbeReadEofSpec]
              simp only [hempty, ↓reduceIte]
              refine pure_sepConj_elim_left fun ⟨hargs, hv24⟩ => ?_
              have hx0 : rb.x0 = vecPtr := by
                have h := congrArg (fun l => l[0]?) hargs; simpa using h
              refine Entails.trans ?_ (by sep_cancel :
                (⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
                  ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                  ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [] ∗
                  initHeap 1 physAvail slotsAvail) ⊢ _)
              exact pure_sepConj_intro_left ⟨hx0, hv24⟩ Entails.rfl)
            (fun rb rb' => by
              change (smallProbeReadEofSpec vecPtr oldPtr).post rb rb' ∗
                  initHeap 1 physAvail slotsAvail ⊢
                probeV4.post [.int .w64 rb.x0] [.int .w64 rb'.x0, .int .w64 rb'.x1]
              dsimp only [probeV4, smallProbeReadEofSpec]
              simp only [hempty, ↓reduceIte]
              refine Entails.trans (by sep_cancel : _ ⊢
                ⌜rb'.x0 = 0#64 ∧ rb'.x1 = 0#64⌝ ∗
                (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                 ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [] ∗
                 initHeap 1 physAvail slotsAvail)) ?_
              refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
              exact pure_sepConj_intro_left (by rw [hr0, hr1]) Entails.rfl)
            hprobe_eof
        · have hprobe_ne := small_probe_read_nonempty_step_atom_ok initHeap block vecPtr oldPtr
            origStdin 1 physAvail slotsAvail allocStackNeed
            hcode_probe hcode_res hcode_fg
            hven_probe_read hven_probe_mc hven_probe_res hven_res_fg hven_fg_shim hven_fg_alloc
            (hread origStdin) hmemcpy hshim halloc
          refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_2) (stackNeed := 256 + allocStackNeed)
            (flavor := .sysv) rfl (Nat.le_refl _)
            (fun rb => by
              change probeV4.pre [.int .w64 rb.x0] ⊢
                (smallProbeReadNonEmptyStepSpec initHeap block vecPtr oldPtr origStdin
                  1 physAvail slotsAvail allocStackNeed).pre rb
              dsimp only [probeV4, smallProbeReadNonEmptyStepSpec]
              simp only [hempty, ↓reduceIte]
              refine pure_sepConj_elim_left fun ⟨hargs, hv24, hp, hs⟩ => ?_
              have hx0 : rb.x0 = vecPtr := by
                have h := congrArg (fun l => l[0]?) hargs; simpa using h
              exact pure_sepConj_intro_left ⟨hx0, hv24, hempty, hp, hs⟩ Entails.rfl)
            (fun rb rb' => by
              change (smallProbeReadNonEmptyStepSpec initHeap block vecPtr oldPtr origStdin
                  1 physAvail slotsAvail allocStackNeed).post rb rb' ⊢
                probeV4.post [.int .w64 rb.x0] [.int .w64 rb'.x0, .int .w64 rb'.x1]
              dsimp only [probeV4, smallProbeReadNonEmptyStepSpec, phys1, slots1, cap0, chunk0]
              simp only [hempty, ↓reduceIte]
              refine sepExists_mono fun ptr0 => ?_
              refine pure_sepConj_elim_left fun ⟨hr0, hr1, hne, hal, hva, h64⟩ => ?_
              exact pure_sepConj_intro_left ⟨by rw [hr0, hr1], hne, hal, hva, h64⟩ Entails.rfl)
            hprobe_ne
      · cases h
      · cases h)
    (fun spec hcall => by
      rcases hcall with ⟨h, _, _⟩ | ⟨_, _, rem', rfl⟩ | ⟨h, _, _⟩
      · cases h
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 32)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change (readV4 rem').pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
              (muslStdinReadSpec rem').pre rb
            dsimp only [readV4, muslStdinReadSpec]
            refine pure_sepConj_elim_left fun ⟨hx0, hx2_pos, hx2_max⟩ => ?_
            have hx2_lt : rb.x2 < syscallErrThreshold := by
              have h := max_malloc_req_lt_err_pool hx2_max
              simpa [BitVec.ofNat_toNat] using h
            have hx2_ne0 : rb.x2 ≠ 0#64 := fun h => by
              have h0 : rb.x2.toNat = 0 := by rw [h]; rfl
              omega
            exact pure_sepConj_intro_left
              ⟨by rw [hx0]; rfl, hx2_lt, fun h => absurd h hx2_ne0⟩
              Entails.rfl)
          (fun rb rb' => by
            change (muslStdinReadSpec rem').post rb rb' ⊢
              (readV4 rem').post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
            dsimp only [readV4, muslStdinReadSpec]
            refine pure_sepConj_elim_left fun hr => ?_
            exact pure_sepConj_intro_left (by rw [hr]) Entails.rfl)
          (hread rem')⟩
      · cases h)
    (fun spec hcall => by
      rcases hcall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, outPtr, ptr', bs', p', s', rfl⟩
      · cases h
      · cases h
      · let fgAbi : AbiSpec := {
          stackNeed := 48 + reallocStackNeed
          pre := fun rb =>
            let oldReq := rb.x5.toNat * rb.x1.toNat
            let newReq := rb.x5.toNat * rb.x3.toNat
            let align := rb.x4.toNat
            ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = ptr' ∧
              ptr' ≠ 0#64 ∧ bs'.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧
              newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ newReq ∧
              Mallocng.Pure.reallocPhysCost newReq ≤ p' ∧
              Mallocng.Pure.reallocSlotsCost newReq ≤ s'⌝ ∗
            drOut24Slot outPtr ∗
            ptsTo ptr' .full bs' ∗
            ptsToUninit (ptr' + BitVec.ofNat 64 bs'.length) (oldReq - bs'.length) ∗
            block ptr' oldReq ∗
            initHeap 2 p' s'
          post := (finishGrowReallocSpec (initHeap 2) block outPtr ptr' bs' p' s' reallocStackNeed).post
        }
        have hfg_raw := finish_grow_realloc_gen_atom_ok (initHeap 2) block outPtr ptr' bs' p' s'
          reallocStackNeed hcode_fg hven_fg_realloc (fun oldReq => hrealloc ptr' bs' oldReq p' s')
        have hfg_abi : AbiCallOk onExit (pl.atomAddr finishGrowAtom.id) ctx fgAbi := by
          refine abiCallOk_bupd_pre_pool
            (s1 := finishGrowReallocSpec (initHeap 2) block outPtr ptr' bs' p' s' reallocStackNeed)
            (Nat.le_refl _)
            (fun rb => by
              dsimp only [fgAbi, finishGrowReallocSpec]
              refine pure_sepConj_elim_left fun hpure => ?_
              refine Entails.trans
                (sepConj_mono_left _ (drOut24Slot_bupd_uninit outPtr)) ?_
              refine Entails.trans (bupd_frame_r _ _) ?_
              refine bupd_mono ?_
              exact pure_sepConj_intro_left hpure Entails.rfl)
            (fun _ _ => Entails.rfl)
            hfg_raw
        refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc6_0) (stackNeed := 48 + reallocStackNeed)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change (fgV4 outPtr ptr' bs' p' s').pre
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
                 .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] ⊢
              fgAbi.pre rb
            exact Entails.rfl)
          (fun rb rb' => by
            change fgAbi.post rb rb' ⊢
              (fgV4 outPtr ptr' bs' p' s').post
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
                 .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] []
            dsimp only [fgAbi, fgV4, finishGrowReallocSpec]
            refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
            refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
            exact pure_sepConj_intro_left ⟨rfl, hne, hal, hva, h64⟩ Entails.rfl)
          hfg_abi⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 3 2
    pre := fun args => match args with
      | [.int .w64 x0, .int .w64 x1, .int .w64 _] =>
        ⌜x0 = vecPtr ∧ x1 = 0#64 ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
          (origStdin ≠ [] →
            let n0 := (origStdin.take 32).length
            let cap0 := Pure.rawVecGrowCap 0 n0
            Mallocng.Pure.mallocPhysCost cap0 +
              Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + physSlack ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost cap0 +
              Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + slotsSlack ≤ slotsAvail) ∧
          (origStdin = [] → physSlack ≤ physAvail ∧ slotsSlack ≤ slotsAvail)⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        stdinStream origStdin ∗
        initHeap 1 physAvail slotsAvail
      | _ => ⌜False⌝
    post := fun _ rets =>
      ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
        ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)] ∧
          StdinPoolVecResultProps oldPtr finalPtr origStdin
            physAvail slotsAvail physSlack slotsSlack finalCap physFinal slotsFinal⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else block finalPtr finalCap) ∗
        stdinStream [] ∗
        initHeap 2 physFinal slotsFinal
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    (v4Spec := v4Spec)
    (show 144 + Nat.max (256 + allocStackNeed) (Nat.max 32 (48 + reallocStackNeed)) ≤
        144 + defaultReadToEndStackRest allocStackNeed reallocStackNeed by
      dsimp only [defaultReadToEndStackRest]
      simp only [Nat.max_def]
      split <;> split <;> omega)
    (fun rb => by
      change (defaultReadToEndPoolV4Spec initHeap block vecPtr oldPtr origStdin
          physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed).pre rb ⊢
        v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
      exact Entails.rfl)
    (fun rb rb' => by
      change v4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
          [.int .w64 rb'.x0, .int .w64 rb'.x1] ⊢
        (defaultReadToEndPoolV4Spec initHeap block vecPtr oldPtr origStdin
          physAvail slotsAvail physSlack slotsSlack allocStackNeed reallocStackNeed).post rb rb'
      dsimp only [v4Spec, defaultReadToEndPoolV4Spec]
      refine sepExists_mono fun fc => sepExists_mono fun fp =>
        sepExists_mono fun pf => sepExists_mono fun sf => ?_
      refine pure_sepConj_elim_left fun ⟨hrv, hprops⟩ => ?_
      have hr0 : rb'.x0 = 0#64 := by have h := congrArg (fun l => l[0]?) hrv; simpa using h
      have hr1 : rb'.x1 = BitVec.ofNat 64 origStdin.length := by
        have h := congrArg (fun l => l[1]?) hrv; simpa using h
      exact pure_sepConj_intro_left ⟨hr0, hr1, hprops⟩ Entails.rfl)
    hLower
    (fun args ab _ => by
      change (v4Spec.pre args ∗ allocaRes stdinDefaultReadToEnd_l2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinDefaultReadToEnd_l2 ab
          (fun rets => |==> (allocaRes stdinDefaultReadToEnd_l2.allocas ab ∗ v4Spec.post args rets))
          _ _ args
      dsimp only [v4Spec]
      split
      · rename_i x0 x1 x2Val
        have halloca : allocaRes stdinDefaultReadToEnd_l2.allocas ab =
            (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) := rfl
        rw [halloca]
        refine Entails.trans (by sep_cancel :
          ((⌜x0 = vecPtr ∧ x1 = 0#64 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
              origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
              (origStdin ≠ [] →
                let n0 := (origStdin.take 32).length
                let cap0 := Pure.rawVecGrowCap 0 n0
                Mallocng.Pure.mallocPhysCost cap0 +
                  Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + physSlack ≤ physAvail ∧
                Mallocng.Pure.mallocSlotsCost cap0 +
                  Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + slotsSlack ≤ slotsAvail) ∧
              (origStdin = [] → physSlack ≤ physAvail ∧ slotsSlack ≤ slotsAvail)⌝ ∗
            ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗
            initHeap 1 physAvail slotsAvail) ∗
           (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp)) ⊢
          ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
          ⌜x0 = vecPtr ∧ x1 = 0#64 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
            origStdin.length ≤ Pure.MAX_STDIN_LEN ∧
            (origStdin ≠ [] →
              let n0 := (origStdin.take 32).length
              let cap0 := Pure.rawVecGrowCap 0 n0
              Mallocng.Pure.mallocPhysCost cap0 +
                Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + physSlack ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost cap0 +
                Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL cap0 origStdin.length + slotsSlack ≤ slotsAvail) ∧
            (origStdin = [] → physSlack ≤ physAvail ∧ slotsSlack ≤ slotsAvail)⌝ ∗
          (ptsToUninit (ab 0) 48 ∗ ptsToU64 vecPtr .full 0#64 ∗
           ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
           stdinStream origStdin ∗ initHeap 1 physAvail slotsAvail ∗ emp)) ?_
        refine pure_sepConj_elim_left fun hab48 =>
          pure_sepConj_elim_left fun ⟨hx0, hx1, hv24, horig_max, hbud_ne, hbud_nil⟩ => ?_
        subst x0 x1
        have hab24_24 : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
          have ha : (ab 0 + 24#64).toNat = (ab 0).toNat + 24 := by
            rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change (ab 0).toNat + 24 < 2 ^ 64; omega)
          omega
        refine stdinDefaultReadToEnd_wp envCtx { tlsBase := 0#64 } ab _
          (initHeap 1) (initHeap 2) block vecPtr oldPtr x2Val origStdin
          physAvail slotsAvail physSlack slotsSlack
          probeV4 (fun rem' _ _ => readV4 rem') (fun ptr' bs' _ _ p' s' => fgV4 (ab 0 + 24#64) ptr' bs' p' s')
          emp _ _
          horig_max hbud_ne
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (by
            dsimp only [probeV4]
            by_cases hempty : origStdin = []
            · simp only [hempty, ↓reduceIte]
              exact pure_sepConj_intro_left ⟨trivial, hv24⟩ Entails.rfl
            · simp only [hempty, ↓reduceIte]
              have ⟨hp, hs⟩ := hbud_ne hempty
              dsimp only [cap0, chunk0] at hp hs ⊢
              exact pure_sepConj_intro_left ⟨trivial, hv24, by omega, by omega⟩ Entails.rfl)
          (fun hempty rv => by
            dsimp only [probeV4]; simp only [hempty, ↓reduceIte]; exact Entails.rfl)
          (fun hne rv => by
            dsimp only [probeV4]; simp only [hne, ↓reduceIte]; exact Entails.rfl)
          (fun rem' _ _ => Or.inr (Or.inl ⟨rfl, rfl, rem', rfl⟩))
          (fun rem' buf' n' h1 hmax => by
            have hlt64 : n' < 2 ^ 64 := by
              have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
            have hto : (BitVec.ofNat 64 n').toNat = n' := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
            change (ptsToUninit buf' n' ∗ stdinStream rem') ⊢
              ⌜(0#64 : BitVec 64) = 0#64 ∧ 1 ≤ (BitVec.ofNat 64 n').toNat ∧
                (BitVec.ofNat 64 n').toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
              ptsToUninit buf' (BitVec.ofNat 64 n').toNat ∗ stdinStream rem'
            rw [hto]
            exact pure_sepConj_intro_left ⟨rfl, h1, hmax⟩ Entails.rfl)
          (fun rem' buf' n' _ hmax rv => by
            have hlt64 : n' < 2 ^ 64 := by
              have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
            have hto : (BitVec.ofNat 64 n').toNat = n' := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
            change (let m := min (BitVec.ofNat 64 n').toNat MAX_RW_COUNT
              let chunk := rem'.take m
              ⌜rv = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
              ptsTo buf' .full chunk ∗
              ptsToUninit (buf' + BitVec.ofNat 64 chunk.length) ((BitVec.ofNat 64 n').toNat - chunk.length) ∗
              stdinStream (rem'.drop m)) ⊢ _
            rw [hto]
            exact Entails.rfl)
          (fun ptr' bs' _ _ p' s' => Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 24#64, ptr', bs', p', s', rfl⟩))
          (fun ptr' bs' oldCap' p' s' h8 holdLe hbsLen hptrNe hp hs => by
            let newCap := Pure.defaultReadGrowCap oldCap'
            have hnewMax : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
              Pure.defaultReadGrowCap_le_max_malloc_req holdLe horig_max
            have hnewGt : oldCap' < newCap := Pure.defaultReadGrowCap_gt oldCap'
            have hnewPos : 1 ≤ newCap := Pure.defaultReadGrowCap_pos oldCap'
            have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
            have holdLt64 : oldCap' < 2 ^ 64 := by
              have : Pure.MAX_STDIN_LEN = 10 * 2 ^ 30 := rfl; omega
            have hnewLt64 : newCap < 2 ^ 64 := by omega
            have htoOld : (BitVec.ofNat 64 oldCap').toNat = oldCap' := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt holdLt64]
            have htoNew : (BitVec.ofNat 64 newCap).toNat = newCap := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewLt64]
            have holdNe0 : BitVec.ofNat 64 oldCap' ≠ 0#64 := fun h => by
              have hv := congrArg BitVec.toNat h; rw [htoOld] at hv
              change oldCap' = 0 at hv; omega
            change (drOut24Slot (ab 0 + 24#64) ∗ ptsTo ptr' .full bs' ∗
              block ptr' oldCap' ∗ initHeap 2 p' s') ⊢
              (let oldReq := (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap').toNat
               let newReq := (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat
               let align := (1#64 : BitVec 64).toNat
               ⌜ab 0 + 24#64 = ab 0 + 24#64 ∧ (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
                 BitVec.ofNat 64 oldCap' ≠ 0#64 ∧ ptr' = ptr' ∧ ptr' ≠ 0#64 ∧
                 bs'.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧
                 newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ newReq ∧
                 Mallocng.Pure.reallocPhysCost newReq ≤ p' ∧
                 Mallocng.Pure.reallocSlotsCost newReq ≤ s'⌝ ∗
               drOut24Slot (ab 0 + 24#64) ∗
               ptsTo ptr' .full bs' ∗
               ptsToUninit (ptr' + BitVec.ofNat 64 bs'.length) (oldReq - bs'.length) ∗
               block ptr' oldReq ∗
               initHeap 2 p' s')
            dsimp only
            have h1Old : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap').toNat = oldCap' := by
              rw [htoOld]; change 1 * oldCap' = oldCap'; exact Nat.one_mul _
            have h1New : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
              rw [htoNew]; change 1 * newCap = newCap; exact Nat.one_mul _
            rw [h1Old, h1New, hbsLen, Nat.sub_self, ptsToUninit_zero]
            refine pure_sepConj_intro_left
              ⟨rfl, hab24_24, holdNe0, rfl, hptrNe, by omega, by omega, hnewPos, hnewMax,
                by decide, by change 1 ≤ newCap; omega, hp, hs⟩ ?_
            sep_cancel)
          (fun ptr' bs' oldCap' p' s' h8 holdLe _ _ _ _ rv => by
            let newCap := Pure.defaultReadGrowCap oldCap'
            have hnewMax : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
              Pure.defaultReadGrowCap_le_max_malloc_req holdLe horig_max
            have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
            have holdLt64 : oldCap' < 2 ^ 64 := by
              have : Pure.MAX_STDIN_LEN = 10 * 2 ^ 30 := rfl; omega
            have hnewLt64 : newCap < 2 ^ 64 := by omega
            have htoOld : (BitVec.ofNat 64 oldCap').toNat = oldCap' := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt holdLt64]
            have htoNew : (BitVec.ofNat 64 newCap).toNat = newCap := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewLt64]
            have h1Old : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap').toNat = oldCap' := by
              rw [htoOld]; change 1 * oldCap' = oldCap'; exact Nat.one_mul _
            have h1New : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
              rw [htoNew]; change 1 * newCap = newCap; exact Nat.one_mul _
            have ha32 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
            have ha40 : (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
            change (let oldReq := (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap').toNat
              let newReq := (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat
              ∃ₛ newPtr : BitVec 64,
                ⌜rv = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
                ptsToU64 ((ab 0 + 24#64) + 8#64) .full newPtr ∗
                ptsToU64 ((ab 0 + 24#64) + 16#64) .full (BitVec.ofNat 64 newReq) ∗
                ptsTo newPtr .full bs' ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs'.length) (newReq - bs'.length) ∗
                block newPtr newReq ∗
                initHeap 2
                  (p' - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
                  (s' - Mallocng.Pure.reallocSlotsCost newReq)) ⊢ _
            dsimp only
            rw [h1Old, h1New, ha32, ha40]
            exact Entails.rfl)
          (fun hempty => by
            subst hempty
            have ⟨hpSlack, hsSlack⟩ := hbud_nil rfl
            have hprops : StdinPoolVecResultProps oldPtr oldPtr [] physAvail slotsAvail
                physSlack slotsSlack 0 physAvail slotsAvail :=
              ⟨Nat.le_refl 0, Nat.zero_le _, Nat.le_of_lt oldPtr.isLt,
                fun _ => ⟨rfl, rfl, rfl, rfl⟩,
                fun hne => absurd rfl hne,
                hpSlack, Nat.le_refl _, hsSlack, Nat.le_refl _⟩
            refine Entails.trans ?_ (bupd_intro _)
            have h12 := hmono12 physAvail slotsAvail
            refine Entails.trans
              (Entails.trans (by sep_cancel : _ ⊢
                initHeap 1 physAvail slotsAvail ∗
                (ptsToUninit (ab 0) 48 ∗ ptsToU64 vecPtr .full 0#64 ∗
                 ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                 ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream []))
                (sepConj_mono_left _ h12)) ?_
            refine Entails.trans (pure_sepConj_intro_left hab48 Entails.rfl) ?_
            refine Entails.trans (by sep_cancel : _ ⊢
              (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ∗
              (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
               ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [] ∗
               initHeap 2 physAvail slotsAvail)) ?_
            refine sepConj_mono_right _ ?_
            refine Entails.trans ?_ (sepExists4_intro_pool _ 0 oldPtr physAvail slotsAvail)
            simp only [List.length_nil, Nat.sub_zero, ↓reduceIte, ptsTo_nil, ptsToUninit_zero,
              emp_sepConj]
            refine pure_sepConj_intro_left ⟨trivial, hprops⟩ ?_
            sep_cancel)
          (fun _ finalCap physFinal slotsFinal finalPtr hfc8 hfcMax horigLe hfpNe hfpAl hfpVa hfp64
              hpSlack hsSlack hpLe hsLe => by
            have hfcNe0 : finalCap ≠ 0 := by omega
            have hprops : StdinPoolVecResultProps oldPtr finalPtr origStdin physAvail slotsAvail
                physSlack slotsSlack finalCap physFinal slotsFinal :=
              ⟨horigLe, hfcMax, hfp64,
                fun h0 => absurd h0 hfcNe0,
                fun _ => ⟨hfc8, hfpNe, hfpAl, hfpVa⟩,
                hpSlack, hpLe, hsSlack, hsLe⟩
            let restPost : SepProp :=
              ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
              ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
              ptsTo finalPtr .full origStdin ∗
              ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
              block finalPtr finalCap ∗
              stdinStream [] ∗
              initHeap 2 physFinal slotsFinal
            refine Entails.trans (by dsimp only [restPost]; sep_cancel : _ ⊢
              (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
               ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ drOut24Slot (ab 0 + 24#64)) ∗ restPost) ?_
            refine Entails.trans (sepConj_mono_left restPost (bupd_reclaim_dr_scratch_slot (ab 0) 0#64)) ?_
            refine Entails.trans (bupd_frame_r _ restPost) ?_
            refine bupd_mono ?_
            refine Entails.trans (pure_sepConj_intro_left hab48 Entails.rfl) ?_
            refine Entails.trans (by sep_cancel : _ ⊢
              (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) ∗ restPost) ?_
            refine sepConj_mono_right _ ?_
            refine Entails.trans ?_ (sepExists4_intro_pool _ finalCap finalPtr physFinal slotsFinal)
            simp only [hfcNe0, ↓reduceIte]
            exact pure_sepConj_intro_left ⟨trivial, hprops⟩ Entails.rfl)
      · exact pure_sepConj_elim_left False.elim)

end VerifiedLibraries.RustStd

end