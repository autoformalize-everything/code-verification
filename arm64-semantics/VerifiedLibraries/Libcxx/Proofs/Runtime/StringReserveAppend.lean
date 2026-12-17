/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.L2.Raise
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.ReserveDecomp
import VerifiedLibraries.Libcxx.Generated.AppendDecomp
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.StringReserveAppendWp

/-!
# LLVM `libc++` `basic_string<char>::reserve` & `append(const char*, size_t)` Proofs

Machine-code `AbiCallOk` contracts over abstract `pl : LinkPlacement`, verified via ProofLib V4
(generated `ReserveDecomp` / `AppendDecomp` + `reserve_wpFnTerm` / `append_wpFnTerm` +
`abiCallOk_of_v4_noTpidr`):
1. `std::__1::basic_string<char>::reserve(size_t)` (`std_1_basic_string_reserveAtom`, 47 insns):
   proves both the zero-allocation no-op path (`requestedCap ≤ currentCap`) and the heap-growth
   path (`_Znwm` → `memmove` → conditional `_ZdlPvm` → Long header update with
   `cap ≥ requestedCap + 1`).
2. `std::__1::basic_string<char>::append(const char*, size_t)`
   (`string_std_1_basic_string_append_s15Atom`, 51 insns):
   proves both the zero-allocation fast in-place path (`bs.length + n ≤ currentUsableCap`,
   covering `n = 0`, SSO, and Long) and the slow growth path delegating to
   `__grow_by_and_replace` (parametric over `libcxxStringGrowByAndReplaceCappedSpec`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

private theorem reserveAtom_live_relocs :
    ∀ r ∈ std_1_basic_string_reserveAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      ProofLib.Arm64.V4.isLiveAtomOffset
        VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_hints r.offset →
      r.offset = 0x60 ∨ r.offset = 0x84 ∨ r.offset = 0x94 := by
  unfold ProofLib.Arm64.V4.isLiveAtomOffset
  decide

private theorem appendAtom_relocs_offs :
    ∀ r ∈ string_std_1_basic_string_append_s15Atom.relocs,
      r.offset = 0x70 ∨ r.offset = 0x94 := by
  decide

/-! ## 1. `basic_string<char>::reserve(size_t)` -/

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::reserve(size_t)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm`, 47 insns):
    - If `requestedCap` fits within the current usable capacity (`22` in SSO, `cap - 1` in Long),
      returns without allocation or mutation, preserving the string and heap budget.
    - Otherwise allocates `newCap = Pure.alignAllocSize requestedCap` via `_Znwm`, copies
      `bs ++ [0#8]` via `memmove`, frees any old Long buffer via `_ZdlPvm`, and updates the
      string to `LibcxxStringLongAt` with `cap ≥ requestedCap + 1`. -/
@[expose] def libcxxStringReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + max newStack deleteStack
  pre := fun rb =>
    let newCap := Pure.alignAllocSize rb.x1.toNat
    ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := Pure.alignAllocSize rb.x1.toNat
    ((⌜rb.x1.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt rb.x0 bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜rb.x1.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr)) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
        slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames libcxxStringReserveSpec

/-- Forget the post-`reserve` capacity guarantee to obtain a plain `LibcxxStringAt`. -/
theorem libcxxStringReservePost_to_stringAt {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {reqCap : Nat} :
    ((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜reqCap + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ⊢
      LibcxxStringAt block strPtr bs := by
  apply sepOr_elim
  · refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr bs); sep_frame
  · apply sepExists_elim; intro cap
    apply sepExists_elim; intro dataPtr
    refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr bs cap dataPtr); sep_frame

/-- `std_1_basic_string_reserveAtom` (`basic_string<char>::reserve(size_t)`, 47 insns). -/
theorem libcxx_string_reserve_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_reserveAtom.id) ctx
      (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧ spec = reserveNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ ccId = 2 ∧ spec = reserveMemmoveV4Spec .full (bs ++ [0#8])) ∨
        (sym = 2 ∧ ccId = 3 ∧ ∃ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
          spec = reserveDelV4Spec heap block ptr cap physAfter slotsAfter)
      callsInd := fun _ _ _ => False }
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 strPtr, .int .w64 reqCapBv] =>
            let newCap := Pure.alignAllocSize reqCapBv.toNat
            ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
            ReserveStringMatAt block strPtr bs ∗
            heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 strPtr, .int .w64 reqCapBv], [] =>
            let newCap := Pure.alignAllocSize reqCapBv.toNat
            ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
             (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
               ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
            (∃ₛ phys' slots' : Nat,
              ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
                slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
              heap phys' slots')
        | _, _ => ⌜False⌝ }
  let matSpec : AbiSpec :=
    { stackNeed := 80 + max newStack deleteStack
      pre := fun rb =>
        let newCap := Pure.alignAllocSize rb.x1.toNat
        ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
        ReserveStringMatAt block rb.x0 bs ∗
        heap physAvail slotsAvail
      post := (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack).post }
  have hVenLive : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded std_1_basic_string_reserveAtom
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases reserveAtom_live_relocs r hr hkind hlive with h | h | h <;> rw [h]
    · exact hven_new
    · exact hven_memmove
    · exact hven_del
  let cStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then newStack else if d.sym == 2 then deleteStack else 0
  have hLower1With := ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit std_1_basic_string_reserveAtom pl ctx
    VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_ccTable
    VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_cc
    VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_hints
    VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l1
    envCtx (max newStack deleteStack) cStack
    rfl (fun _ h => h) (by decide) hcode hVenLive
    ((Bool.and_eq_true _ _).mp
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_atom_no_tpidr_ok).1
    (by
      intro d hd
      simp only [VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · cases hCc
        change some (AtomSep.ABI.V2.CallSig.c 1 1 newStack .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            fnSpecAt_reserveNewV4 hnew⟩
        · cases h
        · cases h
      · cases hCc
        change some (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩
        · cases h
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            fnSpecAt_reserveMemmoveV4 hmemmove⟩
        · cases h
      · cases hCc
        change some (AtomSep.ABI.V2.CallSig.c 2 0 deleteStack .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ptr, cap, physAfter, slotsAfter, rfl⟩
        · cases h
        · cases h
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            fnSpecAt_reserveDelV4 (hdel ptr cap physAfter slotsAfter)⟩)
  have hRef : ProofLib.V4.FnRefinesTerm ProofLib.Arm64.V4.arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx)
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l2
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term ProofLib.Arm64.V4.arm64V4Arch .erased ctx
      (inferInstance : SepPersistent ctx)
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l1
      ProofLib.V4.L2.L2Hints.default
      (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.default])
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup,
        ProofLib.V4.L2.L2Hints.default])
  have hLower : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_basic_string_reserveAtom.id) ctx envCtx
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_cc
      (80 + max newStack deleteStack) .sysv
      VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l2 :=
    (ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith.of_refines
      (fnHi := VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l2)
      (fnLo := VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l1)
      rfl (Entails.refl _) hRef hLower1With).forget
  have hMat : AbiCallOk onExit (pl.atomAddr std_1_basic_string_reserveAtom.id) ctx matSpec := by
    refine abiCallOk_of_v4_noTpidr
      (cc := VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_cc)
      (fn := VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l2) (v4Spec := v4Spec)
      (Nat.le_refl _) (fun rb => Entails.refl _) (fun rb rb' => Entails.refl _) hLower ?_
    intro args ab
    have hAlloc : ProofLib.Arm64.V4.allocaRes
        VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l2.allocas ab = emp := rfl
    rw [hAlloc]
    dsimp only [v4Spec]
    split
    · rename_i strPtr reqCapBv
      refine Entails.trans (by sep_perm) ?_
      have hWp := reserve_wpFnTerm (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (onExit := fun out _ => onExit out) (heap := heap) (block := block) (bs := bs)
        (physAvail := physAvail) (slotsAvail := slotsAvail) strPtr reqCapBv
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun ptr cap => Or.inr (Or.inr ⟨rfl, rfl, ptr, cap, _, _, rfl⟩))
      refine Entails.trans hWp ?_
      refine ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx
        { tlsBase := 0#64 } VerifiedLibraries.Libcxx.Generated.ReserveDecomp.reserve_l2 ab
        ?_ ?_ (fun _ _ h => h) _
      · intro rets
        refine bupd_mono ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        sep_perm
      · intro rets
        refine bupd_mono ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        sep_perm
    · exact pure_sepConj_elim_left False.elim
  exact abiCallOk_materialize_libcxxStringAt (block := block) (bs := bs) (s2 := matSpec)
    (frame := fun rb =>
      let newCap := Pure.alignAllocSize rb.x1.toNat
      ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (Nat.le_refl _)
    (fun rb => by dsimp only [libcxxStringReserveSpec]; sep_perm)
    (fun rb => by dsimp only [matSpec]; sep_perm)
    (fun rb rb' => Entails.refl _)
    hMat

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm"]
theorem libcxx_string_reserve_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm" =
      pl.atomAddr std_1_basic_string_reserveAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm")
      ctx (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ libcxx_string_reserve_atom_ok
    heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove hven_del hnew hmemmove hdel

/-! ## 2. `basic_string<char>::append(const char*, size_t)` -/

/-- Unified AAPCS64 contract for
    `std::__1::basic_string<char>::append(const char* s, size_t n)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm`, 51 insns):
    - When `bs.length + srcBs.length` fits within the current usable capacity (`22` in SSO,
      `cap - 1` in Long), copies `srcBs` in place via `memmove` (skipped when `srcBs = []`),
      writes the trailing NUL, and updates the length with zero heap allocation.
    - Otherwise delegates to `__grow_by_and_replace`.
    Returns `this` (`rb'.x0 = rb.x0`) and preserves `ptsTo rb.x1 dq srcBs`. -/
@[expose] def libcxxStringAppendSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + growStack
  pre := fun rb =>
    ⌜rb.x2.toNat = srcBs.length ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x1 dq srcBs ∗
    heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
    ptsTo rb.x1 dq srcBs ∗
    heapPost

#derive_abi_frames libcxxStringAppendSpec

/-- `string_std_1_basic_string_append_s15Atom`
    (`basic_string<char>::append(const char*, size_t)`, 51 insns). -/
theorem libcxx_string_append_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id) ctx
      (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧
          spec = appendGrowV4Spec heapPre heapPost block dq bs srcBs growGuard) ∨
        (sym = 1 ∧ ccId = 2 ∧ spec = reserveMemmoveV4Spec dq srcBs)
      callsInd := fun _ _ _ => False }
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 nBv] =>
            ⌜nBv.toNat = srcBs.length ∧
              (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
            ReserveStringMatAt block strPtr bs ∗
            ptsTo srcPtr dq srcBs ∗
            heapPre
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 strPtr, .int .w64 srcPtr, _], [.int .w64 rv] =>
            ⌜rv = strPtr⌝ ∗
            LibcxxStringAt block strPtr (bs ++ srcBs) ∗
            ptsTo srcPtr dq srcBs ∗
            heapPost
        | _, _ => ⌜False⌝ }
  let matSpec : AbiSpec :=
    { stackNeed := 48 + growStack
      pre := fun rb =>
        ⌜rb.x2.toNat = srcBs.length ∧
          (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
        ReserveStringMatAt block rb.x0 bs ∗
        ptsTo rb.x1 dq srcBs ∗
        heapPre
      post := (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack).post }
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_basic_string_append_s15Atom pl := by
    refine Entails.trans (affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    rcases appendAtom_relocs_offs r hr with h | h <;> rw [h]
    · exact hven_grow
    · exact hven_memmove
  let cStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then growStack else 0
  have hLower := (VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_lowerSoundWith
    onExit pl ctx envCtx growStack cStack hcode hVen
    (by
      intro d hd
      simp only [VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [cStack] <;> omega)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_hints,
        List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · cases hCc
        change some (AtomSep.ABI.V2.CallSig.c 8 0 growStack .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h, _⟩
        · exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef_grow,
            by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
              fnSpecAt_appendGrowV4 hgrow⟩
        · cases h
      · cases hCc
        change some (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) = some sig at hSig; cases hSig
        rcases hCall with ⟨h, _⟩ | ⟨_, _, rfl⟩
        · cases h
        · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            fnSpecAt_reserveMemmoveV4 hmemmove⟩)).forget
  have hMat : AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id) ctx
      matSpec := by
    refine abiCallOk_of_v4_noTpidr
      (cc := VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_cc)
      (fn := VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_l2) (v4Spec := v4Spec)
      (Nat.le_refl _) (fun rb => Entails.refl _) (fun rb rb' => Entails.refl _) hLower ?_
    intro args ab
    have hAlloc : ProofLib.Arm64.V4.allocaRes
        VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_l2.allocas ab = emp := rfl
    rw [hAlloc]
    dsimp only [v4Spec]
    split
    · rename_i strPtr srcPtr nBv
      refine Entails.trans (by sep_perm) ?_
      have hWp := append_wpFnTerm (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (onExit := fun out _ => onExit out) (heapPre := heapPre) (heapPost := heapPost)
        (block := block) (dq := dq) (bs := bs) (srcBs := srcBs) (growGuard := growGuard)
        strPtr srcPtr nBv
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (Or.inr ⟨rfl, rfl, rfl⟩)
        hheap
      refine Entails.trans hWp ?_
      refine ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx
        { tlsBase := 0#64 } VerifiedLibraries.Libcxx.Generated.AppendDecomp.append_l2 ab
        ?_ ?_ (fun _ _ h => h) _
      · intro rets
        refine bupd_mono ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        refine Entails.trans (by sep_perm : _ ⊢
          emp ∗ (LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost)) ?_
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
      · intro rets
        refine bupd_mono ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        refine Entails.trans (by sep_perm : _ ⊢
          emp ∗ (LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost)) ?_
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
    · exact pure_sepConj_elim_left False.elim
  exact abiCallOk_materialize_libcxxStringAt (block := block) (bs := bs) (s2 := matSpec)
    (frame := fun rb =>
      ⌜rb.x2.toNat = srcBs.length ∧
        (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
      ptsTo rb.x1 dq srcBs ∗
      heapPre)
    (Nat.le_refl _)
    (fun rb => by dsimp only [libcxxStringAppendSpec]; sep_perm)
    (fun rb => by dsimp only [matSpec]; sep_perm)
    (fun rb rb' => Entails.refl _)
    hMat

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm"]
theorem libcxx_string_append_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm" =
      pl.atomAddr string_std_1_basic_string_append_s15Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm")
      ctx (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack) :=
  hsym ▸ libcxx_string_append_atom_ok
    heapPre heapPost block dq bs srcBs growGuard growStack
    hcode hven_grow hdef_grow hven_memmove hgrow hmemmove hheap

end VerifiedLibraries.Libcxx

end
