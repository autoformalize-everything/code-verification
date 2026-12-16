/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Generated.ReallocDecomp
public import VerifiedLibraries.Mallocng.Generated.LibcReallocDecomp
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
public import VerifiedLibraries.Mallocng.Proofs.Deps
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
public import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Sep.Tactics

/-!
# `__libc_realloc` Base Contracts, V4 Helpers, `p = NULL` Tail-Jump, & Bitfield Helpers (`ReallocBase`)

Base definitions and ProofLib V4 helpers for `VerifiedLibraries/Mallocng` `realloc` / `__libc_realloc`:
1. `ReallocStateInvExtra` consolidation invariants, `memcpyVecPrefixSpec` / `memcpyVecPrefix_ok`,
   and granularity-parameterized `mallocNonOomSpecAt`, `reallocNullNonOomSpecAt`, `reallocGrowSpecAt`.
2. ProofLib V4 pure-op stepping helpers (`evalPureOps`, `wpOps_pure_prefix`), shared return
   postcondition (`reallocGrowV4Post`), epilogue block 36 (`wp_realloc_epilogue_36`), and
   V4 `p == NULL` tail-jump (`libc_realloc_null_atom_v4_ok_at`).
3. `packMetaFlags`, 4 KiB page-mask, and 32-bit `sxtw` bitfield helpers shared across `mallocng`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.ReallocV4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.Generated.ReallocDecomp
open VerifiedLibraries.Mallocng.Generated.LibcReallocDecomp

/-! ## 0. Generated V4 IR Aliases & Lowering Soundness (`ReallocDecomp` / `LibcReallocDecomp`) -/

abbrev symLibcRealloc : SymId := 0
abbrev ccLibcRealloc : CallConvId := 1

abbrev symMallocImpl : SymId := 0
abbrev symMallocContext : SymId := 1
abbrev symSizeClasses : SymId := 2
abbrev symDebruijn5048 : SymId := 3
abbrev symMemcpy : SymId := 4
abbrev symLibcFree : SymId := 5
abbrev symErrnoLoc : SymId := 6
abbrev symMremap : SymId := 7

abbrev ccMallocImpl : CallConvId := 1
abbrev ccMemcpy : CallConvId := 2
abbrev ccLibcFree : CallConvId := 3
abbrev ccErrnoLoc : CallConvId := 4
abbrev ccMremap : CallConvId := 5

abbrev realloc_l2 : V4Fn := Generated.ReallocDecomp.realloc_l2
abbrev libc_realloc_l2 : V4Fn := Generated.LibcReallocDecomp.libcRealloc_l2

private theorem realloc_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ AtomVeneersLoaded reallocAtom pl := by
  refine atomVeneersLoaded_of_relocs (fun r hr _ => ?_)
  simp only [reallocAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact hpl.ven_realloc

private theorem libc_realloc_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ AtomVeneersLoaded libc_reallocAtom pl := by
  refine atomVeneersLoaded_of_relocs (fun r hr hkind => ?_)
  have hall : libc_reallocAtom.relocs.all (fun y =>
    !(y.kind == .call26 || y.kind == .jump26) ||
    (y.offset == 0x68 || y.offset == 0x264 || y.offset == 0x280 ||
     y.offset == 0x288 || y.offset == 0x2b8 || y.offset == 0x3dc)) = true := by decide
  have h1 := List.all_eq_true.mp hall r hr
  have hoff : r.offset = 0x68 ∨ r.offset = 0x264 ∨ r.offset = 0x280 ∨
      r.offset = 0x288 ∨ r.offset = 0x2b8 ∨ r.offset = 0x3dc := by
    rcases hkind with h | h <;> rw [h] at h1 <;> simp at h1 <;> omega
  rcases hoff with h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_lr_mi1
  · exact hpl.ven_lr_mi2
  · exact hpl.ven_lr_memcpy
  · exact hpl.ven_lr_lf
  · exact hpl.ven_lr_errno
  · exact hpl.ven_lr_mremap

/-- Placement-generic ProofLib V4 lowering soundness for `reallocAtom` (`realloc`). -/
theorem realloc_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (calleeStackNeed : Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hCallRealloc : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls symLibcRealloc ccLibcRealloc spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_realloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 calleeStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr reallocAtom.id) ctx envCtx
      cc2_1 calleeStackNeed .sysv (FrameChunksAbLayout 0 []) realloc_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded reallocAtom pl :=
    Entails.trans (affine_elim ctx) (realloc_veneers_loaded hpl)
  have hLower := realloc_lowerSoundWith onExit pl ctx envCtx calleeStackNeed (fun _ => calleeStackNeed)
    hCode hVen (fun _ _ => Nat.le_refl _) (by
      intro desc calleeCc sig spec hd hlu hsig hcall
      simp only [realloc_hints, List.mem_singleton] at hd
      subst hd
      have hcc : calleeCc = cc2_1 := Option.some.inj (hlu.symm.trans rfl)
      subst hcc
      have hsig' : sig = CallSig.c 2 1 calleeStackNeed .sysv :=
        Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 calleeStackNeed))
      subst hsig'
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallRealloc spec hcall⟩)
  have hcc : realloc_cc = cc2_1 := rfl
  rw [hcc] at hLower
  simpa [realloc_hints, Nat.zero_add] using hLower

/-- Placement-generic ProofLib V4 lowering soundness for `libc_reallocAtom` (`__libc_realloc`). -/
theorem libc_realloc_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hCallMalloc : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls symMallocImpl ccMallocImpl spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 4880 .sysv) spec))
    (hCallMemcpy : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls symMemcpy ccMemcpy spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallFree : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls symLibcFree ccLibcFree spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_free")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 1680 .sysv) spec))
    (hCallMremap : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls symMremap ccMremap spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__mremap")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 144 .sysv) spec))
    (hCallErrno : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls symErrnoLoc ccErrnoLoc spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) spec))
    (hSymCtx : envCtx.symAddr symMallocContext = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr symSizeClasses = pl.symAddr "__malloc_size_classes")
    (hSymDeb : envCtx.symAddr symDebruijn5048 = pl.atomAddr debruijn32_5048AtomId) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr libc_reallocAtom.id) ctx envCtx
      cc2_1 4960 .sysv (FrameChunksAbLayout 80 (List.replicate 10 .saved)) libc_realloc_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded libc_reallocAtom pl :=
    Entails.trans (affine_elim ctx) (libc_realloc_veneers_loaded hpl)
  let cStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == symMallocImpl then 4880
    else if d.sym == symLibcFree then 1680
    else if d.sym == symMremap then 144
    else 0
  have hLower := libcRealloc_lowerSoundWith onExit pl ctx envCtx 4880 cStack
    hCode hVen
    (by
      intro d hd
      simp only [libcRealloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hd hlu hsig hcall
      simp only [libcRealloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · have hcc : calleeCc = cc1_1 := Option.some.inj (hlu.symm.trans rfl)
        subst hcc
        have hsig' : sig = CallSig.c 1 1 4880 .sysv :=
          Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_1 4880))
        subst hsig'
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallMalloc spec hcall⟩
      · have hcc : calleeCc = cc3_1 := Option.some.inj (hlu.symm.trans rfl)
        subst hcc
        have hsig' : sig = CallSig.c 3 1 0 .sysv :=
          Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 0))
        subst hsig'
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallMemcpy spec hcall⟩
      · have hcc : calleeCc = cc1_0 := Option.some.inj (hlu.symm.trans rfl)
        subst hcc
        have hsig' : sig = CallSig.c 1 0 1680 .sysv :=
          Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc1_0 1680))
        subst hsig'
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallFree spec hcall⟩
      · have hcc : calleeCc = cc0_1 := Option.some.inj (hlu.symm.trans rfl)
        subst hcc
        have hsig' : sig = CallSig.c 0 1 0 .sysv :=
          Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc0_1 0))
        subst hsig'
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallErrno spec hcall⟩
      · have hcc : calleeCc = cc4_1 := Option.some.inj (hlu.symm.trans rfl)
        subst hcc
        have hsig' : sig = CallSig.c 4 1 144 .sysv :=
          Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc4_1 144))
        subst hsig'
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallMremap spec hcall⟩)
    (by
      intro desc hd
      simp only [libcRealloc_hints, List.mem_singleton] at hd
      subst hd
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSymSc)
    (by
      intro desc hd
      simp only [libcRealloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSymCtx
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSymDeb
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSymSc)
  exact hLower

end VerifiedLibraries.Mallocng.ReallocV4

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.ErasedSteps
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Mallocng.ReallocV4

/-! ## 1. Consolidation Extra Invariants & `memcpyVecPrefixSpec` -/

/-- Extra pure group invariants preserved across `malloc`, `free`, and `realloc` (derived from
    `MallocngStateInv` via `reallocStateInvExtra_of_inv`):
    1. `sc = 0` groups have `activeIdx = lastIdx`,
    2. `sc < 48` single-slot `mmap` groups (`lastIdx = 0`, `0 < mapPages`) satisfy
       `28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1)`,
    3. `sc < 48` groups have `stride < 2 ^ 31` (exact 32-bit `sxtw` on IB slack / negative offset). -/
@[expose] def ReallocStateInvExtra (st : Pure.MallocngState) : Prop :=
  (∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) ∧
  (∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
    (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) ∧
  (∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31)

theorem reallocStateInvExtra_of_inv {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ReallocStateInvExtra st :=
  ⟨hinv.sc0_active_eq_last, hinv.single_mmap_sc_ge28, hinv.stride_lt_2pow31⟩

theorem ReallocStateInvExtra_init (brk0 : BitVec 64) :
    ReallocStateInvExtra (Pure.MallocngState.empty brk0) :=
  ⟨by intro g hg; simp [Pure.MallocngState.empty] at hg,
   by intro g hg; simp [Pure.MallocngState.empty] at hg,
   by intro g hg; simp [Pure.MallocngState.empty] at hg⟩

theorem ReallocStateInvExtra_inPlaceResize {st : Pure.MallocngState}
    {gPos idx allocId newReq off : Nat}
    (hex : ReallocStateInvExtra st) :
    ReallocStateInvExtra (Pure.inPlaceResizeState st gPos idx allocId newReq off) :=
  ⟨Pure.inPlaceResizeState_sc0_act hex.1,
   Pure.inPlaceResizeState_last0_sc hex.2.1,
   Pure.inPlaceResizeState_sc48_stride hex.2.2⟩

theorem ReallocStateInvExtra_mremapResize {st : Pure.MallocngState}
    {gPos : Nat} {newGroupAddr : BitVec 64} {newPages allocId newReq off : Nat}
    (hgPos : gPos < st.groups.length)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hex : ReallocStateInvExtra st) :
    ReallocStateInvExtra (Pure.mremapResizeState st gPos newGroupAddr newPages allocId newReq off) := by
  have hsc_opt : ∀ g, st.groups[gPos]? = some g → g.sc = Pure.MMAP_SC := by
    intro g hg; rw [List.getElem?_eq_getElem hgPos] at hg; injection hg with hg; subst hg; exact hsc63
  exact ⟨Pure.mremapResizeState_sc0_act hsc_opt hex.1,
         Pure.mremapResizeState_last0_sc hsc_opt hex.2.1,
         Pure.mremapResizeState_sc48_stride hsc_opt hex.2.2⟩

/-- `memcpy(dst, src, copyLen)` contract over a `Vec`-shaped source buffer (`bs` initialized prefix
    followed by `copyLen - bs.length` uninitialized tail bytes) into `ptsToUninit dst copyLen`. -/
@[expose] def memcpyVecPrefixSpec (bs : List (BitVec 8)) (copyLen : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜bs.length ≤ copyLen ∧
      rb.x2.toNat = copyLen ∧
      rb.x0.toNat + copyLen ≤ 2 ^ 64 ∧
      rb.x1.toNat + copyLen ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 copyLen ∗
    ptsTo rb.x1 .full bs ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length)
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) ∗
    ptsTo rb.x1 .full bs ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length)

#derive_abi_frames memcpyVecPrefixSpec

private theorem bupd_left_sep_r {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

private theorem bupd_both_sep_r {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

theorem maxMallocReqAt_le (vg : VaGranularity) : maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by
  cases vg <;> decide

/-- Discharges `memcpyVecPrefixSpec` from `deps.memcpy_uninit_ok` + `Reaches.materialize_uninit`
    at arbitrary `VaGranularity` `vg`. -/
theorem memcpyVecPrefix_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (bs : List (BitVec 8)) (copyLen : Nat) :
    AbiCallOk onExit (pl.symAddr "memcpy") deps.Ctx (memcpyVecPrefixSpec bs copyLen) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [memcpyVecPrefixSpec]
  apply Reaches.assert_pure
    (φ := bs.length ≤ copyLen ∧ rb0.x2.toNat = copyLen ∧
      rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hlen, hx2, hd_bnd, hs_bnd⟩
  have hpre_mat :
      (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (⌜bs.length ≤ copyLen ∧ rb0.x2.toNat = copyLen ∧
            rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs ∗
          ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length))) ⊢
      (ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) ∗
        (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
          ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs)) := by sep_frame
  refine Reaches.mono_pre hpre_mat ?_
  refine AtomSep.Reaches.materialize_uninit
    (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) fun tailBs htail => ?_
  have hap_len : bs.length + tailBs.length ≤ 2 ^ 64 := by omega
  have hcall := deps.memcpy_uninit_ok .full (bs ++ tailBs) rb0 0 hsp0 (Nat.le_refl 0)
  have hpre_call :
      (ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs ∗
        (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
          ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs)) ⊢
      (deps.Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (memcpyUninitSpec .full (bs ++ tailBs)).pre rb0) := by
    dsimp only [memcpyUninitSpec]; rw [ptsTo_append hap_len, hx2]
    have hp : (bs ++ tailBs).length = copyLen ∧
        rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64 :=
      ⟨by simp [List.length_append, htail, hlen], hd_bnd, hs_bnd⟩
    sep_frame
  refine Reaches.bupd_post (Reaches.mono_post (fun pc' => ?_) (Reaches.mono_pre hpre_call hcall))
  dsimp only [memcpyUninitSpec]
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _)))
    (bupd_frame_l _ _)
  rw [ptsTo_append hap_len, ptsTo_append hap_len]
  have hd_u : ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs ⊢
      |==> ptsToUninit (rb0.x0 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) := by
    rw [← htail]; exact ptsTo_uninit_of_full _ _
  have hs_u : ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs ⊢
      |==> ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) := by
    rw [← htail]; exact ptsTo_uninit_of_full _ _
  have hreord1 :
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        ((ptsTo rb0.x0 .full bs ∗ ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
          (ptsTo rb0.x1 .full bs ∗ ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
          ⌜rb'.x0 = rb0.x0⌝)) ⊢
      ((ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs ∗
          ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
        (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          ⌜rb'.x0 = rb0.x0⌝ ∗ ptsTo rb0.x0 .full bs ∗ ptsTo rb0.x1 .full bs)) := by sep_frame
  refine Entails.trans hreord1 (Entails.trans (bupd_left_sep_r (bupd_both_sep_r hd_u hs_u)) (bupd_mono ?_))
  sep_frame

/-- Discharges `memcpyVecPrefixSpec` from a `.gib64` `MallocngDepsIface`. -/
theorem memcpyVecPrefix_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deps : MallocngDepsIface onExit pl)
    (bs : List (BitVec 8)) (copyLen : Nat) :
    AbiCallOk onExit (pl.symAddr "memcpy") deps.Ctx (memcpyVecPrefixSpec bs copyLen) :=
  memcpyVecPrefix_ok_at (vg := .gib64) deps.toAtGib64 bs copyLen

/-! ## 2. Granularity-Parameterized `malloc` & `realloc` Contracts -/

/-- Granularity-parameterized non-OOM AAPCS64 `malloc(req)` / `__libc_malloc_impl(req)` contract
    (`req ≤ maxMallocReqAt vg`; reduces definitionally to `mallocNonOomSpec` at `.gib64`). -/
@[expose] def mallocNonOomSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := (mallocNonOomSpec heap block physAvail slotsAvail stackNeed).post

@[simp] theorem mallocNonOomSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    mallocNonOomSpecAt .gib64 heap block physAvail slotsAvail stackNeed =
      mallocNonOomSpec heap block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames mallocNonOomSpecAt

/-- Granularity-parameterized non-OOM AAPCS64 `realloc(NULL, req)` contract
    (`req ≤ maxMallocReqAt vg`; reduces definitionally to `reallocNullNonOomSpec` at `.gib64`). -/
@[expose] def reallocNullNonOomSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x1.toNat
    ⌜rb.x0 = 0#64 ∧
      1 ≤ req ∧
      req ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := (reallocNullNonOomSpec heap block physAvail slotsAvail stackNeed).post

@[simp] theorem reallocNullNonOomSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    reallocNullNonOomSpecAt .gib64 heap block physAvail slotsAvail stackNeed =
      reallocNullNonOomSpec heap block physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocNullNonOomSpecAt

/-- Granularity-parameterized non-OOM AAPCS64 `realloc(ptr, newReq)` growth contract
    (`newReq ≤ maxMallocReqAt vg`; reduces definitionally to `reallocGrowSpec` at `.gib64`). -/
@[expose] def reallocGrowSpecAt (vg : VaGranularity) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxMallocReqAt vg ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧
      Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
  post := (reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed).post

@[simp] theorem reallocGrowSpecAt_gib64 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail stackNeed : Nat) :
    reallocGrowSpecAt .gib64 heap block ptr bs oldReq physAvail slotsAvail stackNeed =
      reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed := rfl

#derive_abi_frames reallocGrowSpecAt

/-! ## 3. ProofLib V4 Pure-Op Chunk Stepper, Return Post, & `p == NULL` Tail-Jump -/

/-- Evaluates a prefix of `Op.pure` operations in a single pass. -/
@[expose] def reallocEvalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Val
  | .pure op argVars :: rest, env =>
      reallocEvalPureOps symAddr ab tls rest
        (evalCorePureOp symAddr ab tls op (envGetList env argVars) :: env)
  | _, env => env

theorem wpOps_pure_prefix {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop} {P : SepProp}
    {pre rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hPure : pre.all (fun | .pure _ _ => true | _ => false) = true)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (reallocEvalPureOps envCtx.symAddr ab cfg.tlsBase pre env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (pre ++ rest) env k := by
  induction pre generalizing env with
  | nil => exact h
  | cons op ops ih =>
    cases op with
    | pure pop argVars =>
      simp only [List.all_cons, Bool.true_and] at hPure
      exact wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ (ih hPure h)
    | _ => simp at hPure

/-- V4 return postcondition matching `reallocGrowSpec` (`|==> (emp ∗ ...)` since `libc_realloc_l2.allocas = []`). -/
@[expose] def reallocGrowV4Post (heap : Nat → Nat → SepProp) (γ : GName)
    (bs : List (BitVec 8)) (oldReq newReq physAvail slotsAvail : Nat)
    (rets : List Val) : SepProp :=
  ∃ₛ newPtr : BitVec 64,
    ⌜rets = [.int .w64 newPtr] ∧
      newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    MallocngBlock γ newPtr newReq ∗
    heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (slotsAvail - Pure.reallocSlotsCost newReq)

/-- Rewrites the block argument list of `wpBlockTerm` without unfolding `wpBlockTerm`. -/
theorem wpBlockTerm_eq_args {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp} {blkId : BlockId} {args1 args2 : List Val}
    (hArgs : args1 = args2)
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args2) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args1 :=
  hArgs ▸ h

/-- Normalizes `env` and simplifies a `wpTerm` / `wpOps` step via `rfl`-friendly list reduction. -/
theorem envGet_zero_v4 (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
theorem envGet_succ_v4 (v : Val) (env : List Val) (n : Nat) :
    envGet (v :: env) (n + 1) = envGet env n := rfl
theorem envGetList_nil_v4 (env : List Val) : envGetList env [] = [] := rfl
theorem envGetList_cons_v4 (env : List Val) (v : VarId) (vs : List VarId) :
    envGetList env (v :: vs) = envGet env v :: envGetList env vs := rfl
theorem argAt_zero_v4 (v : Val) (vs : List Val) : argAt (v :: vs) 0 = v := rfl
theorem argAt_succ_v4 (v : Val) (vs : List Val) (n : Nat) : argAt (v :: vs) (n + 1) = argAt vs n := rfl
theorem val_asInt_self_v4 (w : W) (v : BitVec w.bits) : Val.asInt w (.int w v) = v := by
  simp [Val.asInt]
theorem val_as64_int_v4 (v : BitVec 64) : (Val.int .w64 v).as64 = v := rfl
theorem val_asBool_bool_v4 (b : Bool) : (Val.bool b).asBool = b := rfl
theorem wpBlockTerm_step_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp} {blkId : BlockId} {blk : V4Block} {args : List Val}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hBody

/-- Wraps a 1-return (`x0`) `AbiSpec` as a `V4CallSpec` whose `post` pins `rets = [.int .w64 rv]`. -/
@[expose] def v4SpecOfAbiSpec1 (ccId : CallConvId) (cc : CallConv Arm64Loc) (abi : AbiSpec) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => abi.pre (writeCallConvLocs {} cc.argLocs args)
  post := fun args rets =>
    ∃ₛ rv : BitVec 64, ⌜rets = [.int .w64 rv]⌝ ∗
      abi.post (writeCallConvLocs {} cc.argLocs args) (writeCallConvLocs {} [.x 0] [.int .w64 rv])

/-- Wraps a 0-return (`[]`) `AbiSpec` as a `V4CallSpec` whose `post` pins `rets = []`. -/
@[expose] def v4SpecOfAbiSpec0 (ccId : CallConvId) (cc : CallConv Arm64Loc) (abi : AbiSpec) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => abi.pre (writeCallConvLocs {} cc.argLocs args)
  post := fun args rets =>
    ⌜rets = []⌝ ∗ abi.post (writeCallConvLocs {} cc.argLocs args) {}

theorem fnSpecAt_v4SpecOfAbiSpec1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (ccId : CallConvId) {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv) (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hRet : cc.retLocs = [.x 0])
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (writeCallConvLocs {} cc.argLocs (readCallConvArgs cc rb)) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ abiSpec.post (writeCallConvLocs {} cc.argLocs (readCallConvArgs cc rb))
        (writeCallConvLocs {} [.x 0] [.int .w64 rb'.x0]))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (v4SpecOfAbiSpec1 ccId cc abiSpec)) :=
  fnSpecAt_of_abiCallOk_v4_cc hSig hFlav hStack hPre
    (fun rb rb' => by
      dsimp only [v4SpecOfAbiSpec1]
      refine Entails.trans (hPost rb rb') (Entails.trans ?_ (sepExists_intro _ rb'.x0))
      have hRetEq : readCallConvRets cc rb' = [.int .w64 rb'.x0] := by
        dsimp only [readCallConvRets]; rw [hRet]; rfl
      exact pure_sepConj_intro_left hRetEq Entails.rfl)
    hOk

theorem fnSpecAt_v4SpecOfAbiSpec0 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (ccId : CallConvId) {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv) (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hRet : cc.retLocs = [])
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (writeCallConvLocs {} cc.argLocs (readCallConvArgs cc rb)) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ abiSpec.post (writeCallConvLocs {} cc.argLocs (readCallConvArgs cc rb)) {})
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (v4SpecOfAbiSpec0 ccId cc abiSpec)) :=
  fnSpecAt_of_abiCallOk_v4_cc hSig hFlav hStack hPre
    (fun rb rb' => by
      dsimp only [v4SpecOfAbiSpec0]
      have hRetEq : readCallConvRets cc rb' = [] := by simp [readCallConvRets, hRet]
      exact Entails.trans (hPost rb rb') (pure_sepConj_intro_left hRetEq Entails.rfl))
    hOk

/-- Shared V4 epilogue block `blk 36` (`+0x294 .. +0x2a4`: `mov x0, x20; ret`). -/
theorem wp_realloc_epilogue_36 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {heap : Nat → Nat → SepProp} {γ : GName} {newPtr : BitVec 64}
    {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    {tailPost : List Val → SepProp}
    (hptr_nz : newPtr ≠ 0#64) (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_va : newPtr.toNat + newReq ≤ USER_VA_LIMIT) (hptr_64 : newPtr.toNat + newReq ≤ 2 ^ 64) :
    (ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost newReq)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libc_realloc_l2 ab
      (fun rets => |==> (allocaRes libc_realloc_l2.allocas ab ∗
        reallocGrowV4Post heap γ bs oldReq newReq physAvail slotsAvail rets))
      tailPost onExit 36 [.int .w64 newPtr] := by
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  have halloc : allocaRes libc_realloc_l2.allocas ab = emp := rfl
  rw [halloc]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ newPtr))
  have hp : ([Val.int .w64 newPtr] = [.int .w64 newPtr] ∧
      newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64) :=
    ⟨rfl, hptr_nz, hptr_al, hptr_va, hptr_64⟩
  sep_frame

/-- V4 proof of `libc_reallocAtom` when `p == NULL` (`blk 0 -> blk 6`, tail-calling `__libc_malloc_impl`),
    for any `heap` yielding persistent `tpidrOwn .discarded tp` (e.g. via `errnoOwn_dup_tpidr`). -/
theorem libc_realloc_null_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hHeapSplit : heap physAvail slotsAvail ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg heap block physAvail slotsAvail 4880)) :
    AbiCallOk onExit (pl.atomAddr libc_reallocAtom.id) ctx
      (reallocNullNonOomSpecAt vg heap block physAvail slotsAvail 4960) := by
  let mallocAbi := mallocNonOomSpecAt vg heap block physAvail slotsAvail 4880
  let mallocV4 := v4SpecOfAbiSpec1 ccId1_1 cc1_1 mallocAbi
  have hMalFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 4880 .sysv) mallocV4) :=
    fnSpecAt_v4SpecOfAbiSpec1 ccId1_1 (callConvToCallSig?_cc1_1 4880) rfl (Nat.le_refl 4880) rfl
      (fun rb => by dsimp only [mallocAbi, mallocNonOomSpecAt, cc1_1, readCallConvArgs, writeCallConvLocs]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [mallocAbi, mallocNonOomSpecAt, mallocNonOomSpec, cc1_1, readCallConvArgs, writeCallConvLocs]; exact Entails.rfl)
      h_malloc
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s == symMallocContext then pl.symAddr "__malloc_context"
      else if s == symSizeClasses then pl.symAddr "__malloc_size_classes"
      else pl.atomAddr debruijn32_5048AtomId
    calls := fun sym cc spec => sym = symMallocImpl ∧ cc = ccId1_1 ∧ spec = mallocV4
    callsInd := fun _ _ _ => False
  }
  have hLower := libc_realloc_lower_l2 onExit pl ctx envCtx hpl hcode
    (fun spec ⟨_, _, hEq⟩ => hEq ▸ hMalFn)
    (fun _ h => by cases h.1)
    (fun _ h => by cases h.1)
    (fun _ h => by cases h.1)
    (fun _ h => by cases h.1)
    rfl rfl rfl
  let _ := hHeapSplit
  refine abiCallOk_of_v4_noTpidrWith_rb (cc := cc2_1) (stackNeed := 4960) (flavor := .sysv)
    (post := fun rb0 rets =>
      ∃ₛ rv : BitVec 64, ⌜rets = [.int .w64 rv]⌝ ∗
        (reallocNullNonOomSpecAt vg heap block physAvail slotsAvail 4960).post rb0 { rb0 with x0 := rv })
    (Nat.le_refl 4960)
    (fun rb0 rb' _ => by
      refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
      dsimp only [cc2_1, readCallConvRets] at hEq
      have hrv : rb'.x0 = rv := by injection hEq with h1; injection h1
      subst hrv
      dsimp only [reallocNullNonOomSpecAt, reallocNullNonOomSpec]
      exact Entails.rfl)
    hLower
    (fun rb0 ab _ => ?_)
  dsimp only [reallocNullNonOomSpecAt, cc2_1, readCallConvArgs, wpFnTerm]
  change ((⌜rb0.x0 = 0#64 ∧ 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } libc_realloc_l2 ab
      (fun rets => |==> (emp ∗ _)) (fun rets => |==> (emp ∗ _))
      (fun out _ => onExit out) 0 [.int .w64 rb0.x0, .int .w64 rb0.x1]
  refine Entails.trans (show _ ⊢ ⌜rb0.x0 = 0#64 ∧ 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail by sep_frame) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hlo, hhi, hphys, hslots⟩ => ?_
  rw [hx0]
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  wp_erased_pure
  apply ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased
  have hCallM : envCtx.calls symMallocImpl ccMallocImpl mallocV4 := ⟨rfl, rfl, rfl⟩
  refine Entails.trans (Q := mallocV4.pre (envGetList _ [0]) ∗ emp) ?_
    (wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ _ _ hCallM fun retVals => ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    have hPreEq : mallocV4.pre [.int .w64 rb0.x1] =
        (⌜1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
          Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail) := rfl
    rw [hPreEq]
    have hp : 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxMallocReqAt vg ∧
        Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail :=
      ⟨hlo, hhi, hphys, hslots⟩
    sep_frame
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    dsimp only [mallocV4, v4SpecOfAbiSpec1]
    rw [emp_sepConj]
    refine sepExists_elim fun rv => pure_sepConj_elim_left fun hRet => ?_
    rw [hRet]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ rv))
    have hPostEq :
        mallocAbi.post (writeCallConvLocs {} cc1_1.argLocs [.int .w64 rb0.x1])
          (writeCallConvLocs {} [.x 0] [.int .w64 rv]) =
        (reallocNullNonOomSpecAt vg heap block physAvail slotsAvail 4960).post rb0 { rb0 with x0 := rv } := rfl
    rw [hPostEq]; sep_frame

theorem libc_realloc_null_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hHeapSplit : heap physAvail slotsAvail ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail 4880)) :
    AbiCallOk onExit (pl.atomAddr libc_reallocAtom.id) ctx
      (reallocNullNonOomSpec heap block physAvail slotsAvail 4960) :=
  libc_realloc_null_atom_ok_at (vg := .gib64) heap block physAvail slotsAvail hpl hcode hHeapSplit h_malloc

/-- Generic `__libc_realloc(NULL, req)` delegator for any custom `stackNeed := 4880`
    contract on `__libc_malloc_impl` (e.g., `LiveSlabPool` or scalar-budgeted pools). -/
theorem libc_realloc_null_custom_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (pre : Nat → SepProp) (post : Nat → BitVec 64 → SepProp)
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      { stackNeed := 4880
        pre := fun rb => pre rb.x0.toNat
        post := fun rb rb' => post rb.x0.toNat rb'.x0 }) :
    AbiCallOk onExit (pl.atomAddr libc_reallocAtom.id) ctx
      { stackNeed := 4960
        pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ pre rb.x1.toNat
        post := fun rb rb' => post rb.x1.toNat rb'.x0 } := by
  let mallocAbi : AbiSpec :=
    { stackNeed := 4880
      pre := fun rb => pre rb.x0.toNat
      post := fun rb rb' => post rb.x0.toNat rb'.x0 }
  let mallocV4 := v4SpecOfAbiSpec1 ccId1_1 cc1_1 mallocAbi
  have hMalFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 4880 .sysv) mallocV4) :=
    fnSpecAt_v4SpecOfAbiSpec1 ccId1_1 (callConvToCallSig?_cc1_1 4880) rfl (Nat.le_refl 4880) rfl
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h_malloc
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s == symMallocContext then pl.symAddr "__malloc_context"
      else if s == symSizeClasses then pl.symAddr "__malloc_size_classes"
      else pl.atomAddr debruijn32_5048AtomId
    calls := fun sym cc spec => sym = symMallocImpl ∧ cc = ccId1_1 ∧ spec = mallocV4
    callsInd := fun _ _ _ => False
  }
  have hLower := libc_realloc_lower_l2 onExit pl ctx envCtx hpl hcode
    (fun spec ⟨_, _, hEq⟩ => hEq ▸ hMalFn)
    (fun _ h => by cases h.1)
    (fun _ h => by cases h.1)
    (fun _ h => by cases h.1)
    (fun _ h => by cases h.1)
    rfl rfl rfl
  refine abiCallOk_of_v4_noTpidrWith_rb (cc := cc2_1) (stackNeed := 4960) (flavor := .sysv)
    (post := fun rb0 rets =>
      ∃ₛ rv : BitVec 64, ⌜rets = [.int .w64 rv]⌝ ∗ post rb0.x1.toNat rv)
    (Nat.le_refl 4960)
    (fun rb0 rb' _ => by
      refine sepExists_elim fun rv => pure_sepConj_elim_left fun hEq => ?_
      dsimp only [cc2_1, readCallConvRets] at hEq
      have hrv : rb'.x0 = rv := by injection hEq with h1; injection h1
      subst hrv
      exact Entails.rfl)
    hLower
    (fun rb0 ab _ => ?_)
  dsimp only [cc2_1, readCallConvArgs, wpFnTerm]
  change ((⌜rb0.x0 = 0#64⌝ ∗ pre rb0.x1.toNat) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } libc_realloc_l2 ab
      (fun rets => |==> (emp ∗ _)) (fun rets => |==> (emp ∗ _))
      (fun out _ => onExit out) 0 [.int .w64 rb0.x0, .int .w64 rb0.x1]
  refine Entails.trans (show _ ⊢ ⌜rb0.x0 = 0#64⌝ ∗ pre rb0.x1.toNat by sep_frame) ?_
  refine pure_sepConj_elim_left fun hx0 => ?_
  rw [hx0]
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  wp_erased_pure
  apply ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased
  have hCallM : envCtx.calls symMallocImpl ccMallocImpl mallocV4 := ⟨rfl, rfl, rfl⟩
  refine Entails.trans (Q := mallocV4.pre (envGetList _ [0]) ∗ emp) ?_
    (wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ _ _ hCallM fun retVals => ?_)
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    have hPreEq : mallocV4.pre [.int .w64 rb0.x1] = pre rb0.x1.toNat := rfl
    rw [hPreEq]; sep_frame
  · simp only [envGetList_cons_v4, envGetList_nil_v4, envGet_zero_v4, BitVec.zero_or]
    dsimp only [mallocV4, v4SpecOfAbiSpec1]
    rw [emp_sepConj]
    refine sepExists_elim fun rv => pure_sepConj_elim_left fun hRet => ?_
    rw [hRet]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ rv))
    have hPostEq :
        mallocAbi.post (writeCallConvLocs {} cc1_1.argLocs [.int .w64 rb0.x1])
          (writeCallConvLocs {} [.x 0] [.int .w64 rv]) = post rb0.x1.toNat rv := rfl
    rw [hPostEq]; sep_frame

/-! ## 4. `packMetaFlags` Bitfield & Alignment Helpers -/

theorem realloc_ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (v.extractLsb' 0 8) ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have heq : leBytes64 v = [v.extractLsb' 0 8] ++ (leBytes64 v).drop 1 := rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := [v.extractLsb' 0 8])
    (bs2 := (leBytes64 v).drop 1) (by simp)
  dsimp only [ptsToU64, ptsToU8]; rw [heq, happ]; rfl

theorem realloc_ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (v.extractLsb' 0 16) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by ext i hi; simp
  have hb1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by ext i hi; simp
  have heq : leBytes64 v = leBytes16 (v.extractLsb' 0 16) ++ (leBytes64 v).drop 2 := by
    dsimp only [leBytes64, leBytes16, List.drop]; rw [hb0, hb1]; rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes16 (v.extractLsb' 0 16))
    (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16])
  dsimp only [ptsToU64, ptsToU16]; rw [heq, happ]; rfl

private theorem pow2_mono_r (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

private theorem getLsbD_ofNat_false_r {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem realloc_packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi5 : i < 5
  · have hi8 : i < 8 := by omega
    have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [hi8, hi, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono_r 5 i (by omega)))
    have hli : (BitVec.ofNat 64 lastIdx).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono_r 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem realloc_packMetaFlags_and_hi52 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hmp : mapPages < 2 ^ 52) :
    (Pure.packMetaFlags lastIdx freeable sc mapPages) &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 (mapPages * 4096) := by
  have hsh : (BitVec.ofNat 64 mapPages <<< 12) = BitVec.ofNat 64 (mapPages * 4096) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : mapPages < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64)]; omega
  rw [← hsh]; unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    simp only [hmask, hi12, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_r 5 i (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono_r 12 i (by omega)))
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono_r 6 (i - 6) (by omega)))
    simp only [hmask, hi12, hli, hfr, hsc6, show ¬(i < 6) by omega, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.false_or]

theorem realloc_packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hsc : sc < 64) :
    ((BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 16)) >>> 6) &&& 0x3f#64 =
      BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi6 : i < 6
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = true := by revert hi6; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD (6 + i) = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_r 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono_r 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono_r 6 i (by omega)))
    have hsc_hi : (BitVec.ofNat 64 sc).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono_r 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

theorem realloc_packMetaFlags_lo16_and_fc0 {lastIdx mapPages : Nat} {freeable : Bool} :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16)) &&&
        0xfc0#32) = 0xfc0#64 := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi12 : i < 12
  · by_cases hi6 : i < 6
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = false := by revert hi6; decide +revert
      have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = false := by revert hi6; decide +revert
      simp only [hi, show i < 32 by omega, hm, hm64, decide_true, Bool.true_and, Bool.and_false]
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = true := by revert hi6 hi12; decide +revert
      have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = true := by revert hi6 hi12; decide +revert
      have h63 : (BitVec.ofNat 64 (63 % 64)).getLsbD (i - 6) = true := by revert hi6 hi12; decide +revert
      simp only [hi, show i < 32 by omega, show i < 16 by omega, show ¬(i < 6) by omega, hi12,
        hm, hm64, h63, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_true, Bool.true_or]
  · have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (pow2_mono_r 12 i (by omega)))
    by_cases hi32 : i < 32
    · have hm32 : (0xfc0#32 : BitVec 32).getLsbD i = false :=
        getLsbD_ofNat_false_r (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (pow2_mono_r 12 i (by omega)))
      simp only [hi, hi32, hm32, hm64, decide_true, Bool.true_and, Bool.and_false]
    · simp only [hi, hi32, hm64, decide_true, decide_false, Bool.true_and, Bool.false_and]

theorem realloc_and_page_mask (v : BitVec 64) :
    v &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 ((v.toNat / 4096) * 4096) := by
  have hsh : v &&& 0xfffffffffffff000#64 = (v >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hi12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
      simp only [hm, hi12, decide_true, Bool.and_false, Bool.not_true, Bool.false_and]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
      simp only [hm, hi12, hi, show 12 + (i - 12) = i by omega,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem realloc_page_and_of_lt4096 {base : BitVec 64} {d : Nat}
    (hal : base.toNat % 4096 = 0) (_hbnd : base.toNat + 4096 ≤ 2 ^ 64) (hd : d < 4096) :
    (base + BitVec.ofNat 64 d) &&& 0xfffffffffffff000#64 = base := by
  rw [realloc_and_page_mask]; apply BitVec.eq_of_toNat_eq
  have hadd : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + d < 2 ^ 64)]
  rw [hadd, show (base.toNat + d) / 4096 * 4096 = base.toNat by omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt base.isLt]

@[expose] def realloc_sbfmSxtw64 (v : BitVec 64) : BitVec 64 :=
  v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
    (if v.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)

theorem realloc_sbfmSxtw64_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    realloc_sbfmSxtw64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  unfold realloc_sbfmSxtw64; rw [getLsbD_ofNat_false_r hn]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq; change (n % 2 ^ 64 &&& 4294967295) = n % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem realloc_sxtw32_lsl1_ofNat {n : Nat} (hn : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [htr, hse]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]; omega

theorem realloc_packMetaFlags_lo8_and1f_32 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 32 ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8) &&& 0x1f#32 =
      BitVec.ofNat 32 lastIdx := by
  have h64 := realloc_packMetaFlags_lo8_and1f (sc := sc) (mapPages := mapPages) (freeable := freeable) hlast
  have h := congrArg (BitVec.truncate 32) h64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit := congrArg (fun x => x.getLsbD i) h
  simpa [BitVec.truncate, BitVec.zeroExtend, hi] using hbit

theorem realloc_packMetaFlags_lo16_and_fc0_32 {lastIdx mapPages : Nat} {freeable : Bool} :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16)) &&&
      0xfc0#32 = 0xfc0#32 := by
  have h64 := realloc_packMetaFlags_lo16_and_fc0 (lastIdx := lastIdx) (mapPages := mapPages) (freeable := freeable)
  have h := congrArg (BitVec.truncate 32) h64
  simpa [BitVec.truncate, BitVec.zeroExtend] using h

/-! ### Shared Pure Arithmetic & IB Header Lemmas (also used by `AlignedAlloc`, `Allzerop`, `Mallocng`) -/

theorem pullR_ent {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ (A ∗ B) ∗ R2 := by
  rw [sepConj_assoc]; exact Entails.trans h1 (sepConj_mono_right A h2)

theorem transR_ent {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h1 h2

theorem slt32_ofNat_false_of_le {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hle : a ≤ b) :
    BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 b)) (BitVec.truncate 32 (BitVec.ofNat 64 a)) = false := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 b) = BitVec.ofNat 32 b := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have h2 : BitVec.truncate 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [h1, h2, BitVec.slt_eq_decide, decide_eq_false_iff_not,
    BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega]
  omega

theorem sle32_ofNat_false_of_lt {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hlt : a < b) :
    BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 b)) (BitVec.truncate 32 (BitVec.ofNat 64 a)) = false := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 b) = BitVec.ofNat 32 b := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have h2 : BitVec.truncate 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [h1, h2, BitVec.sle_eq_decide, decide_eq_false_iff_not,
    BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega]
  omega

theorem add_sub_cancel_left64 (a b : BitVec 64) : (a + b) - a = b := by bv_omega

theorem truncate32_and (a b : BitVec 64) :
    BitVec.truncate 32 (a &&& b) = BitVec.truncate 32 a &&& BitVec.truncate 32 b := by
  ext i hi; simp [BitVec.truncate]

theorem truncate32_zeroExtend64 (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

theorem sub5_add1_eq_sub4 (s : BitVec 64) :
    (s - 5#64) + 1#64 = s - 4#64 := by bv_omega

theorem sub_add1_add_sub6_eq_sub5 {s : BitVec 64} {r : Nat} (hr6 : 6 ≤ r) :
    ((s - BitVec.ofNat 64 r + 1#64) + BitVec.ofNat 64 (r - 6)) = s - 5#64 := by
  have heq_r : BitVec.ofNat 64 r = BitVec.ofNat 64 (r - 6) + 6#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [heq_r]; bv_omega

theorem neg32_sxtw_add {slotEnd : BitVec 64} {n : Nat}
    (hn_lo : 1 ≤ n) (hn_hi : n < 2 ^ 31) :
    slotEnd + ((0#32 - BitVec.ofNat 32 n).signExtend 64) = slotEnd - BitVec.ofNat 64 n := by
  have hse : (0#32 - BitVec.ofNat 32 n).signExtend 64 = -BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have hsub32 : (0#32 - BitVec.ofNat 32 n).toNat = 2 ^ 32 - n := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
      simp [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - n < 2 ^ 32)]
    have hmsb : (0#32 - BitVec.ofNat 32 n).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, hsub32]; omega
    rw [BitVec.toNat_signExtend, hmsb, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (0#32 - BitVec.ofNat 32 n).isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      hsub32, BitVec.toNat_neg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - n < 2 ^ 64)]
    simp; omega
  rw [hse, BitVec.sub_eq_add_neg]

theorem ibHeaderBytes_split_b3 (ptr : BitVec 64) (idx remSlack offset16 : Nat) :
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) := by
  have hs3 : (ptr - 4#64) + 1#64 = ptr - 3#64 := by bv_omega
  have hs2 : (ptr - 3#64) + 1#64 = ptr - 2#64 := by bv_omega
  unfold Pure.ibHeaderBytes
  have heq : [0#8, Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16) =
      [0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16)) := rfl
  rw [heq, ptsTo_append (by simp [leBytes16])]
  dsimp only [List.length]
  rw [hs3, ptsTo_append (bs1 := [Pure.ibHdrByte idx remSlack]) (by simp [leBytes16])]
  dsimp only [List.length]
  rw [hs2]; dsimp only [ptsToU8]

theorem ibHdrByte_and1f_w32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) &&& 133143986207#64) =
      BitVec.truncate 32 (BitVec.ofNat 64 idx) := by
  rw [truncate32_and]
  change (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) &&& 0x1f#32) = _
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) &&& 0x1f#32 =
      BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack &&& 0x1f#8) := by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  rw [htr]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Pure.ibHdrByte_idx (remSlack := remSlack) hidx]
  simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]

theorem ibHdrByte_and1f_zext32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 0x1f#32 = BitVec.ofNat 32 idx := by
  have htr : BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 0x1f#32 =
      BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack &&& 0x1f#8) := by
    ext i hi; simp [BitVec.zeroExtend]
  rw [htr]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Pure.ibHdrByte_idx (remSlack := remSlack) hidx]
  simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]

theorem ibHdrByte_zero_tr8 {idx : Nat} (hidx : idx < 32) :
    BitVec.truncate 8 (BitVec.ofNat 64 idx) = Pure.ibHdrByte idx 0 := by
  unfold Pure.ibHdrByte Pure.ibHdrTag5; simp [Nat.mod_eq_of_lt hidx, BitVec.truncate]

theorem ibHdrByte_le4_tr8 {idx s : Nat} (hidx : idx < 32) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 idx) +
              (BitVec.truncate 32 (BitVec.ofNat 64 s) <<< 5)) &&& 1095216660735#64))) =
      Pure.ibHdrByte idx s := by
  rw [truncate32_and, truncate32_zeroExtend64]
  change BitVec.truncate 8 (BitVec.zeroExtend 64
    ((BitVec.truncate 32 (BitVec.ofNat 64 idx) +
      (BitVec.truncate 32 (BitVec.ofNat 64 s) <<< 5)) &&& 0xff#32)) = Pure.ibHdrByte idx s
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), Bool.false_eq_true, hs4, ↓reduceIte, Nat.mod_eq_of_lt hidx]
  have hfin : ∀ (a : Fin 32) (b : Fin 5),
      BitVec.truncate 8 (BitVec.zeroExtend 64
        ((BitVec.ofNat 32 a.val + (BitVec.ofNat 32 b.val <<< 5)) &&& 0xff#32)) =
      BitVec.ofNat 8 (a.val ||| (b.val <<< 5)) := by decide
  have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have ht2 : BitVec.truncate 32 (BitVec.ofNat 64 s) = BitVec.ofNat 32 s := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [ht1, ht2]; exact hfin ⟨idx, hidx⟩ ⟨s, by omega⟩

theorem ibHdrByte_ge5_tr8 {idx s : Nat} (hidx : idx < 32) (hs5 : 5 ≤ s) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 idx) - BitVec.truncate 32 96#64) &&& 1095216660735#64))) =
      Pure.ibHdrByte idx s := by
  rw [truncate32_and, truncate32_zeroExtend64]
  change BitVec.truncate 8 (BitVec.zeroExtend 64
    ((BitVec.truncate 32 (BitVec.ofNat 64 idx) - 0x60#32) &&& 0xff#32)) = Pure.ibHdrByte idx s
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), Bool.false_eq_true, show ¬(s ≤ 4) by omega,
    ↓reduceIte, Nat.mod_eq_of_lt hidx]
  have hfin : ∀ a : Fin 32,
      BitVec.truncate 8 (BitVec.zeroExtend 64 ((BitVec.ofNat 32 a.val - 0x60#32) &&& 0xff#32)) =
      BitVec.ofNat 8 (a.val ||| (5 <<< 5)) := by decide
  have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [ht1]; exact hfin ⟨idx, hidx⟩

theorem mmapAllocPageBytes_mono_off {req off : Nat} (hoff : off ≤ 255) :
    Pure.mmapAllocPageBytes req (16 * off) ≤ Pure.mmapAllocPageBytes req 4080 := by
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

end VerifiedLibraries.Mallocng
