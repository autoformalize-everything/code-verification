/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.SessionClone0
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp
public import BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# `Natural/Bug20` `MessageKey::clone` & `Chain::clone` Proofs (`Bug20Clone`)

Proves `0-sorry` `AbiCallOk` contracts for the two clone functions affected by
`Natural/Bug20` (where Rust outlines `MessageKey::clone` because both
`consume_message_key` and `Chain::clone` call it):
1. `bug20_mk_clone_ok` on `bug20MkCloneAtom` (`Bug20MkCloneDecomp`), producing
   both `ProtoMessageKeyTightOwn` (exact capacities `cap = len`) and
   `ProtoMessageKeyOwn`.
2. `bug20_chain_clone_ok` on `bug20ChainCloneAtom` (`Bug20ChainCloneDecomp`),
   matching `protoChainCloneCostSpec` with stack `352 + allocStackNeed`.

Zero `Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug20Clone

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustNoAllocShimSpec rustNoAllocShimSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptProtoChainKeyOwn ProtoChainData ProtoChainKeyData ProtoChainOwn
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn RustVecU8Own
  VecProtoMessageKeyOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ClonedVecParts ProtoChainCloneBounded ProtoMessageKeyCloneBounded
  clonedVecParts_empty clonedVecParts_nonempty max_malloc_req_lt_pow63
  mkClonePhysCost mkCloneSlotsCost mkSliceClonePhysCost mkSliceCloneSlotsCost
  ofNat64_add_one_ne_zero ofNat64_eq_zero_iff ofNat64_toNat
  optChainKeyClonePhysCost optChainKeyCloneSlotsCost pack_clonedVecParts
  pack_rustVecU8Src protoChainClonePhysCost protoChainCloneSlotsCost
  vecMkClonePhysCost vecMkCloneSlotsCost vecU8ClonePhysCost
  vecU8CloneSlotsCost
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (
  chainCost mkCost mkSliceCost optCkCost protoChainCloneCostSpec vecMkCost
  vecU8Cost
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  protoMessageKeySliceOwn_append reloc_protoMessageKey
)
open BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp
open BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
open VDec.IR (AllocaId CalleeEnv IRFnOk IRFnOkAllocaBounds IRReaches Val allocasUninit)
open VDec.Lift (
  OnlyArgsRets abiCallPost abiCallSpec calleeAbiEnv_ofList calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEnvOfList liftFnAtom_abi_sound_withMaxCalleeStack
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-! ## 1. Tight-Capacity Ownership Predicates & Specs -/

/-- Exact-capacity (`cap = bs.length`) `Vec<u8>` ownership produced by
`Vec<u8>::clone`. -/
def RustVecU8TightOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ outBuf : BitVec 64,
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ (bs.length = 0 → outBuf = 1#64)⌝ ∗
    ptsToU64 ptr .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (ptr + 8#64) .full outBuf ∗
    ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ClonedVecParts block outBuf bs

theorem rustVecU8TightOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8TightOwn block ptr bs ⊢ RustVecU8Own block ptr .full bs := by
  unfold RustVecU8TightOwn
  refine AtomSep.sepExists_elim fun outBuf =>
    pure_sepConj_elim_left fun ⟨hptr, _⟩ => ?_
  exact pack_clonedVecParts (block := block) (hdrPtr := ptr) (outBuf := outBuf)
    (bs := bs) hptr

/-- Exact-capacity `ProtoMessageKey` ownership produced by `MessageKey::clone`. -/
def ProtoMessageKeyTightOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    RustVecU8TightOwn block ptr mk.cipherKey ∗
    RustVecU8TightOwn block (ptr + 24#64) mk.macKey ∗
    RustVecU8TightOwn block (ptr + 48#64) mk.iv ∗
    RustVecU8TightOwn block (ptr + 72#64) mk.seed ∗
    ptsToU32 (ptr + 96#64) .full mk.index ∗
    ptsTo (ptr + 100#64) .full pad

theorem protoMessageKeyTightOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) :
    ProtoMessageKeyTightOwn block ptr mk ⊢
      ProtoMessageKeyOwn block ptr .full mk := by
  unfold ProtoMessageKeyTightOwn ProtoMessageKeyOwn
  refine AtomSep.sepExists_elim fun pad =>
    pure_sepConj_elim_left fun ⟨hptr, hpad⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hptr, hpad⟩ ?_
  sep_rw [rustVecU8TightOwn_to_own block ptr mk.cipherKey,
    rustVecU8TightOwn_to_own block (ptr + 24#64) mk.macKey,
    rustVecU8TightOwn_to_own block (ptr + 48#64) mk.iv,
    rustVecU8TightOwn_to_own block (ptr + 72#64) mk.seed]
  sep_perm

private theorem pack_rustVecU8Tight (block : BitVec 64 → Nat → SepProp)
    (hdrPtr outBuf : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h0 : bs.length = 0 → outBuf = 1#64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ClonedVecParts block outBuf bs) ⊢
    RustVecU8TightOwn block hdrPtr bs := by
  unfold RustVecU8TightOwn
  refine Entails.trans ?_ (sepExists_intro _ outBuf)
  exact pure_sepConj_intro_left ⟨hhdr, h0⟩ Entails.rfl

private theorem addPState_eq_zero_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z) = false := by
  have h1 := AtomSep.AddWithCarry_add_fst (BitVec.ofNat 64 n) 1#64
  have h2 := ofNat64_add_one_ne_zero h
  dsimp only [AtomSep.addPState, AtomSep.AddWithCarry] at h1 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; rw [h1]; exact h2

private theorem alloc1_pre (aP aS : Nat → Nat) {n pa sa : Nat}
    (hnz : n ≠ 0) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : aP n ≤ pa) (hsa : aS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 0x1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 0x1#32).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
      aP (BitVec.ofNat 64 n).toNat ≤ pa ∧ aS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have h63 := max_malloc_req_lt_pow63
  have ht : (BitVec.ofNat 64 n).toNat = n := ofNat64_toNat (by omega)
  have hal : (BitVec.zeroExtend 64 0x1#32).toNat = 1 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by rwa [ht], by rwa [ht]⟩

private theorem memcpy_pre {bs : List (BitVec 8)} {dst src : BitVec 64} {cap : Nat}
    (hcap63 : cap < 2 ^ 63) (hle : bs.length ≤ cap)
    (hdst : dst.toNat + bs.length ≤ 2 ^ 64) (hsrc : src.toNat + cap ≤ 2 ^ 64) :
    bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
      dst.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
      src.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
  have ht : (BitVec.ofNat 64 bs.length).toNat = bs.length := ofNat64_toNat (by omega)
  exact ⟨ht.symm, by omega, by omega⟩

private theorem cloned_empty_ent {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} (h0 : bs.length = 0) :
    emp ⊢ ClonedVecParts block 1#64 bs := by
  cases bs with
  | nil => exact clonedVecParts_empty block
  | cons _ _ => cases h0

private theorem vecU8Cost_sub_nz (f : Nat → Nat) {bs : List (BitVec 8)}
    (hnz : bs.length ≠ 0) : vecU8Cost f bs = f bs.length := by
  unfold vecU8Cost; simp only [hnz, ↓reduceIte]

private theorem vecU8Cost_sub_z (f : Nat → Nat) {bs : List (BitVec 8)}
    (hz : bs.length = 0) : vecU8Cost f bs = 0 := by
  unfold vecU8Cost; simp only [hz, ↓reduceIte]

/-- Local macro executing the standard non-empty `Vec<u8>` clone step
(no-alloc shim → `rdlAlloc` → null check → `memcpy` → `ClonedVecParts`). -/
local macro "ir_clone_vec" blkA:term "," blkB:term ","
    heap:term "," dstB:term "," aP:term "," aS:term "," pa:term "," sa:term ","
    stk:term "," dq:term "," bs:term "," hnz:term "," hmax:term ","
    hcapNe0:term "," hle:term "," hbufBd:term "," outVar:ident "," hcv:ident : tactic =>
  `(tactic| (
    ir_blk $blkA:term
    ir_call rustNoAllocShimSpec; ir_steps
    ir_call (unifiedRdlAllocSpec $heap:term $dstB:term MAX_MALLOC_REQ
      $aP:term $aS:term $pa:term $sa:term $stk:term) with $outVar:ident
    swap; · exact alloc1_pre $aP:term $aS:term $hnz:term $hmax:term (by omega) (by omega)
    ir_pure_left ⟨hne, _, _, hbd⟩
    rw [ofNat64_toNat (by omega)] at hbd; ir_steps
    ir_branch hnull; · exfalso; exact hne (by simpa using hnull)
    ir_blk $blkB:term
    simp only [$hcapNe0:term, ↓reduceIte]
    ir_call (memcpyUninitSpec $dq:term $bs:term) with _mc
    swap; · exact memcpy_pre (by omega) $hle:term hbd $hbufBd:term
    ir_pure_left _; rw [ofNat64_toNat (by omega)]; ir_steps
    have $hcv:ident := clonedVecParts_nonempty (block := $dstB:term)
      (outBuf := $outVar:ident) (bs := $bs:term) $hnz:term (by omega) hne hbd))

/-- Dispatch on an `eqZero` branch (`true` → `nextLen = 0`, `false` → `nextLen ≠ 0`). -/
local macro "ir_next_eq0" nextLen:term "," hzero:ident ","
    conseqTac:tactic "," rhsZ:term "," rhsNz:term : tactic =>
  `(tactic| (
    by_cases $hzero:ident : $nextLen:term = 0
    · ir_branch hb
      · exact IRReaches.conseq (by $conseqTac:tactic) ($rhsZ:term $hzero:ident)
      · exfalso; simp [$hzero:ident] at hb
    · ir_branch hb
      · exfalso; exact $hzero:ident ((ofNat64_eq_zero_iff (by omega)).mp hb)
      · exact IRReaches.conseq (by $conseqTac:tactic) ($rhsNz:term $hzero:ident)))

/-- Dispatch on a `neZero` branch (`true` → `nextLen ≠ 0`, `false` → `nextLen = 0`). -/
local macro "ir_next_ne0" nextLen:term "," hzero:ident ","
    conseqTac:tactic "," rhsZ:term "," rhsNz:term : tactic =>
  `(tactic| (
    by_cases $hzero:ident : $nextLen:term = 0
    · ir_branch hb
      · exfalso; simp [$hzero:ident] at hb
      · exact IRReaches.conseq (by $conseqTac:tactic) ($rhsZ:term $hzero:ident)
    · ir_branch hb
      · exact IRReaches.conseq (by $conseqTac:tactic) ($rhsNz:term $hzero:ident)
      · exfalso; simp only [bne_eq_false_iff_eq] at hb
        exact $hzero:ident ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hb))))

/-- Generalized-cost `AbiSpec` for `Bug20` `MessageKey::clone` (`x0 = dst`,
`x1 = src`, stack `112 + allocStackNeed`). -/
def bug20MkCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧
      sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoMessageKeyCloneBounded mk ∧
      mkCost allocPhys mk ≤ physAvail ∧
      mkCost allocSlots mk ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap (physAvail - mkCost allocPhys mk) (slotsAvail - mkCost allocSlots mk)

#derive_abi_frames bug20MkCloneCostSpec

/-- Standard-cost `AbiSpec` for `Bug20` `MessageKey::clone`. -/
def bug20MkCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  bug20MkCloneCostSpec heap dstBlock srcBlock mallocPhysCost mallocSlotsCost
    sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed

#derive_abi_frames bug20MkCloneSpec

/-- Standard-cost `AbiSpec` for `Bug20` `Chain::clone` (stack `352 + allocStackNeed`). -/
def bug20ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  protoChainCloneCostSpec heap dstBlock srcBlock
    protoChainClonePhysCost protoChainCloneSlotsCost
    sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352

#derive_abi_frames bug20ChainCloneSpec

/-! ## 2. Proof of `bug20_mk_clone_ok` (`Bug20MkCloneDecomp`) -/

private def mkCloneCallees (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (dstBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat) : CalleeEnv :=
  calleeEnvOfList pl bug20MkCloneMachCFG.symSigs [
    fun spec => ∃ pa sa, spec = abiCallSpec 2 1
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        pa sa allocStackNeed),
    fun spec => spec = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun spec => ∃ dq bs, spec = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem mk_clone_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    VDec.Lift.CalleeAbiEnv onExit bug20MkCloneAtom pl ctx allocStackNeed
      bug20MkCloneMachCFG.symSigs
      (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots)
      bug20MkCloneMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, Nat.le_refl _, halloc pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hshim⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨dq, bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, hmemcpy dq bs⟩
  | 3 | 4 | 5 | 6 => cases h; exact VDec.Lift.calleeEntryOk_data
  | _ + 7 => cases h

private structure MkCtx where
  mkCtx ::
  pl : LinkPlacement
  heap : Nat → Nat → SepProp
  dstBlock : BitVec 64 → Nat → SepProp
  srcBlock : BitVec 64 → Nat → SepProp
  allocStackNeed : Nat
  allocPhys : Nat → Nat
  allocSlots : Nat → Nat
  sretPtr : BitVec 64
  srcPtr : BitVec 64
  dq : Dfrac
  mk : ProtoMessageKeyData
  physAvail : Nat
  slotsAvail : Nat
  ab : AllocaId → BitVec 64
  srcPad : List (BitVec 8)
  cCap : Nat
  cBuf : BitVec 64
  mCap : Nat
  mBuf : BitVec 64
  iCap : Nat
  iBuf : BitVec 64
  sCap : Nat
  sBuf : BitVec 64
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hbdd : ProtoMessageKeyCloneBounded mk
  hphys : mkCost allocPhys mk ≤ physAvail
  hslots : mkCost allocSlots mk ≤ slotsAvail
  hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64
  hsrcPad : srcPad.length = 4
  hc : srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ mk.cipherKey.length ≤ cCap ∧
    cCap < 2 ^ 63 ∧ cBuf ≠ 0#64 ∧ cBuf.toNat + cCap ≤ 2 ^ 64
  hm : (srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.macKey.length ≤ mCap ∧
    mCap < 2 ^ 63 ∧ mBuf ≠ 0#64 ∧ mBuf.toNat + mCap ≤ 2 ^ 64
  hi : (srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.iv.length ≤ iCap ∧
    iCap < 2 ^ 63 ∧ iBuf ≠ 0#64 ∧ iBuf.toNat + iCap ≤ 2 ^ 64
  hs : (srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ sCap ∧
    sCap < 2 ^ 63 ∧ sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64

private abbrev MkCtx.callees (c : MkCtx) : CalleeEnv :=
  mkCloneCallees c.pl c.heap c.dstBlock c.allocStackNeed c.allocPhys c.allocSlots

private abbrev MkCtx.post (c : MkCtx) : List Val → SepProp := fun rv =>
  abiCallPost
    (bug20MkCloneCostSpec c.heap c.dstBlock c.srcBlock c.allocPhys c.allocSlots
      c.sretPtr c.srcPtr c.dq c.mk c.physAvail c.slotsAvail c.allocStackNeed)
    [.i64 c.sretPtr, .i64 c.srcPtr] 1 rv ∗ emp

private abbrev MkCtx.srcRest (c : MkCtx) : SepProp :=
  RustVecU8Body c.srcBlock c.srcPtr c.dq c.cCap c.cBuf c.mk.cipherKey ∗
  RustVecU8Body c.srcBlock (c.srcPtr + 24#64) c.dq c.mCap c.mBuf c.mk.macKey ∗
  RustVecU8Body c.srcBlock (c.srcPtr + 48#64) c.dq c.iCap c.iBuf c.mk.iv ∗
  RustVecU8Body c.srcBlock (c.srcPtr + 72#64) c.dq c.sCap c.sBuf c.mk.seed ∗
  ptsToU32 (c.srcPtr + 96#64) c.dq c.mk.index ∗
  ptsTo (c.srcPtr + 100#64) c.dq c.srcPad

private abbrev MkCtx.st (c : MkCtx) (blk : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches bug20MkCloneIR c.callees c.ab c.post blk args P (tailPost := c.post)

private abbrev MkCtx.res (c : MkCtx) (acc : SepProp) (pa sa : Nat) : SepProp :=
  ptsToUninit c.sretPtr 104 ∗ acc ∗ c.srcRest ∗ c.heap pa sa

private theorem MkCtx.packSrc (c : MkCtx) :
    c.srcRest ⊢ ProtoMessageKeyOwn c.srcBlock c.srcPtr c.dq c.mk := by
  dsimp only [MkCtx.srcRest, RustVecU8Body]; unfold ProtoMessageKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ c.srcPad)
  refine pure_sepConj_intro_left ⟨c.hsrc104, c.hsrcPad⟩ ?_
  sep_rw [pack_rustVecU8Src (block := c.srcBlock) (ptr := c.srcPtr) (bufPtr := c.cBuf)
      (dq := c.dq) (cap := c.cCap) (bs := c.mk.cipherKey) c.hc,
    pack_rustVecU8Src (block := c.srcBlock) (ptr := c.srcPtr + 24#64) (bufPtr := c.mBuf)
      (dq := c.dq) (cap := c.mCap) (bs := c.mk.macKey) c.hm,
    pack_rustVecU8Src (block := c.srcBlock) (ptr := c.srcPtr + 48#64) (bufPtr := c.iBuf)
      (dq := c.dq) (cap := c.iCap) (bs := c.mk.iv) c.hi,
    pack_rustVecU8Src (block := c.srcBlock) (ptr := c.srcPtr + 72#64) (bufPtr := c.sBuf)
      (dq := c.dq) (cap := c.sCap) (bs := c.mk.seed) c.hs]
  sep_perm

local macro "ir_mk_mid_clone" c:ident "," blkNz1:term "," blkNz2:term "," blkZ:term ","
    curField:term "," curCap:term "," curMax:ident "," curLe:ident "," curBufBd:ident ","
    nextLen:term "," outVar:ident "," nxtNz:term "," nxtZ:term "," pa:ident "," sa:ident : tactic =>
  `(tactic| (
    have hphys := ($c).hphys; have hslots := ($c).hslots
    constructor
    · intro hNz
      have hCapNe0 : $curCap:term ≠ 0 := by omega
      have hpc := vecU8Cost_sub_nz ($c).allocPhys hNz
      have hsc := vecU8Cost_sub_nz ($c).allocSlots hNz
      unfold mkCost at hphys hslots; rw [hpc] at hphys; rw [hsc] at hslots
      dsimp only [MkCtx.st, MkCtx.callees, MkCtx.res, MkCtx.srcRest, RustVecU8Body]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_clone_vec $blkNz1:term, $blkNz2:term, ($c).heap, ($c).dstBlock, ($c).allocPhys,
        ($c).allocSlots, $pa:ident, $sa:ident, ($c).allocStackNeed, ($c).dq, $curField:term,
        hNz, $curMax:ident, hCapNe0, $curLe:ident, $curBufBd:ident, $outVar:ident, hcv
      have hnxt := $nxtNz:term
      ir_next_eq0 $nextLen:term, hnx0,
        (dsimp only [MkCtx.res, MkCtx.srcRest, RustVecU8Body]
         simp only [hCapNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
         sep_rw [hcv]; sep_cancel),
        (hnxt _ _ _ (fun h => absurd h hNz) (by omega) (by omega)).2,
        (hnxt 0#64 _ _ (fun h => absurd h hNz) (by omega) (by omega)).1
    · intro h0
      have hpc := vecU8Cost_sub_z ($c).allocPhys h0
      have hsc := vecU8Cost_sub_z ($c).allocSlots h0
      dsimp only [MkCtx.st, MkCtx.res, MkCtx.srcRest, RustVecU8Body]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_blk $blkZ:term
      have hnxt := $nxtZ:term
      ir_next_ne0 $nextLen:term, hnx0,
        (dsimp only [MkCtx.res, MkCtx.srcRest, RustVecU8Body]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
         refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
         sep_rw [cloned_empty_ent (block := ($c).dstBlock) h0]; sep_cancel),
        (hnxt _ _ _ (fun _ => rfl) (by omega) (by omega)).2,
        (hnxt 0#64 _ _ (fun _ => rfl) (by omega) (by omega)).1))

private theorem mk_clone_b13 (c : MkCtx) (oc om oi os dummy0 : BitVec 64)
    (hoc0 : c.mk.cipherKey.length = 0 → oc = 1#64)
    (hom0 : c.mk.macKey.length = 0 → om = 1#64)
    (hoi0 : c.mk.iv.length = 0 → oi = 1#64)
    (hos0 : c.mk.seed.length = 0 → os = 1#64) :
    c.st 13
      [.i64 c.sretPtr, .i64 (c.mk.index.zeroExtend 64),
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length), .i64 oc,
       .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 om,
       .i64 (BitVec.ofNat 64 c.mk.iv.length), .i64 oi,
       .i64 (BitVec.ofNat 64 c.mk.seed.length), .i64 os, .i64 dummy0]
      (c.res (ClonedVecParts c.dstBlock oc c.mk.cipherKey ∗ ClonedVecParts c.dstBlock om c.mk.macKey ∗
        ClonedVecParts c.dstBlock oi c.mk.iv ∗ ClonedVecParts c.dstBlock os c.mk.seed)
        (c.physAvail - mkCost c.allocPhys c.mk) (c.slotsAvail - mkCost c.allocSlots c.mk)) := by
  dsimp only [MkCtx.st, MkCtx.res]
  ir_alloca_split c.sretPtr, [16, 16, 16, 16, 16, 16, 4, 4]
  ir_materialize_uninit (c.sretPtr + 100#64), outPad, houtPad
  ir_blk bug20MkClone_ir_13
  rw [show BitVec.truncate 32 (c.mk.index.zeroExtend 64) = c.mk.index by bv_omega]
  have hs := c.hsret104
  have hv1 := pack_rustVecU8Tight c.dstBlock c.sretPtr oc c.mk.cipherKey (by bv_omega) hoc0
  have hv2 := pack_rustVecU8Tight c.dstBlock (c.sretPtr + 24#64) om c.mk.macKey (by bv_omega) hom0
  have hv3 := pack_rustVecU8Tight c.dstBlock (c.sretPtr + 48#64) oi c.mk.iv (by bv_omega) hoi0
  have hv4 := pack_rustVecU8Tight c.dstBlock (c.sretPtr + 72#64) os c.mk.seed (by bv_omega) hos0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 hv3 hv4
  have hmkTight :
      (RustVecU8TightOwn c.dstBlock c.sretPtr c.mk.cipherKey ∗
        RustVecU8TightOwn c.dstBlock (c.sretPtr + 24#64) c.mk.macKey ∗
        RustVecU8TightOwn c.dstBlock (c.sretPtr + 48#64) c.mk.iv ∗
        RustVecU8TightOwn c.dstBlock (c.sretPtr + 72#64) c.mk.seed ∗
        ptsToU32 (c.sretPtr + 96#64) .full c.mk.index ∗ ptsTo (c.sretPtr + 100#64) .full outPad) ⊢
      ProtoMessageKeyTightOwn c.dstBlock c.sretPtr c.mk := by
    refine Entails.trans ?_ (sepExists_intro _ outPad)
    exact pure_sepConj_intro_left ⟨hs, houtPad⟩ Entails.rfl
  dsimp only [MkCtx.post, abiCallPost, VDec.Lift.regsOfArgs, bug20MkCloneCostSpec]
  simp only []
  sep_rw [hv1, hv2, hv3, hv4, hmkTight, c.packSrc]; sep_cancel

private theorem mk_clone_seed (c : MkCtx) (oc om oi dummy0 : BitVec 64) (pa sa : Nat)
    (hoc0 : c.mk.cipherKey.length = 0 → oc = 1#64)
    (hom0 : c.mk.macKey.length = 0 → om = 1#64)
    (hoi0 : c.mk.iv.length = 0 → oi = 1#64)
    (hpa : pa = c.physAvail - vecU8Cost c.allocPhys c.mk.cipherKey -
      vecU8Cost c.allocPhys c.mk.macKey - vecU8Cost c.allocPhys c.mk.iv)
    (hsa : sa = c.slotsAvail - vecU8Cost c.allocSlots c.mk.cipherKey -
      vecU8Cost c.allocSlots c.mk.macKey - vecU8Cost c.allocSlots c.mk.iv) :
    let P := c.res (ClonedVecParts c.dstBlock oc c.mk.cipherKey ∗
      ClonedVecParts c.dstBlock om c.mk.macKey ∗ ClonedVecParts c.dstBlock oi c.mk.iv) pa sa
    (c.mk.seed.length ≠ 0 → c.st 7
      [.i64 oc, .i64 (c.mk.index.zeroExtend 64), .i64 c.srcPtr,
       .i64 (BitVec.ofNat 64 c.mk.seed.length), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length),
       .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 om,
       .i64 (BitVec.ofNat 64 c.mk.iv.length), .i64 oi] P) ∧
    (c.mk.seed.length = 0 → c.st 12
      [.i64 c.sretPtr, .i64 (c.mk.index.zeroExtend 64),
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length), .i64 oc,
       .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 om,
       .i64 (BitVec.ofNat 64 c.mk.iv.length), .i64 oi,
       .i64 (BitVec.ofNat 64 c.mk.seed.length), .i64 dummy0] P) := by
  obtain ⟨_, _, _, hsMax⟩ := c.hbdd
  obtain ⟨_, hsLe, hsCap63, _, hsBufBd⟩ := c.hs
  have hphys := c.hphys; have hslots := c.hslots
  constructor
  · intro hsNz
    have hsCapNe0 : c.sCap ≠ 0 := by omega
    have hpc := vecU8Cost_sub_nz c.allocPhys hsNz
    have hsc := vecU8Cost_sub_nz c.allocSlots hsNz
    unfold mkCost at hphys hslots; rw [hpc] at hphys; rw [hsc] at hslots
    dsimp only [MkCtx.st, MkCtx.callees, MkCtx.res, MkCtx.srcRest, RustVecU8Body]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_clone_vec bug20MkClone_ir_7, bug20MkClone_ir_8, c.heap, c.dstBlock, c.allocPhys,
      c.allocSlots, pa, sa, c.allocStackNeed, c.dq, c.mk.seed, hsNz, hsMax, hsCapNe0,
      hsLe, hsBufBd, os, hcv
    rw [show pa - c.allocPhys c.mk.seed.length = c.physAvail - mkCost c.allocPhys c.mk by
          unfold mkCost; omega,
      show sa - c.allocSlots c.mk.seed.length = c.slotsAvail - mkCost c.allocSlots c.mk by
          unfold mkCost; omega]
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 (c.mk.index.zeroExtend 64)) =
        c.mk.index.zeroExtend 64 by bv_omega]
    exact IRReaches.conseq (by
      conv_rhs => dsimp only [MkCtx.res, MkCtx.srcRest, RustVecU8Body]; simp only [hsCapNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [hcv]; sep_cancel)
      (mk_clone_b13 c oc om oi os _ hoc0 hom0 hoi0 (fun h => absurd h hsNz))
  · intro hs0
    have hpc := vecU8Cost_sub_z c.allocPhys hs0
    have hsc := vecU8Cost_sub_z c.allocSlots hs0
    dsimp only [MkCtx.st, MkCtx.res]; ir_blk bug20MkClone_ir_12
    rw [show pa = c.physAvail - mkCost c.allocPhys c.mk by unfold mkCost; omega,
      show sa = c.slotsAvail - mkCost c.allocSlots c.mk by unfold mkCost; omega]
    exact IRReaches.conseq (by
      dsimp only [MkCtx.res]
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      sep_rw [cloned_empty_ent (block := c.dstBlock) hs0]; sep_cancel)
      (mk_clone_b13 c oc om oi 1#64 _ hoc0 hom0 hoi0 (fun _ => rfl))

private theorem mk_clone_iv (c : MkCtx) (oc om : BitVec 64)
    (hoc0 : c.mk.cipherKey.length = 0 → oc = 1#64)
    (hom0 : c.mk.macKey.length = 0 → om = 1#64)
    (dummy0 : BitVec 64) (pa sa : Nat)
    (hpa : pa = c.physAvail - vecU8Cost c.allocPhys c.mk.cipherKey -
      vecU8Cost c.allocPhys c.mk.macKey)
    (hsa : sa = c.slotsAvail - vecU8Cost c.allocSlots c.mk.cipherKey -
      vecU8Cost c.allocSlots c.mk.macKey) :
    let P := c.res (ClonedVecParts c.dstBlock oc c.mk.cipherKey ∗
      ClonedVecParts c.dstBlock om c.mk.macKey) pa sa
    (c.mk.iv.length ≠ 0 → c.st 5
      [.i64 c.srcPtr, .i64 (BitVec.ofNat 64 c.mk.iv.length), .i64 oc,
       .i64 (c.mk.index.zeroExtend 64), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length),
       .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 om] P) ∧
    (c.mk.iv.length = 0 → c.st 11
      [.i64 c.srcPtr, .i64 oc, .i64 (c.mk.index.zeroExtend 64), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length),
       .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 om,
       .i64 (BitVec.ofNat 64 c.mk.iv.length), .i64 dummy0] P) := by
  obtain ⟨_, _, hiMax, _⟩ := c.hbdd
  obtain ⟨_, hiLe, hiCap63, _, hiBufBd⟩ := c.hi
  have hsLe := c.hs.2.1; have hsCap63 := c.hs.2.2.1
  ir_mk_mid_clone c, bug20MkClone_ir_5, bug20MkClone_ir_6, bug20MkClone_ir_11,
    c.mk.iv, c.iCap, hiMax, hiLe, hiBufBd, c.mk.seed.length, oi,
    (fun d p s h => mk_clone_seed c oc om oi d p s hoc0 hom0 h),
    (fun d p s h => mk_clone_seed c oc om 1#64 d p s hoc0 hom0 h), pa, sa

private theorem mk_clone_mac (c : MkCtx) (oc : BitVec 64)
    (hoc0 : c.mk.cipherKey.length = 0 → oc = 1#64)
    (dummy0 : BitVec 64) (pa sa : Nat)
    (hpa : pa = c.physAvail - vecU8Cost c.allocPhys c.mk.cipherKey)
    (hsa : sa = c.slotsAvail - vecU8Cost c.allocSlots c.mk.cipherKey) :
    let P := c.res (ClonedVecParts c.dstBlock oc c.mk.cipherKey) pa sa
    (c.mk.macKey.length ≠ 0 → c.st 3
      [.i64 c.srcPtr, .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 oc,
       .i64 (c.mk.index.zeroExtend 64), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length)] P) ∧
    (c.mk.macKey.length = 0 → c.st 10
      [.i64 c.srcPtr, .i64 oc, .i64 (c.mk.index.zeroExtend 64), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.mk.cipherKey.length),
       .i64 (BitVec.ofNat 64 c.mk.macKey.length), .i64 dummy0] P) := by
  obtain ⟨_, hmMax, _, _⟩ := c.hbdd
  obtain ⟨_, hmLe, hmCap63, _, hmBufBd⟩ := c.hm
  have hiLe := c.hi.2.1; have hiCap63 := c.hi.2.2.1
  ir_mk_mid_clone c, bug20MkClone_ir_3, bug20MkClone_ir_4, bug20MkClone_ir_10,
    c.mk.macKey, c.mCap, hmMax, hmLe, hmBufBd, c.mk.iv.length, om,
    (fun d p s h => mk_clone_iv c oc om hoc0 h d p s),
    (fun d p s h => mk_clone_iv c oc 1#64 hoc0 h d p s), pa, sa

theorem bug20_mk_clone_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr bug20MkCloneAtom.id) ctx
      (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots
        sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed) := by
  refine liftFnAtom_abi_sound_withMaxCalleeStack bug20MkCloneAtom
    bug20MkCloneMachCFG bug20MkCloneHints bug20MkCloneIR
    (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots)
    (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots
      sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed)
    2 1 allocStackNeed hcode bug20MkClone_decompiled bug20MkClone_all64
    rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (mk_clone_callees_ok heap dstBlock allocStackNeed allocPhys allocSlots
      hnoVen halloc hshim hmemcpy) ?_
  refine irFnOk_abi2_1 rfl fun ab a0 a1 => ?_
  dsimp only [bug20MkCloneCostSpec]
  ir_pure_left ⟨ha0, ha1, hsret104, hbdd, hphys, hslots⟩; subst a0 a1
  ir_open_inv protoMessageKeyOwn_open srcBlock srcPtr dq mk as [srcPad, hsrc104, hsrcPad]
  ir_open_inv rustVecU8Own_open srcBlock srcPtr dq mk.cipherKey
    as [cCap, cBuf, hcV, hcLe, hcCap63, hcNe, hcBufBd]
  ir_open_inv rustVecU8Own_open srcBlock (srcPtr + 24#64) dq mk.macKey
    as [mCap, mBuf, hmV, hmLe, hmCap63, hmNe, hmBufBd]
  ir_open_inv rustVecU8Own_open srcBlock (srcPtr + 48#64) dq mk.iv
    as [iCap, iBuf, hiV, hiLe, hiCap63, hiNe, hiBufBd]
  ir_open_inv rustVecU8Own_open srcBlock (srcPtr + 72#64) dq mk.seed
    as [sCap, sBuf, hsV, hsLe, hsCap63, hsNe, hsBufBd]
  let c : MkCtx :=
    { pl, heap, dstBlock, srcBlock, allocStackNeed, allocPhys, allocSlots,
      sretPtr, srcPtr, dq, mk, physAvail, slotsAvail, ab, srcPad,
      cCap, cBuf, mCap, mBuf, iCap, iBuf, sCap, sBuf,
      hsret104, hbdd, hphys, hslots, hsrc104, hsrcPad,
      hc := ⟨hcV, hcLe, hcCap63, hcNe, hcBufBd⟩,
      hm := ⟨hmV, hmLe, hmCap63, hmNe, hmBufBd⟩,
      hi := ⟨hiV, hiLe, hiCap63, hiNe, hiBufBd⟩,
      hs := ⟨hsV, hsLe, hsCap63, hsNe, hsBufBd⟩ }
  obtain ⟨hcMax, _, _, _⟩ := hbdd
  dsimp only [RustVecU8Body]; simp only [BitVec.add_assoc]
  ir_blk bug20MkClone_ir_0
  by_cases hc0 : mk.cipherKey.length = 0
  · ir_branch hbc; swap; · exfalso; simp [hc0] at hbc
    ir_blk bug20MkClone_ir_9
    have hpc := vecU8Cost_sub_z allocPhys hc0
    have hsc := vecU8Cost_sub_z allocSlots hc0
    have hnxt := mk_clone_mac c 1#64 (fun _ => rfl)
    ir_next_ne0 mk.macKey.length, hm0,
      (dsimp only [MkCtx.res, MkCtx.srcRest, RustVecU8Body, c]
       simp only [BitVec.add_assoc, BitVec.reduceAdd]
       refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
       sep_rw [cloned_empty_ent (block := dstBlock) hc0]; sep_cancel),
      (hnxt _ _ _ (by dsimp only [c]; omega) (by dsimp only [c]; omega)).2,
      (hnxt 0#64 _ _ (by dsimp only [c]; omega) (by dsimp only [c]; omega)).1
  · ir_branch hbc; · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hbc)
    have hcCapNe0 : cCap ≠ 0 := by omega
    have hpc := vecU8Cost_sub_nz allocPhys hc0
    have hsc := vecU8Cost_sub_nz allocSlots hc0
    unfold mkCost at hphys hslots; rw [hpc] at hphys; rw [hsc] at hslots
    ir_clone_vec bug20MkClone_ir_1, bug20MkClone_ir_2, heap, dstBlock, allocPhys,
      allocSlots, physAvail, slotsAvail, allocStackNeed, dq, mk.cipherKey, hc0, hcMax,
      hcCapNe0, hcLe, hcBufBd, oc, hcv
    have hnxt := mk_clone_mac c oc (fun h => absurd h hc0)
    ir_next_eq0 mk.macKey.length, hm0,
      (dsimp only [MkCtx.res, MkCtx.srcRest, RustVecU8Body, c]
       simp only [hcCapNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
       sep_rw [hcv]; sep_cancel),
      (hnxt _ _ _ (by dsimp only [c]; omega) (by dsimp only [c]; omega)).2,
      (hnxt 0#64 _ _ (by dsimp only [c]; omega) (by dsimp only [c]; omega)).1

theorem bug20_mk_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr bug20MkCloneAtom.id) ctx
      (bug20MkCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq mk physAvail
        slotsAvail m.mallocStackNeed) :=
  bug20_mk_clone_unified_ok m.Heap m.Block srcBlock m.mallocStackNeed
    mallocPhysCost mallocSlotsCost sretPtr srcPtr dq mk physAvail slotsAvail
    hcode hnoVen halloc hshim hmemcpy

/-! ## 3. Proof of `bug20_chain_clone_ok` (`Bug20ChainCloneDecomp`) -/

private theorem b20_mkSliceCost_std_phys :
    ∀ mks, mkSliceCost mallocPhysCost mks = mkSliceClonePhysCost mks
  | [] => rfl
  | mk :: rest => by
    simp [mkSliceCost, mkSliceClonePhysCost, mkCost, mkClonePhysCost, vecU8Cost,
      vecU8ClonePhysCost, b20_mkSliceCost_std_phys rest]

private theorem b20_mkSliceCost_std_slots :
    ∀ mks, mkSliceCost mallocSlotsCost mks = mkSliceCloneSlotsCost mks
  | [] => rfl
  | mk :: rest => by
    simp [mkSliceCost, mkSliceCloneSlotsCost, mkCost, mkCloneSlotsCost, vecU8Cost,
      vecU8CloneSlotsCost, b20_mkSliceCost_std_slots rest]

private theorem b20_chainCost_std_phys (ch : ProtoChainData) :
    chainCost mallocPhysCost mallocPhysCost ch = protoChainClonePhysCost ch := by
  unfold chainCost protoChainClonePhysCost vecU8Cost vecU8ClonePhysCost optCkCost
    optChainKeyClonePhysCost vecMkCost vecMkClonePhysCost
  rw [b20_mkSliceCost_std_phys]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost]

private theorem b20_chainCost_std_slots (ch : ProtoChainData) :
    chainCost mallocSlotsCost mallocSlotsCost ch = protoChainCloneSlotsCost ch := by
  unfold chainCost protoChainCloneSlotsCost vecU8Cost vecU8CloneSlotsCost optCkCost
    optChainKeyCloneSlotsCost vecMkCost vecMkCloneSlotsCost
  rw [b20_mkSliceCost_std_slots]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8CloneSlotsCost]

private theorem split_104_6Q_1X (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 104) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE bs 16) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE bs 32) ∗
        ptsToU128 (p + 48#64) .full (word128OfBytesLE bs 48) ∗
        ptsToU128 (p + 64#64) .full (word128OfBytesLE bs 64) ∗
        ptsToU128 (p + 80#64) .full (word128OfBytesLE bs 80) ∗
        ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  have hle16 : ∀ k, k + 16 ≤ 104 → leBytes128 (word128OfBytesLE bs k) = (bs.drop k).take 16 :=
    fun k hk => AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hle8 : leBytes64 (word64OfBytesLE bs 96) = bs.drop 96 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by simp [hlen])]
  have hsplit : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 16 ++
      (bs.drop 48).take 16 ++ (bs.drop 64).take 16 ++ (bs.drop 80).take 16 ++ bs.drop 96 := by
    have step : ∀ k, k + 16 ≤ 104 →
        (bs.drop k).take 16 ++ bs.drop (k + 16) = bs.drop k := fun k _ => by
      rw [← List.drop_drop, List.take_append_drop]
    simp only [List.append_assoc, step 80 (by omega), step 64 (by omega),
      step 48 (by omega), step 32 (by omega), step 16 (by omega), List.drop_zero,
      List.take_append_drop]
  unfold ptsToU128 ptsToU64
  rw [hle16 0 (by omega), hle16 16 (by omega), hle16 32 (by omega), hle16 48 (by omega),
    hle16 64 (by omega), hle16 80 (by omega), hle8]
  conv_lhs => rw [hsplit]
  simp only [List.append_assoc]
  have hl16 : ∀ k, k + 16 ≤ 104 → ((bs.drop k).take 16).length = 16 :=
    fun k hk => by simp [hlen]; omega
  repeat (rw [ptsTo_append (by simp [hlen])])
  rw [hl16 0 (by omega), hl16 16 (by omega), hl16 32 (by omega), hl16 48 (by omega),
    hl16 64 (by omega), hl16 80 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem reloc_mk104_finish (dstBlock : BitVec 64 → Nat → SepProp)
    (src dst : BitVec 64) (mk : ProtoMessageKeyData) (mkBytes : List (BitVec 8))
    (h104 : mkBytes.length = 104) :
    (ptsTo dst .full mkBytes ∗ ptsTo src .full mkBytes ∗
      (ptsTo dst .full mkBytes -∗ ProtoMessageKeyOwn dstBlock dst .full mk)) ⊢
    |==> (ProtoMessageKeyOwn dstBlock dst .full mk ∗ ptsToUninit src 104) := by
  have hdem : ptsTo src .full mkBytes ⊢ |==> ptsToUninit src 104 := by
    rw [← h104]; exact ptsTo_uninit_of_full _ _
  exact Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
    (Entails.trans (AtomSep.sepConj_mono
      (AtomSep.sepImp_mp_symm (ptsTo dst .full mkBytes) _) hdem)
      (AtomSep.bupd_frame_l _ _))

private def chainCloneCallees (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (dq : Dfrac) : CalleeEnv :=
  calleeEnvOfList pl bug20ChainCloneMachCFG.symSigs [
    fun spec => ∃ pa sa, spec = abiCallSpec 2 1
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        pa sa allocStackNeed),
    fun spec => spec = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun spec => ∃ bs, spec = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun spec => ∃ sretP srcP mk pa sa, spec = abiCallSpec 2 1
      (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
        sretP srcP dq mk pa sa allocStackNeed),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False
  ]

private theorem chain_clone_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (dq : Dfrac)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
          sretP srcP dq mk pa sa allocStackNeed)) :
    VDec.Lift.CalleeAbiEnv onExit bug20ChainCloneAtom pl ctx (112 + allocStackNeed)
      bug20ChainCloneMachCFG.symSigs
      (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed
        outerPhys outerSlots innerPhys innerSlots dq)
      bug20ChainCloneMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [unifiedRdlAllocSpec]; omega, halloc pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hshim⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, hmemcpy bs⟩
  | 3 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨sretP, srcP, mk, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _,
          hmkClone sretP srcP mk pa sa⟩
  | 4 | 5 | 6 | 7 | 8 | 9 => cases h; exact VDec.Lift.calleeEntryOk_data
  | _ + 10 => cases h

private structure ChainCtx where
  chainCtx ::
  pl : LinkPlacement
  heap : Nat → Nat → SepProp
  dstBlock : BitVec 64 → Nat → SepProp
  srcBlock : BitVec 64 → Nat → SepProp
  allocStackNeed : Nat
  outerPhys : Nat → Nat
  outerSlots : Nat → Nat
  innerPhys : Nat → Nat
  innerSlots : Nat → Nat
  sretPtr : BitVec 64
  srcPtr : BitVec 64
  dq : Dfrac
  ch : ProtoChainData
  physAvail : Nat
  slotsAvail : Nat
  ab : AllocaId → BitVec 64
  srkCap : Nat
  srkBuf : BitVec 64
  prvCap : Nat
  prvBuf : BitVec 64
  mkCap : Nat
  mkBuf : BitVec 64
  hab0_bd : (ab 0).toNat + 140 ≤ 2 ^ 64
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hbdd : ProtoChainCloneBounded ch
  hphys : chainCost outerPhys innerPhys ch ≤ physAvail
  hslots : chainCost outerSlots innerSlots ch ≤ slotsAvail
  hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64
  hsrk : srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKey.length ≤ srkCap ∧
    srkCap < 2 ^ 63 ∧ srkBuf ≠ 0#64 ∧ srkBuf.toNat + srkCap ≤ 2 ^ 64
  hprv : (srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ prvCap ∧
    prvCap < 2 ^ 63 ∧ prvBuf ≠ 0#64 ∧ prvBuf.toNat + prvCap ≤ 2 ^ 64
  hmk : (srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ mkCap ∧
    mkCap < 2 ^ 63 ∧ 104 * mkCap < 2 ^ 63 ∧ mkBuf ≠ 0#64 ∧
    mkBuf.toNat % 8 = 0 ∧ mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64

private abbrev ChainCtx.callees (c : ChainCtx) : CalleeEnv :=
  chainCloneCallees c.pl c.heap c.dstBlock c.srcBlock c.allocStackNeed
    c.outerPhys c.outerSlots c.innerPhys c.innerSlots c.dq

private abbrev ChainCtx.spec (c : ChainCtx) : AbiSpec :=
  protoChainCloneCostSpec c.heap c.dstBlock c.srcBlock
    (chainCost c.outerPhys c.innerPhys) (chainCost c.outerSlots c.innerSlots)
    c.sretPtr c.srcPtr c.dq c.ch c.physAvail c.slotsAvail c.allocStackNeed 352

private abbrev ChainCtx.post (c : ChainCtx) : List Val → SepProp := fun rv =>
  abiCallPost c.spec [.i64 c.sretPtr, .i64 c.srcPtr] 1 rv ∗
    allocasUninit c.ab bug20ChainCloneIR.allocas 0

private abbrev ChainCtx.tailPost (c : ChainCtx) : List Val → SepProp :=
  abiCallPost c.spec [.i64 c.sretPtr, .i64 c.srcPtr] 1

private abbrev ChainCtx.srcVecMkBody (c : ChainCtx) : SepProp :=
  ptsToU64 (c.srcPtr + 48#64) c.dq (BitVec.ofNat 64 c.mkCap) ∗
  ptsToU64 (c.srcPtr + 56#64) c.dq c.mkBuf ∗
  ptsToU64 (c.srcPtr + 64#64) c.dq (BitVec.ofNat 64 c.ch.messageKeys.length) ∗
  (if c.mkCap = 0 then emp else
    ProtoMessageKeySliceOwn c.srcBlock c.mkBuf c.dq c.ch.messageKeys ∗
    (if c.dq = .full then
      ptsToUninit (c.mkBuf + BitVec.ofNat 64 (104 * c.ch.messageKeys.length))
        (104 * (c.mkCap - c.ch.messageKeys.length)) ∗
      c.srcBlock c.mkBuf (104 * c.mkCap)
     else emp))

private abbrev ChainCtx.srcRest (c : ChainCtx) : SepProp :=
  RustVecU8Body c.srcBlock c.srcPtr c.dq c.srkCap c.srkBuf c.ch.senderRatchetKey ∗
  RustVecU8Body c.srcBlock (c.srcPtr + 24#64) c.dq c.prvCap c.prvBuf
    c.ch.senderRatchetKeyPrivate ∗
  c.srcVecMkBody ∗
  OptProtoChainKeyOwn c.srcBlock (c.srcPtr + 72#64) c.dq c.ch.chainKey

private abbrev ChainCtx.st (c : ChainCtx) (blk : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches bug20ChainCloneIR c.callees c.ab c.post blk args P (tailPost := c.tailPost)

private abbrev ChainCtx.res (c : ChainCtx) (acc : SepProp) (pa sa : Nat) : SepProp :=
  ptsToUninit (c.ab 0) 140 ∗ ptsToUninit c.sretPtr 104 ∗ acc ∗ c.srcRest ∗ c.heap pa sa

private abbrev ChainCtx.resCk (c : ChainCtx) (osrk oprv ockBuf : BitVec 64)
    (extra : SepProp) (pa sa : Nat) : SepProp :=
  ptsToUninit (c.ab 0) 28 ∗ ptsToU64 (c.ab 0 + 28#64) .full ockBuf ∗
  ptsToUninit (c.ab 0 + 36#64) 104 ∗ ptsToUninit c.sretPtr 104 ∗
  ClonedVecParts c.dstBlock osrk c.ch.senderRatchetKey ∗
  ClonedVecParts c.dstBlock oprv c.ch.senderRatchetKeyPrivate ∗
  (match c.ch.chainKey with
   | none => emp | some ck => ClonedVecParts c.dstBlock ockBuf ck.key) ∗
  extra ∗ c.srcRest ∗ c.heap pa sa

private theorem ChainCtx.packSrc (c : ChainCtx) :
    c.srcRest ⊢ ProtoChainOwn c.srcBlock c.srcPtr c.dq c.ch := by
  dsimp only [ChainCtx.srcRest, RustVecU8Body]; unfold ProtoChainOwn
  refine pure_sepConj_intro_left c.hsrc104 ?_
  have hv3 : c.srcVecMkBody ⊢
      VecProtoMessageKeyOwn c.srcBlock (c.srcPtr + 48#64) c.dq c.ch.messageKeys := by
    unfold VecProtoMessageKeyOwn; dsimp only [ChainCtx.srcVecMkBody]
    refine Entails.trans ?_ (sepExists_intro _ c.mkCap)
    refine Entails.trans ?_ (sepExists_intro _ c.mkBuf)
    refine pure_sepConj_intro_left c.hmk ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [pack_rustVecU8Src (block := c.srcBlock) (ptr := c.srcPtr) (bufPtr := c.srkBuf)
      (dq := c.dq) (cap := c.srkCap) (bs := c.ch.senderRatchetKey) c.hsrk,
    pack_rustVecU8Src (block := c.srcBlock) (ptr := c.srcPtr + 24#64) (bufPtr := c.prvBuf)
      (dq := c.dq) (cap := c.prvCap) (bs := c.ch.senderRatchetKeyPrivate) c.hprv, hv3]
  sep_perm

private theorem chain_clone_b19 (c : ChainCtx)
    (osrk oprv omkBuf ockBuf ockCapWord ockIdxWord dummy0 : BitVec 64)
    (hckNone : c.ch.chainKey = none → ockCapWord = vecNoneNicheWord)
    (hckSome : ∀ ck, c.ch.chainKey = some ck →
      ockCapWord = BitVec.ofNat 64 ck.key.length ∧ ockIdxWord.truncate 32 = ck.index)
    (hmk0 : c.ch.messageKeys.length = 0 → omkBuf = 8#64)
    (hmkNz : c.ch.messageKeys.length ≠ 0 → omkBuf ≠ 0#64 ∧ omkBuf.toNat % 8 = 0 ∧
      omkBuf.toNat + 104 * c.ch.messageKeys.length ≤ 2 ^ 64) :
    c.st 19
      [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length),
       .i64 osrk, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length),
       .i64 oprv, .i64 ockCapWord, .i64 ockIdxWord,
       .i64 (BitVec.ofNat 64 c.ch.messageKeys.length), .i64 omkBuf, .i64 dummy0]
      (c.resCk osrk oprv ockBuf
        (if c.ch.messageKeys.length = 0 then emp else
          ProtoMessageKeySliceOwn c.dstBlock omkBuf .full c.ch.messageKeys ∗
          c.dstBlock omkBuf (104 * c.ch.messageKeys.length))
        (c.physAvail - chainCost c.outerPhys c.innerPhys c.ch)
        (c.slotsAvail - chainCost c.outerSlots c.innerSlots c.ch)) := by
  dsimp only [ChainCtx.st, ChainCtx.resCk]
  have hs := c.hsret104
  obtain ⟨_, hmkLe, hmkC63, hmk104_63, _⟩ := c.hmk
  refine IRReaches.bupd_post ?_
  ir_alloca_split c.sretPtr, [16, 16, 16, 16, 16, 16, 4, 4]
  ir_materialize_uninit (c.sretPtr + 100#64), outPad, houtPad
  ir_blk bug20ChainClone_ir_19
  have hv1 := pack_clonedVecParts (block := c.dstBlock) (hdrPtr := c.sretPtr)
    (outBuf := osrk) (bs := c.ch.senderRatchetKey) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := c.dstBlock) (hdrPtr := c.sretPtr + 24#64)
    (outBuf := oprv) (bs := c.ch.senderRatchetKeyPrivate) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2
  have hv3 :
      (ptsToU64 (c.sretPtr + 48#64) .full (BitVec.ofNat 64 c.ch.messageKeys.length) ∗
        ptsToU64 (c.sretPtr + 56#64) .full omkBuf ∗
        ptsToU64 (c.sretPtr + 64#64) .full (BitVec.ofNat 64 c.ch.messageKeys.length) ∗
        (if c.ch.messageKeys.length = 0 then emp else
          ProtoMessageKeySliceOwn c.dstBlock omkBuf .full c.ch.messageKeys ∗
          c.dstBlock omkBuf (104 * c.ch.messageKeys.length))) ⊢
      VecProtoMessageKeyOwn c.dstBlock (c.sretPtr + 48#64) .full c.ch.messageKeys := by
    unfold VecProtoMessageKeyOwn
    refine Entails.trans ?_ (sepExists_intro _ c.ch.messageKeys.length)
    refine Entails.trans ?_ (sepExists_intro _ omkBuf)
    have hmkInfo : omkBuf ≠ 0#64 ∧ omkBuf.toNat % 8 = 0 ∧
        omkBuf.toNat + 104 * c.ch.messageKeys.length ≤ 2 ^ 64 := by
      by_cases hz : c.ch.messageKeys.length = 0
      · rw [hmk0 hz, hz]; decide
      · exact hmkNz hz
    refine pure_sepConj_intro_left
      ⟨by bv_omega, Nat.le_refl _, by omega, by omega, hmkInfo.1, hmkInfo.2.1, hmkInfo.2.2⟩ ?_
    simp only [Nat.sub_self, Nat.mul_zero, AtomSep.ptsToUninit_zero,
      BitVec.add_assoc, BitVec.reduceAdd]
    by_cases hz : c.ch.messageKeys.length = 0 <;> (simp only [hz, ↓reduceIte]; sep_perm)
  have hv4 :
      (ptsToU64 (c.sretPtr + 72#64) .full ockCapWord ∗
        ptsToU64 (c.sretPtr + 80#64) .full ockBuf ∗
        ptsToU64 (c.sretPtr + 88#64) .full ockCapWord ∗
        ptsToU32 (c.sretPtr + 96#64) .full (ockIdxWord.truncate 32) ∗
        ptsTo (c.sretPtr + 100#64) .full outPad ∗
        (match c.ch.chainKey with
         | none => emp | some ck => ClonedVecParts c.dstBlock ockBuf ck.key)) ⊢
      OptProtoChainKeyOwn c.dstBlock (c.sretPtr + 72#64) .full c.ch.chainKey := by
    cases hck : c.ch.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; rw [hckNone hck]
      refine Entails.trans ?_ (sepExists_intro _
        (leBytes64 ockBuf ++ leBytes64 vecNoneNicheWord ++
          leBytes32 (ockIdxWord.truncate 32) ++ outPad))
      refine pure_sepConj_intro_left ⟨by bv_omega, by simp [houtPad]⟩ ?_
      unfold ptsToU64 ptsToU32
      repeat rw [ptsTo_append (by simp [houtPad])]
      simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
        List.length_append, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]
      obtain ⟨hcapEq, hidxEq⟩ := hckSome ck hck; rw [hcapEq, hidxEq]
      refine Entails.trans ?_ (sepExists_intro _ outPad)
      refine pure_sepConj_intro_left ⟨by bv_omega, houtPad⟩ ?_
      have hvc := pack_clonedVecParts (block := c.dstBlock) (hdrPtr := c.sretPtr + 72#64)
        (outBuf := ockBuf) (bs := ck.key) (by bv_omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvc ⊢
      sep_rw [hvc]; sep_perm
  have hchOut :
      (RustVecU8Own c.dstBlock c.sretPtr .full c.ch.senderRatchetKey ∗
        RustVecU8Own c.dstBlock (c.sretPtr + 24#64) .full c.ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn c.dstBlock (c.sretPtr + 48#64) .full c.ch.messageKeys ∗
        OptProtoChainKeyOwn c.dstBlock (c.sretPtr + 72#64) .full c.ch.chainKey) ⊢
      ProtoChainOwn c.dstBlock c.sretPtr .full c.ch :=
    pure_sepConj_intro_left hs Entails.rfl
  have hdem28 : (ptsToUninit (c.ab 0) 28 ∗ ptsToU64 (c.ab 0 + 28#64) .full ockBuf ∗
      ptsToUninit (c.ab 0 + 36#64) 104) ⊢ |==> ptsToUninit (c.ab 0) 140 := by
    have h1 : ptsToU64 (c.ab 0 + 28#64) .full ockBuf ⊢
        |==> ptsToUninit (c.ab 0 + 28#64) 8 := ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h1)) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    rw [show c.ab 0 + 36#64 = (c.ab 0 + 28#64) + 8#64 by bv_omega,
      ← ptsToUninit_add (addr := c.ab 0 + 28#64) (m := 8) (n := 104) (by decide),
      ← ptsToUninit_add (addr := c.ab 0) (m := 28) (n := 112) (by decide)]
    exact Entails.rfl
  dsimp only [ChainCtx.post, abiCallPost, VDec.Lift.regsOfArgs, allocasUninit,
    bug20ChainCloneIR, ChainCtx.spec, protoChainCloneCostSpec]
  simp only []
  sep_rw [hv1, hv2, hv3, hv4, hchOut, c.packSrc, hdem28]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  sep_perm

private abbrev ChainCtx.loopRes (c : ChainCtx)
    (osrk oprv omkBuf ockBuf ockIdxWord : BitVec 64)
    (rem : List ProtoMessageKeyData) (done paL saL : Nat) : SepProp :=
  ptsToU32 (c.ab 0) .full (ockIdxWord.truncate 32) ∗
  ptsToU64 (c.ab 0 + 4#64) .full oprv ∗ ptsToU64 (c.ab 0 + 12#64) .full osrk ∗
  ptsToU64 (c.ab 0 + 20#64) .full (BitVec.ofNat 64 c.ch.senderRatchetKey.length) ∗
  ptsToU64 (c.ab 0 + 28#64) .full ockBuf ∗ ptsToUninit (c.ab 0 + 36#64) 104 ∗
  ptsToUninit c.sretPtr 104 ∗ ClonedVecParts c.dstBlock osrk c.ch.senderRatchetKey ∗
  ClonedVecParts c.dstBlock oprv c.ch.senderRatchetKeyPrivate ∗
  (match c.ch.chainKey with
   | none => emp | some ck => ClonedVecParts c.dstBlock ockBuf ck.key) ∗
  ProtoMessageKeySliceOwn c.dstBlock omkBuf .full (c.ch.messageKeys.take done) ∗
  ptsToUninit (omkBuf + BitVec.ofNat 64 (104 * done)) (104 * rem.length) ∗
  c.dstBlock omkBuf (104 * c.ch.messageKeys.length) ∗
  ProtoMessageKeySliceOwn c.srcBlock c.mkBuf c.dq (c.ch.messageKeys.take done) ∗
  ProtoMessageKeySliceOwn c.srcBlock (c.mkBuf + BitVec.ofNat 64 (104 * done)) c.dq rem ∗
  RustVecU8Body c.srcBlock c.srcPtr c.dq c.srkCap c.srkBuf c.ch.senderRatchetKey ∗
  RustVecU8Body c.srcBlock (c.srcPtr + 24#64) c.dq c.prvCap c.prvBuf c.ch.senderRatchetKeyPrivate ∗
  ptsToU64 (c.srcPtr + 48#64) c.dq (BitVec.ofNat 64 c.mkCap) ∗
  ptsToU64 (c.srcPtr + 56#64) c.dq c.mkBuf ∗
  ptsToU64 (c.srcPtr + 64#64) c.dq (BitVec.ofNat 64 c.ch.messageKeys.length) ∗
  (if c.dq = .full then
    ptsToUninit (c.mkBuf + BitVec.ofNat 64 (104 * c.ch.messageKeys.length))
      (104 * (c.mkCap - c.ch.messageKeys.length)) ∗ c.srcBlock c.mkBuf (104 * c.mkCap)
   else emp) ∗
  OptProtoChainKeyOwn c.srcBlock (c.srcPtr + 72#64) c.dq c.ch.chainKey ∗ c.heap paL saL

private theorem chain_clone_mk_loop (c : ChainCtx)
    (osrk oprv omkBuf ockBuf ockCapWord ockIdxWord : BitVec 64)
    (hckNone : c.ch.chainKey = none → ockCapWord = vecNoneNicheWord)
    (hckSome : ∀ ck, c.ch.chainKey = some ck →
      ockCapWord = BitVec.ofNat 64 ck.key.length ∧ ockIdxWord.truncate 32 = ck.index)
    (hmkNz : c.ch.messageKeys.length ≠ 0)
    (homkNe : omkBuf ≠ 0#64) (homkAl : omkBuf.toNat % 8 = 0)
    (homkBd : omkBuf.toNat + 104 * c.ch.messageKeys.length ≤ 2 ^ 64) :
    ∀ (rem : List ProtoMessageKeyData) (done paL saL : Nat) (dummy : BitVec 64),
      done + rem.length = c.ch.messageKeys.length → rem = c.ch.messageKeys.drop done →
      mkSliceCost c.innerPhys rem ≤ paL → mkSliceCost c.innerSlots rem ≤ saL →
      paL - mkSliceCost c.innerPhys rem = c.physAvail - chainCost c.outerPhys c.innerPhys c.ch →
      saL - mkSliceCost c.innerSlots rem = c.slotsAvail - chainCost c.outerSlots c.innerSlots c.ch →
      c.st 14
        [.i64 (BitVec.ofNat 64 (104 * c.ch.messageKeys.length)),
         .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 rem.length),
         .i64 (c.mkBuf + BitVec.ofNat 64 (104 * done)), .i64 omkBuf, .i64 c.sretPtr,
         .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length), .i64 ockCapWord,
         .i64 (BitVec.ofNat 64 c.ch.messageKeys.length), .i64 dummy]
        (c.loopRes osrk oprv omkBuf ockBuf ockIdxWord rem done paL saL) := by
  obtain ⟨_, hmkLe, hmkC63, hmk104_63, _⟩ := c.hmk
  have hmkCapNe0 : c.mkCap ≠ 0 := by omega
  have hmkEachMax := c.hbdd.2.2.2.2; have hab0_bd := c.hab0_bd
  have hckSome' : ∀ ck, c.ch.chainKey = some ck →
      ockCapWord = BitVec.ofNat 64 ck.key.length ∧
      ((ockIdxWord.truncate 32).zeroExtend 64).truncate 32 = ck.index :=
    fun ck hck => ⟨(hckSome ck hck).1, by
      rw [show ((ockIdxWord.truncate 32).zeroExtend 64).truncate 32 =
        ockIdxWord.truncate 32 by bv_omega]; exact (hckSome ck hck).2⟩
  have hdone_b16 : ∀ (d0 : BitVec 64),
      c.st 16
        [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length),
         .i64 ockCapWord, .i64 (BitVec.ofNat 64 c.ch.messageKeys.length), .i64 omkBuf, .i64 d0]
        (c.loopRes osrk oprv omkBuf ockBuf ockIdxWord [] c.ch.messageKeys.length
          (c.physAvail - chainCost c.outerPhys c.innerPhys c.ch)
          (c.slotsAvail - chainCost c.outerSlots c.innerSlots c.ch)) := fun d0 => by
    dsimp only [ChainCtx.st, ChainCtx.loopRes]; ir_blk bug20ChainClone_ir_16
    ir_alloca_reclaim (c.ab 0), 28
    exact IRReaches.conseq (by
      dsimp only [ChainCtx.resCk, ChainCtx.srcRest, ChainCtx.srcVecMkBody, ProtoMessageKeySliceOwn]
      simp only [hmkCapNe0, hmkNz, ↓reduceIte, List.take_length]; sep_cancel)
      (chain_clone_b19 c osrk oprv omkBuf ockBuf ockCapWord
        ((ockIdxWord.truncate 32).zeroExtend 64) _ hckNone hckSome'
        (fun h => absurd h hmkNz) (fun _ => ⟨homkNe, homkAl, homkBd⟩))
  intro rem; induction rem with
  | nil =>
    intro done paL saL dummy hsum _ _ _ hpaF hsaF
    have hdoneEq : done = c.ch.messageKeys.length := by simp at hsum; omega
    subst hdoneEq
    dsimp only [ChainCtx.st, ChainCtx.loopRes]; ir_blk bug20ChainClone_ir_14
    ir_branch hdone; swap; · exfalso; simp at hdone
    dsimp only [mkSliceCost] at hpaF hsaF; rw [Nat.sub_zero] at hpaF hsaF; rw [hpaF, hsaF]
    exact hdone_b16 _
  | cons mk0 rest ih =>
    intro done paL saL dummy hsum hrem hpaL hsaL hpaF hsaF
    have h104Len : 104 * c.ch.messageKeys.length < 2 ^ 64 := by omega
    have h104Done : 104 * done < 2 ^ 64 := by simp at hsum; omega
    have hneDone : (BitVec.ofNat 64 (104 * c.ch.messageKeys.length) ==
        BitVec.ofNat 64 (104 * done)) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have ht := congrArg BitVec.toNat h
      rw [ofNat64_toNat h104Len, ofNat64_toNat h104Done] at ht
      simp only [List.length_cons] at hsum; omega
    have hmk0Bdd : ProtoMessageKeyCloneBounded mk0 :=
      hmkEachMax mk0 (List.mem_of_mem_drop (by rw [← hrem]; simp))
    dsimp only [ChainCtx.st, ChainCtx.loopRes]; ir_blk bug20ChainClone_ir_14
    ir_branch hdone; · exfalso; rw [hneDone] at hdone; cases hdone
    dsimp only [ChainCtx.callees]
    ir_blk bug20ChainClone_ir_15
    dsimp only [ProtoMessageKeySliceOwn]
    ir_call (bug20MkCloneCostSpec c.heap c.dstBlock c.srcBlock c.innerPhys
      c.innerSlots (c.ab 0 + 36#64) (c.mkBuf + BitVec.ofNat 64 (104 * done))
      c.dq mk0 paL saL c.allocStackNeed) with _mkRet
    swap
    · exact ⟨rfl, rfl, by bv_omega, hmk0Bdd,
        by dsimp only [mkSliceCost] at hpaL; omega, by dsimp only [mkSliceCost] at hsaL; omega⟩
    ir_sep_apply (protoMessageKeyTightOwn_to_own c.dstBlock (c.ab 0 + 36#64) mk0)
    set dstElem := omkBuf + BitVec.ofNat 64 (104 * done)
    have hdst104 : dstElem.toNat + 104 ≤ 2 ^ 64 := by
      dsimp only [dstElem]; simp only [List.length_cons] at hsum; bv_omega
    ir_sep_apply (reloc_protoMessageKey c.dstBlock .full mk0 (c.ab 0 + 36#64) dstElem hdst104)
    ir_exists mkBytes; ir_pure_left hmkBytesLen
    ir_sep_rw [split_104_6Q_1X (c.ab 0 + 36#64) mkBytes hmkBytesLen]
    ir_sep_rw [show ptsToUninit dstElem (104 * (rest.length + 1)) =
        (ptsToUninit dstElem 104 ∗ ptsToUninit (dstElem + 104#64) (104 * rest.length)) by
      rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega,
        ptsToUninit_add (by simp only [List.length_cons] at hsum; omega)]]
    ir_alloca_split dstElem, [32, 16, 32, 16, 8]
    ir_steps
    have htakeSucc : c.ch.messageKeys.take (done + 1) = c.ch.messageKeys.take done ++ [mk0] := by
      have hget : c.ch.messageKeys[done]? = some mk0 := by
        have h : (c.ch.messageKeys.drop done)[0]? = c.ch.messageKeys[done + 0]? := List.getElem?_drop
        rw [← hrem] at h; simpa using h.symm
      rw [List.take_add_one, hget]; rfl
    have hsliceApp : ∀ (b : BitVec 64 → Nat → SepProp) (base : BitVec 64) (d : Dfrac),
        (ProtoMessageKeySliceOwn b base d (c.ch.messageKeys.take done) ∗
          ProtoMessageKeyOwn b (base + BitVec.ofNat 64 (104 * done)) d mk0) =
        ProtoMessageKeySliceOwn b base d (c.ch.messageKeys.take (done + 1)) := fun b base d => by
      rw [htakeSucc, protoMessageKeySliceOwn_append, show (c.ch.messageKeys.take done).length = done by
        simp only [List.length_take]; simp at hsum; omega]
      simp [ProtoMessageKeySliceOwn, sepConj_emp]
    have hrelocFin := reloc_mk104_finish c.dstBlock (c.ab 0 + 36#64) dstElem mk0 mkBytes hmkBytesLen
    conv at hrelocFin =>
      lhs; enter [1]; rw [split_104_6Q_1X dstElem mkBytes hmkBytesLen]
    conv at hrelocFin =>
      lhs; enter [2, 1]; rw [split_104_6Q_1X (c.ab 0 + 36#64) mkBytes hmkBytesLen]
    simp only [List.length_cons]
    rw [show BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length by bv_omega,
      show BitVec.ofNat 64 (104 * done) + 104#64 = BitVec.ofNat 64 (104 * (done + 1)) by bv_omega]
    cases hrest : rest with
    | nil =>
      ir_branch hmore; · exfalso; revert hmore; decide
      ir_sep_apply hrelocFin
      have hdoneFin : done + 1 = c.ch.messageKeys.length := by simp [hrest] at hsum; omega
      rw [hrest] at hpaF hsaF; dsimp only [mkSliceCost] at hpaF hsaF
      rw [show paL - mkCost c.innerPhys mk0 = c.physAvail - chainCost c.outerPhys c.innerPhys c.ch by omega,
        show saL - mkCost c.innerSlots mk0 = c.slotsAvail - chainCost c.outerSlots c.innerSlots c.ch by omega]
      exact IRReaches.conseq (by
        sep_rw [Entails.of_eq (hsliceApp c.dstBlock omkBuf .full),
          Entails.of_eq (hsliceApp c.srcBlock c.mkBuf c.dq)]
        dsimp only [ChainCtx.loopRes, ProtoMessageKeySliceOwn]
        rw [hdoneFin]; simp only [List.length_nil, Nat.mul_zero, AtomSep.ptsToUninit_zero]
        sep_cancel)
        (hdone_b16 _)
    | cons mk1 rest1 =>
      ir_branch hmore
      swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hmore
        have h0 := (ofNat64_eq_zero_iff (by rw [hrest] at hsum; simp only [List.length_cons] at hsum ⊢; omega)).mp
          (beq_iff_eq.mpr hmore)
        simp only [List.length_cons] at h0; omega
      ir_sep_apply hrelocFin; rw [← hrest]
      rw [show (c.mkBuf + BitVec.ofNat 64 (104 * done)) + 104#64 =
        c.mkBuf + BitVec.ofNat 64 (104 * (done + 1)) by bv_omega]
      exact IRReaches.conseq (by
        rw [show dstElem + OfNat.ofNat 104 = omkBuf + BitVec.ofNat 64 (104 * (done + 1)) by
              dsimp only [dstElem]; bv_omega,
          show c.mkBuf + BitVec.ofNat 64 (104 * done) + OfNat.ofNat 104 =
              c.mkBuf + BitVec.ofNat 64 (104 * (done + 1)) by bv_omega]
        sep_rw [Entails.of_eq (hsliceApp c.dstBlock omkBuf .full),
          Entails.of_eq (hsliceApp c.srcBlock c.mkBuf c.dq)]
        dsimp only [ChainCtx.loopRes]; sep_cancel)
        (ih (done + 1) (paL - mkCost c.innerPhys mk0) (saL - mkCost c.innerSlots mk0) _
          (by simp at hsum; omega) (by rw [← List.drop_drop, ← hrem]; rfl)
          (by dsimp only [mkSliceCost] at hpaL; omega) (by dsimp only [mkSliceCost] at hsaL; omega)
          (by dsimp only [mkSliceCost] at hpaF; omega) (by dsimp only [mkSliceCost] at hsaF; omega))

private theorem chain_clone_mks (c : ChainCtx)
    (osrk oprv ockBuf ockCapWord ockIdxWord dummy0 : BitVec 64) (pa sa : Nat)
    (hckNone : c.ch.chainKey = none → ockCapWord = vecNoneNicheWord)
    (hckSome : ∀ ck, c.ch.chainKey = some ck →
      ockCapWord = BitVec.ofNat 64 ck.key.length ∧ ockIdxWord.truncate 32 = ck.index)
    (hpa : pa = c.physAvail - vecU8Cost c.outerPhys c.ch.senderRatchetKey -
      vecU8Cost c.outerPhys c.ch.senderRatchetKeyPrivate - optCkCost c.outerPhys c.ch.chainKey)
    (hsa : sa = c.slotsAvail - vecU8Cost c.outerSlots c.ch.senderRatchetKey -
      vecU8Cost c.outerSlots c.ch.senderRatchetKeyPrivate - optCkCost c.outerSlots c.ch.chainKey) :
    let P := c.resCk osrk oprv ockBuf emp pa sa
    (c.ch.messageKeys.length ≠ 0 → c.st 12
      [.i64 oprv, .i64 osrk, .i64 c.srcPtr, .i64 ockIdxWord,
       .i64 (BitVec.ofNat 64 c.ch.messageKeys.length),
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length), .i64 ockCapWord] P) ∧
    (c.ch.messageKeys.length = 0 → c.st 18
      [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length),
       .i64 osrk, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length),
       .i64 oprv, .i64 ockCapWord, .i64 ockIdxWord,
       .i64 (BitVec.ofNat 64 c.ch.messageKeys.length), .i64 dummy0] P) := by
  have hmksMax := c.hbdd.2.2.2.1
  obtain ⟨_, hmkLe, hmkC63, hmk104_63, _⟩ := c.hmk
  have hphys := c.hphys; have hslots := c.hslots
  constructor
  · intro hmkNz
    have hmkCapNe0 : c.mkCap ≠ 0 := by omega
    have hmax63 := max_malloc_req_lt_pow63
    unfold chainCost vecMkCost at hphys hslots; simp only [hmkNz, ↓reduceIte] at hphys hslots
    dsimp only [ChainCtx.st, ChainCtx.resCk, ChainCtx.callees, ChainCtx.srcRest,
      ChainCtx.srcVecMkBody, RustVecU8Body]
    ir_alloca_split (c.ab 0), [4, 8, 16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_blk bug20ChainClone_ir_12
    ir_call rustNoAllocShimSpec; ir_steps
    have hmul104 : BitVec.ofNat 64 c.ch.messageKeys.length * BitVec.zeroExtend 64 0x68#32 =
        BitVec.ofNat 64 (104 * c.ch.messageKeys.length) := by
      rw [show (BitVec.zeroExtend 64 0x68#32 : BitVec 64) = 104#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
        ofNat64_toNat (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [hmul104]
    ir_call (unifiedRdlAllocSpec c.heap c.dstBlock MAX_MALLOC_REQ
      c.outerPhys c.outerSlots pa sa c.allocStackNeed) with omkBuf
    swap
    · have ht := ofNat64_toNat (n := 104 * c.ch.messageKeys.length) (by omega)
      exact ⟨by omega, by omega, by decide,
        by rw [ht, show (BitVec.zeroExtend 64 0x8#32).toNat = 8 from rfl]; omega,
        by rw [ht]; omega, by rw [ht]; omega⟩
    ir_pure_left ⟨homkNe, homkAl16, _, homkBd⟩
    rw [ofNat64_toNat (by omega)] at homkBd ⊢; ir_steps
    ir_branch homkNull; · exfalso; exact homkNe (by simpa using homkNull)
    ir_blk bug20ChainClone_ir_13
    rw [hmul104]
    have hloop0 := chain_clone_mk_loop c osrk oprv omkBuf ockBuf ockCapWord
      ockIdxWord hckNone hckSome hmkNz homkNe (by omega) homkBd
      c.ch.messageKeys 0 (pa - c.outerPhys (104 * c.ch.messageKeys.length))
      (sa - c.outerSlots (104 * c.ch.messageKeys.length)) omkBuf
      (by omega) rfl (by omega) (by omega)
      (by unfold chainCost vecMkCost; simp only [hmkNz, ↓reduceIte]; omega)
      (by unfold chainCost vecMkCost; simp only [hmkNz, ↓reduceIte]; omega)
    simp only [ChainCtx.loopRes, Nat.mul_zero, BitVec.add_zero] at hloop0
    exact IRReaches.conseq (by
      dsimp only [RustVecU8Body]
      simp only [hmkCapNe0, ↓reduceIte, List.take_zero, ProtoMessageKeySliceOwn,
        BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel) hloop0
  · intro hmk0
    dsimp only [ChainCtx.st, ChainCtx.resCk]; ir_blk bug20ChainClone_ir_18
    rw [show pa = c.physAvail - chainCost c.outerPhys c.innerPhys c.ch by
          unfold chainCost vecMkCost; simp only [hmk0, ↓reduceIte]; omega,
      show sa = c.slotsAvail - chainCost c.outerSlots c.innerSlots c.ch by
          unfold chainCost vecMkCost; simp only [hmk0, ↓reduceIte]; omega]
    exact IRReaches.conseq (by dsimp only [ChainCtx.resCk]; simp only [hmk0, ↓reduceIte]; sep_cancel)
      (chain_clone_b19 c osrk oprv 8#64 ockBuf ockCapWord ockIdxWord _
        hckNone hckSome (fun _ => rfl) (fun h => absurd hmk0 h))

private theorem chain_clone_ck (c : ChainCtx) (osrk oprv dummy0 : BitVec 64) (pa sa : Nat)
    (hpa : pa = c.physAvail - vecU8Cost c.outerPhys c.ch.senderRatchetKey -
      vecU8Cost c.outerPhys c.ch.senderRatchetKeyPrivate)
    (hsa : sa = c.slotsAvail - vecU8Cost c.outerSlots c.ch.senderRatchetKey -
      vecU8Cost c.outerSlots c.ch.senderRatchetKeyPrivate) :
    let P := c.res (ClonedVecParts c.dstBlock osrk c.ch.senderRatchetKey ∗
      ClonedVecParts c.dstBlock oprv c.ch.senderRatchetKeyPrivate) pa sa
    (c.ch.chainKey = none → c.st 11
      [.i64 c.srcPtr, .i64 oprv, .i64 osrk,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length), .i64 dummy0] P) ∧
    (∀ ck, c.ch.chainKey = some ck → c.st 5
      [.i64 c.srcPtr, .i64 oprv, .i64 osrk,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length), .i64 dummy0] P) := by
  have hckMax := c.hbdd.2.2.1
  have hmkLe := c.hmk.2.1; have hmkC63 := c.hmk.2.2.1
  have hphys := c.hphys; have hslots := c.hslots
  constructor
  · intro hckN
    dsimp only [ChainCtx.st, ChainCtx.res]
    ir_alloca_split (c.ab 0), [28, 8, 104]
    ir_materialize_uninit (c.ab 0 + 28#64), ckPad8, hckPad8
    ir_sep_rw [show ptsTo (c.ab 0 + 28#64) .full ckPad8 =
        ptsToU64 (c.ab 0 + 28#64) .full (word64OfBytesLE ckPad8 0) by
      unfold ptsToU64
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]]
    dsimp only [ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
    ir_blk bug20ChainClone_ir_11; ir_undef u1; ir_undef u2
    have hpa' : pa = c.physAvail - vecU8Cost c.outerPhys c.ch.senderRatchetKey -
        vecU8Cost c.outerPhys c.ch.senderRatchetKeyPrivate - optCkCost c.outerPhys c.ch.chainKey := by
      rw [hpa, hckN]; simp [optCkCost]
    have hsa' : sa = c.slotsAvail - vecU8Cost c.outerSlots c.ch.senderRatchetKey -
        vecU8Cost c.outerSlots c.ch.senderRatchetKeyPrivate - optCkCost c.outerSlots c.ch.chainKey := by
      rw [hsa, hckN]; simp [optCkCost]
    ir_next_eq0 c.ch.messageKeys.length, hmk0,
      (dsimp only [ChainCtx.resCk, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]; rw [hckN]; dsimp only; sep_cancel),
      (chain_clone_mks c osrk oprv (word64OfBytesLE ckPad8 0) vecNoneNicheWord
        u1 _ pa sa (fun _ => rfl) (fun _ h => by rw [hckN] at h; cases h) hpa' hsa').2,
      (chain_clone_mks c osrk oprv (word64OfBytesLE ckPad8 0) vecNoneNicheWord
        u2 0#64 pa sa (fun _ => rfl) (fun _ h => by rw [hckN] at h; cases h) hpa' hsa').1
  · intro ck hckS
    rw [hckS] at hckMax
    dsimp only [ChainCtx.st, ChainCtx.res, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]; rw [hckS]
    ir_open_inv optProtoChainKeyOwn_some_open c.srcBlock (c.srcPtr + 72#64) c.dq ck
      as [ckPad, hckBd, hckPad]
    ir_open_inv rustVecU8Own_open c.srcBlock (c.srcPtr + 72#64) c.dq ck.key
      as [ckCap, ckBuf, hckV, hckLe, hckC63, hckNe, hckBufBd]
    have hrepackCk := pack_optProtoChainKey_some c.srcBlock (c.srcPtr + 72#64)
      ckBuf c.dq ckCap ck ckPad hckBd hckPad ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
    dsimp only [RustVecU8Body] at hrepackCk ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepackCk ⊢
    ir_alloca_split (c.ab 0), [28, 8, 104]
    ir_blk bug20ChainClone_ir_5
    have hckSome' : ∀ ck', c.ch.chainKey = some ck' →
        BitVec.ofNat 64 ck.key.length = BitVec.ofNat 64 ck'.key.length ∧
        (ck.index.zeroExtend 64).truncate 32 = ck'.index :=
      fun _ h => by rw [hckS] at h; cases h; exact ⟨rfl, by bv_omega⟩
    have hckNone' : c.ch.chainKey = none → BitVec.ofNat 64 ck.key.length = vecNoneNicheWord :=
      fun h => by rw [hckS] at h; cases h
    by_cases hck0 : ck.key.length = 0
    · ir_branch hbck; swap; · exfalso; simp [hck0] at hbck
      ir_blk bug20ChainClone_ir_17
      have hpa' : pa = c.physAvail - vecU8Cost c.outerPhys c.ch.senderRatchetKey -
          vecU8Cost c.outerPhys c.ch.senderRatchetKeyPrivate - optCkCost c.outerPhys c.ch.chainKey := by
        rw [hpa, hckS]; simp [optCkCost, vecU8Cost, hck0]
      have hsa' : sa = c.slotsAvail - vecU8Cost c.outerSlots c.ch.senderRatchetKey -
          vecU8Cost c.outerSlots c.ch.senderRatchetKeyPrivate - optCkCost c.outerSlots c.ch.chainKey := by
        rw [hsa, hckS]; simp [optCkCost, vecU8Cost, hck0]
      have hnxt := chain_clone_mks c osrk oprv 1#64 (BitVec.ofNat 64 ck.key.length)
        (ck.index.zeroExtend 64)
      ir_next_ne0 c.ch.messageKeys.length, hmk0,
        (sep_rw [hrepackCk]
         dsimp only [ChainCtx.resCk, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
         rw [hckS]; dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
         refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
         sep_rw [cloned_empty_ent (block := c.dstBlock) hck0]; sep_cancel),
        (hnxt _ pa sa hckNone' hckSome' hpa' hsa').2,
        (hnxt 0#64 pa sa hckNone' hckSome' hpa' hsa').1
    · ir_branch hbck; · exfalso; exact hck0 ((ofNat64_eq_zero_iff (by omega)).mp hbck)
      have hckCapNe0 : ckCap ≠ 0 := by omega
      have hpCost : c.outerPhys ck.key.length ≤ pa := by
        unfold chainCost optCkCost at hphys; rw [hckS] at hphys
        dsimp only at hphys; rw [vecU8Cost_sub_nz _ hck0] at hphys; omega
      have hsCost : c.outerSlots ck.key.length ≤ sa := by
        unfold chainCost optCkCost at hslots; rw [hckS] at hslots
        dsimp only at hslots; rw [vecU8Cost_sub_nz _ hck0] at hslots; omega
      dsimp only [ChainCtx.callees]
      ir_clone_vec bug20ChainClone_ir_6, bug20ChainClone_ir_7, c.heap, c.dstBlock, c.outerPhys,
        c.outerSlots, pa, sa, c.allocStackNeed, c.dq, ck.key, hck0, hckMax, hckCapNe0,
        hckLe, hckBufBd, ockBuf, hcv
      simp only [hckCapNe0, ↓reduceIte] at hrepackCk
      have hpa' : pa - c.outerPhys ck.key.length = c.physAvail - vecU8Cost c.outerPhys c.ch.senderRatchetKey -
          vecU8Cost c.outerPhys c.ch.senderRatchetKeyPrivate - optCkCost c.outerPhys c.ch.chainKey := by
        rw [hpa, hckS]; simp [optCkCost, vecU8Cost, hck0]
      have hsa' : sa - c.outerSlots ck.key.length = c.slotsAvail - vecU8Cost c.outerSlots c.ch.senderRatchetKey -
          vecU8Cost c.outerSlots c.ch.senderRatchetKeyPrivate - optCkCost c.outerSlots c.ch.chainKey := by
        rw [hsa, hckS]; simp [optCkCost, vecU8Cost, hck0]
      have hnxt := chain_clone_mks c osrk oprv ockBuf (BitVec.ofNat 64 ck.key.length)
        (ck.index.zeroExtend 64)
      by_cases hmk0 : c.ch.messageKeys.length = 0
      · ir_branch hbm; · exfalso; simp [hmk0] at hbm
        ir_blk bug20ChainClone_ir_8
        exact IRReaches.conseq (by
          sep_rw [hrepackCk]
          dsimp only [ChainCtx.resCk, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
          rw [hckS]; dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [hcv]; sep_cancel) ((hnxt _ _ _ hckNone' hckSome' hpa' hsa').2 hmk0)
      · ir_branch hbm
        · exact IRReaches.conseq (by
            sep_rw [hrepackCk]
            dsimp only [ChainCtx.resCk, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
            rw [hckS]; dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_rw [hcv]; sep_cancel) ((hnxt 0#64 _ _ hckNone' hckSome' hpa' hsa').1 hmk0)
        · exfalso; simp only [bne_eq_false_iff_eq] at hbm
          exact hmk0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbm))

local macro "ir_dispatch_ck" c:ident "," hck:ident "," hre:ident "," osrk:ident "," oprv:term ","
    stepTac:tactic "," conseqTac:tactic "," paExp:term "," saExp:term : tactic =>
  `(tactic| (
    cases $hck:ident : ($c).ch.chainKey with
    | none =>
      ir_open_inv optProtoChainKeyOwn_none_open ($c).srcBlock (($c).srcPtr + 72#64) ($c).dq
        as [ckT, hckTBd, hckTLen]
      $stepTac:tactic
      ir_branch hckB
      <;> first
        | (exfalso; revert hckB; decide)
        | exact IRReaches.conseq (by
            have $hre:ident := pack_optProtoChainKey_none ($c).srcBlock (($c).srcPtr + 72#64) ($c).dq ckT hckTBd hckTLen
            $conseqTac:tactic)
            ((chain_clone_ck $c $osrk $oprv:term _ $paExp:term $saExp:term (by omega) (by omega)).1 $hck:ident)
    | some ck =>
      ir_open_inv optProtoChainKeyOwn_some_open ($c).srcBlock (($c).srcPtr + 72#64) ($c).dq ck
        as [ckPad, hckPBd, hckPLen]
      ir_open_inv rustVecU8Own_open ($c).srcBlock (($c).srcPtr + 72#64) ($c).dq ck.key
        as [ckC, ckB, hckV, hckLe, hckC63, hckNe, hckBufBd]
      dsimp only [RustVecU8Body]; $stepTac:tactic
      ir_branch hckB
      <;> first
        | (exfalso; rw [addPState_eq_zero_of_lt63 hckC63] at hckB; exact Bool.noConfusion hckB)
        | exact IRReaches.conseq (by
            have $hre:ident := pack_optProtoChainKey_some ($c).srcBlock (($c).srcPtr + 72#64)
              ckB ($c).dq ckC ck ckPad hckPBd hckPLen ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
            dsimp only [RustVecU8Body] at $hre:ident
            $conseqTac:tactic)
            ((chain_clone_ck $c $osrk $oprv:term _ $paExp:term $saExp:term (by omega) (by omega)).2 ck $hck:ident)))

private theorem chain_clone_priv (c : ChainCtx) (osrk dummy0 : BitVec 64) (pa sa : Nat)
    (hpa : pa = c.physAvail - vecU8Cost c.outerPhys c.ch.senderRatchetKey)
    (hsa : sa = c.slotsAvail - vecU8Cost c.outerSlots c.ch.senderRatchetKey) :
    let P := c.res (ClonedVecParts c.dstBlock osrk c.ch.senderRatchetKey) pa sa
    (c.ch.senderRatchetKeyPrivate.length ≠ 0 → c.st 3
      [.i64 c.srcPtr, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length),
       .i64 osrk, .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length), .i64 c.sretPtr] P) ∧
    (c.ch.senderRatchetKeyPrivate.length = 0 → c.st 10
      [.i64 c.srcPtr, .i64 osrk,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKey.length), .i64 c.sretPtr,
       .i64 (BitVec.ofNat 64 c.ch.senderRatchetKeyPrivate.length), .i64 dummy0] P) := by
  have hprvMax := c.hbdd.2.1
  obtain ⟨_, hprvLe, hprvC63, _, hprvBufBd⟩ := c.hprv
  have hphys := c.hphys; have hslots := c.hslots
  constructor
  · intro hprvNz
    have hprvCapNe0 : c.prvCap ≠ 0 := by omega
    have hpc := vecU8Cost_sub_nz c.outerPhys hprvNz
    have hsc := vecU8Cost_sub_nz c.outerSlots hprvNz
    unfold chainCost at hphys hslots; rw [hpc] at hphys; rw [hsc] at hslots
    dsimp only [ChainCtx.st, ChainCtx.res, ChainCtx.callees, ChainCtx.srcRest,
      ChainCtx.srcVecMkBody, RustVecU8Body]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_clone_vec bug20ChainClone_ir_3, bug20ChainClone_ir_4, c.heap, c.dstBlock, c.outerPhys,
      c.outerSlots, pa, sa, c.allocStackNeed, c.dq, c.ch.senderRatchetKeyPrivate, hprvNz,
      hprvMax, hprvCapNe0, hprvLe, hprvBufBd, oprv, hcv
    ir_dispatch_ck c, hck, hre, osrk, oprv, ir_steps,
      (conv_rhs => dsimp only [ChainCtx.res, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
       rw [hck]; simp only [hprvCapNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
       sep_rw [hcv, hre]; sep_cancel),
      (pa - c.outerPhys c.ch.senderRatchetKeyPrivate.length),
      (sa - c.outerSlots c.ch.senderRatchetKeyPrivate.length)
  · intro hprv0
    have hpc := vecU8Cost_sub_z c.outerPhys hprv0
    have hsc := vecU8Cost_sub_z c.outerSlots hprv0
    dsimp only [ChainCtx.st, ChainCtx.res, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
    ir_dispatch_ck c, hck, hre, osrk, 1#64, (ir_blk bug20ChainClone_ir_10),
      (dsimp only [ChainCtx.res, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body]
       rw [hck]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
       refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
       sep_rw [cloned_empty_ent (block := c.dstBlock) hprv0, hre]; sep_cancel),
      pa, sa

theorem bug20_chain_clone_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
          sretP srcP dq mk pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ChainCloneAtom.id) ctx
      (protoChainCloneCostSpec heap dstBlock srcBlock
        (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352) := by
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
    bug20ChainCloneAtom bug20ChainCloneMachCFG bug20ChainCloneHints bug20ChainCloneIR
    (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed
      outerPhys outerSlots innerPhys innerSlots dq)
    (protoChainCloneCostSpec heap dstBlock srcBlock
      (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
      sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352)
    2 1 (112 + allocStackNeed) hcode bug20ChainClone_decompiled
    bug20ChainClone_all64 rfl rfl rfl
    (hstack := by dsimp [protoChainCloneCostSpec, bug20ChainCloneHints]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (chain_clone_callees_ok heap dstBlock srcBlock allocStackNeed
      outerPhys outerSlots innerPhys innerSlots dq hnoVen halloc hshim hmemcpy hmkClone)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  refine irFnOkWith_abi2_1 fun ab a0 a1 hab => ?_
  have hab0_bd : (ab 0).toNat + 140 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 140 (by simp [bug20ChainCloneIR])).2 (by decide)
  rw [show allocasUninit ab bug20ChainCloneIR.allocas 0 = ptsToUninit (ab 0) 140 ∗ emp from rfl]
  dsimp only [protoChainCloneCostSpec]
  ir_pure_left ⟨ha0, ha1, hsret104, hbdd, hphys, hslots⟩; subst a0 a1
  ir_open_inv protoChainOwn_open srcBlock srcPtr dq ch as [hsrc104]
  ir_open_inv rustVecU8Own_open srcBlock srcPtr dq ch.senderRatchetKey
    as [srkCap, srkBuf, hsrkV, hsrkLe, hsrkC63, hsrkNe, hsrkBufBd]
  ir_open_inv rustVecU8Own_open srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate
    as [prvCap, prvBuf, hprvV, hprvLe, hprvC63, hprvNe, hprvBufBd]
  ir_open_inv vecProtoMessageKeyOwn_open srcBlock (srcPtr + 48#64) dq ch.messageKeys
    as [mkCap, mkBuf, hmkV, hmkLe, hmkC63, hmk104_63, hmkBufNe, hmkBufAl, hmkBufBd]
  let c : ChainCtx :=
    { pl, heap, dstBlock, srcBlock, allocStackNeed, outerPhys, outerSlots,
      innerPhys, innerSlots, sretPtr, srcPtr, dq, ch, physAvail, slotsAvail, ab,
      srkCap, srkBuf, prvCap, prvBuf, mkCap, mkBuf, hab0_bd, hsret104, hbdd,
      hphys, hslots, hsrc104,
      hsrk := ⟨hsrkV, hsrkLe, hsrkC63, hsrkNe, hsrkBufBd⟩,
      hprv := ⟨hprvV, hprvLe, hprvC63, hprvNe, hprvBufBd⟩,
      hmk := ⟨hmkV, hmkLe, hmkC63, hmk104_63, hmkBufNe, hmkBufAl, hmkBufBd⟩ }
  have hsrkMax := hbdd.1
  dsimp only [RustVecU8Body]; simp only [BitVec.add_assoc]
  ir_blk bug20ChainClone_ir_0
  by_cases hsrk0 : ch.senderRatchetKey.length = 0
  · ir_branch hbsrk; swap; · exfalso; simp [hsrk0] at hbsrk
    ir_blk bug20ChainClone_ir_9
    have hpc := vecU8Cost_sub_z outerPhys hsrk0
    have hsc := vecU8Cost_sub_z outerSlots hsrk0
    have hnxt := chain_clone_priv c 1#64
    ir_next_ne0 ch.senderRatchetKeyPrivate.length, hprv0,
      (dsimp only [ChainCtx.res, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body, c]
       simp only [BitVec.add_assoc, BitVec.reduceAdd]
       refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
       sep_rw [cloned_empty_ent (block := dstBlock) hsrk0]; sep_cancel),
      (hnxt _ physAvail slotsAvail (by dsimp only [c]; omega) (by dsimp only [c]; omega)).2,
      (hnxt 0#64 physAvail slotsAvail (by dsimp only [c]; omega) (by dsimp only [c]; omega)).1
  · ir_branch hbsrk; · exfalso; exact hsrk0 ((ofNat64_eq_zero_iff (by omega)).mp hbsrk)
    have hsrkCapNe0 : srkCap ≠ 0 := by omega
    have hpc := vecU8Cost_sub_nz outerPhys hsrk0
    have hsc := vecU8Cost_sub_nz outerSlots hsrk0
    unfold chainCost at hphys hslots; rw [hpc] at hphys; rw [hsc] at hslots
    ir_clone_vec bug20ChainClone_ir_1, bug20ChainClone_ir_2, heap, dstBlock, outerPhys,
      outerSlots, physAvail, slotsAvail, allocStackNeed, dq, ch.senderRatchetKey, hsrk0,
      hsrkMax, hsrkCapNe0, hsrkLe, hsrkBufBd, osrk, hcv
    have hnxt := chain_clone_priv c osrk
    ir_next_eq0 ch.senderRatchetKeyPrivate.length, hprv0,
      (dsimp only [ChainCtx.res, ChainCtx.srcRest, ChainCtx.srcVecMkBody, RustVecU8Body, c]
       simp only [hsrkCapNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
       sep_rw [hcv]; sep_cancel),
      (hnxt _ _ _ (by dsimp only [c]; omega) (by dsimp only [c]; omega)).2,
      (hnxt 0#64 _ _ (by dsimp only [c]; omega) (by dsimp only [c]; omega)).1

theorem bug20_chain_clone_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block srcBlock sretP srcP dq mk pa sa
          m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ChainCloneAtom.id) ctx
      (bug20ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed) := by
  have h := bug20_chain_clone_unified_ok m.Heap m.Block srcBlock
    m.mallocStackNeed mallocPhysCost mallocSlotsCost mallocPhysCost
    mallocSlotsCost sretPtr srcPtr dq ch physAvail slotsAvail hcode hnoVen
    halloc hshim hmemcpy hmkClone
  have heq : protoChainCloneCostSpec m.Heap m.Block srcBlock
      (chainCost mallocPhysCost mallocPhysCost) (chainCost mallocSlotsCost mallocSlotsCost)
      sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed 352 =
      bug20ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed := by
    dsimp only [protoChainCloneCostSpec, bug20ChainCloneSpec]
    rw [b20_chainCost_std_phys, b20_chainCost_std_slots]
  exact heq ▸ h

end BugInjection.Proofs.Computational.Tier1a.Bug20Clone
