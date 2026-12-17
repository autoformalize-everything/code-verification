/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Generated.V4.AllocSlotV4
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import ProofLib.Arm64.V4.Upper

import ProofLib.Sep.Tactics

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable

open AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

@[expose] def asSymAllocMeta : SymId := 0
@[expose] def asSymMmap : SymId := 1
@[expose] def asSymSelf : SymId := 2

@[expose] def asSymMallocContext : SymId := 10
@[expose] def asSymSizeClasses : SymId := 11
@[expose] def asSymDebruijn4681 : SymId := 12
@[expose] def asSymSmallCntTab : SymId := 13
@[expose] def asSymMedCntTab : SymId := 14
@[expose] def asSymLibc : SymId := 15

@[expose] def asCallees : List Arm64AtomCalleeDesc := [
  { sym := asSymAllocMeta, target := .sym "__malloc_alloc_meta" false, addend := 0, ccId := ccId0_1, stackNeed := 0 },
  { sym := asSymMmap, target := .sym "__mmap" false, addend := 0, ccId := ccId6_1, stackNeed := 0 },
  { sym := asSymSelf, target := .atom alloc_slotAtom.id 0, addend := 0, ccId := ccId2_1, stackNeed := 0 }
]

@[expose] def asDataRefs : List Arm64DataRefDesc := [
  { sym := asSymMallocContext, target := .atom malloc_contextAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymSizeClasses, target := .atom malloc_size_classesAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymDebruijn4681, target := .atom debruijn32_4681AtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymSmallCntTab, target := .atom small_cnt_tabAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymMedCntTab, target := .atom med_cnt_tabAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymLibc, target := .sym "__libc" false, addend := 48, symAddend := 48 }
]

abbrev asFnBlocks0 : List V4Block := allocSlot_l1_s0
abbrev asFnBlocks1 : List V4Block := allocSlot_l1_s1
abbrev asFnBlocks2 : List V4Block := allocSlot_l1_s2
abbrev asFnBlocks3 : List V4Block := allocSlot_l1_s3
abbrev asFnBlocks4 : List V4Block := allocSlot_l1_s4
abbrev asFnBlocks5 : List V4Block := allocSlot_l1_s5

private theorem allocSlot_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ ABI.V2.AtomVeneersLoaded alloc_slotAtom pl := by
  refine ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => ?_
  have hmem : r.offset = 0x294 ∨ r.offset = 0x454 := by
    have hall : alloc_slotAtom.relocs.all (fun s =>
        !(s.kind == .call26 || s.kind == .jump26) ||
        s.offset == 0x294 || s.offset == 0x454) = true := by
      decide +kernel
    have hsat := List.all_eq_true.mp hall r hr
    rcases hk with h1 | h2
    · rw [h1] at hsat; simpa using hsat
    · rw [h2] at hsat; simpa using hsat
  rcases hmem with h1 | h2
  · rw [h1]; exact hpl.ven_as_am
  · rw [h2]; exact hpl.ven_as_mmap

private theorem allocSlot_noTls : fnUsesTlsBase allocSlotFn = false := by
  decide +kernel

/-- Whole-atom placement-generic ProofLib V4 `NoTpidrWith` Cert 1 lowering soundness theorem
    for `alloc_slot`, parameterized by symbolic callee stack bounds `(maxCalleeStack, calleeStack)`. -/
theorem allocSlotV4_lower
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hLe : ∀ d ∈ asCallees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ asCallees →
      mallocngCallConvs.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSymCtx : envCtx.symAddr asSymMallocContext = pl.atomAddr malloc_contextAtomId)
    (hSymSc : envCtx.symAddr asSymSizeClasses = pl.atomAddr malloc_size_classesAtomId)
    (hSymDeb : envCtx.symAddr asSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId)
    (hSymSm : envCtx.symAddr asSymSmallCntTab = pl.atomAddr small_cnt_tabAtomId)
    (hSymMed : envCtx.symAddr asSymMedCntTab = pl.atomAddr med_cnt_tabAtomId)
    (hSymLibc : envCtx.symAddr asSymLibc = pl.symAddr "__libc") :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr alloc_slotAtom.id) ctx envCtx cc2_1
      (96 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 96 (List.replicate 12 .saved)) allocSlotFn := by
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded alloc_slotAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp) (allocSlot_veneers_loaded hpl)
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit alloc_slotAtom pl ctx
    mallocngCallConvs cc2_1 allocSlotHints allocSlotFn envCtx maxCalleeStack calleeStack
    rfl (by intro l hl; exact hl) allocSlot_noTls hCode hVen allocSlot_cert1 hLe hCalls ?_
  intro desc hd
  change desc ∈ asDataRefs at hd
  simp only [asDataRefs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hSymCtx, LinkPlacement.resolveTarget]
  · simp [hSymSc, LinkPlacement.resolveTarget]
  · simp [hSymDeb, LinkPlacement.resolveTarget]
  · simp [hSymSm, LinkPlacement.resolveTarget]
  · simp [hSymMed, LinkPlacement.resolveTarget]
  · simp [hSymLibc, LinkPlacement.resolveTarget]

/-- Bundles the 6 static data-symbol address equations for `allocSlotFn`'s `Arm64EnvCtx`. -/
structure AllocSlotEnvSymOk (envCtx : Arm64EnvCtx) (pl : LinkPlacement) : Prop where
  symCtx : envCtx.symAddr asSymMallocContext = pl.atomAddr malloc_contextAtomId
  symSc : envCtx.symAddr asSymSizeClasses = pl.atomAddr malloc_size_classesAtomId
  symDeb : envCtx.symAddr asSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId
  symSm : envCtx.symAddr asSymSmallCntTab = pl.atomAddr small_cnt_tabAtomId
  symMed : envCtx.symAddr asSymMedCntTab = pl.atomAddr med_cnt_tabAtomId
  symLibc : envCtx.symAddr asSymLibc = pl.symAddr "__libc"

theorem bv64_pageOf_eq (a : BitVec 64) :
    a &&& 0xfffffffffffff000#64 = Arm64.Obj.pageOf a := by
  unfold Arm64.Obj.pageOf; rfl

theorem bv64_lo12Of_eq (a : BitVec 64) :
    a &&& 0x0000000000000fff#64 = Arm64.Obj.lo12Of a := by
  unfold Arm64.Obj.lo12Of; rfl

theorem bv64_pageOf_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  rw [bv64_pageOf_eq, bv64_lo12Of_eq]
  exact AtomSep.Pure.pageOf_add_lo12Of a

theorem bv64_pageOf_add_lo12' (a : BitVec 64) :
    Arm64.Obj.pageOf a + (a &&& 0x0000000000000fff#64) = a := by
  rw [bv64_lo12Of_eq]
  exact AtomSep.Pure.pageOf_add_lo12Of a

/-- Evaluates a contiguous prefix of `.pure` ops (retained for downstream `open ... hiding evalPureOps`
    compatibility). -/
@[expose] def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Val × List Op
  | .pure pop args :: rest, env =>
      evalPureOps symAddr ab tls rest (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
  | ops, env => (env, ops)

@[simp] theorem val_asInt_self (w : W) (v : BitVec w.bits) : (Val.int w v).asInt w = v := by
  simp [Val.asInt]

@[simp] theorem val_as64_int (v : BitVec 64) : (Val.int .w64 v).as64 = v := rfl

@[simp] theorem val_asBool_bool (b : Bool) : (Val.bool b).asBool = b := rfl

@[simp] theorem bv_trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 32 < 2 ^ 64)), Nat.mod_eq_of_lt hlt]

@[simp] theorem bv_setWidth32_setWidth64 (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x :=
  bv_trunc32_zext64 x

@[simp] theorem bv64_add_ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  change x + 0#64 = x; bv_omega

@[simp] theorem bv64_shl_3 : (3#64 : BitVec 64).toNat % 64 = 3 := rfl
@[simp] theorem bv64_shl_1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
@[simp] theorem bv64_shl_4 : (4#64 : BitVec 64).toNat % 64 = 4 := rfl
@[simp] theorem bv64_lshr_6 : (6#64 : BitVec 64).toNat % 64 = 6 := rfl

end VerifiedLibraries.Mallocng
